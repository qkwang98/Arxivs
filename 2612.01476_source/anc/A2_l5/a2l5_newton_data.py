#!/usr/bin/env python3
"""Exact facet verification / exhaustion for the A2, ell=5 stage-one polytope.

This script has two independent jobs.

1. ``--verify-n1`` checks every listed stage-one primitive normal g exactly:
   - gcd(g)=1;
   - support value equals the Minkowski support function h_P(g);
   - the exposed Minkowski face has rank 9 in the 10-dimensional ambient
     exponent lattice.

2. ``--exhaust-n0`` and ``--exhaust-n1`` run the exact outer-vertex traversals.
   If H is cut out by the listed facet inequalities, then at each outer vertex
   x, with full active set A(x), it checks

       h_P(sum_{j in A(x)} g_j) = sum_{j in A(x)} h_P(g_j).

   Passing this identity at every vertex proves H=P, hence the facet list is
   exhaustive.  Checkpoint/restart is supported.
"""
from __future__ import annotations
import argparse, ast, csv, itertools, math, os, pickle, re
from collections import deque
from fractions import Fraction
from functools import reduce
from math import gcd
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.optimize import linprog

DIM = 10
HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
DEFAULT_N1_FACETS = DATA / "A2l5_N1_facets_1040.csv"
DEFAULT_M1 = DATA / "A2l5_M1_exact_data.csv"
DEFAULT_N0_FACETS = DATA / "A2l5_N0_facets_208.csv"
DEFAULT_N1_CHECKPOINT = DATA / "A2l5_N1_outer_bfs_checkpoint.pkl"
DEFAULT_N0_CHECKPOINT = DATA / "A2l5_N0_outer_bfs_checkpoint.pkl"


def dot(a, b):
    return sum(int(x) * int(y) for x, y in zip(a, b))


def primitive(v):
    v = tuple(int(x) for x in v)
    d = reduce(gcd, (abs(x) for x in v), 0)
    return tuple(x // d for x in v) if d else v


def parse_poly_support(text: str, rank: int = DIM):
    """Parse the exact F-polynomial text format; return exponent support only."""
    support = set()
    for raw in text.strip().split(" + "):
        raw = raw.strip()
        if not raw:
            continue
        exp = [0] * rank
        for fac in raw.split("*"):
            fac = fac.strip()
            m = re.fullmatch(r"y(\d+)(?:\^(\d+))?", fac)
            if m:
                i = int(m.group(1)) - 1
                a = int(m.group(2) or 1)
                if not (0 <= i < rank):
                    raise ValueError(f"bad variable {fac}")
                exp[i] += a
            else:
                int(fac)  # exact coefficient, irrelevant for support
        support.add(tuple(exp))
    return tuple(sorted(support))


def load_polytopes(path):
    polys = []
    with open(path, newline="") as f:
        for row in csv.DictReader(f):
            polys.append(parse_poly_support(row["F_polynomial"], DIM))
    if len(polys) != 208:
        raise ValueError(f"expected 208 stage-one summands, got {len(polys)}")
    return polys


def load_facets(path):
    rows = []
    with open(path, newline="") as f:
        for row in csv.DictReader(f):
            g = tuple(int(x) for x in ast.literal_eval(row["g"]))
            if len(g) != DIM:
                raise ValueError(f"bad g-vector length: {g}")
            rows.append((int(row["index"]), g, int(row["support_value"])))
    return rows


def support(g, polys):
    return sum(max(dot(g, p) for p in P) for P in polys)


def _rank_mod(rows, p, stop=9):
    """Row rank over F_p, with early stop."""
    if not rows:
        return 0
    A = [[int(x) % p for x in row] for row in rows]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c]), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p-2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(r+1, m):
            if A[i][c]:
                q = A[i][c]
                A[i] = [(u - q*v) % p for u, v in zip(A[i], A[r])]
        r += 1
        if r >= stop:
            return r
        if r == m:
            break
    return r


def exposed_face_rank(g, polys):
    diffs = []
    for P in polys:
        h = max(dot(g, p) for p in P)
        face = [p for p in P if dot(g, p) == h]
        if len(face) > 1:
            b = face[0]
            diffs.extend(tuple(x - y for x, y in zip(p, b)) for p in face[1:])
    if not diffs:
        return 0
    # Every difference is exactly orthogonal to nonzero g, so rational rank <= 9.
    # If rank is 9 modulo any prime, then rational rank >= 9, hence exactly 9.
    for p in (1000003, 1000033, 1000037):
        if _rank_mod(diffs, p, stop=DIM-1) == DIM-1:
            return DIM-1
    # Rare fallback for a direction whose every tested 9-minor vanishes mod p.
    return sp.Matrix(diffs).rank()


def verify_facets(facet_path, m1_path, out_path=None):
    facets = load_facets(facet_path)
    polys = load_polytopes(m1_path)
    if len(facets) != 1040:
        raise AssertionError(f"expected 1040 stage-one facets; got {len(facets)}")
    if len(set(i for i, _, _ in facets)) != len(facets):
        raise AssertionError("repeated facet index")
    seen = set()
    results = []
    for idx, g, h in facets:
        prim_ok = primitive(g) == g
        uniq_ok = g not in seen
        seen.add(g)
        true_h = support(g, polys)
        rank = exposed_face_rank(g, polys)
        ok = prim_ok and uniq_ok and true_h == h and rank == DIM - 1
        results.append((idx, g, h, true_h, rank, int(prim_ok), int(uniq_ok), int(ok)))
    bad = [r for r in results if not r[-1]]
    print(f"facets={len(facets)} unique={len(seen)} primitive={sum(r[5] for r in results)} "
          f"support_ok={sum(r[2]==r[3] for r in results)} rank9={sum(r[4]==9 for r in results)} bad={len(bad)}")
    if out_path:
        with open(out_path, "w", newline="") as f:
            w = csv.writer(f)
            w.writerow(["index", "g", "listed_support", "true_support", "face_rank", "primitive", "unique", "ok"])
            w.writerows(results)
    return not bad


def dot_frac(a, x):
    return sum(Fraction(ai) * xi for ai, xi in zip(a, x))


def active_indices(x, G, h):
    return tuple(i for i, (g, b) in enumerate(zip(G, h)) if dot_frac(g, x) == b)


def independent_rows(indices, G, target=DIM):
    chosen, M, rank = [], sp.zeros(0, DIM), 0
    for i in indices:
        N = M.col_join(sp.Matrix([G[i]]))
        r = N.rank()
        if r > rank:
            chosen, M, rank = chosen + [i], N, r
            if rank == target:
                break
    return tuple(chosen) if rank == target else None


def exactify_lp_vertex(xnum, G, h):
    A, hv = np.asarray(G, float), np.asarray(h, float)
    resid = np.abs(A @ np.asarray(xnum) - hv)
    for tol in (1e-8, 1e-7, 1e-6, 1e-5, 1e-4):
        cand = tuple(int(i) for i in np.where(resid <= tol)[0])
        inds = independent_rows(cand, G)
        if inds is None:
            continue
        M = sp.Matrix([G[i] for i in inds])
        bb = sp.Matrix([h[i] for i in inds])
        sol = M.inv() * bb
        x = tuple(Fraction(int(q.p), int(q.q)) for q in sol)
        if all(dot_frac(g, x) <= b for g, b in zip(G, h)):
            act = active_indices(x, G, h)
            if independent_rows(act, G) is not None:
                return x, act
    raise RuntimeError("could not exactify numeric LP vertex")


def starting_vertex(G, h):
    c = np.array([1, 3, 7, 13, 23, 37, 53, 71, 97, 127], float)
    r = linprog(-c, A_ub=np.asarray(G, float), b_ub=np.asarray(h, float),
                bounds=[(None, None)] * DIM, method="highs")
    if not r.success:
        raise RuntimeError("outer H is unbounded/infeasible: " + r.message)
    return exactify_lp_vertex(r.x, G, h)


def _primitive_fraction_vector(col):
    den = 1
    for q in col:
        den = sp.ilcm(den, int(q.q))
    a = [int(q * den) for q in col]
    d = reduce(gcd, (abs(x) for x in a), 0)
    return tuple(x // d for x in a) if d else tuple(a)


def tangent_rays_simple(active, G):
    if len(active) != DIM:
        return None
    A = sp.Matrix([G[i] for i in active])
    if A.det() == 0:
        return None
    Ai = A.inv()
    return tuple(_primitive_fraction_vector([-Ai[i, j] for i in range(DIM)]) for j in range(DIM))


def _null_vector_9x10(rows):
    A = [[Fraction(int(x), 1) for x in row] for row in rows]
    piv, rr = [], 0
    for col in range(DIM):
        p = next((i for i in range(rr, len(A)) if A[i][col]), None)
        if p is None:
            continue
        A[rr], A[p] = A[p], A[rr]
        q = A[rr][col]
        A[rr] = [x / q for x in A[rr]]
        for i in range(len(A)):
            if i != rr and A[i][col]:
                q = A[i][col]
                A[i] = [u - q * v for u, v in zip(A[i], A[rr])]
        piv.append(col)
        rr += 1
        if rr == len(A):
            break
    if rr != DIM - 1:
        return None
    free = next(j for j in range(DIM) if j not in piv)
    x = [Fraction(0) for _ in range(DIM)]
    x[free] = Fraction(1)
    for i, col in enumerate(piv):
        x[col] = -A[i][free]
    den = 1
    for q in x:
        den = math.lcm(den, q.denominator)
    z = [int(q * den) for q in x]
    d = reduce(gcd, (abs(v) for v in z), 0)
    return tuple(v // d for v in z) if d else tuple(z)


def tangent_rays(active, G):
    simple = tangent_rays_simple(active, G)
    if simple is not None:
        return simple
    rays = set()
    act = list(active)
    for comb in itertools.combinations(act, DIM - 1):
        z = _null_vector_9x10([G[i] for i in comb])
        if z is None:
            continue
        vals = [dot(G[i], z) for i in act]
        if all(q <= 0 for q in vals):
            d = z
        elif all(q >= 0 for q in vals):
            d = tuple(-x for x in z)
        else:
            continue
        rays.add(d)
    return tuple(sorted(rays))


def neighbor_along(x, d, G, h):
    best = None
    for g, b in zip(G, h):
        gd = dot(g, d)
        if gd <= 0:
            continue
        slack = Fraction(b) - dot_frac(g, x)
        if slack < 0:
            raise AssertionError("infeasible current vertex")
        lam = slack / Fraction(gd)
        if lam <= 0:
            continue
        if best is None or lam < best:
            best = lam
    if best is None:
        raise RuntimeError("unbounded tangent ray")
    y = tuple(xi + best * di for xi, di in zip(x, d))
    if not all(dot_frac(g, y) <= b for g, b in zip(G, h)):
        raise AssertionError("neighbor infeasible")
    return y


def save_checkpoint(path, seen, queue, processed):
    tmp = str(path) + ".tmp"
    with open(tmp, "wb") as f:
        pickle.dump({"seen": seen, "queue": list(queue), "processed": processed}, f, pickle.HIGHEST_PROTOCOL)
    os.replace(tmp, path)


def exhaust(facet_path, m1_path, checkpoint, gaps_path, fresh=False,
            checkpoint_every=250, max_vertices=0, quiet=False):
    facets = load_facets(facet_path)
    G = [g for _, g, _ in facets]
    h = [b for _, _, b in facets]
    polys = load_polytopes(m1_path)

    if Path(checkpoint).exists() and not fresh:
        st = pickle.load(open(checkpoint, "rb"))
        seen = st["seen"]
        queue = deque(st["queue"])
        processed = st["processed"]
        print(f"resume processed={processed} seen={len(seen)} queue={len(queue)}", flush=True)
    else:
        x, act = starting_vertex(G, h)
        seen, queue, processed = {x}, deque([x]), 0
        print(f"start active={len(act)}", flush=True)

    with open(gaps_path, "w", newline="") as gf:
        gw = csv.writer(gf)
        gw.writerow(["processed", "direction", "true_support", "outer_support", "gap", "active_count"])

        while queue and (not max_vertices or processed < max_vertices):
            x = queue.popleft()
            act = active_indices(x, G, h)
            if independent_rows(act, G) is None:
                raise AssertionError("nonvertex encountered")
            c = tuple(sum(G[i][j] for i in act) for j in range(DIM))
            rhs = sum(h[i] for i in act)
            lhs = support(c, polys)
            if Fraction(rhs) != dot_frac(c, x):
                raise AssertionError("active sum identity inconsistency")
            processed += 1
            if lhs != rhs:
                gw.writerow([processed, str(c), lhs, rhs, rhs - lhs, len(act)])
                print(f"EXACT_GAP processed={processed} gap={rhs-lhs} direction={c}", flush=True)
                save_checkpoint(checkpoint, seen, queue, processed)
                return 2
            for d in tangent_rays(act, G):
                y = neighbor_along(x, d, G, h)
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
            if processed % checkpoint_every == 0:
                save_checkpoint(checkpoint, seen, queue, processed)
                if not quiet:
                    print(f"processed={processed} seen={len(seen)} queue={len(queue)}", flush=True)

    save_checkpoint(checkpoint, seen, queue, processed)
    if not queue:
        print(f"COMPLETE queue=0 processed={processed} seen={len(seen)} gaps=0", flush=True)
        return 0
    print(f"PARTIAL processed={processed} seen={len(seen)} queue={len(queue)}", flush=True)
    return 1




def stage0_supports():
    """The 40 non-frozen KR supports for A2, ell=5, in the 10 root coordinates."""
    ELL=5
    def kr_support(node,start,end):
        k=end-start+1; out=set()
        for t in range(k+1):
            for q in range(t+1):
                v=[0]*(2*ELL); ok=True
                if node==1:
                    for j in range(t):
                        i=start+j
                        if not (1<=i<=ELL): ok=False; break
                        v[i-1]+=1
                    if ok:
                        for j in range(q):
                            i=start+j
                            if not (1<=i<=ELL): ok=False; break
                            v[ELL+i-1]+=1
                else:
                    for j in range(t):
                        i=start+j
                        if not (1<=i<=ELL): ok=False; break
                        v[ELL+i-1]+=1
                    if ok:
                        for j in range(q):
                            i=start-1+j
                            if not (1<=i<=ELL): ok=False; break
                            v[i-1]+=1
                if ok: out.add(tuple(v))
        return tuple(sorted(out))
    out=[]
    for node in (1,2):
        for start in range(ELL+1):
            for end in range(start,ELL+1):
                if start==0 and end==ELL: continue
                out.append(kr_support(node,start,end))
    if len(out)!=40: raise AssertionError(len(out))
    return out


def write_n0_facets(m1_path=DEFAULT_M1,out_path=DEFAULT_N0_FACETS):
    polys=stage0_supports(); rows=list(csv.DictReader(open(m1_path,newline="")))
    if len(rows)!=208: raise ValueError(f"expected 208 N0 facet variables, got {len(rows)}")
    out=[]
    for i,row in enumerate(rows):
        g=tuple(map(int,ast.literal_eval(row['g_vector'])))
        out.append((i,g,support(g,polys),exposed_face_rank(g,polys)))
    bad=[x for x in out if x[3]!=DIM-1]
    if bad: raise AssertionError(f"{len(bad)} N0 rows fail rank-9 facet test")
    with open(out_path,'w',newline='') as f:
        w=csv.writer(f); w.writerow(['index','g','support_value','face_rank'])
        for i,g,h,r in out:w.writerow([i,str(g),h,r])
    print(f"WROTE {out_path}: facets=208 rank9=208")
    return out


def verify_n0(facet_path=DEFAULT_N0_FACETS):
    facets=load_facets(facet_path); polys=stage0_supports(); seen=set(); bad=[]
    for idx,g,h in facets:
        ok=(primitive(g)==g and g not in seen and support(g,polys)==h and exposed_face_rank(g,polys)==DIM-1)
        seen.add(g)
        if not ok: bad.append((idx,g))
    if len(facets)!=208 or bad: raise AssertionError((len(facets),len(bad)))
    print('PASS N0 row certificates: facets=208 unique=208 support_ok=208 rank9=208')


def exact_coordinate_bounds(G,h):
 """Derive finite lower and upper bounds from the listed inequalities."""
 n=G.shape[1]; rows={tuple(map(int,g)):int(b) for g,b in zip(G,h)}
 lower=[]
 for i in range(n):
  g=tuple(-int(i==j) for j in range(n))
  if g not in rows:raise AssertionError(('missing lower bound',i))
  lower.append(Fraction(-rows[g]))
 upper={}
 for _ in range(n):
  for i in range(n):
   if i in upper:continue
   for g,b in rows.items():
    if g[i]>0 and all(a>=0 or j in upper for j,a in enumerate(g) if j!=i):
     upper[i]=(Fraction(b)-sum(a*(lower[j] if a>0 else upper[j]) for j,a in enumerate(g) if j!=i and a))/g[i]
     break
 if len(upper)!=n:raise AssertionError('could not certify boundedness')
 if any(lower[i]>upper[i] for i in range(n)):raise AssertionError('inconsistent bounds')
 print('PASS exact boundedness: coordinate lower and upper bounds',[(str(lower[i]),str(upper[i])) for i in range(n)],flush=True)


def exhaust_with_polys(facet_path,polys,checkpoint,gaps_path,fresh=False,checkpoint_every=250,max_vertices=0,quiet=False):
    facets=load_facets(facet_path); G=[g for _,g,_ in facets]; h=[b for _,_,b in facets]
    exact_coordinate_bounds(np.asarray(G,dtype=np.int64),np.asarray(h,dtype=np.int64))
    if Path(checkpoint).exists() and not fresh:
        st=pickle.load(open(checkpoint,'rb'));seen=st['seen'];queue=deque(st['queue']);processed=st['processed']
        print(f"resume processed={processed} seen={len(seen)} queue={len(queue)}",flush=True)
    else:
        x,act=starting_vertex(G,h);seen,queue,processed={x},deque([x]),0;print(f"start active={len(act)}",flush=True)
    with open(gaps_path,'w',newline='') as gf:
        gw=csv.writer(gf);gw.writerow(['processed','direction','true_support','outer_support','gap','active_count'])
        while queue and (not max_vertices or processed<max_vertices):
            x=queue.popleft();act=active_indices(x,G,h)
            if independent_rows(act,G) is None: raise AssertionError('nonvertex encountered')
            c=tuple(sum(G[i][j] for i in act) for j in range(DIM));rhs=sum(h[i] for i in act);lhs=support(c,polys);processed+=1
            if lhs!=rhs:
                gw.writerow([processed,str(c),lhs,rhs,rhs-lhs,len(act)]);save_checkpoint(checkpoint,seen,queue,processed)
                print(f"EXACT_GAP processed={processed} gap={rhs-lhs} direction={c}",flush=True);return 2
            for d in tangent_rays(act,G):
                y=neighbor_along(x,d,G,h)
                if y not in seen:seen.add(y);queue.append(y)
            if processed%checkpoint_every==0:
                save_checkpoint(checkpoint,seen,queue,processed)
                if not quiet:print(f"processed={processed} seen={len(seen)} queue={len(queue)}",flush=True)
    save_checkpoint(checkpoint,seen,queue,processed)
    if not queue:print(f"COMPLETE queue=0 processed={processed} seen={len(seen)} gaps=0",flush=True);return 0
    print(f"PARTIAL processed={processed} seen={len(seen)} queue={len(queue)}",flush=True);return 1


def main(argv=None):
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write-n0',action='store_true');ap.add_argument('--verify-n0',action='store_true');ap.add_argument('--verify-n1',action='store_true')
    ap.add_argument('--exhaust-n0',action='store_true');ap.add_argument('--exhaust-n1',action='store_true');ap.add_argument('--fresh',action='store_true')
    ap.add_argument('--checkpoint-every',type=int,default=250);ap.add_argument('--max-vertices',type=int,default=0);ap.add_argument('--quiet',action='store_true')
    a=ap.parse_args(argv)
    if not any((a.write_n0,a.verify_n0,a.verify_n1,a.exhaust_n0,a.exhaust_n1)):a.write_n0=a.verify_n0=a.verify_n1=True
    if a.write_n0:write_n0_facets()
    if a.verify_n0:verify_n0()
    if a.verify_n1:
        if not verify_facets(DEFAULT_N1_FACETS,DEFAULT_M1,DATA/'A2l5_N1_facet_row_verification.csv'):return 2
    if a.exhaust_n0:
        return exhaust_with_polys(DEFAULT_N0_FACETS,stage0_supports(),DEFAULT_N0_CHECKPOINT,DATA/'A2l5_N0_outer_bfs_gaps.csv',a.fresh,a.checkpoint_every,a.max_vertices,a.quiet)
    if a.exhaust_n1:
        return exhaust_with_polys(DEFAULT_N1_FACETS,load_polytopes(DEFAULT_M1),DEFAULT_N1_CHECKPOINT,DATA/'A2l5_N1_outer_bfs_gaps.csv',a.fresh,a.checkpoint_every,a.max_vertices,a.quiet)
    return 0
if __name__=='__main__': raise SystemExit(main())
