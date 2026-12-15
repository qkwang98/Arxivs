"""Exact verifier for the Q6 countertest of the supplement [S2], Section 3:
the universal fibre-image bound (37) fails on the
exponent-six complete-quadrangle cone (Theorem 3.1 of [S2]).

Run: python3 /absolute/path/to/supplement_certificates/verify_q6.py
Dependency: sympy (rational polynomial linear algebra only).
The fixed matching certificates are verified by integer inequalities;
no random search, floating-point rank, SciPy, or pickle is used.

Checked here (exact arithmetic): the cohomology tables of tH and tH+J
(integer (-1)-curve method; the row t=-1 of tH, Serre dual to t=5, is
not recomputed); the 22 section characters of H; the
nonzero H^1 multiplication entries for t=-1..2 (O_P1(-1) chains); the
four weighted-matching certificates (ranks 15, 288, 585, 534); the Hall
certificate (kernel >= 12 in degree two, so k(M_J) = 216 + 12 = 228);
the six-generator spans in degrees 0..6; the final rational identity.
Not checked here: the proofs in [S2] (6-regularity, genericity,
completion, local duality, Lemma 3.2), smoothness at the 15 crossings,
the Riemann-Roch polynomials, the Hilbert numerator, the
one-dimensionality of the nonzero H^1 eigenspaces of tH and of 3H+J,
and the entry counts 240, 3546, 5604, 2748.

Names: R, M_A and kappa(M_A) in this file, the JSON file names and the
printed output denote B, M_J and k(M_J) of [S2].
Project: Cristian Anghel and Filip Chindea, IMAR.
"""
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, product
from math import factorial
from pathlib import Path
import json
import sympy as sp

if not __debug__:
    raise SystemExit('Run this verifier without -O: its exact checks require assertions.')

ROOT = Path(__file__).resolve().parent
EDGES = tuple(combinations(range(4), 2))
CHARS = tuple(product(range(6), repeat=5))
CURVES = tuple((1, tuple(int(p in edge) for p in range(4))) for edge in EDGES)
CURVES += tuple((0, tuple(-int(p == q) for p in range(4))) for q in range(4))

@lru_cache(None)
def h0(d, ms):
    """Remove fixed (-1)-curves on Bl_4 P2, then use nef vanishing + RR."""
    ms = list(ms)
    while d >= 0:
        ms = [max(0, x) for x in ms]
        pair = next(((i, j) for i, j in EDGES if ms[i] + ms[j] > d), None)
        if pair is None:
            return 1 + (d*d + 3*d - sum(x*x+x for x in ms)) // 2
        i, j = pair
        fixed = ms[i] + ms[j] - d
        d -= fixed
        ms[i] -= fixed
        ms[j] -= fixed
    return 0

@lru_cache(None)
def cohom(D):
    d, ms = D
    z = h0(d, ms)
    w = h0(-3-d, tuple(-1-x for x in ms))
    chi = 1 + (d*d+3*d-sum(x*x+x for x in ms)) // 2
    assert z + w >= chi
    return z, z+w-chi, w

def actual(t, a, k=0):
    aa = tuple(a) + (-sum(a),)
    d = (3*t+k+aa[5]) // 6
    fs = tuple(((3*t+k)*int(p in EDGES[5])-t
                + sum(aa[i] for i, edge in enumerate(EDGES) if p in edge)) // 6
               for p in range(4))
    return d, fs

def divisor(t, a, k=0):
    d, fs = actual(t, a, k)
    return d, tuple(d*int(p in EDGES[5])-fs[p] for p in range(4))

def add(D, E):
    return D[0]+E[0], tuple(x+y for x, y in zip(D[1], E[1]))

@lru_cache(None)
def iso_path(D, multiplicities):
    """An ordering with each restriction O_{P1}(-1) certifies H1 isomorphism."""
    if cohom(D) != (0, 1, 0):
        return False
    if not any(multiplicities):
        return True
    for i, count in enumerate(multiplicities):
        if count:
            rest = list(multiplicities)
            rest[i] -= 1
            if iso_path(add(D, CURVES[i]), tuple(rest)):
                return True
    return False

def morph(t, a, c, k=1):
    b = tuple((x+y) % 6 for x, y in zip(a, c))
    carry = tuple((x+y) // 6 for x, y in zip(a, c))
    ds, fs = actual(t, a, k)
    dt, ft = actual(t+1, b, k)
    mult = list(carry) + [dt-ds-sum(carry)]
    mult += [ft[p]-fs[p] + sum(carry[i]*(int(p in EDGES[i])-int(p in EDGES[5]))
                                for i in range(5)) for p in range(4)]
    assert min(mult) >= 0
    end = divisor(t, a, k)
    for i, count in enumerate(mult):
        for _ in range(count):
            end = add(end, CURVES[i])
    assert end == divisor(t+1, b, k)
    return b, tuple(mult)

def check_cohomology():
    expected = {
        0: {0:(1,50,1975), 1:(22,370,654), 2:(158,550,158),
            3:(654,370,22), 4:(1975,50,1), 5:(4626,0,0), 6:(8406,0,0)},
        1: {-1:(0,15,2805), 0:(6,288,1020), 1:(72,585,279),
            2:(372,546,48), 3:(1275,216,3), 4:(3330,0,0),
            5:(6678,0,0), 6:(11106,0,0)}
    }
    for k, table in expected.items():
        for t, exp in table.items():
            types = Counter(divisor(t, a, k) for a in CHARS)
            got = tuple(sum(n*cohom(D)[j] for D, n in types.items()) for j in range(3))
            assert got == exp, (k, t, got, exp)
            print('cohomology', 'R' if k == 0 else 'M_A', t, got)
    print('h(R)=1390; a1(R)>=50+(370-3*50)=270')

def check_ranks():
    data = json.loads((ROOT/'q6_MA_tropical_certificates.json').read_text())
    sections = tuple(tuple(c) for c in data['sections'])
    actual_sections = tuple(c for c in CHARS if cohom(divisor(1,c))[0])
    assert sections == actual_sections and len(sections) == 22
    assert all(actual(1,c) == (0,(0,0,0,0)) for c in sections)
    h1 = {t: {a for a in CHARS if cohom(divisor(t,a,1))[1]}
          for t in range(-1,5)}
    support = {}
    for t in range(-1,3):
        for a in h1[t]:
            assert cohom(divisor(t,a,1)) == (0,1,0)
            for label,c in enumerate(sections):
                b, mult = morph(t,a,c)
                if b in h1[t+1]:
                    assert iso_path(divisor(t,a,1), mult), (t,a,c)
                    support[t,a,b] = label
    ranks = []
    for cert in data['certificates']:
        t, N = cert['t'], cert['rank']
        cols = [tuple(a) for a in cert['columns']]
        rows = [(j,tuple(b)) for j,b in cert['rows']]
        weights, potentials = cert['weights'], cert['potentials']
        assert len(cols)==len(rows)==len(potentials)==N
        assert len(set(cols))==len(set(rows))==N
        assert all(a in h1[t] for a in cols)
        assert all(0<=j<3 and b in h1[t+1] for j,b in rows)
        assert (len(h1[t]),len(h1[t+1])) == (cert['source_dimension'],cert['target_dimension'])
        adjacency = [[] for _ in range(N)]
        indegree = [0]*N
        for i,(copy,b) in enumerate(rows):
            diagonal = weights[copy*22 + support[t,cols[i],b]]
            for j,a in enumerate(cols):
                label = support.get((t,a,b))
                if label is None:
                    continue
                delta = weights[copy*22+label]-diagonal
                assert potentials[j] >= potentials[i]+delta
                if i!=j and potentials[j]==potentials[i]+delta:
                    adjacency[i].append(j)
                    indegree[j] += 1
        queue=deque(i for i in range(N) if indegree[i]==0)
        visited=0
        while queue:
            i=queue.popleft(); visited+=1
            for j in adjacency[i]:
                indegree[j]-=1
                if indegree[j]==0: queue.append(j)
        assert visited==N, 'tight directed graph contains a cycle'
        ranks.append(N)
        print('unique maximal-weight minor',t,N)
    assert ranks==[15,288,585,534]
    hall=json.loads((ROOT/'q6_MA_Hall_certificate.json').read_text())
    sources={tuple(a) for a in hall['source_characters']}
    assert len(sources)==30 and sources <= h1[2]
    neighbors={(j,b) for a in sources for b in h1[3]
               if (2,a,b) in support for j in range(3)}
    recorded={(j,tuple(b)) for j,b in hall['neighbor_rows']}
    assert neighbors==recorded and len(neighbors)==18
    assert len(sources)-len(neighbors)==hall['deficiency']==12
    print('Hall deficiency 30-18=12; generic kappa(M_A)=216+12=228')

x,y,z=sp.symbols('x y z')
LINES=(z,y,y-z,x,x-z,x-y)

@lru_cache(None)
def polynomial_basis(d, ms):
    if d<0: return ()
    mm=tuple(max(v,0) for v in ms)
    mons=[(i,j,d-i-j) for i in range(d+1) for j in range(d-i+1)
          if d-i>=mm[0] and d-j>=mm[1] and i+j>=mm[2]]
    if not mons: return ()
    rows=[[0 if i<p or j<q else factorial(i)//factorial(i-p)*factorial(j)//factorial(j-q)
           for i,j,k in mons] for p in range(mm[3]) for q in range(mm[3]-p)]
    if not rows:
        basis=tuple(x**i*y**j*z**k for i,j,k in mons)
    else:
        basis=tuple(sp.expand(sum(v*x**i*y**j*z**k for v,(i,j,k) in zip(vec,mons)))
                    for vec in sp.Matrix(rows).nullspace())
    assert len(basis)==h0(d,ms)
    return basis

@lru_cache(None)
def span_rank(d, mt, inputs):
    polys=[sp.Poly(p*(LINES[idx] if idx>=0 else 1),x,y,z)
           for ds,ms,idx in inputs for p in polynomial_basis(ds,ms)]
    if not polys: return 0
    # Check actual target membership, not merely equality of span dimensions.
    mm=tuple(max(v,0) for v in mt)
    for poly in polys:
        terms=poly.terms()
        assert all(i+j+k==d and d-i>=mm[0] and d-j>=mm[1] and i+j>=mm[2]
                   for (i,j,k),coeff in terms)
        for p in range(mm[3]):
            for q in range(mm[3]-p):
                val=sum(coeff*(factorial(i)//factorial(i-p))*(factorial(j)//factorial(j-q))
                        for (i,j,k),coeff in terms if i>=p and j>=q)
                assert val==0
    mons=[(i,j,d-i-j) for i in range(d+1) for j in range(d-i+1)]
    return sp.Matrix([[p.coeff_monomial(mon) for p in polys] for mon in mons]).rank()

def check_generation():
    sections=[(0,)*5]+[tuple(int(i==j) for i in range(5)) for j in range(5)]
    for t, expected in enumerate([6,72,372,1275,3330,6678,11106]):
        total=0
        for b in CHARS:
            dt,mt=divisor(t,b,1); target=h0(dt,mt)
            if not target: continue
            inputs=[]
            for c in sections:
                a=tuple((bb-cc)%6 for bb,cc in zip(b,c))
                ds,ms=divisor(t,a)
                if not h0(ds,ms): continue
                carry=tuple((av+cv)//6 for av,cv in zip(a,c))
                nums=list(carry)+[dt-ds-sum(carry)]
                assert min(nums)>=0 and sum(nums)<=1
                idx=next((i for i,v in enumerate(nums) if v),-1)
                inputs.append((ds,ms,idx))
            assert span_rank(dt,mt,tuple(inputs))==target, (t,b)
            total+=target
        assert total==expected
        print('six-generator multiplication surjective in degree',t,'dimension',total)
    print('6-regularity extends generation to all higher degrees (see proof).')

if __name__=='__main__':
    check_cohomology()
    check_ranks()
    check_generation()
    assert sp.Rational(1074*270,1079)-228 == sp.Rational(43968,1079)
    print('PASS. The proposed universal bound C<Ccrit fails on Q6.')
