#!/usr/bin/env python3
"""Exact finite checks for Appendix A.2 and the height-zero case of Proposition 5.1.

Usage (Python 3.9 or later, standard library only):
    python3 verify.py
Find missing certificates (also requires NumPy and SciPy):
    python3 verify.py --rebuild
To regenerate all certificates, first move certificates.json.gz aside.
Run selected tasks while developing: --task NAME (repeatable).

data.json contains all matrices, words, permutations, parameterizations,
input inequalities, and failure tests. Indices in that file are one-based.
Each row (a, strict) means a.x >= 0, or a.x > 0 when strict is true.
All case splits, transformations, and certificate checks use integers.
The numerical solver in --rebuild only proposes certificates; every
discarded case has an exactly checked nonnegative integer certificate.
Missing certificates keep a case; invalid certificates stop the check.
An empty list of surviving cases proves the corresponding failure system
infeasible. This program does not verify the non-computational proofs.

The gzip file maps the SHA-256 of a canonical system to a sparse list of
[row index, positive integer multiplier]. Rows are sorted lexicographically
after dividing each form by its positive gcd, discarding 0 >= 0, and
merging duplicate rows (strict takes priority). A certificate sums to the
zero form and uses at least one strict row. These conditions are checked
against the actual rows, not against the digest alone.
"""

import argparse
import gzip
import hashlib
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def neg(a):
    return tuple(-x for x in a)


def mul(a, c):
    return tuple(c * x for x in a)


def primitive(a):
    a = tuple(a)
    g = math.gcd(*a)
    return tuple(x // g for x in a) if g else a


def canonical(rows):
    d = {}
    for a, strict in rows:
        a = primitive(a)
        if any(a) or strict:
            d[a] = d.get(a, False) or bool(strict)
    return tuple(sorted(d.items()))


def key(rows):
    return hashlib.sha256(repr(rows).encode('ascii')).hexdigest()


def trivial(rows):
    """Exact zero/opposite-row certificates, generated directly."""
    seen = {}
    for i, (a, strict) in enumerate(rows):
        if not any(a) and strict:
            return [(i, 1)]
        j = seen.get(neg(a))
        if j is not None and (strict or rows[j][1]):
            return [(j, 1), (i, 1)]
        seen[a] = i
    return None


def validate_certificate(rows, certificate):
    if not rows or not certificate:
        raise ValueError('Empty certificate or system')
    total = [0] * len(rows[0][0])
    positive = False
    seen = set()
    for i, c in certificate:
        if (type(i) is not int or type(c) is not int or c <= 0
                or not 0 <= i < len(rows) or i in seen):
            raise ValueError('Invalid certificate coefficient/index')
        seen.add(i)
        a, strict = rows[i]
        for j, v in enumerate(a):
            total[j] += c * v
        positive |= strict
    if any(total) or not positive:
        raise ValueError('Certificate does not give 0 > 0')


def rational_solution(A, b):
    """One exact solution; free variables set to zero."""
    n = len(A[0])
    aug = [[Fraction(x) for x in row] + [Fraction(v)]
           for row, v in zip(A, b)]
    pivots = []
    r = 0
    for c in range(n):
        p = next((p for p in range(r, len(aug)) if aug[p][c]), None)
        if p is None:
            continue
        aug[r], aug[p] = aug[p], aug[r]
        t = aug[r][c]
        aug[r] = [x / t for x in aug[r]]
        for p in range(len(aug)):
            if p != r and aug[p][c]:
                t = aug[p][c]
                aug[p] = [x - t * y for x, y in zip(aug[p], aug[r])]
        pivots.append(c)
        r += 1
        if r == len(aug):
            break
    if any(not any(row[:n]) and row[n] for row in aug):
        return None
    x = [Fraction(0)] * n
    for r, c in enumerate(pivots):
        x[c] = aug[r][-1]
    return x


class Pruner:
    def __init__(self, certificates, rebuild=False):
        self.certificates = certificates
        self.rebuild = rebuild
        self.cache = {}
        self.used = set()
        self.calls = self.discards = self.lp_calls = 0
        if rebuild:
            import numpy as np
            from scipy.optimize import linprog
            self.np, self.linprog = np, linprog

    def keep(self, rows):
        self.calls += 1
        rows = canonical(rows)
        old = self.cache.get(rows)
        if old is not None:
            return rows if old else None
        cert = trivial(rows)
        k = None
        if cert is None:
            k = key(rows)
            cert = self.certificates.get(k)
            if cert is not None:
                self.used.add(k)
        if cert is None and self.rebuild:
            cert = self.find_certificate(rows)
            if cert is not None:
                self.certificates[k] = cert
                self.used.add(k)
        if cert is not None:
            validate_certificate(rows, cert)
            self.discards += 1
            self.cache[rows] = False
            return None
        self.cache[rows] = True
        return rows

    def find_certificate(self, rows):
        if not rows or not any(s for a, s in rows):
            return None
        np = self.np
        M = np.array([a for a, s in rows], dtype=float)
        s = np.array([int(s) for a, s in rows], dtype=float)
        self.lp_calls += 1
        # Homogeneity: strict rows can simultaneously be scaled to >= 1.
        result = self.linprog(np.zeros(M.shape[1]), A_ub=-M, b_ub=-s,
                              bounds=[(None, None)] * M.shape[1], method='highs')
        if result.status != 2:
            # Keeping an uncertain or apparently feasible case is safe.
            return None
        result = self.linprog(np.ones(len(rows)),
                              A_eq=np.vstack([M.T, s]),
                              b_eq=np.array([0.] * M.shape[1] + [1.]),
                              bounds=(0, None), method='highs')
        if not result.success:
            return None
        support = [i for i, v in enumerate(result.x) if v > 1e-9]
        if not support:
            return None
        exact = rational_solution(
            [[rows[i][0][j] for i in support] for j in range(M.shape[1])]
            + [[int(rows[i][1]) for i in support]],
            [0] * M.shape[1] + [1])
        if exact is None or any(x < 0 for x in exact):
            return None
        den = math.lcm(*(x.denominator for x in exact))
        vals = [int(x * den) for x in exact]
        divisor = math.gcd(*vals)
        cert = [(i, v // divisor) for i, v in zip(support, vals) if v]
        validate_certificate(rows, cert)
        return cert


def mutate_matrix(B, k):
    return tuple(tuple(-B[i][j] if i == k or j == k else
                       B[i][j] + B[i][k] * max(B[k][j], 0)
                       + max(-B[i][k], 0) * B[k][j]
                       for j in range(len(B))) for i in range(len(B)))


def permutation(n, cycles):
    p = list(range(n))
    used = set()
    for cycle in cycles:
        if len(cycle) < 2 or any(k in used or not 1 <= k <= n for k in cycle):
            raise ValueError('Invalid permutation cycles')
        used.update(cycle)
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            p[a - 1] = b - 1
    return tuple(p)


def known_sign(f, rows):
    f = primitive(f)
    if not any(f):
        return 1
    d = dict(rows)
    if f in d:
        return 1
    if neg(f) in d:
        return -1
    # Nonnegative sums of coordinate inequalities suffice to fix a sign.
    positive = negative = True
    for j, c in enumerate(f):
        if c:
            e = tuple((1 if c > 0 else -1) if i == j else 0 for i in range(len(f)))
            positive &= e in d
            negative &= neg(e) in d
    return 1 if positive else -1 if negative else 0


def compile_word(B, word):
    ops = []
    for v in word:
        k = v - 1
        if not 0 <= k < len(B):
            raise ValueError('Invalid mutation vertex')
        ops.append(('mut', k, tuple(B[i][k] for i in range(len(B)))))
        B = mutate_matrix(B, k)
    return ops, B


def prepare(typ):
    B = tuple(tuple(r) for r in typ['matrix'])
    n = len(B)
    if not n or any(len(r) != n for r in B) or any(B[i][i] for i in range(n)):
        raise ValueError('Invalid exchange matrix')
    # Positive rational symmetrizer, with an independent starting value per component.
    d = {}
    for start in range(n):
        if start in d:
            continue
        d[start] = Fraction(1)
        todo = [start]
        while todo:
            i = todo.pop()
            for j in range(n):
                if B[i][j] or B[j][i]:
                    if B[i][j] * B[j][i] >= 0:
                        raise ValueError('Matrix is not skew-symmetrizable')
                    v = -d[i] * Fraction(B[i][j], B[j][i])
                    if j in d and d[j] != v:
                        raise ValueError('Inconsistent symmetrizer')
                    if j not in d:
                        d[j] = v
                        todo.append(j)
    out = {}
    for entry in typ.get('regions', []):
        out[entry['name']] = compile_word(B, entry['word'])[0]
    for entry in typ.get('loops', []):
        ops, end = compile_word(B, entry['word'])
        p = permutation(n, entry.get('cycles', []))
        if tuple(tuple(end[p[i]][p[j]] for j in range(n)) for i in range(n)) != B:
            raise ValueError('Mutation loop does not return the exchange matrix: ' + str(entry))
        out[entry['name']] = ops + [('perm', p)]
    return out


def apply_ops(states, ops, pruner):
    for op in ops:
        if op[0] == 'perm':
            states = [(r, tuple(x[i] for i in op[1])) for r, x in states]
            continue
        _, k, column = op
        new = []
        for rows, x in states:
            f = x[k]
            sign = known_sign(f, rows)
            for branch in ([sign] if sign else [1, -1]):
                r = rows if sign else pruner.keep(rows + ((f if branch > 0 else neg(f), branch < 0),))
                if r is not None:
                    y = tuple(neg(f) if j == k else add(a, mul(f, max(branch * column[j], 0)))
                              for j, a in enumerate(x))
                    new.append((r, y))
        states = new
        if not states:
            break
    return states


def heights(rows, x, typ, pruner):
    h = tuple(sum(x[k - 1][i] for k in typ['linear_height']) for i in range(len(x[0])))
    states = [(rows, h)]
    for u, v in typ['arms']:
        s = add(x[u - 1], x[v - 1])
        fs = [s, neg(s), add(x[u - 1], neg(x[v - 1]))]
        new = []
        for r, h in states:
            for i, f in enumerate(fs):
                cond = tuple((add(f, neg(g)), j < i) for j, g in enumerate(fs) if j != i)
                rr = pruner.keep(r + cond)
                if rr is not None:
                    new.append((rr, add(h, f)))
        states = new
    return states


def apply_test(regions, test, task, typ, ops, pruner):
    x0 = tuple(tuple(a) for a in task['input'])
    states = apply_ops([(r, x0) for r in regions], ops[test['map']], pruner)
    survivors = set()
    for rows, x in states:
        kind = test['kind']
        candidates = []
        if kind == 'negative':
            candidates = [rows + ((neg(x[test['coordinate'] - 1]), True),)]
        elif kind == 'outside_orthant':
            prefix = rows
            for f in x:
                candidates.append(prefix + ((neg(f), True),))
                prefix += ((f, False),)
        elif kind == 'height':
            if 'negative_coordinate' in test:
                rows = pruner.keep(rows + ((neg(x[test['negative_coordinate'] - 1]), True),))
                if rows is None:
                    continue
            for r, h in heights(rows, x, typ, pruner):
                cond = [(add(h, neg(task['input_height'])), False)]
                candidates.append(r + tuple(cond))
        else:
            raise ValueError('Unknown test kind: ' + kind)
        for candidate in candidates:
            r = pruner.keep(candidate)
            if r is not None:
                survivors.add(r)
    return sorted(survivors)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--rebuild', action='store_true')
    parser.add_argument('--task', action='append', help='run only a named task')
    parser.add_argument('--verbose', action='store_true')
    args = parser.parse_args()
    raw = (HERE / 'data.json').read_bytes()
    data = json.loads(raw)
    digest = hashlib.sha256(raw).hexdigest()
    certpath = HERE / 'certificates.json.gz'
    certificates = {}
    if certpath.exists():
        with gzip.open(certpath, 'rt', encoding='utf-8') as f:
            bundle = json.load(f)
        if bundle['format'] != 1 or bundle['data_sha256'] != digest:
            raise ValueError('Certificate data hash/format mismatch')
        certificates = bundle['certificates']
    elif not args.rebuild:
        raise ValueError('certificates.json.gz is missing; use --rebuild to create it')
    ops = {name: prepare(typ) for name, typ in data['types'].items()}
    tasks = data['tasks']
    if args.task:
        missing = set(args.task) - {t['name'] for t in tasks}
        if missing:
            raise ValueError('Unknown task(s): ' + ', '.join(sorted(missing)))
        tasks = [t for t in tasks if t['name'] in args.task]
    start = time.monotonic()
    pruner = Pruner(certificates, args.rebuild)
    failures = []
    for task in tasks:
        t0 = time.monotonic()
        pruner.cache.clear()
        initial = pruner.keep(tuple((tuple(c['form']), c['strict']) for c in task['conditions']))
        regions = [] if initial is None else [initial]
        for test in task['tests']:
            regions = apply_test(regions, test, task, data['types'][task['type']], ops[task['type']], pruner)
            if args.verbose:
                print(task['name'], test['name'], 'remaining:', len(regions), flush=True)
            if not regions:
                break
        ok = not regions
        print(('PASS' if ok else 'FAIL') + ' ' + task['name'] + ' (%.2fs)' % (time.monotonic() - t0), flush=True)
        if not ok:
            failures.append(task['name'])
            # A surviving system is a diagnostic, not necessarily a feasible counterexample.
            (HERE / 'survivor.json').write_text(json.dumps({'task':task['name'], 'rows':regions[0]}, indent=2) + '\n')
        if args.rebuild:
            bundle = {'format': 1, 'data_sha256': digest, 'certificates': certificates}
            with gzip.GzipFile(filename=str(certpath), mode='wb', mtime=0) as f:
                f.write(json.dumps(bundle, sort_keys=True, separators=(',', ':')).encode('utf-8'))
    print('%d/%d tasks passed; %d stored certificates used; %.2fs.' %
          (len(tasks) - len(failures), len(tasks), len(pruner.used), time.monotonic() - start), flush=True)
    if args.rebuild:
        print('%d numerical feasibility searches; all discarded cases checked exactly.' % pruner.lp_calls)
    if failures:
        print('Unresolved tasks: ' + ', '.join(failures), file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (ValueError, KeyError, IndexError) as error:
        print('ERROR: ' + str(error), file=sys.stderr)
        sys.exit(2)
