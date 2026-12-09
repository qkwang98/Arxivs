"""Check the 65 certificate rows by a second implementation of Brundan's
canonical-basis construction (Super category O, §3). Standard-library Python 3.

This version bumps the dual side first, uses elementary Chevalley operators
before exact quantum-factorial division, and uses no alphabet truncation.
"""
import argparse
import json
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path

ONE = {0: 1}

def add_multiple(destination, source, multiple=1, shift=0):
    """Add multiple * q^shift * source to a sparse Laurent polynomial."""
    for degree, coefficient in source.items():
        exponent = degree + shift
        updated = destination.get(exponent, 0) + multiple * coefficient
        if updated:
            destination[exponent] = updated
        else:
            destination.pop(exponent, None)

def accumulate(vector, word, polynomial, multiple=1, shift=0):
    target = vector.setdefault(word, {})
    add_multiple(target, polynomial, multiple, shift)
    if not target:
        del vector[word]

def divide_quantum_integer(polynomial, r):
    """Exact Laurent division by [r] = q^(r-1) + ... + q^(1-r)."""
    if r == 1:
        return polynomial
    bottom = min(polynomial)
    remainder = polynomial.copy()
    answer = {}
    while remainder:
        top = max(remainder)
        coefficient = remainder[top]
        quotient_exponent = top - (r - 1)
        if quotient_exponent < bottom + r - 1:
            raise ArithmeticError(f'Nonexact division by [{r}]')
        answer[quotient_exponent] = coefficient
        for index in range(r):
            degree = top - 2 * index
            delta = remainder.get(degree, 0) - coefficient
            if delta:
                remainder[degree] = delta
            else:
                remainder.pop(degree, None)
    return answer

def chevalley_once(vector, m, a, is_e):
    result = {}
    for word, polynomial in vector.items():
        weights = [(int(x == a) - int(x == a + 1)) * (1 if j < m else -1)
                   for j, x in enumerate(word)]
        for j, x in enumerate(word):
            lower = is_e == (j < m)
            if x != (a + 1 if lower else a):
                continue
            updated = word[:j] + ((a if lower else a+1),) + word[j+1:]
            power = -sum(weights[:j]) if is_e else sum(weights[j+1:])
            accumulate(result, updated, polynomial, shift=power)
    return result

def divided_power(vector, m, a, is_e, order):
    for _ in range(order):
        vector = chevalley_once(vector, m, a, is_e)
    for r in range(2, order+1):
        vector = {word: divide_quantum_integer(poly, r)
                  for word, poly in vector.items()}
    return vector

def hecke(vector, m, j):
    result = {}
    for word, polynomial in vector.items():
        a, b = word[j:j+2]
        if a == b:
            for exponent in (-1,1):
                accumulate(result, word, polynomial, shift=exponent)
        else:
            accumulate(result, word[:j]+(b,a)+word[j+2:], polynomial)
            exponent = 1 if ((a>b) == (j<m)) else -1
            accumulate(result, word, polynomial, shift=exponent)
    return result

def dominates(g, f, m):
    """Signed prefix sums for every threshold where the step function changes."""
    for h in set(g + f):
        diff = 0
        for j, (y, x) in enumerate(zip(g, f)):
            diff += (1 if j<m else -1) * (int(y>=h) - int(x>=h))
            if diff < 0:
                return False
        if diff:
            return False
    return True

def height(word, m):
    # Summing signed prefix sums over all positions and thresholds gives
    # this height up to a common constant. It strictly increases in Bruhat order.
    return sum((len(word)-j)*(1 if j<m else -1)*x for j,x in enumerate(word))

def basis_engine(m):
    @lru_cache(maxsize=None)
    def basis(word):
        left, right = list(word[:m]), list(word[m:])
        common = set(left).intersection(right)
        if common:
            label = max(common)
            positions = right
            is_e = False
            steps = []
            while label in positions:
                counts = Counter(positions)
                end = label
                while end in counts:
                    end += 1
                for j,x in enumerate(positions):
                    if label <= x < end:
                        positions[j] += 1
                steps.extend((index,is_e,counts[index]) for index in range(label,end))
                label = end
                is_e = not is_e
                positions = left if is_e else right
            vector = basis(tuple(left + right))
            for index, is_e, order in steps:
                vector = divided_power(vector,m,index,is_e,order)
        else:
            swaps = [j for j in range(len(word)-1)
                     if (j < m-1 and word[j]<word[j+1]) or
                        (j >= m and word[j]>word[j+1])]
            if not swaps:
                return {word:ONE}
            j=swaps[-1]
            switched=word[:j]+(word[j+1],word[j])+word[j+2:]
            vector=hecke(basis(switched),m,j)
        while True:
            assert vector.get(word)==ONE
            assert all(dominates(u, word, m) for u in vector)
            bad=[u for u,p in vector.items() if u!=word and min(p)<=0]
            if not bad:
                return vector
            lowest=min(bad,key=lambda u:(height(u,m),u))
            symmetric={}
            for d,c in vector[lowest].items():
                if d<=0:
                    symmetric[d]=symmetric[-d]=c
            for u,poly in basis(lowest).items():
                for d,c in symmetric.items():
                    accumulate(vector,u,poly,multiple=-c,shift=d)
    return basis

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path)
    args=parser.parse_args()
    data=json.loads(args.certificate.read_text())
    source, target = tuple(data['source']), tuple(data['target'])
    rank = data['even_positions']
    letters = range(min(source+target), max(source+target)+1)
    interval = {w for w in product(letters, repeat=len(source))
                if dominates(w,source,rank) and dominates(target,w,rank)}
    labels = {tuple(node['label']) for node in data['nodes']}
    if interval != labels:
        raise ValueError('The stored labels differ from the full Bruhat interval.')
    print(f'Bruhat interval: {len(interval)} labels among {len(letters)**len(source)} tuples.')
    rows=[node for node in data['nodes'] if node['row'] is not None]
    basis=basis_engine(data['even_positions'])
    total=0
    for node in rows:
        word=tuple(node['label'])
        expected={tuple(entry['label']): dict(entry['D']) for entry in node['row']}
        actual=basis(word)
        if actual!=expected:
            raise ValueError(f'Canonical row mismatch at {word}')
        total+=len(actual)
    print(f'{len(rows)} complete canonical rows matched ({total} monomial labels).')
    print(f'{basis.cache_info().currsize} canonical vectors constructed without alphabet truncation.')

if __name__=='__main__':
    main()
