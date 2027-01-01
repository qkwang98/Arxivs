"""Finite algebra checks for Appendix C. Python 3.9+ with SymPy.
Kept separate from any conjectural identification of filtrations.
Run without -O and keep HitchinLanglands_check_v4.py alongside.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, factorial, gcd, prod
from random import Random
from sympy import Matrix, Poly, diff, expand, symbols, zeros, eye, Rational
from HitchinLanglands_check_v4 import reflected


def falling(x, r):
    return prod(x-j for j in range(r))


def block_tests():
    # Evaluate t B t^{-1} M on monomials in two ways: by acting
    # in that order, and by using the coefficient formula (C.6).
    rng = Random(261214024)
    cases = 0
    for n in range(2,11):
        for k in range(1,n):
            d = n-k
            for _ in range(5):
                a = [1]+[rng.randrange(-5,6) for i in range(d)]
                beta = [[1],[-a[1]]] + [[rng.randrange(-4,5) for m in range(k+2)]
                                         for v in range(2,k+1)]
                coeff = [Counter() for j in range(n+1)]
                for i,aa in enumerate(a):
                    for v,bv in enumerate(beta):
                        for z,b in enumerate(bv):
                            for e in range(k-v+1):
                                coeff[i+v+e][z-e] += aa*b*(-1)**e*falling(k-v,e)
                assert coeff[1][-1] == -k and coeff[1][0] == 0
                for i in range(1,d+1):
                    assert coeff[k+i][-k] == a[i]*(-1)**k*factorial(k)
                for r in range(n+2):
                    lhs, rhs = Counter(),Counter()
                    for i,aa in enumerate(a):
                        deg = r-(d-i)-1
                        for v,bv in enumerate(beta):
                            for z,b in enumerate(bv):
                                lhs[deg-(k-v)+1+z] += aa*falling(r,d-i)*b*falling(deg,k-v)
                    for j,f in enumerate(coeff):
                        for z,b in f.items():
                            rhs[z+r-n+j] += b*falling(r,n-j)
                    assert {x:y for x,y in lhs.items() if y} == {x:y for x,y in rhs.items() if y}
                    cases += 1
    print("Block operator tests on Laurent monomials:",cases)


def rank_three():
    t,c,a,b,d,e,z,u,v = symbols("t c a b d e z u v")
    v2 = -4/(3*t**2)+c/t+d+e*t
    v3 = 16/(27*t**3)+a/t**2+b/t+z
    h = -Rational(1,3)/t
    R2 = expand(v2+3*diff(h,t)+3*h**2)
    R3 = expand(v3+h*v2+diff(h,t,2)+3*h*diff(h,t)+h**3)
    assert expand(R2-(c/t+d+e*t)) == 0
    assert expand(R3-((a-c/3)/t**2+(b-d/3)/t+z-e/3)) == 0
    A = -d-c**2
    r3 = expand(R3.subs({a:c/3,b:-c**2-2*d/3}) - (-A*(c-1/t)))
    assert expand(r3+c**3+c*d+e/3-z)==0
    companion = Matrix([[0,0,-v],[1,0,-u],[0,1,0]])
    assert companion.charpoly(t).as_expr()==t**3+u*t+v
    assert Poly(t**3+u*t+v,t).discriminant()==-4*u**3-27*v**2
    C = companion.subs({u:-3,v:2})
    assert (C-eye(3)).rank()==2 and ((C-eye(3))**2).rank()==1
    C = companion.subs({u:0,v:0})
    assert C**3==zeros(3) and (C**2).rank()==1
    print("Cubic, cusp and double/triple companion blocks verified.")


def grassmann():
    u,z = symbols("u z")
    factors = roots = 0
    for n in range(2,10):
        for k in range(1,n):
            hist = Counter()
            for subset in combinations(range(n),k):
                hist[sum(subset)-k*(k-1)//2] += 1
                # Roots 0, ..., n-1 translated to have sum zero.
                P = prod(z-(2*i-n+1) for i in range(n) if i not in subset)
                Q = prod(z-(2*i-n+1) for i in subset)
                assert expand(P*Q-prod(z-(2*i-n+1) for i in range(n)))==0
                assert Poly(P,z).gcd(Poly(Q,z)).degree()==0
                factors += 1
            h = sum(v*u**i for i,v in hist.items())
            assert expand(h*prod(1-u**i for i in range(1,k+1))
                          -prod(1-u**(n-k+i) for i in range(1,k+1)))==0
            assert sum(hist.values())==comb(n,k)
            for r in range(n):
                order = n//gcd(n,r)
                actual = sum({(i+r)%n for i in S}==set(S)
                             for S in combinations(range(n),k))
                expected = 0 if k%order else comb(n//order,k//order)
                assert actual == expected
                roots += 1
    print("Simple monic factorisations:",factors,"and rotation counts:",roots)
    for ks in ((2,), (1,1)):
        space = set(product(*(list(combinations(range(6),i)) for i in ks)))
        orbits = []
        while space:
            a = next(iter(space))
            orbit = {tuple(tuple(sorted((v+r)%6 for v in sub)) for sub in a)
                     for r in range(6)}
            space -= orbit
            orbits.append(len(orbit))
        assert sorted(orbits) == ([3,6,6] if ks==(2,) else [6]*6)
        print("Rank six",ks,sorted(orbits))


def matrices():
    # In a nonzero local factor compute a square root coefficient by
    # coefficient, including both signs. Check the actual Jordan matrices.
    tests = 0
    for h in range(1,9):
        J = zeros(h)
        for i in range(h-1):
            J[i,i+1] = 1
        for first in (-3,-2,-1,1,2,3):
            series = [Rational(first)]
            for i in range(1,h):
                tail = sum(series[j]*series[i-j] for j in range(1,i))
                series.append((int(i==1)-tail)/(2*series[0]))
            X = sum((coef*J**j for j,coef in enumerate(series)),zeros(h))
            assert X*X == first**2*eye(h)+J
            tests += 1
    for r in range(2,9):
        X = zeros(r)
        X[0,1] = 7
        assert X*X == zeros(r)
    print("Nonzero Jordan-block square roots:",tests)


def invariant_series():
    u = symbols("u")
    for n,g in ((3,2),(3,3),(4,2),(5,2)):
        m = n-1
        T = 2*m*(g-1)-1
        seq = Counter()
        for word in product(range(n),repeat=T):
            if sum(word)%m:
                continue
            lead = next((i for i in word if i),0)
            seq[sum(word)+int(bool(lead))-lead] += 1
        N = T+g
        ln = sum(u**i for i in range(n))
        lm = ln-u**m
        G = expand(sum(v*u**i for i,v in seq.items())*ln**g)
        assert expand(G*lm-ln**N-(lm-1)*ln**g)==0
        assert G.subs(u,1)==reflected(n,g,g)
        assert G.coeff(u,1)==N
        if n==3 and g==2:
            assert [G.coeff(u,i) for i in range(10)]==[1,5,12,21,26,26,19,11,4,1]
        print("First-wall invariant count",n,g,int(G.subs(u,1)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    block_tests()
    rank_three()
    grassmann()
    invariant_series()
    matrices()
    print("All checks passed.")

