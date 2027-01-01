"""Exact checks of the prime-adic strict and weak flag-count formulas.

Use Python 3.10 or later without optimisation. The script is standalone.
Computations use integers, including the harmonic units modulo powers.
"""
from functools import lru_cache
from math import comb


def val(x, ell):
    if x == 0:
        return float("inf")
    a = 0
    while x % ell == 0:
        x //= ell
        a += 1
    return a


def exact(x, y):
    q, r = divmod(x, y)
    assert not r
    return q


@lru_cache(None)
def divisors(n):
    return tuple(i for i in range(1, n+1) if n%i == 0)


@lru_cache(None)
def mu(n):
    return 1 if n == 1 else -sum(mu(d) for d in divisors(n) if d < n)


@lru_cache(None)
def B(t, n):
    return comb((t+1)*n-1, n-1)


@lru_cache(None)
def D(t, n):
    return exact(sum(mu(n//d)*B(t, d) for d in divisors(n)), n*n)


@lru_cache(None)
def harmonic(ell, a, prec):
    L = ell**a
    den = 2*L
    mod = ell**prec
    scale = ell**val(den, ell)
    h = sum(pow(i, -2, mod*scale) for i in range(1,L) if i%ell)
    return exact(-h * ell**val(12, ell), scale) * pow(den//scale,-1,mod) % mod


@lru_cache(None)
def psi(t, ell, a, m):
    # B(ell^(a-1) r) represents B_infinity(r) modulo ell^a.
    assert m%ell
    mod = ell**a
    return sum(mu(m//r)*r**3*B(t, mod//ell*r) for r in divisors(m)) * pow(m,-2,mod) % mod


def counts(t, q, J):
    # Multiply the Euler factors directly. Recover weak counts by inversion.
    f = [1] + [0]*J
    for i in range(1,J+1):
        D_i = D(t, i*q)
        terms = [(-1)**k * comb(D_i,k) for k in range(J//i+1)]
        f = [sum(terms[k]*f[j-i*k] for k in range(j//i+1)) for j in range(J+1)]
    A, W = [-v for v in f], [1]
    for j in range(1,J+1):
        W.append(sum(A[i]*W[j-i] for i in range(1,j+1)))
    return A, W


def test():
    prime_power_count = 0
    families = congruences = differences = smallest = bounds = direct = 0
    for ell, max_a in [(2,6), (3,4), (5,3), (7,2), (11,2), (13,2)]:
        for a in range(1, max_a+1):
            L = ell**a
            C = harmonic(ell, a+1, a)
            assert C == harmonic(ell, a, a)
            for t in (2,4,6,10,12):
                lam = exact(t*(1+t)*L, ell**val(12,ell))
                e = val(lam,ell)
                for M in range(1,7):
                    q = L*M
                    if M%ell==0 or q>400:
                        continue
                    families += 1
                    J = min(24, 2400//q)
                    A,W = counts(t,q,J)
                    unit = C*psi(t,ell,a,M)%ell != 0
                    if unit:
                        for k in range(1,2*e+3):
                            u = max(0,2*e-k+1)
                            expected = ell**(u//2) + ell**((u+1)//2) if ell!=2 else 2*2**((u+1)//2)
                            found = next((j for j in range(1,J+1) if (W[j]-A[j])%ell**k), J+1)
                            assert found == min(expected,J+1)
                            prime_power_count += int(found<=J)
                    for j in range(1,J+1):
                        # Check full primitive and ghost congruences, even if
                        # nonlinear terms prevent direct high-precision transfer.
                        P = sum(d*D(t,d*q) for d in divisors(j))
                        target = C * sum(d*ell**val(d,ell)*psi(t,ell,a,M*(d//ell**val(d,ell)))
                                         for d in divisors(j))
                        assert val(P - lam*target,ell)>=e+a
                        congruences += 1
                        for X in (A,W):
                            assert val(X[j],ell) >= max(0,e-val(j,ell))
                            bounds += 1
                            prec = min([a]+[max(0,e-val(i,ell)) for i in range(1,j)])
                            assert val(j*X[j] - lam*target,ell) >= e+prec
                            if prec:
                                direct += 1
                            if unit and j==ell**val(j,ell) and val(j,ell)<=e:
                                assert val(X[j],ell)==e-val(j,ell)
                        if j<2*ell**e:
                            assert (W[j]-A[j])%ell==0
                        if unit and j%2==0:
                            b = val(j//2,ell)
                            if j==2*ell**b and b<=e:
                                assert val(W[j]-A[j],ell)==2*(e-b)
                                differences += 1
                                smallest += int(b==e)
    print("Prime, exponent, twist and denominator families:",families)
    print("Logarithmic derivative congruences:",congruences)
    print("Strict and weak lower bounds:",bounds)
    print("Positive-precision strict and weak limit congruences:",direct)
    print("Exact valuations of differences:",differences)
    print("First discrepancies reached:",smallest)
    print("First discrepancies reached modulo prime powers:",prime_power_count)
    count = 0
    for ell,t,M,max_a in ((2,2,1,5), (3,2,1,2), (2,4,1,4), (5,2,1,1), (2,2,3,4)):
        for a in range(1,max_a+1):
            q = ell**a * M
            e = a + val(t*(1+t),ell) - val(12,ell)
            J = max(1,min(6,2400//(q*ell**(e+2))))
            old, new = counts(t,q,ell**e*J), counts(t,q*ell,ell**(e+1)*J)
            for i in range(1,J+1):
                log = max(r for r in range(10) if ell**r<=i)
                if a>log:
                    for U,V in zip(old,new):
                        assert val(V[i*ell**(e+1)] - U[i*ell**e],ell)>=a-log
                        count += 1
    print("Quadratic rank congruences:", count)
    for q, j in ((2,2), (3,6), (4,4), (8,8)):
        A,W = counts(2,q,j)
        print("Genus 2, denominator",q,"rank",q*j,"strict",A[j],"weak",W[j])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    test()
