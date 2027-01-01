"""Congruence counts and reduced denominators for the monomial slice.

Run with Python 3.10+ and SymPy. These tests concern the counting formula
after the integral-closure reduction. They do not assert any particular
residue characteristic is good for a geometric model.
"""
from math import lcm
from sympy import Poly, Symbol

Y = Symbol("Y")


def order_distribution(size, a, q):
    # Order is truncated at a. The zero block has order a.
    Q = q**size
    return [(Q-1)*Q**(a-1-i) for i in range(a)] + [1]


def direct(n, g, k, a, q):
    """Enumerate the separate orders of u,v, summing over c and z."""
    T = 2*(n-1)*(g-1)-1
    r, s = T-k, k-1
    b, h = (a+n-1)//n, (a+1)//2
    du, dv = order_distribution(r,a,q), order_distribution(s,a,q)
    total = 0
    for u in range(b,a+1):
        for v in range(max(b,a-u),a+1):
            # The generators c^2, c*u and c*v constrain c.
            total += du[u]*dv[v]*q**(a-max(h,a-u,a-v))
    return total*q**((a-b)*g)


def formula(n, g, k, a, q):
    """Evaluate the theorem, clearing denominators by q^(a*N)."""
    T = 2*(n-1)*(g-1)-1
    b, h = (a+n-1)//n, (a+1)//2
    total = q**(T*(a-h))
    for j in (T-k,k-1):
        for i in range(b,h):
            total += (q**j-1)*q**(j*(a-i-1)+(T-j)*i)
    return q**(g*(a-b))*total


def recover(C, q):
    """Recover the three parameters from raw counts, given positive k."""
    def order(number):
        e = 0
        while number and number % q == 0:
            e += 1
            number //= q
        return e
    N = order(C[2])
    if C[3] == q**(2*N-1):
        k = 1
        g = N//5+1 if C[4] == q**(2*N) else order(C[4])-2*N+1
    else:
        g = order(C[3])-N
        T = N-g
        k, = [s+1 for s in range(1,(T+1)//2)
              if C[3] == q**(N+g)*(q**(T-s-1)+q**s-1)]
    n = (N//(g-1)+1)//2
    return n,g,k


def check(n, g, k, q):
    T = 2*(n-1)*(g-1)-1
    N = T+g
    L = lcm(2,n)
    # Work with 1 + P(q^N Y), whose coefficients are unnormalised counts.
    den = Poly(1-q**(L*N-L*T//2-g*(L//n))*Y**L,Y)
    for j in {T-k,k-1} - {0}:
        d = g+2*j-T
        e = n if d else 1
        den *= Poly(1-q**(e*(N-T+j)-e*d//n)*Y**e,Y)
    limit = 2*den.degree()+3
    C = [direct(n,g,k,a,q) for a in range(limit)]
    assert C == [formula(n,g,k,a,q) for a in range(limit)]
    assert recover(C,q) == (n,g,k)
    p = Poly.from_list(C[::-1],Y)
    num = (den*p).rem(Poly(Y**limit,Y))
    assert num.degree() < den.degree()
    # Reduction is conclusive when gcd=1 and the denominator retains degree.
    prime = 1000000007
    assert den.set_modulus(prime).degree() == den.degree()
    if num.set_modulus(prime).gcd(den.set_modulus(prime)).degree():
        assert den.gcd(num).degree() == 0
    return limit-1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    cases = depths = exceptions = 0
    for n in range(3,8):
        for g in range(2,5):
            for k in range(1,(n-1)*(g-1)+1):
                for q in (2,3,4):
                    depths += check(n,g,k,q)
                    cases += 1
                    exceptions += (g+2*(k-1) == 2*(n-1)*(g-1)-1 and k>1)
    print(f"Direct positive-depth congruence counts checked: {depths}")
    print(f"Parameter recovery and reduced denominator checks: {cases}")
    print(f"Cases with an exceptional period-one factor: {exceptions}")
