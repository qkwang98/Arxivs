"""Prime-adic checks for subregular multiplicities. Use Python 3.10+.

The two independent computations use the original binomial formula and
integral polynomials built from falling factorials. No floating point.
"""
from math import comb, factorial


def order(a, prime):
    assert a
    v = 0
    while a % prime == 0:
        a //= prime
        v += 1
    return v


def primes(n):
    return [q for q in range(2, n+1) if n % q == 0
            and all(q % i for i in range(2, q))]


def scale(h, q):
    d = 0
    while q ** (d+1) <= h:
        d += 1
    j = max(0, q**d - (2 if q == 2 else 1))
    return d+1, j


def evaluate(coeff, t):
    y = 0
    for a in reversed(coeff):
        y = y*t + a
    return y


def numerator(n, h):
    # Coefficients of h! m^h P_h(X) in ascending order.
    coeff = [0]*(h+1)
    for a in range(h+1):
        z = [n**(2*a)*(n-1)**(h-a)*(factorial(h)//factorial(h-a))]
        for i in range(2*a, h+a):
            z = [x - i*y for x, y in zip([0]+z, z+[0])]
        for i, x in enumerate(z):
            coeff[i] += x
    assert coeff[h] == (n-1)**h
    return coeff


def check_ball(n, h, q, L, j, coeff):
    # Q = P_h(j+q^L Y)/(q^L A_j); check the entire polynomial mod q.
    t = q**L
    den = t*(-1)**(h-j-1)*(n-1)**h*factorial(j)*factorial(h-1-j)
    power = q**order(den, q)
    den //= power
    co = [t**i*sum(coeff[u]*comb(u, i)*j**(u-i)
                   for u in range(i, h+1)) for i in range(h+1)]
    assert all(a % power == 0 for a in co)
    co = [a//power for a in co]
    assert co[1] % q == den % q and all(a % q == 0 for a in co[2:])
    b = order(h*comb(h-1, j), q)
    assert b < L
    y, mod = 0, 1
    for depth in range(8):
        val = evaluate(co, y)
        assert val % mod == 0
        digit = -(val//mod)*pow(den, -1, q) % q
        # A different next digit gives exactly the predicted valuation.
        x = j+t*(y+((digit+1) % q)*mod)
        assert order(evaluate(coeff, x), q)-order(factorial(h), q) == L+depth-b
        y += digit*mod
        mod *= q
        assert evaluate(co, y) % mod == 0
    return j+t*y


def f(n, genus, k):
    # Directly evaluate the original formula divided by n^g.
    T = 2*(n-1)*(genus-1)-1
    assert T+1 >= 2*k
    c = 1
    total = 0
    for j in range(T+1):
        total += c*(n-1)**max(j-k, k-1-j)
        c = c*(T-j)//(j+1)
    return total



def separable(coeff, prime):
    """Check squarefreeness at an auxiliary prime retaining full degree."""
    def trim(pol):
        while pol and not pol[-1]:
            pol.pop()
        return pol

    if coeff[-1] % prime == 0:
        return False
    p = [x % prime for x in coeff]
    d = trim([i*p[i] % prime for i in range(1, len(coeff))])
    while d:
        inv = pow(d[-1], -1, prime)
        while len(p) >= len(d):
            shift = len(p)-len(d)
            factor = p[-1]*inv
            for i, x in enumerate(d):
                p[shift+i] = (p[shift+i]-factor*x) % prime
            trim(p)
        p, d = d, p
    return len(p) == 1


def run():
    if not __debug__:
        raise RuntimeError('Run without -O to enable the assertions.')
    balls = split = values = densities = sqfree = 0
    for n in range(3, 19):
        m = n-1
        for h in range(25):
            coeff = numerator(n, h)
            k = h+1
            for genus in range(2, 9):
                T = 2*m*(genus-1)-1
                if T+1 < 2*k:
                    continue
                value = f(n, genus, k)
                correction = evaluate(coeff, T-1)*(m-1)
                assert correction % factorial(h) == 0
                correction //= factorial(h)
                assert m**k*value == n**T + correction
                assert 0 < correction < n**T
                for q in primes(n):
                    excess = order(value, q)-order(n-2, q)
                    assert excess >= 0 and (h or excess == 0)
                    if order(correction, q) < T*order(n, q):
                        assert order(value, q) == order(correction, q)
                values += 1
            if not h:
                continue
            assert any(separable(coeff, q) for q in (1009, 1013, 1019, 1021, 1031))
            sqfree += 1
            for q in primes(n):
                L, j = scale(h, q)
                e = order(n, q)
                root = check_ball(n, h, q, L, j, coeff)
                assert (root-j) % q**min(2*e, L+8) == 0
                balls += 1
                B = 2*e+order(h, q)
                if h < q**B:
                    for j in range(h):
                        check_ball(n, h, q, B, j, coeff)
                        split += 1
                    # Count a complete period at threshold B when small.
                    c = int(q == 2)
                    D = L-1
                    period = q**(B+D-c)
                    if period <= 5000:
                        expected = sum(q**(D-order(h*comb(h-1, i), q))
                                       for i in range(h) if i % q**c == 0)
                        modulus = q**(B+order(factorial(h), q))
                        actual = sum(evaluate(coeff, 2*m*p-2) % modulus == 0
                                     for p in range(period))
                        assert actual == expected
                        densities += 1
    print('Original binomial sums versus integral polynomials:', values)
    print('Selected root balls, eight lifting steps each:', balls)
    print('Root balls checked in full splitting range:', split)
    print('Squarefree polynomials by auxiliary-prime gcds:', sqfree)
    print('Complete residue counts at the density threshold:', densities)
    for g in range(2, 101):
        assert order(f(3, g, 2), 3) == order(8*g-3, 3)
    print('Rank-three second wall verified for all genera 2 through 100.')
    print('Rank-six simultaneous excess examples in degree -1 mod 6')
    for g in (6, 12, 18, 24, 30):
        z = f(6, g, 2)
        assert z == (6**(10*(g-1)-1) + 4*(50*(g-1)+26))//25
        print('g =', g, 'excess at 2 and 3 =', order(z, 2)-2, order(z, 3))


if __name__ == '__main__':
    run()
