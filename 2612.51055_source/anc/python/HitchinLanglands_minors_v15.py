"""Finite Schur-complement checks over Z/(p^k), without companion matrices.

The deformation ideal maps into (p^h). Lift arbitrary entries digit by
digit while prescribing h_1,...,h_m = 0 and the three Schur coordinates.
Test the determinant, changes of adapted frame, and exceptional strata.
Only the Python standard library is used. No geometric input is tested.
"""
from random import Random

if not __debug__:
    raise SystemExit("Run without -O to enable assertions.")

rng = Random(150319)


def mul(X, Y, modulus=None):
    cols = list(zip(*Y))
    Z = [[sum(a*b for a, b in zip(row, col)) for col in cols] for row in X]
    if modulus is None:
        return Z
    return [[x % modulus for x in row] for row in Z]


def invariants(X, modulus):
    # Integer power traces and Newton identities, with exact division
    # before reduction. In particular, p may divide the rank.
    n = len(X)
    Y, traces, coeffs = X, [], [1]
    for j in range(1, n+1):
        if j > 1:
            Y = mul(Y, X)
        traces.append(sum(Y[i][i] for i in range(n)))
        a = -sum(t*c for t, c in zip(reversed(traces), coeffs))
        assert a % j == 0
        coeffs.append(a // j)
    return [c % modulus for c in coeffs[1:]]


def inverse(G, modulus):
    n = len(G)
    Y = [row + [int(i == j) for j in range(n)] for i, row in enumerate(G)]
    for i in range(n):
        u = pow(Y[i][i], -1, modulus)
        Y[i] = [x*u % modulus for x in Y[i]]
        for j in range(n):
            if i != j:
                Y[j] = [(x-Y[j][i]*y) % modulus for x, y in zip(Y[j], Y[i])]
    assert all(Y[i][j] == int(i == j) for i in range(n) for j in range(n))
    return [row[n:] for row in Y]


def schur(X, t, modulus):
    # Pivot rows 1,...,m-1 and columns 0,...,m-2 of tI-X.
    m = len(X)-1
    Y = [[(t if i == j else 0) - x for j, x in enumerate(X[i])]
         for i in [*range(1, m), 0, m]]
    d = (-1)**(m-1)  # sign from moving row 0
    for i in range(m-1):
        d = (d*Y[i][i]) % modulus
        u = pow(Y[i][i], -1, modulus)
        for j in range(i+1, m+1):
            z = (u*Y[j][i]) % modulus
            for l in range(i+1, m+1):
                Y[j][l] = (Y[j][l]-z*Y[i][l]) % modulus
    return (d, *Y[-2][-2:], *Y[-1][-2:])


def lift(n, p, h, k, P, Q, tau):
    # Special fibre N sends e_j to e_(j+1) and kills e_(m-1), w.
    # The last index m denotes w. No restrictions on the other entries.
    m, modulus = n-1, p**k
    X = [[int(i == j+1 < m) + p**h*rng.randrange(modulus//p**h)
          for j in range(n)] for i in range(n)]
    for level in range(h, k):
        q = p**(level+1)
        coeffs = invariants(X, q)
        d, _, B, C, D = schur(X, tau, q)
        # At N, dh_j = -tr(N^(j-1) dX). The first row controls
        # these m derivatives. Moving X_ww also changes h_1.
        corrections = coeffs[:m] + [P+C, Q+d*B, D]
        assert all(x % (q//p) == 0 for x in corrections)
        for j in range(m):
            X[0][j] += coeffs[j]
        X[m][m-1] += (P+C) % q
        X[0][m] += (Q+d*B) % q
        X[m][m] += D
        X[0][0] -= D
    return [[x % modulus for x in row] for row in X]


def coordinates(X, p, h, k):
    n, modulus = len(X), p**k
    coeffs = invariants(X, modulus)
    assert coeffs[:-1] == [0]*(n-1)
    # D(t) = t modulo p^h, so t -> t-D(t) improves precision.
    tau = 0
    for _ in range(k+1):
        d, A, B, C, D = schur(X, tau, modulus)
        if D == 0:
            break
        tau = (tau-D) % modulus
    assert D == 0 and tau % p**h == 0
    P, Q = -C % modulus, -d*B % modulus
    assert (P*Q+tau**n+coeffs[-1]) % modulus == 0
    for t in (0, 1, tau, rng.randrange(modulus)):
        d, A, B, C, D = schur(X, t, modulus)
        assert (d-1) % p**h == 0
        assert all(x % p**h == 0 for x in [A-t**(n-1), B, C, D-t])
        assert (d*(A*D-B*C)-t**n-coeffs[-1]) % modulus == 0
    return P, Q, tau


def test(n, p, h, i, j, z):
    # i,j,z give target orders in units of h. None denotes zero.
    m, k = n-1, (n+2)*h+1
    modulus = p**k
    def unit():
        return rng.randrange(1, p) + p*rng.randrange(modulus//p)
    def target(a):
        return 0 if a is None else (unit()*p**(a*h)) % modulus
    P, Q, tau = map(target, (i, j, z))
    X = lift(n, p, h, k, P, Q, tau)
    assert coordinates(X, p, h, k) == (P, Q, tau)

    # G_0 commutes with N. Include arbitrary higher frame terms.
    f, delta, rho, gamma = [unit() for _ in range(4)]
    coeffs = [f]+[rng.randrange(modulus) for _ in range(m-1)]
    G = [[coeffs[a-b] if b <= a < m else 0 for b in range(n)]
         for a in range(n)]
    G[m][0], G[m-1][m], G[m][m] = rho, gamma, delta
    G = [[(x+p**h*rng.randrange(modulus//p**h)) % modulus for x in row]
         for row in G]
    Y = mul(inverse(G, modulus), mul(X, G, modulus), modulus)
    R, S, theta = coordinates(Y, p, h, k)

    # Unit contractions with given leading terms. The modulus increases
    # when the prescribed linear term vanishes, up to order m*h.
    def bound(a):
        return m if a is None else min(m, a+1)
    assert (delta*R-f*P) % p**(h*bound(i)) == 0
    assert (f*S-delta*Q) % p**(h*bound(j)) == 0
    residual = f*delta*(theta-tau) - f*gamma*P + delta*rho*Q
    assert residual % p**(h*min(bound(i), bound(j))) == 0
    if P == Q == 0:
        for M in (X, Y):
            _, A, B, C, D = schur(M, tau, modulus)
            assert all(x % p**(m*h) == 0 for x in (A, B, C, D))
        # At the unprimed root d*A*D_t = n*tau^m with d,D_t units.
        a = schur(X, tau, modulus)[1]
        if z == 1 and n % p:
            assert a % p**(m*h+1) != 0


if __name__ == '__main__':
    count = 0
    primes = (2, 5, 101)
    print("Schur checks in Z/(p^k), p = 2, 5, 101; h = 1, 2; k = (n+2)h+1")
    for n in range(3, 8):
        patterns = [(1, 1, 1), (1, None, 1), (None, 1, 1),
                    (n-2, 2, None), (None, None, 1), (n, None, 2),
                    (None, None, None)]
        for prime in primes:
            for h in (1, 2):
                for i, j, z in patterns:
                    test(n, prime, h, i, j, z)
                    count += 1
        print("rank", n, "PASS", len(primes)*2*len(patterns), "deformations")
    print("PASS", count, "deformations and frame changes")
