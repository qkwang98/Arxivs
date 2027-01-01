"""Exact checks for the numerical specialisation argument in Section 4.

Uses no packages outside the Python standard library. Run without -O.
These finite computations do not test perverse sheaves or prove the
geometric assertions. A gap is translated to endpoints 0 and l.
"""
from itertools import product


def partitions(n, top=None):
    if n == 0:
        yield ()
    else:
        for i in range(min(n, top or n), 0, -1):
            for tail in partitions(n - i, i):
                yield (i,) + tail


def split_test(part):
    """Each possible simple arrow defect is assigned to the shortest
    string longer than its index. Compute all truncated power defects
    directly by following paths. A one-dimensional arrow vanishes once.
    """
    occupied = sorted(set(part))
    for j in range(1, max(part)):
        if j in occupied:
            continue
        owner = min(k for k in part if k > j)
        for L in occupied:
            if L <= 1:
                continue
            # Restrict each string to its bottom L terms. Only a surviving
            # string of length L contributes a nonzero (L-1)-power.
            order = 0
            used = False
            for a in part:
                path = list(range(1, min(a, L)))
                if not used and a == owner:
                    used = True
                    if len(path) == L - 1:
                        order += int(j in path)
            assert used
            assert order == int(owner == L)


def gap_test(width):
    """Test all deficit vectors with entries in [0,3] and right end 0.
    The change of degrees is independent of the initial degrees.
    """
    cases = viable = ties = 0
    for vals in product(range(4), repeat=width):
        r = vals + (0,)
        change = [r[j-1] - 2*r[j] + r[j+1] for j in range(1, width)]
        d = sum(change)
        w = sum((width-j)*x for j, x in enumerate(change, 1))
        cases += 1
        assert w == (width-1)*r[0] - width*r[1] + r[width]
        assert d == r[0] - r[1] + r[width] - r[width-1]
        if d > -r[width-1]:  # excluded by the torsion jump
            continue
        viable += 1
        assert (d, w) <= (0, 0)
        if not d:
            assert r[width-1] == 0 and r[0] == r[1]
            assert w == -r[0]
        if (d, w) == (0, 0):
            ties += 1
            assert r[0] == 0
    return cases, viable, ties


def plateau_test(width):
    """Local degrees r_j(x) vanish at the two occupied endpoints.
    The positive parts below count the simple zeros required at x.
    """
    cases = 0
    for mid in product(range(4), repeat=width-1):
        r = (0,) + mid + (0,)
        cost = sum(max(0, 2*r[j]-r[j-1]-r[j+1]) for j in range(1, width))
        cases += 1
        assert cost >= 2 or not any(mid)
    return cases


def main():
    assert __debug__, "Use a Python interpreter without -O."
    count = 0
    for n in range(2, 25):
        for part in partitions(n):
            split_test(part)
            count += 1
    print("Split-string tests passed for", count, "partitions, ranks 2..24.")
    totals = [0]*3
    local = 0
    for width in range(1, 10):
        results = gap_test(width)
        totals = [i+j for i,j in zip(totals, results)]
        local += plateau_test(width)
    print("Gap widths 1..9. Deficits 0..3.")
    print("Gap vectors:", totals[0], "admissible by jump:", totals[1],
          "ties:", totals[2])
    print("Local plateau vectors:", local)
    print("All checks passed.")


if __name__ == "__main__":
    main()

