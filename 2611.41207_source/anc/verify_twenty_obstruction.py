#!/usr/bin/env python3
"""Verify the quadratic obstruction at the twenty-point divisor.

Requires Python 3 and NumPy, and the adjacent verify_dimension_four.py.
No symbolic-algebra engine or saved session is used. All arithmetic is in
the indicated prime field, using integer arrays; no floating-point ranks
are computed.

The input is the integer configuration P20. Its collision supplies fifteen
cubic generators W. From their linear syzygies ell, the program constructs
the tangent maps H1,H2,H3, a complement to the four translations in ker H1,
and the coefficient matrix of

    ell(psi) = C(phi) phi,       ell(phi) = C(phi) W.

Projection modulo im H2 gives a 190 by 231 quadratic obstruction matrix.
A nonzero 154 by 154 minor proves the quadratic-relation lower bound used
in the manuscript's reconstruction-degree estimate h_20 <= 2^30.
The report records the selected rows, columns, and determinant of that
minor. All choices can be reconstructed from this program and P20.

Usage:
    python verify_twenty_obstruction.py
    python verify_twenty_obstruction.py --primes 32003 65521 --output result.json
"""

from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path
import time

import numpy as np

from verify_dimension_four import collision, monomials


def reduce_rows(matrix, prime, left_columns=None):
    """Reduced row echelon form, with original pivot-row identifiers."""
    result = np.asarray(matrix, dtype=np.int64).copy() % prime
    nr, nc = result.shape
    limit = nc if left_columns is None else left_columns
    pivots, selected = [], []
    row_ids = np.arange(nr)
    r = 0
    for c in range(limit):
        candidates = np.flatnonzero(result[r:, c])
        if not len(candidates):
            continue
        k = r + int(candidates[0])
        result[[r, k]] = result[[k, r]]
        row_ids[[r, k]] = row_ids[[k, r]]
        result[r] = result[r] * pow(int(result[r, c]), -1, prime) % prime
        factors = result[:, c].copy()
        factors[r] = 0
        result = (result - factors[:, None] * result[r][None, :]) % prime
        pivots.append(c)
        selected.append(int(row_ids[r]))
        r += 1
        if r == nr:
            break
    return result, pivots, selected


def rank(matrix, prime):
    return len(reduce_rows(matrix, prime)[1])


def kernel(matrix, prime):
    matrix = np.asarray(matrix, dtype=np.int64)
    reduced, pivots, _ = reduce_rows(matrix, prime)
    free = [j for j in range(matrix.shape[1]) if j not in pivots]
    result = np.zeros((matrix.shape[1], len(free)), dtype=np.int64)
    result[free, np.arange(len(free))] = 1
    for i, c in enumerate(pivots):
        result[c] = -reduced[i, free] % prime
    assert not np.any(matrix @ result % prime)
    return result


def solve_full_column(matrix, rhs, prime):
    """Solve a consistent system with linearly independent columns."""
    matrix = np.asarray(matrix, dtype=np.int64)
    rhs = np.asarray(rhs, dtype=np.int64)
    if rhs.ndim == 1:
        rhs = rhs[:, None]
    nc = matrix.shape[1]
    augmented = np.concatenate((matrix, rhs), axis=1)
    reduced, pivots, _ = reduce_rows(augmented, prime, nc)
    assert pivots == list(range(nc)), "The coefficient matrix is not injective."
    assert not np.any(reduced[nc:, nc:]), "The system is inconsistent."
    solution = reduced[:nc, nc:]
    assert np.array_equal(matrix @ solution % prime, rhs % prime)
    return solution


def determinant(matrix, prime):
    matrix = np.asarray(matrix, dtype=np.int64).copy() % prime
    assert matrix.shape[0] == matrix.shape[1]
    value = 1
    for j in range(len(matrix)):
        candidates = np.flatnonzero(matrix[j:, j])
        if not len(candidates):
            return 0
        k = j + int(candidates[0])
        if k != j:
            matrix[[j, k]] = matrix[[k, j]]
            value = -value
        pivot = int(matrix[j, j])
        value = value * pivot % prime
        factors = matrix[j + 1:, j] * pow(pivot, -1, prime) % prime
        matrix[j + 1:] = (
            matrix[j + 1:] - factors[:, None] * matrix[j][None, :]
        ) % prime
    return value % prime


def check(prime):
    # These two archived primes keep every matrix product well within int64.
    if prime not in (32003, 65521):
        raise ValueError("Use one of the certified primes 32003 and 65521.")
    collision_report, generators = collision(20, prime)
    W = np.asarray(generators, dtype=np.int64).T
    mon = {j: monomials(j) for j in range(6)}
    ix = {j: {m: i for i, m in enumerate(mon[j])} for j in mon}
    q = W.shape[1]
    assert W.shape == (20, 15) and rank(W, prime) == 15

    def add(a, b):
        return tuple(x + y for x, y in zip(a, b))

    def generator_products(degree):
        matrix = np.zeros((len(mon[3 + degree]), q * len(mon[degree])),
                          dtype=np.int64)
        for a in range(q):
            for j, b in enumerate(mon[degree]):
                for i, c in enumerate(mon[3]):
                    matrix[ix[3 + degree][add(b, c)], a * len(mon[degree]) + j] = W[i, a]
        return matrix

    M4 = generator_products(1)
    syzygies = kernel(M4, prime)
    ell = syzygies.shape[1]
    assert rank(M4, prime) == 35 and ell == 25
    M5 = generator_products(2)
    linear_products = np.zeros((q * 10, 4 * ell), dtype=np.int64)
    for a in range(q):
        for j, b in enumerate(mon[1]):
            for v, c in enumerate(mon[1]):
                dst = a * 10 + ix[2][add(b, c)]
                for s in range(ell):
                    linear_products[dst, 4 * s + v] += syzygies[4 * a + j, s]
    linear_products %= prime
    assert not np.any(M5 @ linear_products % prime)
    assert rank(M5, prime) == 56
    assert rank(linear_products, prime) == q * 10 - 56 == 94
    quotient = kernel(W.T, prime).T
    assert quotient.shape == (5, 20)

    def tangent_map(drop):
        source_degree, target_degree = 3 - drop, 4 - drop
        da = len(mon[source_degree])
        db = 5 if target_degree == 3 else len(mon[target_degree])
        matrix = np.zeros((ell * db, q * da), dtype=np.int64)
        for s in range(ell):
            for a in range(q):
                for v, c in enumerate(mon[1]):
                    coefficient = syzygies[4 * a + v, s]
                    if not coefficient:
                        continue
                    for j, b in enumerate(mon[source_degree]):
                        row = ix[target_degree][add(b, c)]
                        if target_degree == 3:
                            matrix[5 * s:5 * s + 5, a * da + j] += coefficient * quotient[:, row]
                        else:
                            matrix[db * s + row, a * da + j] += coefficient
        return matrix % prime

    H = {drop: tangent_map(drop) for drop in (1, 2, 3)}
    K = kernel(H[1], prime)
    assert K.shape == (150, 25)
    assert rank(H[2], prime) == 60 and rank(H[3], prime) == 15

    translations = np.zeros((150, 4), dtype=np.int64)
    for a in range(q):
        for i, exponent in enumerate(mon[3]):
            for v in range(4):
                if exponent[v]:
                    derivative = list(exponent)
                    derivative[v] -= 1
                    row = 10 * a + ix[2][tuple(derivative)]
                    translations[row, v] -= exponent[v] * W[i, a]
    translations %= prime
    assert not np.any(H[1] @ translations % prime)
    assert rank(translations, prime) == 4
    translation_coordinates = solve_full_column(K, translations, prime)
    _, translation_pivots, _ = reduce_rows(translation_coordinates.T, prime)
    complement = [j for j in range(25) if j not in translation_pivots]
    centered = K[:, complement]
    assert centered.shape == (150, 21)
    assert rank(np.concatenate((translations, centered), axis=1), prime) == 25

    # Solve ell_s(phi_z) = sum_a C_z[s,a] W_a for each tangent parameter.
    corrections = []
    for z in range(21):
        images = np.zeros((20, ell), dtype=np.int64)
        for s in range(ell):
            for a in range(q):
                for v, c in enumerate(mon[1]):
                    coefficient = syzygies[4 * a + v, s]
                    if not coefficient:
                        continue
                    for j, b in enumerate(mon[2]):
                        images[ix[3][add(b, c)], s] += coefficient * centered[10 * a + j, z]
        corrections.append(solve_full_column(W, images % prime, prime).T)

    pairs = list(itertools.combinations_with_replacement(range(21), 2))
    rhs = np.zeros((250, len(pairs)), dtype=np.int64)
    for column, (z, w) in enumerate(pairs):
        coefficient = corrections[z] @ centered[:, w].reshape(q, 10)
        if z != w:
            coefficient += corrections[w] @ centered[:, z].reshape(q, 10)
        rhs[:, column] = coefficient.reshape(-1) % prime
    obstruction_projection = kernel(H[2].T, prime).T
    obstruction = obstruction_projection @ rhs % prime
    assert obstruction.shape == (190, 231)
    _, columns, rows = reduce_rows(obstruction, prime)
    assert len(columns) == len(rows) == 154
    minor = obstruction[np.ix_(rows, columns)]
    minor_determinant = determinant(minor, prime)
    assert minor_determinant != 0
    return {
        "prime": prime,
        "collision": collision_report,
        "cubic_generators": 15,
        "linear_syzygies": 25,
        "degree_five_syzygies": 94,
        "negative_tangent_dimensions": {"-1": 25, "-2": 0, "-3": 0},
        "translation_dimension": 4,
        "centered_tangent_dimension": 21,
        "quadratic_obstruction_shape": [190, 231],
        "quadratic_obstruction_rank": 154,
        "minor": {
            "indexing": "zero-based",
            "rows": rows,
            "columns": columns,
            "determinant_mod_prime": minor_determinant,
        },
        "consequence": "At least 154 independent quadratic relations on the 21-dimensional centered tangent space.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primes", nargs="+", type=int, default=[32003],
                        choices=[32003, 65521])
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    start = time.monotonic()
    report = {"checks": [check(prime) for prime in args.primes],
              "status": "all checks passed"}
    report["elapsed_seconds"] = round(time.monotonic() - start, 3)
    text = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
