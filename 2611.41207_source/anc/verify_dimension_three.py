#!/usr/bin/env python3
"""Verify the three-dimensional collision certificates for 96 <= n <= 105.

Requirements: Python 3.8 or newer and NumPy. Run from any directory:

    python verify_dimension_three.py
    python verify_dimension_three.py --length 96 105

The adjacent collision-n<N>-d3.json files provide the integer points,
monomial order, selected maximal minor, and its determinant. This program
reconstructs the evaluation matrix, its kernel, and the collision
differential over F_p, p = 2^31 - 1. It checks the evaluation ranks, the
translation and dilation kernel, the full differential rank, the selected
minor, and the stored matrix checksum. It writes no files.

The differential records the variation of the degree-seven leading ideal.
If E is the evaluation matrix and f is a kernel vector, a point variation
gives E(delta f) = -(delta E)f. Solving on pivot columns and reducing the
top-degree part modulo the leading ideal gives one Jacobian row.

All arithmetic is integral modulo p. NumPy int64 products are safe because
(p-1)^2 < 2^63. Each product is reduced before summation; no matrix product
accumulates unreduced products. A nonzero minor gives the characteristic-zero
lower bound because every pivot denominator used in the construction is
invertible modulo p. The four independent orbit directions give the matching
upper bound 3n-4. The source_sha256 field records generator provenance and
is not a dependency of this verifier.
"""

import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys
import time

try:
    import numpy as np
except ImportError as exc:
    raise SystemExit("NumPy is required: python -m pip install numpy") from exc


P = 2147483647
HERE = Path(__file__).resolve().parent


class CertificateError(ValueError):
    """A certificate is malformed or one of its mathematical checks failed."""


def require(condition, message):
    if not condition:
        raise CertificateError(message)


def rref(matrix):
    """Reduced row echelon form and pivot columns over F_p."""
    reduced = np.asarray(matrix, dtype=np.int64).copy() % P
    nrows, ncols = reduced.shape
    row = 0
    pivots = []
    for col in range(ncols):
        nonzero = np.flatnonzero(reduced[row:, col])
        if not nonzero.size:
            continue
        pivot_row = row + int(nonzero[0])
        if pivot_row != row:
            reduced[[row, pivot_row]] = reduced[[pivot_row, row]]
        inverse = pow(int(reduced[row, col]), -1, P)
        reduced[row] = (reduced[row] * inverse) % P
        coefficients = reduced[:, col].copy()
        coefficients[row] = 0
        selected = np.flatnonzero(coefficients)
        if selected.size:
            products = (coefficients[selected, None] * reduced[row][None, :]) % P
            reduced[selected] = (reduced[selected] - products) % P
        pivots.append(col)
        row += 1
        if row == nrows:
            break
    return reduced[:row], pivots


def rank(matrix):
    return len(rref(matrix)[1])


def modular_product(left, right):
    """Matrix product with reduction before each int64 accumulation."""
    left = np.asarray(left, dtype=np.int64) % P
    right = np.asarray(right, dtype=np.int64) % P
    require(left.shape[1] == right.shape[0], "incompatible matrix dimensions")
    require(left.shape[1] * (P - 1) < 2**63, "modular sum exceeds int64 bound")
    result = np.empty((left.shape[0], right.shape[1]), dtype=np.int64)
    for row, coefficients in enumerate(left):
        result[row] = ((coefficients[:, None] * right) % P).sum(axis=0) % P
    return result


def monomials(dimension, degree):
    """Top degree first; within a degree use combinations-with-replacement."""
    result = []
    for total in range(degree, -1, -1):
        for indices in itertools.combinations_with_replacement(range(dimension), total):
            result.append(tuple(indices.count(i) for i in range(dimension)))
    return result


def value(point, exponent):
    result = 1
    for coordinate, power in zip(point, exponent):
        result = result * pow(coordinate % P, power, P) % P
    return result


def determinant_mod(matrix):
    reduced = np.asarray(matrix, dtype=np.int64).copy() % P
    require(reduced.shape[0] == reduced.shape[1], "minor is not square")
    determinant = 1
    for col in range(reduced.shape[0]):
        nonzero = np.flatnonzero(reduced[col:, col])
        if not nonzero.size:
            return 0
        pivot_row = col + int(nonzero[0])
        if pivot_row != col:
            reduced[[col, pivot_row]] = reduced[[pivot_row, col]]
            determinant = -determinant
        pivot = int(reduced[col, col])
        determinant = determinant * pivot % P
        reduced[col] = (reduced[col] * pow(pivot, -1, P)) % P
        if col + 1 < reduced.shape[0]:
            products = (reduced[col + 1:, col, None] * reduced[col][None, :]) % P
            reduced[col + 1:] = (reduced[col + 1:] - products) % P
    return determinant % P


def verify(length):
    path = HERE / f"collision-n{length}-d3.json"
    certificate = json.loads(path.read_text(encoding="utf-8"))
    n, d = certificate["n"], certificate["d"]
    require((n, d) == (length, 3), "certificate has the wrong length or dimension")
    require(certificate["prime"] == P, "certificate uses a different prime")
    points = certificate["points"]
    require(len(points) == n, "wrong number of points")
    require(all(len(point) == d and all(type(x) is int for x in point)
                for point in points), "points must be integer triples")
    require(len({tuple(x % P for x in point) for point in points}) == n,
            "points are not distinct modulo p")

    degree = 0
    while math.comb(d + degree, d) < n:
        degree += 1
    mon = monomials(d, degree)
    size = len(mon)
    top_size = math.comb(d + degree - 1, degree)
    htop = n - math.comb(d + degree - 1, d)
    require(degree == certificate["degree"] == 7, "incorrect top degree")
    require(htop == certificate["htop"], "incorrect top Hilbert value")
    require([list(e) for e in mon] == certificate["monomial_order"],
            "monomial order differs from the certificate")

    evaluation = np.array([[value(point, e) for e in mon] for point in points],
                          dtype=np.int64)
    reduced, pivots = rref(evaluation)
    require(len(pivots) == certificate["evaluation_rank"] == n,
            "evaluation matrix does not have full row rank")
    lower_rank = rank(evaluation[:, top_size:])
    require(lower_rank == certificate["lower_evaluation_rank"] == size - top_size,
            "lower-degree evaluation does not have full column rank")

    free = [col for col in range(size) if col not in pivots]
    kernel = np.zeros((len(free), size), dtype=np.int64)
    for row, col in enumerate(free):
        kernel[row, col] = 1
        kernel[row, pivots] = -reduced[:, col] % P
    require(not np.any(modular_product(evaluation, kernel.T)),
            "evaluation-kernel identity failed")
    top_kernel, top_pivots = rref(kernel[:, :top_size])
    require(len(top_pivots) == len(free), "leading kernel loses rank")
    quotient = [col for col in range(top_size) if col not in top_pivots]
    require(len(quotient) == htop, "incorrect leading quotient dimension")

    augmented = np.concatenate([evaluation[:, pivots], np.eye(n, dtype=np.int64)], axis=1)
    inverse_reduction, inverse_pivots = rref(augmented)
    require(inverse_pivots == list(range(n)), "chosen evaluation columns are singular")
    inverse = inverse_reduction[:, n:]
    require(np.array_equal(modular_product(evaluation[:, pivots], inverse),
                           np.eye(n, dtype=np.int64)), "evaluation-inverse identity failed")

    rows = []
    for i, point in enumerate(points):
        for j in range(d):
            gradient = np.zeros(size, dtype=np.int64)
            for col, exponent in enumerate(mon):
                if exponent[j]:
                    derivative = list(exponent)
                    derivative[j] -= 1
                    gradient[col] = exponent[j] * value(point, derivative) % P
            derivatives = ((kernel * gradient[None, :]) % P).sum(axis=1) % P
            row = []
            for derivative in derivatives:
                correction = np.zeros(size, dtype=np.int64)
                correction[pivots] = inverse[:, i] * (-int(derivative) % P) % P
                leading = correction[:top_size].copy()
                for k, pivot in enumerate(top_pivots):
                    if leading[pivot]:
                        leading = (leading - int(leading[pivot]) * top_kernel[k] % P) % P
                row.extend(map(int, leading[quotient]))
            rows.append(row)
    jacobian = np.array(rows, dtype=np.int64)
    expected_shape = [n * d, len(free) * htop]
    require(list(jacobian.shape) == certificate["jacobian_shape"] == expected_shape,
            "incorrect Jacobian dimensions")

    directions = np.zeros((n * d, d + 1), dtype=np.int64)
    for i, point in enumerate(points):
        for j in range(d):
            directions[d * i + j, j] = 1
            directions[d * i + j, d] = point[j] % P
    require(rank(directions) == d + 1, "translation and dilation are dependent")
    require(not np.any(modular_product(directions.T, jacobian)),
            "translation or dilation is not in the Jacobian kernel")
    upper_bound = n * d - d - 1
    require(certificate["translation_and_dilation_kernel_verified"] is True,
            "certificate does not record the orbit kernel")
    require(certificate["rank"] == certificate["upper_bound"] == upper_bound,
            "recorded rank does not attain the orbit upper bound")
    require(rank(jacobian) == upper_bound, "Jacobian rank does not attain 3n-4")

    minor_rows = certificate["minor_rows"]
    minor_columns = certificate["minor_columns"]
    for indices, bound, name in [(minor_rows, jacobian.shape[0], "row"),
                                 (minor_columns, jacobian.shape[1], "column")]:
        require(len(indices) == upper_bound and len(set(indices)) == upper_bound,
                f"minor {name} indices have the wrong size or repeat")
        require(all(type(i) is int and 0 <= i < bound for i in indices),
                f"minor {name} index is out of range")
    determinant = determinant_mod(jacobian[np.ix_(minor_rows, minor_columns)])
    require(determinant != 0, "selected maximal minor vanishes")
    require(determinant == certificate["nonzero_minor_determinant"],
            "maximal-minor determinant differs from the certificate")
    # The certificate hashes row-major, little-endian signed 64-bit entries.
    digest = hashlib.sha256(jacobian.astype("<i8", copy=False).tobytes(order="C")).hexdigest()
    require(digest == certificate["jacobian_sha256"], "Jacobian checksum differs")
    require(certificate["conclusion"] == "divisor", "unexpected recorded conclusion")
    return upper_bound, determinant


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--length", type=int, nargs="+", choices=range(96, 106),
                        metavar="N", help="verify the selected lengths; default: all 96 through 105")
    args = parser.parse_args()
    lengths = sorted(set(args.length)) if args.length else list(range(96, 106))
    started = time.monotonic()
    for length in lengths:
        try:
            jacobian_rank, determinant = verify(length)
        except (ValueError, OSError, KeyError, TypeError, OverflowError, IndexError) as exc:
            print(f"FAIL n={length}: {exc}", file=sys.stderr)
            return 1
        print(f"OK n={length}: rank={jacobian_rank}, orbit kernel=4, "
              f"det={determinant} mod {P}; checksum matched", flush=True)
    print(f"Verified {len(lengths)} collision certificates in {time.monotonic()-started:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
