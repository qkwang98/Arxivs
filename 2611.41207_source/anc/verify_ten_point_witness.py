#!/usr/bin/env python3
"""Verify the rational length-ten smoothing and its tangent representation.

This standard-library checker reconstructs the five multiplication matrices
from the smoothing of Galazka--Keneshlou--Sivic, Proposition 4.2, and checks
the eleven quadrics displayed in the manuscript appendix. All arithmetic
uses integers or fractions; every polynomial identity is checked over Q.

The cubic multiplication and tangent-constraint matrices are reconstructed
from the quadrics. The verified ranks 35, 49 and 11 give tangent dimension
at most 50. The free cyclic smoothing places the point in the principal
component of dimension 50, proving equality. Five translations together
with the smoothing direction span the six-dimensional weight-one part.

Sources:
  https://arxiv.org/html/2512.09428v1#S4.SS1
  https://www.math.uni-konstanz.de/~michalek/non_gorenstein_hilbert10.pdf

Run:
  python verify_ten_point_witness.py
  python verify_ten_point_witness.py --output ten-point-witness-certificate.json
  python verify_ten_point_witness.py --matrices --output ten-point-matrices.json

The default writes no files. --output creates a JSON certificate and
refuses to overwrite an existing file. --matrices includes the rational
matrix rows in that certificate. No third-party packages are required.
"""

import argparse
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
import time


def require(condition, message):
    if not condition:
        raise ValueError(message)


def zeros(rows, columns):
    return [[0 for _ in range(columns)] for _ in range(rows)]


def identity(n):
    result = zeros(n, n)
    for i in range(n):
        result[i][i] = 1
    return result


def is_zero(matrix):
    return all(not entry for row in matrix for entry in row)


def add_scaled(target, source, scalar=1):
    for i, row in enumerate(source):
        for j, entry in enumerate(row):
            if entry:
                target[i][j] += scalar * entry


def multiply(left, right):
    result = zeros(len(left), len(right[0]))
    for i, row in enumerate(left):
        for k, entry in enumerate(row):
            if entry:
                for j, other in enumerate(right[k]):
                    if other:
                        result[i][j] += entry * other
    return result


def rref(matrix):
    result = [[Q(entry) for entry in row] for row in matrix]
    rows, columns = len(result), len(result[0])
    pivots = []
    for column in range(columns):
        pivot = next((i for i in range(len(pivots), rows)
                      if result[i][column]), None)
        if pivot is None:
            continue
        k = len(pivots)
        result[k], result[pivot] = result[pivot], result[k]
        scale = result[k][column]
        result[k] = [entry / scale for entry in result[k]]
        nonzero = [j for j in range(column, columns) if result[k][j]]
        for i in range(rows):
            if i != k and result[i][column]:
                scale = result[i][column]
                for j in nonzero:
                    result[i][j] -= scale * result[k][j]
        pivots.append(column)
        if len(pivots) == rows:
            break
    return result, pivots


def rank(matrix):
    return len(rref(matrix)[1])


def nullspace(matrix):
    reduced, pivots = rref(matrix)
    vectors = []
    for column in range(len(matrix[0])):
        if column in pivots:
            continue
        vector = [Q(0) for _ in matrix[0]]
        vector[column] = Q(1)
        for row, pivot in enumerate(pivots):
            vector[pivot] = -reduced[row][column]
        vectors.append(vector)
    return vectors


def inverse(matrix):
    n = len(matrix)
    reduced, pivots = rref([row + unit for row, unit in
                            zip(matrix, identity(n))])
    require(pivots == list(range(n)), 'singular matrix in inverse')
    return [row[n:] for row in reduced]


def determinant(matrix):
    result = [[Q(entry) for entry in row] for row in matrix]
    value = Q(1)
    for column in range(len(result)):
        pivot = next((i for i in range(column, len(result))
                      if result[i][column]), None)
        if pivot is None:
            return Q(0)
        if pivot != column:
            result[column], result[pivot] = result[pivot], result[column]
            value = -value
        entry = result[column][column]
        value *= entry
        for i in range(column + 1, len(result)):
            if result[i][column]:
                scale = result[i][column] / entry
                for j in range(column + 1, len(result)):
                    result[i][j] -= scale * result[column][j]
    return value


# A polynomial matrix is a dictionary degree -> coefficient matrix.
# Negative degrees are allowed while forming the displayed Laurent formulas;
# the checker then verifies their cancellation.
def polynomial_matrix_sum(terms):
    result = {}
    for scale, shift, polynomial in terms:
        for degree, matrix in polynomial.items():
            target = result.setdefault(degree + shift,
                                       zeros(len(matrix), len(matrix[0])))
            add_scaled(target, matrix, scale)
    return {degree: matrix for degree, matrix in result.items()
            if not is_zero(matrix)}


def polynomial_matrix_product(left, right):
    return polynomial_matrix_sum(
        (1, i + j, {0: multiply(a, b)})
        for i, a in left.items() for j, b in right.items())


def evaluate(polynomial, value):
    sample = next(iter(polynomial.values()))
    result = zeros(len(sample), len(sample[0]))
    for degree, matrix in polynomial.items():
        add_scaled(result, matrix, Q(value)**degree)
    return result


def polynomial_column(polynomial, column):
    return {degree: [[row[column]] for row in matrix]
            for degree, matrix in polynomial.items()}


def columns_matrix(columns):
    result = {}
    for j, column in enumerate(columns):
        for degree, matrix in column.items():
            target = result.setdefault(degree, zeros(10, len(columns)))
            for i in range(10):
                target[i][j] = matrix[i][0]
    return {degree: matrix for degree, matrix in result.items()
            if not is_zero(matrix)}


# Scalar polynomials use the same degree -> coefficient convention.
def polynomial_sum(terms):
    result = {}
    for scale, polynomial in terms:
        for degree, coefficient in polynomial.items():
            result[degree] = result.get(degree, Q(0)) + scale * coefficient
    return {degree: coefficient for degree, coefficient in result.items()
            if coefficient}


def polynomial_product(left, right):
    return polynomial_sum((a * b, {i + j: 1})
                          for i, a in left.items() for j, b in right.items())


def polynomial_remainder(left, right):
    result = dict(left)
    while result and max(result) >= max(right):
        shift = max(result) - max(right)
        scale = -Q(result[max(result)]) / right[max(right)]
        result = polynomial_sum([(1, result),
                                 (scale, {i + shift: a for i, a in right.items()})])
    return result


def squarefree(polynomial):
    derivative = {degree - 1: degree * coefficient
                  for degree, coefficient in polynomial.items() if degree}
    a, b = polynomial, derivative
    while b:
        a, b = b, polynomial_remainder(a, b)
    return max(a) == 0


def smoothing_matrices():
    e = [[0, 0, 0, -1], [1, 0, 0, 0],
         [0, 1, 0, 0], [0, 0, 1, 0]]
    f = [[0, 0, 0, 0, 1], [1, 0, 0, 0, 0],
         [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]
    b = [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0],
         [0, 0, 0, 1, 0], [1, 0, 0, 0, 1]]
    t0, t1 = zeros(10, 10), zeros(10, 10)
    for i in range(4):
        for j in range(4):
            t1[i][j] = e[i][j]
        for j in range(5):
            t0[i][4 + j] = b[i][j]
    for i in range(5):
        for j in range(5):
            t1[4 + i][4 + j] = f[i][j]
    t0[4][9] = 1
    t = {0: t0, 1: t1}
    powers = {1: t}
    for degree in range(2, 11):
        powers[degree] = polynomial_matrix_product(powers[degree - 1], t)
    a = [t,
         polynomial_matrix_sum([(1, -1, powers[2]), (Q(1, 3), 0, t),
                                (-Q(1, 3), -5, powers[6])]),
         polynomial_matrix_sum([(1, -2, powers[3])]),
         polynomial_matrix_sum([(1, -3, powers[4]), (-Q(1, 3), -2, powers[3]),
                                (Q(1, 3), -7, powers[8])]),
         polynomial_matrix_sum([(1, -4, powers[5]), (-Q(2, 3), -3, powers[4]),
                                (Q(2, 3), -8, powers[9])])]
    require(all(set(matrix) <= {0, 1} for matrix in a),
            'Laurent denominators did not cancel to affine matrices')
    for left, right in combinations(a, 2):
        require(not polynomial_matrix_sum([
            (1, 0, polynomial_matrix_product(left, right)),
            (-1, 0, polynomial_matrix_product(right, left))]),
            'nonzero commutator in the smoothing')

    # Newton identities calculate det(z I - T) from traces of T^i.
    traces = {i: {degree: sum(matrix[j][j] for j in range(10))
                  for degree, matrix in power.items()}
              for i, power in powers.items()}
    coefficients = [{0: Q(1)}]
    for k in range(1, 11):
        coefficients.append(polynomial_sum([
            (-Q(1, k), polynomial_product(coefficients[k - i], traces[i]))
            for i in range(1, k + 1)]))
    expected = {0: {0: 1}, 4: {4: 1}, 5: {5: -1}, 9: {9: -1}}
    require(all(coefficient == expected.get(k, {})
                for k, coefficient in enumerate(coefficients)),
            'incorrect characteristic polynomial')
    require(squarefree({10: 1, 6: 1, 5: -1, 1: -1}),
            'normalized characteristic polynomial has a repeated root')

    v = polynomial_column({0: identity(10)}, 9)
    columns = [v] + [polynomial_column(matrix, 9) for matrix in a]
    columns += [polynomial_column(polynomial_matrix_product(t, matrix), 9)
                for matrix in a[:4]]
    basis = columns_matrix(columns)
    degree_bound = sum(max((degree for degree, matrix in column.items()
                            if not is_zero(matrix)), default=0)
                       for column in columns)
    cyclic_det = determinant(evaluate(basis, 0))
    require(cyclic_det in (-1, 1), 'special cyclic basis is not unimodular')
    # A polynomial of degree <= degree_bound is determined by this many values.
    require(all(determinant(evaluate(basis, value)) == cyclic_det
                for value in range(degree_bound + 1)),
            'cyclic basis determinant is not constant')
    return a, basis, cyclic_det, degree_bound


# Each quadratic term is (coefficient, first variable, second variable),
# where a,b,c,d,e correspond to 0,1,2,3,4.
QUADRICS = [
    [(1, 0, 4), (-1, 0, 0)],
    [(3, 1, 1), (-1, 0, 1), (-10, 0, 2)],
    [(1, 1, 2), (-3, 0, 3)],
    [(3, 1, 3), (-8, 0, 0), (1, 0, 3)],
    [(3, 1, 4), (-1, 0, 0), (4, 0, 1)],
    [(1, 2, 2), (-3, 0, 0)],
    [(1, 2, 3), (-1, 0, 0), (2, 0, 1)],
    [(1, 2, 4), (1, 0, 2)],
    [(3, 3, 3), (1, 0, 1), (4, 0, 2)],
    [(3, 3, 4), (-1, 0, 2), (2, 0, 3)],
    [(3, 4, 4), (1, 0, 0), (-2, 0, 3)],
]


def scalar_json(value):
    value = Q(value)
    return value.numerator if value.denominator == 1 else str(value)


def matrix_json(matrix):
    return [[scalar_json(entry) for entry in row] for row in matrix]


def verify(include_matrices=False):
    started = time.monotonic()
    a, basis, cyclic_det, degree_bound = smoothing_matrices()
    evaluated_quadrics = []
    for quadric in QUADRICS:
        result = polynomial_matrix_sum([
            (coefficient, 0, polynomial_matrix_product(a[i], a[j]))
            for coefficient, i, j in quadric])
        require(0 not in result, 'a defining quadric survives on the special fibre')
        evaluated_quadrics.append(result)

    monomials2 = list(combinations_with_replacement(range(5), 2))
    monomials3 = list(combinations_with_replacement(range(5), 3))
    index2 = {monomial: i for i, monomial in enumerate(monomials2)}
    index3 = {monomial: i for i, monomial in enumerate(monomials3)}
    quadrics_basis = zeros(15, 15)
    for j in range(4):
        quadrics_basis[index2[(0, j)]][j] = 1
    for j, quadric in enumerate(QUADRICS):
        for coefficient, u, v in quadric:
            quadrics_basis[index2[tuple(sorted((u, v)))]][4 + j] += coefficient
    quadratic_det = determinant(quadrics_basis)
    require(quadratic_det != 0, 'the quadratic quotient does not have the stated basis')
    qinv = inverse(quadrics_basis)
    products = {(i, j): [qinv[r][index2[tuple(sorted((i, j)))]] for r in range(4)]
                for i in range(5) for j in range(5)}

    cubic = zeros(35, 55)
    for j, quadric in enumerate(QUADRICS):
        for i in range(5):
            for coefficient, u, v in quadric:
                cubic[index3[tuple(sorted((i, u, v)))]][5 * j + i] += coefficient
    cubic_rank = rank(cubic)
    require(cubic_rank == 35, 'cubic multiplication rank differs from 35')
    syzygies = nullspace(cubic)
    require(len(syzygies) == 20, 'linear syzygy dimension differs from 20')
    weight_one, weight_two = zeros(80, 55), zeros(100, 11)
    for k, syzygy in enumerate(syzygies):
        require(is_zero(multiply(cubic, [[entry] for entry in syzygy])),
                'invalid linear syzygy')
        for j in range(11):
            for i in range(5):
                entry = syzygy[5 * j + i]
                if not entry:
                    continue
                weight_two[5 * k + i][j] = entry
                for ell in range(5):
                    for r in range(4):
                        weight_one[4 * k + r][5 * j + ell] += entry * products[i, ell][r]
    ranks = rank(weight_one), rank(weight_two)
    require(ranks == (49, 11), 'tangent-constraint ranks differ from (49,11)')
    tangent_upper = 44 + 55 - ranks[0] + 11 - ranks[1]
    require(tangent_upper == 50, 'tangent upper bound differs from 50')

    translations, smoothing = zeros(55, 5), zeros(55, 1)
    for j, quadric in enumerate(QUADRICS):
        for coefficient, u, v in quadric:
            translations[5 * j + v][u] += coefficient
            translations[5 * j + u][v] += coefficient
    basis0_inverse = inverse(evaluate(basis, 0))
    for j, quadric in enumerate(evaluated_quadrics):
        derivative = quadric.get(1, zeros(10, 10))
        tangent_value = multiply(basis0_inverse, [[row[9]] for row in derivative])
        require(all(tangent_value[i][0] == 0 for i in (0, 6, 7, 8, 9)),
                'smoothing direction has a component outside weight one')
        for i in range(5):
            smoothing[5 * j + i][0] = tangent_value[1 + i][0]
    require(is_zero(multiply(weight_one, translations)),
            'a translation violates the tangent constraints')
    require(is_zero(multiply(weight_one, smoothing)),
            'the smoothing direction violates the tangent constraints')
    translation_rank = rank(translations)
    transverse_rank = rank([row + direction for row, direction in zip(translations, smoothing)])
    require((translation_rank, transverse_rank) == (5, 6),
            'translation and smoothing ranks differ from (5,6)')

    barycentre = []
    for matrix in a:
        trace = {degree: Q(sum(coefficient[i][i] for i in range(10)), 10)
                 for degree, coefficient in matrix.items()}
        barycentre.append({str(degree): scalar_json(coefficient)
                           for degree, coefficient in trace.items() if coefficient})
        centered = polynomial_matrix_sum([(1, 0, matrix)] +
                    [(-coefficient, degree, {0: identity(10)})
                     for degree, coefficient in trace.items()])
        require(all(sum(coefficient[i][i] for i in range(10)) == 0
                    for coefficient in centered.values()), 'trace subtraction failed')

    result = {
        'status': 'passed',
        'arithmetic': 'Python integers and fractions; polynomial identities over Q',
        'smoothing_matrix_entry_degrees': [max(matrix) for matrix in a],
        'all_commutators_zero': True,
        'cyclic_basis_determinant': scalar_json(cyclic_det),
        'cyclic_determinant_degree_bound': degree_bound,
        'cyclic_determinant_integer_evaluations': degree_bound + 1,
        'characteristic_polynomial': 'z*(z^4+s^4)*(z^5-s^5)',
        'normalized_characteristic_polynomial_squarefree': True,
        'all_eleven_quadrics_vanish_as_operators': True,
        'quadratic_basis_determinant': scalar_json(quadratic_det),
        'hilbert_function': [1, 5, 4],
        'cubic_multiplication': {'rows': 35, 'columns': 55, 'rank': cubic_rank},
        'linear_syzygies': len(syzygies),
        'weight_one_constraints': {'rows': 80, 'columns': 55, 'rank': ranks[0]},
        'weight_two_constraints': {'rows': 100, 'columns': 11, 'rank': ranks[1]},
        'tangent_dimension_upper_bound': tangent_upper,
        'tangent_dimension': 50,
        'dimension_equality_reason': 'the free cyclic smoothing puts the point on the 50-dimensional principal component',
        'homogeneous_tangent_weights': {'0': 44, '1': 6},
        'translation_tangent_rank': translation_rank,
        'translations_plus_smoothing_rank': transverse_rank,
        'smoothing_barycentre_by_power_of_s': barycentre,
        'centered_family_defined_by_trace_subtraction': True,
        'elapsed_seconds': round(time.monotonic() - started, 3),
    }
    if include_matrices:
        result['matrices'] = {
            'quadratic_basis': matrix_json(quadrics_basis),
            'cubic_multiplication': matrix_json(cubic),
            'linear_syzygy_columns': [list(row) for row in zip(*[map(scalar_json, v) for v in syzygies])],
            'weight_one_constraints': matrix_json(weight_one),
            'weight_two_constraints': matrix_json(weight_two),
            'translations': matrix_json(translations),
            'smoothing_direction': matrix_json(smoothing),
            'multiplication_matrices_by_power_of_s': [
                {str(degree): matrix_json(coefficient) for degree, coefficient in matrix.items()}
                for matrix in a],
        }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--output', type=Path, metavar='FILE',
                        help='create a JSON certificate; refuse to overwrite an existing file')
    parser.add_argument('--matrices', action='store_true',
                        help='retain the rational matrix rows in the optional JSON certificate')
    args = parser.parse_args()
    if args.output is not None and args.output.exists():
        parser.error(f'output file already exists: {args.output}')
    result = verify(args.matrices)
    print('OK smoothing: five commuting affine matrices; cyclic determinant ' +
          str(result['cyclic_basis_determinant']) + '; generic spectrum has ten distinct points.')
    print('OK special fibre: all eleven quadrics vanish; Hilbert function (1,5,4).')
    print('OK cubic multiplication rank 35; linear syzygy dimension 20.')
    print('OK tangent constraints: weight-one rank 49, weight-two rank 11; tangent dimension 50.')
    print('OK translation rank 5; translations plus smoothing rank 6; centered normal weight 1.')
    if args.output is not None:
        with args.output.open('x', encoding='utf-8') as stream:
            json.dump(result, stream, indent=2)
            stream.write('\n')
        print(f'Certificate created: {args.output}')
    else:
        print('All ten-point witness checks passed; no files written.')


if __name__ == '__main__':
    main()
