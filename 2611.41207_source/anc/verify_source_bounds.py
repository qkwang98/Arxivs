#!/usr/bin/env python3
"""Verify the point-algebra coefficient bounds and variational constants.

The finite bound is
    U(n,d) = sum(min([z^j]h(z)^(n-1), [z^(mu-j)]h(z)^(n-1)))
for 0 <= j <= mu, where h is the compressed point Hilbert function.
It bounds the dimension of the canonical alternating quotient, as proved
in Proposition "A bound from the point algebra" of the manuscript.

All comparisons use Python integers and fractions. Decimal ratios in the
terminal output are for reading only. The exponential enclosures use a
Taylor polynomial and a rational upper bound on its remaining tail.

Run:
    python verify_source_bounds.py
    python verify_source_bounds.py --output source-bounds-certificate.json
    python verify_source_bounds.py --coefficients --output full-source-bounds.json

The default writes no files. --output creates the named JSON file and
refuses to overwrite any existing file. --coefficients retains every
coefficient of h(z)^(n-1) in that optional certificate.
"""

from math import comb, factorial
from fractions import Fraction
from pathlib import Path
import argparse
import json

def require(condition, message):
    if not condition:
        raise ValueError(message)


def convolution(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def point_hilbert(n, d):
    h = []
    left = n
    j = 0
    while left:
        v = min(left, comb(d + j - 1, d - 1))
        h.append(v)
        left -= v
        j += 1
    return h


def record(n, d, rational_ceiling=None, include_coefficients=False):
    h = point_hilbert(n, d)
    mu = sum(j * a for j, a in enumerate(h))
    degree_variables = d * (n - 1)
    a = mu // 2
    compressed = (2 * comb(degree_variables + a, degree_variables)
                  if mu % 2 else
                  comb(degree_variables + a, degree_variables)
                  + comb(degree_variables + a - 1, degree_variables))
    coefficients = [1]
    for _ in range(n - 1):
        coefficients = convolution(coefficients, h)
    exact_upper = sum(min(coefficients[j], coefficients[mu - j])
                      for j in range(mu + 1))
    fac = factorial(n)
    ratio = Fraction(exact_upper, fac)
    s = len(h) - 1
    r = h[-1]
    shell = comb(d + s - 1, d - 1)
    min_alternants = comb(shell, r)
    next_alternants = (comb(d + s, d - 1) * comb(shell, r - 1)
                       + (comb(d + s - 2, d - 1) * comb(shell, r + 1)
                          if r < shell else 0)
                       - d * min_alternants)
    require(next_alternants > 0, "next alternating dimension is not positive")
    result = {
        'n': n, 'd': d, 'point_hilbert': h, 'mu': mu,
        'essential_variables': degree_variables,
        'factorial': fac, 'compressed_upper': compressed,
        'tensor_source_upper': exact_upper,
        'upper_ratio_numerator': ratio.numerator,
        'upper_ratio_denominator': ratio.denominator,
        'upper_ratio_decimal': float(ratio),
        'minimum_alternating_dimension': min_alternants,
        'centered_next_alternating_dimension': next_alternants,
        'interpretation': 'Upper bound on the rank of the alternating pairing.',
    }
    if include_coefficients:
        result['tensor_coefficients'] = coefficients
    if rational_ceiling is not None:
        ceiling = Fraction(*rational_ceiling)
        require(exact_upper * ceiling.denominator < fac * ceiling.numerator,
                f"strict source bound failed for (n,d)=({n},{d})")
        result['verified_strict_rational_ceiling'] = {
            'numerator': ceiling.numerator, 'denominator': ceiling.denominator,
            'positive_integer_gap': fac * ceiling.numerator - exact_upper * ceiling.denominator,
        }
    return result


def exponential_interval(x, terms=100):
    """Exact enclosure by Taylor series and a geometric majorant of its tail."""
    x = Fraction(x)
    if x < 0:
        low, high = exponential_interval(-x, terms)
        return 1 / high, 1 / low
    require(x < terms + 2, "Taylor remainder ratio must be less than one")
    term = Fraction(1)
    total = term
    for j in range(1, terms + 1):
        term *= x / j
        total += term
    following = term * x / (terms + 1)
    tail_upper = following / (1 - x / (terms + 2))
    return total, total + tail_upper


def variational_certificate(d, a, ceiling):
    a = Fraction(*a)
    ceiling = Fraction(*ceiling)
    c = Fraction(d, 2 * (d + 1))
    exp1 = exponential_interval(1 + c * a)
    exp2 = exponential_interval(1 - (1 - c) * a)
    truncated = sum(a**j / factorial(j) for j in range(d))
    prefactor = Fraction(factorial(d), 1) / a**d
    upper = prefactor * (exp1[1] - truncated * exp2[0])
    lower = prefactor * (exp1[0] - truncated * exp2[1])
    require(0 < lower <= upper < ceiling, f"variational bound failed in dimension {d}")
    rho_upper = (Fraction(factorial(d), 2**d * (d + 1)**d)
                 * exponential_interval(d + 1)[1])
    require(rho_upper < 1, f"rho bound failed in dimension {d}")
    return {
        'd': d, 'test_a': [a.numerator, a.denominator],
        'beta_strict_upper': [ceiling.numerator, ceiling.denominator],
        'variational_value_interval': [[lower.numerator, lower.denominator],
                                      [upper.numerator, upper.denominator]],
        'rho_rigorous_upper': [rho_upper.numerator, rho_upper.denominator],
        'exponential_enclosure': 'Taylor through order100, geometric positive-tail majorant; reciprocals for negative arguments',
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--output', type=Path, metavar='FILE',
                        help='create a JSON certificate; refuse to overwrite an existing file')
    parser.add_argument('--coefficients', action='store_true',
                        help='include the full coefficient lists in the optional JSON certificate')
    args = parser.parse_args()
    if args.output is not None and args.output.exists():
        parser.error(f'output file already exists: {args.output}')
    rows = [record(n, d, ceiling, args.coefficients) for n, d, ceiling in
            [(20, 4, None), (96, 3, None),
             (70, 4, (12181, 10**6)), (120, 3, (208011, 10**6))]]
    constants = [variational_certificate(3, (193, 25), (630068, 10**6)),
                 variational_certificate(4, (489, 50), (352215, 10**6))]
    payload = {
        'status': 'passed',
        'formula': 'U(n,d)=sum_{j=0}^{mu} min([z^j]h(z)^(n-1),[z^(mu-j)]h(z)^(n-1))',
        'arithmetic': 'Python integers and fractions',
        'records': rows,
        'asymptotic_constant_certificates': constants,
    }
    for row in rows:
        prefix = f"OK (n,d)=({row['n']},{row['d']}): mu={row['mu']}; "
        if 'verified_strict_rational_ceiling' in row:
            ceiling = row['verified_strict_rational_ceiling']
            print(prefix + f"U/n! < {ceiling['numerator']}/{ceiling['denominator']}; "
                  'strict inequality verified by a positive integer gap.')
        else:
            print(prefix + f"U/n! = {row['upper_ratio_decimal']:.12g} (decimal display); "
                  'integer coefficient sum computed.')
    for item in constants:
        numerator, denominator = item['beta_strict_upper']
        print(f"OK beta_{item['d']} < {numerator}/{denominator}; "
              'rational exponential enclosure verified.')
    if args.output is not None:
        with args.output.open('x', encoding='utf-8') as stream:
            json.dump(payload, stream, indent=2)
            stream.write('\n')
        print(f'Certificate created: {args.output}')
    else:
        print('All source-bound checks passed; no files written.')


if __name__ == '__main__':
    main()
