#!/usr/bin/env python3
"""Verify the rational constants in the fixed relative alternating-band proof.

Requires Python 3's standard library. Run: python verify_band_bounds.py
No files are read or written, and no floating-point arithmetic is used.

The analytic inputs used in the manuscript are:

  rho_3 = 3*e^4/256;
  log(1+x) <= x;
  log(1+x) <= x-x^2/2+x^3/3 for 0 <= x <= 1;
  log((1+x)/(1-x)) > 2*(x+x^3/3) for 0 < x < 1.

After splitting the defining integral for R_3(a) at one, these give

  R_3(a) <= 6/a + 12/a^3,
  R_3(a) <= 31/(6*a) + 1231/(108*a^3).

The code reconstructs both integral coefficients, bounds e by a factorial
series and geometric tail, and checks every rational comparison leading to
the rates 24/25 and 49/50. The expected fractions are the retained rational
certificates. A failed check exits with a nonzero status.
"""

from fractions import Fraction as F
from math import factorial
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    try:
        # The first omitted term is 1/14!. Subsequent ratios are at most
        # 1/15, and become strictly smaller, so this is a strict upper bound.
        exp_upper = sum((F(1, factorial(k)) for k in range(14)), F(0))
        exp_upper += F(1, factorial(14)) / (1 - F(1, 15))
        require(exp_upper == F("3317652307271/1220496076800"),
                "factorial-series bound differs from its certificate")
        rho3_upper = F(3, 256) * exp_upper**4
        require(rho3_upper == F(
            "121150016771890681833574998041461142873687219088481/"
            "189349543130284934514583111510007118770995200000000"),
            "rho_3 bound differs from its certificate")
        require(rho3_upper < F(16, 25), "rho_3 < 16/25 comparison failed")
        require(F(3, 1250) * exp_upper**5 < F(357, 1000),
                "rho_4 < 357/1000 comparison failed")

        # Integrate 6*(1+v^2)*exp(-k*a*v)/k term by term for k=1,2,3.
        linear_coefficient = 6 * sum((F((-1)**(k+1), k**2)
                                      for k in range(1, 4)), F(0))
        cubic_coefficient = 12 * sum((F((-1)**(k+1), k**4)
                                     for k in range(1, 4)), F(0))
        require(linear_coefficient == F(31, 6), "incorrect coefficient of 1/a")
        require(cubic_coefficient == F(1231, 108), "incorrect coefficient of 1/a^3")

        cases = [
            (F(1, 125), 32, F(6), F(12), F(1, 5), F(3, 2),
             F("413559/1024000"), F(152, 375), F(24, 25)),
            (F(1, 100), 26, linear_coefficient, cubic_coefficient,
             F(17, 81), F(49, 32), F("4027679/9491040"),
             F(679048, 1594323), F(49, 50)),
        ]
        results = []
        for epsilon, a, first, third, x, log_argument, recorded_correction, recorded_log, rate in cases:
            # 3*log(1+epsilon) <= 3*epsilon, plus a*3*epsilon/4 and R_3(a).
            correction = 3 * epsilon + F(3 * a, 4) * epsilon + first / a + third / a**3
            log_lower = 2 * (x + x**3 / 3)
            require(correction == recorded_correction,
                    f"correction differs from certificate for epsilon={epsilon}")
            require(F(0) < x < F(1), "logarithm series parameter is outside (0,1)")
            require((1 + x) / (1 - x) == log_argument, "incorrect logarithm argument")
            require(log_lower == recorded_log, "logarithm lower bound differs from certificate")
            require(correction < log_lower, f"strict logarithm comparison failed for epsilon={epsilon}")
            require(F(16, 25) * log_argument == rate < 1, "incorrect final exponential rate")
            results.append((epsilon, a, correction, log_lower, log_argument, rate))
    except ValueError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1

    print("OK factorial-series bound: rho_3 < 16/25 and rho_4 < 357/1000.")
    print("OK integral coefficients: 31/6 and 1231/108.")
    for epsilon, a, correction, log_lower, log_argument, rate in results:
        print(f"OK epsilon={epsilon}, a={a}: {correction} < {log_lower} "
              f"< log({log_argument}); rate < {rate}.")
    print("All rational band-bound checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
