#!/usr/bin/env python3
"""Run all computational checks accompanying the Haiman counterexamples."""
from pathlib import Path
import os
import subprocess
import sys
import time


def main():
    directory = Path(__file__).resolve().parent
    commands = [
        ("Ten-point witness", "verify_ten_point_witness.py"),
        ("Three-dimensional collisions", "verify_dimension_three.py"),
        ("Four-dimensional collisions and tangent", "verify_dimension_four.py"),
        ("Twenty-point quadratic obstruction", "verify_twenty_obstruction.py",
         "--primes", "32003", "65521"),
        ("Twelve- and fifteen-point tangents", "verify_tangents_twelve_fifteen.py",
         "--case", "all"),
        ("Point-algebra coefficient bounds", "verify_source_bounds.py"),
        ("Alternating degree-band bounds", "verify_band_bounds.py"),
    ]
    environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    started = time.monotonic()
    for title, filename, *arguments in commands:
        result = subprocess.run(
            [sys.executable, str(directory / filename), *arguments],
            cwd=directory, env=environment, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if result.returncode:
            print(f"FAILED: {title}", flush=True)
            print(result.stdout, end="", flush=True)
            return result.returncode
        print(f"PASS: {title}", flush=True)
    print(f"All seven checks passed in {time.monotonic() - started:.2f} seconds.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
