COMPUTATIONAL CERTIFICATES
Counterexamples to Haiman's conjectures in every dimension greater than two
Eren Ercan
30 November 2026

Requirements
------------
Python 3.10 or newer and NumPy. The checks were run with Python 3.12.14
and NumPy 2.3.5. The ten-point witness, source-bound and band-bound
checkers use only the Python standard library. The four-dimensional
collision checker also uses only the standard library. NumPy accelerates
the twelve-/fifteen-point checker; its --pure-python option is available.

Install the numerical dependency, if needed:
    python -m pip install numpy

Run all checks from this directory:
    python run_checks.py

The runner reports one PASS line for each calculation. It performs no
network requests and writes no certificate files. On failure it prints
the failing checker's diagnostic and returns a nonzero exit status.

Individual checks
-----------------
python verify_ten_point_witness.py
    Reconstructs the ten-point smoothing and verifies the Hilbert
    function (1,5,4), cubic multiplication rank 35, tangent constraint
    ranks 49 and 11, tangent dimension 50, and primitive normal weight.
    ten-point-witness-certificate.json retains the rational matrices.

python verify_dimension_three.py
    Checks the ten adjacent collision-n96-d3.json through
    collision-n105-d3.json files. Reconstructs the evaluation and
    Jacobian matrices, checks the four-dimensional translation/dilation
    kernel, all selected minors, recorded determinants and checksums.
    The Jacobian ranks are 3n-4 for n=96,...,105.
    To select the endpoints: python verify_dimension_three.py --length 96 105

python verify_dimension_four.py
    Checks collision ranks 4n-5 for n=20,...,26 at the two primes 32003
    and 65521. At length 20 it checks the cubic syzygies and the negative
    tangent dimensions 25,0,0. Coordinates are embedded in the script.

python verify_twenty_obstruction.py --primes 32003 65521
    Reconstructs the quadratic obstruction from the filtered-flatness
    equations. It has rank 154 modulo each prime, with selected minor
    determinants 31262 and 52764, respectively. This gives the
    characteristic-zero lower bound used to prove h_20 <= 2^30.
    The script imports its adjacent verify_dimension_four.py.
    twenty-obstruction-certificate.json records both computations.

python verify_tangents_twelve_fifteen.py --case all
    Reconstructs the normalized associative algebra-law linearizations,
    gauge directions and nonzero minors. It proves negative tangent
    upper bounds 6,0,0,0 at (1,5,6) and 12,0,0,0 at (1,11,3).
    All configurations and minor indices are embedded in the script.

python verify_source_bounds.py
    Computes the point-algebra coefficient bounds for (n,d)=(20,4),
    (96,3), (70,4), (120,3). It verifies the strict bounds
    U(70,4)/70! < 12181/10^6 and U(120,3)/120! < 208011/10^6,
    together with beta_3 < 0.630068 and beta_4 < 0.352215.
    source-bounds-certificate.json records integer and rational evidence.

python verify_band_bounds.py
    Uses fractions to verify the rates 24/25 and 49/50 for the relative
    alternating bands, and rho_3 < 16/25 and rho_4 < 357/1000.

Meaning of the certificates
--------------------------
Integer and rational checks are performed without floating-point
rounding. For a rational matrix with denominators invertible modulo p,
a nonzero minor modulo p proves the same rank lower bound over Q.
The paper gives the geometric upper bounds when a rank equality is
needed. The quadratic-obstruction argument uses only the lower bound.
Decimal displays are for readability; they are not the certificates.
