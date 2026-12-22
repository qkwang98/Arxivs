Exact certificates for Appendix A
Tested with Python 3.12.16 and SymPy 1.14.0.
Both incomplete.py and r1_independant.py require SymPy.
Run from this directory without -O so that assertions stay enabled:
  python3 -B ideaux.py
  python3 -B r1_independant.py
  python3 -B incomplete.py
The scripts are not executed when compiling the article.
For the five supports with neither parity complete, incomplete.py checks
square-free leading monomials and all prime intersections.
