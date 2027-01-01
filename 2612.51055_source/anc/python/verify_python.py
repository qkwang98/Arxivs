"""Check all 24 numerical scripts against their saved standard output."""
from pathlib import Path
import sys, subprocess, concurrent.futures, hashlib
if not __debug__:
    raise SystemExit("Run without optimisation. The calculations use assertions.")
root = Path(__file__).resolve().parent
def verify(script):
    name = script.stem.removeprefix('HitchinLanglands_')
    output = (root / 'outputs' / (name+'.txt')).read_bytes()
    proc = subprocess.run([sys.executable, '-B', script.name], cwd=root, stdout=subprocess.PIPE,check=True)
    if proc.stdout != output:
        raise SystemExit(f"Unexpected output from {script.name}. Inspect before accepting it.")
    return 'PASS   '+script.name+'   '+hashlib.sha256(output).hexdigest()

if __name__ == "__main__":
    import sympy
    print("Python",sys.version.split()[0],"SymPy",sympy.__version__)
    scripts = sorted(root.glob('HitchinLanglands_*_v*.py'))
    if len(scripts)!=24:
        raise SystemExit("Expected 24 scripts")
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        for msg in pool.map(verify,scripts):
            print(msg,flush=True)
    print("All 24 scripts completed with matching output. Hashes refer to standard output.")
