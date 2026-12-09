"""Reproduce Appendix A using Python 3 (and, optionally, GAP 4)."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    base = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tex', type=Path, default=base.parent / 'main.tex',
                        help='article source containing the eleven contributions')
    parser.add_argument('--gap-source', type=Path, help='local copy of Brundan supero.gap')
    args = parser.parse_args()
    tex = args.tex.resolve()
    if not tex.is_file():
        parser.error(f'Article source not found at {tex}. Use --tex PATH.')
    published = json.loads((base / 'gap_historical.json').read_text())
    expected_hash = digest(base / 'seed_dag.reconstructed.json')
    if published['certificate_sha256'] != expected_hash:
        raise ValueError('archived GAP comparison refers to a different certificate')
    with tempfile.TemporaryDirectory(prefix='ext-seed-') as temporary:
        root = Path(temporary)
        work = root / 'computation'
        work.mkdir()
        article = root / 'manuscript'
        article.mkdir()
        shutil.copyfile(tex, article / 'lt_integrated.tex')
        names = ['reconstruct.py','kl_exact.py','check_seed.py','check_canonical.py']
        for name in names:
            shutil.copyfile(base / name, work / name)
        def run(name, *arguments):
            return subprocess.run([sys.executable,'-E',str(work / name),*arguments],
                                  check=True,capture_output=True,text=True)
        run('reconstruct.py')
        certificate = work / 'seed_dag.reconstructed.json'
        if digest(certificate) != expected_hash:
            raise ValueError('regenerated certificate differs from the archived bytes')
        print(f'Reconstruction matched the distributed certificate: {expected_hash}.')
        print(run('check_canonical.py',str(certificate)).stdout.strip())
        run('check_seed.py')
        report = json.loads((work / 'independent_check.json').read_text())
        print(f'Inverse check: {report["full_inverse_identities_checked"]} entries in '
              f'the two matrix products and {report["target_column_identities_checked"]} '
              f'target-column entries; {report["tex_contribution_rows_matched"]} source '
              f'table rows matched. Q = -q^5; p = q^5.')
        if args.gap_source is not None:
            if not shutil.which('gap'):
                raise RuntimeError('Install GAP 4 or omit --gap-source.')
            if digest(args.gap_source) != published['published_source_sha256']:
                raise ValueError('The supplied GAP file differs from the archived version.')
            shutil.copyfile(base / 'compare_gap.py', work / 'compare_gap.py')
            shutil.copyfile(args.gap_source, work / 'supero.gap')
            print(run('compare_gap.py').stdout.strip())
if __name__ == '__main__':
    main()
