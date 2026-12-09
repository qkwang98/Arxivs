"""Compare every complete seed row with Brundan's published GAP program.

Run after reconstruct.py. Requires GAP and the unmodified supero.gap file
downloaded from https://pages.uoregon.edu/brundan/papers/supero.gap.
No network requests are made by this script.
"""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

base = Path(__file__).resolve().parent
source = base / 'supero.gap'
data = json.loads((base / 'seed_dag.reconstructed.json').read_text())
assert source.is_file(), 'The published supero.gap file is required'
gap = shutil.which('gap')
assert gap, 'GAP is required for this additional cross-check'

def polynomial(terms):
    return '+'.join(f'({c})*q^({i})' for i, c in terms) or '0*q'

script = [f'Read({json.dumps(str(source))});;',
          f'n:={data["even_positions"]};; m:={data["odd_positions"]};;',
          'Print("GAP ",GAPInfo.Version,"\\n");;']
count = 0
for node in data['nodes']:
    if node['row'] is None:
        continue
    expected = '[' + ','.join(
        '[' + polynomial(term['D']) + ',' + str(term['label']) + ']'
        for term in node['row']) + ']'
    script.extend([f'actual:=Bsub({node["label"]},fail);;',
                   f'expected:={expected};;',
                   'if Set(actual)<>Set(expected) then '
                   'Print("ROW FAILURE\\n"); FORCE_QUIT_GAP(1); fi;',
                   f'Print("row {count} OK\\n");;'])
    count += 1
assert count == 65
marker = f'ALL {count} COMPLETE ROWS MATCH PUBLISHED GAP'
script.extend([f'Print("{marker}\\n");;', 'QUIT;'])
with tempfile.TemporaryDirectory(prefix='lt-gap-') as folder:
    runner = Path(folder) / 'compare.g'
    runner.write_text('\n'.join(script) + '\n')
    result = subprocess.run([gap, '-q', '-b', str(runner)],
                            text=True, capture_output=True, timeout=300)
output = result.stdout + result.stderr
(base / 'gap_rows.log').write_text(output)
assert result.returncode == 0 and marker in output, output
assert 'Error' not in output and 'Syntax warning' not in output, output
report = {'status': 'PASS', 'rows_compared': count,
          'comparison': 'exact equality of all polynomial terms in complete rows',
          'gap_version_line': next(x for x in output.splitlines() if x.startswith('GAP ')),
          'published_source_url': 'https://pages.uoregon.edu/brundan/papers/supero.gap',
          'published_source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
          'certificate_sha256': hashlib.sha256((base / 'seed_dag.reconstructed.json').read_bytes()).hexdigest(),
          'limitation': 'Reproduction of the published canonical algorithm for these 65 rows, not a formal proof of category O or an all-parameter Ext computation.'}
(base / 'gap_comparison.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
