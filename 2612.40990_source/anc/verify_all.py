"""Verify the certificates, the printed coefficients and the old/new comparison."""
import hashlib, json, re, subprocess, sys
from pathlib import Path

root=Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Use Python without -O or -OO.")

def read(name):
    path=root/name
    if name.endswith(".tex") and not path.is_file() and root.name=="anc":
        path=root.parent/name
    return path.read_text(encoding="utf8")

def check():
    if (root/"SHA256SUMS").exists():
        for line in read("SHA256SUMS").splitlines():
            h,name=line.split("  ",1)
            assert hashlib.sha256((root/name).read_bytes()).hexdigest()==h,name
        print("Manifest OK")
    for prog,record in [('check_binary','binary-checks'),('check_interpolation','interpolation-checks'),
                        ('exact','exact-checks'),('cuts','cuts'),('minimal','minimal')]:
        out=subprocess.check_output([sys.executable,'-B',prog+'.py'],cwd=root)
        assert json.loads(out)==json.loads(read(record+'.json')),prog
        print(prog,'OK',flush=True)
    data=json.loads(read('relations.json'))
    assert data['scale'][2:4]==[3251404800,27530294722560000]
    assert data['scale'][4:]==[2**(8*i-1)*3**((5*i-1)//2)*35**i for i in range(4,11)]
    body=read('identities.tex').split(r'\begin{align*}')[1].split(r'\end{align*}')[0]
    body=re.sub(r'\\mathtt(?:\{AA\}| A)',lambda x:'AA' if '{AA}' in x[0] else 'A',body)
    eqs=re.split(r'E_\{(\d+)\}',body)
    assert eqs[1::2]==list(data['relations'])
    count=0
    for key,s in zip(eqs[1::2],eqs[2::2]):
        pairs=re.findall(r'([+-]?\d+)\[([4-9A]+)\]',s)
        expected={m:a for m,a in data['relations'][key].items() if m[0] not in '23'}
        assert len(pairs)==len(expected) and {m:int(a) for a,m in pairs}==expected,key
        count+=len(pairs)
    assert count==42
    comp=json.loads(read('minimal.json'))
    tab=read('classification.tex').split(r'\begin{corollary}[Minimal lists]')[1]
    entries=lambda s:tuple(map(int,s.split(',')))
    printed=[entries(s) for s in re.findall(r'\(([\d,]+)\)',tab.split(r'\end{corollary}')[0]) if s.count(',')==5]
    assert [list(x) for x in printed]==comp['by_rows']['minimal']==comp['by_slots']['minimal']
    old={tuple(x['sequence']) for x in comp['old']}
    assert len(set(printed)&old)==5
    replaced=set()
    for prefix,a,b in re.findall(r'(\d+(?:,\d+){4})&(\d+)\\to(\d+)',tab):
        assert int(a)>int(b) and int(a)%int(b)==0
        replaced.add(tuple(sorted((*entries(prefix),int(a)))))
        assert tuple(sorted((*entries(prefix),int(b)))) in printed
    assert len(replaced)==8 and replaced==old-set(printed)
    print('TeX OK: 42 coefficients, 11 minimal lists, 8 reductions')

if __name__=='__main__':check()
