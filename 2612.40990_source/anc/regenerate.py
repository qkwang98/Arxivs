"""Optional regeneration with SymPy 1.14.0. Only reads the certificate."""
from exact import *
from sympy.polys.matrices import DomainMatrix
sc,pts=sample()
print(sc,flush=True)
res={}
for w in range(16,21):
    ms,A=mat(pts,w)
    assert rank(A,100003)==dim(w)
    B=DomainMatrix.from_list_sympy(len(A),len(ms),A).to_dense()
    Z=B.nullspace().to_list()
    v=list(map(int,Z[-1]))
    g=gcd(*v)
    out={m:x//g for m,x in zip(ms,v) if x}
    assert all(sum(ev(pt,m)*x for m,x in out.items())==0 for pt in pts)
    print(w,{m:x for m,x in out.items()if m[0] not in '23'},flush=True)
    res[w]=out
obj=json.loads(Path(__file__).with_name('relations.json').read_text())
assert sc==obj['scale']
for w,v in res.items():
    expect=obj["relations"][str(w)]
    assert v==expect or {t:-c for t,c in v.items()}==expect
print('All five primitive relations regenerated up to sign.')
