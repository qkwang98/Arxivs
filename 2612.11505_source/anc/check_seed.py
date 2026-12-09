"""Engine-independent finite certificate checker: imports neither canonical engine.
Full exact matrix inverse and both multiplication identities, plus TeX table parsing.
This checks inversion conditional on the supplied canonical rows, not canonicality.
"""
import json,re,hashlib
from pathlib import Path
base=Path(__file__).resolve().parent
P=base/'seed_dag.reconstructed.json'; data=json.loads(P.read_text())
nodes={tuple(r['label']):r for r in data['nodes']}; assert len(nodes)==len(data['nodes'])
s=tuple(data['source']);f=tuple(data['target']);m=data['even_positions'];N=m+data['odd_positions']

def poly(p):
 assert p==sorted(p) and len({i for i,c in p})==len(p)
 assert all(type(i)==int and i>=0 and type(c)==int and c!=0 for i,c in p)
 a=[0]*(max((i for i,c in p),default=-1)+1)
 for i,c in p:a[i]=c
 return tuple(a)
def clean(a):
 a=list(a)
 while a and not a[-1]:a.pop()
 return tuple(a)
def add(a,b):return clean([(a[i] if i<len(a)else 0)+(b[i] if i<len(b)else 0)for i in range(max(len(a),len(b)))])
def neg(a):return tuple(-x for x in a)
def mul(a,b):
 if not a or not b:return ()
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return clean(c)
def dominates(a,b):
 assert len(a)==len(b)==N
 # Only thresholds where a step function can change, plus one above all.
 for h in sorted(set(a+b)|{max(a+b)+1}):
  aa=[(1 if i<m else -1)*int(v>=h)for i,v in enumerate(a)]
  bb=[(1 if i<m else -1)*int(v>=h)for i,v in enumerate(b)]
  assert sum(aa)==sum(bb),('different block',a,b,h)
  if any(sum(aa[:j])<sum(bb[:j])for j in range(1,N+1)):return False
 return True
rows={};edges={}
for u,r in nodes.items():
 assert dominates(f,u) and dominates(u,s)
 if u==f:
  assert r['row'] is None and poly(r['Q'])==(1,);rows[u]={u:(1,)};edges[u]=[];continue
 row={tuple(t['label']):poly(t['D'])for t in r['row']}
 assert len(row)==len(r['row']) and row[u]==(1,)
 for v,p in row.items():
  assert dominates(v,u)
  assert all(c>=0 for c in p)
  if v!=u:assert p and p[0]==0
 rows[u]=row;edges[u]=[v for v in row if v!=u and dominates(f,v)]
 assert all(v in nodes for v in edges[u]),('unclosed',u)
active=set();done=set();order=[]
def visit(u):
 assert u not in active,('cycle',u)
 if u in done:return
 active.add(u)
 for v in edges[u]:visit(v)
 active.remove(u);done.add(u);order.append(u)
visit(s);assert done==set(nodes);order.reverse();ix={u:i for i,u in enumerate(order)};n=len(order)
D=[[rows[u].get(v,())for v in order]for u in order]
assert all(not D[i][j]for i in range(n)for j in range(i))
assert all(D[i][i]==(1,)for i in range(n))
# Invert by exact Gauss-Jordan elimination, not the canonical engine recurrence.
A=[row[:]for row in D];B=[[(1,)if i==j else ()for j in range(n)]for i in range(n)]
for j in range(n-1,-1,-1):
 for i in range(j):
  factor=A[i][j]
  if not factor:continue
  for k in range(n):
   A[i][k]=add(A[i][k],neg(mul(factor,A[j][k])))
   B[i][k]=add(B[i][k],neg(mul(factor,B[j][k])))
assert A==[[(1,)if i==j else ()for j in range(n)]for i in range(n)]
for left,right in [(D,B),(B,D)]:
 for i in range(n):
  for j in range(n):
   acc=()
   for k in range(n):acc=add(acc,mul(left[i][k],right[k][j]))
   assert acc==((1,)if i==j else ()),('matrix inverse',i,j)
for u,r in nodes.items():assert B[ix[u]][ix[f]]==poly(r['Q'])
assert B[ix[s]][ix[f]]==(0,0,0,0,0,-1)
# Independently read every displayed row from the current TeX, not hand-copied constants.
tex=base.parent/'manuscript'/'lt_integrated.tex'
def monomial(x):
 z=re.fullmatch(r'(-?)q(?:\^(\d+))?',x.strip());assert z,x
 k=int(z[2]or 1);return (0,)*k+((-1 if z[1]else 1),)
displayed={}
for line in tex.read_text().splitlines():
 match=re.fullmatch(r'\$\(([^$]+)\)\$ & \$([^$]+)\$ & \$([^$]+)\$ & \$([^$]+)\$\\\\',line)
 if not match:continue
 v=tuple(map(int,match[1].replace('\\mid',',').split(',')))
 displayed[v]=tuple(monomial(match[j])for j in (2,3,4))
actual={v:(d,B[ix[v]][ix[f]],neg(mul(d,B[ix[v]][ix[f]])))for v,d in rows[s].items()if v!=s and v in ix and B[ix[v]][ix[f]]}
assert displayed==actual,(displayed,actual)
report={'status':'PASS finite exact inversion certificate','nodes':n,'rows':len(nodes)-1,'terms':sum(len(r['row']or [])for r in nodes.values()),'full_inverse_identities_checked':2*n*n,'target_column_identities_checked':n,'tex_contribution_rows_matched':len(displayed),'seed_Q':[[5,-1]],'seed_p':[[5,1]],'dag_sha256':hashlib.sha256(P.read_bytes()).hexdigest(),'tex_sha256':hashlib.sha256(tex.read_bytes()).hexdigest(),'scope_limit':'This checker proves inversion and final-manuscript table identity conditional on the supplied rows. The separate GAP comparison checks row reproducibility. Category O is not formalized.'}
(base/'independent_check.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
