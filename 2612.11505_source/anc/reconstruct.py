from kl_exact import Model,padd,pmul
from pathlib import Path
from functools import lru_cache
import hashlib,json,sys,platform,time
base=Path(__file__).resolve().parent
s=(-2,0,0,-1,-2,-1);f=(1,0,0,0,0,1)
cal=Model(3,2)
assert cal.inverse((0,-1,-2,-2,-1),(0,0,1,0,1))=={3:1}
assert cal.inverse((-2,-1,0,-2,-1),(0,0,1,0,1))=={}
m=Model(4,2);rows={};values={};active=set()
@lru_cache(None)
def rec(t):
 assert t not in active,('cycle',t)
 active.add(t)
 if t==f:ans={0:1}
 else:
  row=m.B(t);rows[t]=row;ans={}
  for u,d in row.items():
   if u!=t and m.dom(f,u):ans=padd(ans,{i:-v for i,v in pmul(d,rec(u)).items()})
 values[t]=ans;active.remove(t);return ans
start=time.time();result=rec(s)
def p(poly):return sorted([k,v]for k,v in poly.items())
data={'status':'new reconstruction, not author-original artifact','source':s,'target':f,'even_positions':4,'odd_positions':2,'convention':'b_s=sum D_su(q)v_u; v_s=sum Q_sf(q)b_f; Q(q)=p(-q)','nodes':[{'label':t,'Q':p(values[t]),'row':None if t==f else [{'label':u,'D':p(d)}for u,d in sorted(rows[t].items())]}for t in sorted(values)]}
(base/'seed_dag.reconstructed.json').write_text(json.dumps(data,indent=2)+'\n')
contrib=[{'v':u,'D':p(d),'Q':p(values[u]),'minus_DQ':p({i:-c for i,c in pmul(d,values[u]).items()})} for u,d in rows[s].items()if u!=s and u in values and values[u]]
report={'python':sys.version,'platform':platform.platform(),'engine_sha256':hashlib.sha256((base/'kl_exact.py').read_bytes()).hexdigest(),'calibrations':'PASS: two current manuscript calibration values','nodes':len(values),'complete_rows':len(rows),'canonical_terms':sum(map(len,rows.values())),'interval_label_bounds':[min(min(t)for t in values),max(max(t)for t in values)],'complete_row_label_bounds':[min(min(u)for row in rows.values()for u in row),max(max(u)for row in rows.values()for u in row)],'Q_seed':p(result),'p_seed':p({i:c*(-1)**i for i,c in result.items()}),'initial_nonzero_contributions':contrib,'seconds':time.time()-start}
(base/'reconstruction.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
