#!/usr/bin/env python3
"""Exact cluster-mutation replay for A2, ell=5, stages N^(0) and N^(1).

- Replays the 208 mutation words in A2l5_M1_exact_data.csv (the N^(0)
  facet variables used as summands of N^(1)).
- Replays the 1036 cluster-variable certificates among the 1040 N^(1) facets.
- Merges those mutation certificates into the 1040-row module-status table. 
"""
from __future__ import annotations
import argparse, ast, csv, re
from dataclasses import dataclass
from pathlib import Path
HERE=Path(__file__).resolve().parent; DATA=HERE/'data'; N=10
B0=(
 (0,1,0,0,0,1,-1,0,0,0),(-1,0,1,0,0,0,1,-1,0,0),
 (0,-1,0,1,0,0,0,1,-1,0),(0,0,-1,0,1,0,0,0,1,-1),
 (0,0,0,-1,0,0,0,0,0,1),(-1,0,0,0,0,0,1,0,0,0),
 (1,-1,0,0,0,-1,0,1,0,0),(0,1,-1,0,0,0,-1,0,1,0),
 (0,0,1,-1,0,0,0,-1,0,1),(0,0,0,1,-1,0,0,0,-1,0))
I0=tuple(tuple(int(i==j) for j in range(N)) for i in range(N))
@dataclass(frozen=True)
class Seed: B:tuple; C:tuple; G:tuple

def init_seed(): return Seed(B0,I0,I0)
def mutate(s,k):
 eps=next((1 if s.C[i][k]>0 else -1 for i in range(N) if s.C[i][k]!=0),None)
 if eps is None: raise AssertionError('zero C-column')
 B=[[0]*N for _ in range(N)]
 for i in range(N):
  for j in range(N):
   B[i][j]=(-s.B[i][j] if i==k or j==k else s.B[i][j]+max(0,s.B[i][k])*max(0,s.B[k][j])-max(0,-s.B[i][k])*max(0,-s.B[k][j]))
 C=[[0]*N for _ in range(N)]
 for i in range(N):
  for j in range(N): C[i][j]=(-s.C[i][k] if j==k else s.C[i][j]+max(0,eps*s.B[k][j])*s.C[i][k])
 G=[list(r) for r in s.G]
 for i in range(N):
  v=-s.G[i][k]
  for j in range(N):
   if j!=k: v+=max(0,eps*s.B[k][j])*s.G[i][j]
  G[i][k]=v
 return Seed(tuple(map(tuple,B)),tuple(map(tuple,C)),tuple(map(tuple,G)))
def replay(path):
 s=init_seed()
 for k in path:s=mutate(s,k)
 return s
def cols(G): return [tuple(G[i][j] for i in range(N)) for j in range(N)]
def parse_g(x): return tuple(map(int,ast.literal_eval(x)))
def parse_path(x): return tuple(int(z)-1 for z in x.split()) if x.strip() else ()

# Exact F-polynomial replay uses sparse polynomials in the ten coefficient variables.
ZERO=(0,)*N

def poly_mul(a,b):
 d={}
 for x,u in a.items():
  for y,v in b.items():
   z=tuple(i+j for i,j in zip(x,y));d[z]=d.get(z,0)+u*v
 return {k:v for k,v in d.items() if v}

def poly_pow(a,n):
 b={ZERO:1}
 while n:
  if n&1:b=poly_mul(b,a)
  n//=2
  if n:a=poly_mul(a,a)
 return b

def poly_add(a,b):
 c=dict(a)
 for e,v in b.items():c[e]=c.get(e,0)+v
 return {e:v for e,v in c.items() if v}

def poly_div_exact(num,den):
 r=dict(num);out={};lead=max(den);lc=den[lead]
 while r:
  top=max(r)
  if any(a<b for a,b in zip(top,lead)) or r[top]%lc:
   raise AssertionError('non-exact F-polynomial division')
  e=tuple(a-b for a,b in zip(top,lead));v=r[top]//lc
  out[e]=out.get(e,0)+v
  for q,c in den.items():
   z=tuple(a+b for a,b in zip(e,q));r[z]=r.get(z,0)-v*c
   if not r[z]:del r[z]
 return out

def parse_F(text):
 out={}
 for t in text.split(' + '):
  ex=[0]*N;coeff=1
  for f in t.split('*'):
   if f.isdigit():coeff*=int(f);continue
   m=re.fullmatch(r'y(\d+)(?:\^(\d+))?',f)
   if m is None:raise ValueError('unrecognized F-polynomial term')
   ex[int(m.group(1))-1]+=int(m.group(2) or 1)
  key=tuple(ex);out[key]=out.get(key,0)+coeff
 return out

def verify_m1_F(rows):
 cache={(): (init_seed(),tuple({ZERO:1} for _ in range(N)))}
 def compute(word):
  if word in cache:return cache[word]
  s,Fs=compute(word[:-1]);k=word[-1]
  pos={tuple(max(0,s.C[j][k]) for j in range(N)):1}
  neg={tuple(max(0,-s.C[j][k]) for j in range(N)):1}
  for i in range(N):
   b=s.B[i][k]
   if b>0:pos=poly_mul(pos,poly_pow(Fs[i],b))
   elif b<0:neg=poly_mul(neg,poly_pow(Fs[i],-b))
  updated=list(Fs);updated[k]=poly_div_exact(poly_add(pos,neg),Fs[k])
  cache[word]=(mutate(s,k),tuple(updated))
  return cache[word]
 for row in rows:
  word=parse_path(row['mutation_path_1based']);seed,Fs=compute(word)
  g=parse_g(row['g_vector']);target=cols(seed.G).index(g)
  if Fs[target]!=parse_F(row['F_polynomial']):
   raise AssertionError(('F-polynomial mismatch',g))
 print(f'PASS N0 exact F-polynomial certificates: rows={len(rows)}')


# Highest l-weight replay with the full ice exchange matrix.  The rows of
# the exponent matrix are the Y_{i,xi_i+2(ell-j)}; its columns include
# all mutable AND frozen initial variables.  No formula for m(g) is used
# in the mutation recurrence.
import numpy as np
import re

def highest_initial(typ,n,ell,xi):
    edges=[(i,i+1) for i in range(1,n)] if typ=='A' else [(i,i+1) for i in range(1,n-2)]+[(n-2,n-1),(n-2,n)]
    C=np.eye(n,dtype=np.int64)*2
    for i,j in edges:C[i-1,j-1]=C[j-1,i-1]=-1
    Y=[(i,xi[i-1]+2*(ell-j)) for i in range(1,n+1) for j in range(ell+1)]
    W=len(Y); mu=[p for p in range(W) if p%(ell+1)!=ell];lookup={y:i for i,y in enumerate(Y)}
    M=np.zeros((W,W),dtype=np.int64)
    for u,(i,s) in enumerate(Y):
        for j in range(1,n+1):
            if C[i-1,j-1]:
                v=lookup.get((j,s+int(C[i-1,j-1])))
                if v is not None:M[u,v]=1;M[v,u]=-1
    E=np.zeros((W,W),dtype=np.int64)
    for b in range(n):
        for j in range(ell+1):E[b*(ell+1):b*(ell+1)+j+1,b*(ell+1)+j]=1
    # Exact inverse up to a positive scalar; these are A2 and D4 only.
    import sympy as sp
    adj=np.array(sp.Matrix(C.tolist()).adjugate().tolist(),dtype=np.int64)
    return M[:,mu].copy(),E,mu,Y,adj

def highest_replay(word, initial, n,ell):
    B0,E0,mu,Y,adj=initial; B=B0.copy(); E=E0.copy()
    for k in word:
        col=B[:,k].copy(); row=B[mu[k],:].copy()
        pos=E@np.maximum(col,0); neg=E@np.maximum(-col,0)
        delta=adj@(pos-neg).reshape(n,ell+1).sum(axis=1)
        if np.all(delta>=0) and np.any(delta>0): p=pos
        elif np.all(delta<=0) and np.any(delta<0): p=neg
        else: raise AssertionError(('exchange weights not strictly comparable',word,k))
        v=p-E[:,mu[k]]
        if np.any(v<0): raise AssertionError(('nondominant mutation weight',word,k))
        E[:,mu[k]]=v
        B=B+(np.abs(col)[:,None]*row[None,:]+col[:,None]*np.abs(row)[None,:])//2
        B[mu[k],:]=-row; B[:,k]=-col
    return E

def minimum_exponents(g,n,ell):
    raw=[]; frozen=[]
    for i in range(n):
        b=g[i*ell:(i+1)*ell]; s=[sum(b[j:]) for j in range(ell)]+[0]; a=-min(s)
        raw.extend(x+a for x in s); frozen.append(a)
    return tuple(raw),tuple(frozen)

def recorded_exponents(text,Y):
    text=''.join(text.split()); out=[0]*len(Y); lookup={y:i for i,y in enumerate(Y)}
    if text=='1':return tuple(out)
    pat=r'Y_\{(\d+),(-?\d+)\}(?:\^(?:\{(\d+)\}|(\d+)))?'; end=0
    for m in re.finditer(pat,text):
        if m.start()!=end:raise ValueError(('invalid recorded monomial',text))
        out[lookup[(int(m[1]),int(m[2]))]]+=int(m[3] or m[4] or 1);end=m.end()
    if end!=len(text):raise ValueError(('invalid recorded monomial',text))
    return tuple(out)

def check_highest_row(g,word,col,initial,n,ell,stored=None):
    E=highest_replay(word,initial,n,ell); actual=tuple(map(int,E[:,initial[2][col]]))
    expected,a=minimum_exponents(g,n,ell)
    if actual!=expected or tuple(actual[(i+1)*(ell+1)-1] for i in range(n))!=a:
        raise AssertionError(('highest l-weight or frozen correction mismatch',g,actual,expected))
    if stored is not None and recorded_exponents(stored,initial[3])!=actual:
        raise AssertionError(('recorded highest l-weight mismatch',g,stored))

def verify_m1(path=DATA/'A2l5_M1_exact_data.csv'):
 rows=list(csv.DictReader(open(path,newline=''))); bad=0; mx=0
 initial=highest_initial('A',2,5,(-11,-10))
 for r in rows:
  g=parse_g(r['g_vector']); p=parse_path(r['mutation_path_1based']); s=replay(p)
  if g not in cols(s.G): bad+=1
  else: check_highest_row(g,p,cols(s.G).index(g),initial,2,5,r['highest_l_weight'])
  mx=max(mx,len(p))
 if len(rows)!=208 or bad: raise AssertionError((len(rows),bad))
 facet_g={parse_g(r['g']) for r in csv.DictReader(open(DATA/'A2l5_N0_facets_208.csv',newline=''))}
 if {parse_g(r['g_vector']) for r in rows}!=facet_g:raise AssertionError('N0 facet / mutation sets differ')
 verify_m1_F(rows)
 print('PASS N0 highest l-weights and minimal frozen corrections: 208')
 print(f'PASS N0 facet-variable mutation certificates: rows=208 bad=0 max_path={mx}')

def verify_n1(path=DATA/'A2l5_N1_cluster_certificates_1040.csv'):
 rows=list(csv.DictReader(open(path,newline=''))); checked=bad=0; mx=0
 if len(rows)!=1040 or len({r['index'] for r in rows})!=1040:
  raise AssertionError('expected 1040 distinct stage-one rows')
 if sum(r['cluster_status']=='noncluster' for r in rows)!=4:
  raise AssertionError('expected four residual rows')
 status_rows={r['index']:r for r in csv.DictReader(open(DATA/'A2l5_N1_module_status_1040.csv',newline=''))}
 statuses={i:r['cluster_status'] for i,r in status_rows.items()}
 facets={r['index']:parse_g(r['g']) for r in csv.DictReader(open(DATA/'A2l5_N1_facets_1040.csv',newline=''))}
 initial=highest_initial('A',2,5,(-11,-10))
 if len(status_rows)!=1040 or len(facets)!=1040:raise AssertionError('wrong N1 table size')
 for r in rows:
  g=parse_g(r['g']); st=status_rows[r['index']]; ex,aa=minimum_exponents(g,2,5)
  if g!=facets[r['index']] or g!=parse_g(st['g']):raise AssertionError('N1 g-vector tables disagree')
  if recorded_exponents(st['highest_l_weight'],initial[3])!=ex or parse_g(st['frozen_correction'])!=aa:raise AssertionError(('N1 recorded m(g) mismatch',g))
 if any(statuses.get(r['index'])!=r['cluster_status'] for r in rows):
  raise AssertionError('inconsistent cluster-status tables')
 for r in rows:
  if r['cluster_status']!='cluster_variable': continue
  g=parse_g(r['g']); p=parse_path(r['mutation_path_1based']); s=replay(p); c=int(float(r['column_zero_based']))
  checked+=1; mx=max(mx,len(p))
  if cols(s.G)[c]!=g: bad+=1
  else: check_highest_row(g,p,c,initial,2,5,status_rows[r['index']]['highest_l_weight'])
 if checked!=1036 or bad: raise AssertionError((checked,bad))
 print('PASS N1 highest l-weight replay: 1036; recorded m(g) and frozen corrections: 1040')
 print(f'PASS N1 cluster mutation certificates: rows={checked} bad=0 max_path={mx}')

def merge(status=DATA/'A2l5_N1_module_status_1040.csv', cert=DATA/'A2l5_N1_cluster_certificates_1040.csv', out=DATA/'A2l5_N1_module_status_1040_with_mutations.csv'):
 S=list(csv.DictReader(open(status,newline=''))); C={r['index']:r for r in csv.DictReader(open(cert,newline=''))}
 fields=list(S[0].keys())+['mutation_path_1based','path_length','terminal_column_1based']
 with open(out,'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=fields);w.writeheader()
  for r in S:
   q=C.get(r['index']); z=dict(r)
   if q and q['cluster_status']=='cluster_variable':
    z['mutation_path_1based']=q['mutation_path_1based']; z['path_length']=str(len(parse_path(q['mutation_path_1based']))); z['terminal_column_1based']=str(int(float(q['column_zero_based']))+1)
   else:z['mutation_path_1based']=z['path_length']=z['terminal_column_1based']=''
   w.writerow(z)
 print(f'WROTE {out.name}: rows={len(S)}; 1036 cluster paths + 4 residual rows')

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--merge',action='store_true');ap.add_argument('--verify',action='store_true');a=ap.parse_args()
 if not(a.merge or a.verify):a.merge=a.verify=True
 if a.merge:merge()
 if a.verify:verify_m1();verify_n1()
if __name__=='__main__':main()
