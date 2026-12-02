#!/usr/bin/env python3
"""Exact cluster-mutation replay and data merge for D4, ell=2.

Replays:
  * 20 stage-zero KR mutation/F-polynomial certificates;
  * 40 N^(0) facet-variable mutation/F-polynomial certificates;
  * 193 N^(1) reachable facet mutation words.
It also writes a 195-row N^(1) facet file in which the 193 cluster rows carry
mutation sequences and the two residual rows carry their representation-
theoretic labels. 
"""
from __future__ import annotations
import argparse,ast,csv,math
from pathlib import Path
import numpy as np
import sympy as sp
HERE=Path(__file__).resolve().parent;DATA=HERE/'data';R=8

def initial_E():
 n=4;l=2;p=n*(l+1);M=np.zeros((p,p),dtype=int)
 for i in range(n):
  for j in range(l):a=i*(l+1)+j;M[a+1,a]=1;M[a,a+1]=-1
 for j in range(l+1):
  for i in range(n-2):a=i*(l+1)+j;b=(i+1)*(l+1)+j;M[a,b]=-1;M[b,a]=1
 for j in range(l):
  for i in range(n-2):a=(i+1)*(l+1)+j+1;b=i*(l+1)+j;M[a,b]=-1;M[b,a]=1
 i=n-3
 for j in range(l+1):a=i*(l+1)+j;b=(i+2)*(l+1)+j;M[a,b]=-1;M[b,a]=1
 for j in range(l):a=(i+2)*(l+1)+j+1;b=i*(l+1)+j;M[a,b]=-1;M[b,a]=1
 frozen=[2,5,8,11];mutable=[i for i in range(p) if i not in frozen];B0=-M[np.ix_(mutable,mutable)]
 return np.vstack([B0,np.eye(R,dtype=int)])
def mutate_E(E,k):
 E=np.asarray(E,dtype=int);X=E.copy()
 for i in range(2*R):
  for j in range(R):X[i,j]=(-E[i,j] if j==k or i==k else E[i,j]+(abs(E[i,k])*E[k,j]+E[i,k]*abs(E[k,j]))//2)
 return X
def g_matrix(E):return np.array(sp.Matrix(E[R:,:].tolist()).inv().T.tolist(),dtype=int)
def replay_g(word):
 E=initial_E()
 for k in word:E=mutate_E(E,int(k))
 return g_matrix(E)
def find_col(G,g):
 g=tuple(map(int,g))
 for j in range(R):
  if tuple(map(int,G[:,j]))==g:return j
 return -1

def load_rows(path):
 with open(path,newline='') as f: rows=list(csv.DictReader(f))
 for row in rows:
  if 'g' in row:row['g']=ast.literal_eval(row['g'])
 return rows

def read_path(row):
 return tuple(int(x)-1 for x in row['mutation_path_1based'].split())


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

def verify_reachability():
 rows=load_rows(DATA/'D4_l2_N1_reachability_193.csv');bad=0;mx=0
 initial=highest_initial('D',4,2,(-5,-4,-3,-3))
 residuals=load_rows(DATA/'D4_l2_N1_two_residuals.csv');facets=load_rows(DATA/'D4_l2_N1_facets_complete_195.csv')
 gs={tuple(r['g']) for r in rows};rs={tuple(r['g']) for r in residuals}
 if len(gs)!=193 or len(rs)!=2 or gs&rs or gs|rs!={tuple(r['g']) for r in facets}:raise AssertionError('N1 facet/status sets differ')
 for r in residuals:
  ex,_=minimum_exponents(tuple(r['g']),4,2)
  if recorded_exponents(r['highest_l_weight'],initial[3])!=ex:raise AssertionError(('residual m(g) mismatch',r['g']))
 for r in rows:
  w=read_path(r);G=replay_g(w);c=find_col(G,r['g']);bad+=c<0;mx=max(mx,len(w))
  if c>=0:check_highest_row(tuple(r['g']),w,c,initial,4,2)
 if len(rows)!=193 or bad:raise AssertionError((len(rows),bad))
 print('PASS N1 highest l-weight replay: 193; recorded residual m(g): 2')
 print(f'PASS N1 reachable mutation certificates: rows=193 bad=0 max_path={mx}')

def verify_n0_words():
 # Import the exact F replay from the Newton verifier so the stored F-polynomials are also checked.
 import importlib.util
 p=HERE/'d4_l2_newton_data.py';spec=importlib.util.spec_from_file_location('d4newton',p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
 initial=highest_initial('D',4,2,(-5,-4,-3,-3))
 for fname,count in [('D4_l2_stage0_KR_F.csv',20),('D4_l2_N0_facet_F_all40.csv',40)]:
  rows=m.check_mutation_file(DATA/fname)
  if len(rows)!=count or len({tuple(r['g']) for r in rows})!=count:raise AssertionError('wrong mutation table size')
  for r in rows:
   w=read_path(r);g=tuple(r['g']);c=find_col(replay_g(w),g)
   if c<0:raise AssertionError(('missing g',g))
   check_highest_row(g,w,c,initial,4,2,r['highest'])
  print(f'PASS highest l-weights and minimal frozen corrections: {count}')
  if count==40 and {tuple(r['g']) for r in rows}!={tuple(r['g']) for r in load_rows(DATA/'D4_l2_N0_facets_complete_40.csv')}:raise AssertionError('N0 facet / mutation sets differ')

def merge():
 facets=load_rows(DATA/'D4_l2_N1_facets_complete_195.csv');reach=load_rows(DATA/'D4_l2_N1_reachability_193.csv');res=load_rows(DATA/'D4_l2_N1_two_residuals.csv')
 Rmap={tuple(x['g']):x for x in reach};Emap={tuple(x['g']):x for x in res};out=[]
 for idx,f in enumerate(facets):
  g=tuple(f['g']);z={'index':idx,**f}
  if g in Rmap:
   word=read_path(Rmap[g]);G=replay_g(word);c=find_col(G,g)
   if c<0:raise AssertionError(('bad word',idx,g))
   z.update(cluster_status='cluster_variable',mutation_path_1based=' '.join(str(k+1) for k in word),path_length=len(word),terminal_column_1based=c+1,residual_label='',highest_l_weight='')
  elif g in Emap:
   e=Emap[g];z.update(cluster_status='noncluster',mutation_path_1based='',path_length='',terminal_column_1based='',residual_label=e['label'],highest_l_weight=e['highest_l_weight'])
  else:raise AssertionError(('unclassified facet',idx,g))
  out.append(z)
 if sum(x['cluster_status']=='cluster_variable' for x in out)!=193:raise AssertionError('expected 193 cluster rows')
 cp=DATA/'D4_l2_N1_facets_195_with_mutations.csv';fields=['index','g','h','max_abs','ternary','face_rank','cluster_status','mutation_path_1based','path_length','terminal_column_1based','residual_label','highest_l_weight']
 with open(cp,'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=fields);w.writeheader()
  for x in out:w.writerow({k:(str(tuple(x[k])) if k=='g' else x.get(k,'')) for k in fields})
 print('WROTE D4_l2_N1_facets_195_with_mutations.csv: 193 cluster rows + 2 residual rows')

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--merge',action='store_true');ap.add_argument('--verify',action='store_true');a=ap.parse_args()
 if not(a.merge or a.verify):a.merge=a.verify=True
 if a.merge:merge()
 if a.verify:verify_n0_words();verify_reachability()
if __name__=='__main__':main()
