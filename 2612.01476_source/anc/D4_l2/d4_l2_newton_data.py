#!/usr/bin/env python3
"""Standalone verifier for D4, ell=2 N^(0), N^(1) using only cluster F-polynomials. 
"""
import argparse, ast, csv, math, sys
from fractions import Fraction
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.spatial import HalfspaceIntersection, ConvexHull
from scipy.optimize import linprog

HERE=Path(__file__).resolve().parent
DATA=HERE/'data'
STAGE0=DATA/'D4_l2_stage0_KR_F.csv'
N0FAC=DATA/'D4_l2_N0_facets_complete_40.csv'
N0VARS=DATA/'D4_l2_N0_facet_F_all40.csv'
N1FAC=DATA/'D4_l2_N1_facets_complete_195.csv'
R=8

def load_rows(path):
 with open(path,newline='') as f:
  rows=list(csv.DictReader(f))
 for row in rows:
  for k in ('g','F_terms'):
   if k in row:row[k]=ast.literal_eval(row[k])
 return rows

def read_path(row):
 return tuple(int(x)-1 for x in row['mutation_path_1based'].split())

def p_one(): return {(0,)*R:1}
def p_monomial(e): return {tuple(e):1}
def p_add(a,b):
 c=dict(a)
 for e,v in b.items(): c[e]=c.get(e,0)+v
 return {e:v for e,v in c.items() if v}
def p_mul(a,b):
 c={}
 for e,u in a.items():
  for f,v in b.items():
   z=tuple(x+y for x,y in zip(e,f));c[z]=c.get(z,0)+u*v
 return c
def p_pow(a,n):
 o=p_one();b=a
 while n:
  if n&1:o=p_mul(o,b)
  n//=2
  if n:b=p_mul(b,b)
 return o
YS=sp.symbols('y1:9')
def p_div_exact(num,den):
 def expr(p):
  z=0
  for e,c in p.items():
   t=sp.Integer(c)
   for y,a in zip(YS,e):t*=y**a
   z+=t
  return sp.Poly(z,*YS,domain=sp.ZZ)
 q,rem=sp.div(expr(num),expr(den),domain=sp.ZZ)
 if not rem.is_zero: raise AssertionError('nonexact F division')
 return {tuple(map(int,m)):int(c) for m,c in q.terms()}

def initial_E():
 n=4;l=2;p=n*(l+1);M=np.zeros((p,p),dtype=int)
 for i in range(n):
  for j in range(l):
   a=i*(l+1)+j;M[a+1,a]=1;M[a,a+1]=-1
 for j in range(l+1):
  for i in range(n-2):
   a=i*(l+1)+j;b=(i+1)*(l+1)+j;M[a,b]=-1;M[b,a]=1
 for j in range(l):
  for i in range(n-2):
   a=(i+1)*(l+1)+j+1;b=i*(l+1)+j;M[a,b]=-1;M[b,a]=1
 i=n-3
 for j in range(l+1):
  a=i*(l+1)+j;b=(i+2)*(l+1)+j;M[a,b]=-1;M[b,a]=1
 for j in range(l):
  a=(i+2)*(l+1)+j+1;b=i*(l+1)+j;M[a,b]=-1;M[b,a]=1
 frozen=[2,5,8,11];mutable=[i for i in range(p) if i not in frozen]
 B0=-M[np.ix_(mutable,mutable)]
 return np.vstack([B0,np.eye(R,dtype=int)])

def mutate_E(E,k):
 E=np.asarray(E,dtype=int);X=E.copy()
 for i in range(2*R):
  for j in range(R):
   if j==k or i==k:X[i,j]=-E[i,j]
   else:X[i,j]=E[i,j]+(abs(E[i,k])*E[k,j]+E[i,k]*abs(E[k,j]))//2
 return X

def g_matrix(E):
 C=sp.Matrix(E[R:,:].tolist());G=C.inv().T
 return np.array(G.tolist(),dtype=int)

def replay_F(word):
 E=initial_E();Fs=[p_one() for _ in range(R)]
 for k in word:
  B=E[:R,:];C=E[R:,:]
  pos=p_monomial(tuple(max(int(C[j,k]),0) for j in range(R)))
  neg=p_monomial(tuple(max(-int(C[j,k]),0) for j in range(R)))
  for i in range(R):
   b=int(B[i,k])
   if b>0:pos=p_mul(pos,p_pow(Fs[i],b))
   elif b<0:neg=p_mul(neg,p_pow(Fs[i],-b))
  Fs[k]=p_div_exact(p_add(pos,neg),Fs[k]);E=mutate_E(E,k)
 G=g_matrix(E)
 return {tuple(int(x) for x in G[:,j]):Fs[j] for j in range(R)}

def poly_from_row(row): return {tuple(t['exp']):int(t['coeff']) for t in row['F_terms']}

def check_mutation_file(path):
 rows=load_rows(path);mx=0
 for row in rows:
  g=tuple(row['g']);w=read_path(row);seed=replay_F(w)
  if g not in seed:raise AssertionError(('target g absent',g,w))
  if seed[g]!=poly_from_row(row):raise AssertionError(('F mismatch',g))
  mx=max(mx,len(w))
 print(f'PASS mutation/F certificates: {len(rows)} rows, max depth {mx}')
 return rows

class Basis:
 def __init__(self,n):self.rows={};self.n=n
 def add(self,v):
  x=[Fraction(int(a)) for a in v]
  for p in sorted(self.rows):
   if x[p]:
    c=x[p];q=self.rows[p];x=[a-c*b for a,b in zip(x,q)]
  p=next((i for i,a in enumerate(x) if a),None)
  if p is None:return
  c=x[p];x=[a/c for a in x]
  for q,row in list(self.rows.items()):
   if row[p]:
    c2=row[p];self.rows[q]=[a-c2*b for a,b in zip(row,x)]
  self.rows[p]=x
 @property
 def rank(self):return len(self.rows)

def supports(rows):return [np.array([t['exp'] for t in row['F_terms']],dtype=np.int64) for row in rows]
def hfun(S,g):
 g=np.asarray(g,dtype=np.int64);return sum(int((A@g).max()) for A in S)
def face_rank(S,g):
 g=np.asarray(g,dtype=np.int64);B=Basis(R)
 for A in S:
  z=A@g;m=z.max();T=A[z==m]
  if len(T)>1:
   u=T[0]
   for v in T[1:]:B.add(v-u)
 return B.rank

def primitive(g):
 d=0
 for x in g:d=math.gcd(d,abs(int(x)))
 return d==1


def exact_coordinate_bounds(G,h):
 """Derive finite lower and upper bounds from the listed inequalities."""
 n=G.shape[1]; rows={tuple(map(int,g)):int(b) for g,b in zip(G,h)}
 lower=[]
 for i in range(n):
  g=tuple(-int(i==j) for j in range(n))
  if g not in rows:raise AssertionError(('missing lower bound',i))
  lower.append(Fraction(-rows[g]))
 upper={}
 for _ in range(n):
  for i in range(n):
   if i in upper:continue
   for g,b in rows.items():
    if g[i]>0 and all(a>=0 or j in upper for j,a in enumerate(g) if j!=i):
     upper[i]=(Fraction(b)-sum(a*(lower[j] if a>0 else upper[j]) for j,a in enumerate(g) if j!=i and a))/g[i]
     break
 if len(upper)!=n:raise AssertionError('could not certify boundedness')
 if any(lower[i]>upper[i] for i in range(n)):raise AssertionError('inconsistent bounds')
 print('PASS exact boundedness: coordinate lower and upper bounds',[(str(lower[i]),str(upper[i])) for i in range(n)],flush=True)

def exact_det_signs(matrices):
 """Compute exact determinant signs by modular elimination and Hadamard bound."""
 p=1000000007; A=np.asarray(matrices,dtype=np.int64); n=A.shape[1]
 maxnorm=int(np.max(np.sum(A*A,axis=2)))
 if n!=8 or 2*maxnorm**4>=p:raise AssertionError('determinant modulus bound insufficient')
 A=A%p; N=len(A); ind=np.arange(N); det=np.ones(N,dtype=np.int64)
 for j in range(n):
  nz=A[:,j:,j]!=0; valid=nz.any(axis=1); pivot=j+nz.argmax(axis=1)
  moved=pivot!=j; det[moved]=(-det[moved])%p; det[~valid]=0
  temp=A[:,j,:].copy(); A[:,j,:]=A[ind,pivot,:]; A[ind,pivot,:]=temp
  v=A[:,j,j];det=det*v%p
  invs={int(x):pow(int(x),p-2,p) for x in np.unique(v)}; inv=np.array([invs[int(x)] for x in v],dtype=np.int64)
  if j+1<n:
   mul=A[:,j+1:,j]*inv[:,None]%p
   A[:,j+1:,j:]=(A[:,j+1:,j:]-mul[:,:,None]*A[:,None,j,j:])%p
 return np.sign(np.where(det>p//2,det-p,det))

def certify_normal_cone_cover(G,h,V,interior,slack):
 """Exact certificate that the candidate vertices exhaust H.

 Floating point produces proposed simplicial cones only.  Each cone is
 generated by linearly independent listed normals active at a certified
 vertex.  Each oriented codimension-one simplicial face occurs twice with
 opposite boundary signs.  Thus the oriented full-dimensional cones form
 a nonzero cycle on the unit sphere: their multiplicity is locally constant
 across every face (a paired face has cones on opposite sides), and is
 positive somewhere. They cover all directions. Hence every linear
 functional on H attains its maximum at a candidate vertex. Together with
 boundedness, this proves H = conv(V), independently of Qhull completeness.
 """
 bits=[int.from_bytes(np.packbits(slack[:,i]==0,bitorder='little').tobytes(),'little') for i in range(len(G))]
 dual=G/(h-G@interior)[:,None]; rng=np.random.default_rng(42); u=rng.uniform(-1,1,len(G))
 for eps in (1e-4,1e-5,1e-6):
  simplices=np.sort(ConvexHull(dual*(1+eps*u[:,None])).simplices,axis=1)
  signs=exact_det_signs(G[simplices])
  if np.any(signs==0):continue
  rows=[tuple(map(int,s)) for s in simplices]
  if len(set(rows))!=len(rows):continue
  good=True
  for s in rows:
   b=bits[s[0]]
   for i in s[1:]:b &= bits[i]
   if not b:good=False;break
  if not good:continue
  # For sorted generator indices, (-1)^j times determinant sign gives
  # the induced orientation on the ridge obtained by deleting index j.
  ridges={}
  for s,sgn in zip(rows,signs):
   for j in range(R):
    key=s[:j]+s[j+1:]; sign=int(sgn)*(1 if j%2==0 else -1)
    if key not in ridges:ridges[key]=sign
    elif ridges[key]==-sign:ridges[key]=0
    else:good=False;break
   if not good:break
  if good and all(x==0 for x in ridges.values()):
   print(f'PASS exact normal-cone cover: {len(rows)} simplicial cones, {len(ridges)} paired ridges',flush=True)
   return
 raise AssertionError('could not certify completeness of the normal-cone cover')

def check_facets(S,facet_path,expected_vertices,exhaust=True):
 F=load_rows(facet_path);assert len(F)>0
 for row in F:
  g=tuple(row['g'])
  if not primitive(g):raise AssertionError(('nonprimitive',g))
  if hfun(S,g)!=int(row['h']):raise AssertionError(('bad support',g))
  if face_rank(S,g)!=R-1:raise AssertionError(('not facet',g))
 if not exhaust:
  print(f'PASS facet row verification: facets={len(F)}, exact supports and face ranks')
  return F
 Gz=np.array([x['g'] for x in F],dtype=np.int64);hz=np.array([x['h'] for x in F],dtype=np.int64)
 exact_coordinate_bounds(Gz,hz)
 G=Gz.astype(float);h=hz.astype(float)
 norm=np.linalg.norm(G,axis=1);c=np.zeros(R+1);c[-1]=-1
 A=np.hstack([G,norm[:,None]])
 res=linprog(c,A_ub=A,b_ub=h,bounds=[(None,None)]*R+[(0,None)],method='highs')
 if not res.success or res.x[-1]<=0:raise AssertionError('no strict interior point')
 H=HalfspaceIntersection(np.hstack([G,-h[:,None]]),res.x[:R]);V=H.intersections
 if len(V)!=expected_vertices:raise AssertionError(('outer vertex count',len(V),expected_vertices))
 Gz=np.array([x['g'] for x in F],dtype=np.int64);hz=np.array([x['h'] for x in F],dtype=np.int64)
 # Certify each numerically enumerated outer vertex as an exact lattice vertex.
 Vi=np.rint(V).astype(np.int64)
 if np.max(np.abs(V-Vi))>1e-7 or len({tuple(v) for v in Vi})!=len(V):
  raise AssertionError('outer vertices cannot be certified as distinct lattice points')
 slack=hz[None,:]-Vi@Gz.T
 if np.any(slack<0):raise AssertionError('infeasible exact outer vertex')
 for idx,row in enumerate(slack):
  active=np.where(row==0)[0]
  B=Basis(R)
  for i in active:B.add(Gz[i])
  if B.rank!=R:raise AssertionError(('active rank',idx,len(active),B.rank))
  gs=Gz[active].sum(axis=0);rhs=int(hz[active].sum())
  if hfun(S,gs)!=rhs:raise AssertionError(('support gap',idx,tuple(gs),rhs,hfun(S,gs)))
 certify_normal_cone_cover(Gz,hz,Vi,res.x[:R],slack)
 print(f'PASS facet completeness: facets={len(F)}, outer vertices={len(V)}, all exact support gaps zero')
 return F

def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('--verify-n0',action='store_true',help='verify the listed stage-zero facets')
 ap.add_argument('--verify-n1',action='store_true',help='verify the listed stage-one facets')
 ap.add_argument('--exhaust-n0',action='store_true',help='check all outer vertices at stage zero')
 ap.add_argument('--exhaust-n1',action='store_true',help='check all outer vertices at stage one')
 a=ap.parse_args()
 if not any((a.verify_n0,a.verify_n1,a.exhaust_n0,a.exhaust_n1)):
  a.exhaust_n0=a.exhaust_n1=True
 if a.verify_n0 or a.exhaust_n0:
  kr=check_mutation_file(STAGE0)
  check_facets(supports(kr),N0FAC,1338,exhaust=a.exhaust_n0)
 if a.verify_n1 or a.exhaust_n1:
  vars40=check_mutation_file(N0VARS)
  check_facets(supports(vars40),N1FAC,17560,exhaust=a.exhaust_n1)
 print('PASS: selected D4 ell=2 Newton-polytope checks completed')
if __name__=='__main__':main()
