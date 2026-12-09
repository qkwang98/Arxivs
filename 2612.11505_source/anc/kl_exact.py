"""Small exact independent Python transcription of Brundan supero.gap.
Only integer Laurent arithmetic; local mathematical validation, no network.
Source: https://pages.uoregon.edu/brundan/papers/supero.gap
Not an all-degree proof. Restricted computations can test proposed lemmas.
"""
from itertools import combinations
from functools import lru_cache

def padd(a,b):
 c=a.copy()
 for k,v in b.items():
  c[k]=c.get(k,0)+v
  if not c[k]:del c[k]
 return c

def pmul(a,b):
 c={}
 for i,x in a.items():
  for j,y in b.items():c[i+j]=c.get(i+j,0)+x*y
 return {i:x for i,x in c.items() if x}

def shift(a,k):return {i+k:x for i,x in a.items()}
def vadd(a,b,p={0:1}):
 c={t:v.copy() for t,v in a.items()}
 for t,v in b.items():
  c[t]=padd(c.get(t,{}),pmul(p,v))
  if not c[t]:del c[t]
 return c

def fmt(p):return ' + '.join(f'{v}*q^{i}' for i,v in sorted(p.items())) or '0'

class Model:
 def __init__(self,n,m):self.n=n;self.m=m;self.N=n+m;self.cache={};self.active=set()
 def dom(self,t,u):
  for a in range(min(*t,*u),max(*t,*u)+1):
   x=y=0
   for i in range(self.N):
    sg=1 if i<self.n else -1
    x+=sg*(t[i]>=a);y+=sg*(u[i]>=a)
    if x<y:return False
   if x!=y:return False
  return True
 def C(self,v,i):
  out={}
  for t,p in v.items():
   if t[i]==t[i+1]:out=vadd(out,{t:p},{1:1,-1:1});continue
   u=list(t);u[i],u[i+1]=u[i+1],u[i];out=vadd(out,{tuple(u):p})
   power=(-1 if t[i]<t[i+1] else 1) if i<self.n-1 else (1 if t[i]<t[i+1] else -1)
   out=vadd(out,{t:shift(p,power)})
  return out
 def divided(self,v,a,s,isE):
  out={}
  for positions in combinations(range(self.N),s):
   cur=v
   mult=0
   for r in (range(self.N-1,-1,-1) if isE else range(self.N)):
    new={}
    for t,p in cur.items():
     u=list(t)
     if r in positions:
      if isE:
       if r<self.n and u[r]==a+1:u[r]=a
       elif r>=self.n and u[r]==a:u[r]=a+1
       else:continue
      else:
       if r<self.n and u[r]==a:u[r]=a+1
       elif r>=self.n and u[r]==a+1:u[r]=a
       else:continue
     eig=((u[r]==a)-(u[r]==a+1))*(1 if r<self.n else -1)
     exp=(-1 if isE else 1)*eig*mult+(mult if r in positions else 0)
     tu=tuple(u);new[tu]=padd(new.get(tu,{}),shift(p,exp))
    cur=new
    if r in positions:mult+=1
   out=vadd(out,cur)
  return out
 def correct(self,v,leading,truncate):
  while True:
   assert v.get(leading)=={0:1},('bad leading',leading,v.get(leading))
   low=None
   for t,p in v.items():
    assert self.dom(t,leading),('order',t,leading)
    if t==leading or min(p)>0:continue
    if low is None or (t!=low and self.dom(low,t)):low=t
   if low is None:return v
   p={}
   for i,c in v[low].items():
    if i<0:p[i]=c;p[-i]=c
    elif i==0:p[0]=c
   v=vadd(v,self.B(low,truncate),{i:-c for i,c in p.items()})
 def B(self,t,truncate=None):
  t=tuple(t);key=(t,truncate)
  if key in self.cache:return self.cache[key]
  if key in self.active:raise RuntimeError(('recursion',key))
  self.active.add(key)
  left=list(t[:self.n]);right=list(t[self.n:]);inter=set(left)&set(right)
  if inter:
   top=max(inter);ops=[];side=1;this=left
   while top in this:
    j=top
    while j in this:j+=1
    old=this.copy()
    for a in range(top,j):
     mult=old.count(a)
     for idx,x in enumerate(old):
      if x==a:this[idx]+=1
     ops.append((a,side*mult))
    top=j;side=-side;this=left if side==1 else right
   v=self.B(tuple(left+right))
   if truncate is not None:v={u:p for u,p in v.items() if max(u)<=truncate}
   for a,k in ops:v=self.divided(v,a,abs(k),k>0)
   ans=self.correct(v,t,max(max(u) for u in v))
  else:
   bad=next((i for i in range(self.n-1) if t[i]<t[i+1]),None)
   if bad is None:bad=next((i for i in range(self.n,self.N-1) if t[i]>t[i+1]),None)
   if bad is None:ans={t:{0:1}}
   else:
    u=list(t);u[bad],u[bad+1]=u[bad+1],u[bad]
    ans=self.correct(self.C(self.B(tuple(u)),bad),t,None)
  self.active.remove(key);self.cache[key]=ans
  return ans
 def inverse(self,source,target):
  source=tuple(source);target=tuple(target)
  @lru_cache(None)
  def rec(t):
   if t==target:return {0:1}
   if not self.dom(target,t):return {}
   ans={}
   for u,d in self.B(t).items():
    if u==t or not self.dom(target,u):continue
    ans=padd(ans,{i:-v for i,v in pmul(d,rec(u)).items()})
   return ans
  out=rec(source)
  return {i:v*((-1)**i) for i,v in out.items()}

if __name__=='__main__':
 m=Model(2,1)
 assert m.B((0,0,0))=={(0,0,0):{0:1},(0,1,1):{1:1},(1,0,1):{2:1}}
 assert m.B((0,1,1))=={(0,1,1):{0:1},(1,0,1):{1:1},(0,2,2):{1:1},(2,0,2):{2:1}}
 print('Survey Example3.4 two canonical-basis checks: PASS')
 m=Model(2,2)
 for t in [(0,0,0,0),(0,1,1,0),(1,1,1,1)]:
  print('B',t,[(u,fmt(p)) for u,p in sorted(m.B(t).items())])
 for t in [(0,1,1,0),(1,1,1,1),(0,2,2,0),(1,2,2,1),(2,2,2,2)]:
  print('P',t,fmt(m.inverse((0,0,0,0),t)),flush=True)
