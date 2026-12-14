"""Prepare direct signs for seven lifts and the explicit reflections."""
from pathlib import Path
from ptables import v, rows, compress, plus, encode
def display(M):
    return v([v(M[i:i+3]) for i in (0,3,6)])

def action(P,x,z,q):
    d,*A=P
    B=[]
    for u in (0,3,6):
        i,j,k=A[u:u+3]
        for b in (i*x+j+k*z,i*q,k*q):
            assert b%d==0
            B.append(b//d)
    return v([d,display(A),display(B),q//d])

X=[4,-1,5,0,3,1,0,0,0,4]
Y=[6,1,0,-5,0,6,0,-7,0,-1]
Z=[6,1,0,5,0,6,0,7,0,-1]
pairs=[
 ('A',144,1,143,X,Y,-23,1,-1),
 ('B',144,5,141,[8,7,5,0,3,-7,0,0,0,8],[12,7,10,-5,6,0,6,-7,14,5],53,5,-3),
 ('C',288,285,285,Z,[16,11,-15,0,-9,-11,0,0,0,16],-167,-3,-3),
 ('D',144,141,143,[12,7,-10,5,-6,0,6,7,14,5],[18,13,-5,10,-3,15,6,14,14,-10],193,-3,-1)]
kill=[(1,71,Y),(73,71,X),(73,143,X),(141,57,Z)]
R=[(q,x,z,T) for q,x,z,T in rows(9,11) if q==288 and (x%144,z%144) in [(61,125),(141,141)]]
assert len(R)==7
s="""import Locked
import Rare

/-!
# Exceptional cells in the nonagonal row

Seven local sign certificates refine two cells from modulus 144 to
modulus 288. Four other cells have no compatible destination under
the specified reflection. Four pairs of reflections remain.
-/

namespace Lifts.Pent.Rare

"""
W=compress([[(M[3:6],M[6:])for M in T]for q,x,z,T in R],2)
for (q,x,z,T),(I,U) in zip(R,W,strict=True):
    b=plus([(len(I),5)]+[(encode(T[i]),144)for i in reversed(I)]+U)
    s+=f'def leaf{x}_{z} : ℕ := {hex(b)}\n'
s+='\n'
for key,q,x,z,a,b,c,i,j in pairs:
    s+=f'def z{key} : Zone := {v([q,x,z])}\n'
    s+=f'def f{key} : Turn := {action(a,x,z,q)}\n'
    s+=f'def g{key} : Turn := {action(b,x,z,q)}\n'
    s+=f'theorem rule{key} : Lock f{key} g{key} ({c}) ({i}) ({j}) := by decide +kernel\n\n'
s+='def final11 := [zA,zB,zC]\n\n'
for i,(x,z,m) in enumerate(kill):
    s+=f'def discard{i} : Zone := {v([144,x,z])}\n'
    s+=f'def skip{i} : Turn := {action(m,x,z,144)}\n'
s+='\ndef large := [zA,zB,zC,discard0,discard1,discard2,discard3]\n\n'
for i in range(4):
    s+=f'theorem cut{i} : directs skip{i} discard{i} large true=true := by decide +kernel\n'
for k,L in [('A','final11'),('B','final11'),('C','final11'),('D','[zD]'),('A','[zA]')]:
    for a in 'fg':
        s+=f'theorem route_{k}{a}{"1" if L.startswith("[") else ""} : directs {a}{k} z{k} {L} false=true := by decide +kernel\n'
s+='\nend Lifts.Pent.Rare\n'
Path('Details.lean').write_text(s)
