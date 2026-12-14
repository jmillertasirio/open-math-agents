from math import gcd,isqrt
from collections import Counter
from pathlib import Path
import subprocess

def v(a):return '⟨'+','.join(map(str,a))+'⟩'
def pack(A,w):
    n=0
    for i,x in enumerate(A):
        assert 0<=x<1<<w,(x,w)
        n|=x<<(w*i)
    return n
def words(A):return ' '.join(map(str,A))
def seq(A):return '['+', '.join(map(str,A))+']'
def opts():return 'set_option maxRecDepth 30000 in\nset_option maxHeartbeats 60000000 in\n'
def plus(bits):
    n=shift=0
    for x,w in bits:
        assert 0<=x<1<<w
        n|=x<<shift
        shift+=w
    return n
def packTree(L):
    T=iter(L)
    def walk(n):
        x=next(T)
        yield x,5
        if x:
            yield from walk(n+1)
            yield from walk(n+1)
        else:
            A=[0]*n
            for _ in range(next(T)):
                j=next(T);a=next(T);A[j]=a
            assert A[0]>0
            w=max(A).bit_length()
            yield w-1,6
            yield pack(A,w),n*w
    out=list(walk(0))
    assert list(T)==[]
    return out
def compress(A,runs):
    lines=['G '+str(len(P))+' '+' '.join(words((i,*x,*y)) for i,(x,y) in enumerate(P)) for P in A]
    proc=subprocess.run(['./compress',str(runs)],input='\n'.join(lines)+'\n',capture_output=True,text=True)
    print(proc.stderr.splitlines()[-1],flush=True)
    proc.check_returncode()
    assert len(proc.stdout.splitlines())==len(lines)
    for line in proc.stdout.splitlines():
        n,*t=map(int,line.split()[1:])
        yield t[:n],packTree(t[n:])


def target(p):
    if p*p%210!=1:return (0,0,0)
    for z in range(1,-isqrt(p*p//70)-1,-3):
        for y in range(5,-isqrt((4*p*p-280*z*z)//15)-1,-14):
            k=4*p*p-280*z*z-15*y*y
            if k<0:continue
            x=isqrt(k//21)
            if 21*x*x==k:return x,y,z
    raise AssertionError(p)
def factors(r):
    return [n for n in range(29,r+1) if gcd(n,210)==1 and all(n%d for d in range(29,n))]
def encode(m):return pack((x+32768 for x in m),16)
def eight(p):
    rows=[]
    for line in Path(f'sign{p}.dat').read_text().splitlines():
        q,i,j,k,n,*r=map(int,line.split())
        assert len(r)==10*n
        T=[r[a:a+10] for a in range(0,len(r),10)]
        pairs=[(t[4:7],t[7:10]) for t in T]
        rows.append(((q,i,j,k),T,pairs))
    return rows
def six(p):
    rows=[]
    for line in Path(f'hex{p}.dat').read_text().splitlines():
        k,n,*r=map(int,line.split())
        assert len(r)==10*n
        T=[(s,r[a+1:a+10]) for a in range(0,len(r),10) for s in [0,1]]
        pairs=[(m[3*s:3*s+3],m[6:9]) for s,m in T]
        rows.append((k,T,pairs))
    return rows
def sixfactors(r):
    return [11]+[n for n in range(17,r+1) if gcd(n,10)==1 and n%11 and all(n%d for d in range(17,n))]
def rows(f,mode):
    return eight(f) if mode=='Eight' else six(f)
def label(mode):return 'eight' if mode=='Eight' else 'six'
def make(mode,P,runs=2):
    s="""import Restore"""+mode+f"""

/-! Sign trees for the square divisors in the {label(mode)}-gonal row. -/

namespace Lifts.{mode}

"""
    G=[(p,rows(p,mode)) for p in P]
    n=0
    W=compress([pairs for p,R in G for _,_,pairs in R],runs)
    for p,R in G:
        rs=[]
        for u,T,_ in R:
            c,t=next(W)
            n+=1
            data=[(len(c),5)]
            for i in reversed(c):
                if mode=='Eight':
                    d,*m=T[i];data.extend([(d,4),(encode(m),144)])
                else:
                    a,m=T[i];data.extend([(a,1),(encode(m),144)])
            data.extend(t)
            rs.append(v([v(u) if mode=='Eight' else u,hex(plus(data))]))
        special=','+v(target(p)) if mode=='Eight' else ''
        s+=f'def b{p} : Entry := ⟨{p},[\n  '+',\n  '.join(rs)+']'+special+'⟩\n\n'
    assert list(W)==[]
    s+='def table : List Entry := '+seq([f'b{p}' for p in P])+'\n\n'
    def split(L,k,i):
        nonlocal s
        proof='by decide +kernel'
        if k>8:
            h=k//2
            split(f'({L}.take {h})',h,i+'L');split(f'({L}.drop {h})',k-h,i+'R')
            proof=f'split_all (L:={L}) {h} {i}L {i}R'
        s+=opts()+f'theorem {i} : {L}.all ok = true := {proof}\n\n'
    split('table',len(P),'tests')
    s+=opts()+'theorem coverage : covers table = true := by decide +kernel\n\n'
    s+=f'end Lifts.{mode}\n'
    Path(f'Table{mode}.lean').write_text(s)
    print(mode,len(P),n,len(s))
if __name__=='__main__':
    import sys
    if sys.argv[1]=='6':
        P=sixfactors(1000)
        subprocess.run(['./lift',*map(str,P)],check=True)
        make('Six',P)
    else:
        P=factors(1000)
        subprocess.run(['./scale','9',*map(str,P)],check=True,stdout=subprocess.DEVNULL)
        make('Eight',P)
