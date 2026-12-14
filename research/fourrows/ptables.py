"""Build sign certificates for the two pentagonal rows."""
import subprocess
from pathlib import Path
from math import gcd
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


def encode(m):return pack((x+32768 for x in m),16)


def minimal(last):
    out=[]
    for p in range(7,1001):
        if last==9 and p in (11,17,29):
            continue
        if gcd(p, 210 if last==9 else 30)>1 or any(p%a==0 for a in out):
            continue
        out.append(p)
    return out


def rows(last,p):
    name='nona' if last==9 else 'hexa'
    out=[]
    for line in Path(f'{name}{p}.dat').read_text().splitlines():
        q,x,z,k,*a=map(int,line.split())
        assert len(a)==10*k
        T=[]
        for u in range(0,len(a),10):
            d,*m=a[u:u+10]
            B=[]
            for j in (0,3,6):
                r,s,t=m[j:j+3]
                for w in (x*r+s+z*t,q*r,q*t):
                    assert w%d==0
                    B.append(w//d)
            T.append(B)
        out.append((q,x,z,T))
    return out


def gen(last,P,nostep=False):
    b='true' if last==9 else 'false'
    head='Rare' if nostep else 'Ninth' if last==9 else 'Sixth'
    top=72 if last==9 else 12
    print('Searching',last,len(P),flush=True)
    proc=subprocess.run(['./multi',str(last),str(top),*map(str,P)],check=True,text=True,capture_output=True)
    skip=[int(r.split()[1]) for r in proc.stdout.splitlines() if r.startswith('unresolved')]
    print('Special cases',skip,flush=True)
    assert skip==([] if not nostep else P)
    G={p:rows(last,p) for p in P}
    tests=[]
    for p,R in G.items():
        for q,x,z,T in R:
            tests.append([(M[3:6],M[6:]) for M in T])
    W=compress(tests,2)
    s='import PTable\n\nnamespace Lifts.Pent.'+head+'\n\n'
    for p,R in G.items():
        final=max([4]+[q for q,_,_,_ in R])
        records=[]
        for q,x,z,T in R:
            indices,tree=next(W)
            bits=[(len(indices),5)]+[(encode(T[i]),144) for i in reversed(indices)]+tree
            records.append(v([q,x,z,hex(plus(bits))]))
        missing=[]
        links=[]
        for i in range(1,final,4):
            for j in range(1,final,2):
                hits=[a+1 for a,(q,x,z,_) in enumerate(R) if i%q==x and j%q==z]
                assert len(hits)<=1
                if not hits:
                    missing.append(f'({i},{j})')
                links.append(hits[0] if hits else 0)
        assert bool(missing)==nostep
        print(p,len(records),final,len(links),missing,flush=True)
        s+=f'def b{p} : Entry := ⟨{p},{final},[\n  '+',\n  '.join(records)+'],\n  '+seq(missing)+',\n  '+hex(pack(links,10))+'⟩\n\n'
        if nostep:
            s+=opts()+f'theorem check{p} : ok true b{p}=true := by decide +kernel\n\n'
    assert list(W)==[]
    def split(L,k,i,off=0):
        nonlocal s
        proof='by decide +kernel'
        if k>10 or k>1 and sum(len(G[p])for p in P[off:off+k])>110:
            h=k//2
            split(f'({L}.take {h})',h,i+'L',off)
            split(f'({L}.drop {h})',k-h,i+'R',off+h)
            proof=f'split_all (L:={L}) {h} {i}L {i}R'
        s+=opts()+f'theorem {i} : {L}.all (pass {b}) = true := {proof}\n\n'
    if not nostep:
        s+='def table : List Entry := '+seq([f'b{p}' for p in P])+'\n\n'
        split('table',len(P),'tests')
    s+='end Lifts.Pent.'+head+'\n'
    Path(head+'.lean').write_text(s)
    print(head,len(G),len(tests),len(s),flush=True)


if __name__=='__main__':
    import sys
    for a in sys.argv[1:]:
        if a=='rare':
            gen(9,[11,17,29],True)
        else:
            gen(int(a),minimal(int(a)))
