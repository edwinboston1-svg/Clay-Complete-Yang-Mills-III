"""Find the first separating ordered trace, without a menu of candidate
words. Exact integer arithmetic. Run in the same directory as graphs.py.
Use plain Python 3.10+.
"""
from collections import deque
from math import gcd
from itertools import product
from graphs import TWINS, neighbors, normalized, cast, trace_word, adjacency

def witness(left,right,quick=10):
    """Try all cyclic words up to a small length. If inconclusive, run the
    complete span test. A long exact span search can be expensive."""
    A,B=map(adjacency,(left,right))
    checked=0
    for length in range(1,quick+1):
        for word in map(''.join,product('AD',repeat=length)):
            if any(word[i:]+word[:i]<word for i in range(1,length)):
                continue
            checked+=1
            x,y=trace_word(A,word),trace_word(B,word)
            if x!=y:
                return (word,x,y),f'{checked} cyclic representatives examined'
    result,rank=span(left,right)
    return result,f'span dimension {rank}'

def span(left,right):
    """Breadth-first search in the simultaneous word span over the rationals.
    At most 2*n*n independent pairs are expanded. Return a shortest word
    or None if no single ordered trace can distinguish the two inputs.
    """
    a,b=map(neighbors,(left,right))
    n=len(a)
    assert n==len(b)
    N=n*n
    ops=a+b
    def child(v,m):
        out={}
        for pos,x in v.items():
            col=pos%n
            targets=ops[(pos//N)*n+col]
            if m=="D":
                if targets:
                    out[pos]=x*len(targets)
            else:
                for k in targets:
                    j=pos-col+k
                    out[j]=out.get(j,0)+x
        return out
    def traces(v):
        return tuple(sum(v.get(u+i*(n+1),0) for i in range(n)) for u in (0,N))
    echelon={}
    def insert(v):
        reduced=v.copy()
        while reduced:
            k=min(reduced)
            if k not in echelon:
                echelon[k]=reduced
                return True
            row=echelon[k]
            p,q=row[k],reduced[k]
            g=gcd(p,q)
            p,q=p//g,q//g
            t={i:p*x for i,x in reduced.items()}
            for i,x in row.items():
                t[i]=t.get(i,0)-q*x
            g=gcd(*t.values()) or 1
            reduced={i:x//g for i,x in t.items() if x}
        return False
    start={u+i*(n+1):1 for u in (0,N) for i in range(n)}
    q=deque([('',start)])
    while q:
        w,v=q.popleft()
        x,y=traces(v)
        if x!=y:
            assert (x,y)==(trace_word(adjacency(left),w),trace_word(adjacency(right),w))
            return (w,x,y),len(echelon)
        if insert(v):
            for step in 'AD':
                q.append((w+step,child(v,step)))
    return None,len(echelon)

# The sole V18 core in the generated census missed by the initial eight tests.
core=normalized([(0,2,3),(0,2,4),(0,3,7),(0,4,8),(0,7,9),(0,8,10),
                 (0,9,10),(1,2,4),(1,2,9),(1,4,6),(1,6,8),(1,8,10),
                 (1,9,10),(2,3,5),(2,5,9),(3,5,7),(4,6,8),(5,7,9)])
pair=[cast(core,(3,5,7),p) for p in (True,False)]
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    result,rank=witness(*TWINS)
    assert result==('AAAADAD',287672,287670)
    print('V13 twins',result,rank)
    result,rank=witness(*pair)
    assert result==('AAAADAADAD',89011859,89011858)
    print('V18 missed pair',result,rank)
    tetra=normalized([(0,1,2),(0,1,3),(0,2,3),(1,2,3)])
    result,rank=witness(*(cast(tetra,(0,1,2),p) for p in (True,False)),quick=3)
    assert result is None
    print('Mirror-symmetric control',result,rank)
