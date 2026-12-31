"""Verify the modified top-facet order and its four-read/two-hidden split."""
from itertools import product

def mv(x,j,n=1):
    return x[:j]+(x[j]+n,)+x[j+1:]

def square(x,i,j):
    return {(x,i),(x,j),(mv(x,j),i),(mv(x,i),j)}

def top(s):
    vals=range(-s,s+1)
    vertices={(s,)+a for a in product(vals,repeat=3)}
    E={(x,j) for x in vertices for j in range(1,4) if x[j]<s}
    seen={(x,j) for x,j in E if any(abs(x[k])==s for k in range(1,4) if k!=j)
          or (j==1 and x[1]<s-1)}
    delayed={(x,j) for x,j in E if j==2 and all(abs(2*u)<=s and u%4==0 for u in x[1:])}
    assert delayed and not seen & delayed
    def reveal(e,f):
        assert f-seen=={e} and e in E
        seen.add(e)
    for i in (3,2):
        for x,j in sorted(E,key=lambda e:(e[0][1],(mv(e[0],1,-1),e[1]) in delayed,e)):
            if j!=i or (x,j) in seen or (x,j) in delayed: continue
            y=mv(x,1,-1)
            f=square(y,1,i)
            if (y,i) not in seen:
                assert i==2 and (y,i) in delayed
                f=square(x,2,3)
            reveal((x,j),f)
    for x,j in sorted(E,key=lambda e:(e[0][1],(mv(e[0],1,-1),e[1]) in delayed,e)):
        if j==1 and (x,j) not in seen:
            reveal((x,j),square(mv(x,2,-1),1,2))
    for x,j in sorted(delayed):
        def has(edge):
            y,k=edge
            if y[0]!=s: return False
            if k==0: return True
            return edge in seen
        numbers=[]
        for i in (0,1,3):
            for base in (x,mv(x,i,-1)):
                f=square(base,j,i)-{(x,j)}
                numbers.append(all(has(e) for e in f))
        assert numbers==[False,False,True,True,True,True]
        reveal((x,j),square(x,2,3))
    assert E==seen
    print('s',s,'top',len(seen),'delayed',len(delayed))
for s in (3,4,7,8,11,16):
    top(s)

