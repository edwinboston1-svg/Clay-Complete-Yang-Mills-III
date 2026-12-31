"""Finite checks of the shell graph, spanning tree and plaquette generation in §8.2."""
from itertools import product
from collections import defaultdict, deque

def step(x, j, sign=1):
    return x[:j] + (x[j]+sign,) + x[j+1:]

def check(s, spacing):
    axis = range(4)
    vals = range(-s,s+1)
    surf = {x for x in product(vals, repeat=4) if max(map(abs,x))==s}
    edges = {(x,j) for x in surf for j in axis}
    vert = surf | {step(x,j) for x,j in edges}
    tree = set()
    for x in vert - surf:
        inc = [(step(x,j,-1),j) for j in axis if (step(x,j,-1),j) in edges]
        assert inc
        tree.add(min(inc))
    for x in surf:
        if x[0]==-s:
            for j in (1,2,3):
                if x[j]<s and all(x[k]==-s for k in range(1,j)):
                    tree.add((x,j))
        if x[0]<s and max(map(abs,x[1:]))==s:
            tree.add((x,0))
        if x[0]==s and x[1]<s-1 and max(map(abs,x[2:]))<s:
            tree.add((x,1))
    assert tree <= edges and len(tree)==len(vert)-1
    graph = defaultdict(list)
    for x,j in tree:
        y=step(x,j)
        graph[x].append(y)
        graph[y].append(x)
    seen=set()
    stack=[(-s,)*4]
    while stack:
        x=stack.pop()
        if x in seen: continue
        seen.add(x)
        stack.extend(graph[x])
    assert seen==vert
    J=3*((2*s+1)**4-(2*s-1)**4)+1-4*(2*s+1)**3-((2*s-1)**4-(2*s-2)**4)
    assert J==len(edges-tree)
    early=set()
    used=set()
    for h in range(-s+spacing,s+1,spacing):
        for b in range(-s,s,2):
            for c in vals:
                edge=((-s,h,b,c),2)
                seg={((-s,u,b,c),1) for u in range(h-spacing,h)}
                assert seg <= tree and not seg & used
                used.update(seg)
                early.add(edge)
    assert early <= edges-tree
    assert len(early)==s*(2*s+1)*(2*s//spacing)
    closed=tree|early
    rows=defaultdict(list)
    queue=deque()
    for x,i in edges:
        for j in range(i+1,4):
            f={(x,i),(x,j),(step(x,i),j),(step(x,j),i)}
            if f <= edges:
                queue.append(f)
                for e in f: rows[e].append(f)
    while queue:
        f=queue.popleft()
        diff=f-closed
        if len(diff)==1:
            e=diff.pop()
            closed.add(e)
            queue.extend(rows[e])
    assert closed==edges
    print(f"s={s} spacing={spacing} edges={len(edges)} tree={len(tree)} rungs={len(early)} squares={J-len(early)}")
for radius in (1,2,3,4,6,8):
    for interval in (2,3,2*radius+1):
        check(radius,interval)
