"""Exact checks for the III marked-triangle experiments. Run with Python >=3.9.
For the longer V18 replication add --v18. Uses no external libraries. No repository writes or network. Face data from III's paired graph export. Pass --repo /path/to/III for
additional comparisons with its V=14 catalogue.
"""
from collections import Counter
from itertools import combinations, product

# EXPORT/dioskouroi/twin_{a,b}.faces
TWINS = [
  [[0,1,2],[0,1,3],[0,2,3],[1,2,4],[1,3,4],[2,3,5],[2,4,5],[3,4,6],[3,5,8],[3,6,9],[3,8,12],[3,9,12],[4,5,7],[4,6,10],[4,7,9],[4,9,10],[5,7,11],[5,8,9],[5,9,11],[6,9,10],[7,9,11],[8,9,12]],
  [[0,1,2],[0,1,3],[0,2,3],[1,2,4],[1,3,4],[2,3,5],[2,4,5],[3,4,6],[3,5,8],[3,6,9],[3,8,10],[3,9,10],[4,5,7],[4,6,10],[4,7,11],[4,10,11],[5,7,10],[5,8,12],[5,10,12],[6,9,10],[7,10,11],[8,10,12]]
]

# Optional independent cross-check against an existing local III checkout.
def load_v14(repo):
    import re
    from pathlib import Path
    source=(Path(repo)/'STDLIB/iii/aether/choane.iii').read_text(encoding="utf-8")
    block=source.split("fn xoa_cen_load()",1)[1].split("}",1)[0]
    rows={}
    for method,arguments in re.findall(r'xoa_cen_(meta|put)\(([^)]+)\)',block):
        slot,i,a,b,c = map(int,re.findall(r'(\d+)u64',arguments))
        if method=='meta':
            rows[slot]=(i,a,b,[])
        else:
            assert len(rows[slot][-1])==i
            rows[slot][-1].append((a,b,c))
    rows={k:v for k,v in rows.items() if k<16}
    assert len(rows)==16 and all(len(t[-1])==24 for t in rows.values())
    for letter,faces in zip("ab",TWINS):
        data=(Path(repo)/f'EXPORT/dioskouroi/twin_{letter}.faces').read_text(encoding="utf-8")
        assert faces==[list(map(int,t.split())) for t in data.splitlines() if t and not t.startswith('#')]
    return list(rows.values())


def normalized(fs):
    return frozenset(tuple(sorted(f)) for f in fs)


def vertices(fs):
    return range(1 + max(max(f) for f in fs))


def neighbors(fs):
    ns = [set() for _ in vertices(fs)]
    for face in fs:
        for i, j in combinations(face, 2):
            ns[i].add(j)
            ns[j].add(i)
    return ns


def adjacency(fs):
    ns = neighbors(fs)
    return [[int(i in group) for i in vertices(fs)] for group in ns]


def determinant(M):
    """Integer Bareiss elimination with row swaps. Consumes M."""
    n = len(M)
    d = sign = 1
    for k in range(n-1):
        if M[k][k] == 0:
            j = next((i for i in range(k+1, n) if M[i][k]), None)
            if j is None:
                return 0
            M[k], M[j] = M[j], M[k]
            sign *= -1
        p = M[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                val = p*M[i][j]-M[i][k]*M[k][j]
                assert val % d == 0
                M[i][j] = val//d
        d = p
    return sign*M[-1][-1]


def trees(A):
    r = range(len(A)-1)
    return determinant([[(i == j)*sum(A[i])-A[i][j] for j in r] for i in r])


def pencil(A):
    """14^2 cells determine the V13 homogeneous pencil by interpolation."""
    d = list(map(sum, A))
    r = range(len(A))
    grid = range(len(A)+1)
    return [determinant([[A[i][j]+(i == j)*(x+t*d[i]) for j in r] for i in r])
            for x in grid for t in grid]


def trace_word(A, word):
    r = range(len(A))
    d = list(map(sum, A))
    M = [[int(i == j) for i in r] for j in r]
    for letter in word:
        if letter == 'D':
            M = [[y*w for y, w in zip(x, d)] for x in M]
        else:
            assert letter == 'A'
            M = [[sum(a*b for a, b in zip(x, y)) for y in A] for x in M]
    return sum(M[i][i] for i in r)


def verify_twins():
    A, B = map(adjacency, TWINS)
    assert trees(A) == trees(B) == 8482752
    assert pencil(A) == pencil(B)
    print('V13: 8,482,752 spanning trees each. 196 equal interpolation cells.')
    diff = Counter()
    for n in range(1, 8):
        for letters in product('AD', repeat=n):
            w = ''.join(letters)
            x, y = trace_word(A, w), trace_word(B, w)
            if x != y:
                key = min(w[i:] + w[:i] for i in range(n))
                diff[key, x, y] += 1
    assert diff == Counter({('AAAADAD',287672,287670):7, ('AAADAAD',300312,300314):7})
    print('All nonempty words through length 7. Discrepancies by cyclic class:', diff)


def opposite(fs):
    """For each ordered face (i,j,k), return l opposite edge ij across from k."""
    opp = {}
    for a, b, c in fs:
        for u, v, w in ((a,b,c), (b,c,a), (c,a,b)):
            opp.setdefault((u,v), []).append(w)
            opp.setdefault((v,u), []).append(w)
    adj = {}
    for (u,v), (a,b) in opp.items():  # each edge lies in exactly two faces
        adj[u,v,a] = b
        adj[u,v,b] = a
    return adj


def rooted(adj, f):
    """An exact code. Root vertices get 0,1,2. Traverse the face dual in
    a fixed queue order. Output the entire labelled list of discovered faces,
    except the fixed root, so equality explicitly exhibits a rooted isomorphism.
    """
    a, b, c = f
    ids = {a:0, b:1, c:2}
    queue = [(a,b,c),(b,c,a),(c,a,b)]
    out = []
    seen = {tuple(sorted(f))}
    for a, b, c in queue:
        d = adj[a,b,c]
        g = tuple(sorted((a,b,d)))
        if g in seen:
            continue
        seen.add(g)
        if d not in ids:
            ids[d] = len(ids)
        queue.extend(((a,d,b), (d,b,a)))
        out.extend((ids[a],ids[b],ids[d]))
    assert len(seen)*6 == len(adj)
    return bytes(out)


def canon(fs):
    """Unmarked key. Restrict to roots of lexicographically least degree
    triple, an invariant set of roots. Reflections are allowed.
    """
    adj = opposite(fs)
    d = [len(g) for g in neighbors(fs)]
    triples = {(a,b,c):(d[a],d[b],d[c]) for a,b,c in adj}
    low = min(triples.values())
    return min(rooted(adj,f) for f in adj if triples[f] == low)


def graph_key(fs):
    """Check that the 1-skeleton recovers exactly the given faces, then
    canonicalize. Every nonseparating triangle is found by direct deletion.
    Thus different codes rule out abstract graph isomorphism too.
    """
    ns = neighbors(fs)
    found = set()
    for i, group in enumerate(ns):
        for j in group:
            if j <= i:
                continue
            for k in group & ns[j]:
                if k <= j:
                    continue
                left = set(range(len(ns))) - {i,j,k}
                q = [left.pop()]
                for v in q:
                    q.extend(left & ns[v])
                    left.difference_update(ns[v])
                if not left:
                    found.add((i,j,k))
    assert found == fs
    return canon(fs)


def next_level(seed, n):
    """Start from one stellated triangulation, then close under all legal
    edge flips up to isomorphism. Completeness also follows from classical
    flip connectivity of triangulated spheres. Compare counts to III T-553.
    """
    f = min(seed)
    first = (seed-{f}) | normalized((i,j,n-1) for i,j in combinations(f,2))
    q = [first]
    seen = {canon(first)}
    for fs in q:
        adj = opposite(fs)
        edges = {(a,b) for a,b,c in adj}
        for a,b,c in adj:
            d = adj[a,b,c]
            if a >= b or c >= d or (c,d) in edges:
                continue
            gs = (fs-normalized([(a,b,c),(a,b,d)])) | normalized([(a,c,d),(b,c,d)])
            key = canon(gs)
            if key not in seen:
                seen.add(key)
                q.append(gs)
    return q


def mirrorless(fs):
    """One representative of each marked-face orbit with no mirror.
    Even and odd root sets meet precisely when a reflection of the marked
    face extends to an automorphism. The smaller code classifies its orbit.
    """
    adj = opposite(fs)
    seen = set()
    for a,b,c in sorted(fs):
        plus = min(rooted(adj,g) for g in [(a,b,c),(b,c,a),(c,a,b)])
        minus = min(rooted(adj,g) for g in [(a,c,b),(b,a,c),(c,b,a)])
        key = min(plus, minus)
        if plus == minus or key in seen:
            continue
        seen.add(key)
        yield (a,b,c)


def cast(fs, f, plus):
    """Seven new vertices, as in choane.iii, with satellite on the second
    endpoint for + and on the first for -. Keep the marked triangle's edges.
    """
    n = len(vertices(fs))
    h = n+6
    new = []
    for i in range(3):
        a,b = f[i],f[(i+1)%3]
        s,t = n+i,n+i+3
        w,v = (b,a) if plus else (a,b)
        new.extend([(a,b,s),(s,w,t),(s,t,h),(t,w,h),(s,v,h)])
    return (fs-{f}) | normalized(new)


def predicted(fs,f):
    ns = neighbors(fs)
    return 2*sum((len(ns[i])-len(ns[j]))*len(ns[i]&ns[j])
                 for i,j in zip(f, f[1:]+f[:1]))


def profile(fs):
    """tr(A^p D A^q D) by two integer walk tables, using symmetry."""
    ns = neighbors(fs)
    d = list(map(len, ns))
    r = range(len(d))
    T = [None, [[int(j in group) for j in r] for group in ns]]
    for p in range(2, 9):
        T.append([list(map(sum, zip(*(T[p-1][i] for i in nb)))) for nb in ns])
    def moment(p,q):
        return sum(d[i]*d[j]*T[p][i][j]*T[q][i][j] for i in r for j in r)
    return [moment(p,q) for p,q in WORDS+EXTRA]


WORDS = [(4,1),(5,1),(6,1),(7,1),(4,2),(5,2),(6,2),(5,3)]


EXTRA = [(6,4),(7,3),(8,2),(8,4),(8,6),(8,8)]


def strip_cast(depth, plus):
    """Fill triangular prism side squares with a centre, append a new
    outer triangle, repeat. Remote corners 5,4,3 have degrees 6,7,8.
    """
    assert depth > 0
    fs = normalized(f for f in TWINS[0] if max(f) < 6)
    inner = (5,4,3)
    for i in range(depth):
        outer = tuple(range(6*i+6,6*i+9))
        for j in range(3):
            square = (inner[j],inner[(j+1)%3],outer[(j+1)%3],outer[j])
            centre = 6*i+9+j
            fs |= normalized((centre,u,v) for u,v in zip(square,square[1:]+square[:1]))
        inner = outer
    return cast(fs|{inner},inner,plus)


def projector_trace(fs, depth):
    """tr(P6 A^L P9 A P4 A P3 A P9 A^L P7 A), P_i = degree-i projector."""
    ns = neighbors(fs)
    deg = list(map(len,ns))
    def step(x):
        return [sum(x[j] for j in row) for row in ns]
    def project(x,k):
        return [v if d == k else 0 for v,d in zip(x,deg)]
    assert deg.count(6) == deg.count(7) == 1
    start = deg.index(6)
    x = [int(i == start) for i in range(len(ns))]
    for n,k in [(depth,9),(1,4),(1,3),(1,9),(depth,7)]:
        for _ in range(n):
            x = step(x)
        x = project(x,k)
    return step(x)[start]


def verify_strips():
    for depth in range(1,9):
        a,b = (strip_cast(depth,p) for p in (True,False))
        assert graph_key(a) != graph_key(b)
        assert len(vertices(a)) == len(vertices(b)) == 13+6*depth
        tested = tuple(projector_trace(g,depth) for g in (a,b))
        assert tested == (1,0)
        assert all(x == y for (p,q),x,y in zip(WORDS+EXTRA,profile(a),profile(b))
                   if p+q < 2*depth+4)
        print('Strip',depth,'vertices',13+6*depth,'adjacency steps',2*depth+4,
              'projector traces',tested)


def verify_labels(V14):
    keys = {13:{graph_key(normalized(f)) for f in TWINS},14:set()}
    groups = {}
    for id_,g,t,faces in V14:
        fs = normalized(faces)
        assert trees(adjacency(fs)) == t
        keys[14].add(graph_key(fs))
        groups.setdefault(g,[]).append((id_,profile(fs)))
    for pairs in groups.values():
        (a,x),(b,y) = sorted(pairs)
        print('V14 IDs', a, b, 'differences:', [i-j for i,j in zip(x,y)])
    if not V14:
        del keys[14]
    return keys


def cover(patterns,words):
    """Minimum total letter count for a panel that separates every
    specified pair. We only ask for separation WITHIN each supplied pair.
    Each integer is the bit mask of the tests that worked for one pair.
    """
    if 0 in patterns:
        return [],sum(patterns.values())-patterns[0]
    fees=[p+q+2 for p,q in words]
    best=sum(fees)+1
    winners=[]
    for mask in range(1,1<<len(words)):
        indices=[i for i in range(len(words)) if mask>>i&1]
        cost=sum(fees[i] for i in indices)
        if cost>best or any(mask&z==0 for z in patterns):
            continue
        if cost<best:
            best=cost
            winners=[]
        winners.append(mask)
    print('Minimum panel price in letters',best,
          [[words[i] for i in range(len(words)) if mask>>i&1] for mask in winners])
    return winners,sum(patterns.values())


def census(max_n=10,labels=()):
    expected = {6:(2,1),7:(5,8),8:(14,55),9:(50,389),10:(233,2723),11:(1249,19438)}
    keys = verify_labels(labels)
    panels=Counter()
    level = [normalized(combinations(range(4),3))]
    print('First difference in order', WORDS)
    print('Additional exploratory words', EXTRA)
    for n in range(5, max_n+1):
        level = next_level(level[0], n)
        if n < 6:
            continue
        seen = set()
        batch=Counter()
        counts = Counter()
        equal = Counter()
        misses = Counter()
        for fs in level:
            for f in mirrorless(fs):
                a,b = (cast(fs,f,p) for p in (True,False))
                for cast_fs in (a,b):
                    key = graph_key(cast_fs)
                    assert key not in seen, ('duplicate graph',n,f)
                    seen.add(key)
                delta = [i-j for i,j in zip(profile(a),profile(b))]
                batch[sum(1<<i for i,v in enumerate(delta) if v)]+=1
                assert delta[0] == predicted(fs,f)
                which = next((i for i,v in enumerate(delta[:len(WORDS)]) if v),len(WORDS))
                counts[which] += 1
                misses.update(w for w,v in zip(EXTRA,delta[len(WORDS):]) if not v)
                if which == len(WORDS):
                    print('All eight tied on',sorted(fs),'marked',f,'extra differences',delta[len(WORDS):])
                ns = neighbors(fs)
                same = len({len(ns[i]) for i in f}) == 1
                if same:
                    assert not any(delta[:4])
                    equal[which] += 1
                if n <= 10:
                    assert same == (which >= 4)
                    assert which < len(WORDS)
        if n==11:
            print('V18 misses by the V13-17 optimal panels',
                  [sum(k for m,k in batch.items() if m&w==0) for w in winners])
            assert counts[8]==1
        panels.update(batch)
        if n>=10:
            winners,number=cover(panels,WORDS+EXTRA)
            print('Cumulative covered pairs',number)
        if n+7 in keys:
            assert seen == keys[n+7]
        total = sum(counts.values())
        if n in expected:
            assert (len(level),total) == expected[n]
        print('V', n+7, 'core spheres', len(level), 'marked orbits', total,
              'distinct graphs',len(seen),'histogram', [counts[i] for i in range(9)],
              'equal terminal degrees',sum(equal.values()),
              'extra ties',[misses[w] for w in EXTRA],flush=True)


if __name__ == '__main__':
    import argparse
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser=argparse.ArgumentParser()
    parser.add_argument("--v18",action="store_true")
    parser.add_argument("--repo",help="Also compare to a local III source tree")
    args=parser.parse_args()
    verify_twins()
    verify_strips()
    census(11 if args.v18 else 10,load_v14(args.repo) if args.repo else ())


