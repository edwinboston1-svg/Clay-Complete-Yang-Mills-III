# Two-sided conditional covariance bounds for all Wilson spins through degree eight

A paper result on III/master, continuing 8a69ebe33d and afa0bdfbd3.
The executable arithmetic is in §5. This file adds no Lean declaration.

**Theorem.** For every $\beta\in[.48890,.48892]$ in the original
SU(2) Wilson law on the spatial $4^3$ slice, with periods two and
four in the periodic ratio, [the level-zero left side of (11)](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L747)
restricted to total degrees through eight satisfies
$$
 \boxed{m'_{\le8}+.2428\,s_{2,\le8}<.013895<.04318248.}
$$
This holds for every further link cutoff, including all overlapping
walk pairs, both mixed orders, repeated links and higher representations
in that degree range. The proof uses the same untruncated spatial law
at every cutoff. The integrated charges in the two slots can be taken
simultaneously even for pairs with shared links. Section 4 gives finite
sufficient bounds on terms with at least one degree ten or above.

## 1. Conditioning two signed coordinates together

Use the [probability and feature conventions](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L26)
of the original transfer. In particular the spatial law $\pi$ is
proportional to $\exp(\beta\sum_P\Re\operatorname{tr}X_P)$ times
product probability Haar. Centering and every conditional expectation
use this law. The features include square-root weights.
A spin assignment has index $m_e$ on a positive spatial bond and
degree $\sum_e m_e$. The residual coordinates omit the constant
and the 240 fundamental four-cycles. For each assignment $a$ let
$F_a$ be its vector of weighted residual coordinates and $L_a$ its
occupied bonds. Use the indicators of odd winding in each of the
three directions, with multiplicity. A wrap-center flip multiplies
$F_a$ by the corresponding sign and leaves $\pi$ invariant.
Unequal parities give zero covariance before taking any absolute value.

For $E\subseteq L_a$ write $\mathcal H_E$ for the information on
all links outside $E$, and put
$$
 D_a(E)=\sum_i\operatorname{Var}_\pi
                  (\mathbb E_\pi[F_{a,i}\mid\mathcal H_E]).
$$
In particular $D_a(\varnothing)$ is the sum of variances. Suppose
$E\subseteq L_a\setminus L_b$, $H\subseteq L_b\setminus L_a$
and no spatial plaquette meets both $E$ and $H$. Then
$$
 \boxed{\|\operatorname{Cov}_\pi(F_a,F_b)\|_{\rm HS}^2
           \le D_a(E) D_b(H).}                                      \tag{1}
$$
Condition on $\mathcal H_{E\cup H}$. Given this exterior, the Haar
integral of the weight is a product of the two conditional integrals
times an exterior factor. Thus the two fields on $E,H$ are conditionally
independent, even when $L_a,L_b$ overlap outside $E\cup H$.
The two conditional means equal the means given $\mathcal H_E$ and
$\mathcal H_H$, respectively, since neither reads any variable of the
other selected set. The **centered** covariance equals the covariance
of these two means. Cauchy–Schwarz entrywise and summation prove (1).
If we integrate only subsets of $E,H$ the same proof applies to the
smaller sets. A bound obtained by selecting a subset of $E$ bounds
$D_a(E)$ by nesting. These statements are valid at all degrees.

To optimize (1) put $A=L_a\setminus L_b$, $B=L_b\setminus L_a$
and $B_c=\{e\in B:\text{some face meets }e\text{ and }A\}$.
For each subset $J$ of $B_c$ take
$$
 H=(B\setminus B_c)\cup J,\qquad
 E=A\setminus\{e:\text{some face meets }e\text{ and }J\}.
$$
These pairs are compatible. Every compatible pair of sets is contained
in such a pair by taking $J$ from its second set. Also test both
one-sided bounds and the product of unconditioned second moments.
In particular the use of one averaged singleton on **each** side is
justified by two separate second moments after the covariance identity.
There is no independence claim about the two conditional means.

## 2. Every remaining degree-eight assignment

In the [vertex Haar expansion](AllSpinAssignmentsOfTheFirstBlockedWilsonLayerAtTheSecondRung4D.md#L65)
assign one strand per unit of index, symmetrizing at each bond.
An odd number of ends at a vertex gives zero and two strands of the
same bond paired there give zero. Every surviving matching therefore
makes a multiset of closed nonreversing walks of even length at least
four. Through degree eight one gets a simple cycle, two four-cycles,
or a nonsimple walk of length eight. In the last case split at a
repeated vertex. Each of the two linear segments returns and has no
internal immediate reversal, hence has length at least four on this
simple bipartite graph. Each has exactly four edges and is simple.
Thus it suffices to add unordered pairs of four-cycles with repetition
allowed. This classification is by spin assignment. Different routings
at a junction are included in the vector for that assignment.

There are 192 elementary squares and 48 straight winding lines. All
unordered pairs give the following counts, including the equal pairs.

| name in certificate | geometry | count |
|---|---|---:|
| twice | identical, degree-two representation on each of four bonds | 240 |
| bond | one common bond | 1920 |
| joint | one common vertex, no common bond | 2880 |
| face | disjoint vertices, some face meets both sets of bonds | 5088 |
| apart | disjoint vertices, no such face | 18792 |

The sum is $240\cdot241/2$. The certificate checks uniqueness of
the multisets through a marked bond. An independent closed-word
traversal recovers all 1935 connected assignments there, including
the 1740 simple cycles of lengths six and eight. The two circuits of
a disconnected support are determined by its components.

Put $r=.23527$, $q=.037603$ as upper bounds for $R_1(\beta)$
and $R_2(\beta)$, respectively. The following covariance calculation
uses the squared feature scales from the vertex expansion.
For $2j$ ends the pairing coefficient is $1/(j+1)!$.
An ordinary bond contributes $2R_1$, a doubled bond $3R_2$.
The trace of a fundamental word is bounded by two.

* A simple cycle of length $n$ has one trace of squared scale at most
  $r^n$. In the face and apart classes there is a product of two traces
  of squared scale at most $r^8$.
* At a joint there are six bivalent vertices and one four-valent
  vertex. The three routings have squared scale at most
  $(2r)^8/(2^6\cdot6)=2r^8/3$ each. One is a product of two traces
  and two give single traces of the joined words. Overall the
  trace-maximum allowance is $(2/3)(16+4+4)r^8=16r^8$.
* For a shared bond there are four bivalent vertices and two
  four-valent vertices. At each end two matchings connect the two
  shared strands to the two other bonds. Each of the four resulting
  features has squared scale at most
  $(2r)^6(3q)/(2^4\cdot6^2)=r^6 q/3$. The symmetrizer averages
  the two ways to connect across the common bond. One gives a
  product of traces, the other a single trace, each with its prescribed
  sign. Indeed the two paths of length three connect the endpoints
  independently of the double strand, and exchanging the strand ends
  switches the number of circuits from two to one or back. Use
  $(4+2)/2=3$ as the magnitude bound and Jensen for its second
  moment. The combined squared scale before this magnitude bound
  is at most $4r^6q/3$.
* For the repeated circuit use directly the one character $\chi_2$
  of its holonomy with squared scale at most $q^4$, by Schur
  orthogonality. Its magnitude is at most three.

The sum of squared cross covariances of two assignment vectors is
unchanged by this choice of Gram factorization. It is the inner
product of their doubly centered kernels. The sum $D_a(E)$ is the
trace of the centered kernel projected in both arguments by conditional
expectation, so the calculation also respects the conditional sums.

## 3. Second moments, allowed runs and numerical bounds

Let $d=.33382$. For a fundamental trace with $f$ mutually free
bonds used once, conditioning outside them bounds its second moment
by $V(f)=1+3d^f$ using $\chi^2=1+\chi_2$ and
$R_2(4\beta)<d$. For a product of two traces use $V(f_1)V(f_2)$
whenever the chosen bonds in their union are mutually free and avoid
the common bond. The conditional integrals then factor by the two
groups. In the certificate a candidate mask is admissible when the
maximum free count in the union is the sum of the maxima on both
sides. A maximizing subset must then attain both individual maxima.
Minimize this allowance starting from 16. For a joint add the two
joined-word bounds with the scales of §2. For the doubled-bond
symmetrization use the average of the product and joined-word
second-moment bounds. The repeated circuit uses nine.

To bound $D_a(E)$ choose runs in $E$ that are mutually free across
runs. For fundamental words the factors in the unsquared trace
maximum are
$$
 .65143,\quad .4769,\quad .38,\quad .318
$$
for a singleton, two consecutive sides of a square, three consecutive
sides, or an entire elementary square constituting a separate trace.
See [the Wilson conditional matrix estimates](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L629)
and [the four-side estimate](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L165).
The last factor is $.636/2$. Use it only for the face and apart
classes. Never select the doubled bond in the shared-bond class.
At a joint exclude runs containing both links incident with the
junction on that circuit. The surviving runs are consecutive in
each trace routing, possibly in reverse, and can be integrated as
matrices in place. For the repeated circuit take only free singleton
bonds with factor $d$ per bond using the degree-two representation.

For the squared bound one fundamental singleton may use
$.48892\cdot.6353$ instead of $.65143^2$ by the single-link spatial
average. The recursion at a mask omits its first edge or takes a
permitted run containing it and deletes all conflicting edges.
It retains both pointwise and averaged bounds so this saving is
spent at most once in that feature. For a pair of apart elementary
squares the conditional mean of the product is in $[0,.636^2]$.
Thus for the conditional variance sum on the whole support use
$r^8(.636)^4/4$ by the midpoint bound. This improvement is used
only for the conditional-mean sum.

For the near sums fix the positive first bond at zero. Generate all
assignments through that bond. For an ordered pair with $h$ distinct
bonds in common use multiplier $192/h$, since the first marked bond
can be moved to any bond by translations and permutations of axes.
The sector equality is tested before applying the charge. Both orders
are enumerated and their totals checked for agreement. The multiplier
for a single assignment with $l$ distinct bonds is $192/l$. Group the
latter by number of odd winding directions, dividing each middle group
by three for the common bound in a single sector. This uses symmetry
of the actual sums. The same upper bounds on the full invariant lists
cover arbitrary subsets by nonnegativity.

The sums of squared covariances and the norm across parities are
bounded as follows.

| quantity at total degrees through eight | upper bound |
|---|---:|
| ordered near pairs with both entries standalone fundamental six- or eight-cycles | .002435 |
| all other ordered near pairs $m'_{\le8}$ | .008536 |
| conditional-mean norm $s_{2,\le8}$ excluding those standalone cycles | .022068 |
| conditional-mean norm on nonseparated assignments only | .016655 |

Consequently (11) through degree eight has left side below
$.008536+.2428\cdot.022068<.013895$. For a control, using only
the one-sided or unconditioned choices in the same enumeration
gives a numerical allowance between $.021497$ and $.021498$ for
the second row alone. These numbers distinguish the estimates.
They give no lower bound on the physical covariance.

## 4. Finite remaining test, with every mixed order

Keep $K_M$ from [the spin tails](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L7),
namely $\max_e m_e\le M$ and total degree at most 110.
Define $m_{10}(K)$ to count the squared near covariances in the
residual list of $K$ with **at least one degree at least ten**.
Define $s_{10}(K)$ as the norm of the eight conditional-mean sums
on nonseparated assignments in $K$ of degree at least ten. Separated
means a vertex-disjoint union of simple cycles with no face incident
to edges of different cycles.

For completeness combine the computed vectors without paying for
the same two four-cycles again. The [earlier upper vector](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L292)
for separated fundamental residual coordinates omitting standalone
six- and eight-cycles is bounded per parity by
$(.057678,.035847,.027237,.023864)$ according to Hamming weight.
The integer certificate checks these ceilings in the prior calculation.
In that formal sum the two four-cycle allocation is exactly
$$
 (\lambda^2/8+3\nu^2/2,\ \lambda\nu,\ \nu^2,\ 0),
 \qquad\lambda=.238,\quad\nu=.00636 .
$$
This is $Q*Q/2$ with the all-square centering saving there.
Remove that allocation from the **upper sum**. The excess over the
formerly removed standalone six- and eight-cycle allocation is
nonnegative by construction. Add the actual upper vector from the
new degree-eight enumeration, then allow $.001503$ in norm for all
higher-spin separated components as proved previously. Counting a
higher-spin repeated four-cycle here a second time is harmless.
The resulting bound is $.111$ before adding $s_{10}(K)$. Adding
the previously bounded standalone six- and eight-cycle vector gives
$.151$ instead. In particular, with $h_K$ the covariance
Hilbert–Schmidt norm of the residual list,
$$
 \begin{aligned}
 h_K^2&\le .008536+.002435+m_{10}(K)+h_K(.151+s_{10}(K)),\\
 s_2(K)&\le .111+s_{10}(K).
 \end{aligned}                                                     \tag{2}
$$
The first inequality uses the disjoint-row projection and sector
Cauchy–Schwarz in [the preceding finite test](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L352).

Each of the following rows, **if its remaining bound holds**, is
sufficient for its stated conclusion at the fixed coupling.

| $K$ | $x$ | required upper bound on $m_{10}(K)+x s_{10}(K)$ | conclusion |
|---|---:|---:|---|
| $K_6$ | .2428 | .007459 | (11) at all cutoffs, hence $A_0(2)<31/200$ |
| $K_4$ | .2417 | .010951 | $A_0(2)<31/200$ directly |
| $K_3$ | .224 | .005381 | $A_0(2)<31/200$ directly |

Indeed each row makes the right side of the first inequality in (2)
at most $x^2$ when $h_K=x$. This implies $h_K\le x$ by the quadratic
inequality. For $K_6$ both mixed orders with the discarded trace
$\eta=.000324$ and the tail with itself are bounded as before. Thus
$$
 m'+.2428s_2\le .008536+.007459+.2428\cdot.111+
                     3(.2428)\eta+\eta^2<.04318248 .
$$
For the other two rows the relative Hilbert–Schmidt tail estimates
apply with the same $x$ as in [the full-period comparison](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L385).
In particular the denominator retains
$\operatorname{Tr}T^4\ge(a^2+2\langle v,Cv\rangle)^2+\operatorname{Tr}C^4$
with $a=\|v\|^2$ for the full mean and covariance. No new seam
time or change of law enters. The one-box implication at $N=1$
and the distinct cofinal signed alternative keep
[the earlier quantifiers](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L421).
The estimates of the table's left sides from degree ten up remain open.

## 5. Reproducible integer calculation

Run this block in Node from the directory of this file, with
[the preceding certificate](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L450)
at 8a69ebe33d. The final vector check executes that block verbatim
before reading its eight upper entries. All bounds round outward at
scale $10^{14}$ or use the earlier higher precision. The common
denominator 840 clears every divisor through eight. The small masks
and vertex and bond counts are exact integers. Printed decimals are
for display.

~~~js
'use strict'
const assert=require('node:assert/strict')
const S=10n**14n,Q=x=>BigInt(x)*S/1000000n,U=(x,d)=>(x+d-1n)/d
const prod=(...a)=>U(a.reduce((s,x)=>s*x,S),S**BigInt(a.length))
const sum=a=>a.reduce((s,x)=>s+x,0n)
const pow=(x,k)=>prod(...Array(k).fill(x))
const v=x=>Number(x)/Number(S)
const r=Q(235270),d=Q(333820),r2=Q(37603),rate=[S,Q(651430),Q(476900),Q(380000),Q(318000)]
const one=prod(Q(488920),Q(635300))
function rings(L=4){
const V=L**3,S=Array.from({length:V},(_,i)=>i),axes=[0,1,2]
function next(x,i){let d=L**i;return x+d-(Math.floor(x/d)%L===L-1?d*L:0)}
let P=[],lines=[]
for(let x of S)for(let a of axes){
 for(let b=a+1;b<3;b++)P.push([3*x+a,3*next(x,a)+b,3*next(x,b)+a,3*x+b])
 if(Math.floor(x/(L**a))%L===0){let z=x;lines.push(Array.from({length:L},()=>{let l=3*z+a;z=next(z,a);return l}))}
}
let near=Array.from({length:3*V},(_,i)=>new Set(P.filter(p=>p.includes(i)).flat()))
return {P,lines,near}
}

function through(n){
 let out=[],used=new Set([0,1]),link=[0]
 function dfs(v,parity){
  for(let i=0;i<3;i++)for(let s of [-1,1]){
   let d=4**i,w=v+s*d,c=parity
   if(Math.floor(v/d)%4===(s<0?0:3)){w-=s*4*d;c^=1<<i}
   let last=link.length===n-1
   if(last?w!==0:used.has(w))continue
   link.push(3*(s<0?w:v)+i)
   if(last)out.push({n,c,L:link.slice()})
   else{used.add(w);dfs(w,c);used.delete(w)}
   link.pop()
  }
 }
 dfs(1,0)
 return out
}

function ends(e){
 let x=Math.floor(e/3),d=4**(e%3)
 return [x,x+d-(Math.floor(x/d)%4===3?4*d:0)]
}
let {P,lines,near}=rings(),R=P.concat(lines)
let simple=[...through(6),...through(8)].map(t=>({L:t.L,c:t.c,k:'simple',runs:[t.L]}))
let extra=[],counts={}
for(let i=0;i<240;i++)for(let j=i;j<240;j++){
 let a=R[i],b=R[j],L=[...new Set(a.concat(b))]
 if(!L.includes(0))continue
 let common=a.flatMap(ends).filter(v=>b.flatMap(ends).includes(v))
 let shared=a.filter(x=>b.includes(x))
 let k=i===j?'twice':shared.length?'bond':common.length?'joint':
  a.some(x=>b.some(y=>near[x].has(y)))?'face':'apart'
 // Recover the axis directly from each straight link.
 let c=(i<192?0:1<<(a[0]%3))^(j<192?0:1<<(b[0]%3))
 if(k==='joint')assert.equal(new Set(common).size,1)
 if(k==='bond')assert.equal(shared.length,1)
 let t={L,c,k,runs:[a,b],shared,common}
 extra.push(t);counts[k]=(counts[k]||0)+192*840/L.length
}
console.log('through',simple.length,extra.length)
for(let k in counts)counts[k]/=840
console.log('configurations',counts)
function prepare(t){
 let {L,k,common,shared}=t,n=L.length,full=(1<<n)-1
 t.pos=new Uint16Array(192);L.forEach((e,i)=>t.pos[e]=1<<i)
 t.full=full
 const mask=a=>a.reduce((m,e)=>m|t.pos[e],0)
 let conf=L.map(e=>mask([...near[e]]))
 let groups=L.map(()=>[])
 function add(g,h){
    let m=mask(g),b=g.reduce((s,e)=>s|conf[L.indexOf(e)],0)
    groups[31-Math.clz32(m&-m)].push([m,b,h])
 }
 for(let a of t.runs)for(let i=0;i<a.length;i++)for(let j=1;j<=3;j++){
    let g=Array.from({length:j},(_,l)=>a[(i+l)%a.length])
    if(k==='bond'&&shared.some(e=>g.includes(e)))continue
    if(k==='joint'&&g.filter(e=>ends(e).includes(common[0])).length>1)continue
    if(j>1&&!P.some(p=>g.every(e=>p.includes(e))))continue
    add(g,j)
 }
 if(k==='apart'||k==='face')for(let a of t.runs)
    if(P.includes(a))add(a,4)
 let free=[0],pt=[S],av=[S]
 for(let m=1;m<=full;m++){
    let z=m&-m,f=free[m^z],b=pt[m^z],h=av[m^z]
    for(let [g,c,j] of groups[31-Math.clz32(z)]){
       if((g&m)!==g)continue
       let u=m&~c
       if(j===1){
          f=Math.max(f,1+free[u])
          let q=prod(one,pt[u]);if(q<h)h=q
       }
       let y=prod(rate[j],rate[j],pt[u]);if(y<b)b=y
       let w=prod(rate[j],rate[j],av[u]);if(w<h)h=w
    }
    pt.push(b);av.push(h);free.push(f)
 }
 let a=t.runs[0],A=mask(a),B=full^A
 if(k==='bond'){A&=~mask(shared)}
 let fp=16n*S
 function varb(n){return S+3n*pow(d,n)}
 if(k!=='simple'&&k!=='twice')for(let m=0;m<=full;m++){
    if((m&~(A|B))!==0)continue
    if(free[m]!==free[m&A]+free[m&B])continue
    let q=prod(varb(free[m&A]),varb(free[m&B]))
    if(q<fp)fp=q
 }
 let f1=varb(free[full]),w0=pow(r,8),w=w0,scale=16n*S,variance=fp
 if(k==='simple'){w=pow(r,n);scale=4n*S;variance=f1}
 if(k==='joint'){variance=U(2n*(fp+2n*f1),3n)}
 if(k==='bond'){w=U(4n*prod(pow(r,6),r2),3n);scale=9n*S;variance=U(fp+f1,2n)}
 if(k==='twice'){w=pow(r2,4);scale=9n*S;variance=scale;av=free.map(f=>pow(d,2*f))}
 t.conflict=new Uint16Array(192)
 for(let i=0;i<n;i++)for(let e of near[L[i]])t.conflict[e]|=1<<i
 t.v=prod(variance,w)
 t.cost=av.map(c=>prod(scale,w,c))
}
for(let t of simple.concat(extra))prepare(t)
let bad=[0n,0n,0n,0n],by={},m=0n
for(let t of extra){
 if(t.k!=='apart'&&t.k!=='twice'){
   let p=t.c.toString(2).split('1').length-1
   bad[p]+=U(192n*t.cost[t.full],BigInt(t.L.length))
 }
}
let s2=bad[0]**2n+bad[3]**2n+U(bad[1]**2n+bad[2]**2n,3n)
console.log('bad',bad.map(v),Math.sqrt(Number(s2))/Number(S))
let old=0n,both=0n
let all=simple.concat(extra)
// Compare connected multisets to an independent search over closed words.
const key=a=>a.slice().sort((x,y)=>x-y).join(',')
let atlas=new Map(),connected=new Set()
for(let a of all){
 let edges=a.runs.flat(),t=key(edges)
 assert(!atlas.has(t));atlas.set(t,a.k)
 let c=0
 for(let e of edges)if(ends(e)[1]<ends(e)[0])c^=1<<(e%3)
 assert.equal(c,a.c)
 if(!['face','apart'].includes(a.k))connected.add(t)
}
let adj=Array.from({length:64},()=>[])
for(let e=0;e<192;e++){
 let [x,y]=ends(e)
 adj[x].push([e,y]);adj[y].push([e,x])
}
let words=new Set(),stack=[0]
function walk(x){
 if(x===0&&stack.at(-1)!==0&&[6,8].includes(stack.length))
    words.add(key(stack))
 if(stack.length===8)return
 for(let [e,y] of adj[x])if(e!==stack.at(-1)){
   stack.push(e);walk(y);stack.pop()
 }
}
walk(1)
assert.deepEqual(words,connected)
assert.deepEqual(counts,{twice:240,bond:1920,joint:2880,face:5088,apart:18792})
assert.equal(all.length,2930)
console.log('connected assignments checked',words.size)

for(let a of all)for(let b of all){
 if(a.c!==b.c)continue
 let h=0,ma=0,mb=0
 for(let i=0;i<a.L.length;i++){
    let p=b.pos[a.L[i]]
    if(p){h++;ma|=1<<i;mb|=p}
 }
 let x=a.v*b.v,y=a.cost[a.full^ma]*b.v,z=b.cost[b.full^mb]*a.v
 let A=a.full^ma,B=b.full^mb
 let single=x<y?(x<z?x:z):(y<z?y:z)
 let cross=0
 for(let i=0;i<a.L.length;i++)if(A&(1<<i))cross|=B&b.conflict[a.L[i]]
 let t=cross,best=single
 for(;;){
   let ban=0
   for(let w=t;w;w&=w-1)ban|=a.conflict[b.L[31-Math.clz32(w&-w)]]
   let c=a.cost[A&~ban]*b.cost[(B&~cross)|t]
   if(c<best)best=c
   if(t===0)break
   t=(t-1)&cross
 }
 let factor=BigInt(192*840/h)
 let l=q=>q.k==='simple'?q.L.length:q.k
 if(a.k==='simple'&&b.k==='simple'){both+=factor*best;continue}
 let cost=factor*best
 let k=l(a)+' '+l(b)
 by[k]=(by[k]||0n)+cost;m+=cost;old+=single*factor
}
for(let k in by){
 assert.equal(by[k],by[k.split(' ').reverse().join(' ')])
}

console.log('one, bothSimple',v(U(old,840n*S)),v(U(both,840n*S)))
console.log('near other',v(U(m,840n*S)))
let extraS=[0n,0n,0n,0n]
for(let t of extra){
 let w=t.cost[t.full]
 if(t.k==='apart'&&t.c===0)w=U(prod(pow(r,8),pow(Q(636000),4)),4n)
 extraS[t.c.toString(2).split('1').length-1]+=U(192n*w,BigInt(t.L.length))
}
let nrm=extraS[0]**2n+extraS[3]**2n+U(extraS[1]**2n+extraS[2]**2n,3n)
console.log('s2 through degree eight',extraS.map(v),Math.sqrt(Number(nrm))/Number(S))
assert(connected.size===1935)
assert(m<8536n*840n*S*S/1000000n&&both<2435n*840n*S*S/1000000n)
assert(nrm<Q(22068)**2n&&s2<Q(16655)**2n)
assert(Q(8536)+prod(Q(242800),Q(22068))<Q(13895))
assert(old>Q(21497)*840n*S&&old<Q(21498)*840n*S)
// Read the preceding certificate's eight upper entries for the separated
// fundamental list without the standalone six and eight cycles.
const raw=require('node:fs').readFileSync('OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md','utf8')
let fence='~'.repeat(3)
let prior=raw.split(fence+'js')[1].split(fence)[0]
let E=new Function('require','console',prior+'\nreturn excess.map(x=>(x+10n**16n-1n)/10n**16n)')(require,{log:()=>{}})
let base=[57678,35847,27237,23864].map(Q)
let wt=i=>i.toString(2).split('1').length-1
assert(E.length===8&&E.every((x,i)=>x<=base[wt(i)]))
let a=Q(238000),b=Q(6360)
let saved=[(a*a+12n*b*b)/(8n*S),a*b/S,b*b/S,0n]
let simple68=[43423,8965,180,0].map(Q)
let allExtra=base.map((x,i)=>x-saved[i]+U(extraS[i],i===1||i===2?3n:1n))
let normSq=q=>q[0]**2n+3n*q[1]**2n+3n*q[2]**2n+q[3]**2n
assert(normSq(allExtra)<Q(111000-1503)**2n)
assert(normSq(allExtra.map((x,i)=>x+simple68[i]))<Q(151000-1503)**2n)
for(let [X,B] of [[242800,7459],[241700,10951],[224000,5381]]){
 let x=Q(X)
 assert(x*x>=Q(B+8536+2435)*S+Q(151000)*x)
}
let x=Q(242800),eta=Q(324)
assert(Q(7459+8536)*S+x*Q(111000)+3n*x*eta+eta*eta
      <4318248n*S*S/100000000n)
console.log('all degree-eight and remaining thresholds checked')
~~~
