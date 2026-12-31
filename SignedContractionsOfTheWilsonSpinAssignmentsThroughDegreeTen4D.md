# Signed contractions of the Wilson spin assignments through degree ten

Paper theorem on III/master. The inputs are the [level-zero test (11)](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L747),
[spin tails and simple cycles](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L1)
and [two-sided conditional covariance](TwoSidedConditionalCovariancesOfAllWilsonSpinsThroughDegreeEight4D.md#L20)
at 8bc3679a02. No Lean registration or build is part of this calculation.

**Theorem.** Fix any $\beta\in I=[.48890,.48892]$ including the endpoints.
Use the original SU(2) Wilson measure on spatial side four, temporal
periods two and four. For every subcollection of spin assignments
of total degree at most ten,
$$
 \boxed{m'+.2428 s_2<.015077<.04318248.}                           \tag{1}
$$
For the portion of [both remaining tests](TwoSidedConditionalCovariancesOfAllWilsonSpinsThroughDegreeEight4D.md#L220)
with maximum degree exactly ten we have
$$
 m_{=10}<.002713,\qquad s_{=10}<.005343,\qquad
 m_{=10}+.2428s_{=10}<.004011.
$$
Both mixed orders with lower degrees are included. The earlier
overlap costs for degrees six and eight are also reduced.
Section 5 gives new sufficient bounds for the terms involving
degrees twelve and above. Those inequalities remain to be established.

## 1. Signed covariance on the physical law

Take probability Haar throughout. The spatial probability $\pi$ is
proportional to $\exp(\beta\sum_P\Re\operatorname{tr}X_P)$ on the
192 bonds of the periodic $4^3$ slice. The transfer kernel is
$$
 J(X,Y)=\int\prod_{e=(i,j)}v_\beta(X_e g_j Y_e^{-1} g_i^{-1})\,dg,
 \qquad v_\beta(U)=\frac{\exp(\beta\Re\operatorname{tr}U)}{Z(\beta)}.
$$
Let $R_m(t)=\int v_t\chi_m/(m+1)$ for the character of $\operatorname{Sym}^m$.
An assignment $a$ has degree $n_a=\sum_e m_e$ and support $L_a$.
Write $F_a$ for its vector of weighted Gram features in $J$.
The spatial probabilities, means and subtractions are unchanged at
every cutoff. Omit the constant and the 240 fundamental four-cycles.
The ordered near sum $m'$ adds the squared Hilbert–Schmidt norms of the
centered cross covariances of pairs with a shared bond, excluding pairs
with both entries standalone fundamental six- or eight-cycles.

For $E\subseteq L_a$ write
$$
 D_a(E)=\sum_i\operatorname{Var}_\pi
       (\mathbb E_\pi[F_{a,i}\mid X_{\text{outside }E}]).
$$
The quantity $s_2$ is the norm over the eight winding sectors of
the sums of $D_a(L_a)$, omitting the standalone fundamental six-
and eight-cycles. The two degree-ten quantities count near pairs
with maximum degree ten and conditional terms of degree ten on
nonseparated supports respectively. Separated supports are disjoint
unions of simple cycles, with neither common vertices nor faces
meeting two cycles through their bonds.

Each center flip across a periodic cut acts with sign given by the
sum of indices crossing the cut modulo two. Unequal sectors give
exactly zero covariance. For equal sectors let
$E\subseteq L_a\setminus L_b$, $H\subseteq L_b\setminus L_a$ with
no face meeting both $E$ and $H$. Conditioning on their joint exterior
keeps the shared links fixed. The two conditional integrals factor,
and neither mean reads the other set. This gives the identity
$$
 \operatorname{Cov}(F_a,F_b)=\operatorname{Cov}
  (\mathbb E[F_a\mid X_{\text{outside }E}],
   \mathbb E[F_b\mid X_{\text{outside }H}]).
$$
We use the resulting upper bound $D_a(E)D_b(H)$ for its squared norm.
As in the preceding paper, the enumeration tries every subset of
the second exclusive set that conflicts with the first, admitting
every remaining compatible bond on each side.

## 2. Reduction of the spin network before estimation

Along any bivalent chain Schur orthogonality forces a constant
positive index. The interior projections contract to one path matrix
with one factor of the dimension left per path and a factor of
$R_m(\beta)$ per link. The orientation reversal is the dual unitary
action. Define the common squared scale
$$
 w_a=\prod_e R_{m_e}(\beta)\le
 (.23527)^{n_a-2l}(.037603)^l
$$
where $l$ is the number of doubled bonds. No larger index occurs
in the range being counted. The remaining dimension factors enter
the formulas below.

Here is the exhaustion argument. Use the [Haar pairing formula](AllSpinAssignmentsOfTheFirstBlockedWilsonLayerAtTheSecondRung4D.md#L65)
on labeled strands. At a vertex no compatible matching pairs two
ends of the same bond. All resulting circuits are nonreversing
through closure. If two distinct circuits meet at a vertex one can
splice them without an immediate reversal. Of the two cross matchings
of the four ends, at least one joins different bond labels in both
pairs. Repeat until each connected support has a single circuit.
It follows that enumerating the closed nonreversing words through a
fixed oriented bond and **deduplicating their multiplicity vectors**
finds every contributing connected assignment through that bond.
A disconnected assignment through degree ten has exactly two components,
each a simple cycle of length four or six, since the graph is bipartite
and has girth four. These are enumerated separately.

After collapse of bivalent chains the degree-ten list is as follows.
The numbers count assignments on the whole slice.

| geometry | count |
|---|---:|
| simple ten-cycle | 698112 |
| disjoint four- and six-cycles, no common incident face | 343296 |
| disjoint four- and six-cycles with a common incident face | 123264 |
| two circuits at a single four-valent vertex | 80640 |
| three paths between two vertices, doubled path length one | 49920 |
| same, doubled path length two | 7680 |
| same, doubled path length three | 3840 |
| two four-cycles joined by a doubled bond | 19200 |
| four fundamental paths joining two four-valent vertices | 1920 |

In particular the doubled bridge between two squares would be missed
by taking only unions of two simple cycles. The check also visits
each four-plus-six multiset separately to verify its inclusion.

### Exact local contractions

Identify a fundamental path matrix with its unit quaternion
$u=(u_0,\mathbf u)$, so $\chi(u)=2u_0$. Write $X_a=\|F_a\|^2/w_a$.
All paths are oriented and if necessary inverted to use the same
end frames. A central conditional fundamental mean matrix is a scalar
times a unit quaternion. A conditional adjoint mean is a scalar
times a rotation. Consequently these formulas also evaluate the
norm of the feature vector **after** integrating mutually free path
segments, on extracting the corresponding scalar factors.

* On one simple circuit $X_a=4u_0^2$. On two disconnected circuits
  it is $16u_0^2 v_0^2$.
* For two circuits meeting at one vertex the three Haar contractions
  have weight $2/3$ each after extracting $w_a$. Their traces are
  $\chi(u)\chi(v),\chi(uv),\chi(uv^{-1})$ up to signs. Squaring and
  summing cancels the cross terms, giving
  $X_a=16u_0^2v_0^2+(16/3)(\mathbf u\cdot\mathbf v)^2$.
* For a doubled path joining the ends of two fundamental paths, call
  $u,v$ the two fundamental paths closed by the inverse doubled path
  in the fundamental representation. The spin-two-index projection
  is the symmetric tensor square. At each trivalent vertex there are
  two admissible pairings. Their four combinations have total squared
  scale $4/3$ after extracting $w_a$, since the path dimensions
  multiply to $2\cdot2\cdot3$ and each end has pairing coefficient
  $1/6$. The bond symmetrizer gives
  $\chi(u)\chi(v)-\chi(uv^{-1})/2=3u_0v_0-\mathbf u\cdot\mathbf v$
  up to orientation and overall sign. The subtracted term is the
  antisymmetric projection of the two fundamental indices, namely
  the contraction with the unit alternating tensor. Equivalently
  average $\chi(u)\chi(v)$ and $\chi(uv)$ using the character identity.
  Thus $X_a=(4/3)(3u_0v_0-\mathbf u\cdot\mathbf v)^2\le12$.
  A long doubled path has just one symmetric projection after
  collapsing its internal bivalent vertices.
* On the doubled bridge the scalar part of each loop disappears.
  In $\mathbb C^2\otimes(\mathbb C^2)^*$ the traceless subspace is the
  adjoint representation. Use the three imaginary quaternion basis
  matrices divided by $\sqrt2$ as orthonormal vectors. The invariant
  coupling to another adjoint is the sum over these three matched
  basis elements divided by $\sqrt3$. Pairing a loop with such a
  basis matrix extracts $\sqrt2$ times its vector coordinate.
  Thus the contracted scalar is $(2/3)\mathbf u\cdot O\mathbf v$
  up to sign for the bridge rotation $O$. The dimension factor is
  12, so $X_a=(16/3)(\mathbf u\cdot O\mathbf v)^2\le16/3$.
* For four parallel paths the endpoint invariant spaces have dimension
  two, by decomposing the first pair and last pair as singlet plus
  triplet. The tensor product of path matrices, compressed between
  these spaces, has squared Hilbert–Schmidt norm at most two.
  Multiplying by the dimension factor sixteen gives $X_a\le32$.
* For the repeated four-cycle at degree eight the character is
  $\chi_2$, giving $X_a\le9$.

## 3. Conditional charges inside a path and across junctions

Use the [run estimates](TwoSidedConditionalCovariancesOfAllWilsonSpinsThroughDegreeEight4D.md#L146)
with amplitudes $.65143,.4769,.38$ on one, two, three consecutive
fundamental bonds of one face. Use $.318$ for an entire elementary
square that is a separate trace and $.33382$ for a single bond of
an index-two path. In the latter case the four staples give a
translated central law with mean adjoint matrix norm at most
$R_2(4\beta)<.33382$. A run cannot cross a junction. Runs are
selected without a common incident face, so their joint conditional
integral factors. The score for a subset of allowed links bounds
that for a larger set by conditional Jensen.

### A second integration for unused bonds

For the second moment of the first integral keep a set of unused
fundamental bonds, mutually free and sharing no face with any selected
run. This leaves all scalar and matrix outputs of the first integration
unchanged. Condition on the other links. In a fundamental path with
$f$ such bonds, the remaining unit quaternion $u$ has second moment
$$
 \mathbb E[uu^\top]=(1-\delta)I_4/4+\delta\, pp^\top,\qquad
 0\le\delta\le d^f,\quad d=.33382
$$
for some unit quaternion $p$. Indeed the products of independent
translated central laws give a translated convolution. For a central
law $\mathbb E u_0^2=(1+3\delta)/4$ by $\chi^2=1+\chi_2$ and the
three vector coordinates are isotropic. The adjoint factors multiply.
This includes the deterministic case $f=0$. At a doubled path hold
the adjoint matrix fixed and choose its lift as the common closing
matrix in both fundamental paths.

If $x=d^f,y=d^g$ for the two paths, the following bound the expected
$X_a$ after the scalar run factors have been extracted.

| single circuit | disjoint product | joint vertex | three paths with a doubled path |
|---|---|---|---|
| $1+3x$ | $(1+3x)(1+3y)$ | $2+2x+2y+10xy$ | $1+2x+2y+7xy$ |

For the joint vertex expand the two second moments into the isotropic
and deterministic terms. The bounds with neither, one or both
deterministic are respectively $2,4,16$. For the three paths they
are $1,3,12$, since the signed bilinear form in §2 has diagonal
entries $3,-1,-1,-1$. The two free families are conditionally
independent, so the interpolation is bilinear. In both cases its
upper bound increases in each variable. Keep the constant bounds
of §2 on the other geometries. This integration also applies if the
unused bonds are outside the exclusive set of §1. It estimates a
single second moment **after** the two-sided signed identity.

### Averaging several singleton charges without assuming independence

A fundamental singleton at $e$ contributes a squared factor
$R_1(\beta |H_e|)^2$, where $H_e$ is the sum of the four unit staple
quaternions. For a chosen set of mutually free singleton bonds take
one of them, $e$, and count the opposite parallel bonds on its four
faces that share no face with any other remaining singleton.
Call that number $h$. The opposite bonds are pairwise free, a
geometric property checked for all 192 bonds on side four. Each
enters exactly one of these four staples. Given all other variables
their laws factor and each mean has norm at most $b=.65143$.
The other remaining singleton factors are fixed by this conditioning.
Thus with $l=4-h$,
$$
 \mathbb E[|H_e|^2\mid\text{rest}]\le
 z_h=4+l(l-1)+2lhb+h(h-1)b^2 .
$$
The following affine bounds hold on $0\le q\le16$ at $B=.48892$.

$$
 R_1(B\sqrt q)^2\le c_h+\sigma_h(q-z_h).
$$

| $h$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| $c_h$ | .424400 | .398 | .370 | .343 | .317 |
| $\sigma_h$ | 0 | .013940 | .015970 | .018150 | .020395 |

For zero use $b^2$. Otherwise the integer verification uses monotonicity
of the left side and the smaller endpoint of the affine side on
160000 subintervals. The upper bound at the larger endpoint uses the
[continued fraction for the ratios](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L296)
starting at the lower denominator eight, alternating outward roundings
down to the lower denominator two. Hence $c_h$ pays for $e$ in
expectation, leaving the other factors. Repeat with one fewer
singleton and recompute $h$. No conditional distribution of a
deleted variable is used as a new underlying law. Each integration
is under the same $\pi$. Alternatively pay for one singleton by the
[spatial average](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L639)
$.48892\cdot .6353$ with the other factors bounded pointwise.
All nonsingleton factors in this step have already been bounded
pointwise. The two ways of paying are minimized, never multiplied
on the same singleton.

## 4. Enumeration and checks

The program in §6 constructs all connected degree-ten assignments
through a fixed positive first bond by the closed-word search, then
adds the disconnected cases and the lower degrees. The group of
sixteen signed grid symmetries preserving that **unoriented** bond
gives 5320 representatives of 71590 assignments through the mark.
For each representative the first recursion enumerates permitted run
choices, their excluded faces and second integrations. The minimum
over masks inside each allowed mask is taken by successive subset
minima. Taking minima over the stabilizer of an assignment is valid
by the same spatial symmetries, and removes dependence on arbitrary
path and rounding order. The program checks that all transposed
class sums agree exactly as integers.

For a pair sharing $h$ distinct bonds the multiplier is $192/h$,
and for one assignment with $l$ bonds it is $192/l$. Thus all common
marks of a given pair together count it once. Inside each orbit of
the first assignment one may use its representative and multiply
by its orbit size, since the entire second list and the equality
of wrap sectors are preserved by each symmetry. There are 83447936
representative comparisons after the sector test. Both orders are
enumerated. For a single assignment group by number of odd axes,
then divide the two middle groups by three by axis symmetry.

| sum | upper bound |
|---|---:|
| all ordered near pairs through degree eight | .005526 |
| same, excluding the standalone fundamental 6,8 pairs | .004341 |
| all ordered near pairs of maximum degree ten | .002713 |
| conditional norm for nonseparated assignments of degree ten | .005343 |
| conditional norm through degree ten, omitting standalone fundamental 6,8 | .033042 |
| conditional norm through degree ten, including those cycles | .074452 |

For two separated elementary squares use the conditional variance
bound from the [short interval for their product](TwoSidedConditionalCovariancesOfAllWilsonSpinsThroughDegreeEight4D.md#L171).
All other bounds in this calculation use the second moment of the
conditional mean as an upper bound on its variance. The table gives
(1) by $.004341+.002713+.2428\cdot.033042<.015077$.

## 5. Combining the remaining separated components and both tests

The higher separated unions can now use the new charges for their
shorter components. Group fundamental simple cycles by lengths
$4,6,8,10,\ge12$. Keep the eight parity entries, with convolution
under addition modulo two. For each class use a vector $C_i$ of
averaged upper bounds on weighted squared conditional trace means
and $B_i$ of pointwise upper bounds. For lengths six through ten
the code uses §3, omitting every singleton averaging gain in $B_i$.
The second integration remains available in a pointwise bound for
the conditional mean given the whole cycle exterior, since all the
bonds being integrated are within that cycle. These are raw second
moments. No variance saving from a standalone component is spent on
its products.

For length four use the previous [square and line allowances](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L207)
$.238$ at zero and $.00636$ at each unit parity. For lengths at least
twelve take the [old 10–64 bound](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L223)
and remove the **formal** degree-ten allocation of that same maximum
free set calculation. The pointwise bound divides this remainder
by $.7319$ as in that calculation. For $j$ components from the
largest occupied length class $i>4$, use
$$
 C_i*B_i^{*(j-1)}/j!
$$
times the exponential series of the pointwise allowances for smaller
classes, keeping at most sixteen components in total. In a valid
separated union the individual conditional functions agree with the
single-cycle functions on the same exterior, hence one averaged factor
suffices. Repeated or conflicting choices are included only in the
nonnegative bounding sums. Retain exactly the ranges of total degree
at least twelve. In particular two components of lengths four and six
are already paid, whereas two of length six must still be included.
For all-square unions take a quarter of the raw squared maximum by
the interval variance bound. Higher-spin separated components cost
at most $.001503$ in norm by the [marked higher-spin estimate](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L330).
The pointwise sum of the fundamental allowances is checked below
$.7-.000501$, as required for that estimate.

Let $K_M$ keep index at most $M$ on each bond and total degree at
most 110. Let $m_{12}$ count the ordered near sum with **at least one**
degree at least twelve in the residual list in $K_M$. Let $s_{12}$
be the norm of the eight conditional sums on nonseparated assignments
of degree at least twelve in $K_M$. The preceding calculation and
the [sector projection bound](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L352)
give, for the centered residual covariance norm $h$ on that list,
$$
 h^2\le .005526+.002713+m_{12}+(.132900+s_{12})h,\qquad
 s_2(K_M)\le .098510+s_{12}.
$$
Here are the resulting **sufficient tests** at the fixed coupling.

| $M$ | $x$ | sufficient upper bound on $m_{12}+x s_{12}$ | conclusion |
|---:|---:|---:|---|
| 6 | .2428 | .011974 | (11) at all cutoffs |
| 4 | .2417 | .018057 | $A_0(2)<31/200$ directly |
| 3 | .224 | .012167 | $A_0(2)<31/200$ directly |

Each row gives $h\le x$ by the quadratic inequality. For six use
the [trace tail](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L81)
$\eta=.000324$ outside $K_6$. Cauchy–Schwarz on the centered Gram
kernels pays $2x\eta+\eta^2$ for both mixed orders and the tail
with itself. The tail of the conditional sums costs at most $\eta$.
Thus under that row
$$
 m'+xs_2\le .004341+.002713+.011974+.098510x+3x\eta+\eta^2
 <.04318248 .
$$
For four and three the [relative tail and full trace comparison](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L385)
applies with the same $x$. In particular for the full covariance $C$
and mean $v$, $d_*=\|v\|^4+2\langle v,Cv\rangle$, use
$\operatorname{Tr}T^4\ge d_*^2+\operatorname{Tr}C^4$ in
$A_0(2)=\log((\operatorname{Tr}T^2)^2/\operatorname{Tr}T^4)$.
The small side enters the unchanged
[root-2878 criterion](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L1164)
through $A_1(1)-W_1=A_0(2)$. Neither the spatial normalization nor
the four separate laws, common auxiliary time and original-sweep
endpoint of the cofinal alternative are changed by this calculation.

## 6. Reproducible arithmetic

Run this block with Node. Series and final totals use BigInt at
scale $10^{14}$. For the small masks the scale is $10^6$. The
largest scaled charge is $32\cdot10^6$, so charge products are below
$2^{50}$ and additions are flushed to BigInt at $2^{51}$ before
the next addition. In the small ceiling operations both the numerator
and denominator are positive integers, with numerator below $2^{50}$,
so rounding to nearest before the ceiling cannot cross the next
integer boundary. The multiplier 2520 clears the denominators
through ten. Decimal output serves only to display the bounds.

~~~js
'use strict'
const assert=require('node:assert/strict')
const S=10n**14n,Q=x=>BigInt(x)*S/1000000n,U=(x,d)=>(x+d-1n)/d
const prod=(...a)=>U(a.reduce((s,x)=>s*x,S),S**BigInt(a.length))
const sum=a=>a.reduce((s,x)=>s+x,0n)
const pow=(x,k)=>prod(...Array(k).fill(x))
const v=x=>Number(x)/Number(S)
const r=Q(235270),r2=Q(37603)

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

const key=a=>a.slice().sort((x,y)=>x-y).join(',')
const adj=Array.from({length:64},()=>[]),endsAt=Array.from({length:192},(_,e)=>ends(e))
for(let e=0;e<192;e++){
 let [x,y]=endsAt[e]
 adj[x].push([e,y]);adj[y].push([e,x])
}
let words=new Map(),stack=[0]
function walk(x){
 if(stack.length===10){
   if(x===0&&stack.at(-1)!==0)words.set(key(stack),stack.slice())
   return
 }
 for(let [e,y] of adj[x])if(e!==stack.at(-1)){
   stack.push(e);walk(y);stack.pop()
 }
}
walk(1)
function classify(L){
 let M=new Map(),V=new Map()
 for(let e of L){
   M.set(e,(M.get(e)||0)+1)
   for(let x of endsAt[e]){
     if(!V.has(x))V.set(x,new Set())
     V.get(x).add(e)
   }
 }
 let c=L.reduce((p,e)=>p^((endsAt[e][1]<endsAt[e][0])?1<<(e%3):0),0)
 let edges=[...M.keys()],junc=[...V].filter(([x,E])=>E.size>2)
 let kind=junc.length?junc.map(([x,E])=>[...E].map(e=>M.get(e)).sort().join('')).sort().join('/'):'cycle'
 let seen=new Set(),paths=[]
 for(let [x,E] of junc.length?junc:[[0,V.get(0)]])for(let e of E){
   if(seen.has(e))continue
   let vals=[],y=x,f=e
   do{
     assert(!seen.has(f))
     assert.equal(M.get(f),M.get(e))
     vals.push(f);seen.add(f)
     let [a,b]=endsAt[f]
     y=a===y?b:a
     if(V.get(y).size!==2||y===x)break
     f=[...V.get(y)].find(s=>s!==f)
   }while(true)
   paths.push({s:x,t:y,links:vals,m:M.get(e)})
 }
 if(seen.size!==M.size)throw Error('missing')
 return {c,kind,paths,edges}
}

// Exactly the disconnected supports or closures through the first positive x bond.
function change(perm,sgn,off){
 return endsAt.map(([x,y],e)=>{
    let v=(sgn[e%3]<0?y:x),u=0
    for(let i=0;i<3;i++)u+=4**perm[i]*((off[i]+sgn[i]*(Math.floor(v/4**i)%4)+4)%4)
    return u*3+perm[e%3]
 })
}
let fixes=[]
for(let x of [-1,1])for(let y of [-1,1])for(let z of [-1,1])
 for(let p of [[0,1,2],[0,2,1]])fixes.push(change(p,[x,y,z],[x<0?1:0,0,0]))
let sixes=new Map()
for(let p of [[0,1,2],[1,0,2],[2,1,0]])for(let i=0;i<64;i++){
 let perm=change(p,[1,1,1],[i%4,(i>>2)%4,i>>4])
 for(let {L} of through(6)){
  let C=L.map(e=>perm[e]);sixes.set(key(C),C)
 }
}
assert.equal(sixes.size,2560)
let full=new Map(),wrap=e=>endsAt[e][1]<endsAt[e][0]?1<<(e%3):0
function put(L,a){
 let k=key(L)
 assert(!full.has(k))
 let {paths,kind,edges,c}=a
 let N=L.length
 let tag=kind==='cycle'?(paths[0].m===1?'ring':'twice'):kind==='pair'?(edges.some(x=>paths[0].links.includes(x)&&paths[1].links.some(y=>near[x].has(y)))?'face':'apart'):
 kind==='1111'?'joint':kind==='112/112'?(paths.some(t=>t.s===t.t)?'bar':'theta'):'four'
 if(tag==='four')assert.equal(kind,'1111/1111')
 if(kind==='1111')assert(paths.length===2&&paths.every(p=>p.s===p.t&&p.m===1))
 if(kind==='1111/1111')assert(paths.length===4&&paths.every(p=>p.s!==p.t&&p.m===1))
 if(kind==='112/112'){
   assert.equal(paths.length,3)
   assert.equal(paths.filter(p=>p.m===2&&p.s!==p.t).length,1)
   assert.equal(paths.filter(p=>p.s===p.t).length,tag==='theta'?0:2)
 }
 assert.equal(edges.length,new Set(edges).size)
 assert.equal(c,L.reduce((w,e)=>w^wrap(e),0))
 let doubled=paths.filter(t=>t.m===2).reduce((s,t)=>s+t.links.length,0)
 let name=N+' '+tag+(doubled?' '+doubled:'')
 full.set(k,{edges,paths,c,tag,N,doubled,name,L,k})
}
for(let L of words.values())put(L,classify(L))
words.clear()
for(let {L} of through(6).concat(through(8)))put(L,classify(L))
for(let i=0;i<240;i++)for(let j=i;j<240;j++){
 let L=[...R[i],...R[j]]
 if(!L.includes(0))continue
 if(R[i].flatMap(ends).some(v=>R[j].flatMap(ends).includes(v)))put(L,classify(L))
}
function disjoint(X,Y){
 let L=X.concat(Y)
 if(!L.includes(0))return
 let vs=Y.flatMap(ends)
 if(X.flatMap(ends).some(x=>vs.includes(x)))return
 put(L,{edges:L,c:L.reduce((u,e)=>u^wrap(e),0),kind:'pair',paths:[X,Y].map(links=>({s:0,t:0,m:1,links}))})
}
for(let i=0;i<240;i++){
 for(let j=i+1;j<240;j++)disjoint(R[i],R[j])
 for(let a of R[i].includes(0)?sixes.values():through(6).map(t=>t.L))disjoint(R[i],a)
}
let reps=[],cnt={},pop={},elts=[[],[],[],[],[],[],[],[]]
for(let t of full.values()){
 if(t.orbit)continue
 let o=new Set(fixes.map(f=>key(t.L.map(e=>f[e]))))
 t.mult=o.size
 let h=t.edges.length
 for(let k of o){
    let a=full.get(k)
    assert(a&&!a.orbit&&a.name===t.name)
    a.orbit=t

    for(let f of fixes){if(key(t.L.map(e=>f[e]))===k){a.seq=t.edges.map(e=>f[e]);break}}
    elts[a.c].push(a)
 }
 cnt[t.name]=(cnt[t.name]||0)+t.mult
 pop[t.name]=(pop[t.name]||0)+t.mult*192*2520/h
 reps.push(t)
}
for(let k in pop)pop[k]/=2520
console.log('atlas',full.size,reps.length,elts.map(t=>t.length),cnt,pop)

assert.deepEqual([full.size,reps.length],[71590,5320])
assert.deepEqual(pop,{
 '10 ring':698112,'10 face':123264,'10 apart':343296,'10 joint':80640,
 '10 four':1920,'10 bar 1':19200,'10 theta 1':49920,'10 theta 2':7680,
 '10 theta 3':3840,'6 ring':2560,'8 ring':39840,'8 twice 4':240,
 '8 theta 1':1920,'8 joint':2880,'8 face':5088,'8 apart':18792
})
// Witness that all intersecting 4+6 pairs are included.
for(let x of R)for(let y of x.includes(0)?sixes.values():through(6).map(t=>t.L))
 assert(full.has(key(x.concat(y))))

// Verify four affine majorants at the right endpoint using monotone
// character ratios on the grid q=i/10000, q=|staples|^2.
const edgeRates=[424400,398000,370000,343000,317000]
function checkAffine(){
 const step=10000n,T=48892n*S/100000n
 for(let h=1;h<=4;h++){
    let l=BigInt(4-h),k=BigInt(h),a=65143n*S/100000n
    let z=(4n+l*(l-1n))*S+2n*l*k*a+k*(k-1n)*a*a/S
    let slope=BigInt([0,13940,15970,18150,20395][h])*S/1000000n
    let c=Q(edgeRates[h])
    for(let i=1n;i<=16n*step;i++){
       let x=i*S/step,t2=x*T*T/(S*S)
       let lo=8n*S
       for(let j=7n;j>=2n;j--)lo=j*S+(j%2n?U(t2*S,lo):t2*S/lo)
       let r=U(t2*S*S,lo*lo)
       assert(r*S<c*S+slope*(x-S/step-z))
    }
 }
}
checkAffine()

const D=1000000,up=(a,b)=>Math.ceil(a*b/D)
const rates=[D,651430,476900,380000,318000,333820]
let bit=z=>31-Math.clz32(z),size=x=>x.toString(2).split('1').length-1
const on=up(488920,635300),pw=[D]
for(let i=0;i<=10;i++)pw.push(up(pw.at(-1),rates[5]))
const sq=i=>up(rates[i],rates[i]),VS=i=>D+3*pw[i]
const opp=Array.from({length:192},(_,e)=>[...near[e]].filter(f=>f!==e&&f%3===e%3))
for(let p of opp){
 assert.equal(p.length,4)
 assert(p.every(e=>p.every(f=>e===f||!near[e].has(f))))
}
function prep(t){
 let {paths,edges,tag}=t,n=edges.length,M=1<<n
 let pos=new Uint16Array(192),conf=new Uint16Array(192)
 edges.forEach((e,i)=>{pos[e]=1<<i;for(let f of near[e])conf[f]|=1<<i})
 let mask=L=>L.reduce((x,e)=>x|pos[e],0)
 let group=edges.map(()=>[])
 const add=(L,h)=>{let m=mask(L);group[bit(m&-m)].push([m,h])}
 let A=0,B=0,rep=0
 for(let p of paths){
    let R=p.links,h=R.length
    if(p.m===2){rep|=mask(R);for(let e of R)add([e],5);continue}
    if(!A)A=mask(R);else B|=mask(R)
    let cyclic=['ring','apart','face'].includes(tag)
    if(cyclic&&h===4&&P.some(l=>l.every(e=>R.includes(e))))add(R,4)
    for(let j=1;j<=3;j++)for(let i=0;i<h;i++){
       if(i+j>h&&!cyclic)continue
       let L=Array.from({length:j},(_,l)=>R[(i+l)%h])
       if(j===1||P.some(p=>L.every(e=>p.includes(e))))add(L,j)
    }
 }
 let ban=new Uint16Array(M),moment=new Uint32Array(M).fill(32*D)
 let plain=new Uint32Array(M),avg=new Uint32Array(M),cost=new Uint32Array(M).fill(32*D)
 plain[0]=avg[0]=D
 for(let m=0;m<M;m++){
   let z=m&-m,i=bit(z),u=m^z
   if(m)ban[m]=ban[u]|conf[edges[i]]
   if(!m||(!(m&rep)&&!(ban[u]&z)&&moment[u]<32*D)){
     let f=size(m&A),g=size(m&B),x=pw[f],y=pw[g],xy=up(x,y)
     if(tag==='ring')moment[m]=VS(f)
     if(tag==='joint')moment[m]=2*D+2*x+2*y+10*xy
     if(tag==='theta')moment[m]=D+2*x+2*y+7*xy
     if(tag==='bar')moment[m]=Math.ceil(16*D/3)
     if(tag==='twice')moment[m]=9*D
     if(tag==='apart'||tag==='face')moment[m]=up(VS(f),VS(g))
   }
   if(!m)continue
   for(let [g,j] of group[i]){
      if((m&g)!==g)continue
      let w=m^g
      if(!plain[w]||(ban[w]&g))continue
      let x=up(plain[w],sq(j)),y=up(avg[w],sq(j))
      if(j===1)y=Math.min(y,up(plain[w],on))
      if(!plain[m]||x<plain[m])plain[m]=x
      if(!avg[m]||y<avg[m])avg[m]=y
   }
 }
 function down(a){
   for(let h=1;h<M;h*=2)for(let x=0;x<M;x+=h*2)for(let j=x;j<x+h;j++)if(a[j]<a[j+h])a[j+h]=a[j]
 }

 let star=new Uint32Array(M)
 star[0]=D
 for(let m=1;m<M;m++)if(plain[m]){
    let sel=0
    for(let w=m&~rep;w;w&=w-1){
      let e=w&-w
      if((conf[edges[bit(e)]]&m)===e)sel|=e
    }
    if(sel===m){
       let best=avg[m]
       for(let w=sel;w;w&=w-1){
          let k=w&-w,y=m^k,count=0
          for(let e of opp[edges[bit(k)]])if(!(conf[e]&y))count++
          best=Math.min(best,up(star[y],edgeRates[count]))
       }
       star[m]=best
    }
    if(sel)avg[m]=Math.min(avg[m],up(star[sel],plain[m^sel]))
 }
 down(moment)
 for(let m=0;m<M;m++)if(avg[m])cost[m]=up(avg[m],moment[(M-1)^ban[m]])
 t.point=Math.min(...Array.from(plain,(x,i)=>x?up(x,moment[(M-1)^ban[i]]):32*D))
 down(cost)
 if(t.mult!==16){
    let dest=new Uint16Array(M)
    for(let f of fixes)if(key(t.L.map(e=>f[e]))===t.k){
       for(let m=1;m<M;m++){
          let z=m&-m
          dest[m]=dest[m^z]|pos[f[edges[bit(z)]]]
          cost[m]=Math.min(cost[m],cost[dest[m]])
       }
    }
 }
 t.cost=cost;t.conf=conf;t.pos=pos;t.full=M-1
 t.W=prod(pow(r,t.N-2*t.doubled),pow(r2,t.doubled))
}
for(let t of reps)prep(t)
let summary={},pen=Array(4).fill(0n)
for(let t of reps)if(t.N===10){
 let h=size(t.c),w=U(t.W*BigInt(t.cost[t.full]*t.mult*192),BigInt(D*t.edges.length))
 if(!['apart','ring'].includes(t.tag))pen[h]+=w
 summary[t.name]=(summary[t.name]||0n)+w
}
console.log('charges',Object.fromEntries(Object.entries(summary).map(([k,x])=>[k,v(x)])),pen.map(v))
console.log('bad norm',Math.sqrt(v((pen[0]**2n+pen[3]**2n+U(pen[1]**2n+pen[2]**2n,3n))/S)))

let eight=f=>Array.from({length:8},(_,i)=>f(size(i)))
let zero=()=>eight(()=>0n),plus=(a,b)=>a.map((x,i)=>x+b[i])
let conv=(a,b,j=1)=>a.map((_,i)=>U(sum(a.map((x,k)=>x*b[i^k])),S*BigInt(j)))
function vec(choose,pt=false){
 let o=Array(4).fill(0n)
 for(let t of reps)if(choose(t)){
   let cost=pt?t.point:t.cost[t.full]
   if(t.tag==='apart'&&t.c===0&&t.N===8&&!pt)cost=up(sq(4),sq(4))*4
   o[size(t.c)]+=U(t.W*BigInt(cost*t.mult*192),BigInt(D*t.edges.length))
 }
 return eight(h=>U(o[h],h===1||h===2?3n:1n))
}
const X=vec(t=>t.N===10||t.tag!=='ring'),Y=vec(t=>true)
const A=eight(h=>[Q(238000),Q(6360),0n,0n][h])
let C={},B={}
for(let n of [6,8,10]){
 C[n]=vec(t=>t.N===n&&t.tag==='ring')
 B[n]=vec(t=>t.N===n&&t.tag==='ring',true)
}
let L=eight(h=>U([23569n,58663n,50372n,14667n][h]*S,BigInt(h===1||h===2?3000000:1000000)))
// Remove from L the allocated fundamental simple degree 10 terms.
let ten=[0n,0n,0n,0n]
for(let t of reps)if(t.N===10&&t.tag==='ring'){
  let m=t.edges.length,M=1<<m,q=[0]
  for(let i=1;i<M;i++){
    let z=i&-i
    q[i]=Math.max(q[i^z],1+q[i&~t.conf[t.edges[bit(z)]]])
  }
  let f=q[M-1],h=size(t.c)
  ten[h]+=4n*48892n*6353n*23527n**10n*65143n**BigInt(2*f-2)*BigInt(t.mult*192)*S/
         (10n*100000n**BigInt(10+2*f-1)*10000n)
}
C[12]=L.map((x,i)=>x-ten[size(i)]/(size(i)===1||size(i)===2?3n:1n))
B[12]=C[12].map(x=>U(x*S,Q(731900)))
console.log('subtracted',ten.map(v),'remainder',C[12].map(v))
// Take one averaged component in the largest occupied length class.
let high=C[12],beta=A,terms=[eight(()=>0n)]
terms[0][0]=S
let only=S
for(let j=1;j<=16;j++){
 terms[j]=conv(terms[j-1],A,j)
 only=only*A[0]/(S*BigInt(j))
 if(j>=3){
    high=plus(high,terms[j])
    high[0]-=3n*only/4n
 }
}
for(let n of [6,8,10,12]){
 let W=C[n]
 for(let h=1;h<=16;h++){
   if(h>1)W=conv(W,B[n],h)
   for(let j=Math.max(3-h,0);j<=16-h;j++)high=plus(high,conv(W,terms[j]))
 }
 let pairs=conv(C[n],B[n],2)
 if(n>6)pairs=plus(pairs,conv(C[n],beta))
 high=plus(high,pairs)
 for(let j=16;j>=1;j--){
   let p=terms[j],termB=terms[0]
   for(let h=1;h<=j;h++){
     termB=conv(termB,B[n],h)
     p=plus(p,conv(terms[j-h],termB))
   }
   terms[j]=p
 }
 beta=plus(beta,B[n])
}
const norm=q=>Math.sqrt(Number(sum(q.map(x=>x*x))))/Number(S)
console.log('high',high.map(v),'beta sum',v(sum(beta)))
console.log('bounds',norm(X),norm(Y),norm(plus(high,X))+.001503,norm(plus(high,Y))+.001503)

function pairs(){
 const out={}
 const labels=[...new Set(reps.map(t=>t.name))],n=labels.length
 const layers=elts.map(L=>{
   let row=labels.map(name=>({name,items:[]}))
   for(let b of L)row[labels.indexOf(b.name)].items.push([b.seq,b.orbit.cost])
   return row.filter(q=>q.items.length)
 })
 const bar=2**51
 let hits=0
 let move=new Int32Array(1024),ban=new Uint16Array(1024)
 for(let a of reps){
   let u=a.cost,conf=a.conf,pos=a.pos
   for(let layer of layers[a.c]){
      let sums=Array(11).fill(0),high=Array(11).fill(0n)
      for(let [L,w] of layer.items){
         let A=a.full,B=w.length-1,h=0,Z=0
         for(let i=0;i<L.length;i++){
            let e=L[i],b=pos[e]
            if(b){A^=b;B^=1<<i;h++}
         }
         for(let m=B;m;m&=m-1){
           let b=m&-m
           if(conf[L[bit(b)]]&A)Z|=b
         }
         let C=B^Z,price=u[A]*w[C]
         for(let j=1,t0=Z;t0;t0&=t0-1){
           let flag=t0&-t0,bits=conf[L[bit(flag)]]
           for(let i=0;i<j;i++){
              move[i+j]=move[i]|flag
              ban[i+j]=ban[i]|bits
              let p=u[A&~ban[i+j]]*w[C|move[i+j]]
              if(p<price)price=p
           }
           j*=2
         }
         if(sums[h]>=bar){high[h]+=BigInt(sums[h]);sums[h]=0}
         sums[h]+=price
         hits++
      }
      let k=a.name+' vs '+layer.name
      let total=0n
      for(let h=1;h<=10;h++)total+=BigInt(a.mult*192*2520/h)*(high[h]+BigInt(sums[h]))
      out[k]=(out[k]||0n)+total
   }
 }
 const weight=Object.fromEntries(reps.map(t=>[t.name,t.W]))
 let low=0n,mm=0n,rows={},old=0n,diff=0n
 for(let [k,value] of Object.entries(out)){
    let [a,b]=k.split(' vs ')
    let fee=U(value*weight[a]*weight[b],2520n*S*BigInt(D)**2n)
    if(!(a.startsWith('10')||b.startsWith('10'))&&(!a.endsWith('ring')||!b.endsWith('ring')))old+=fee
    if(value!==out[b+' vs '+a]){diff+=1n;if(diff<5n)console.log(k,value,out[b+' vs '+a])}
    if(a.startsWith('10')||b.startsWith('10')){
       mm+=fee
       let group=a.startsWith('10')?a+' '+(b.startsWith('10')?'same':'low'):'mixed'
       rows[group]=(rows[group]||0n)+fee
    }else low+=fee
 }
 console.log('matches',hits,'low',v(low),'higher',v(mm),Object.fromEntries(Object.entries(rows).map(([k,x])=>[k,v(x)])))
 console.log('old extra, different roundings',v(old),diff)
 assert(diff===0n&&hits===83447936)
 assert(rows.mixed<Q(1214)&&mm<Q(2713)&&low<Q(5526)&&old<Q(4341))
 return {mm,low,out,old}
}
let paid=pairs()

let ns=q=>sum(q.map(x=>x*x))
assert(ns(X)<Q(33042)**2n&&ns(Y)<Q(74452)**2n)
assert(sum(beta)+Q(501)<Q(700000))
assert(ns(plus(high,X))<Q(98510-1503)**2n)
assert(ns(plus(high,Y))<Q(132900-1503)**2n)
assert(pen[0]**2n+pen[3]**2n+U(pen[1]**2n+pen[2]**2n,3n)<Q(5343)**2n)
assert((Q(4341)+Q(2713))*S+Q(242800)*Q(33042)<Q(15077)*S)
assert(paid.mm*S+Q(242800)*Q(5343)<Q(4011)*S)
for(let [a,b] of [[242800,11974],[241700,18057],[224000,12167]]){
 let x=Q(a)
 assert(x*x>=Q(5526+2713+b)*S+x*Q(132900))
}
let x=Q(242800),eta=Q(324)
assert(Q(4341+2713+11974)*S+Q(98510)*x+3n*x*eta+eta*eta<4318248n*S*S/100000000n)
console.log('degree ten, mixed pairs, unions and residual budgets passed')
~~~
