# All spin assignments of the first blocked SU(2) layer at the second rung

Paper theorem for III/master. Input at d062ff4182, in particular
[the four-staple estimate and four-link covariance](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L279).
The new integer certificate is in §7. No new Lean declaration is claimed.

**Theorem.** For every $\beta\in[.48890,.48892]$ including both endpoints,
on the $4^3$ spatial slice with half-period two and full period four,
$$
 \boxed{ A_1(2)<.126<31/200 . }
$$
Here level one is the actual first hierarchical block. For every
spin cutoff the quantities in [equation (11)](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L717)
satisfy the stronger bound
$$
 m'+.2724s_2<.05968<.069369472 .
$$
In fact the first inequality still holds when the simple six- and
eight-cycles are included on the left along with all mixed orders.
There is no condition on the spin assignments at the cutoff.
The spatial law is always the full interacting one.

The proof counts a pair sharing $h$ distinct bonds by two marked
generating functions, one with one common bond and one with two.
The costs come from the **signed covariance**, including the exact
center selection rule. The trace of the full periodic box retains
its positive terms. Section 8 gives the root-2878 consequence and
the separate level-zero test.

## 1. Law and cutoffs

Use probability Haar on all links. Put $\chi=\Re\operatorname{tr}$ in
the fundamental representation, $v_t=\exp(t\chi)/\int\exp(t\chi)$,
$w=v_{4\beta}^{*4}$ with convolution power, and
$$
 r_m=\int w\chi_m/(m+1)=R_m(4\beta)^4,\quad c_m=(m+1)r_m,\quad
 R_m(t)=\int v_t\chi_m/(m+1).
$$
The character $\chi_m$ is that of the symmetric power of degree $m$.
See [the normalization and series](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L143).
On the 192 positive spatial bonds let $\pi$ have density proportional
to the product of $w$ on all spatial plaquettes. On $L^2(\pi)$ take
the transfer $T$ with kernel
$$
 J(X,Y)=\int\prod_{e=(i,j)}w(X_e g_jY_e^{-1}g_i^{-1})\prod_i dg_i .
$$
For each spin assignment $\alpha=(m_e)_e$ write $n=\sum_e m_e$ for
its total degree. A link cutoff $M$ keeps $m_e\le M$ at every link.
We also use a separate total-degree split at $N=100$. Neither $M$
nor $N$ here denotes the box parameter in root 2878. Every estimate
on sums of squared covariances applies also to any subcollection of
whole spin assignments.

Write $r=.1801$ and $b=.55$. The following inputs hold throughout
the interval by [the earlier interval certificate](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L765).

* $r_1<r$ and $c_2<.0373$.
* For every frozen exterior the operator norm of the mean fundamental
  matrix at one link under its four-staple conditional law is at most $b$.
* The 240 four-link terms have centered covariance Hilbert–Schmidt
  norm $l\le .0215$, and the squared mean feature norm $a$ of the
  full transfer is at least $1.026$.

## 2. The SU(2) vertex calculation, including repeated bonds

Orient every positive bond from its base to its tip.
For a fixed assignment replace each spin $m$ by $m$ labeled strands
of the defining representation, with the symmetric subspace projection
on the bond. The spatial character expansion is a sum of Gram kernels.
In one assignment the vertex Haar averages project the tensor product
of bond matrix entries onto its gauge invariants, as in
[the spin expansion](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L199).
At a vertex identify every dual copy with the defining space by the
unitary alternating tensor $\epsilon$ with $\epsilon_{12}=1$.
An odd number of strands gives zero. On $2j$ ends the Haar projection is
$$
 \frac1{(j+1)!}\sum_{\mathcal P}
 |\epsilon_{\mathcal P}\rangle\langle\epsilon_{\mathcal P}|,          \tag{1}
$$
where $\mathcal P$ ranges over unordered perfect matchings, with one
unnormalized alternating tensor on each pair.

For a direct check write a Haar matrix as a unit quaternion, linear
in four real coordinates. Its degree $2j$ spherical moment is the sum
of Gaussian pairings divided by $4\cdot6\cdots(2j+2)=2^j(j+1)!$.
This follows by separating the radius of a four-dimensional standard
Gaussian and differentiating its moment generating function.
Contracting two matrix entries over the four coordinate matrices
gives $2\epsilon_{ab}\epsilon_{cd}$ for row indices $a,b$ and column
indices $c,d$, by the matrix form
$\left(\begin{smallmatrix}z&w\\-\bar w&\bar z\end{smallmatrix}\right)$.
This gives (1), also for $j=0$. The dual identifications conjugate
the same projection by fixed unitaries.

Any pairing joining two ends of the **same bond at one vertex**
vanishes against the symmetric projection. Thus a repeated bond
of multiplicity $m\ge2$ has $j\ge m$ at each end. Keep only the
other matchings. For one collection of matchings, the corresponding
feature has squared scale
$$
 w_{\alpha,\mathcal P}=\prod_e c_{m_e}\prod_v\frac1{(j_v+1)!}.       \tag{2}
$$
Its unscaled value is the average over permutations of the strands
on each bond of a signed product of fundamental traces along closed
walks. To see this, embed each symmetric power matrix back into the
tensor power. The matrix is $X_e^{\otimes m_e}$ times the symmetrizer,
which commutes with it. Idempotence leaves **one** symmetrizer per
bond. Expand it as the average over $m_e!$ permutations. Each pairing
then connects the indices into closed strings. The identity
$\epsilon X^\top\epsilon^{-1}=X^{-1}$ gives the reversed traversals.
A choice of signs of the alternating forms can only change a string
by a fixed sign. No string reverses immediately, including at closure.
This derivation accounts for the two vertex ends without squaring
the permutation multiplicity.

For a fixed assignment these features and the projected matrix-entry
features give identical kernels. The sum of squared cross covariances
between two assignments is the $L^2(\pi\otimes\pi)$ inner product of
their two doubly centered kernels. The sum of conditional-mean
variances for one assignment is obtained by applying the exterior
conditional projection in both slots of its centered kernel and
integrating the diagonal. These quantities therefore agree in the
two representations. One can also use this fact at a finite cutoff
before taking any limits.

In the estimates below apply Jensen to the permutation averages
**after** taking the covariance or the centered conditional mean.
For cross covariances use separate permutation averages in the two
features, even when the two assignments coincide. Relabeling the ends
at one fixed end of each bond absorbs a fixed permutation into the
matching. This bijects the allowed matching lists. Thus in the
resulting sums of upper bounds one may use identity permutations
and all labeled matchings exactly once with the scale (2).

## 3. Paying for multiplicity and retaining signs

For one resulting diagram write $L$ for its number of closed strings,
$u=\sum_{e:m_e\ge2}m_e$, and $F$ for its signed product of traces.
Put
$$
 d_j=\frac{2^j}{(j+1)!},\qquad
 g_m=\frac{m! c_m}{(2r)^m}.
$$
Since $\sum_v j_v=n$, (2) becomes
$r^n\prod_v d_{j_v}\prod_e g_{m_e}/m_e!$.
We claim
$$
 \prod_v d_{j_v}\prod_e g_{m_e}\le b^{u/2}.                          \tag{3}
$$
Indeed $d_0=d_1=1$, $d_j\le(2/3)^{j/2}$ for $j\ge2$ by the
successive ratio $2/(j+2)$. The sum of $j_v$ over such vertices
is at least $u$, counting both ends of every repeated bond.
Also $g_0=1$, $g_1\le1$, $g_2\le 2(.0373)/(2r)^2<3b/2$ and,
for $m\ge2$,
$$
 \frac{g_{m+1}}{g_m}
 \le\frac{16}{2r(m+2)^3}<\sqrt{3b/2}.
$$
Here use the [series ratio](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L296)
$R_{m+1}(t)/R_m(t)\le t/(m+2)$ with $t=4\beta<2$.
Multiplication proves (3). In particular it is safe to leave every
multiply used bond unintegrated in the next argument.

Use the [four-coloring of the slice](Aperanton/FourColouringOfTheLinksOfTheSliceAndMutuallyFreeLinks4D.lean#L11).
For coordinates $(x,y,z)$ modulo two the three colors of the outgoing
links are $(y,z),(x+z,1+z),(1+y,1+x+y)$. Each face has four distinct
colors, so links of one color are independent conditional on all
others. Each selected singleton contributes a factor at most $b$ to
the bound on the product of traces, whether traversed forward or
backward. This follows by integrating its matrix in place and using
$|\operatorname{tr}U|\le2\|U\|_{\rm op}$ on each closed string.

For one diagram select a largest color class of its $n-u$ singleton
bonds. The absolute conditional mean given its support exterior is
at most $2^L b^{(n-u)/4}$ by the tower property. Its variance is at
most the square of this. Including (3), its contribution to the
conditional-mean sum is bounded by
$$
 \frac{4^L}{\prod_e m_e!}\ r^n b^{n/2}.                             \tag{4}
$$
The same bound without the $b^{n/2}$ controls the unconditioned
second moment with weight (2), just by the trace maximum.

For a second diagram use primes on its data and write $m$ for its
degree. Let $h$ be the number of **distinct bonds** common to the two
supports and $j=(n+m)/2$. The three wrap parities $p,p'$ are computed
with multiplicity. The laws are invariant under simultaneous sign
flips of the wrap bonds of any one axis. Consequently the covariance
vanishes unless $p=p'$, and the product of means vanishes unless both
parities are zero. When pairing the traces there are at least
$n+m-u-u'-2h$ bonds used exactly once in their combined word.
A largest free color class gives
$$
 |\operatorname{Cov}_\pi(F,F')|
 \le 2^{L+L'} b^{(n+m-u-u')/4}
       \big(b^{-h/2}+{\bf1}_{p=0}\big),\qquad p=p' .
$$
The inequality still holds if the singleton lower bound is negative.
Also Cauchy–Schwarz bounds this covariance by $2^{L+L'}$.
After squaring and using (3), the charge per ordered pair is bounded by
$$
 \frac{4^{L+L'}}{\prod_e m_e!m'_e!}\ r^{n+m}
 \min\left\{1,\ b^{j-h}(1+{\bf1}_{p=0} b^{h/2})^2\right\}.           \tag{5}
$$
Thus all shared visits of a given bond cost at most **one** loss
in the singleton count on each side. The estimate used zero
covariances between sectors before any magnitude bound.

## 4. Counting all diagrams, with one and two marks

Use the 384 directed edges of the spatial graph. For a twist
$t\in\{0,1\}^3$ let $B_t$ send a directed edge to any of its five
nonreversing successors, with entry the sign $(-1)^{t\cdot p(f)}$
of the successor $f$ at the wrap. Put one commuting variable $y_e$
on both orientations of each bond and $Y=\operatorname{diag}y$.
As a power series in $z$ use
$$
 Z_t(z,y)=\det(I-zB_tY)^{-2}
  =\exp\left(2\sum_{n\ge1}\frac{z^n}{n}\operatorname{Tr}(B_tY)^n\right).
                                                                    \tag{6}
$$
The equality follows from the logarithmic derivative at zero.
Each unoriented closed string of length $n$ has $2n$ rooted
orientations before dividing by symmetries. Its factor in the
exponent is four divided by the number of repetitions of its
primitive circuit, times its bond monomial and sign. Reversal cannot
be a rotation of a nonreversing circuit on this graph. An axis of
such a reflection would either reverse a fixed directed edge or pair
two consecutive reverse traversals. The exponential also divides by
factorials of equal strings.

Equivalently give distinct labels to the occurrences on each bond.
A multiset of strings with all those labels is exactly a collection
of matchings as above. After labels are fixed there is no nontrivial
repetition or permutation of equal labeled strings. Forgetting the
labels and dividing by $\prod_e m_e!$ gives the same symmetry weights
as (6). Hence the coefficient of each diagram is exactly
$4^L/\prod_e m_e!$ in the labeled sum. This counts disconnected
unions, intersections, repetitions and all orders of spins.
On the even torus all degrees are even. The constant term has zero
variance. The only nonzero degree below six besides it is four,
precisely the 240 fundamental walks already separated.

Take the eight signed averages $2^{-3}\sum_t(-1)^{p\cdot t}Z_t$
to recover the nonnegative counts of parity $p$. Write $D_p(n)$
for the coefficient of degree $n$ at $y=1$, and $D_{p,e}(n)$,
$D_{p,ef}(n)$ for the corresponding derivatives in one or two
distinct bonds there. The derivatives weight diagrams by $m_e$
and $m_em_f$ respectively.

For reproducibility set $G=zB_t(I-zB_t)^{-1}$ at $y=1$, and let
$E_e$ select both orientations of $e$. Differentiating (6) gives
$$
 \partial_e\log Z_t=2\operatorname{Tr}(E_e G),\qquad
 \partial_f\partial_e\log Z_t=2\operatorname{Tr}(E_e G E_f G).
$$
Add the product of the first logarithmic derivatives and multiply
by $Z_t$ for the second derivative of $Z_t$. Reversing a path from
$i$ to $j$ interchanges its missing initial sign and its final sign,
so $G_{ji}=\epsilon_i\epsilon_j G_{\bar i\bar j}$, where the bar
reverses the orientation. Closed counts are translation invariant
because a closed walk crosses any parallel section with the same
parity. Thus from the two rows at the first bond and one diagonal
entry for each other axis we obtain every mixed mark needed.

## 5. The overlapping and disjoint sums

For the moment take $6\le n,m\le N=100$. Let $g$ denote either the
zero parity alone or the group of the seven nonzero parities.
For each degree pair and group, let $V(h)$ be the minimum in (5).
To keep rational upper bounds the code rounds $\sqrt b$ upwards to
$.742$ in the odd half powers in the cross term of the expanded
square. With these upper values put
$$
 A=V(1),\qquad D=\max\left(0,\max_{2\le h\le\min(n,m)}
             \frac{V(h)-Ah}{\binom h2}\right).
$$
The near part of the charge is bounded by $Ah+D\binom h2$, including
at $h=0$ where the near part is zero. Replace these two overlap
counts by $\sum_e m_e m'_e$ and
$\sum_{e<f}m_em_fm'_em'_f$ respectively. Both replacements are upper
bounds even with repetitions. Fix one bond $e$ and use
$$
 \begin{aligned}
 M_1&=192\sum_{p\in g}D_{p,e}(n)D_{p,e}(m),\\
 M_2&=96\sum_{p\in g}\sum_{f\ne e}D_{p,ef}(n)D_{p,ef}(m).
 \end{aligned}
$$
Translations and axis permutations are transitive on the first
bond and preserve each **group** of parities. The product is taken
at the same individual parity before that sum. The factor 96
divides ordered marked bonds by two. The near sum in this degree
range, including all ordered pairs of six- and eight-cycles, is at most
$$
 m_{\le N}=\sum_{n,m,g} r^{n+m}(A M_1+D M_2)<.031 .                   \tag{7}
$$
For disjoint supports put $s_p=\sum_{n=6}^N D_p(n)r^n b^{n/2}$.
These bounds include the conditional-mean variances of **every**
assignment in the range by (4). Section 7 gives
$$
 \|s\|_2<.101 .                                                      \tag{8}
$$
In particular there is no open summability requirement for the
remaining unions or spins at this level.

Let $h_0$ denote the Hilbert–Schmidt norm of the centered covariance
matrix of the weighted features in this range. For disjoint pairs
replace the first coordinate by its conditional mean given the
exterior of its support. Holding that coordinate fixed as a row,
the sum of squared pairings against the second coordinates of the
same parity is at most its conditional-mean variance times the
operator norm of their centered covariance block. Indeed the map
from coefficient vectors to linear combinations of the centered
coordinates has squared norm equal to that operator norm.
The eight blocks are orthogonal and the sum of their squared operator
norms is at most $h_0^2$. Cauchy–Schwarz across the eight sectors
therefore gives
$$
 h_0^2\le .031+.101 h_0,\qquad h_0<.234                               \tag{9}
$$
since $.234^2-.101(.234)=.031122$. This argument works for every
subset of assignments up to degree $N$.

## 6. The infinite tail and the periodic denominator

For total degrees above $N$, bound the trace of the centered
covariance by its uncentered second moment. The last observation
after (4) bounds the latter by
$$
 \eta=Z_0(r,1)-\sum_{n=0}^N [z^n]Z_0(z,1)\ r^n<.00156 .               \tag{10}
$$
The series converges since $5r<1$. To check the exact value,
write $B_0=HT^\top-J$ here only, where the two incidence matrices
have rows selecting the head and tail of each directed edge, and
$J$ reverses directed edges. Use
$(I+zJ)^{-1}=(I-zJ)/(1-z^2)$ and move the rectangular factors
through the determinant. Since $T^\top H$ is the adjacency matrix
and $T^\top JH=6I$, the resulting determinant is
$$
 \det(I-zB_0)=(1-z^2)^{128}
 \prod_{\lambda_1,\lambda_2,\lambda_3\in(2,0,0,-2)}
 (1-z(\lambda_1+\lambda_2+\lambda_3)+5z^2).
$$
The four numbers with multiplicities are the Fourier eigenvalues
of the four-cycle. This also gives an independent check of the
untwisted count polynomial through every degree used.

The tail covariance Hilbert–Schmidt norm is at most $\eta$. In
$L^2(\pi\otimes\pi)$ the centered Gram kernels of the low and high
groups have norms at most $h_0,\eta$. Their inner product is the
sum of squared mixed covariances. It is at most $h_0\eta$, so
**both mixed orders**, with all overlaps allowed, cost at most
$2h_0\eta$. Thus for every link cutoff and in the limit,
$$
 \begin{aligned}
 h_{\rm rest}&<.234+.00156=.23556,\\
 m'&\le .031+2(.234)(.00156)+.00156^2<.03174,\\
 s_2&\le .101+.00156=.10256 .
 \end{aligned}
$$
For the last inequality use that orthogonal conditional projections
contract the centered second moment and the norm across parities
is bounded by their sum for the tail. This proves the stated
equation (11) bound. All estimates hold with the six- and eight-cycle
terms retained. Positivity and the trace tail justify exhaustion
without interchanging a coupling limit and a spin limit.

For clarity retain the [exact periodic trace calculation](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L444).
For the full feature vector of mean $v$ and covariance $C$ put
$a=\|v\|^2$, $w_*=\langle v,Cv\rangle$, $d=a^2+2w_*$.
The nonzero spectrum of $T$ is that of $vv^*+C$. Direct expansion gives
$$
 \begin{aligned}
 \operatorname{Tr}T^2&=d+\|C\|_{\rm HS}^2,\\
 \operatorname{Tr}T^4&=a^4+4a^2w_*+4a\langle v,C^2v\rangle+2w_*^2
       +4\langle v,C^3v\rangle+\operatorname{Tr}C^4\\
 &\ge d^2+\operatorname{Tr}C^4 .
 \end{aligned}
$$
Use $a\langle v,C^2v\rangle\ge w_*^2$. By the triangle inequality
on the centered Gram kernels, $\|C\|_{\rm HS}<.0215+.23556=.25706$.
Hence, with all scalar normalizations canceled in the periodic ratio,
$$
 A_1(2)=\log\frac{(\operatorname{Tr}T^2)^2}{\operatorname{Tr}T^4}
 \le\log\frac{(d+\|C\|_{\rm HS}^2)^2}{d^2+\operatorname{Tr}C^4}
 <2(.25706/1.026)^2<.126 .
$$

## 7. Reproducible integer certificate

Run this block with Node. The directed incidence recursion uses integer
counts, including signs, before division by eight for the parity
projection. The final upper estimates round positive quantities up
at scale $10^{220}$, with subtraction of a lower partial sum in
(10). Decimal output is for reading only. The checks at the end
enumerate rooted nonreversing paths independently for the single and
double marks at degrees four, six and eight, including disconnected
pairs of four-cycles. They also multiply the untwisted series by its
independently calculated denominator.

~~~js
const assert=require('node:assert/strict')
const N=100
const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const edges=arr(384,i=>{
 let e=i>>1,a=e%3,v=(e-a)/3,d=4**a,w=v+d,par=0
 if(Math.floor(v/d)%4===3){w-=4*d;par=1<<a}
 return (i&1)?[w,v,par]:[v,w,par]
})
const prev=edges.map(([u,v])=>edges.map(([x,y],i)=>y===u&&x!==v?i:-1).filter(i=>i>=0))
const sign=(p,h)=>((p&h).toString(2).split('1').length%2)?1n:-1n
function marks(t){
 let eps=edges.map(e=>sign(e[2],t))
 function row(i){
   let r=arr(384,k=>i===k?1n:0n),g=arr(384,k=>[0n])
   for(let n=1;n<=N;n++){
     r=prev.map(([a,b,c,d,e],j)=>eps[j]*(r[a]+r[b]+r[c]+r[d]+r[e]))
     r.forEach((x,j)=>g[j].push(x))
   }
   return g
 }
 let g=[row(0),row(1)],sing=[g[0][0],row(2)[2],row(4)[4]]
 let z=[1n]
 function con(a,b,n){
   let s=0n
   for(let j=0;j<=n;j++)s+=a[j]*b[n-j]
   return s
 }
 for(let n=1;n<=N;n++){
   let a=0n
   for(let j=1;j<=n;j++)a+=256n*z[n-j]*(sing[0][j]+sing[1][j]+sing[2][j])
   assert(a%BigInt(n)===0n);z.push(a/BigInt(n))
 }
 let data=[z,arr(N+1,n=>4n*con(z,sing[0],n))]
 for(let f=1;f<192;f++){
   let r=arr(N+1,n=>{
     let w=16n*con(sing[0],sing[f%3],n)
     for(let i=0;i<2;i++)for(let j=0;j<2;j++)w+=2n*eps[0]*eps[2*f]*con(g[i][2*f+j],g[1-i][2*f+1-j],n)
     return w
   })
   data.push(arr(N+1,n=>con(z,r,n)))
 }
 return data
}
const G=arr(8,marks)
const count=arr(8,p=>G[0].map((row,i)=>row.map((_,n)=>{
 let v=G.reduce((s,A,t)=>s+sign(p,t)*A[i][n],0n)
 assert(v>=0n&&v%8n===0n)
 return v/8n
})))

// Thresholds scaled by P. Keep all counts exact.
const P=10n**220n
const up=(n,d)=>(n+d-1n)/d
const v=n=>Number(n)/Number(P)
const r=P*1801n/10000n,b=P*55n/100n
function pow(a,n){return n===0?P:up(a**BigInt(n),P**BigInt(n-1))}
const R=arr(2*N+1,n=>pow(r,n)),B=arr(N+1,n=>pow(b,n))
let s=Array(8).fill(0n),near=0n,partial=0n
for(let n=6;n<=N;n+=2){
 for(let p=0;p<8;p++)s[p]+=up(count[p][0][n]*R[n]*B[n/2],P)
 for(let m=6;m<=n;m+=2){
   let j=(n+m)/2
   for(let g=0;g<2;g++){
     function value(h){
       let t=B[j-h]
       if(!g)t+=B[j]+2n*up(B[j-Math.ceil(h/2)]*(h%2?742n:1000n),1000n)
       return t>P?P:t
     }
     let a=value(1),d=0n
     for(let h=2;h<=m;h++){
       let c=value(h)-BigInt(h)*a
       if(c>0n){let u=up(2n*c,BigInt(h*(h-1)));if(u>d)d=u}
     }
     let one=0n,two=0n
     for(let p=g?1:0;p<(g?8:1);p++){
        let t=count[p]
        one+=192n*t[1][n]*t[1][m]
        for(let f=2;f<=192;f++)two+=96n*t[f][n]*t[f][m]
     }
     let charge=up((one*a+two*d)*R[n+m],P)
     near+=n===m?charge:2n*charge
     if(n<=12)partial+=n===m?charge:2n*charge
   }
 }
}
const sum=a=>a.reduce((x,y)=>x+y,0n)
const den=10000n,num=1801n
let det=(den*den-num*num)**128n
for(let i of [-2n,0n,0n,2n])for(let j of [-2n,0n,0n,2n])for(let k of [-2n,0n,0n,2n])
   det*=den*den-(i+j+k)*den*num+5n*num*num
let Z=up(P*den**768n,det*det)
let partialZ=sum(G[0][0].map((x,i)=>x*P*num**BigInt(i)/den**BigInt(i)))
let tail=Z-partialZ
console.log('N, Z, tail',N,v(Z),v(tail))
console.log('s',s.map(v),Math.sqrt(v(sum(s.map(u=>u*u))/P)))
console.log('near, through12',v(near),v(partial))
assert(near*1000n<31n*P)
assert(sum(s.map(u=>u*u))*1000000n<101n**2n*P*P)
assert(tail>0n&&tail*100000n<156n*P)
assert(10000n*sum(count.map(row=>row[0][4]))===9600000n)

// Independent small-degree enumeration by closed paths through fixed directed bond.
// Reversal and rerooting give factor four for a mark, including periodic repetitions.
let logMark=arr(8,()=>arr(193,()=>arr(9,()=>0n)))
const next=arr(384,i=>arr(384,j=>j).filter(j=>edges[i][1]===edges[j][0]&&j!==(i^1)))
let w=[0]
function visit(i,t){
 if(w.length>=4&&edges[i][1]===0&&i!==1){
   let a=logMark[t],n=w.length
   a[1][n]+=4n
   for(let j of w)if(j>1)a[1+(j>>1)][n]+=4n
 }
 if(w.length<8)for(let j of next[i]){
   w.push(j);visit(j,t^edges[j][2]);w.pop()
 }
}
visit(0,0)
for(let p=0;p<8;p++)for(let i=1;i<=192;i++)for(let n of [4,6,8]){
 let x=logMark[p][i][n]
 if(n===8){
   // Unconnected second four-link component, including the case with the marks split
   for(let q=0;q<8;q++){
     let face=q===0?768:q===1||q===2||q===4?64:0
     x+=BigInt(face)*logMark[p^q][i][4]
     if(i>1)x+=logMark[p^q][1][4]*BigInt(q===0?16:q===1<<((i-1)%3)?4:0)
   }
 }
 assert(x===count[p][i][n],p+' '+i+' '+n+' '+x+' '+count[p][i][n])
}
console.log('all low-degree mixed marks pass')
function poly(a,b){
 let out=arr(Math.min(N+1,a.length+b.length-1),()=>0n)
 a.forEach((x,i)=>b.forEach((y,j)=>{if(i+j<=N)out[i+j]+=x*y}))
 return out
}
let d=[1n]
for(let i=0;i<256;i++)d=poly(d,[1n,0n,-1n])
for(let i of [-2n,0n,0n,2n])for(let j of [-2n,0n,0n,2n])for(let k of [-2n,0n,0n,2n])
 for(let a=0;a<2;a++)d=poly(d,[1n,-i-j-k,5n])
assert.deepEqual(poly(d,G[0][0]),arr(N+1,i=>i?0n:1n))
console.log('whole scalar determinant matches')
~~~

The resulting outward upper bounds are $.030942943$ in (7),
$.100685$ in (8), and $.001556801$ in (10). Rounding these further
as displayed in the proof suffices.

## 8. Handoff to the signed comparison

Use [the level and seam conventions of root 2878](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L1164).
For fixed $\beta$ in the closed interval, Wilson reachability and
[the one-box equivalence](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L142)
at $k=1,N=1$ take $A_2(1)-W_1=A_1(2)<31/200$.
They give a level-one box of positive side with defect at most $1/80$.
No separated seam is used at side one. Level two is already covered
by [the second-block comparison](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L346).
Thus [level decay](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L118)
gives $W_N=A_2(N)-A_1(2N)\to0$. The four laws at levels two and one
keep coefficients $2,-1,-2,1$, the common time
$n_N=\lfloor(\lfloor(N/2-2)/2\rfloor+1)^2/(5\log N)\rfloor$ on
large even sides and the separate late original-sweep endpoint.
The prior $24X/N^2$ comparison gives $B_N\to0$ there, so a fixed
margin of $1/10$ above $-31/200$ holds eventually at each such
coupling. This uses the signed route. It gives no pointwise grouped
majorant for the distinct grouped-return statement.

In particular the cold-next-level input is now supplied on paper
for the [level-zero cofinal comparison](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L183).
The physical level-zero question is still separate. Its fundamental
coefficient exceeds $.23525$ throughout the interval, so the
unconditioned series at that coefficient in (10) is beyond its
radius $1/5$. Indeed the untwisted nonnegative walk matrix has
constant row sum five, and the determinant has a pole at $1/5$.
The coefficient bound and the four-staple factor in (3)–(5) must
be tested separately there. This is an obstruction to using that
infinite majorant unchanged, with no adverse inference about $A_0$.
