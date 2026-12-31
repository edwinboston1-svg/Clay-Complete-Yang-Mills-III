# Spin tails and separated cycles of the original Wilson law at the second rung

Paper calculation on III/master. This continues [equation (11)](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L747)
after [the level-one bound](AllSpinAssignmentsOfTheFirstBlockedWilsonLayerAtTheSecondRung4D.md#L1)
at afa0bdfbd3. Section 6 contains the integer checks. There is no new Lean declaration.

**Finite-lattice bounds.** Fix any $\beta\in I=[.48890,.48892]$.
Use level zero, spatial side four, half-period two and full period four.
Write $m_e$ for the symmetric power index on spatial bond $e$,
$n=\sum_e m_e$ and $K_M=\{\max_e m_e\le M,\ n\le110\}$.

* The trace of the transfer outside $K_6$ is less than $.000324$.
  The Hilbert–Schmidt cost outside $K_3$ is at most
  $.00028+.015263\|T\|_{\rm HS}$, and outside $K_4$ it is at most
  $.00028+.000231\|T\|_{\rm HS}$.
* In the eight winding parities the Euclidean norm of the conditional-mean
  variance sums for separated unions of simple cycles in the residual
  coordinates is less than $.14$. On omitting the standalone fundamental
  six- and eight-cycles it is less than $.102$. This covers **all spins
  and lengths** in that class, simultaneously for every cutoff.
* The finite test $m'_{K_6}+.2428\,s_{\rm bad}(K_6)\le .018179$
  suffices for (11) at every cutoff. Section 5 also gives two smaller
  finite tests directly for $A_0(2)$. The left sides of these tests
  still require estimates.

## 1. Exact normalization and class of assignments

Use probability Haar and $v_t=\exp(t\chi)/Z(t)$, with $\chi$ the
fundamental trace, $\chi_m$ the degree $m$ character and
$$
 \Phi_m(q)=\sum_{j\ge0}\frac{q^j}{j!(j+m+1)!},\quad
 Z(t)=\Phi_0(t^2),\qquad R_m(t)=t^m\Phi_m(t^2)/Z(t).
$$
The spatial probability $\pi$ on 192 positive links is proportional
to the product of $v_\beta$ on the 192 spatial faces of the periodic
$4^3$ grid. The transfer $T$ on $L^2(\pi)$ has kernel
$$
 J(X,Y)=\int\prod_{e=(i,j)}v_\beta(X_e g_jY_e^{-1}g_i^{-1})\prod_i dg_i .
$$
All cutoffs act only on the [positive Gram expansion](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L199)
of this kernel. The spatial law and its normalization are unchanged.
The weight per link in the character expansion is $(m+1)R_m(\beta)$.
The projected features $\Psi$ include their square-root weights.
Use real coordinates, or the equivalent real trace-string
[description](AllSpinAssignmentsOfTheFirstBlockedWilsonLayerAtTheSecondRung4D.md#L65).
The two continuous partition integrals have the same per-slice scalar,
which cancels in
$$
 A_0(2)=\log\frac{(\operatorname{Tr}T^2)^2}{\operatorname{Tr}T^4}.
$$

Remove the constant and the 240 fundamental four-cycles from the list
of features and call the rest residual. For a subset $K$ of assignments
let $h_K$ be the Hilbert–Schmidt norm of the centered covariance on
its residual coordinates. For one coordinate $i$ of this list put
$$
 c_i=\operatorname{Var}_\pi\big(\mathbb E_\pi[\Psi_i\mid
                \text{links outside the occupied bonds of }i]\big).
$$
Sum $c_i$ within each wrap parity $p\in(\mathbb Z/2)^3$, then take
the Euclidean norm over those eight sums. Each parity is the sum
modulo two of the link indices through the respective periodic cut.
Flipping the center on one cut preserves $\pi$ and multiplies the
feature by its sign on that cut. Unequal parities therefore have
zero covariance. All near sums below count **ordered** pairs sharing
a bond, using squared centered covariances. Thus, for example, a
covariance computed from unnormalized integrals carries the square
of the spatial normalizer in its denominator before squaring.

Call an assignment separated if its support is a vertex-disjoint
union of simple cycles with no plaquette containing bonds of two
different cycles. Invariance at a bivalent vertex forces equal
indices on its two bonds. Schur orthogonality therefore gives one
coordinate per such assignment, the product over cycles of
$R_m(\beta)^{n_i/2}\chi_m(H_i)$ for a cycle of length $n_i$ and
holonomy $H_i$. This follows also by integrating each bivalent vertex
in succession, canceling one dimension factor per edge. Given all
unoccupied links, the cycle laws factor, including their normalizers.
This does not assert independence under the full spatial law.

## 2. Tail in total degree and maximal link index

For the series ratios $u_j(t)=R_j(t)/R_{j-1}(t)$ use
[the monotonicity and ratio proof](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L296).
For $z=1.462$ and $B=.48892$ we have
$$
 z^m R_m(\beta)\le R_m(.75)\qquad(m\ge0).
$$
Check $m=1$ by the series. For $j\ge2$, the lower estimate for
$u_j(.75)$ is at least $.75(64/67)/(j+1)$, larger than
$z B/(j+1)$. Every diagonal summand of the Gram expansion is
nonnegative. Odd total degrees vanish by vertex parity on one side
of the bipartition. For any total cutoff $D$ the trace past it is
thus bounded by $z^{-2(\lfloor D/2\rfloor+1)} D_{.75}$, where
$D_t=\sup_X J_{v_t}(X,X)$. This comparison changes only the integrand
at the temporal links. The spatial measure used in taking the trace
is still $\pi$.

Here is a refinement of [spherical elimination](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L242).
In the numerator of $J_{v_t}(X,X)$ the exponent is
$2\sum_{i<j}g_i^\top M_{ij}g_j$ in unit quaternion coordinates.
Start with $a_{ij}=t$ on edges and zero elsewhere, bounding the
operator norms of $M_{ij}$. Eliminate vertices in order $x+4y+16z'$
from 0 to 63. At $i$ let $D_i$ be an upper rounding of
$\sum_{j>i}a_{ij}^2$, $H_i=\sum_{j>i}a_{ij}$, and take $q_i$ by
rounding $(1-\rho)D_i+\rho H_i^2$ upward, checking $q_i\ge D_i$.
For $p(q)=\Phi_1(q)/\Phi_0(q)$, the tangent to $\log\Phi_0$ at $q_i$
applied to $|\sum_{j>i}M_{ij}g_j|^2$ gives the scalar factor
$$
 \Phi_0(q_i)\exp[-p(q_i)(q_i-D_i)].
$$
Indeed $p$ is the mean of $1/(j+2)$ under the series weights for
$\Phi_0$, hence decreasing by differentiation. The diagonal terms
in the squared norm cost at most $D_i$. The off-diagonal terms add
$p(q_i) M_{ij}^\top M_{ik}$ to $M_{jk}$ for $i<j<k$. Use the exact
derivative there and round upward only in the norm bound
$a_{jk}\gets a_{jk}+p(q_i)a_{ij}a_{ik}$. Divide the product of scalar
factors by $Z(t)^{192}$. Retaining the negative intercept gives
$$
 D_{.49}<3079\quad(\rho=.32),\qquad
 z^{-112} D_{.75}<.00028\quad(\rho=.65).
$$
Coefficient monotonicity also bounds $\operatorname{Tr}T$ by $D_{.49}$.

A second argument controls a high index even when the other bonds
have arbitrary labels. Let $J_{e,m}$ keep index $m$ on one marked
bond and sum everything else. Conditional on the other 62 temporal
variables, removing this bond makes its two ends independent.
Each sees five neighbors, hence a translated spherical density $v_A$
with $0\le A\le5\beta$ by adding the five linear forms. The operator
norm of the mean of its degree $m$ matrix is $R_m(A)$ by centrality
and character integration. Inverting a variable takes the adjoint.
The trace of a product costs at most $m+1$ times its norm, so pointwise
$$
 |J_{e,m}(X,Y)|\le (m+1)^2 R_m(\beta)R_m(5\beta)^2 J_{e,0}(X,Y).
$$
The last kernel is nonnegative as an integral of the unmarked weights.
The positive Gram expansion gives $0\le T_{e,0}\le T$ in quadratic
form order. A union of forbidden assignments is dominated in that
order by the sum over marked bonds, even with multiple marks.
Trace and Hilbert–Schmidt norm are monotone on positive operators,
the latter by expanding the squared norm and using nonnegativity
of the trace of a product of two positive operators. Thus the high-link
part costs at most $\epsilon_M$ times the respective norm of $T$, with
$$
 \epsilon_M=192\sum_{m>M}(m+1)^2R_m(B)R_m(5B)^2 .
$$
Here the pointwise comparison is used first for the diagonal or
the squared integral at one mark. No pointwise order of a general
spin subseries is required. Beyond the term at 10 each successive
ratio is at most $(13/12)^2(B/12)(5B/12)^2<.01$. The certificate gives
$$
 \epsilon_3<.015263,\quad \epsilon_4<.000231,\quad
 3079\epsilon_6<.000044 .
$$
Together the two tails give the stated bounds. Double centering
compresses by the orthogonal complement of constants on both sides
and can only decrease these norms. For $K_6$ the conditional-mean
variance sums outside the cutoff also have total at most
$\eta=.000324$, by contraction of each conditional expectation and
the uncentered trace bound.

## 3. Conditional means of simple cycles

### Four links

For a fundamental square the conditional trace mean belongs to
$[.270,.636]$ for every exterior. This positive lower endpoint lets
us use a short interval for products of squares before taking variance.

Remove the face of the square. The four links under the resulting
conditional law are independent translates of $v_{A_i}$ with
$A_i\le M_*=3B$, because the other three staples at each link are
fixed. The holonomy density is a translate of the convolution, with
character coefficients $(j+1)\prod_i R_j(A_i)$. Restore the square
weight first at $B$. With $U_j$ the second-kind Chebyshev polynomial
and $z$ the scalar part of the translation, define the prefix sums
$$
 \begin{aligned}
 d_j&=(j+1) R_j(M_*)^4,\\
 Z_J&=\sum_{j=0}^J d_j R_j(B)U_j(z),\\
 F_J&=\sum_{j=0}^J d_j\left(\frac jB R_j(B)+2 R_{j+1}(B)\right)U_j(z).
 \end{aligned}
$$
Character orthogonality gives the mass and the trace integral in
these two rows. The second row of integrals follows by differentiating
the **unnormalized** exponential before dividing by $Z(B)$, using
$\Phi'_j=\Phi_{j+1}$. The ratio of the actual coefficients to $d_j$
decreases from one by the monotonicity of $u_j$. Thus the actual
truncation through seven is a convex combination of these prefix
pairs, with successive differences of the ratios as weights and
the final ratio as last weight.

For $0\le J\le7$ the certificate checks on $[-1,1]$
$$
 Z_J>1/2,\qquad .6359 Z_J-F_J>10^{-5},\qquad
 F_J-.2701 Z_J>10^{-5}.
$$
It uses the constant coefficient less the absolute sum of all other
coefficients for the first two tests. For the last test the lower
polynomial constructed from the stored approximations has positive
derivative for $J>0$ by the same coefficient test, so evaluate at
$-1$ and pay the uniform rounding error. At $J=0$ it is constant.
The density tail is bounded by
$81R_8(M_*)^4/(1-1/20)<10^{-7}$ since the ratio is at most
$M_*^4/((j+2)^2(j+1)^2)$ from $j\ge8$. The trace integral costs at
most twice this error. Finally change the restored tilt alone from
$B$ to $\beta$, holding the four exterior staples at their actual
values. The derivative of the normalized mean is a variance bounded
by four. The price $.00008$ plus the truncation error after division
is below $.0001$. This proves the asserted interval.

Write $r=.23527>R_1(B)$ and $b=.65143$. Each winding straight line
of length four has conditional trace mean bounded in absolute value
by $2b^4$, since its four links are mutually free. Thus the sums of
weighted squared conditional means are bounded pointwise by
$$
 \lambda=.238>192r^4(.636)^2,\qquad
 \nu=.00636>16r^4\,4b^8
$$
for all squares together and for the lines of each fixed axis respectively.

### Longer fundamental cycles

A set of $f$ edges with no two on the same face is free conditional
on its complement. Integrate those edges in the trace word first and
then condition on the exterior of the whole cycle. For a simple cycle
of length $n$ this bounds the weighted squared conditional mean
pointwise by $4r^n b^{2f}$, and **in expectation** by
$$
 4r^n b^{2f-2} B\cdot.6353 .
$$
For the second estimate use conditional Jensen and the
[one-singleton average](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L629).
Indeed if $H$ is its staple sum and $t=\beta|H|$, the squared level
is at most $tR_1(t)/2$. The expected sum of four face traces at that
link is $\mathbb E[2|H|R_1(t)]$ and each expected trace is bounded
by $.6353$. Only one such charge is spent. This is an estimate of
the raw second moment of the conditional mean, hence also of $c_i$.

The following sums are grouped by the **number** of odd winding
directions. The first row uses
[the separate runs calculation](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L669)
with two- and three-side runs allowed. Its $D_i(i)$ estimates also
bound the raw second moments. The second row is new.

| lengths | zero | one | two | three |
|---|---:|---:|---:|---:|
| 6 and 8 | .043423 | .026894 | .000539 | 0 |
| 10 through 64 | .023569 | .058663 | .050372 | .014667 |

Here and below the certificate keeps the unrounded upper integers of
the second row. For lengths 10, 12 and 14, enumerate cycles through
the positive first bond at the origin. For each cycle the maximum
free subset follows by including or omitting the last edge and,
if included, removing its conflicts. Use first appearance of the
other axes in positive order, multiplying back by four and then two
for the unused signed axes. Multiply by $192/n$ because each
unoriented simple cycle passing through a fixed bond has exactly one
traversal starting along its positive orientation. This gives
698112, 12226560 and 203258880 cycles respectively.

For even lengths 16 through 64, allow all walks starting in that same
direction, ending at the origin modulo four, with no last step opposite
the first and no contiguous return of length two, four or six. This
contains every simple cycle of those lengths. The integer recursion
builds a trie of forbidden first-return words of length at most six,
following suffix links for each new letter and deleting every state
with a forbidden suffix. The displacement modulo eight records the
three winding parities. The enlarged family only needs to dominate
the counts through that fixed bond. The factor $192/n$ is applied
to the bounds for the simple cycles. Use $f=\lceil n/4\rceil$ by
[the four-coloring](Aperanton/FourColouringOfTheLinksOfTheSliceAndMutuallyFreeLinks4D.lean#L11).
A simple cycle has at most 64 vertices.

The norm over eight parities of the second row is below $.0526$.
For this and the following products distribute the middle two columns
equally over three parities each by symmetry of the actual simple-cycle
bounds. In each row the same choice of integrated edges has a simultaneous
pointwise bound at most the averaged allowance divided by
$\alpha=.7319\le B\cdot.6353/b^2$. An allowance using no singleton
average already holds pointwise.

## 4. Unions, with parity and centering

Write $*$ for convolution on the eight wrap parities under addition
modulo two. Let $Q$ be the vector with entry $\lambda$ at zero, $\nu$
at each unit vector and zero elsewhere. Let $C_*$ be the vector of
the two longer-cycle rows together and $P=Q+C_*/\alpha$. A union
has at most 16 components. For $j$ fundamental components use
$$
 T_j=Q^{*j}/j!,\qquad M_j=\alpha(P^{*j}-Q^{*j})/j!.
$$
For unions of four-link components the pointwise bound gives $T_j$.
For unions with at least one longer component take the expectation
bound on one of them and the pointwise allowances on all others.
This gives $M_j$, using conditional factorization given all unoccupied
links. A component's conditional function depends only on links in
its incident plaquettes outside its support. It agrees with the
single-cycle function because these plaquettes miss every other
component. Repetitions and nonseparated choices have only been added
to the numerical sums after bounding the valid choices. The factorial
accounts for the distinct orderings of a separated union.

For unions entirely made of elementary squares the conditional trace
product lies in $[0,.636^j]$. Variance is at most a quarter of the
squared interval length, by testing at the midpoint. Thus in the
zero parity we may charge only $\lambda^j/(4j!)$ for the all-square
term of $T_j$. This replaces the corresponding term in the formal
upper sum before comparison with the actual variances. The fundamental
residual vector is bounded by
$$
 C_*+\sum_{j=2}^{16}
 \left(T_j+M_j-\frac{3\lambda^j}{4j!}\delta_0\right).
$$
Its norm is below $.1382$. Omitting the standalone six- and eight-cycles
from the first term gives a bound below $.1004$. The calculation removes
only their explicit allocation. All mixed products with these cycles
remain. The recursion computes $M_j=(M_{j-1}*P+T_{j-1}*C_*)/j$
with $M_0=0$, so no cancellation of two rounded large powers is needed.

For $m\ge2$ the same free class gives the pointwise allowance
$$
 (m+1)^2 R_m(B)^n (.334)^{2\lceil n/4\rceil}
$$
since $R_m(4B)\le R_2(4B)<.334$. Use $R_2(B)<.037603$, the counts
240, 2560, 39840 for lengths four, six, eight and the upper count
$192\cdot5^{n-1}/n$ thereafter. The sum for $m=2$ is below $.0005$.
The ratio for the next spin is at most $(16/9)(B/4)^4<.001$ at
every length. Thus the higher-spin sum is below $.000501$. Marking
one higher-spin component and relaxing all others to the pointwise
bounds costs at most
$$
 .000501\exp(\|P\|_1+.000501)<3\cdot.000501
$$
in the sum over all parities, even allowing equal labels on different
components. This establishes the two claimed bounds $.14$ and $.102$.

**Control on the failed comparison.** There are exactly 12576 unordered
pairs of elementary squares sharing no vertex and meeting no common
face through their edges. With just one free edge per square and the
pointwise trace maximum for the other factors, even the formal allowance
for these pairs alone exceeds
$$
 12576\cdot 16\cdot(.23525)^8(.65)^4>.336 .
$$
All are in parity zero. This exceeds $.04318248/.2428$. It refutes
the sufficiency of that uncentered numerical allowance. It gives no
lower bound on the actual variance. The denominator and the signed
covariance of the original law have been retained throughout.

## 5. Finite remaining tests with the full-period credit

Let $m'_K$ be the ordered near sum on residual coordinates in $K$,
omitting pairs with **both** entries standalone fundamental cycles
of lengths in $\{6,8\}$. All mixed orders remain. Let $s_{\rm bad}(K)$
be the norm over parities of the sums of $c_i$ on nonseparated
residual assignments in $K$. This includes branching and distinct
cycles with a common incident plaquette. For $K$ any subcollection
the established bounds give
$$
 h_K^2\le m'_K+.004552+h_K\big(.14+s_{\rm bad}(K)\big).             \tag{1}
$$
Indeed the [ordered 6,8 estimates](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L691)
supply $.004552$. For disjoint pairs replace the first feature by
its centered conditional mean as the second is exterior measurable.
The squared pairings of that row sum to at most $c_i$ times the
operator norm of the same-parity covariance block, by the norm of
the linear map from coefficients to linear combinations of features.
The eight squared operator norms sum to at most $h_K^2$. Apply
Cauchy–Schwarz over the sectors and §4.

For $K=K_6$, if
$$
 m'_K+.2428\,s_{\rm bad}(K)\le .018179,                            \tag{2}
$$
then (1) yields $h_K\le x=.2428$ by testing the quadratic at $x$.
The centered Gram kernels of $K$ and its complement have norms at
most $x,\eta$ on the residual coordinates. Their inner product is
exactly the sum of squared covariances across these sets. Both orders
and the tail with itself cost at most $2x\eta+\eta^2$. With the
standalone fundamental 6,8 allowance omitted as required in (11),
$s_2\le .102+s_{\rm bad}(K)+\eta$. Thus **if (2) holds** then
$$
 m'+x s_2\le .018179+.102 x+3x\eta+\eta^2<.04318248 .
$$
All terms being bounded are nonnegative after squaring, so the same
conclusion holds at every cutoff without changing the law.

Two smaller alternatives target the periodic ratio directly. Use
one row of the table and require $m'_K+x s_{\rm bad}(K)\le b_0$.

| $K$ | $x$ | $b_0$ | upper bound on $\epsilon_M$ |
|---|---:|---:|---:|
| $K_3$ | .224 | .014264 | .015263 |
| $K_4$ | .2417 | .020028 | .000231 |

Each row gives $h_K\le x$ by (1). For the full mean $v=\mathbb E\Psi$
and covariance $C$ set $a=\|v\|^2$, $d=a^2+2\langle v,Cv\rangle$.
Use [the four-cycle and mean estimates](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L235)
and [the full trace expansion](AllSpinAssignmentsOfTheFirstBlockedWilsonLayerAtTheSecondRung4D.md#L365).
They give
$$
 a\ge1.13,\qquad \operatorname{Tr}T^2=d+\|C\|_{\rm HS}^2,\qquad
 \operatorname{Tr}T^4\ge d^2+\operatorname{Tr}C^4.
$$
The four-cycle centered kernel has norm at most $.0782$ in
$L^2(\pi\otimes\pi)$. The full centered kernel has norm $\|C\|_{\rm HS}$
and is the sum of the four-cycle, residual low and high kernels.
Hence for $y=\|C\|_{\rm HS}/\sqrt d$,
$$
 y\le \frac{.0782+x+.00028}{1.13}+\epsilon_M\sqrt{1+y^2}.
$$
The left side minus the square-root term is strictly increasing, and
at $.2838$ it exceeds the constant on the right in both rows, using
$\sqrt{1+.2838^2}<1.04$. Consequently either test would give
$$
 A_0(2)\le 2\log(1+y^2)-\log(1+\operatorname{Tr}C^4/d^2)<31/200
$$
since $.2838^2<.08058<\exp(31/400)-1$ by three positive Taylor terms.

The finite tests retain the original normalized spatial integrals.
No integration or spin truncation turns them into an assumed bound
on the unknown terms. At each fixed $\beta\in I$,
[the one-box equivalence](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L142)
would take $N=1$, $A_1(1)-W_1=A_0(2)$. Independently the level-one
bound now supplies the cold-next-level premise for the
[cofinal alternative](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L183).
Here $W_N=A_1(N)-A_0(2N)$. At fixed coupling and level it suffices
to have some $\ell<31/200$ and arbitrarily large positive sides
with $W_N\ge-\ell$. For the [auxiliary seam form](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L1193)
one can restrict to cofinal even sides, retaining a fixed positive
margin, four separate laws with coefficients $2,-1,-2,1$, common
$n_N=\lfloor(\lfloor(N/2-2)/2\rfloor+1)^2/(5\log N)\rfloor$ and
the separate original-sweep endpoint estimate. No separated seam is
used at $N=1$. The estimates here establish neither the low-degree
overlap and nonseparated tests nor a level-zero cofinal margin.

## 6. Integer certificate

Run the following block with Node. Scaled bounds round outward at
$10^{30}$. For $\Phi_m$ at $q\le16$ the terms after order 48 have
successive ratio at most $16/(49\cdot50)$, so an extra hundredth
of the last upper term suffices. The exponential in the denominator
uses 50 positive terms after the constant with downward rounding.
The search through length 14 uses integer masks and exact small
counts. Long-walk counts and all final inequalities use BigInt.
Printed floating point numbers only display the bounds.

~~~js
'use strict'
const assert=require('node:assert/strict')
const S=10n**30n
const U=(x,y)=>(x+y-1n)/y
const v=x=>Number(x)/Number(S)
function phi(q,m=0){
 // Phi_m(q) = sum_j q^j / j!(m+j+1)!
 assert(0n<=q&&q<=16n*S)
 let den=1n
 for(let k=2;k<=m+1;k++)den*=BigInt(k)
 let l=S/den,r=U(S,den),L=l,H=r
 for(let j=1;j<=48;j++){
    let D=BigInt(j*(j+m+1))*S
    l=l*q/D;r=U(r*q,D);L+=l;H+=r
 }
 return [L,H+U(r,100n)]
}
function coeff(t,m){
 let q=t*t/S;assert.equal(t*t%S,0n)
 let [L,H]=phi(q,m)
 return [L*t**BigInt(m)/S**BigInt(m),U(H*t**BigInt(m),S**BigInt(m))]
}
function r(t,m){
 if(!m)return [S,S]
 let [a,b]=coeff(t,m),[c,d]=coeff(t,0)
 return [a*S/d,U(b*S,c)]
}
const hi=S*48892n/100000n
// Angular bound at inflated tangent, including the negative intercept.
function upper(t,rho){
 let V=64,a=Array.from({length:V},()=>Array(V).fill(0n))
 for(let i=0;i<V;i++)for(let d of [1,4,16]){
   let j=i+d-(Math.floor(i/d)%4===3?4*d:0)
   a[i][j]=a[j][i]=t
 }
 let pr=S
 for(let i=0;i<V;i++){
    let w=a[i].slice(i+1),H=w.reduce((u,v)=>u+v,0n)
    let D=U(w.reduce((u,v)=>u+v*v,0n),S)
    let q=U((100n-rho)*D*S+rho*H*H,100n*S)
    assert(q>=D)
    let [l,u]=phi(q),[c,d]=phi(q,1)
    let p=U(d*S,l),x=c*(q-D)/u
    let den=S,z=S
    for(let j=1n;j<=50n;j++){z=z*x/(S*j);den+=z}
    pr=U(pr*u,den)
    for(let h=i+1;h<V;h++)for(let j=h+1;j<V;j++)
      a[h][j]+=U(p*a[i][h]*a[i][j],S*S)
 }
 return U(pr*S**192n,phi(t*t/S)[0]**192n)
}
let D0=upper(49n*S/100n,32n),D1=upper(75n*S/100n,65n)
let Z=1462n*S/1000n
assert(r(75n*S/100n,1)[0]*S>Z*r(hi,1)[1])
assert(75n*S*S*64n>Z*hi*100n*67n)
let dt=U(D1*S**112n,Z**112n)
console.log('diag',v(D0),v(D1),v(dt))
let marker=m=>{
 let k=BigInt(m+1),d=r(5n*hi,m)[1]
 return U(k*k*r(hi,m)[1]*d*d,S*S)
}
let high=0n
for(let m=10;m>=4;m--){
 high+=marker(m)
 if(m===10)high+=U(high,99n)
 if(m===7)assert(U(D0*192n*high,S)*1000000n<44n*S)
 if(m===5)assert(192n*high*1000000n<231n*S)
 if(m===4)assert(192n*high*1000000n<15263n*S)
 console.log(m,'HS',v(192n*high),'trace',v(U(D0*192n*high,S)))
}

assert(dt*100000n<28n*S && D0<3079n*S)
// Four-sided conditional trace via the signed character prefixes
{
const M=3n*hi,abs=x=>x<0n?-x:x,sum=a=>a.reduce((s,x)=>s+x,0n)
const plus=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n))
const times=(a,x)=>a.map(y=>x*y)
const gap=a=>a[0]-sum(a.slice(1).map(abs))
let old=[],u=[1n],Z=[],F=[],ZE=0n,FE=0n
for(let m=0;m<=7;m++){
  let j=BigInt(m),l=r(M,m),k=r(hi,m),kk=r(hi,m+1)
  let a=(j+1n)*l[0]**4n/S**3n,A=U((j+1n)*l[1]**4n,S**3n)
  let z=a*k[0]/S,h=U(A*k[1],S)
  let f=a*(j*k[0]*S/hi+2n*kk[0])/S,H=U(A*(U(j*k[1]*S,hi)+2n*kk[1]),S)
  Z=plus(Z,times(u,z));F=plus(F,times(u,f))
  ZE+=(h-z)*sum(u.map(abs));FE+=(H-f)*sum(u.map(abs))
  let G=gap(plus(times(Z,6359n),times(F,-10000n)))-6359n*ZE-10000n*FE
  let A0=plus(times(Z,-2701n),times(F,10000n))
  let L=sum(A0.map((x,i)=>i%2?-x:x))-2701n*ZE-10000n*FE
  assert(m===0||gap(A0.slice(1).map((x,i)=>BigInt(i+1)*x))>0n)
  if(m===7)console.log(m,v(G),v(L))
  assert(gap(Z)-ZE>S/2n&&G>S/10n&&L>S/10n)
  ;[old,u]=[u,plus([0n,...times(u,2n)],times(old,-1n))]
}
assert(81n*r(M,8)[1]**4n*20n*10000000n<19n*S**4n)
assert(20n*M*M<81n*S*S)
}
const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const move=(v,a,L)=>{
 let q=L**(a>>1),d=(a&1)?-1:1,u=Math.floor(v/q)%L
 return v+(u===(d>0?L-1:0)?(1-L)*d:d)*q
}
const parity=z=>Number(z%8>=4)+Number((z>>3)%8>=4)+Number((z>>6)>=4)
const steps=arr(6,i=>i),dead=arr(512,z=>[z,z>>3,z>>6].some(x=>x%4!==0))
const costs=arr(4,()=>0n),t=23527n*S/100000n,b=65143n*S/100000n
function charge(n,f,d,through){
 let c=U(4n*hi*6353n*t**BigInt(n)*b**BigInt(2*f-2)*through*192n,
         10000n*BigInt(n)*S**BigInt(n+2*f-2))
 costs[d]+=c
}
const faces=[]
const near=arr(192,i=>new Uint8Array(192))
for(let v=0;v<64;v++)for(let a=0;a<3;a++)for(let b=a+1;b<3;b++){
 let p=[v*3+a,move(v,2*a,4)*3+b,move(v,2*b,4)*3+a,v*3+b]
 faces.push(p)
 for(let x of p)for(let y of p)near[x][y]=1
}
function simple(n){
 let visits=new Uint8Array(64),L=[0],conf=new Int32Array(n)
 visits[0]=visits[1]=1
 let count=arr(4,()=>arr(n+1,()=>0)),total=0
 function free(mask){
   if(!mask)return 0
   let i=31-Math.clz32(mask)
   let a=1+free(mask&~conf[i])
   return (mask&conf[i])===(1<<i)?a:Math.max(a,free(mask^(1<<i)))
 }
 let dist=arr(64,v=>[v,v>>2,v>>4].reduce((s,x)=>s+Math.min(x%4,4-x%4),0))
 function go(v,z,rank=0,scale=1){
  for(let a=0;a<6;a++){
   let rankNext=rank,mult=scale
   if((a>>1)>rank){ if(a!==2*(rank+1))continue; rankNext++;mult*=2*(2-rank) }
   let w=move(v,a,4),rem=n-L.length-1
   if(rem<dist[w]||(rem>0&&visits[w]))continue
   let y=move(z,a,8)
   L.push(3*(a%2?w:v)+(a>>1))
   if(!rem){
     for(let i=0;i<n;i++){
       let m=1<<i
       for(let j=0;j<i;j++)if(near[L[i]][L[j]])m|=1<<j
       conf[i]=m
     }
     count[parity(y)][free((1<<n)-1)]+=mult;total+=mult
   }else{visits[w]=1;go(w,y,rankNext,mult);visits[w]=0}
   L.pop()
  }
 }
 go(1,1)
 console.log('exact',n,total*192/n)
 assert.equal(total*192/n,n===10?698112:n===12?12226560:203258880)
 for(let d of [0,1,2,3])count[d].forEach((x,f)=>{if(x)charge(n,f,d,BigInt(x))})
}
simple(10);simple(12);simple(14)
console.log('short',costs.map(v))
// Long cycles. Reject all contiguous returns of lengths 2,4,6.
const start=()=>({to:[],end:false,back:null,id:0})
let base=start(),queue=[base]
function build(v,path,w){
 if(path&&v===0){w.end=true;return}
 if(path===6)return
 for(let a=0;a<6;a++){
    let d=move(v,a,4)
    if(path===5&&d!==0)continue
    if(path===4&&d!==0&&[d,d>>2,d>>4].reduce((s,x)=>s+Math.min(x%4,4-x%4),0)>1)continue
    let u=start();w.to[a]=u
    build(d,path+1,u)
 }
}
build(0,0,base)
for(let i=0;i<queue.length;i++){
 let v=queue[i]
 if(v.back&&v.back.end)v.end=true
 for(let a=0;a<6;a++){
   let fall=v.back?v.back.to[a]:base,w=v.to[a]
   if(w){w.back=fall;w.id=queue.length;queue.push(w)}
   else v.to[a]=fall
 }
}
let shift=arr(512,x=>steps.map(a=>move(x,a,8)))
let good=queue.filter(v=>!v.end)
good.forEach((v,i)=>v.id=i)
let keep=good.map(v=>steps.filter(a=>!v.to[a].end).map(a=>[v.to[a].id,a]))
let layer=good.map(()=>arr(512,()=>0n))
layer[base.to[0].id][1]=1n
console.log('states',good.length)
for(let n=2;n<=64;n++){
 let next=good.map(()=>arr(512,()=>0n)),cnt=[0n,0n,0n,0n]
 for(let i=0;i<good.length;i++)for(let x=0;x<512;x++){
   let c=layer[i][x]
   if(c)for(let [j,a] of keep[i]){
     let y=shift[x][a]
     next[j][y]+=c
     if(!dead[y]&&a!==1)cnt[parity(y)]+=c
   }
 }
 layer=next
 if(n>=16&&n%2===0){
   for(let d of [0,1,2,3])charge(n,Math.ceil(n/4),d,cnt[d])
 }
}
let sq=costs.map(x=>x*x)
console.log('through64',costs.map(v),Math.sqrt(v((sq[0]+sq[3]+(sq[1]+sq[2])/3n)/S)))
const unit=n=>BigInt(n)*S/1000000n,sum=a=>a.reduce((s,x)=>s+x,0n)
assert(3n*(sq[0]+sq[3])+sq[1]+sq[2]<3n*unit(52600)**2n)
assert(r(hi,1)[1]<t&&r(hi,2)[1]<unit(37603)&&r(4n*hi,2)[1]<unit(334000))
let L2=unit(37603),d2=unit(334000)
let second=U(240n*9n*L2**4n*d2**2n,S**5n)
for(let n=6;n<=64;n+=2){
 let f=Math.ceil(n/4)
 let closed=n===6?2560n*6n:n===8?39840n*8n:192n*5n**BigInt(n-1)
 second+=U(closed*9n*L2**BigInt(n)*d2**BigInt(2*f),
 BigInt(n)*S**BigInt(n+2*f-1))
}
assert(second*1000n<500n*S/1000n)
assert(16n*hi**4n*1000n<9n*4n**4n*S**4n)
const Q=[unit(238000),unit(6360),0n,0n],alpha=unit(731900)
assert(192n*t**4n*unit(636000)**2n<Q[0]*S**5n)
assert(16n*t**4n*4n*b**8n<Q[1]*S**11n)
assert(hi*6353n*S*S>=10000n*b*b*alpha)
let C=costs.map((x,j)=>U(x+[43423n,26894n,539n,0n][j]*S/1000000n,j===1||j===2?3n:1n))
let w=i=>i.toString(2).split('1').length-1
let fq=arr(8,i=>Q[w(i)]),fc=arr(8,i=>C[w(i)])
let prod=(a,b,j)=>arr(8,i=>U(sum(a.map((x,p)=>x*b[p^i])),S*BigInt(j)))
let plus=(a,b)=>a.map((x,p)=>x+b[p])
let term=arr(8,i=>i===0?S:0n),mixed=arr(8,()=>0n),total=fc.slice()
let fplus=plus(fq,fc.map(x=>U(x*S,alpha)))
let sqOnly=S
for(let j=1;j<=16;j++){
 mixed=plus(prod(mixed,fplus,j),prod(term,fc,j))
 term=prod(term,fq,j)
 sqOnly=sqOnly*Q[0]/(BigInt(j)*S)
 if(j>1){
   total=plus(total,plus(mixed,term))
   total[0]-=3n*sqOnly/4n
 }
}
console.log('all fundamental, separated',total.map(v))
assert(sum(total.map(y=>y*y))<unit(138200)**2n)
assert(sum(fplus)+unit(501)<7n*S/10n)
assert(138200n+3n*501n<140000n)
let excess=total.map((x,i)=>x-[43423n,8964n,179n,0n][w(i)]*S/1000000n)
console.log('outside six and eight',excess.map(v))
assert(sum(excess.map(y=>y*y))<unit(100400)**2n)
assert(100400n+3n*501n<102000n)

let pairs=0
const ends=c=>c.flatMap(x=>[Math.floor(x/3),move(Math.floor(x/3),2*(x%3),4)])
for(let i=0;i<faces.length;i++)for(let j=0;j<i;j++){
 let p=faces[i],q=faces[j]
 if(!ends(p).some(x=>ends(q).includes(x))&&!p.some(x=>q.some(y=>near[x][y])))pairs++
}
assert.equal(pairs,12576)
assert(12576n*16n*23525n**8n*65n**4n*1000n>336n*100000n**8n*100n**4n)
for(let [x,epsilon,room] of [[224000,15263,14264],[241700,231,20028]]){
 let X=unit(x)
 assert(X*X>=unit(room+4552)*S+X*unit(140000))
 assert((X+unit(78200+280))*S*S+unit(1130000)*unit(epsilon)*unit(1040000)
      <unit(1130000)*unit(283800)*S)
}
const X=unit(242800),eta=unit(324)
assert(X*X>unit(18179+4552)*S+X*unit(140000))
assert((18179n*1000n)*S*S/1000000000n+X*unit(102000)+3n*X*eta+eta*eta
     <4318248n*S*S/100000000n)
assert(283800n**2n<80580n*1000000n)
assert(80580n*6n*400n**3n<1000000n*(6n*31n*400n**2n+3n*31n**2n*400n+31n**3n))
assert(1000n*13n**2n*hi*(5n*hi)**2n<10n*12n**5n*S**3n)
assert(10000n*unit(283800)**2n<816n*S*S)
console.log('cutoffs, simple unions, pair count, budgets checked')
~~~
