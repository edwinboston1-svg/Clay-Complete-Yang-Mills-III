# The signed Wilson band at the first rung and after blocking

Paper proof for III/master against 998a52f77828. The arithmetic certificate
is included in §7. No new Lean theorem or build is asserted.

**Result for fundamental SU(2).** At each fixed coupling and level in
the following table the signed move tends to zero as the side tends to
infinity. At the prescribed auxiliary time the four signed responses
and the retained signed spectral integral tend to zero along even sides.

| Level $k$ of the fine row | Closed interval of $\beta$ | Input for coldness of that level |
|---|---|---|
| $0$ | $[0,32957/100000]$ | existing Lean first-rung theorem |
| $1$ | $[0,394/1000]$ | first blocked weight, §§3–5 |
| $k\ge2$ | $[0,1/2]$ | second blocked weight and invariance, §§3–6 |

Thus **all levels** are covered through $0.32957$. The larger numbers
are level-specific. The signed band at the [second two-loop rung](Aperanton/SecondRungOfSU2FromTheDoublyCentredLayerOnAnIntervalOfCouplings4D.lean#L106),
in $[0.48890,0.48892]$, still requires levels zero and one on this route.
The argument uses neither small compression leakage nor extrapolation of
the earlier decimated one-link estimate.

## 1. Signs, normalizations and the quantifiers of root 2878

Take the [fundamental character](Aperanton/LatticeGaugeModel4D.lean#L486)
$\chi(g)=\Re\operatorname{tr}(g)=2\cos\theta$, with no factor $1/2$.
The carrier representation is [definitionally the fundamental one](Aperanton/SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean#L225).
The [box sides](Aperanton/LatticeGaugeModel4D.lean#L506) are
$(qL,2L,2L,2L)$, with $q=1$ for half and $q=2$ for full.
The [partition function](Aperanton/LatticeGaugeModel4D.lean#L750)
uses product probability Haar. With the [level setting and potential](Aperanton/ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D.lean#L101)
$y_j,s_j$, put
$$
 A_j(L)=2\log Z_{j,1}(L)-\log Z_{j,2}(L),\qquad
 W_N=A_{k+1}(N)-A_k(2N).
$$
These are [levelDefect](Aperanton/ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D.lean#L160)
with the [positive side convention](Aperanton/LatticeGaugeModel4D.lean#L1126)
and [weightedMove_eq](Aperanton/WeightedMoveCurvatureOnEverySideAtTheEndOfTheWilsonHierarchy4D.lean#L94).
In particular [sub_weightedMove](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L106)
subtracts $W_N$ from the coarse defect to recover the fine defect.

[wilson_cold_levels_of_signedMoves](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L463)
takes a fixed $\beta\ge0$ and the premise
$$
 \forall k\in\mathbb N\quad\exists\ell<31/200\quad
 \forall M\in\mathbb N\quad\exists N\ge M,\quad N>0,\qquad W_N\ge-\ell .
 \tag{1}
$$
For [unboundedCold_of_signedMoves](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L475)
the outer binders are every real lower bound, then one nonnegative
$\beta$ above or equal to it, then (1). Even sides are cofinal. The
margin and sides in (1) may depend on $\beta,k$. A strict margin on a
cofinal subsequence suffices. The all-late-side convergence in the
table is stronger for those fixed parameters only.

The [grouped-return theorem](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L490)
has different binders. For each bounded coupling interval it first
produces a common finite level count. At each setting and required
level it asks for a strict allowance, cofinal sides, then a continuous
majorant per side whose integral obeys the allowance, then every
interior seam pair, then cofinally many common rounds for both pair
bounds. Here we use (1). There is no inference of a grouped majorant.

## 2. Which spectral masses can be compared

The rows are $(j,q,L)=(k+1,1,N),(k+1,2,N),(k,1,2N),(k,2,2N)$,
with coefficients $a=(2,-1,-2,1)$. For $(\tau,u)\in[0,1]^2$ each
uses its own normalized Gibbs law proportional to
$\exp(y_j\sum_P c_Ps_j(U_P))$ against product Haar. The
[temporal seam multipliers](Aperanton/CutSlabHeatBathCrossover4D.lean#L2291)
are $\tau,u$ at starting times $L-1,L/2-1\bmod L$ respectively,
and all other multipliers are one. Center the raw derivatives
$y_j\sum_{\rm cut}s_j$ and $y_j\sum_{\rm mid}s_j$ under that law
to obtain $F_i,G_i$. Write $K_i=P_eP_oP_e$ for even, odd, even
conditional averaging by time of origin. Each projection uses the
same law within its own row. Set
$$
 d=\lfloor(N/2-2)/2\rfloor,\qquad
 n=n_N=\lfloor(d+1)^2/(5\log N)\rfloor,\qquad
 B_N=\int_{[0,1]^2}\sum_i a_i\langle K_i^n F_i,G_i\rangle .
$$
Take even $N\ge6$ large enough that $n\ge1$. Let $E_i$ be the
spectral resolution of $I-K_i$ and
$$
 \mu_\pm(J)=\int_{[0,1]^2}\sum_i |a_i|
   \|E_i(J)(F_i\pm\operatorname{sgn}(a_i)G_i)/2\|^2 .
$$
Polarization gives $B_N=\int(1-t)^n d(\mu_+-\mu_-)$.
**Adverse minus retained**, $\mu_- -\mu_+$, therefore computes
$-B_N$ with this weight.

Write $x_j=|y_j|\operatorname{osc}(s_j)/2$, $H_i=q_i(2L_i)^3$ and
$X=32x_{k+1}+256x_k$. There are $3H_i$ faces on each seam.
The [variance budget and locality calculation](SignedSeamSpectrumAndTheCriticalWilsonWindow4D.md#L11)
give $\int\|F_i\|^2,\int\|G_i\|^2\le6H_i x_j$,
$(\mu_++\mu_-)([0,1])\le6XN^3$ and $|B_N-W_N|\le24X/N^2$.
In particular the raw-power tail above $b$ costs at most
$6XN^3(1-b)^n\le6XN^3e^{-nb}$. Since
$n=N^2/(80\log N)+O(N/\log N+1)$, $b=144\log^2N/N^2$
gives only $O_{\beta,k}(N^{6/5})$ from this estimate.
For $b=c\log^2 N/N^2$ this test pays a vanishing error for $c>240$.
At $b=c\log N/N^2$ its exponential factor tends to $e^{-c/80}$.
Changing the horizon to order $N^2$ would lose the earlier shrinking
comparison error. These statements concern the bound from the
total mass alone.

Instead keep $b=144\log^2N/N^2$, $m=\lfloor d/2\rfloor$, and the
[degree-$2m$ filter](SignedSeamSpectrumAndTheCriticalWilsonWindow4D.md#L480)
$$
 p(t)=\left[\frac{T_m((1+b-2t)/(1-b))}
                   {T_m((1+b)/(1-b))}\right]^2,\qquad
 D_N=\int_{[0,b]}p(t)\,d(\mu_- -\mu_+)(t).
$$
For large sides $0<b<1$. The locality moment identity gives
$\int_{[0,1]}p\,d(\mu_--\mu_+)=-W_N$ exactly, so
$$
 \left|D_N-\big(A_k(2N)-A_{k+1}(N)\big)\right|
 \le 24XN^3 e^{-4m\sqrt b}=O_{\beta,k}(N^{-3}). \tag{2}
$$
This direct comparison needs the $24X/N^2$ term only to return to
$B_N$. The unfiltered signed pairing and the band integral keep
all four signs before their errors are bounded.

For the original [ordered sweeps](SignedSeamSpectrumAndTheCriticalWilsonWindow4D.md#L100),
$T_i=P_{p_i}\cdots P_1$, $p_i=4L_iH_i$, let
$S_R=\int\sum_i a_i\langle F_i-T_i^R F_i,G_i\rangle$.
The endpoint bound is
$$
 |S_R-W_N|\le\sum_i6|a_i|H_i x_j(1-e^{-12x_jp_i})^{R/2}.
$$
After fixing a side, all sufficiently late **common** $R$ meet
any prescribed positive error for every seam pair in the underlying
contraction estimate. The displayed integrated constant uses the
integrated variance budget. There is no identification $R=n_N$.
If $D_N<31/200-\delta$ on cofinal even sides, choose the error in
(2) below $\delta/4$ there and take $\ell=31/200-\delta/2$ in (1).
The same implication starts from $-B_N$ using its $24X/N^2$ error.
The weakest signed condition here is $\liminf_{2\mid N,\ N\to\infty}D_N<31/200$.

## 3. The actual block and the positive transfer comparison

Let star denote [probability Haar convolution](Aperanton/BondMoveDecimation4D.lean#L294).
Normalize the weight on a *single* plaquette to integral one and call it
$w_j$. At the initial level
$w_0(g)=\exp(\beta\chi(g))/\int\exp(\beta\chi)$.
By [levelFun](Aperanton/ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D.lean#L118),
[convLog](Aperanton/FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D.lean#L963)
and [conv4](Aperanton/FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D.lean#L580),
$$
 w_{j+1}=\left(\frac{w_j^4}{\int w_j^4}\right)^{*4}. \tag{3}
$$
The inner fourth power is pointwise. The outer fourth power is
convolution. The scalar in (3) follows since convolution multiplies
integrals. Any removed plaquette scalar cancels between twice the
half log and the full log by face counts. On the seam square it adds
only a field-independent constant to the exponent and to each raw
derivative, leaving the laws and centered tests unchanged.

Use [spin characters](Aperanton/CharactersOfEverySpinOfSU2OnTheLatticeAndTheirOrthonormality4D.lean#L62)
$\chi_m=\sin((m+1)\theta)/\sin\theta$ of dimension $d_m=m+1$.
For central weights of mean one write
$$
 w=\sum_{m\ge0}d_m r_m(w)\chi_m,\qquad
 r_m(w)=\frac{1}{d_m}\int w\chi_m,\qquad r_0(w)=1 .
$$
The convention agrees with [spinLevel](Aperanton/CharactersOfEverySpinOfSU2OnTheLatticeAndTheirOrthonormality4D.lean#L152).
Convolution multiplies the $r_m$ by irreducible orthogonality.
The sine formula gives
$\chi_i\chi_j=\sum_{m=|i-j|,\,\mathrm{step}\,2}^{i+j}\chi_m$.
The initial coefficients are nonnegative by the exponential series
and this product rule. All subsequent weights retain this property
by (3). Absolute uniform convergence follows initially by evaluation
at the identity and $|\chi_m|\le d_m$, then by the product rule,
normalization and $0\le r_m\le1$. Write $w\preceq v$ if
$r_m(w)\le r_m(v)$ for every $m$.

The next comparison uses the real transfer on a spatial three-torus
of side $2L$. Let $s(X)>0$ denote the spatial plaquette density at
a spatial link configuration $X$ and let $\nu$ be its normalized
law. Integrate just the temporal links between adjacent slices,
using the normalized single-plaquette weight $w$, to obtain the
symmetric kernel
$$
 J_w(X,Y)=\int\prod_{e=(i,j)} w(X_e g_j Y_e^{-1}g_i^{-1})\prod_i dg_i.
$$
There is one positively oriented spatial link per site and direction.
On $L^2(\nu)$ this kernel is a positive trace-class operator $T$.
The unnormalized transfer is unitarily equivalent up to a scalar
by multiplication by the spatial square root. In particular, writing
$\lambda_0\ge\lambda_1\ge\cdots\ge0$ for eigenvalues of $T$,
$$
 A_j(L)=2\log\operatorname{Tr}T^L-\log\operatorname{Tr}T^{2L}.
 \tag{4}
$$
This follows directly by multiplying the kernels cyclically with
one spatial density per slice and cancelling the normalization.
The transfer here is distinct from the conditional sweep $K_i$.

**Why coefficient order is valid despite the gauge integral.**
For each fixed assignment of spins to spatial bonds, the product
of characters in the integral is the trace of the tensor product
of the corresponding representation matrices. After integrating
the gauge action, the kernel for this assignment is a Gram kernel.
Indeed in the space of tensor-product matrices with Hilbert–Schmidt
inner product, let $U(X)=\bigotimes_e \rho_{m_e}(X_e)$. Vertex gauge
changes act by left and right multiplication with unitary matrices.
Averaging them gives an orthogonal projection $\Pi$. The integrated
character product is $\langle\Pi U(Y),\Pi U(X)\rangle$ by cyclicity
and the substitution $g_i\mapsto g_i^{-1}$ if needed. Thus each
diagonal term is nonnegative. The all-zero assignment contributes
the constant kernel one. The sum of the trace norms on $L^2(\nu)$
is finite since each diagonal is bounded by the product of dimensions
and the weighted sum by $w(1)^{\#\mathrm{links}}$. Therefore
$$
 \lambda_0\ge1,\quad
 \operatorname{Tr}T=\int J_w(X,X)d\nu(X),\qquad
 w\preceq v\ \Longrightarrow\ J_w(X,X)\le J_v(X,X).
$$
The spatial law on the left stays the original one. No comparison
of two normalized spatial Gibbs densities is used.

**The threshold at side two.** Suppose for that slice
$\sup_X J_w(X,X)\le1.28$. Then
$\sum_{j>0}\lambda_j\le0.28$, hence
$\sum_{j>0}(\lambda_j/\lambda_0)^2\le0.28^2$.
By (4),
$$
 A(2)\le 2\log(1+0.28^2)<31/200 . \tag{5}
$$
For the strict inequality one may use
$\log(1+x)\le x-x^2/2+x^3/3$ at $x=49/625$.
This appeal to positivity counts excited states of the actual
transfer and cancels its common ground eigenvalue. It does not
order compressions or mixed spectral projections.

## 4. Uniform bound on the diagonal by eliminating the spherical variables

Write $v_t=\exp(t\chi)/Z(t)$,
$$
 \Phi_m(q)=\sum_{j\ge0}\frac{q^j}{j!(j+m+1)!},\qquad
 Z(t)=\Phi_0(t^2),\qquad t=235/1000 .
$$
The expression for $Z$ follows from the Haar density
$(2/\pi)\sin^2\theta\,d\theta$. In this section use side $2L=4$.
For any spatial background $X$, the numerator of $J_{v_t}(X,X)$
is an integral over 64 independent uniform unit quaternions $g_i$.
Its exponent is
$$
 2\sum_{i<j} g_i^\top M_{ij} g_j .
$$
Initially each occupied bond matrix is $t$ times an orthogonal
conjugation, or its transpose on reversing orientation.
The 192 spatial bonds are distinct. Write $M_{ji}=M_{ij}^\top$.
Keep symmetric nonnegative numbers $a_{ij}\ge\|M_{ij}\|_{\rm op}$,
initially $t$ on bonds and zero elsewhere.

Eliminate vertices in order $0,\ldots,63$, where the index is
$x+4y+16z$ on the periodic grid. For the next vertex $i$ let
$q_i\ge\sum_{j>i}a_{ij}^2$ and $h=\sum_{j>i}M_{ij}g_j$.
The integral over $g_i$ is $\Phi_0(|h|^2)$.
The function $\log\Phi_0(q)$ is concave on $q\ge0$.
Indeed its derivative
$$
 p(q)=\frac{\Phi_1(q)}{\Phi_0(q)}
$$
is the mean of $1/(j+2)$ under probabilities proportional to
$q^j/(j!(j+1)!)$. Differentiating at $q>0$ gives the covariance
with $j$, divided by $q$, nonpositive by pairing the indices.
Continuity covers zero. Its tangent at $q_i$ gives
$$
 \Phi_0(|h|^2)\le
 \Phi_0(q_i)\exp\left(2p(q_i)
 \sum_{i<j<k}g_j^\top M_{ij}^\top M_{ik}g_k\right)
$$
since $\sum_j |M_{ij}g_j|^2\le q_i$. The remaining interaction is
again bilinear. The new matrix for $j<k$ is exactly the old one
plus $p(q_i)M_{ij}^\top M_{ik}$ in this upper integral. Hence update
$$
 a_{jk}\ \leftarrow\ a_{jk}+p(q_i)a_{ij}a_{ik},\qquad i<j<k .
 \tag{6}
$$
Upper rounding is valid for these **norm bounds**. The cross
terms in the exponent can have either sign, so the matrices there
use the true derivative before their norms are bounded. Iteration gives
$$
 \sup_X J_{v_t}(X,X)
 \le \frac{\prod_i\Phi_0(q_i)}{\Phi_0(t^2)^{192}}
 \le1.278426560084045<1.28 . \tag{7}
$$
Section 7 gives the outward integer calculation. The denominator
is the single-link normalization once per spatial bond. Equations
(5)–(7) prove the side-two test for **any** reached weight with
nonnegative coefficients dominated by $v_t$.

## 5. First blocked weight and a comparison preserved by every further step

Set $N_m(a)=a^m\Phi_m(a^2)$ and $R_m(a)=N_m(a)/Z(a)$.
Then $r_m(v_a)=R_m(a)$. For example, expansion of
$\exp(a(e^{i\theta}+e^{-i\theta}))$ in Laurent modes gives the
integral against $\chi_m$ as the difference of coefficients at
$m,m+2$ by Haar orthogonality. Subtraction yields $(m+1)N_m(a)$.
This also checks the factor of two in the exponent.

For $a>0$ set $u_j(a)=I_{j+1}(2a)/I_j(2a)$, where
$I_j(2a)=\sum_{l\ge0}a^{2l+j}/(l!(l+j)!)$ is just notation for
the series. Thus $R_m(a)=\prod_{j=1}^m u_j(a)$.
Each $u_j$ increases with $a$. Indeed $I_j(2a)/a^j$ is proportional
to the integral of $e^{2az}(1-z^2)^{j-1/2}$ from $-1$ to $1$,
as one sees by expanding and taking ratios of successive even
moments by integration by parts. Half its logarithmic derivative
is the tilted mean of $z$, equal to $u_j$ by the series, and its
derivative as a mean is twice a variance. Also the series gives
$u_j=a/(j+1+a u_{j+1})$, whence
$$
 \frac{a}{j+1+a^2/(j+2)}\le u_j(a)\le\frac{a}{j+1}.
$$
Use continuity at zero. To compare a sequence proportional to
$R_m(a)^4$ against $R_m(b)$ at every $m\ge m_0$ it suffices to
check the initial inequality and
$$
 (a/(m_0+2))^4 < b/(m_0+2+b^2/(m_0+3)). \tag{8}
$$
The ratio of the left and right bounds decreases with $m_0$.

By (3), $r_m(w_1)=R_m(4\beta)^4$. For $0\le\beta\le0.394$
the worst endpoint is $4\beta=1.576$. At $m=1$ the upper and lower
bounds respectively are $0.116373699008590$ and $0.116433225083871$.
Test (8) holds at $a=1.576,b=t,m_0=1$. Consequently **$w_1\preceq v_t$**,
including the endpoint.

To see invariance, suppose $w\preceq v_t$. The product rule with
nonnegative coefficients bounds every unnormalized coefficient of
$w^4$ by that of $v_t^4$. Moreover $\int w^4\ge1$ by Jensen.
For $m\ge1$ this gives
$$
 r_m\left((w^4/\int w^4)^{*4}\right)
 \le U_m(t),\qquad U_m(a)=
       \left(\frac{N_m(4a)}{Z(a)^4}\right)^4 .
$$
The normalization of the **input** majorant is retained in $U_m$.
The output's constant coefficient is exactly one.
Now $U_1(t)\le0.098076413333110<R_1(t)$ and (8) holds at
$a=4t,b=t,m_0=1$. Thus the comparison persists at every later
level. This proves (5) for all positive levels through $0.394$.

## 6. The second blocked weight through one half

For the larger interval first compare $w_1$ with $v_y$, $y=0.4$.
At $4\beta=2$ the checks for $m=1,2$ are
$$
 \begin{aligned}
 R_1(2)^4&\le0.187511695151286<0.194871275759806\le R_1(y),\\
 R_2(2)^4&\le0.013673015767140<0.025643621200940\le R_2(y).
 \end{aligned}
$$
Use (8) at $a=2,b=y,m_0=2$. For $w_2$ this gives $r_m(w_2)\le U_m(y)$.
For $m\ge4$ we have $U_4(y)\le0.000013200741602
<0.000024954428432\le R_4(t)$ and (8) at $a=4y,b=t,m_0=4$.

For the three lower spins the denominator matters. Truncate $w_1$
after $m=5$ to obtain $P$. The uniform tail is at most $10^{-7}$,
since
$$
 \sum_{m\ge6}(m+1)^2 R_m(2)^4
 \le 49 R_6(2)^4/(1-1/100)<10^{-7}.
$$
Indeed the ratio is at most $(8/7)^2(2/8)^4<1/100$ there.
The sum including all lower spins is below two by direct substitution.
Thus $|w_1^4-P^4|\le32\cdot10^{-7}$. The error in each coefficient
divided by dimension is at most that amount. For the lower bound
on the constant coefficient no error need be deducted, since the
omitted character contributions to it are nonnegative.

On each **closed** interval $[i/1000,(i+1)/1000]$ for
$i=394,\ldots,499$ form the two degree-five polynomials $P_-,P_+$
from lower coefficient bounds at the left endpoint and upper bounds
at the right. If $[f]_m$ denotes the coefficient of $\chi_m$, use
$$
 r_m(w_2)\le
 \left(\frac{[P_+^4]_m/(m+1)+32\cdot10^{-7}}{[P_-^4]_0}\right)^4 .
$$
The maximum computed upper bounds occur in the last interval.
They are $0.091101936135119$, $0.001937154784138$ and
$0.000011071863750$, all strictly below $R_m(t)$ for $m=1,2,3$.
Together with §5 this proves $w_k\preceq v_t$ for all $k\ge2$
and $0\le\beta\le1/2$. There is no step from this statement to
$w_1\preceq v_t$ at $\beta=1/2$.

## 7. Reproduction and independent checks

The following standalone JavaScript uses integer arithmetic for every
decision. Run with Node. Decimal output is for display only.
The scale is $10^{15}$. For $0\le q\le4$ after term 20 the remaining
tail is below $1/100$ times that term by the ratios starting with
$4/(21\cdot22)$. Each division for an upper endpoint rounds up.
The two negative controls test the chosen certificate at $t=0.236$
and the first spin comparison at $\beta=0.395$ keeping $t=0.235$.
They concern this comparison only.

~~~js
'use strict'
const assert=require('node:assert/strict')
const S=10n**15n
const U=(x,y)=>(x+y-1n)/y
const v=x=>Number(x)/Number(S)
function phi(q,m=0){
 // Phi_m(q) = sum_j q^j / j!(m+j+1)!
 assert(0n<=q&&q<=4n*S)
 let den=1n
 for(let k=2;k<=m+1;k++)den*=BigInt(k)
 let l=S/den,r=U(S,den),L=l,H=r
 for(let j=1;j<=20;j++){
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
const B=(t,m)=>r(t,m).map((x,i)=>i?U(x**4n,S**3n):x**4n/S**3n)
const T=235n*S/1000n,Y=400n*S/1000n,X=1576n*S/1000n
const compare=(a,b)=>{assert(a<b);return [v(a),v(b)]}
const invariant=(t,m)=>U(coeff(t*4n,m)[1]**4n*S**13n,coeff(t,0)[0]**16n)
const step=(a,b,m)=>{
 let j=BigInt(m+2)
 assert(a**4n*(j*(j+1n)*S**2n+b**2n)<b*(j+1n)*j**4n*S**5n)
}
console.log("first",compare(B(X,1)[1],r(T,1)[0]));step(X,T,1)
console.log("stable",compare(invariant(T,1),r(T,1)[0]));step(4n*T,T,1)
console.log("larger",compare(B(2n*S,1)[1],r(Y,1)[0]),compare(B(2n*S,2)[1],r(Y,2)[0]));step(2n*S,Y,2)
console.log("tail",compare(invariant(Y,4),r(T,4)[0]));step(4n*Y,T,4)
let gen=(i,side)=>Array.from({length:6},(_,m)=>BigInt(m+1)*B(BigInt(4*i)*S/1000n,m)[side])
const sum=a=>a.reduce((s,x)=>s+x,0n)
assert(sum(gen(500,1).map((x,i)=>BigInt(i+1)*x))+S/10000000n<2n*S)
assert(49n*B(2n*S,6)[1]*10000000n*100n<99n*S)
const square=a=>{
 const y=Array(2*a.length-1).fill(0n)
 for(let i=0;i<a.length;i++)for(let j=0;j<a.length;j++)
   for(let m=Math.abs(i-j);m<=i+j;m+=2)y[m]+=a[i]*a[j]
 return y
}
let worst=[0n,0n,0n],at=[0,0,0]
for(let i=394;i<500;i++){
 let l=square(square(gen(i,0)))[0],h=square(square(gen(i+1,1)))
 for(let m=1;m<=3;m++){
   let a=U(h[m],BigInt(m+1))+32n*S**4n/10000000n
   let num=U(a**4n*S,l**4n)
   assert(num<r(T,m)[0])
   if(worst[m-1]<num){worst[m-1]=num;at[m-1]=i}
 }
}
console.log('second low',worst.map(v),at)
function test(t){
 let A=Array.from({length:64},()=>Array(64).fill(0n))
 for(let i=0;i<64;i++)for(let d of [1,4,16]){
   let j=i+d-(Math.floor(i/d)%4===3?4*d:0)
   A[i][j]=A[j][i]=t
 }
 let product=S,max=0n
 let states=[]
 for(let i=0;i<64;i++){
    let q=U(sum(A[i].slice(i+1).map(x=>x*x)),S)
    if(q>max)max=q
    let [lo,hi]=phi(q)
    product=U(product*hi,S)
    let p=U(phi(q,1)[1]*S,lo)
    for(let j=i+1;j<64;j++)for(let k=j+1;k<64;k++){
      A[j][k]+=U(p*A[i][j]*A[i][k],S*S)
      A[k][j]=A[j][k]
    }
    if(i%16===15)states.push([i,v(q),v(product)])
 }
 let den=phi(t*t/S)[0]
 let D=U(product*S**192n,den**192n)
 return {D,max:v(max),cost:v(D),states}
}
let u=test(T)
console.log('Schur',u)
assert(u.D<128n*S/100n)
assert(test(236n*S/1000n).D>128n*S/100n)
assert(B(1580n*S/1000n,1)[0]>r(T,1)[1])
console.log('negative controls passed')
~~~

A separate implementation used scale $10^{25}$, the continued
fraction $u_j=a/(j+1+a u_{j+1})$ starting with $0\le u_{41}\le1$,
and the same continued fraction divided by $a$ for $p(q)$ with
$a=\sqrt q$. For $\Phi_0(q)$ it used backward evaluation of the
nested series with the factor beyond order 35 enclosed in $[1,2]$.
The spatial graph was rebuilt by periodic coordinate distance one,
then the first row and column were removed at each elimination.
The resulting upper endpoint in (7) was
$12784265600813479543683740/10^{25}$.
For the low-spin check it multiplied four ordinary Laurent
polynomials $\chi_m(z)=z^m+z^{m-2}+\cdots+z^{-m}$ and subtracted
neighboring same-parity coefficients. Independent upper endpoints
rounded up to 14 decimals were $0.09110193613507$,
$0.00193715478414$, $0.00001107186375$.
These finite checks address the arithmetic. The analytic arguments
of §§2–6 are paper proofs.

As a normalization diagnostic I also evaluated (3) directly in
quaternion coordinates. For a central convolution at real coordinate
$z$, integrate $f(zs+\sqrt{1-z^2}\sqrt{1-s^2}\,u)g(s)$ against
$(2/\pi)\sqrt{1-s^2}\,ds$ and $du/2$ on $[-1,1]^2$. This follows
from the uniform two-sphere direction of the imaginary quaternion
part. I used 48 second-kind Chebyshev nodes in $s$, barycentric
interpolation for the first factor and 32 Gauss–Legendre nodes in
$u$. I squared by convolution twice, comparing division by the
integral before and after the two convolutions.

| $\beta$ | first spin of $w_1$ | first spin of $w_2$ |
|---:|---:|---:|
| 0 | 0 | 0 |
| 0.32957 | 0.075979752 | 0.006402213 |
| 0.394 | 0.116373699 | 0.025601703 |
| 0.48890 | 0.180063027 | 0.081712218 |
| 0.48892 | 0.180076474 | 0.081726352 |
| 0.5 | 0.187511695 | 0.089640151 |

The maximum disagreement of the two normalization orders at the
nodes was below $10^{-12}$ on these tests. At both steps the
fundamental coefficient agreed with the fourth power of the
pre-convolution normalized coefficient to within $10^{-13}$.
These floating-point checks are separate from the integer bounds.
The values at the second rung also illustrate why $k=1$ must
be handled separately from $k\ge2$.

## 8. Returning to the band and the remaining estimate

For $k\ge1$ in the interval table we have $A_k(2)<31/200$. In root 2878's
[one-box equivalence](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L142)
take its side $N=1$. By the signed identity its left-hand expression
is exactly $A_k(2)$. This finite comparison uses the uniform weights
only. It does not invoke a separated-seam formula at side one.
The reachability premise is the Wilson reachability used in
[the root's own descent](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L490).
It yields a positive side with defect at most $1/80$ at level $k$, the
[exact cold criterion](Aperanton/ColdGainOneTargetWeakCoupling4D.lean#L52).
For $k=0$ the same conclusion through $0.32957$ comes from the
[existing first-rung theorem](Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean#L1514)
and the identity at level zero. The first-rung source was present
on disk before it landed as [root 2882](Aperanton.lean#L2882) at
998a52f77828. Its recorded module build and import elaboration
both exited zero. The [probe](Probes/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D/Axioms_EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.out#L52)
uses only propext, Classical.choice and Quot.sound for that theorem.
These checks belong to the level-zero input alone.

For each such $(\beta,k)$ both $k$ and $k+1$ are covered.
[level_dies and level_dies_two_mul](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L118)
therefore give $A_k(2N)\to0$ and $A_{k+1}(N)\to0$. Equation (2)
gives $D_N\to0$. In particular $D_N<31/200-1/10$ and
$B_N>-31/200+1/10$ on sufficiently large even sides at each fixed
pair of parameters. This fixed margin is an explicit choice, not
an added binder. A side threshold independent of $\beta,k$ is
unnecessary here.

For a general fixed $\beta$, the [paid tail](Aperanton/WeightedMoveCurvatureOnEverySideAtTheEndOfTheWilsonHierarchy4D.lean#L234)
supplies a starting level for descending. Once the next level is
cold, its signed credit in (2) actually vanishes. At a surviving
level the remaining cofinal test can be written on the original
spatial transfer alone. For side $L=2N$ put
$$
 R_L=\sum_{i>0}(\lambda_i/\lambda_0)^L,\qquad
 P_L=\sum_{i>0}(\lambda_i/\lambda_0)^{2L}.
$$
By (2) and (4) the necessary and sufficient strict test at this
stage of descent is
$$
 \liminf_{2\mid N,\ N\to\infty}
 \frac{(1+R_{2N})^2}{1+P_{2N}} < \exp(31/200). \tag{9}
$$
The denominator retains the full-box credit. One finite even side
with strict defect below the bar suffices by the one-box theorem.
The diagonal certificate is sufficient, not necessary, for this
test. For example its first-spin majorization already fails at
$\beta=0.395$ for $w_1$. No sign inference about the true band follows
from that failure. The unrestricted estimate in (9) remains open.
