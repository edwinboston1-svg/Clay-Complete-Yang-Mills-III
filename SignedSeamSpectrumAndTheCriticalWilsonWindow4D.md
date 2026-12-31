# Four signed Wilson seam responses, boundary leakage and a larger SU(2) window

Paper proofs against III/master 2e9b5851c262. This note adds no Lean declarations.
Sections 1–3 treat all finite couplings. Section 4 isolates the signed
spectral mass still needed at large coupling. Sections 5–6 prove the
criterion for fundamental SU(2) through $\beta=19459/100000$ by a
one-link trace inequality and a 33-row integer calculation. The proof
uses the existing decimated comparison. It does not require small
boundary leakage.

## 1. Which quantities are compared

Fix $\beta\ge0$, a level $k$ and an even $N\ge 6$. Use these rows in order.

|row|level|$q$|$L$|$a_i$|$H_i/N^3$|
|---|---:|---:|---:|---:|---:|
|coarse half|$k+1$|1|$N$|2|8|
|coarse full|$k+1$|2|$N$|−1|16|
|fine half|$k$|1|$2N$|−2|64|
|fine full|$k$|2|$2N$|1|128|

In each row use the [level function and setting](Aperanton/ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D.lean#L99)
$s,y$ with $y=\beta$ at level zero and $y=1$ later. Write $x=|y|\operatorname{osc}(s)/2$,
$H=q(2L)^3$, $p=4LH$. The torus is $qL$ by $(2L)^3$. On
$\Omega=[0,1]^2$, each row has its own probability
$$
d\pi=Z^{-1}\exp\left(y\sum_P c_P s(U_P)\right)\prod_l dU_l .
$$
Each link has probability Haar reference measure. The [two multipliers](Aperanton/CutSlabHeatBathCrossover4D.lean#L2291)
are $\tau$ on temporal faces starting at $L-1\bmod L$ and $u$ on
those at $L/2-1\bmod L$. All others are one. Put
$$
 f=y\sum_{\rm cut}s(U_P),\quad g=y\sum_{\rm mid}s(U_P),
 \quad F=f-\pi f,\quad G=g-\pi g .
$$
There is no division by area, variance, partition function beyond the
probability normalization, or number of updates. All inner products
are real in the indicated $L^2(\pi)$ at the **same** seam pair.

The [seam derivatives](Aperanton/SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D.lean#L379)
and [signed move](Aperanton/WeightedMoveCurvatureOnEverySideAtTheEndOfTheWilsonHierarchy4D.lean#L94)
give, by integrating first in $u$ and then in $\tau$,
$$
 W_N=\mathrm{weightedMove}=A_{k+1}(N)-A_k(2N)
     =\int_\Omega\sum_i a_i\langle F_i,G_i\rangle\,d\tau\,du. \tag{1}
$$
Here $A_l(L)=2\log Z_{\rm half}-\log Z_{\rm full}$ at both multipliers one.
Each seam contains $3H$ faces. After subtracting a constant the raw
observable has absolute value at most $3Hx$. Integrating
$\partial_\tau\pi f=\operatorname{Var}_\pi f$ gives a bound $6Hx$
at every $u$. Interchange the seams for $g$. Thus
$$
 \int_\Omega\|F\|^2,\ \int_\Omega\|G\|^2,\
 \int_\Omega\|F\|\|G\|\ \le 6Hx. \tag{2}
$$

Group all links by time of origin, including temporal links. Let $P_e$
integrate even times conditional on the odd ones and $P_o$ the reverse.
A face occupies at most two adjacent times. Given the complementary
parity, the slices being integrated are conditionally independent.
Even time period ensures this also at the wrap. On this law
$$
 K=P_eP_oP_e=(P_oP_e)^*(P_oP_e),\qquad 0\le K\le I .
$$
Equality of norms for both projections forces a fixed function to be
measurable in each disjoint parity. The strictly positive bounded density
at fixed box gives equivalence to product measure, so such functions
are constant. Centered powers tend strongly to zero. There is no
identification of this Hilbert space with a different row's.

A layer need only integrate updated times in the incoming support.
It enlarges that support by at most one time step and preserves the
pairing with $G$ if those updated times avoid the middle. The two
time supports start at distance at least $h=L/2-1$. Adjacent equal
projections collapse, leaving $2j+1$ layers in $K^j$ for $j>0$.
Consequently for $d=\lfloor(N/2-2)/2\rfloor$ and every polynomial of
degree at most $d$,
$$
 \langle p_d(K)F,G\rangle=p_d(1)\langle F,G\rangle. \tag{3}
$$

Keep the [designated time](LocalBlockEquationForTheSignedWilsonReturns4D.md#L645)
$n=n_N=\lfloor(d+1)^2/(5\log N)\rfloor$ on sides large enough that $n\ge1$.
Define
$$
 B_N=\int_\Omega\sum_i a_i\langle K_i^n F_i,G_i\rangle,\qquad
 X=32x_C+256x_F .
$$
The subscripts on $x$ indicate the two levels.
For $0\le z\le1$, $z^n=\mathbb E\,T_{|S_{2n}|/2}(2z-1)$ with
$S_{2n}$ a sum of independent fair signs and $T_j(\cos v)=\cos(jv)$.
This is the scalar characteristic function identity. Truncating at
$|S_{2n}|\le 2d$ costs at most $2\exp(-(d+1)^2/n)$ in sup norm by
$\cosh v\le\exp(v^2/2)$ and the exponential moment bound at $v=(d+1)/n$.
Pay this error at $K$ and at 1. Equations (2)–(3) give
$$
 |B_N-W_N|\le E_N=24X/N^2. \tag{4}
$$

The original sweep is $T=P_p\cdots P_1$ in [list order](Aperanton/Dobrushin.lean#L631)
on functions, with single-link averages. Put
$S_R=\int_\Omega\sum_i a_i\langle F_i-T_i^R F_i,G_i\rangle$,
the original signed innovation sums by telescoping. Six incident faces
give each update density at least $e^{-12x}$ relative to Haar. A complete
sweep dominates $\kappa=e^{-12xp}$ times product Haar. Its conditional
output variance for any input is at least $\kappa$ times the product-Haar
variance, but a useful centered contraction follows instead by writing
$T=\kappa\nu+(1-\kappa)Q$ with $\nu$ the constant Haar kernel.
Then $\operatorname{Var}_\pi(Tv)=(1-\kappa)^2\operatorname{Var}_\pi(Qv)
\le(1-\kappa)\pi(v^2)$ by Jensen and stationarity. At $\kappa=1$
the centered sweep is zero. With $\rho_i=\sqrt{1-\kappa_i}$ this yields
$$
 |S_R-W_N|\le L_R=\sum_i6|a_i|H_i x_i\rho_i^R,\qquad
 |S_R-B_N|\le E_N+L_R . \tag{5}
$$
For each fixed side this tends to the indicated error budget with
**one** sufficiently late $R$ for all four rows and all seam pairs.
The norm bound before integration is uniform in the parameters.
$R$ may grow with the side and coupling. No substitution $R=n_N$ is made.

## 2. Boundary compression has a volume-independent leakage floor

Here $C$ is conditional expectation onto **all link origins** at times
$$
 \{L-1,0,L/2-1,L/2\}\pmod L
$$
in every sheet. It fixes both $F$ and $G$. This is an auxiliary
projection in one actual Gibbs law. It is not the operation of blocking
the plaquette weight, nor a map between the half and full laws.

**Claim.** For fundamental SU(2), every fixed $\beta>0$ and every
fixed finite level, there is $b_s>0$ independent of $q=1,2$, even
$L\ge6$, and **both** seam parameters such that
$$
 e=\|(I-C)KC\|_{L^2(\pi)\to L^2(\pi)}\ge b_s . \tag{6}
$$
This is the full-space norm, also valid on the mean-zero space.
The witness carries gauge indices. The claim does not give a lower
bound on the invariant sector or on the two derivative observables.

**Step 1. An unweakened face supplies a correlation.** Let
$v=ys-\int ys\,d{\rm Haar}$ and $\lambda=\log\int e^v\,d{\rm Haar}>0$.
Indeed the level-zero weight $w=e^{ys}$ is nonconstant for $\beta>0$.
The [next weight](Aperanton/FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D.lean#L963)
is the fourth convolution power of $w^4$. A real inversion-symmetric
nonconstant continuous kernel gives a self-adjoint convolution with
nonzero restriction to mean-zero functions. Otherwise its kernel is
constant in $L^2$, hence everywhere. Its fourth power is nonzero on
that subspace by self-adjointness. This preserves nonconstancy at
every finite level. Inversion symmetry holds for SU(2) class functions.
Strict Jensen gives the asserted sign of $\lambda$.

Use just the time-zero layer in one sheet. Its temporal links $J_z$
occur only in temporal faces starting at zero, all at full strength.
Fix all other links. For spatial bond $z\to z'$ let $X$ and $Y$ be
the spatial transports at times 0 and 1. Write $U=J_z^{-1}XJ_{z'}$.
The face action up to the subtracted constant is $v(UY^{-1})$ by
conjugacy and inversion. Denote the sum over the $3V$ bonds by $S$,
where $V=(2L)^3$. Consider the conditional log integral
$\psi(t)=\log\int\exp(tS)\prod_z dJ_z$.
Choose a perfect matching along one coordinate by pairing each even
coordinate with its successor. Condition under product Haar on the
values of $U$ on the matching. These are independent Haar variables.
Within each pair either endpoint still has Haar marginal and distinct
pairs are independent. Every unselected bond joins distinct pairs,
so its conditional mean action is zero. Jensen followed by integration
of the matching gives
$$
 \mathbb E_\pi[S\mid\text{other links}]=\psi'(1)
 \ge\psi(1)-\psi(0)\ge (V/2)\lambda .
$$
Thus at least one bond has $\pi v(UY^{-1})\ge\lambda/6$.
The choice may depend on the row and seam parameters.

**Step 2. A test vector outside the invariant sector.** For level zero
$v(UY^{-1})=2\beta\, U\cdot Y$ in the four real unit quaternion
coordinates. Some coordinate $h=U_j$ and $l=Y_j$ have
$\langle h,l\rangle\ge\lambda/(48\beta)$. For a general fixed level
approximate the continuous function $v(UY^{-1})$ uniformly to
$\lambda/12$ by a finite sum $\sum_r c_r h_r(U)l_r(Y)$ with factors
bounded by one. Such sums follow by continuous partitions of unity on
the two compact factors. Then some pair has absolute correlation
at least $\eta=\lambda/(12\sum_r|c_r|)>0$. Use
$\eta=\lambda/(48\beta)$ at level zero.

A gauge change at the endpoint $z$ at time 1 acts on only **one**
retained coordinate, $J_z$, by right translation. All spatial links
at time 1 and temporal links starting there lie outside the retained
set. The law is gauge invariant for every seam pair. Therefore $J_z$
has Haar conditional law in the boundary marginal given all its other
coordinates. In particular $U$ is Haar there. Also $Y$ is Haar by
the same local gauge symmetry. In the general-level approximation
use factors centered in $U$ **before** selecting the pair. Indeed
subtract the Haar integral in $U$ of the approximant. To keep the
stated $\lambda/12$ error start with accuracy $\lambda/24$,
subtract and absorb the factor at most two into each coefficient.
Thus $h$ is centered even conditionally on the rest of the boundary.
The level-zero coordinate already has this property.

$h$ uses only even links in the boundary and $l$ uses only odd links.
With $\|h\|,\|l\|\le1$,
$$
 \|P_e h\|\ge\eta,\qquad
 \|P_oP_e h\|\ge\langle h,P_oP_e h\rangle=\|P_e h\|^2,\qquad
 \langle Kh,h\rangle\ge\eta^4 .
$$
Let $P_J$ integrate just $J_z$ in the **full** Gibbs law. $Kh$ is
odd-measurable so $P_JKh=Kh$. Write $a=CKh$. By variance minimization
and the lower conditional density of $J_z$,
$$
 \begin{aligned}
 e^2 &\ge \|a-Kh\|^2\ge\|(I-P_J)a\|^2\\
     &\ge e^{-12x}\int\operatorname{Var}_{dJ_z}(a)\,d\pi
      \ \ge e^{-12x}|\langle a,h\rangle|^2 .
 \end{aligned}
$$
The last step uses the Haar conditional law in the boundary marginal
and Cauchy–Schwarz. The full conditional law in the previous step may
be strongly tilted. The two operations are distinct. Since $Ch=h$,
(6) follows with **$b_s=e^{-6x}\eta^4$**. This holds separately for
all four rows at their own settings, with the smaller of two positive
constants for fixed $(\beta,k)$. At $\beta=0$ every level weight is
constant, $K$ is the projection onto constants and $e=0$.

## 3. Exact returns and what the compressed trajectories can pay

Write $Q=I-C$, $A=CKC$ on the range of $C$, $B=QKC$, $D=QKQ$ on
the complement. Put $M_n=CK^nC$ on the boundary space. The block
recursion gives $M_0=I$, $M_1=A$ and
$$
 M_n=A M_{n-1}+\sum_{j=0}^{n-2}B^*D^jB M_{n-2-j}.
$$
The excursion kernels are positive. Products with past returns
need not be positive. In particular $M_2-A^2=B^*B$ while
$M_3-A^3=AB^*B+B^*BA+B^*DB$.

**Even equality at a single power is restrictive.** The odd-to-even
conditional map on the odd subspace is Hilbert–Schmidt. Its kernel
relative to the two marginals is the joint density divided by their
product, bounded at fixed finite box by strict positivity and compactness.
Consequently $K$ and $A$ are compact. If $M_n=A^n$ at any $n\ge2$,
take a unit eigenvector of $A$ including any vector in its kernel.
Strict convexity of $z^n$ on $[0,1]$ implies equality in the spectral
Jensen inequality only for a point mass. This vector must therefore
be an eigenvector of $K$ with the same eigenvalue. An orthonormal
eigenbasis gives $B=0$, contradicting (6). This applies in particular
to $n_N$ once it reaches two. It concerns equality as operators.
No exact identification between two different rows was used or obtained.

**The two physical observables leak within two steps.** There is a
stronger test on the invariant sector at fixed positive $\beta$.
For even $L$ with $L/2-1>3$, on almost every seam pair in each of
the four rows, both assertions hold,
$$
 \|BF\|^2+\|BAF\|^2>0,\qquad
 \|BG\|^2+\|BAG\|^2>0 . \tag{6a}
$$
The null sets may be combined over the four laws. There is no claim
of a uniform positive size of either left side.

**Transfer injectivity.** Write $w=e^{ys}$ at the undeformed level.
On one link, convolution by $w$ is positive and injective in Haar
$L^2$. At level zero its kernel on unit quaternions is
$\exp(2\beta X\cdot Y)$. Expand in powers of the inner product.
Every term is a nonnegative multiple of a squared tensor moment
in the quadratic form. Vanishing forces all polynomial moments to
vanish, hence the function vanishes by polynomial density.
For propagation to the next level put $c=\int w>0$. The kernel
$w(XY^{-1})-c$ is positive semidefinite. Indeed removal of the
constant eigenspace preserves positivity, and positivity on finite
point sets follows by approximating point masses by normalized Haar
restrictions to small balls, using continuity. Pointwise powers of
a positive semidefinite kernel are positive semidefinite by tensor
products of its Gram vectors on finite sets, hence also in the
integral quadratic form by approximation. In the fourth pointwise
power of $c+(w-c)$ the constant term and $4c^3(w-c)$ together
are strictly positive on every nonzero input. The other terms are
nonnegative. The fourth convolution power preserves positivity and
injectivity by self-adjointness. This proves the claim at every level.

For a spatial configuration $X$, let $v(X)>0$ be the square root of
its spatial plaquette density. Use the transfer from $X$ to $Y$ with
the temporal links integrated and $v$ at both ends. It is
$$
 \mathcal T=M_v\,\mathcal P\,\mathcal W\,M_v ,
$$
where $\mathcal W$ is the tensor product of one-link convolutions and
$\mathcal P$ is the orthogonal projection averaging the vertex gauge
group on the spatial slice. Indeed at fixed temporal links the next
slice undergoes an endpoint gauge change, after which each temporal
plaquette contributes one convolution kernel. Centrality and inversion
symmetry give commutation with the gauge action and symmetry. The
tensor product is positive and injective by the product eigenbasis
of the finitely many compact positive injective factors. Both $M_v$
and its inverse are bounded and preserve gauge invariants. Hence
$\mathcal T$ is positive, zero off the invariant space and injective
on it. It is Hilbert–Schmidt by continuity. Its rank is at least
two, since constants and a nonconstant spatial plaquette trace are
independent invariants. With a seam multiplier zero the transfer
is $|v\rangle\langle v|$. At intermediate multipliers its kernel
is strictly positive pointwise and separately gauge invariant in
each argument. No spectral positivity of those intermediate
transfers is required.

**Both periodicities have nonzero mixed response almost everywhere.**
Let $Z_{ab}$ denote the partition function at the indicated seam
endpoints in one row. The cyclic products give
$$
 Z_{11}=\operatorname{Tr}\mathcal T^{qL},\qquad
 Z_{01}=Z_{10}=\langle v,\mathcal T^{L-1}v\rangle^q,\qquad
 Z_{00}=\langle v,\mathcal T^{L/2-1}v\rangle^{2q}.
$$
These formulas follow by inserting one rank-one factor per missing
seam per sheet. Positivity gives
$\langle v,\mathcal T^{L-1}v\rangle
 \le\|\mathcal T\|^{L/2}\langle v,\mathcal T^{L/2-1}v\rangle$.
The trace strictly exceeds $\|\mathcal T\|^{qL}$ by rank.
Thus
$$
 \int_\Omega\langle F,G\rangle
 =\log\frac{Z_{11}Z_{00}}{Z_{01}Z_{10}}>0 .
$$
The covariance is real analytic in the two parameters by bounded
exponential integrals and strict positivity of the normalizer.
Choose one $u_0$ for which the function of $\tau$ is nonzero
somewhere. Outside the null zero set at $u_0$, the vertical analytic
functions have null zero sets too. Fubini proves the assertion.
This is a single-row integrated sign. It does not compare rows.

**A local invariant function cannot stay on its odd slices.**
Take either seam and let $I$ consist of the single odd time in its
two time slices in each sheet. Let $H$ be centered, gauge invariant,
and measurable on just these odd origins. It depends only on the
spatial links there. Gauge changes at the next times act by independent
right translations on the outgoing temporal links, with no other
retained coordinates affected. The same argument applies to any
invariant function with this support.

Suppose $KH$ is boundary measurable. It is odd-measurable and its
time support is within distance two of $I$ because $P_eH=H$.
The other seam is too far away. Intersecting the coordinate sets
leaves only $I$. Intersections of these function spaces agree with
coordinate intersections by product-measure equivalence and
iterated integration under product Haar. Hence $KH$ too is a
spatial function on $I$.

For any bounded spatial test $\phi$ at all the times $I-2,I+2$,
$$
 \langle KH-H,\phi\rangle=0 .
$$
Indeed the leftmost $P_e$ fixes the test, and $P_o$ on $H$ integrates
only times $I$ by conditional independence. This restricted update
fixes the test. Now integrate all temporal links in the original law.
Conditional on the spatial slices at $I-2,I+2$, the intervening
segments are independent bridges. For each central time the
conditional density of its spatial field $X$ is proportional to
$L_2(a,X)R_2(X,b)$, the product of its two two-step transfer kernels
from and to the neighboring specified spatial fields $a,b$. The
segments do not overlap across the sheets. One of the two kernels
is exactly $\mathcal T^2$, since the chosen seam is on one side
only and the other seam is more than two steps away. The choice
of unweakened side is the same in each sheet. The other kernel is
strictly positive pointwise and separately gauge invariant.

The tested conditional mean of $KH-H$ is zero. Clear the positive
denominator, fix almost any tuple of endpoints on the weakened
side, and vary the opposite endpoints. The result says that the
tensor product of the unweakened $\mathcal T^2$ annihilates
$KH-H$ multiplied by the positive kernels on the fixed side.
This is a spatially invariant input in each slice. The marginal of
all endpoints is equivalent to product Haar, so the integral identity
holds on the full required space. Injectivity forces $KH=H$, and
centering then gives $H=0$.

Finally take $Y=F$ or $G$. If $BY=0$, then $H=KY=AY$ is
boundary measurable, odd-measurable and invariant. Three layers
from the chosen seam cannot hit the opposite one, so $H$ has
precisely the support restriction just used. If also $BAY=0$,
then $KH$ is boundary measurable, whence $KY=0$. But the first
layer identity (3) and self-adjointness force
$\langle F,G\rangle=0$ in that case. This proves (6a).
It rules out a zero compressed leakage prefix of length two for
either actual input on those fibers, even on the invariant subspace.
It leaves open cancellations among the nonzero terms.

**An exact finite-time identity using only compressed inputs.** For
$f,g$ in the boundary subspace, the first telescope gives
$QK^m f=\sum_{k=0}^{m-1} QK^{m-1-k}B A^k f$.
Telescoping the boundary components and inserting this formula gives
$$
 \langle(M_n-A^n)f,g\rangle
 =\sum_{j+k\le n-2}
   \langle QK^{n-2-j-k}Q\,B A^k f,\ B A^j g\rangle. \tag{7}
$$
The indices are nonnegative. The kernel in (7) includes all intermediate
returns to the boundary. Replacing it by $D^{n-2-j-k}$ would discard
such returns. The alternative recursion for $QK^m f$ uses
$D^{m-1-k}B C K^k f$ instead, and requires the full orbit in that form.
Equation (7) validates the compressed-only correction, also for
different observables. Its two vector inputs can have either relative sign.

Put $b_{i,k}(H)=\|B_i A_i^k H\|$. With
$\widehat B_N=\int_\Omega\sum_i a_i\langle A_i^n F_i,G_i\rangle$,
the exact signed correction is the sum in (7) integrated with the four
original signs. Its absolute value is bounded by
$$
 R_N=\int_\Omega\sum_i |a_i|
        \sum_{j+k\le n_N-2} b_{i,k}(F_i)b_{i,j}(G_i). \tag{8}
$$
For example $\widehat B_N>-31/200+2\delta$ and $R_N\le\delta$ suffice
on the same cofinal sides. It is enough to measure the signed sum
itself if (8) is too expensive. No bound on $\widehat B_N$ follows
just from the telescope.

For either input $H$, $B^*B\le A-A^2$ since $K^2\le K$.
Consequently $\sum_{j\ge0} b_j(H)^2\le\|H\|^2/2$ by summing
$z^{2j+1}(1-z)$ on $[0,1]$, including the zero value at 1.
This gives at best the elementary budget $3(n_N-1)XN^3$ by
Cauchy–Schwarz and (2), far above constant slack. Using only the
operator norm instead gives
$$
 R_N\le {n_N\choose2}\sum_i |a_i|\int_\Omega
             e_i^2\|F_i\|\|G_i\| .
$$
A common upper bound $e_i\le e_*$ would cost
$6XN^3{n_N\choose2} e_*^2$. The resulting vanishing-error test needs
$e_*=o(\log N/N^{7/2})$ for fixed $X>0$. Equation (6) excludes this
test at every positive coupling. It excludes neither (8) nor a signed
cancellation in (7).

For $p(z)=\sum_m c_m z^m$ the corresponding norm budget is
$e^2\sum_m {m\choose 2}|c_m|$. Even the last monomial of the truncated
polynomial used in (4) is expensive. When $1\le d\le n/2$ its leading
coefficient is $4^d\binom{2n}{n+d}/4^n$, by the two extreme surviving
sign sums and the leading coefficient of $T_d(2z-1)$. It is at least
$$
 \frac{4^d}{2n+1}\exp(-2d(d+1)/n).
$$
Use the central binomial lower bound by averaging and multiply
$(n-j+1)/(n+j)$ for $1\le j\le d$, using
$\log(1-v)\ge-2v$ for $0\le v\le1/2$. The exponential in $d$ beats
the polynomial loss at $n_N$. The bounded spectral approximation in
(4) is on the original $K$, with no monomial compression step.

**Controls.** With $10K$ having rows $(1,0,1),(0,4,1),(1,1,5)$,
$C=\operatorname{diag}(1,1,0)$ and $f=(1,-4/5,0)$, the leading
principal minors of $10K$ are $1,4,15$ and those of $10(I-K)$
are $9,54,255$. Both matrices are positive definite. The square
difference on $f$ is $1/2500$ and the cubic difference is
$-17/25000$. For the distinct issue of a small initial leakage, use
$10K$ with rows $(4,1,0),(1,4,1),(0,1,4)$ and the same $C$.
Its spectrum lies in $[1/5,3/5]$ by the row bounds.
For the first basis vector $f$, $Bf=0$ but $BAf=1/100$ in the last
coordinate. The fourth-power difference on $f$ is $1/10000$ by (7).

## 4. Only a narrow signed spectral band remains

Let $E_i$ be the projection-valued measure of $I-K_i$ on $[0,1]$.
Define two positive measures and their signed difference by
$$
 \mu_\pm(J)=\int_\Omega\sum_i |a_i|
 \left\|E_i(J)\frac{F_i\pm\operatorname{sgn}(a_i)G_i}{2}\right\|^2,
 \qquad \sigma=\mu_+-\mu_- .
$$
This is a scalar integral of squared norms within their own spaces.
Measurability follows first for polynomial matrix elements by iterated
integration against normalized continuous densities, then for continuous
functions by approximation and spectral indicators by bounded monotone
limits. Polarization and (2)–(3) give
$$
 \mu_+([0,1])+\mu_-([0,1])\le6XN^3,\qquad
 B_N=\int(1-t)^{n_N}d\sigma(t),\qquad
 \int p(t)d\sigma(t)=p(0)W_N\quad(\deg p\le d).
 \tag{9}
$$
There is no atom at zero, since $F,G$ are centered and the only
fixed vectors are constants. The difference of the two positive
measures is essential.

**A positive polynomial filter with a controlled remainder.**
Take $m=\lfloor d/2\rfloor$, $b=(12\log N/N)^2<1$ for large sides and
$$
 p(t)=\left[\frac{T_m((1+b-2t)/(1-b))}
                     {T_m((1+b)/(1-b))}\right]^2 .
$$
It has degree $\le d$, $p(0)=1$ and $0\le p\le1$.
On $[b,1]$ the numerator before squaring is at most one in absolute
value. The denominator before squaring is
$\cosh(2m\operatorname{artanh}\sqrt b)\ge e^{2m\sqrt b}/2$.
Thus the actual four signed responses at the designated time obey
$$
 \left|B_N-\int_{[0,b]}p\,d(\mu_+-\mu_-)\right|
 \le E_N+24XN^3 e^{-4m\sqrt b}. \tag{10}
$$
The second error is $O_{\beta,k}(N^{-3})$, since $m=N/8+O(1)$.
No large-coupling seam region is discarded. On cofinal even sides
at fixed $(\beta,k)$ the precise outstanding test is therefore
$$
 \liminf_{N\to\infty,\ 2\mid N}
    \left(\int_{[0,b]}p\,d\mu_- -\int_{[0,b]}p\,d\mu_+\right)<31/200 .
 \tag{11}
$$
This is necessary and sufficient for fixed positive slack on a cofinal
subsequence. It only concerns the edge band of width
$144\log^2 N/N^2$. A positive lower contribution from $\mu_+$
may pay for a large $\mu_-$.

**An alternative sufficient bound with the critical power.** Put
$D_N(t)=\sigma([0,t])$. For every nonnegative polynomial density
$w$ of degree $\le d-1$ on $[0,1]$, Fubini and (9) applied to
$\int_t^1 w(s)\,ds$ give $W_N=\int_0^1 w(t)D_N(t)\,dt$ exactly.
Take $r=\lfloor(d-1)/3\rfloor+1$ and normalize
$w_0(t)=(\sin(r\theta)/(r\sin\theta))^6$, $\theta=\arcsin\sqrt t$,
with continuous endpoint values. It has degree $3(r-1)$ by the
second-kind Chebyshev identity and parity. Its integral is at least
$(5/6)^6/(4r^2)$ by restricting to $t\le1/(4r^2)$, where
$r\theta\le1$. Also $w_0\le\min(1,(r^2t)^{-3})$. Splitting at
$r^{-2}$ gives, for the normalized density,
$$
 \int_0^1 w(t)t^{3/2}\,dt
 \le4(6/5)^6(2/5+2)r^{-3}<29r^{-3}.
$$
In particular a signed bound $D_N(t)\ge-a-cN^3t^{3/2}$ with
$a,c\ge0$ and $a+29\cdot12^3c<31/200$ on common cofinal sides
suffices, since $r/N\to1/12$. The coefficient matters at equality
of powers. No such unrestricted bound is assumed below.

**Spin control for the sign.** Use an Ising ring with bond Boltzmann
weight $\exp(J xy)$ and probability counting measure, $x,y=\pm1$.
The two transfer eigenvalues are $\cosh J$ and $\sinh J$.
Use the same two seam multipliers and duplicate each seam for the
double ring. With $r=\tanh J$ its defect is
$2\log(1+r^L)-\log(1+r^{2L})$. Setting either seam to zero cuts
the ring, so the same integral of twice the single response less
the double response gives this defect. Alternating conditional
projections, (3), and the scalar approximation in (4) apply verbatim
with $q$ bonds per seam. Take $r_C=0$, $r_F=2^{-1/(2N)}$.
Then $W_N=-\log(9/5)$, hence $B_N\to-\log(9/5)$ since the
couplings are $O(\log N)$ and the approximation cost is
$O(N^{-5}\log N)$. Taking $r_C=2^{-1/N}$ and $r_F=0$ reverses
the sign. Using both nonzero choices gives zero. These are controls
on deductions from projection structure alone. The settings depend
on $N$ and the two weights are not linked by Wilson blocking.

**A finite test with genuine boundary conditionals at the common time.**
Take the same four geometries for the spin rings, $N=32$, $d=7$,
$n_N=3$, $r=7/8$, $\tau=u=1$. Use the sum of the $q$ cut bonds
and sum of the $q$ middle bonds as the two inputs, centered,
omitting their common factor $J=\operatorname{artanh}r$.
With the actual conditional projection $C$ on all seam endpoints,
write $\Delta_i=\langle(K^3-A^3)F,G\rangle/J^2$ when $F,G$ include
the factors $J$. Exact rational interval checks in row order give

|row|strict lower bound for $10^8\Delta_i$|strict upper bound|
|---|---:|---:|
|coarse half|35114|35115|
|coarse full|−45094|−45093|
|fine half|490|491|
|fine full|−643|−642|

Here is a way to reproduce all four checks without enumerating spin
configurations. Keep coefficients of $x_i x_j$ modulo constants.
Use cyclic indexing on the ring of length $R=qL$.

1. In an updated parity replace each updated spin by
   $r(x_{i-1}+x_{i+1})/(1+r^2)$, multiply for distinct updated
   sites by conditional independence, and drop squares. Apply
   even, odd, even in that order.
2. For $C$, the arcs of length $h=L/2-1$ between seam bonds
   partition the sites including the endpoints. Write
   $b(s)=r^s(1-r^{2(h-s)})/(1-r^{2h})$.
   A site at offset $s$ has conditional mean
   $b(s)x_{\rm left}+b(h-s)x_{\rm right}$. For sites in distinct
   arcs multiply their conditional means. For a pair in one arc
   at distance $l$ retain only $b(h-l)x_{\rm left}x_{\rm right}$.
   These follow from the two eigenvalues of the bond kernel, or by
   dividing $r^l+r^{h-l}x_{\rm left}x_{\rm right}$ by
   $1+r^h x_{\rm left}x_{\rm right}$ for the same-arc product.
3. Apply step 1 three times on the first branch. On the second
   branch apply step 2 after each of the three step 1 applications.
   Subtract and pair each resulting term $x_i x_j$, $i<j$, against
   each middle bond at $k$. Put $H(l)=(r^l+r^{R-l})/(1+r^R)$.
   The centered pairing is
   $H(j-i+1-2\mathbf1_{i\le k<j})-H(j-i)H(1)$ by cancellation
   of shared bonds. This follows also by conditioning independent
   bond signs of mean $r$ on their total product being one.
   Clearing positive denominators gives the strict integers above.

The checks also interchange the two inputs. At the first power
the projection changes no boundary pairing. The uncompressed
pairing remains its initial value through power three. A nonzero
coefficient on a pair outside the boundary in step 1 witnesses
nonzero initial leakage for each input by full support. The signs
change with the number of sheets. Either sign of the four-row
correction is possible by taking one level at $r=0$ and the other
at $7/8$. By continuity these strict signs persist in a neighborhood
inside the square. This calculation concerns conditional spin dynamics,
not the integrated correction on the linked SU(2) weights.

**A gauge check on the leakage argument.** On the four-site cyclic
strip over the two-element group take independent uniform reference
signs $X_j,J_j,Y_j$ with density proportional to
$\prod_j \exp(t U_jY_j)$, $U_j=J_j X_j J_{j+1}$ and
$t=\log(3)/2$. There are 4096 configurations. The even block and
the retained boundary are $(X,J)$, the odd block is $Y$.
Here $r=\tanh t=1/2$, $P_e U_0=rY_0$ and $P_oY_0=rU_0$.
Consequently $KU_0=r^3Y_0$ and $\|(I-C)KU_0\|^2=r^6(1-r^2)=3/256$.
This also follows by summing each configuration with weight 3 for
each satisfied face and 1 for each unsatisfied face. It checks the
distinction between Haar in the boundary marginal and the full
single-link conditional used in (6).

**The binders.** In [root 2878](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L464)
the scalar premise at a given $\beta\ge0$ is, for each $k$, some
$\ell<31/200$ with $W_N\ge-\ell$ at arbitrarily large positive
integer sides. Even sides suffice. If $B_N>-31/200+\delta$ there
with $\delta>0$ fixed before choosing those sides, take
$E_N\le\delta/4$ and then $L_R\le\delta/4$ in (5). One may use
$\ell=31/200-\delta/2$. The constants and subsequence may depend
on $\beta,k$. For unbounded coldness the order is every lower bound
on $\beta$, then one nonnegative $\beta$ above it, then all $k$.
The [separate grouped hypothesis](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L489)
chooses a finite level count for each bounded coupling interval,
then for each setting and required level a strict allowance, cofinal
sides, a continuous majorant per side with that mean allowance, then
every interior seam pair and cofinally many common rounds for the
two pair bounds. Equations (4)–(11) use the scalar route. They do
not produce that nonnegative majorant.

## 5. A sharp one-link estimate in the relevant SU(2) ball

Here is a direct estimate for the interacting input
[TiltKR](Aperanton/CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D.lean#L85).
It will let us prove the signed estimate on a longer coupling interval
without any comparison between compressed and uncompressed powers.

**Weighted trace inequality.** In the Euclidean unit ball of dimension
four write coordinates $(z,y)\in\mathbb R\times\mathbb R^3$.
For $0\le a\le6/5$ and smooth $u$ on the closed ball,
with ordinary area and volume measures,
$$
 \min_c\int_{S^3}e^{2az}(u-c)^2\,dS
       \le\int_{B^4}e^{2az}|\nabla u|^2\,dV . \tag{12}
$$

First subtract the spherical average in the $y$ variable at each
$(z,|y|)$. The axial average and the remaining function $w$ are
orthogonal for the boundary integral and the energy, by averaging
over rotations of $y$. For fixed $z$, let $R=\sqrt{1-z^2}$ and
$r=|y|$. At each $r$, $w$ has mean zero on $S^2$. The angular
Dirichlet integral dominates twice its square integral. Indeed the
restrictions of homogeneous harmonic polynomials of degree $l$
have eigenvalues $l(l+1)$ for the negative spherical Laplacian by
polar coordinates. They span a dense subspace of square integrable
functions by polynomial density and the harmonic decomposition of
polynomials. The latter follows degree by degree by subtracting
$|y|^2$ times a polynomial of degree two less to cancel the Laplacian,
using $\Delta(|y|^{2j}H_l)=2j(2l+2j+1)|y|^{2j-2}H_l$ for harmonic
$H_l$ in three dimensions. Expansion of the smooth function and its
Laplacian, then integration by parts, proves the angular bound.

Drop the nonnegative $z$ derivative energy of $w$. After angular
integration the radial calculation is
$$
 \int_0^R(r^2w_r^2+2w^2)\,dr
 =\int_0^R r^2(w_r-w/r)^2\,dr+R w(R)^2 .
$$
The last coefficient is exactly that of $dS=R\,d\omega\,dz$.
Multiply by $e^{2az}$ and integrate. This proves the transverse part
with equality, for example, on a transverse linear coordinate.

Now let $u$ denote the axial part and put $v=e^{az}(u-c)$.
The right side of (12) minus its boundary expression at $c$ is
$$
 \int_{B^4}(|\nabla v|^2+a^2 v^2)
 -\int_{S^3}(1+az)v^2, \tag{13}
$$
by integrating $-a\partial_z(v^2)$. Divide all integrals by $|S^3|$.
On the boundary write $v=\sum_{l\ge0} c_l U_l(z)$ with
$U_l(\cos\theta)=\sin((l+1)\theta)/\sin\theta$.
These are orthonormal under $(2/\pi)\sqrt{1-z^2}\,dz$ by the
sine identity and $2zU_l=U_{l-1}+U_{l+1}$, $U_{-1}=0$.

For a polynomial boundary value the harmonic extension is
$V=\sum_l c_l s^l U_l(z/s)$ with $s$ the full radial coordinate.
Harmonicity follows by differentiating the sine formula to get
$(1-z^2)U_l''-3zU_l'+l(l+2)U_l=0$ on the unit sphere.
The normalized energy is $\sum l c_l^2$ by integration by parts.
The normalized ball square integral is $\sum c_l^2/(2l+4)$
by radial integration. For $q=v-V$ the boundary value vanishes,
the gradient cross term vanishes, and $\int|\nabla q|^2\ge4\int q^2$
by integrating the divergence of the position vector times $q^2$
and applying Cauchy–Schwarz. Completing the square gives
$$
 \int(|\nabla v|^2+a^2v^2)\ge
 \int|\nabla V|^2+\frac{a^2}{1+a^2/4}\int V^2 .
$$
The resulting estimates for (13) pass to smooth axial $v$ by
$C^1$ polynomial approximation followed by rotational averaging.
For instance extend smoothly to a containing cube and use tensor
Bernstein polynomials. Their first derivatives are Bernstein averages
of first difference quotients, which converge uniformly by uniform
continuity of the first derivatives and concentration of the binomial
averages. It suffices to pass the finite lower bounds below involving
only $c_0,c_1$ after absorbing the higher terms.

Retain only $l=1$ in the last ball term. A lower bound for (13)
in the normalized convention is
$$
 \sum_{l\ge0}(l-1)c_l^2-a\sum_{l\ge0} c_l c_{l+1}
       +\frac{a^2}{6(1+a^2/4)}c_1^2 .
$$
Choose $c$ so $c_0=-ac_1/2$. This is possible since the coefficient
of the subtracted constant in $c_0+ac_1/2$ is the mean of
$e^{az}(1+az)$, positive by pairing $z$ and $-z$.
The first two terms involving $c_0$ give $a^2 c_1^2/4$.
The remaining absorptions follow by squares,
$$
 \begin{aligned}
 a|c_1c_2|&\le(5/14)a^2 c_1^2+(7/10)c_2^2,\\
 a|c_2c_3|&\le(3/10)c_2^2+(6/5)c_3^2,\\
 a|c_lc_{l+1}|&\le(3/5)(c_l^2+c_{l+1}^2)\quad(l\ge3).
 \end{aligned}
$$
The residual coefficient of $a^2c_1^2$ is at least
$1/4+25/204-5/14>0$, that of $c_2^2$ is zero and that of
$c_3^2$ is at least $1/5$. Higher coefficients are positive.
Equivalently before imposing the condition on $c_0$ retain the extra
term $-(c_0+ac_1/2)^2$, which also justifies the approximation step.
This proves (12).

**Normalized Lipschitz variance.** Extend any unit chordal Lipschitz
test from the sphere by the infimum of its values plus Euclidean
distance. Smooth by convolution with nonnegative unit-mass mollifiers.
The Lipschitz constant remains at most one and the boundary values
converge uniformly. The spherical mean of $e^{2asz}$ increases with
the radius $s$ by pairing opposite points to obtain a hyperbolic
cosine. Hence the ratio of the weighted volume to the weighted area
is at most $\int_0^1s^3ds=1/4$. Applying (12) gives
$$
 \operatorname{Var}_{e^{2az}dS/\int e^{2az}dS}\phi\le1/4 . \tag{14}
$$

**Matrix and factor check.** In [quaternion shape](Aperanton/Su2SharpEquipartition4D.lean#L93)
the columns are $(z,w)$ and $(-\bar w,\bar z)$. Unit quaternions
are $S^3$, with Haar equal to spherical probability since left
multiplication is orthogonal. The [first-column norm and pairing](Aperanton/Su2OneLinkSharpRow4D.lean#L2813)
are $\sqrt{\mathrm{qn}(B)}=|(z_B,w_B)|$ and
$\mathrm{pr}(B,g)=2\Re(z_B z_g-\bar w_B w_g)$.
The [distance](Aperanton/KantorovichDobrushinAndS3Hessian4D.lean#L748)
is exactly the real four-dimensional chord. Thus after an orthogonal
change of coordinates the tilt is $2az$, $a=\sqrt{\mathrm{qn}(B)}$.
Along the segment from $B$ to $B'$ in the radius $6/5$ ball the
derivative of the normalized mean of $\phi$ is its covariance with
$\mathrm{pr}(B'-B,g)$. This linear function has chordal Lipschitz
constant $2\sqrt{\mathrm{qn}(B'-B)}$. Cauchy–Schwarz and (14),
then integration of the derivative, give the exact
[dual bound](Aperanton/KantorovichDobrushinAndS3Hessian4D.lean#L73)
$$
 |\pi_B\phi-\pi_{B'}\phi|\le
 2(1/4)\sqrt{\mathrm{qn}(B'-B)} .
$$
This proves **TiltKR $(1/4,6/5)$ on paper**. The constant is sharp
on any positive-radius ball about zero. A unit coordinate at zero
has variance $1/4$ by symmetry, so the directional derivative of
its mean under the matching tilt is $1/2$.

## 6. A concrete interval of signed seam control

Use the [decimated interdependence matrix](Aperanton/KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D.lean#L74)
with one-link constant $k_{\rm KR}=1/4$ and $\gamma=2k_{\rm KR}t=t/2$.
Its off-diagonal entries are
$\gamma^2/(1-6\gamma^2)$ times the integer incidence count below.
This is the comparison on the true **decimated** weight used to
control the periodic partition ratio. It does not assume a
contraction of the tilted parity updates.

**Reproducible weight certificate.** The [site word](Aperanton/PerfectDecimation.lean#L97)
has bits $a,b,c,d$ in order of increasing significance. The cover
direction is 0 if $b=c=d$, otherwise 1 if $d=a$ and $c\ne a$,
otherwise 2 if $b=a$ and $d\ne a$, otherwise 3.
In one-based signed directions the [forest](Aperanton/ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D.lean#L63)
has parent entries
$(3,2,-2,0,1,-2,3,-4,-2,4,3,-4,-1,3,-2,-3)$.
A positive entry freezes the outgoing link, a negative entry the
incoming one, and zero freezes none. The following integer array has
one row per word and four columns in zero-based direction order.
Zeros are exactly the 16 covered and 15 frozen classes. Divide the
positive entries by 10000 for the free-link weight. Give frozen
kept links weight one outside the restricted sums.

~~~
  word     0     1     2     3
     0     0     0     0 11621
     1     0     0 10000 11298
     2 11033 11581 10681     0
     3 11454 10920     0     0
     4     0     0 11278 11335
     5 11100 10330 10084     0
     6 10799     0     0 11621
     7 11252     0     0 11298
     8 11252 10681     0 11039
     9 10799     0 10330     0
    10 11454     0     0     0
    11 11033     0     0 10341
    12 11100     0     0 10354
    13     0 10000     0     0
    14     0 11278 11581 11039
    15     0 10084 10920     0
~~~

Here is a finite check using just sums and products. Flip bit $i$
of word $s$ to obtain $s^i$. Enumerate the 96 faces over all $s$
and $i<j$ with links $(s,i),(s^i,j),(s^j,i),(s,j)$.
For any table $v$ let $D(v)_l$ be the sum, over the six incident
faces at $l$, of all four entries of $v$ around the face. Use
$w$ for the integer table and set
$$
 J=4D(w)+D(\mathbf 1_{\rm cover}D(w)).
$$
For all 33 free entries,
$$
 1296372\, w_l-10000\,J_l\ge4888 .
$$
The minimum occurs at $(3,0),(10,0)$. These instructions also work
as an independent enumeration by adding each face sum at each of
its four links. The parity calculation lifts to every even torus
in the [incidence identity](Aperanton/ExponentialDecayOfTheSignedWilsonRatioByWeightedRowsOnTheFreeSU2Links4D.lean#L269).
Each common face contributes four direct counts and one through its
unique cover link. Pairs of faces through a cover link supply the
remaining mediated counts. Removing the diagonal saves at least 30
times the row's own weight by the six incident faces. Thus the
free row before its scalar multiplier is bounded by $99.6372$
times its weight. All rescaled positive weights lie in $[1,2]$.

Set $\beta_*=19459/100000$. For all $0\le t\le\beta_*$,
$6t\le1.16754<6/5$, $12k_{\rm KR}t=3t<1$, and $6\gamma^2<1$.
Hence [the one-link implication](Aperanton/KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D.lean#L152)
applies, and the common row ceiling is
$$
 \alpha=\frac{99.6372(\beta_*/2)^2}{1-6(\beta_*/2)^2}<1,
 \qquad
 40000\cdot100000^2-1056372\cdot19459^2=1910066668>0 .
$$
Replacing the last numerator 19459 by 19460 fails this strict
row check. This is a control on the certificate, not a statement
about the physics at the next rational.

**Applying the comparison.** In [window_weighted](Aperanton/ExponentialDecayOfTheSignedWilsonRatioByWeightedRowsOnTheFreeSU2Links4D.lean#L1098)
use this $\alpha$ and the row just verified. For every $j$ the
chosen lengths $4j+8$ and twice that length satisfy the size and
parity conditions. Row nonnegativity, fixability of the very same
forest and range one are the unchanged facts in
[su2_window_1905](Aperanton/ExponentialDecayOfTheSignedWilsonRatioByWeightedRowsOnTheFreeSU2Links4D.lean#L1141).
The private comparison takes an arbitrary strict ceiling, so its
proof gives a common starting side for all $0\le\beta\le\beta_*$
at level zero with defect at most $1/80$ on every larger side.
For levels above zero use [signed_window_stars](Aperanton/TheSignedWilsonRatioFromTwoDisjointStarsInEachColourOfTheUnitCube4D.lean#L429)
through $41/200$. Taking the sum of the two starting sides and using
the [same doubling argument](Aperanton/ExponentialDecayOfTheSignedWilsonRatioByWeightedRowsOnTheFreeSU2Links4D.lean#L1205)
gives a common $M>0$ with
$$
 0\le A_k(N)\le25\,11^{-2^j}\qquad (N\ge2^j M)
$$
whenever $0\le\beta\le41/200$ and either $k>0$ or $\beta\le\beta_*$.
Nonnegativity also follows from the transfer trace for even sides,
which are all that is needed here.

Both defects in (1) are in this interval, so
$|W_N|\le25\,11^{-2^j}$. By (4), $B_N\to0$ along even sides at
each such fixed setting and level. Concretely take $j=2$,
$N\ge4M$ even with $n_N\ge1$ and $24X/N^2\le1/20$. Then
$$
 B_N\ge-25/14641-1/20>-31/200+1/10. \tag{15}
$$
For the original sums, choose one common late $R$ with
$L_R\le1/1000$ in (5). In particular $S_R\ge-25/14641-1/1000$.
No passage from a small-coupling contraction to an unbounded
schedule is involved. For larger settings the outstanding signed
control is (11) at the required levels. The floor (6) rules out
using a volume-decaying full-space compression norm to supply it.
