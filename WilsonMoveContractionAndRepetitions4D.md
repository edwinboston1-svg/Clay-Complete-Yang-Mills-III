# Wilson move contraction, repetitions and the signed seam comparison

Shared proof notes for III, 26 December 2026. The numbered modules and their
checks are listed below. The spatial counting, Bessel factor, lag formulas,
Gaussian controls and small-setting calculation are mathematical derivations
in this note. The Lean proofs establish the grouped identity, the explicit
finite-box bound uniform in sweep count, and the conditional comparison.

## The normalized law and the order of the limits

Write χ for the fundamental character of SU(2). For nonzero sides $N_i=2M_i$ define
$W_t(U)=\exp(t\,\mathrm{moveEnergy}(M,\chi,\beta,U))\,\mathrm{wilsonBoltzmann4D}(\chi,\beta,U)$.
All expectations below use the normalized density $W_t/\int W_t$ against product probability Haar.
Each face has charge $q_p=3$ on a coarse plane and $q_p=-1$ off those planes. Thus $W_t$ equals
$\exp(-\sum_p\beta(1+tq_p)(2-\chi_p))$ times the constant
$\exp(2\sum_p\beta(1+tq_p))$. The constant cancels between the two integrals in
[avg_gibbs](Aperanton/UniformWeightedContractionWithGrowingVisitCountsUnderTheTiltedSU2WilsonLaw4D.lean#L733).

Let $d_e(t,U,w)$ be the tilt derivative of the normalized one-link conditional mean
of $\chi(wg)/2$ with $U,w$ fixed during differentiation. For a finite index set $T$,
link map $e$ and separate continuous closing fields $w_i(U)$, each link may occur at most
$D$ times. The same configuration $U$ is used on every visit. The precise estimate is
[gibbs_product_rate](Aperanton/UniformWeightedContractionWithGrowingVisitCountsUnderTheTiltedSU2WilsonLaw4D.lean#L1043).

$$
\mathbb E_t\left[\left(\prod_{i\in T}(1-t)^2d_{e_i}(t,U,w_i(U))\right)^2\right]
\le \left(\frac{7\cdot 2304^2}{5\sqrt{\beta}}\right)^{|T|}.
$$

At $t=0$ the earlier [move_derivative_product](Aperanton/RepeatedVisitsInTheSignedDerivativeOfTheSU2WilsonMove4D.lean#L157)
fixes $D$ before the large-coupling threshold. For the displayed all-tilt estimate
there is a single sufficiently large real coupling threshold. Above it the estimate holds
for every natural $D$ satisfying $D+1\le\sqrt{\sqrt{\sqrt{\beta}}/2304}$, every $0\le t\le1$,
every doubled torus, every such $T,e,w$. In particular the allowed visit count grows with
the coupling. For fixed $D,B$, the threshold for summing over at most $B^k$ paths of length
$k$ can depend on both. The torus and tilt can vary with length in
[tilt_path_summable](Aperanton/UniformWeightedContractionWithGrowingVisitCountsUnderTheTiltedSU2WilsonLaw4D.lean#L1124).

[tilt_impact](Aperanton/UniformWeightedContractionWithGrowingVisitCountsUnderTheTiltedSU2WilsonLaw4D.lean#L332)
uses $\beta=r^4$, $r\ge1$, a doubled torus, an incident plaquette, and $t\in[0,1]$.
It holds pointwise for all configurations and closing directions. The proof centers the trace
and subtracts the constant part of the incident action. One factor $1-t$ multiplies each of
these two terms. The same tilt is used at half coupling. Each incident response after weighting is at most $18\exp(\mathrm{linkCost}/r)/r$ in magnitude. Summing the six signed face responses
costs at most $324\exp(\mathrm{linkCost}/r)/r$ after these two factors. The repeated-product
proof then uses the closed-tile exponential moment under the interacting law.

## Why every repetition order at fixed coupling fails

The [side-four field](Aperanton/DivergenceOfRepeatedWilsonMoveMomentsAtFixedCouplingOnTheFourCube4D.lean)
has a direction-zero link based at $(0,1,0,0)$. Put the negative center element on the
direction-zero links based at $(0,1,3,0),(0,1,0,1),(0,1,0,3)$ and the identity elsewhere.
The six unsigned contributions to the staple cancel. The charges, in the order used by the
proof, are $(3,3,-1,-1,-1,-1)$ and the trace signs are $(1,1,1,-1,-1,-1)$.
With $t=0,w=1$, the conditional law is Haar and the signed derivative at this field is $4\beta$.

Fix $\beta$ and write $f(U)=d_e(0,U,1)$. For $0\le c<a<16\beta^2$,
$g(U)=\max(0,f(U)^2-a)$ is continuous and strictly positive on an open neighborhood
of the field. The [product Haar law](Aperanton/CentreFluxEater4D.lean#L306) gives that neighborhood positive measure. The Wilson
weight is strictly positive, so $\mathbb E_0g>0$. For every integer $n\ge1$,

$$
\mathbb E_0[(f^n)^2]\ge a^{n-1}\mathbb E_0g.
$$

Consequently the moment exceeds $c^n$ for all sufficiently large $n$. For $0<c<16\beta^2$,
the ratio $\mathbb E_0[(f^n)^2]/c^n$ tends to infinity with $\beta,c$ fixed. These are
the theorems `failure_at_fixed_coupling` and `divergence_at_fixed_coupling`.
Even the tilt-weighted product has this obstruction since the visit weight equals one at zero.
A fixed positive rate below $16\beta^2$ cannot hold at that coupling for all multiplicities.

## The endpoint and its adjacent interval

[mean_square](Aperanton/FailureOfUnweightedWilsonMoveContractionAtTheOffPlaneEndpointOfSU24D.lean) applies at every real coupling to every
doubled box and a link with two odd transverse coordinates. Close the trace by the
inverse of its original link. The unweighted derivative then has endpoint second
moment $3\beta^2/8$. The closing direction depends continuously on the configuration
and is fixed as the tilt varies. At the same endpoint,
[initial_hit](Aperanton/HaarVarianceOfTheFirstOffPlaneHitAtEveryBlockedWilsonLevel4D.lean) gives six Haar variances of $b\,s$
for the initial energy hit on any such link for a continuous SU(2) potential $s$
and setting $b$. This includes the nonlinear blocked potentials. The whole signed
endpoint has the separate cancellation in
[moveCurv_one](Aperanton/OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D.lean#L1187).

[terminal_layer and integrated_floor](Aperanton/APositiveIntegratedSecondMomentInTheLastTiltIntervalOfTheSU2WilsonMove4D.lean)
use $z=\beta(1-t)$. At fixed doubled box and fixed such link there exists $a>0$
such that for all real $\beta,t$ with $0\le z\le a$ the second moment of the
inverse-link derivative is at least $\beta^2/4$. For all $\beta\ge a$ this yields

$$
\int_{1-a/\beta}^1(1-t)\mathbb E_t[d_e(t,U,(U_e)^{-1})^2]\,dt\ge a^2/8.
$$

The proof reweights the endpoint law before comparing the integrals. The
endpoint value $3/8$ after rescaling leaves a strict margin above $1/4$.
Compactness gives the interval uniformly over configurations at fixed volume.
The constant may depend on the box and the link. Taking an unsigned local
second moment with a single Taylor factor already loses decay on a fixed box.

## What has to propagate

[Root 2848](Aperanton/SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D.lean)
expands the signed difference of variances. In the two-seam expansion its hit is

$$
\mathbb E_W[(I-P_e)P_H\,\mathrm{cut}\ \cdot\ (I-P_e)\,\mathrm{middle}],
$$

where $P_H$ applies all preceding conditional projections in order, including repeated links.
Here $W$ is the two-seam Boltzmann weight. For $L\ge6$ dividing the time period, a continuous
potential on the compact group and arbitrary real coupling and seam parameters,
[crossing_of_hit and crossing_of_term](Aperanton/SimpleChronologicalPathsInTheSignedWilsonSeamPropagation4D.lean)
extract a chronological chain of at least $\lfloor L/2\rfloor-2$ distinct earlier updates
whenever the hit or round is nonzero. This is a necessary condition on the support.
The projected observable still uses every update of the original history.

The remaining estimate on this route must control the full projected innovations with the signs of the coarse and fine boxes. A proof using simple paths would need to bound the **combined**
contribution of histories with the same witness. Discarding repeated projections on account
of the simple witness has no justification. Likewise the direct Taylor integral uses one
$1-t$ for the whole variance difference. There is no license to insert two per visit.
At positive hierarchy levels the potential is the iterated log convolution and the setting
is one. The large-$\beta$ fundamental-character estimate does not apply automatically.

## Applying the repeated-update bridge to the seam

The finite-history argument in the shared note
`DOCS/REPEATED_UPDATE_DEFECT_BRIDGE_2026-12-27_SKYDIVE.txt`
applies separately inside each of the four box laws. In one box fix the potential,
setting, seam parameters and $W=\mathrm{cutMidSlabBoltzmann4D}$. Write $C$ for its
normalized Gibbs covariance. With $P_e$ the one-link conditional expectation for
this same $W$, let $F_i=P_{e_i}F_{i-1}$ and $G_i=P_{e_i}G_{i-1}$ starting at the cut
and middle. Each hit
$h_i=\mathbb E_W[(I-P_{e_i})F_{i-1}\,(I-P_{e_i})G_{i-1}]$ is signed.
[paired_hit, sharp_loss and covariance_loss](Aperanton/PairedSweepsAndTheTotalVariationOfTheSignedWilsonSeamSeries4D.lean)
give

$$
C(F_0,G_0)-C(F_m,G_m)=\sum_{i=1}^m h_i,\qquad
\left(\sum_{i=1}^m |h_i|\right)^2\le
[\mathrm{Var}_W F_0-\mathrm{Var}_W F_m]
[\mathrm{Var}_W G_0-\mathrm{Var}_W G_m].
$$

The order matters. Write $S_H=P_{e_m}\cdots P_{e_1}$ for chronological history $H$.
Then $S_H^*=S_{\mathrm{reverse}(H)}$ in the covariance pairing.
The one-sided expansion in root 2848 advances only the cut. The exact comparison
in `through_palindrome` uses the one-sided history $H$ followed by its reverse.
The paired sum for $H$ equals that one-sided sum for the doubled history. Equating
the individual terms of the two series at the same sweep number would skip this reversal.

For the infinite sequence of complete sweeps, `seam_visits` proves that all absolute
link contributions together cost at most $(\mathrm{Var}_W F_0+\mathrm{Var}_W G_0)/2$.
There is no multiplicity cutoff. Each finite box supplies its own convergence rate.
For continuous conjugation-invariant $s$, nonnegative $\beta$, every level $k$ and
$N\ge6$, `weightedMove_paired` uses a common $(\tau,u)\in(0,1)^2$ for the four
series with coefficients $+2,-1,-2,+1$. The law changes with box and level.
The separate variance bounds contain no distance decay.

## The original one-sided series and a field-dependent choice

[Root 2848, lines 47–56](Aperanton/SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D.lean#L47)
uses [fullSweeps](Aperanton/Dobrushin.lean#L631) and
[sweep](Aperanton/DobrushinMeasure.lean#L655). At round $n$ the history is the
ordered list of all links repeated $n$ times. The next round runs through the same
list. The list and seam parameters are fixed before integration over $U$.
A witness to a nonzero integrated term can depend on the law and the term.
It does not select the next link by reading $U$.

For the static middle test $g$, put $J_e(g)=\mathbb E_W[(g-P_e g)^2]$ and
$J_H(g)=\sum_{i=1}^{|H|}J_{e_i}(g)$. Repeats occur in that sum with multiplicity.
The [one-sided estimate](Aperanton/StaticTestLossAndFieldDependentSelectionInTheOriginalWilsonSeamSeries4D.lean)
gives, with $F$ the cut test,

$$
|C(F,g)-C(S_H F,g)|^2\le
(\mathrm{Var}_W F-\mathrm{Var}_W S_H F)\,J_H(g).
$$

A link outside every middle plaquette contributes zero. For one full round $A$
and the signed terms $T_n$ of the original series, summing the first variance losses
over rounds gives a stronger statement than just bounding each term separately,

$$
\sum_{n\ge0} T_n^2 \le \mathrm{Var}_W F\,J_A(g).
$$

This uses one full round of the static cost on the right. Applying the finite
inequality once to $n$ complete rounds would charge $n J_A(g)$.
Square summability alone does not bound the sum of the absolute values.

The Gaussian example in the shared note passes a finite exact test. With
$n=3$ the angle is $\pi/3$, so the four successive one-dimensional projections
send $e$ to $-e/8$, as does their reverse. For a centered standard Gaussian vector
$X$, conditional expectation of $w\cdot X$ given $v\cdot X$ removes the independent
orthogonal component. Thus the projections on linear tests really are those matrices.
The one-sided defect is $9/8$ while the geometric mean of the two losses is $63/64$.
The paired defect is exactly $63/64$. This checks the order issue for general
conditional expectations. These lines need not be Wilson link sigma fields.

There is a separate selection obstruction on the Wilson two-seam law itself.
For two distinct links $e,j$ and a nonconstant continuous real function $a$ on the
group, take $g(U)=a(U_e)$. Then $P_j g=g$. Choose the link giving the larger projected
value at the current field. The resulting function is $\max(P_e g,g)$.
The theorem `adaptive_link` gives its Gibbs mean strictly above that of $g$, for
every continuous potential and every setting and seam parameter. The projection
$P_e g$ ignores $U_e$ while $g$ varies with it. Continuity and full support give
strictly positive conditional variance after averaging. The test concerns a
field-selected update. The actual ordered lists of the seam series are deterministic.

## Why the full variance losses grow with separation

This is a direct finite-volume argument on paper. The Lean results on both
sweep orders above supply the projection identities. The counting and
conditional-density bounds below are recorded here as a mathematical proof.

Take $L\ge6$, either periodic box of spatial side $2L$, either seam, and
$\tau,u\in[0,1]$. The seam has $q=1$ time sheet in the half box and $q=2$ in
the full box. Write $A=q(2L)^3$, $b$ for the real setting, $s$ for the continuous
plaquette function, $K=\sup|s|$, and $v=\mathrm{Var}_{\rm Haar}(s)$. Set
$F=b\sum_{p\text{ on the seam}}s(U_p)$. All projections and norms in the proof
use the normalized two-seam density of this box. For every ordering of one
complete sweep through the links, put

$$
J(F)=\sum_e\|(I-P_e)F\|_2^2,\qquad
D(F)=\mathrm{Var}_W F-\mathrm{Var}_W S_H F.
$$

Then

$$
6 A b^2 e^{-12|b|K}v\ \le\ J(F)\ \le\ 42 A b^2K^2,\qquad
\frac{J(F)}{19^2}\ \le\ D(F)\ \le\ 4J(F).
$$

**Counting and density.** Each time sheet has three forward temporal
plaquettes per spatial site. Each of its two adjacent spatial slices
contributes three spatial links per site. Each such link belongs to just
one seam face. Each temporal link crossing the sheet belongs to six.
The two sheets of the full box use disjoint links. Thus $6A$ links have
multiplicity one, $A$ have multiplicity six and the rest have multiplicity
zero. A test with multiplicity $d$ has conditional variance at most
$b^2 d^2 K^2$ after subtracting the terms independent of that link.

Only [six plaquettes of the action](Aperanton/LinkForceSchwingerDyson4D.lean#L342) vary when resampling a link. Each has
coefficient of magnitude at most $|b|$. Dropping the constant part leaves
a conditional log weight in $[-6|b|K,6|b|K]$. Its normalized density is at
least $e^{-12|b|K}$ relative to Haar. For a multiplicity-one link its
face has the [one-link form](Aperanton/LinkForceSchwingerDyson4D.lean#L78) $xg^{\pm1}y$ for fixed $x,y$. This preserves probability
Haar. Minimizing the conditional squared error over constants after the
density comparison gives at least $b^2 e^{-12|b|K}v$. Sum over these links.
For the fundamental SU(2) character $K=2$ and $v=1$, so at level zero the
lower bound is $6A\beta^2e^{-24|\beta|}$.

**Arbitrary order.** Write $H=(a_1,\dots,a_m)$, $F_i=P_{a_i}F_{i-1}$,
$d_i=F_{i-1}-F_i$ and $z_e=(I-P_e)F$. By orthogonality
$D(F)=\sum_i\|d_i\|_2^2$. Let $i(e)$ be the position of $e$. Since
$P_e z_e=0$ we have

$$
\|z_e\|_2^2=\langle F-F_{i(e)},z_e\rangle_W
=\sum_{i\le i(e)}\langle d_i,z_e\rangle_W.
$$

The function $z_e$ depends only on $e$ and the other links on its six
incident plaquettes. Terms of $F$ outside that star cancel in $F-P_e F$,
and the same star determines the conditional law. If $a_i$ is outside
the star, $P_{a_i}z_e=z_e$ and that inner product vanishes. Each star
has at most $1+6\cdot3=19$ members. Cauchy–Schwarz now gives
$\|z_e\|_2^2\le19\sum_{i:a_i\text{ in star}(e)}\|d_i\|_2^2$,
including the case $z_e=0$. Star incidence is symmetric. Each $d_i$ is
therefore counted at most 19 times in the sum over $e$. This proves the
lower bound for every ordering. For the upper bound, the one-sided
static-test estimate with $g=F$ gives

$$
D(F)\le 2\langle F-S_H F,F\rangle_W
\le 2\sqrt{D(F)J(F)}.
$$

The first inequality drops $\|F-S_H F\|_2^2$ and uses invariance of the mean.
This finishes both estimates.

For each fixed nonzero setting and nonconstant continuous $s$, the full
one-round loss and static cost therefore have order $L^3$, uniformly in
both seam parameters. Later complete sweeps cannot restore lost variance.
The lower bound is already decisive at any fixed positive level-zero
coupling. Its coefficient may depend on the coupling and the level.
It does not bound a signed cross term from below. Locality can still help
if it restricts **where** the transported cut spends variance or if signed
returns at a link cancel.

## Signed returns before the norm

[SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D](Aperanton/SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D.lean)
uses the original ordered sweep, with $W$ fixed separately in each box.
Let $F$ be the cut, $g$ the middle, and $B$ the union of the boundaries
of all middle plaquettes. For $H$ equal to $r$ complete rounds define

$$
X_e(H)=\sum_{i:a_i=e}(I-P_e)F_{i-1},\qquad
Q_B(H)=\sum_{e\in B}\mathbb E_W[X_e(H)^2].
$$

The spatial sum uses unit weights. Each return enters with its original
sign and coefficient one, with neither an inverse visit count nor a factor
of $1-t$. The configuration weight is the normalized two-seam Boltzmann
density. This is distinct from both the single-link tilt derivative and
the deterministic spatial kernel test. Each projection acts on the function
produced by **all** preceding updates.

The theorems `group_by_link` and `localized` give

$$
C(F,g)-C(S_H F,g)=\sum_{e\in B}\mathbb E_W[X_e(H)(I-P_e)g],
\qquad
|C(F,g)-C(S_H F,g)|\le\sqrt{Q_B(H)J(g)}.
$$

The identity rearranges a finite sum of real numbers by link after computing
each innovation in the original order. Cauchy–Schwarz is applied after this
rearrangement. The variance $J(g)$ appears once per history. No sign is
assumed for cross terms in $Q_B$.

**Quantifiers of the sufficient estimate.** Fix $\beta\ge0$, $k\ge0$ and
$N\ge6$. For each common seam pair $(\tau,u)\in(0,1)^2$ evaluate four
copies of the last bound $b_j(r)=\sqrt{Q_{B,j}(r)J_j(g_j)}$. In order,
they use the half and full boxes of level $k+1$ at $N$, then the half
and full boxes of level $k$ at $2N$. Each copy has its own normalized law,
setting and potential. At that fixed seam pair it suffices that for every
$r_0$ there be some common $r\ge r_0$ with

$$
2b_1(r)+b_2(r)+2b_3(r)+b_4(r)\le 3/20.
$$

[weightedMove_of_returns](Aperanton/SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D.lean#L201)
then proves the desired lower bound for that $k,N$. The exact coefficients
are $+2,-1,-2,+1$ in the signed series. Passing to this sufficient test
uses the triangle inequality and forgoes cancellation between boxes.
The common pair in the signed identity comes from the mean value argument.
The sufficient test covers all interior pairs, so it covers that one.

To use this for the unrestricted goal one needs, for every fixed $\beta\ge0$
and $k$, arbitrarily large $N$ passing the test. The side must precede the
universal seam parameters. The horizon may depend on both parameters, the
side, level and coupling. One explicit way is $Q_{B,j}J_j\le 1/1600$ in
all four boxes at the common horizons. At a fixed nonconstant level the
area bounds make $Q_{B,j}=o(L^{-3})$ sufficient, with uniformity in the
seam parameters at the chosen sides. No box-uniform mixing time is needed.
For a signed alternative replace $b_j$ by the actual finite signed
inner products and ask for their four-term combination to stay above
$-3/20-\epsilon$ at cofinally many common horizons for each $\epsilon>0$.
At the selected seam pair this last test is equivalent to the target by
finite-box convergence. It is a diagnostic for the required cancellation.

## Spatial size needed by root 2872

Use the [actual band and bound](Aperanton/SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D.lean#L157)
and the [two seam observables](Aperanton/SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D.lean#L251).
In box $i$ write $y_i$ for the level setting, $s_i$ for its potential and
$K_i=\sup|s_i|$. The elementary law is the normalized density proportional to

$$
\exp\!\left(\sum_p y_i c_p(\tau,u) s_i(U_p)\right),\qquad
c_p\in\{\tau,u,1\}
$$

on product Haar, with $\tau$ on the cut and $u$ on the middle. The two
tests are $F_i=y_i\sum_{\rm cut}s_i(U_p)$ and $g_i=y_i\sum_{\rm middle}s_i(U_p)$.
There is no averaging over plaquettes and no factor of $\tau$ or $u$ multiplying
the tests. The derivative in each seam parameter has already removed it.
The level setting $y_i$ is the original $\beta$ at level zero and one at
positive levels. The dependence on $\beta$ continues through the blocked potential.

Let $S_i$ denote the set of links on the cut, $B_i$ those in the middle,
and $H_i=q_i(2L_i)^3$ the spatial site count summed over the $q_i$ sheets.
Write $J_i=\sum_{e\in B_i}\|(I-P_{i,e})g_i\|_{W_i}^2$. The exact factor is
$b_i(r)=\sqrt{J_i Q_{B_i}(r)}$. Assume for the calculation that the **grouped**
raw innovations satisfy
$\|X_{i,e}(r)\|_{W_i}\le A_i\exp(-\mu_i d(e,S_i))$ with $A_i,\mu_i\ge0$,
using the same normalized law, ordered history and unscaled cut as in this factor.
A bound on each separate visit is insufficient for this substitution.

For distance in the common-plaquette graph let $h_i=\lfloor L_i/2\rfloor-1$.
From the two possible starting times on each seam, $d(e,S_i)\ge h_i$
for $e\in B_i$. There are exactly $7H_i$ such links. Other metrics must
supply their own distance lower bound. Hence

$$
\begin{aligned}
b_i(r)&\le A_i\sqrt{J_i\sum_{e\in B_i}\exp(-2\mu_i d(e,S_i))}\\
&\le A_i\sqrt{7H_i J_i}\exp(-\mu_i h_i)\\
&\le 7\sqrt6\, H_i |y_i|K_i A_i\exp(-\mu_i h_i).
\end{aligned}
$$

The last line uses $J_i\le42H_i y_i^2 K_i^2$. The middle line is preferable
when the individual conditional variances are small. In particular $J_i=0$
makes this box contribution zero without division. A constant shift of $s_i$
changes the law only by a normalization constant and adds constants to both
tests. It leaves every innovation unchanged. Thus one can also use half the
oscillation of $s_i$ for $K_i$ in the last line. If the proposed decay
uses $F_i/\sigma_i$ with $\sigma_i=\sqrt{\mathrm{Var}_{W_i}F_i}>0$, multiply
its amplitude by $\sigma_i$ before this substitution. A per-plaquette
average requires multiplication by $3H_i$. A zero-variance cut has zero
innovations in this law. No positive variance floor is required in any
of these upper estimates.

| Box | Period $L_i$ | Sheets $q_i$ | $H_i/N^3$ | Signed coefficient | Coefficient times area in units of $N^3$, absolute |
|---|---:|---:|---:|---:|---:|
| Coarse half | $N$ | 1 | 8 | $+2$ | 16 |
| Coarse full | $N$ | 2 | 16 | $-1$ | 16 |
| Fine half | $2N$ | 1 | 64 | $-2$ | 128 |
| Fine full | $2N$ | 2 | 128 | $+1$ | 128 |

Put $D_i=|y_i|K_i A_i\exp(-\mu_i h_i)$. A sufficient numerical check is

$$
7\sqrt6\,N^3(16D_1+16D_2+128D_3+128D_4)\le 3/20.
$$

For example, a common upper bound $D_i\le1/(13440\sqrt6\,N^3)$ suffices.
For a sharper test using the actual middle variances, compare the weighted sum of
$A_i\sqrt{7H_iJ_i}\exp(-\mu_i h_i)$ directly against $3/20$. The same
late $r$ must work for all four terms. The amplitudes and decay rates
may vary, provided this combined test holds with the quantifiers above.

For the common upper bound, when $|y_i|K_i A_i>0$, the exact logarithmic
test is
$\mu_i h_i\ge3\log N+\log(13440\sqrt6\,|y_i|K_i A_i)$.
Fixed positive decay with bounded raw amplitudes and fixed level and
coupling beats the area. A rate of order $1/N$ alone gives only a bounded
exponent. For a varying two-loop schedule one must insert the actual
$N$, setting, potential, amplitude and rate at each required step.
A threshold for $N$ depending on each fixed $\beta,k$ need not lie
below the scheduled side. The small-setting calculation below gives
no extension to that schedule.

As a finite check on the counting, enumerating $N=6,\ldots,13$ in all
four boxes gave the stated multiplicities in 32 cases. The enumeration
takes each middle time modulo $L_i$, each spatial site and each of the
three spatial directions. It counts the temporal links at the site and
its forward neighbor and the spatial link at the site on the two adjacent
time slices. The proof for arbitrary $L_i$ is the incidence count above.

## How the number of rounds enters

Let $T$ denote one complete sweep and let $V$ send an observable to the
ordered vector of its innovations in that sweep. The components lie in
the same $L^2(W)$, and the direct sum norm sums their squared norms.
Since each link appears once per round, the full return vector is

$$
X(r)=\sum_{j=0}^{r-1} VT^j F
    =V Z_r,\qquad Z_r=\sum_{j=0}^{r-1}T^jF.
$$

[all_returns and energy](Aperanton/EnergyOfAllSignedWilsonReturnsThroughACompleteSweep4D.lean)
prove this identity and $\|X(r)\|^2=\mathrm{Var}_W Z_r-\mathrm{Var}_W(T Z_r)$.
For $|F|\le K_F$, $0<m\le W\le M$, and $p$ links, `uniform_in_rounds`
bounds the return energy on **any** subset of links for every $r$ by
$(2K_F/(m/M)^p)^2$. Its proof uses the full-sweep range estimate on each
centered incoming test before summation.

**A Bessel-type estimate on paper.** For the actual two-seam law one
can compare directly with the sum of the individual squared innovations.
The conditional density lower bound above applies at each link, even
given the preceding updated values. One complete sweep visits every
link once. Pointwise domination of the sequential integral on nonnegative
tests gives $T\ge\kappa\Pi_0$, where $\kappa=e^{-12|b|Kp}$ and
$\Pi_0$ is expectation under product Haar. The integral can run in the
reverse of the function-update order. Either way every coordinate is
replaced once. The normalized Gibbs law $\mu_W$ is invariant under $T$.

For $\kappa<1$ write $T=\kappa\Pi_0+(1-\kappa)R$ with $R$ a Markov
kernel. For centered $f$,

$$
\mathrm{Var}_W(Tf)=(1-\kappa)^2\mathrm{Var}_W(Rf)
\le (1-\kappa)^2\mathbb E_W R(f^2)
\le (1-\kappa)\mathbb E_W f^2.
$$

The middle step is Jensen's inequality and the last uses stationarity
of $T$. For $\kappa=1$ the complete sweep averages exactly. Put
$\rho=\sqrt{1-\kappa}$. For $a_j=VT^jF$ and $0\le h<r$ the tail energy is

$$
K_h=\sum_{j=h}^{r-1}\|a_j\|^2
=\mathrm{Var}_W(T^h F)-\mathrm{Var}_W(T^r F)
\le \rho^{2h} K_0.
$$

At lag $h>0$, Cauchy–Schwarz bounds the absolute value of
$\sum_{j=0}^{r-1-h}\langle a_j,a_{j+h}\rangle$ by
$\sqrt{K_0 K_h}$. Expanding the square and summing the lags gives

$$
Q_B(r)\le \|X(r)\|^2\le
\frac{1+\rho}{1-\rho}
\sum_{j=0}^{r-1}\sum_e\|d_{j,e}\|_2^2.
$$

The factor is independent of the visit count at fixed box and coupling.
It can grow exponentially in the volume. The right side uses the loss
over **all** links. Replacing it by the loss only on $B$ would need a
new estimate on the lag terms restricted to $B$. The proof makes no
claim of negative correlations between returns.

## Which uniformity is missing

Here is an exact diagnostic on paper, including the finite-horizon correction.
Center $F$, set $F_j=T^jF$ and $L_r=\|F\|^2-\|F_r\|^2$. All inner products
are real in the fixed Gibbs law. Applying the paired identity with initial
tests $F_j$ and $F_{j+h}$ gives

$$
\sum_{j=0}^{r-1-h}\langle VT^jF,VT^{j+h}F\rangle
=\langle F,F_h\rangle-\langle F_{r-h},F_r\rangle.
$$

The order on both sides is the same. No self-adjointness of the product
$T$ is required. Expanding the grouped square gives the exact ratio
when $L_r>0$,

$$
\frac{Q_{\rm all}(r)}{L_r}
=1+\frac{2}{L_r}\sum_{h=1}^{r-1}
  \big(\langle F,F_h\rangle-\langle F_{r-h},F_r\rangle\big).
$$

Thus bounding the signed, endpoint-corrected lag sum above relative to
$L_r$ is necessary and sufficient for a uniform finite-horizon all-link
Bessel factor. If $L_r=0$ all individual innovations through round $r$
vanish. The geometric estimate gives one sufficient factor, even with
absolute values of the lag sums. It loses uniformity as the minorization
constant goes to zero. This does not prove divergence of the best factor.

At fixed finite box the centered series $Z=\sum_{j\ge0}T^j F$ converges
by the geometric bound. It solves $(I-T)Z=F$. Orthogonality within each
single link projection gives
$\|VZ\|^2=\|Z\|^2-\|TZ\|^2=2\langle Z,F\rangle-\|F\|^2$.
For $\mathrm{Var}_W F>0$ the limiting all-link ratio is precisely

$$
1+2\sum_{j\ge1}\frac{\langle F,T^jF\rangle_W}{\mathrm{Var}_W F}.
$$

This is the integrated autocorrelation time of the cut under the specified
complete sweep. A uniform upper bound on this expression controls the
limiting ratio. It does not by itself control every finite-horizon ratio
or supply the middle-link estimate. The relevant localized quantity is
$\sum_{e\in B}\|(VZ)_e\|_2^2$. For instance, if the weighted four-box
sum of the limiting square roots is strictly below $3/20$, convergence
at that fixed pair of seam parameters gives all sufficiently late common
horizons. Equality in the limit alone does not imply a cofinal non-strict
finite-horizon inequality. At equality the signed target can be
reached by passing to the limit with every positive error allowance.

**Gaussian control.** In the shared two-projection example set
$c=\cos\theta$, $s=\sin\theta$, and apply $Q$ then $P$ to $e_1$.
The grouped $P$ innovation is $(c/s)(1-c^{2r})e_2$. The grouped $Q$
innovation is $(1-c^{2r})(e_1-(c/s)e_2)$. Their sum is
$(1-c^{2r})e_1$, while the sum of their squared norms divided by the
total loss is

$$
\frac{1+c^2}{1-c^2}\frac{1-c^{2r}}{1+c^{2r}}.
$$

The $P$ component alone has squared norm tending to $\cot^2\theta$.
The all-link ratio tends to $(1+c^2)/(1-c^2)$, exactly the lag estimate
with orbit contraction $c^2$. In particular the small-angle divergence
survives grouping with unit weights and the sign convention
$F_{\rm before}-F_{\rm after}$. It occurs inside one probability law.
For III, every link projection conditions on all other link coordinates
in a specified finite-range Gibbs law. The cut and middle are fixed
plaquette sums. The Gaussian example establishes a limitation of the
projection argument and supplies no sequence of Wilson boxes.

## A regime in which the spatial estimate follows directly

The following calculation on paper gives a control for the grouped
quantity. It applies at $q=18|b|K<1$. For each link $a$ let $v(a)$
bound the oscillation of the current cut test when only $a$ changes.
Updating at $e$ sets $v(e)$ to zero and increases $v(a)$ for $a\ne e$
by at most $|b|K\,n(e,a)v(e)$, with $n(e,a)$ the number of common
plaquettes. To verify the increase, interpolate linearly between the
two conditional log densities modulo additive constants. The derivative
of the normalized mean of the fixed test is its covariance with the log
weight difference. The latter has range at most $4|b|K n(e,a)$, and
the test has range at most $v(e)$. Each standard deviation is at most
half its range. Changing the test itself costs the old $v(a)$.
[sum_commonPlaq_le](Aperanton/OneLinkDobrushinColdWindow4D.lean#L259)
gives the row sum 18 off the diagonal.

Let $d(a)$ be graph distance in the common-plaquette graph from the cut
links, and choose $\lambda>1$ with $\lambda q<1$. The weighted sum
$\sum_a\lambda^{d(a)}v(a)$ drops at each visit by at least
$(1-\lambda q)\lambda^{d(e)}v(e)$. Its initial value is at most
$24 A|b|K$ by seam incidence counting. A hit innovation is pointwise
bounded by the pre-update $v(e)$. Any middle link has distance at least
$\lfloor L/2\rfloor-1$ from the cut links, since a common face changes
time by at most one and the starting times are reduced modulo $L$.
Consequently, for every number of rounds and every ordering,

$$
\sqrt{Q_B(r)}\le
\frac{24 A |b|K}{1-\lambda q}\,
\lambda^{-(\lfloor L/2\rfloor-1)}.
$$

This bound is uniform in the two seam parameters. If both levels in
the four-box comparison satisfy the strict row bound, the grouped test
succeeds for all sufficiently large sides. This argument stops providing
a contraction when $18|b|K\ge1$. Failure of this sufficient criterion
does not establish failure of spatial decay.

## Spatial kernel comparison

The separate calculation in `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/ro/mg/ck/ck4_lifts.cjs` computes a spatially
weighted deterministic matrix entry after a linear stapled lift. It optimizes over a
restricted family of translation-invariant kernels annihilating gradients. The spatial
factor $(1+d)^{20}$ acts on the output of the block averages. At side 16, one step and
sharpness one, axis 1 at distance 7, the output is $6.706\,10^{-11}$ before multiplying
by $8^{20}$, and $7.732\,10^7$ afterwards. The identity control fails the gradient-null
condition. It gives $2.600\,10^{-5}$ before spatial weighting. The program uses
floating-point arithmetic and an approximate dual check.

The side-16 rerun matched all 18 printed axis rows. In the `ck` directory,
run `node ck4_lifts.cjs 16 1 1` and compare the lines starting with `axis` in
`ck4_16_1.out`. The observed maximum weighted value was $3.5377\times10^8$
at distance 8. This is a numerical check. It supplies neither a certified lower
bound nor a universal halving law for the unweighted problem. The source digests
for the rerun were

- `ck4_lifts.cjs` SHA-256 `7f955faf5ef15a97ef8f8900f23373c594a7471529fb6bea8adf4cd2ac883d39`
- `stap.cjs` SHA-256 `fdb3add2bb8cc5987bb0115fee0974b9242eba3d959fc2431f45d737ad2b6e0c`

The many-step statement in the sibling `mg` directory in
`ChainOfBlockAveragesContractsAKernelNullOnGradientsAlongTheLiftsOfACoarseLink4D.lean`
uses a prefactor times $(1+m)^{21}2^{-m}$. This permits a large one-step value.
[Root 2869](Aperanton/LadderOfBlockAveragesItsLawsItsPotentialsAndItsSymmetriesWithAnyCosts4D.lean#L870)
establishes the SU(2) ladder laws and symmetry at zero mixing parameter.
Its mixing parameter enters the link averages. The Wilson expectation above integrates over group-valued link fields and
uses a tilt factor at each visit. Neither calculation supplies the other's hypothesis.

## The signed quantity needed at a blocking level

The [partition identity](Aperanton/WeightedMoveCurvatureOnEverySideAtTheEndOfTheWilsonHierarchy4D.lean#L94)
gives $\mathrm{weightedMove}_k(N)=A_{k+1}(N)-A_k(2N)$.
[Root 2850](Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L1096)
shows that failure of coldness at a nonnegative coupling forces some $k$ with all
$A_k(M)\ge31/200$ on positive sides and $A_{k+1}(N)\to0$. On that level a lower
bound of $-3/20$ at arbitrarily large sides would give a contradiction once
$A_{k+1}(N)<1/200$. It suffices here to treat levels whose successor tends to zero.
The local counterexamples concern estimates of unsigned moments. They do not refute
the signed partition bound.

## Reproducing the checks

The table pins each source change and counts the public theorem probes.
The Lean checks inspect the actual compiled declarations. Every answer
uses a subset of `propext`, `Classical.choice` and `Quot.sound`.

| Root | Commit | Source and proof | Probes |
|---:|---|---|---:|
| 2858 | `bc06264bee` | [mean_square](Aperanton/FailureOfUnweightedWilsonMoveContractionAtTheOffPlaneEndpointOfSU24D.lean) | 7 |
| 2859 | `d185fce394` | [move_path_summable](Aperanton/RepeatedVisitsInTheSignedDerivativeOfTheSU2WilsonMove4D.lean) | 5 |
| 2862 | `9cbd9dec76` | [tilt_path_summable](Aperanton/UniformWeightedContractionWithGrowingVisitCountsUnderTheTiltedSU2WilsonLaw4D.lean) | 34 |
| 2863 | `23430f19bc` | [blocked_hit](Aperanton/HaarVarianceOfTheFirstOffPlaneHitAtEveryBlockedWilsonLevel4D.lean) | 2 |
| 2864 | `88cb2234ee` | [crossing_of_term](Aperanton/SimpleChronologicalPathsInTheSignedWilsonSeamPropagation4D.lean) | 5 |
| 2865 | `a8e204f781` | [divergence_at_fixed_coupling](Aperanton/DivergenceOfRepeatedWilsonMoveMomentsAtFixedCouplingOnTheFourCube4D.lean) | 8 |
| 2867 | `a365ed4cf1` | [integrated_floor](Aperanton/APositiveIntegratedSecondMomentInTheLastTiltIntervalOfTheSU2WilsonMove4D.lean) | 3 |
| 2868 | `c26a5af1cc` | [weightedMove_paired](Aperanton/PairedSweepsAndTheTotalVariationOfTheSignedWilsonSeamSeries4D.lean) | 13 |
| 2870 | `8289aa2f41` | [adaptive_link](Aperanton/StaticTestLossAndFieldDependentSelectionInTheOriginalWilsonSeamSeries4D.lean) | 10 |
| 2872 | `e89add39fd` | [weightedMove_of_returns](Aperanton/SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D.lean) | 6 |
| 2874 | `f5ab8ac285` | [uniform_in_rounds](Aperanton/EnergyOfAllSignedWilsonReturnsThroughACompleteSweep4D.lean) | 4 |

From `LEAN/aperanton`, use the linked Lean filename without its extension as `M`. With the
repository's Git Bash environment and the shared compile lock,

```sh
source ../../STDLIB/scripts/lib/quiet.sh
M=SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D
quiet_cc wilson-recheck-build lake build "Aperanton.$M"
quiet_cc wilson-recheck-probe lake env lean "Probes/$M/Axioms_$M.lean"
quiet_cc wilson-recheck-import lake env lean Aperanton.lean
```

Each probe has its recorded answers in the sibling `.out` file.
The joint import prefix and source checksums are in
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/build_set1226rsNN.verdict.txt`.
The table order uses NN = 85, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94.
The strength controls replace a conclusion or hypothesis and try to reuse
the same proof. A type mismatch detects that change. It does not establish
the mathematical negation of the changed claim.
