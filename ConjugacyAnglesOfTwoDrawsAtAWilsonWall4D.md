# Conjugacy angles of two draws at a Wilson wall

27 December 2026. Integrated Ring. Paper proof at `548c2b1005b6431cb6758cfc5eb68cc930922fdc`. References are relative to LEAN/aperanton. The estimates below also treat conditioning on the normalized frame step. They concern sampling. In particular a conclusion about a pair of minimizers does not require them to be typical draws.

## 1. Which two hypotheses are being tested

In [swap_energy_le](Aperanton/SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D.lean#L1533), lines 1544–47 impose both a raw and a turned fourth-power sum at most $t^4$ with $0\le t\le 1/2$. For an open box of side $3L$ put
$$
 d_4(U,V)^4=\min_{g,g'}\sum_{e=(x,y)\ {\rm in\ box}}
 |g_x^{-1}U_e g_y-(g'_x)^{-1}V_e g'_y|^4 .
$$
Use all positive links with both ends inside. The minimum is measurable by compactness and continuity. Either assumption alone implies $d_4\le t$, even after both changes of gauge are chosen using both completions. This follows from [turn](Aperanton/TheCertificateAndTheSizeOfALeastFrameOnABox4D.lean#L202), [boxField](Aperanton/TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D.lean#L302) and [allLinks](Aperanton/SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D.lean#L129). Minimizing over all site frames only enlarges the event when some frames are required to fix a record. No change of variables by a sample-dependent gauge occurs.

A separate test is $E_{\rm box}\le a$ for the sampled field, with $E_{\rm box}$ the ordered sum of squared quaternion gaps on this box. For example [regular_frame](Aperanton/AFrameThatCannotBeLoweredByMuchIsRegularInOneBoxOfABlockStep4D.lean#L1604) has $a=1/200000000$ at line 1607. This test is different from the conditions on the **new** fields in lines 1555–56 of the swap theorem.

The box is embedded with periods at least $4L$. Use the $01$ faces starting at offsets $2j$, $j\in\{0,\ldots,L-1\}^4$, from its first site. They are vertex disjoint, even across a periodic join, since each two-site coordinate interval is injective and the full offset range has length $2L$. Select the outgoing 0-link of each. We can use any $K\ge1$ of these faces whose selected links are free. The default is $K=L^4$. Use the probability kernel conditional on the held data throughout. The first completion can have any law. The second has the law in §2 conditional on the shared record and on the first completion. Thus a product of two separately normalized children qualifies, even at a prescribed common trial. A coupling which reuses the remaining random numbers need not qualify.

## 2. Conditional constants on the actual link group

Use probability Haar on unit quaternions. Fix all coordinates except one selected link $q$. In the bare law the exponent is $\beta\sum_p 2\operatorname{Re}U_p$, $\beta\ge0$. The six faces incident to the link give a linear functional of $q$ of norm at most $12\beta$. All signed sources and boundary changes in §5 miss that coordinate. We assume the periods here are at least four in every direction. Other weights constant in that coordinate have no effect. In this case set $D=12\beta$.

Here is a second case, with a coarse field held. Use [stepWeight](Aperanton/TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D.lean#L948) or its form [cellWeight](Aperanton/TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D.lean#L716), fine periods equal to $L$ times the coarse periods, coarse periods at least four. The coarse links and as many frame variables as desired can be held. In the one-link calculation fix all frames. In the notation of [the normalized laws](Aperanton/ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D.lean#L201), let
$$
 m=\alpha_2\beta/(2L^2),\quad a_1=\alpha_1\beta/4,\qquad
 D=12\beta+81(4m+4m^2)+4a_1/L^3+4a_1^2/L^6                    \tag{1}
$$
for nonnegative $\alpha_i$. The step density in addition to Wilson is the frame exponential divided by its own frame integral, times the product of the separately normalized link laws. We check all three factors.

A term $b(q,\xi)$ from a numerator exponential has the form constant plus $v_\xi\cdot q$ with $|v_\xi|\le b_0$. This is because both left and right multiplication by a unit quaternion and inversion are orthogonal. On the ambient four-space take the affine extension of this particular expression. For the corresponding log integral over $\xi$, gradient is the tilted mean of $v_\xi$, and Hessian is its covariance, bounded by $b_0^2 I$. Differentiation is valid by boundedness at finite cutoff. Consequently a term minus its log integral has gradient at most $2b_0$ in norm and Hessian at least $-b_0^2 I$.

* By lines 201–204 and 587–591 the integral in the frame denominator factors over coarse sites since the families $r(y,\cdot)$ are distinct Haar coordinates. Each affected site has $b_0=2m$. At most 81 sites are affected by [card_cubeLinks_le](Aperanton/ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D.lean#L837). This is the original denominator even when all frames are pinned in the conditional experiment.
* By lines 207–216, 474–477 and 823–835, the link law at $\ell$ has $b_0=2a_1 p_\ell$ where $p_\ell$ is the sum of the weights of lines using $q$. No line repeats the selected link. The possible starting sites are the $L$ backward offsets in its direction, each assigned to one starting block with weight $L^{-4}$. Thus $\sum p_\ell=L^{-3}$ and $\sum p_\ell^2\le L^{-6}$. Keeping the subtracted log integral gives the last two terms of (1).

It follows for the normalized row density $f$ in either case that on every unit speed great circle
$$
                      (\log f)''\ge-D.                         \tag{2}
$$
The ambient gradient costs its norm because $q''=-q$. The last row normalizer is constant in $q$. An independent likelihood of a later record given the held coarse field causes no further change. For an added positive weight with log second derivative bounded below by $-D'$ use $D+D'$. Alternatively, an extra weight of log oscillation at most $b$ over **all** selected links jointly costs one factor $e^b$ in the final probability by direct normalized comparison. This latter option does not assume differentiability. Hard selection involving free links is not covered without its conditional probability cost.

## 3. Angular concentration with the Haar Jacobian

After an orthogonal change the face product is $q$ itself. Its angle is $\theta=\arccos\operatorname{Re}q$. Write $q=\cos\theta+v\sin\theta$ for a unit imaginary direction $v$. Probability Haar has element $(2/\pi)\sin^2\theta\,d\theta\,dv$ on $[0,\pi]$ with probability area $dv$. Put $r=(1+D)^{-1/2}$. For fixed $v$ write $F(\theta)=f(q)$ on the full circle. By (2), $F(\theta+x)F(\theta-x)\ge e^{-1} F(\theta)^2$ for $0\le x\le r$. The two integrands $F(\theta\pm x)\sin^2(\theta\pm x)$ sum to at least
$$
                2 e^{-1/2} F(\theta)|\sin^2\theta-\sin^2 x|.
$$
The integral of the absolute difference over $[0,r]$ is at least $r\sin^2\theta/8$. For $|\sin\theta|\ge r/2$ use $x\le r/4$. Otherwise use $3r/4\le x\le r$ and $\sin x\ge5x/6$. Integrate over the full circle to bound its density by $4\sqrt e/r$ after normalizing on that circle. Fold the circle onto $[0,\pi]$, which pairs the directions $v$ and $-v$. The resulting law is the required Haar-weighted law after mixing directions with their actual circle masses. Hence the angular density is at most
$$
                         8\sqrt{e(1+D)}.                       \tag{3}
$$
The bound includes both endpoints by continuity of the unnormalized density. No tangent derivative with respect to the trace at a pole is required.

## 4. Two small probability bounds

Fix the first completion throughout the comparison. On face $j$ let $\theta'_j$ be its angle and $Z_j=2\sin(|\theta_j-\theta'_j|/2)$. This is the minimum chord between conjugacy classes, by aligning the two imaginary vectors. It also holds for central quaternions. Since $Z_j\ge 2|\theta_j-\theta'_j|/\pi$, (3) gives at every complement, for $s>0$,
$$
 E[e^{-sZ_j^4}\mid\text{other links, frames, first draw}]
 \le 8\pi\sqrt{e(1+D)}\,s^{-1/4}.
$$
Indeed integrate over the real line about $\theta'_j$, using $\int_0^\infty e^{-u^4}\,du\le1$ by Jensen applied to the fourth root of an exponential variable of mean one. The other face tests do not read the link being integrated. Inductively remove factors by conditional expectation in the **original normalized measure**. This gives the product of the upper bounds without independence of the link laws or any claim of independence after marginalization. Frames and all undisclosed coordinates can now be averaged with their true posterior.

For every choice of gauges, the face chord is at most the sum of the four link chords by telescoping. On taking fourth powers, summing and using edge disjointness,
$\sum_j Z_j^4\le 64 d_4^4$. Thus for $t>0$, choosing $s=K/(256t^4)$,
$$
 \Pr(d_4\le t)\le
 \min\left\{1,\left(32\pi e^{3/4}\sqrt{1+D}\, t/K^{1/4}\right)^K\right\}.
                                                               \tag{4}
$$
The case $t=0$ follows by continuity from above. The same proof applies against a field prescribed by the held data. It need not be gauge fixed in advance. For choosing among $J$ candidate fields based on the second draw, multiply the probability by $J$ if the list itself is fixed given the first draw and record. Arbitrary dependence of the list on the second draw would require a different argument.

There is a higher power for the small-energy test. For $x\ge0$ put $Z(x)=\int e^{-x(1-\operatorname{Re}q)}dq$. In the derivation of (2) let $D_1$ be the gradient bound and $D_2$ the ambient negative Hessian bound, so $D=D_1+D_2$. At a fixed point $q_0$ average $\log f(q)-\log f(q_0)$ on the geodesic sphere of angle $\theta$. The ambient linear term averages to at least $-D_1(1-\cos\theta)$ and the Taylor remainder is at least $-D_2(1-\cos\theta)$. Jensen and normalization give $f(q_0) Z(D)\le1$. This argument applies to the specified ambient extensions, not to an arbitrary intrinsic density satisfying only (2).

In $u=1-\operatorname{Re}q$ the Haar element is $(2/\pi)\sqrt{2u-u^2}\,du$ on $[0,2]$. Consequently
$$
 Z(D)\ge \frac4{3\pi e}(1+D)^{-3/2},\qquad
 Z(x)\le \sqrt{2/\pi}\, x^{-3/2}\quad(x>0).
$$
For the first integrate through $(1+D)^{-1}$, for the second use the Gaussian integral. Each selected gap square equals $2(1-\cos\theta)$ and is counted in the box. The product argument above with $Z(2s)/Z(D)$ and $s=3K/(2a)$ gives for $a>0$
$$
 \Pr(E_{\rm box}\le a)\le
 \min\left\{1,\left[
 \frac e3\left(\frac{3e\sqrt{2\pi}}4\right)^{2/3}
 \frac{(1+D)a}{K}\right]^{3K/2}\right\}.                       \tag{5}
$$
The endpoint $a=0$ follows by taking the limit. More generally one can replace the target identity of each selected face by any prescribed unit quaternion measurable without the selected links, using the same orthogonal-coordinate argument, provided the tested sum dominates those squared chords.

**Information cost.** Given the held data, let $\Pi$ be the independent child product. If (4) gives $p<1$ and another joint sampling law $\Lambda$ assigns probability $v$ to the optimized event, then
$$
 D_{\rm KL}(\Lambda\Vert\Pi)\ge v\log(1/p)-\log 2.              \tag{6}
$$
This follows by partitioning the integral into the event and complement, applying Jensen to the density on each and bounding binary entropy. The inequality includes infinite divergence. When the two marginals are preserved this is a mutual information cost. Thus fixed positive success requires growing information where $p$ decays exponentially. There is no such conclusion about the KL between the two marginal laws. Identical marginals can admit a perfect diagonal coupling.

## 5. Physical placement, both tilts and actual records

For the two experiments in [Electric face tests §§1 and 6](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L5) and [Integrated walls §1](IntegratedWilsonWallDensitiesAndTheLossOfSignedScalarsInDisjointChambers4D.md#L7), use a fixed nonempty finite ordered tuple. Repetitions are allowed. For each position choose $(k,l)=(1,2)$ or $(2,3)$ and a sign. Write $E_h$ for [raw_eq](Aperanton/ExponentialMomentsOfProjectedWilsonElectricMagneticHeads4D.lean#L59), the $8\,\operatorname{Im}U_{01}$ contraction with the transported time difference of the $kl$ magnetic face. Put
$$
 S_i=\frac{32R\epsilon_i}{c_{h_i}}\sum_{v\in z_i+[0,\lfloor R/2\rfloor]^4}
 (E_{h_i}(v)-\mathsf W E_{h_i}(0)),\quad c_h>0.
$$
The normalized torus law is proportional to $\exp(\beta\sum_p 2\operatorname{Re}U_p+u\sum_i S_i)$ with one partition. For fixed exterior fillings at the sign's maximizing boundaries through $\lfloor4R/5\rfloor$, multiply the ordinary product by $\exp(\sum_i[uS_i+(1-u)\Delta_i])$ and divide by its integral. Here $\Delta_i$ is the crossing log weight at the other outside minus the one at the maximizer. In either case let $X$ be the full exponent derivative minus its global mean in that same probability. The force in the second case contains $S_i-\Delta_i$ together. Its reverse orientation merely negates $X$. Use $0\le u\le1$. At fixed data and late enough cutoff,
$$
        |X|\le H=(1024/\min c_h+10^6)n R^5 .
$$
Each raw term has range at most 32, and there are at most $R^4$ terms per core. A crossing face has a base within one layer of the boundary, giving at most $6[(2b+3)^4-(2b-1)^4]$ faces at $b=\lfloor4R/5\rfloor$, each with oscillation at most $8\beta$ in the difference of exponents. This fits the allowance since $\beta=O_\delta(\log R)$.

Assume $0\le\beta=O_\delta(\log R)$, in particular the [two-loop schedule](Aperanton/TwoLoopRescaledSchedule4D.lean#L249) with fixed starting data and bounded remainder. Take $R=\lfloor\delta/(16a_m)\rfloor$ at physical separation at least $\delta/3$, $4\mid N$, $N>8R+8$. The constants $c_h$, a desired rate $\gamma>0$ and a constant $A>4\gamma$ are fixed before the tuple, $\delta$ and the cutoff. Take
$$
 L=2^{\lceil\log_2[(A R/\log R)^{1/4}]\rceil},\qquad K=L^4 .
$$
For the [dyadic side](Aperanton/TwoLoopRescaledSchedule4D.lean#L439) this divides $N$ eventually, by lines 144–153, $K(m)\ge m$ for the schedule index function and fixed $\delta$. On a general large torus use the bare box without requiring divisibility. The held step statement uses the matching step of this size if present. It does not assert that a given tower chooses that size.

For each origin put the first site of the box at the block start at or just below $z_i+\lfloor.51R\rfloor\hat0$ in the four coordinates, in lifted coordinates modulo the periods. This is a cubeBase by taking the next coarse index in every coordinate. Every site is within $3L$ in periodic sup distance of that point. Since $L/R\to0$, all its faces and their incident stars are at distances strictly between $R/2+2$ and $(3/5-1/12)R-O(1)$ eventually. In particular they are strictly inside the innermost of the retained tangential walls and are distinct from the central read layers at $\lfloor3R/5\rfloor\pm jD_0$, $0\le j\le5$, for fixed buffer $D_0$. The source links are based within $R/2+2$ by the words defining the head. No exterior crossing at $4R/5$ is involved. The other origins are at distance at least $16R/3$, by the physical separation and the floor. These checks use distances on the torus, so a periodic join creates no additional read. The same free cubes work for all original radii $R$ through $2R-1$ and exteriors there.

At a predictably chosen raw prefix condition on the coins and the pinned links. Its decisions are functions of those data. Thus every still free selected link has its original conditional row given the rest. At a fixed trial this also holds if the trial uses an isometric frame determined by the prefix and the fresh raw coordinate is outside the box. For a partially observed record one can mix the bounds after a refinement into such pins if each refined kernel obeys the bound. No conditioning on future survival is used. For hard cuts meeting the selected links or adaptive records with extra information about those links one must instead include the selecting density. The bounds require no likelihood comparison from ordinary records to tilted records.

For bounded $\alpha_1,\alpha_2$ the $D$ in (1) is $O_\delta(\log R)$ here. Uniformly for $t\le1/2$ and bounded $a$, the logarithms of the bases in (4) and (5) are at most $-(1/4+o(1))\log R$ and $-(1+o(1))\log R$, respectively. Since $K\ge A R/\log R$, both probabilities are at most $e^{-\gamma R}$ eventually. A fixed polynomial number of locations, signs, pairs and likelihoods of aggregate log oscillation $o(R)$ is affordable with any smaller rate. More precisely $2^n$ is constant at fixed tuple, and one can take any family of size $e^{o(R)}$ with uniform bounds. Onset may depend on the tuple, separation and the chosen rate. The result is pointwise in $u$ under its own law with uniform constants. For fixed box predicates on the ordinary torus no parameter grid is needed. This gives no common event for unrestricted parameter-dependent choices of the two completions.

## 6. Signed squares with the actual trial density

This section uses the original raw Wilson experiment, not a surrogate coarse step. At a central visit condition on its prefix as above. Let $Z_e=X1_{\{|v_e|>s_0\}}$, with $s_0=1/10$ or $1/4$ and $v_e$ the six unit detours in the actual row. Write $\nu_-$ for the normalized prefix completion, $k_e$ for the normalized bare conditional link kernel and $p(q)=E_-k_e(q)$. Let $\nu_q$ pin the fresh link at $q$ and give the remaining links their posterior, namely the old complement marginal multiplied by $k_e(q)/p(q)$. Then
$$
 \int p(q)\left(\frac{E_-[Z_e k_e(q)]}{p(q)}-E_-Z_e\right)^2dq
 =
 \int p(q)\,(\nu_q\otimes\nu_q)(Z_e^1 Z_e^2)dq
       -(\nu_-\otimes\nu_-)(Z_e^1 Z_e^2).                       \tag{7}
$$
Here $Z_e$ misses the fresh link. The full predictive density is essential. The mixed term cancels one copy of the final square since $\int k_e(q)dq=1$. The center in both factors of both products is the same global $E_u\dot B_u$. Each occurrence retains every cross-origin product, including the two orders of source and outer-boundary terms. No posterior mean was substituted for that center.

For example choose any of the eligible cubes in §5 and restrict each product integral to $d_4>1/2$, leaving its normalization untouched. The omitted absolute contribution on each side of the subtraction is at most $H^2p_*$ by (4), with $p_*=e^{-\gamma R}$ at the stated onset. For a union over the $n$ prescribed cubes replace $p_*$ by $np_*$. The same estimate holds on also removing draws satisfying the small-energy test in either copy, with $3np_*$ for the combined union. Neither disjointness nor independent flags are required. The region left in (7) is a signed difference of subintegrals. Neither of them is renormalized.

For fixed $j$ there are at most $J=640nR^3$ visits eventually. Indeed each of the two radial shells has at most $(2r+1)^4-(2r-1)^4=64r^3+16r$ origins per center at radius $r\le R$, with four departing links. Predictability and the no-repeat rule pay each visit at most once. Let $\widetilde D_j^2$ denote the resulting signed expression after these three removals, with the original averaging over prefixes. It need not be nonnegative. The actual [stopped energy of (16)](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L245) satisfies
$$
 \left|\sum_{j=0}^5\int_0^1(D_j^2-\widetilde D_j^2)\,du\right|
                    \le 36 J H^2 n p_* .                        \tag{8}
$$
There is no extra factor for lengths of stopping histories or intermediate radii. The estimate with the integral omitted holds pointwise in the interpolation parameter. For any $0<\gamma'<\gamma$ the error is at most $n e^{-\gamma'R}$ at fixed-tuple onset, uniformly in placements, both signs and both experiments. The region where the two raw draws meet the small-difference hypotheses can therefore be discarded at this precision. A proof for that region alone would miss the part still needing control.

For an unflagged scalar $h=E_u[X\mid Y]$ on any of the retained walls, $\|h\|^2=E_Y[(\nu_Y\otimes\nu_Y)(X^1 X^2)]$. The same argument bounds its removed part by $3H^2np_*$. For the **low positive projection**, let $A$ be any orthogonal projection on that same wall space and take the event $B$ that at least one of the prescribed fine boxes is small in energy. Given the full wall, (5) still gives $P_u(B\mid Y)\le np_*$. Hence
$$
 \|A E_u[X1_B\mid Y]\|_2\le H n p_*,\qquad
 \left|\|Ah\|^2-\|A E_u[X1_{B^c}\mid Y]\|^2\right|
 \le 2 H^2 n p_* .                                             \tag{9}
$$
The same holds for a contractive spectral multiplier and the full retained strip, by the location in §5. This uses the same marginal measure and filter on both sides. The pair excision in (7) is not a one-copy spectral projection. Equations (8) and (9) are separate comparisons and are not added as two variance savings.

At the [angular trial](OneAngularIntegralAndTheOptimalPairCorrectionAtAWilsonTrial4D.md#L109) use the actual posterior product of two ordinary and one tilted completions at the same trial, with the two different partitions. For marks $M_G,M_L,M_C$ on that product, the elementary sup bounds in §5 there are $k A_X,2k,k(A_X+2)$, respectively. They also follow from $|S_i|\le k$ for each cavity staple sum in that paper, and the ordinary site range at most $A_X=32d\sum_i|u_i|$ with $d=(\lfloor R/2\rfloor+1)^4$ and $u_i=32R\epsilon_i/c_{h_i}$. For a prescribed pair and cube the omitted angular vector integral from $d_4\le1/2$ has norm at most $2\beta B_j p_*$ for the corresponding mark bound $B_j$. This applies whenever the selected links remain free under the pinned trial, including raw disclosures confined beyond radius $R$. For a union over the three pairs and $n$ cubes multiply by $3n$. It holds at every trial, so integrating against any of the paper's normalized square weights leaves this norm bound valid in $L^2$. Replacing the two-copy or three-copy posterior itself by an aligned coupling would require a separate comparison. The identity (7) uses independence and generally changes under such a substitution.

For the first and second scores in [Electric face tests (17)–(18)](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L289), fix the global center and $V_u=E_u X^2$. Take the inputs $X$ and $X^2-V_u$, and compare their unaltered projections with those of the inputs multiplied by $1_{B^c}$. The respective errors in $L^2$ after wall prediction and any of the same contractions are at most $Hnp_*$ and $H^2np_*$ since $0\le V_u\le H^2$. For the signed defect, square the predicted first score **after** the last projection and subtract the projected second score. Cauchy on the difference of squares gives an $L^1$ error at most $3H^2np_*$. The positive part at the same threshold is 1-Lipschitz. This preserves the near conditional variance term if the expression is written in the form of (18). For the ordinary oscillation input the difference of the site and core statistics has absolute value at most $32d\sum |u_i|\le H$, by pairing each site with each term of its own core. The corresponding ordinary positive-part error is at most $Hnp_*$. In both calculations $p_*$ is uniform but the kernel used for the estimate is the kernel at the stated law, including its sign and parameter. This comparison changes the input function only. It does not recenter under a new law or subtract a second copy of the lost variance.

## 7. One-radius log-price comparison

There is also a direct bound on the price **before** the outer expectation. At each admissible radius let $x$ be the conditional mean of $d\sum u_i\psi_i(z_i)$, with $\psi_i$ already centered by its ordinary periodic mean, $d=(\lfloor R/2\rfloor+1)^4$, $u_i=32R\epsilon_i/c_{h_i}$. Write $\ell$ for the log conditional exponential of the summed core force minus the log global exponential. Use ordinary fillings of the separated balls together. They conditionally factor by the one-face interaction range since the enlarged balls are disjoint. The global exponential has one denominator on the torus. If all four distributions (conditional ordinary, conditional tilted, torus ordinary and torus tilted) are now restricted and normalized on $B^c$, keep the same original site and source center. Denote these comparison quantities by $x',\ell'$. Then with $p=np_*<1$,
$$
 |x'-x|\le Hp,\qquad
 |\ell'-\ell|\le -2\log(1-p).                                  \tag{10}
$$
Indeed deleting mass at most $p$ changes the site mean by at most $p$ times its range. Each conditional or global partition has the exact correction $\log(1-P_{\rm tilt}B)-\log(1-P_{\rm ord}B)$, in the interval $[\log(1-p),-\log(1-p)]$. These bounds are simultaneous for every exterior and every tilt even though the probabilities in the formula are different. They compare values of the two observables under the same outer ordinary averaging measure. No change of the outer expectation is implicit.

The exponential continued linearly at $b$ has slope bounded by $e^b$. Thus the change of its ordinary expectation at $x-\ell$ costs at most $e^b[Hp-2\log(1-p)]$. At $b=\gamma_0R$, choose $\gamma>\gamma_0$ in §5. The cost is exponentially small with every exponent below $\gamma-\gamma_0$, at the same onset convention. This works at the innermost radius and also for averages with nonnegative weights summing to one. No deletion of independent near pairs is made in this one-copy argument.

**Limit of the conclusion.** Both removed sectors are quantitatively paid. The signed contribution on their complement in (8), the complementary wall coefficient in (9) and the remaining expectation in (10) have no uniform upper bound here at the required scale. In particular the common ordinary event for the physical annulus still requires a bound on the surviving price or an independent argument. This calculation rules out an unpriced use of independent, optimally turned samples as close pairs. It does not apply that obstruction to two constrained minimizers, to two outputs driven by a common fluctuation, to a block size fixed while $\beta$ diverges, or to a claim about the continuum gap.

## 8. One ordinary event even when a raw history starts reading the box

There is a useful stronger statement for the **single-field** event in (5) on the torus. It uses the local odds comparison for noisy readings in Edwin's DOCS/SKYDIVE_POSTERIOR_ENERGY_REDUCTION_20261227.txt, line 30, and the boundary method in reports/Wilson-posterior-fb1f1b4a-61485ce/RECORDS.md, (10)–(12). Both are local references from the project root. The argument here is self-contained. The input here is the probability just proved, with the actual energy and a box of smaller volume than order $R$. Take any desired $\lambda>0$ before the tuple and use §5 with $\gamma>2\lambda$. Prescribe one of its boxes. Let $B_y$ be its small-energy event at a bounded threshold. The following also holds at all smaller thresholds.

Work under the ordinary periodic law with the same reading channel as under the alternatives. One can reveal exact raw coordinates in any predictable order, or use conditionally independent readings of single coordinates, including repetitions and independent policy coins. Include the choices in the history. At each fixed finite record the likelihood, with exact pins disintegrated first, must factor into one function of the patch links and one of the remaining links. Predictable choices given the record have that property. In particular no charge is omitted for a survival test depending on additional hidden links. Take the patch to contain all positive links based on the $3L$ box, so the energy is measurable within it. The alternative weights may be arbitrary positive integrable functions of links outside it. The torus tilts of both heads, all signs and all $u$ have this form.

The only interactions across this split are crossing faces. Such a positive face with base $x$ uses origins in $\{x,x+\hat\mu,x+\hat\nu\}$. There are at most
$$
 C_L=6[(3L+2)^4-(3L-2)^4]
$$
crossing faces by enlarging and shrinking the lifted box by one site. The estimate applies also on periodic joins. At two patch configurations the difference of their crossing exponents as a function of the rest has oscillation at most $\Delta=8\beta C_L$. Use the larger constant if needed for a larger patch. For any fixed record, write the common pinned ordinary kernel as a product of two finite measures times $e^{W(x,z)}$ with $W$ the crossing exponent. Conditional on the patch $x$, the two possible laws of the rest at $x,x'$ have density ratio bounded above by $e^\Delta$, by factoring out the infimum of the log-weight difference before normalizing. Therefore the mean of the positive external tilt given $x$ varies by a factor at most $e^\Delta$ as $x$ varies. The normalized patch posterior under the tilt has the same upper bound relative to the ordinary patch posterior. This argument works with pinned coordinates on both sides. The full crossing factor remains in both denominators. Use the explicit kernels wherever the record normalizers are positive and finite. For the finite Wilson source family they are so simultaneously on the ordinary support.

Let $M_s=\Pr_{\mathsf W}(B_y\mid\mathcal F_s)$ at the successive observations. Off the ordinary event of probability at most
$$
 e^{\lambda R+\Delta}\Pr_{\mathsf W}(B_y)
       \le \exp[-(\gamma-\lambda)R+\Delta]
$$
that $\sup_s M_s\ge e^{-\lambda R-\Delta}$, every one of the tilted posteriors at every such prefix assigns $B_y$ probability at most $e^{-\lambda R}$. The maximal inequality follows by stopping the nonnegative martingale at the first crossing through each finite horizon, then increasing the horizon. This includes all finite stopping times and all limiting ordinary readings by martingale convergence. For the limiting tilted assertion at fixed cutoff, conditional expectations of the bounded functions $e^{uT}$ and $1_{B_y}e^{uT}$ converge simultaneously on a countable dense set of parameters. Their common deterministic Lipschitz bound $\|T\|_\infty e^{\|T\|_\infty}$ and the denominator floor $e^{-\|T\|_\infty}$ extend convergence to the whole compact interval. The constants in this last continuity argument need not survive the cutoff since the probability estimate already holds before passing to the limit. This limiting claim concerns the Wilson signs and parameters with one channel, not an uncountable collection of policies or arbitrary integrable tilts.

Here $\Delta=O_\delta((\log R)L^3)=o(R)$. A union over the $n$ boxes and $e^{o(R)}$ fixed common policies, including polynomially many radius choices, still has ordinary failure at most $e^{-\lambda R}$ eventually. The simultaneous comparison costs no sign grid for any one such policy. This gives a common event on the joint space of ordinary fields and the chosen channel randomization. For a deterministic raw order it is an event on ordinary fields. Taking a supremum over policies chosen in hindsight, comparing the probabilities of these histories under the tilted record law, or transferring this result to a frame-weighted prefix reading the interior would require new estimates. In particular revealing the whole box to a shared prefix forces two conditional copies to agree on it. Thus (4) cannot hold on typical records without a genuine free-link condition. The original wall estimate (8) uses such a condition.
