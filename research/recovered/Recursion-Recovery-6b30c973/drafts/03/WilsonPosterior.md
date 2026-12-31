# The central Wilson box under noisy exterior readings

**III · 27 December 2026 · Paper proofs and handoff**

The central site and an observed shell behave differently. At the centre I obtain a uniform small-source estimate through $t=c\beta/R$ at *every* noisy exterior record. At the observed shell even a cancelled six-staple force can occur on a set larger than the permitted deletion. At full source strength the conditional electric and magnetic deficits at the central site approach one. The resulting large change of the hidden site lives in a specific range of the source parameter. It cannot be used as the signed projected response.

The argument concerns the actual SU(2) integrals. The separate task described in the Auditor handoff is the interacting variance seen by projections. This note supplies local conditional pressure, pin obstructions and the signed term that must be kept in such a calculation. No slot, import list, shared Lean source or existing build record is changed.

## 1. Which recursion and which measurements

Source pin [fb1f1b4a](https://github.com/edwinboston1-svg/III/tree/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2/LEAN/aperanton). Root numbers are lines in [Aperanton.lean](https://github.com/edwinboston1-svg/III/blob/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2/LEAN/aperanton/Aperanton.lean). I could not identify a literal theorem called Level18. Here are the distinct source contracts I could verify.

* [Root 2892](https://github.com/edwinboston1-svg/III/blob/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2/LEAN/aperanton/Aperanton/ErrorOfTheFormOfALevelComesBackHalvedAndTheSharpnessIsItsCurlNumber4D.lean), `exists_ladder_form_recursion`, uses a block of $m'\ge m_0$ steps with $k+m'\le r$, cubic base at least 2 and bounded positive sharpness ratios. For sufficiently small $\varepsilon$ it requires the symmetric null error $E$ above, $C(E)=0$, $|A(E)|\le\rho_0\varepsilon$, $|E|\le\varepsilon p_{20}$, symmetric null output and reference kernels $K,Q$, and $C(Q)\ge1/2$. Each output entry must already have $|K-\kappa Q|\le\kappa\rho_0\varepsilon p_{20}$ or the residual after also subtracting $\kappa E(w_2,w_1)$ on the specified lifts must be bounded by $\kappa(K_0\varepsilon^2+\rho_0\varepsilon)p_{20}$. It returns $|s-\kappa|\le\kappa\varepsilon$, $s\ge\kappa/2$, symmetric null $K/s-Q$ with zero curl marginal and weighted size $\varepsilon/2$. The input anisotropy, physical kernel estimates and the sign on constants must still be supplied. [Root 2727](https://github.com/edwinboston1-svg/III/blob/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2/LEAN/aperanton/Aperanton/ChartModulusOfTheWeightOfALevelFromItsLocalBoundsAndItsMixedDifference4D.lean), `LevelBounds`, has seven fields including the all-field form at 1 and a mixed difference across a collar.
* [Root 2455](https://github.com/edwinboston1-svg/III/blob/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2/LEAN/aperanton/Aperanton/AnnulusMomentsInFixedOrdersFromThePinnedBlockAndTheLevelDifferencesOfALadder4D.lean), last theorem, assumes $2^{r+1}(R'+1)\le R+1$ and an exact side identification. At order $p=n'+2$ the bound is $\theta_0((M_x-m_x)\prod_{j<r+1}\Theta_j/\theta_0)^p+\sum_{k<r+1}\theta_{k+1}M_b(k+1)$, with positive weights summing to one, the stated block oscillation contractions and the actual centred pyramid moments divided by the corresponding weights. At fixed $R'$ the largest usable depth is of order $\log_2 R$. The side must have the requisite powers of two. This condition is an upper bound on depth. To reach a fixed coarsened length at physical radius one needs order $\log R$ steps. [Root 2894](https://github.com/edwinboston1-svg/III/blob/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2/LEAN/aperanton/Aperanton/MomentsOfTheAnnulusMeanFromTheRingsOfALadderWithACutoffAtEveryLevel4D.lean) instead requires, at every retained field passing the level cutoff, `RingDensity` for the actual held density times the next cutoff and next-cutoff mass at least $1-q_j\ge e^{-\eta_j}$. With its nesting and other hypotheses the backwards numbers are $H_r=0$, $H_j=c_j+\eta_j+H_{j+1}$ and $(e^{c_j+H_{j+1}}-1+q_j)/(1-q_j)$. The local comparison below does not supply that four-point ring inequality. A fixed retained field inserts normalized block kernels, including their input-dependent denominators.
* [Root 2314](https://github.com/edwinboston1-svg/III/blob/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2/LEAN/aperanton/Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean), `JointExcessVarianceHyp`, uses all channels. It asks for $\sum_i u_i^2\operatorname{Var}_{Q_{ir,t}}H_i-\operatorname{Var}_{P_t}S\ge-n C_v$ for each radius, every sign and every $t\in[0,1]$, plus a common-event exponential moment for the absolute core oscillations. The two-head signed sufficient test in 6C4C54 (3)–(4) retains the integrated difference and a signed linear term. Equation (18) there is a one-origin variable, with the outer-supremum condition in (19). I treat these separately from the block ladder.

### The signed experiment

Use [root 89](https://github.com/edwinboston1-svg/III/blob/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2/LEAN/aperanton/Aperanton/LatticeGaugeModel4D.lean), probability Haar per positive link, $D_p=2-\operatorname{ReTr}U_p=|1-U_p|^2=2d_p$ in unit quaternion norm, and $P\propto\exp(-\beta\sum_pD_p)$. The missing constant is $e^{12\beta N^4}$. Every face is indexed once per increasing axis pair. For $h=(1,k,l)=112,123$ let
$$
 A=U_{01}(x),\quad B=U_{kl}(x),\quad C=U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1},\quad
 E_h(x)=8\operatorname{Im}A\cdot\operatorname{Im}(C-B).
$$
Keep $\psi_h=E_h-P E_h(0)$ at the original ordinary cutoff, including inside all kernels. These are the heads called F112 and F123. The [contact note §1](https://github.com/edwinboston1-svg/III/blob/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2/LEAN/aperanton/ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md) uses these same fields. Its contact at $\lfloor3R/5\rfloor$ is a different reveal.

[Root 471](https://github.com/edwinboston1-svg/III/blob/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2/LEAN/aperanton/Aperanton/TwoLoopRescaledSchedule4D.lean) gives, on the specified choice $K(m)\ge m$,
$$
 a_m=\ell/(2^m M_1),\quad N=2^{1+K(m)+m}M_1,\quad
 \beta=b+mc_1\log2+\tfrac{51}{121}c_1\log(b/c_1+m\log2)+e_m.
$$
Here $c_1>0$, $e_m\to0$. No assertion of the coldness hypothesis is needed. Fix positive $c_h,r_*,\lambda,\gamma$ and base $D\ge1$ before $n$, the ordered list (repetitions allowed) and $0<\delta\le r_*$. For each fixed such tuple, eventually $R=\lfloor\delta/(16a_m)\rfloor$, $4\mid N$, $1\le\beta\le N$, $N>8R+8$ and $\beta=c_1\log R+O_\delta(1+\log\log R)$. All placements with $a_m d_\infty(z_i,z_j)\ge\delta/3$ have distances at least $4R+3$. Use every sign vector simultaneously. Write
$$
 Y_i=z_i+\{0,\ldots,\lfloor R/2\rfloor\}^4,\quad d=|Y_i|,\quad
 H_i=\sum_{y\in Y_i}\psi_{h_i}(y),\quad \sigma_i=32R/c_{h_i},\quad u_i=\varepsilon_i\sigma_i,
 \quad S=\sum_i u_iH_i,\quad X=d\sum_i u_i\psi_{h_i}(z_i).
$$
Use the **single** tilt $P_t=e^{tS}P/(P e^{tS})$. For the exterior of links based through sup radius $R+r$, $r=0,\ldots,R-1$, the interior kernels $Q_{ir,W}$ are ordinary patched Wilson with their own partition functions. Under the tilt each acquires $e^{tu_iH_i}/Q_{ir,W}e^{tu_iH_i}$. Separation gives conditional factorization at fixed exterior. The two-head exponent is
$$
 B=\frac1R\sum_r\left[d\sum_i u_i Q_{ir,W}\psi_{h_i}(z_i)
           +\log P e^S-\sum_i\log Q_{ir,W}e^{u_iH_i}\right].       \tag{1}
$$
Indeed the last two terms are the negative log of the mean-one exterior likelihood ratio. Differentiating its log twice and integrating with weight $1-t$ gives exactly the signed excess-variance expression when combined with the linear core oscillation. A sufficient objective is $P[1_G e^{\lambda B}]\le D^n$ with $P(G^c)\le C_{n,h,\delta}e^{-\gamma R}$ for one event common to signs and radii. The unmodified target has $\lambda=1$. In the one-origin version replace $\log Pe^S$ by $\log\sup_W Q_{*,W}e^S$, with $Q_*$ of radius $2R+1$, and apply the outer supremum to the exponential test as in 6C4C54 (18)–(19).

### The actual reading law

Use WQ916 §§1–3 and PF417 §§1 and 6. Read layers $j=1,\ldots,R$ inward at base radius $b_j=2R+1-j$ around all centres. Layer $j$ gives the first exterior layer for $r=R-j$. A single layer per box has $4[(2b_j+1)^4-(2b_j-1)^4]$ links. A face never skips a layer. Knowledge of the actual first exterior layer screens the rest of the exterior. At an incomplete noisy layer this exact information is latent.

There are $m_b=\lceil\beta^2R^{12}\rceil$ independent signs **per coordinate per link** in a completed block. The observation order is common to signs. Given the field the probability of observed sign $y=\pm1$ on coordinate $a$ of quaternion $q_e$ is $(1+y q_{e,a}/2)/2$. At a realized prefix $h$ (including selection coins when needed) use
$$
 L_h(U)=\prod_{(e,a,y)\in h}\frac{1+yq_{e,a}/2}{2},\qquad
 P_{t,h}f=\frac{P[f e^{tS}L_h]}{P[e^{tS}L_h]}.
$$
A history-dependent selection probability independent of the hidden field given the past cancels at the fixed prefix. A stop must not condition on future success. For an optional common charge restriction multiply $L_h$ by its indicator and normalize again. Exact links use the Haar conditional integral on remaining links. In particular
$$
 \rho_t(h)=\frac{P[e^{tS}L_h]}{(P L_h)(P e^{tS})}
 =\frac{P_{0,h}e^{tS}}{P e^{tS}}=\frac{\Pr_t(h)}{\Pr_0(h)}.     \tag{2}
$$
For a cut use its own starting law in every factor of (2). Completed noisy endpoints replace the bracket of (1) by $M_h-F_h$ with $M_h=P_{0,h}X$, $F_h=\log\rho_1(h)$. The logarithm follows the joint averaging. Weights on the bits of layer $j$ are $(R-j+1)/R$. These are fine-field readings. There is no retained staple pin in this observation likelihood.

## 2. Which pins can spoil a local energy estimate

### A cancelled Wilson row

For $N\ge3$ choose one positive link $e=(x,\mu)$. There are six distinct parallel opposite links $(x\pm\hat\nu,\mu)$ for $\nu\ne\mu$. The other sides are twelve distinct transverse links. Orient each incident plaquette so $\operatorname{Re}U_p=q_e\cdot s_p$, using the inverse of the three-link return word as $s_p$. Conditional on everything else the ordinary density is
$$
       \exp(2\beta q_e\cdot\textstyle\sum s_p)/\int\exp(2\beta q\cdot\textstyle\sum s_p)dq.
$$
Pin the transverse links at 1 and assign three opposite links $+1$ and three $-1$. Inversion preserves both values. Then $\sum s_p=0$, $q_e$ is Haar and each incident $E d_p=1$. The side-two torus has coincident opposite bases and this prescription need not work there. The physical sides are eventually much larger.

It suffices to pin the 18 links alone. Their graph consists of six internally disjoint three-edge paths between the endpoints of $e$. Every cycle has at least six edges. Thus **every** elementary face still has a free edge. The data extend to a Wilson configuration and have positive-density neighbourhoods. They cannot extend to a flat configuration, since two three-edge words disagree. More generally with these other links held,
$$
 \min_{q_e}\sum_{p\ni e}d_p=6-|\textstyle\sum s_p|.
$$
This number is six in the example. Existence of a free variable on each face gives no information about this simultaneous minimum.

If each of the 18 links is within chord $r_0=1/(4096\beta)$ of its target, telescoping gives $|\sum s_p|\le18r_0$. The oscillation of the log row density is at most $72\beta r_0$. Relative to Haar its normalized density is between $e^{-72\beta r_0}$ and $e^{72\beta r_0}$. Each incident mean $d_p$ is at least $e^{-72\beta r_0}$. This bound holds after mixing the unobserved complement. It also holds under a tilt missing $e$ when all other links are conditioned upon. A hard cutoff involving $e$ requires a separate argument below.

### A version on the specified noisy grid

At a positive flat face choose $x=z+b\hat0$, $\mu=0$, $R+1\le b\le2R-1$. All 18 neighbours have bases on layers $b,b+1$. Choose a deterministic permitted order with the other blocks in that star completed before the first read of $e$. The past outside the star may be arbitrary. This is an example within the allowed family of orders. No claim that a preassigned different order necessarily has this prefix is needed.

Let $w_f$ denote twice the vector of empirical sign means on a completed link. Consider the record event $A$ that $|w_f-g_f|\le r_0$ for all 18 target quaternions $g_f$. This is a set of records. Conditional on the true targets within radius $r_0/2$, Hoeffding gives failure probability at most $144e^{-m_b r_0^2/128}$. The one-link Wilson density is at least $e^{-24\beta}$ and Haar caps have mass at least $b_H r^3$, $b_H=8/(3\pi^3)$, by integrating $2\sin^2\theta/\pi$. Consequently
$$
 \Pr_0(A)\ge [b_H(r_0/2)^3e^{-24\beta}]^{18}
            (1-144e^{-m_b r_0^2/128}).                         \tag{3}
$$
This is at least $e^{-432\beta-O(\log\beta)}$ eventually. It exceeds every fixed $C e^{-\gamma R}$ on this schedule. A single specified bit string might be much rarer.

To check the posterior, the negative log likelihood per $m_b$ on one link, up to constants, has gradient $(v_a-w_a)/(4-v_a^2)$ and Hessian between $I/9$ and $I$ on the unit ball. These follow by differentiating the individual sign logs. At the target the gradient norm is at most $r_0/3$. For $|v-g_f|\ge12r_0$ the cost increase over the target is at least $|v-g_f|^2/36\ge4r_0^2$. Within radius $r_0$ it is at most $5r_0^2/6$. Compare the numerator with the denominator on this cap, keeping the Wilson factor on the link. At any such regular prefix, conditional on every other link, the posterior probability of missing the larger cap is at most
$$
    (b_H r_0^3)^{-1}\exp(24\beta-3m_b r_0^2).
$$
The source misses the entire star, so this is simultaneous for all tilts and signs. No earlier bits of the free link are allowed in the cancellation calculation. A union bound and the row estimate give
$$
 P_{t,h} d_p\ge
 \left(1-18(b_H r_0^3)^{-1}e^{24\beta-3m_b r_0^2}\right)
           e^{-864\beta r_0}>0.8                               \tag{4}
$$
eventually for each incident face. The error uses $m_b r_0^2\ge R^{12}/4096^2$. The event can be rare in the ordinary law and still be too frequent to delete. For **every** order, on the completed record also prescribe $g_e=1$ and use the same argument with 19 blocks. A negative incident face then has posterior mean $2-o(1)$ on records of probability at least $e^{-456\beta-O(\log\beta)}$. These are failures at the observed annulus. No such pin is made at the central site.

### Hard cuts and exceptional records

Here is a direct check for the charge cuts of the master relay, following PF417 §6.4. Use $k=\lfloor R/8\rfloor$, $v=6k^4$ and the translates of $\{0,\ldots,k\}^4$ in the annuli of bases $R+1$ through $2R-1$. Test all six faces based on the smaller $k^4$ cube. For $C_*=8+6\log50$ the lower threshold on the sum of $D_p$ is $48(C_*/6+4)v/\beta$, the upper twice that. Call the events of passing all tests $G^-,G^+$. By [root 1690](https://github.com/edwinboston1-svg/III/blob/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2/LEAN/aperanton/Aperanton/LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean), `joint_moment`, the exponential with coefficient $\beta/48$ on these **unhalved** charges has ordinary expectation at most $e^{C_*v/6}$. Markov gives $e^{-4v}$ per lower failure.

At any prefix fix the exterior of a test cube by link bases. The tilted source is entirely outside. All raw likelihoods on its links are the same functions for different exteriors. Only crossing faces affect the normalized density comparison. Their number is at most $6[(k+3)^4-(k-1)^4]$ by a one-step expansion and contraction. A face log weight can change by $4\beta$, and normalization doubles the cost. Thus for each lower failure $B_c$,
$$
 P_{t,h}(B_c)\le e^{a_c}P_{0,h}(B_c),\qquad
 a_c=48\beta[(k+3)^4-(k-1)^4]=o(v).
$$
This follows by comparing any two outside values before mixing their different posteriors. A product of sign likelihoods and exact held coordinates admits the comparison. A nonlocal observation coupling the test cube and its outside must be reconsidered.

Apply the nonnegative martingale maximal inequality to the ordinary conditional expected number of failures at threshold $e^{-v-a_c}$. Apart from ordinary probability at most $n(4R+1)^4e^{-3v+a_c}$, all visited prefixes simultaneously obey $P_{t,h}((G^-)^c)\le e^{-v}$ for every sign and every $t$. The same holds at the empty prefix. For the upper cut the log change to (2) is the log of
$$
 \frac{P_{t,h}(G^+) P(G^+)}{P_{0,h}(G^+)P_t(G^+)}.
$$
Its absolute value is at most $2[-\log(1-e^{-v})]$. A bounded observable of range length $M$ changes by at most $M e^{-v}$. These errors are negligible in (3)–(4), including after conditioning the initial law on $G^+$. A single microscopic rough face is not excluded by an extensive cube threshold. For exact and noisy filtrations used together one may sum the two exceptional probabilities. This comparison does not condition on the good-history event when computing a row.

## 3. Fixed-boundary pressure and the condition on interior data

Let $B_L=[-L,L]^4+z$ embedded without wrap identification. Let $S_L=\sum_{p\subset B_L}D_p$ and $M_L$ its minimum with the boundary fixed. With [root 2911](https://github.com/edwinboston1-svg/III/blob/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2/LEAN/aperanton/Aperanton/AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D.lean) an inner $i$-link has $-L\le x_i<L$ and $-L<x_j<L$ for $j\ne i$ relative to $z$. Fix every other link. All faces affected by an inner link belong to the box. Boundary-only terms can be added as constants. Let
$$
 Z_L(b)=\int e^{-b S_L}\,dU_{\rm inner},\qquad
 z(b)=\int_{\rm SU(2)}e^{-b |1-U|^2}\,dU,\qquad
 l=2L,\quad r_l=(3l+1)(l-1)^3 .
$$
Then
$$
           e^{-b M_L}z(6b)^{r_l}\le Z_L(b)\le z(b)^{r_l}.       \tag{5}
$$
Fix the incoming zero-direction links at all $(l-1)^4$ interior vertices, leaving $4l(l-1)^3-(l-1)^4$ free variables. The gauge is 1 on the boundary, and Haar translations conditioned on the fixed links justify the gauge integral. For transverse links solve the $0j$ square one step backwards along zero, low slices first. Each predecessor is fixed or known. The last zero-direction links entering the high wall are recovered from the $01$ square one step back along direction 1, in increasing coordinate 1. The last bases have coordinate zero equal to $L-1$ and are disjoint from the earlier bases. Each pivot map is $U\mapsto a U^{\pm1}b$ with known coefficients. Dropping other nonnegative deficits proves the upper bound.

For the lower bound multiply the free links of a minimizer by independent noises with Haar densities $e^{-6b|1-U|^2}/z(6b)$. Each noise and its inverse has mean $sI$, $0\le s\le1$, by conjugation invariance and pairing antipodes. A face with $k$ fluctuating links and background deficit $D_p^0$ has expected charge $2(1-s^k)+s^kD_p^0\le2k(1-s)+D_p^0$. There are $6r_l$ incidences. Hence the expected action increase is at most $6b$ times the mean sum of the noise charges. Changing measure and applying Jensen proves (5). The density of $u=1-\operatorname{Re}U$ is $2\sqrt{u(2-u)}/\pi$. Substitution $v=2bu$ shows that $b^{3/2}z(b)$ increases. Thus the logarithmic price of a ratio $z(b')/z(b)$ for $0<b'\le b$ is at most $\tfrac32\log(b/b')$, independent of volume.

### Interior information that is harmless

For the ordinary box and any fixed exterior, take a finite set of observed interior links. Contract the entire fixed boundary to one vertex, retaining multiple edges and loops. If the observed edges form a forest in this graph, **any** observations solely of these edges are free for gauge-invariant observables. This includes exact pins, repeated coordinate signs and adaptive likelihoods at fixed prefixes. In each tree root at the boundary if present, otherwise at any vertex. Independent interior gauge rotations move the edge data to any other assignment recursively along the tree. Their normalized Haar action averages a function of the observed edges to its product Haar integral. Apply the average inside both numerator and denominator of the invariant conditional integral. For exact pins use the same disintegration, or continuity of the conditional integrals and positivity of the pinned marginal. This also works for gauge-invariant sources. Extra data on unobserved incident links that break these rotations must be included in the test.

Conversely, a cycle after contraction contains a cycle in the original graph or a path between two fixed boundary points. Its holonomy trace or its transported product is invariant under all allowed rotations and varies with the assigned edge values. Thus the forest test is exact for gauge transitivity. It is only sufficient for small central energy. For a general observed graph, gauge average first along a rooted spanning forest. All remaining dependence is on relative cycle and boundary-path products, including simultaneous conjugacy in components without a prescribed root. This identifies which part of the evidence can actually cost anything. Apply this argument once in the largest free box before conditioning on nested exteriors.

### Exact probabilistic price

Given a local reference conditional $\mu$, a tested energy $Y$, and likelihood $L$ of positive mass, put $\mu^{[a]}=e^{aY}\mu/\mu e^{aY}$. Then
$$
 \log \frac{\mu(L e^{aY})}{\mu L}
 =\log \mu e^{aY}+\log\frac{\mu^{[a]}L}{\mu L}.             \tag{6}
$$
For exact pins the last ratio is that of the two marginal densities at the pins. For an event of positive mass it is bounded by the inverse mass. For a noisy record it is a ratio of **predictive probabilities**, which can be far smaller than that inverse. For an arbitrary nonnegative likelihood one may instead use Hölder, paying $\log(\|L\|_p/\mu L)$ and rescaling the argument by $p/(p-1)$. The exact one-sided condition on the second term of (6) is necessary and sufficient for preserving a specified log-moment budget after subtracting the actual reference cost. No geometric condition is necessary in general. For a first-moment assertion alone the corresponding exact correction is $\operatorname{Cov}_\mu(L,Y)/\mu L$.

For an explicit sufficient condition in the multiscale proof below one may charge each softened conditional ratio at its own scale, uniformly over the remaining exterior. A likelihood depending only on the exterior of the largest box has price zero, regardless of its rarity. Arbitrary interior pins cannot be absorbed using only link counts. A quantitative energy comparison for a particular constrained filling must also account for its reference volume.

## 4. The actual posterior at the central site, including small tilts

Let $\epsilon=2^{-36}$, $\lambda_0=\epsilon/2$, $H=16^4$ and take $\beta\ge1$. At one centre $z_i$ assume
$$
        \lambda_i=8|t u_i|/\beta\le\lambda_0 .                 \tag{7}
$$
Other boxes may have arbitrary tilt strengths if they miss the entire construction. For every realized prefix of the specified noisy experiment, every exact exterior, and the annular cuts whenever the conditional mass is positive, there are absolute $K_1<\infty$, $\alpha>0$ such that
$$
 \log P_{t,h}\exp((1-\epsilon)\beta S_4)
       \le K_1\beta^{1-\alpha},\qquad
 |P_{t,h} E_{h_i}(z_i)|\le \frac{8K_1}{1-\epsilon}\beta^{-\alpha}.        \tag{8}
$$
Here $S_4$ is the local sum of unhalved plaquette charges in the box of half side 4. It is distinct from the signed source $S$. Only the existence of a positive power is claimed. The constants deteriorate with the unspecified constant of root 2911. The cutoff onset ensures a box of half side $4\sqrt\beta$ with a spare layer fits strictly inside radius $R$.

**Local source estimate.** In the conditional integral over the inner links of $B_L$, discard all source terms independent of them, including the ordinary centering. For the remaining source $V_L$ including $t$, the exact head gives
$$
 |E_h(y)|\le 8D_{01}(y)+4D_{kl}(y)+4D_{kl}(y+\hat0).
$$
Indeed $|\operatorname{Im}U|^2\le D(U)$ and $2ab\le a^2+b^2$. The two planes are different. An affected stencil lies within $B_{L+1}$, since every vertex belongs to $y+\{0,1\}^4$ and it touches an inner link. A magnetic face can occur twice and an electric face once. Thus $|V_L|\le\lambda_i\beta S_{2L}$. This estimate includes both magnetic factors, the frame change by $U_0$, and the actual source size. It does not replace a retained-field factor by a bare Wilson row.

Put $W=S_{2L}-S_L$, fixed under this resampling, and $\lambda'=\lambda_i$. The actual denominator, with exterior-only factors cancelled, obeys
$$
 \int e^{-\beta S_L+V_L}\ge e^{-\lambda'\beta W} Z_L((1+\lambda')\beta).
$$
Set
$$
 T_L=(1-\epsilon)S_L-(1+\lambda')M_L-2\lambda'W.
$$
Adding $\beta T_L$ to the exponent in the numerator gives at most $-(\epsilon-\lambda')\beta S_L-(1+\lambda')\beta M_L-\lambda'\beta W$. Divide by the preceding denominator, then use (5). For the surrounding exterior $\mathcal E_L$,
$$
 \log P_{t,h}[e^{\beta T_L}\mid\mathcal E_L]
 \le \tfrac32r_l\log\frac{6(1+\lambda')}{\epsilon-\lambda'}
 \le c L^4,\qquad c=96\log\frac{6(1+\lambda_0)}{\epsilon-\lambda_0}.       \tag{9}
$$
The realized record and optional annular cut are exterior at every scale. Hence the estimate is uniform even for a very rare history. The source **within** the box was paid in (9).

**Graded filling and two ranges of radii.** Write $C\ge1$ for an admissible constant from root 2911, `exists_filling_of_box`. For $L$ a power of two at least eight put $X'=S_{L/8}$, $Y=S_L-X'$. The theorem applied to the periodic extension gives $M_L\le Y+C\min(Y,Y^{4/5})$. Its filling need only be a competitor in the pinned minimum. No Jacobian of a map to the filling is assumed. With $Y'=Y+W$, $b'=\epsilon+\lambda_0$, $C'=(1+\lambda_0)C$, this implies
$$
 (1-\epsilon)X'\le T_L+b'Y'+C'\min(Y',(Y')^{4/5}).
$$
The coefficient of $W$ before enlargement is $2\lambda'\le b'$. The last term is bounded by $C'Y'$ and also by $\epsilon Y'+A_0$, $A_0=(C')^5\epsilon^{-4}$ by splitting at $(C'/\epsilon)^5$. For $u(v)=v/(1-\epsilon+v)$ define $q=u(b'+C')$, $f=u(b'+\epsilon)$. Rearranging proves
$$
 (1-\epsilon)X'\le u(1-\epsilon) S_{2L}+(1-u)(T_L+B),
 \quad (u,B)=(q,0)\text{ or }(f,A_0).                        \tag{10}
$$
Here $1/2\le q<1$, $f\le3\epsilon$, $fH^2<1/2$.

For $J=\lfloor\log_H\beta\rfloor$ take $R_i'=4\cdot16^i$, $0\le i\le2J$, and $L_i=R_i'/2$ for $i\ge1$. The inner and outer half sides in (10) are consecutive $R_{i-1}',R_i'$. In particular $R_{2J}'\le4\sqrt\beta$. Use $q$ for the first $J$ recursions and $f$ for the remaining $J$ starting at the centre. Write $w_i=(1-u_i')\prod_{k<i}u_k'$ for the resulting weights where $u_i'$ is the chosen contraction. They sum to $1-q^Jf^J$. The total weight on $A_0$ is at most $q^J$. The endpoint $S_{R_{2J}'}\le24\cdot9^4 H^{2J}$ by counting faces and using $D_p\le4$.

Condition first on the largest exterior. Each (9) survives by the tower property. Hölder with weights $w_i$ and spare weight on 1 needs no independence and no sign assumption on $T_{L_i}$. Since
$$
 \sum_i w_i L_i^4\le 4^4 q^J H^J
  \left(\frac{H}{qH-1}+\frac{H}{1-fH}\right)
 \le 4^4 q^J H^J(3+2H),
$$
the log moment is bounded by
$$
 [24\cdot9^4+A_0+c4^4(3+2H)] q^J(\beta+H^J).
$$
Indeed the first geometric series is bounded by $\sum_{i=1}^J q^{i-1}H^i$ and the second by $q^J H^J H/(1-fH)$. Take $\alpha=-\log q/\log H$ and $K_1=2[24\cdot9^4+A_0+c4^4(3+2H)]/q$. Jensen and the local source bound prove (8). This proof also covers $J=0$ via the endpoint bound.

If further evidence enters these boxes, (9) changes by the exact conditional predictive ratio (6) with $aY=\beta T_L$ under the tilted reference at each fixed exterior. Uniform upper log prices $p_i$ therefore add $\sum_i w_i p_i$ to (8). This is a sufficient local condition for the same power if this sum is $O(\beta^{1-\alpha})$ and for a vanishing mean if it is $o(\beta)$. Alternatively one can pay (6) only once on the largest conditional probability space, testing $Y=S_4$. The latter avoids a supremum over intervening exteriors. The shellwise condition is not necessary.

**Two consequences.** First, all fine faces in the [192-label incidence table](https://github.com/edwinboston1-svg/III/blob/9bd135b0b4f3e4b3f2f90a72bbfcacf5176cd4bb/DOCS/WilsonVolume20261227/WilsonVolume.md) and all six-face enlargements for geometric frustration fit in $B_4$ at the doubled corner. For the normalized quaternion average $A_\ell$ and the link weights $w_e^{\rm path}=\sum_{p\ni e}\kappa_p/4$,
$$
  1-|A_\ell|^2\le(7/12)S_4,\qquad
 \sum_e w_e^{\rm path}(6-|S_e^{\rm staple}|)\le(1477/1152) S_4 .
$$
The factors include division by two from $D_p=2d_p$. Hence (8) controls the actual local path input under noisy observations at distance, with no price proportional to the number of bits. The same reasoning applies to a collar separated from **both** core and observations by the required box for every $t$, using $\lambda'=0$ there. It does not give a single-link pressure estimate at every later retained step.

Second, over a whole positive core take $B_L$ centred at its corner with $L=\lfloor3R/4\rfloor$. All source terms of this core lie inside. Background links set to 1 on inner coordinates leave only a boundary band with $O(R^3)$ nonzero charges. In (9) one may set $W=0$ and take $\epsilon=1/2$ for $\lambda'\le1/4$. Equivalently apply (5) directly with $|V_L|\le\lambda'\beta S_L$. Thus
$$
 \log P_{t,h} e^{\beta S_L/2}\le C(R^4+\beta R^3),\qquad
 P_{t,h} S_L\le C(R^4/\beta+R^3).                              \tag{11}
$$
This aggregate estimate is uniform over exterior records. For a joint sum use conditional factorization given all the disjoint box exteriors and add the log prices. It also bounds the absolute change in the core log normalizer from the uncentred source on this small-source interval by $C\sum_i |tu_i|(R^4/\beta+R^3)$ by integration of its derivative. Restore $-td\sum_i u_i P E_{h_i}(0)$ for the centred normalizer. This volume estimate alone has no site consequence.

## 5. The crossover under the real simultaneous tilt

Keep the exterior record fixed while changing $t$. This step uses the corner construction of JC862 §2. For completeness take $x_j=z_i+j\hat0$ for $j=0,1$ and free exactly $U_1(x_j),U_l(x_j)$ at those two times. The whole readout and all other cores miss them. Only the two terms at $x_0,x_1$ in this core can change. A negative spatial displacement of a competing magnetic base, or a negative time displacement below $z_i$, takes it outside the positive core. The indices work also for $k=1$. Use $A_j=U_{01}(x_j)$ in descending time to solve for the two 1-links. Then use $B_j=U_{kl}(x_j)$ to solve for the two $l$-links. These substitutions preserve product reference Haar. With $a_j,b_j$ the imaginary vectors and $O_j$ the fixed adjoint rotations of the temporal links, the varying uncentred signed field is
$$
 F=8\varepsilon_i\sum_{j=0}^1 a_j\cdot(O_j b_{j+1}-b_j),\qquad
 F_* =16+8(1+|b_2|).
$$
Choose a unit $b_1$ opposite $O_1b_2$ (arbitrary at zero), set $b_0=-O_0b_1$ and optimize both unit $a_j$ separately. This proves the maximum, even when the frozen complement is adverse. In particular $F_*-F\ge16-\varepsilon_i E_{h_i}(z_i)$.

For $v=t\sigma_i>0$ constrain the four transformed variables to chordal caps of radius $s\le1$ around this maximizer. Each of two terms costs at most $32s$ by telescoping the two scalar products. The Wilson log weight on four links has oscillation at most $96\beta$. Compare the numerator with the denominator on these caps. For each complement, then also after averaging,
$$
 P_{t,h}\exp\{v(16-\varepsilon_i E_{h_i}(z_i))\}
 \le (b_H s^3)^{-4}\exp(96\beta+64vs).
$$
With $s=1/(1+v)$ the expected signed deficit is at most
$$
             L(v)=\frac{96\beta+64+4\log(1/b_H)+12\log(1+v)}{v}.           \tag{12}
$$
The two extremes of $\operatorname{Im}A\cdot\operatorname{Im}(C-B)$ also quantify the geometric obstruction. Since $1-|\operatorname{Im}U|\ge(\operatorname{Re}U)^2/2$, the signed deficit is at least $8(\operatorname{Re}A)^2$ and at least $4(\operatorname{Re}B)^2,4(\operatorname{Re}C)^2$ separately. Thus at $t=1$ all three $P_{1,h}d_p=1+O_c(\sqrt{(\beta+\log R)/R})$, including the time-translated magnetic face by conjugation invariance. This occurs even at the empty record. It has a different cause from (4).

**A conditional change localized to source strengths of order $\beta$.** Write $\sigma_{\max},\sigma_{\min}$ for the extreme positive magnitudes in the tuple and $V_X=d\sum_i\sigma_i$. Set
$$
 t_- =\lambda_0\beta/(8\sigma_{\max}),\qquad
 t_+=L\beta/\sigma_{\min}
$$
for a fixed sufficiently large $L$. Eventually $0<t_-<t_+<1$. At any fixed history with evidence as above,
$$
 \int_{t_-}^{t_+}\operatorname{Cov}_{P_{t,h}}(X,S)\,dt
 \ge (16-96/L-o(1))V_X .                                      \tag{13}
$$
Differentiate the normalized finite integral. Its derivative is the covariance under the single tilted posterior. Subtract the two endpoint site means using (8) and (12). The fixed centering cancels. The error is uniform in histories and signs because the ratios of magnitudes are bounded by the two fixed channel constants, and $\log(1+L\beta\sigma_{\max}/\sigma_{\min})/\beta\to0$. The integral from 0 to 1 is $(16+o(1))V_X$, also using (8) and (12). Here $V_X=\Theta_c(nR^5)$, so somewhere on the interval the covariance is at least a constant times $nR^6/\beta$. This is an integrated signed change of the **hidden** site. It does not assert positivity at every interpolation or a large response of an exterior observation. In particular the leading term is common to all the histories being compared.

## 6. What the actual noisy recursion still needs

### An exact block of readings with zero price

For a permitted common order, at the start of each layer $b$ in each box take the sites $x$ with coordinates relative to $z$ in $[-b+1,b]^4$ and at least one coordinate equal to $b$. For each choose one such direction $i$ and read the entire link $(x,i)$ pointing to layer $b+1$. No previous layer touches $x$. Indeed a previous positive link ending at $x$ would start at $x-\hat j$ of radius at most $b$. The other selected links start at distinct sites and end off this layer. All rotations at these new vertices are available. Thus even conditional on earlier readings, each selected link is Haar and independent of all gauge-invariant observables in the sense of the forest argument in §3. Each prefix of its noisy block has the same likelihood under the ordinary and every tilted law, and leaves the conditional mean of $X$ unchanged. A repeated bit in that block need not be fair. Its two predictive probabilities are equal. This statement includes the invariant charge cuts and the ordinary unpinned torus. It requires that no earlier held value have broken these rotations.

The number of these blocks is
$$
 n\sum_{b=R+1}^{2R}[(2b)^4-(2b-1)^4]=(120+o(1))nR^4 .
$$
The total is $4n[(4R+1)^4-(2R+1)^4]=(960+o(1))nR^4$. Each block has $4m_b$ bits. One can withhold a single chosen outward link from this first group to realize (4) later in the same layer. The fraction tends to $1/8$. Once bridges participate in cycles the previous observations still matter. This count does not bound their eventual information. It uses a permitted order, not an assertion about every ordering.

### Normalized signed increments

The following is the WQ916 recursion written with the normalizers in (2). For a bit $k$ let $g_k$ be its queried quaternion coordinate, $Y_k$ the indicator of plus, $h$ its actual preceding history and $\omega_k=(R-j+1)/R$ on layer $j$. For one sign choice define
$$
 p_k=\tfrac12+P_{0,h}g_k/4,\quad q_k=\tfrac12+P_{1,h}g_k/4,\quad
 k_k=D_{\rm KL}(\mathrm{Ber}(p_k)\Vert\mathrm{Ber}(q_k)),\qquad
 \ell_k=\operatorname{logit}q_k-\operatorname{logit}p_k,
$$
$$
 a_k=\frac{\operatorname{Cov}_{P_{0,h}}(X,g_k)}{4p_k(1-p_k)},\qquad
 B_0=0,\quad
 B_k=B_{k-1}+\omega_k k_k+\omega_k(a_k-\ell_k)(Y_k-p_k).         \tag{14}
$$
At an uncut start $P X=0$. Binary regression gives $\Delta M=a_k(Y_k-p_k)$. The two possible log likelihood increments are $\log(q_k/p_k)$ and $\log((1-q_k)/(1-p_k))$, so $\Delta F=-k_k+\ell_k(Y_k-p_k)$. Each bit appears in exactly the displayed fraction of completed endpoints. This proves that the terminal value is the noisy signed exponent. For a cut start add the initial cut mean of $X$ and keep the original centering. Formula (2) gives the changed likelihood. Common predictable decisions can be included in $h$.

For every prefix all the likelihood is outside the radius-$R$ balls. Compare the normalized interior Wilson densities for any two such exteriors. At most $6[(2R+3)^4-(2R-1)^4]$ crossing faces per box can change. Each log weight changes by at most $4\beta$ and normalization doubles the bound. The source is inside, so the ratio comparison holds on integrating any positive function of the interiors, in particular $e^{tS}$. Mix over the two exterior distributions, one with the realized likelihood and one without. This proves for every $t$,
$$
 |\log\rho_t(h)|\le n W_R,\quad
 W_R=48\beta[(2R+3)^4-(2R-1)^4]=O(\beta R^3).                 \tag{15}
$$
There is no factor $N^4$ or $m_b$ in (15). The source and history are separated. The same comparison applies within the cut law when its evidence is exterior. In (18) of 6C4C54 use the same oscillation bound between the two mixtures for the outer supremum and each inner conditional. A general event of ordinary mass $p$ can still cost $\log(1/p)$ if conditioning on it in an unsigned estimate. An ordinary deletion of order $e^{-\gamma R}$ cannot just be transferred through $e^{n W_R}$.

As a separate improvement if using the [ring paper §§1, 8–9](https://github.com/edwinboston1-svg/III/blob/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2/LEAN/aperanton/ContactEntropiesFromWilsonStripsInAnAnnulus4D.md), its stated four-assignment ratio at $r=\lfloor3R/5\rfloor$, $s=\lfloor4R/5\rfloor$ gives $O(nR^3(1+\log\beta)^2)$ in (15) at sufficiently late levels. Indeed integrate the disjoint rings at fixed interiors and exteriors, multiply their kernels, then compare normalized interior densities by integrating the four-point inequality in the second interior. The likelihood and cuts are outside these rings. The ring side condition $2\lfloor R/2000\rfloor\ge\beta^{20}$ holds eventually. This uses a paper estimate. All bounds hereafter can use (15) alone.

### The remaining directional price

Here are explicit upper bounds on what (14) costs without a signed response estimate. Under the uncut ordinary joint law,
$$
 \mathbb E\sum_k\omega_k k_k\le n W_R,\qquad
 \mathbb E\sum_k \omega_k^2 p_k(1-p_k)(a_k-\ell_k)^2
 \le C_c n^2 R^{10}\beta^{-2\alpha}+C n W_R.                 \tag{16}
$$
Indeed the expected sum of all $k_k$ is the terminal ordinary-first KL, at most $nW_R$ by (15). Also $p_k,q_k\in[1/4,3/4]$ and $|\ell_k|\le(16/3)|p_k-q_k|$, while $k_k\ge2(p_k-q_k)^2$ by the Bernoulli entropy second derivative in its first argument. For the $a_k$ part use martingale isometry and (8) at the last prefix, subtracting the ordinary centering which obeys the same bound. The same reasoning at a fixed starting prefix bounds the remaining ordinary expected unweighted entropy by $2nW_R$ and the conditional site variance by $C_c n^2R^{10}\beta^{-2\alpha}$. These bounds are uniform over the record, even if the tilted prediction assigns the prefix tiny probability.

For the empty start the site term of (16) can be sharpened to $C_c n^2R^{10}/\beta^2$. By [the pressure and tile proofs (3d), (22)](https://github.com/edwinboston1-svg/III/blob/9bd135b0b4f3e4b3f2f90a72bbfcacf5176cd4bb/DOCS/WilsonVolume20261227/WilsonVolume.md) one has a uniformly bounded ordinary exponential moment of $\beta d_p$. Thus $P D_p^2\le C/\beta^2$. Apply the bound on $E_h$ above, the triangle inequality in $L^2$ and contraction of conditional expectation. This is an empty-start integrated cost only. The site paper [WilsonElectricMagneticSiteAndNarrowRectangles4D.md](https://github.com/edwinboston1-svg/III/blob/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2/LEAN/aperanton/WilsonElectricMagneticSiteAndNarrowRectangles4D.md) offers a sharper ordinary input still.

The precise outstanding test in this experiment is a bound on the **positive exponential tail** of the terminal sum (14) with a common ordinary deletion as in (1), at a fixed rate. One exact version uses one extra change of path law. Define $\zeta_k=\omega_k(a_k-\ell_k)$ and
$$
 C_k(\lambda)=\lambda\omega_k k_k+
    \log[(1-p_k)e^{-\lambda p_k\zeta_k}+p_k e^{\lambda(1-p_k)\zeta_k}].
$$
Use on paths the predictable plus probability $p_k^*=\operatorname{logit}^{-1}(\operatorname{logit}p_k+\lambda\zeta_k)$. The probability ratio on each observed bit is the exponential of its signed increment times $\lambda$ minus $C_k(\lambda)$. Multiplication gives exactly
$$
 \mathbb E_0[1_G e^{\lambda B_{\rm last}}]
       =\mathbb E_*[1_G e^{\sum_k C_k(\lambda)}].             \tag{17}
$$
Each $C_k$ is nonnegative. The right hand side needs to be at most $D^n$, simultaneously for all signs with the same $G$ and $\Pr_0(G^c)\le C_{n,h,\delta}e^{-\gamma R}$. The law on the right depends on the chosen sign and on the **difference** of the two responses. It is generally neither the ordinary nor the endpoint tilted posterior. This is the part left to estimate. Even the sharper integrated terms above have growing upper bounds, and ordinary expectation alone would not control (17). The zero-price blocks make $C_k=0$ exactly. The direct uniform bound on the remaining exponent is only $O_c(nR^5\beta^{-\alpha}+n\beta R^3)$ by (8) and (15), with $R$ growing exponentially in $\beta$. This is not a fixed exponential budget.

## 7. Handoff and checks

The local results use root 2911 for an energy minimum and the independent trial for the conditional pressure. They do not supply a new Lean proof of these integrals. The posterior-shell variance task can use (8), (13) and (15) without interpreting an ordinary expected defect as a posterior quantity. The distinct remaining issue is what the cyclic exterior record actually predicts about the signed site and the normalized likelihood together. A lower bound on the hidden change such as (13) does not yield a lower bound on that prediction.

Source notes read for this comparison were SKYDIVE_WILSON_E112_E123_TILTS_20261227_6C4C54.md §§2, 5–7, III-Master-Relay.md, III-Axial-Relay-Clarified.md, III-Wilson-Signed-Disclosure-20261227-WQ916.md §§1–4, III-Wilson-First-Passage-20261227-PF417.md §6, III-Wilson-Corner-and-Signed-Response-20261227-JC862.md §2 and III-Wilson-Pivot-Forces-20261227-LF274.md §§1–4. The finite record transfer in WQ916 uses regular completed blocks. The local central estimate here holds at arbitrary prefixes without that transfer. The exact signed increment identity uses the original bits. The observation-order calculation is separate from the path-only and fresh-pivot readings in the other notes.

**Checks.** The companion `CheckWilsonPosterior.py` runs under Python 3.10 or newer and uses only the standard library. I ran it on both head stencils, star graphs at sides 2, 3, 4 and 6, four layer radii and doubled tori of coarse sides 2 through 5. It checks the 24-label crossing incidence and the lift by reducing face words, in addition to rational inequalities. The original stencil test did not detect a wrong-direction substitution of the advanced face. After adding a direct check of its time base, six deliberate changes were detected, including that substitution. These are finite controls, independent of the analytic arguments.

`WilsonPosteriorPrice.lean` is an isolated proposal for the checkout containing root 2912. It rewrites the held expectation after multiplication of the input weight, states the equivalent weighted-numerator budget without dividing by an event probability, and feeds that budget into `chanceOn_le_of_resampled`. Its hypothesis `hprice` is the unproved estimate in (23). It does not assert the pressure, pin or small-source theorems in Lean. To test on a built checkout, from `LEAN/aperanton` invoke `lake env lean` on the absolute path to this file. Require all three axiom outputs and check the evidence-denominator negative control separately. The supplied script `AuditWilsonPosterior.py` prepares and checks those runs in a temporary directory. Only its preparation mode has run here. Historical obligations for roots 2883 and 2892 are unchanged.
