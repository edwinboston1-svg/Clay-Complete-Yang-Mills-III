# III/master · The two Wilson heads on the first layer and a limit of adjacent-layer comparison

**27 December 2026 UTC. Additive paper note.** Pinned source `60432445ca85e2874619fae49fe19e4b62d5ad68`. This continues [4892D5 §6 (18)](SKYDIVE_WILSON_EXTERIOR_RETENTION_AND_RING_TESTS_20261227_4892D5.md#L257). All Lean filenames below are relative to `LEAN/aperanton/Aperanton/`. S denotes a source statement, P a paper proof, C an implication with a missing premise and O an open estimate. No new Lean check, registration or change of proof input.

## 1. Decision for Half-Bit and master

For the short certificate, use §4 for the pin map and (5)–(7), then §5 (9)–(10) and **Minimal finite certificate with two retained backgrounds**. The true first-layer test is (1). Its necessary tests are (3), (4), (8) and the prefix check in §6.

* **P.** On the actual logarithmic coupling schedule, a bound outside an ordinary exceptional set of size $C e^{-\gamma R}$ must withstand **arbitrary changes** to $O(R/\log^2 R)$ links of the observed layer on almost every remaining background, with a specified exponential error. This applies to the site and to both lower partition tests with the **same uncut outer supremum**. Equations (6)–(8) below turn that fact into tests on the original site and full sources against explicit products of inner boundary heads.
* **P.** Chaining worst-case oscillation contractions of individual adjacent layers has a quantitative obstruction in this Wilson law. Even on gauge-invariant tests built out of the two heads, the contraction coefficients are at least $1-\exp[-\Omega(R/\log^4 R)]$ after the allowed exceptional deletions. The witness uses actual head stencils **translated to the boundary**. The claim holds with either growing core tilt present. Section 5 also tests a growing exponential of boundary heads. It distinguishes an oscillation from a one-sided deficit.
* **P/C.** For the actual centered site and the actual growing core tilts, §6 gives a directional sufficient estimate using successive one-link observations. It distinguishes a square sum for typical first layers from a worst outer boundary. Section 7 proves the three tests at sufficiently small fixed coupling, uniformly in source strength. That interval misses all sufficiently late levels of the specified schedule.
* **P/O.** The sharp covariance constant and sign example check out. The $G^+$ errors are negligible on the polynomial scales and against fixed positive slack. The actual signed margin, and the three tests across the full buffer on the required schedule, remain open.

## 2. S and P · What must be bounded

Use the fundamental Wilson probability $P$ on the periodic $N^4$ lattice with product probability Haar and density proportional to $\exp(\beta\sum_p\operatorname{Re\,tr} U_p)$. Each increasing direction pair occurs once per base. The identity has trace 2. A link belongs to a ball by **base**. Put
$$
 a=\ell/(2^mM),\quad N=2^{1+K(m)+m}M,\quad K(m)\ge m,\quad
 R=\lfloor\delta/(16a)\rfloor .
$$
With the stated two-loop parameters, at each fixed $0<\delta\le r_*$, eventually $4\mid N$, $N>8R+8$, $0<\beta\le N$ and $\beta=c_1\log R+O_\delta(1+\log\log R)$ for the fixed positive slope $c_1$. Indeed $m\log 2=\log R+O_\delta(1)$ and the additive remainder tends to zero. The cold condition itself is a premise.

For $h=(1,k,l)=112,123$ set
$$
 A=P_{01}(x),\quad B=P_{kl}(x),\quad D=U_0(x)P_{kl}(x+\hat0)U_0(x)^{-1},\qquad
 E_h(x)=8\,\operatorname{Im} A\cdot(\operatorname{Im}D-\operatorname{Im}B).
$$
Here $P_{\mu\nu}$ denotes a plaquette and Im the imaginary quaternion vector. The trace formula follows from subtracting the inversely oriented matrices, taking the negative real trace of the product and differencing the transported and present expressions. Thus $|E_h|\le16$. At late levels the wired field is $\psi_h(x)=E_h(x)-P E_h(0)$ after $a^5 a^{-5}=1$. Throughout the paper, $P$ also denotes expectation. Keep the original deterministic subtraction through every conditioning and tilt.

Fix a single origin, and abbreviate
$$
 Y=\{0,\ldots,\lfloor R/2\rfloor\}^4,\quad d=|Y|,\quad C=\sum_{x\in Y}\psi_h(x),\quad
 u=\pm32R/c_h,\quad A_u=e^{uC},\quad Z_u=P A_u,\quad dP_u=A_u\,dP/Z_u .
$$
Write $\mathcal F_j$ for the exterior of the ball of radius $R+j$, $\mathcal O$ for the exterior at $2R+1$, $S_b$ for links based at distance exactly $b$ and $K_b(y)$ for the ordinary conditional law on the ball of radius $b$ given the exterior. All kernels here are explicit normalized finite Haar integrals. A face reads bases at pairwise sup distance at most one. Thus only $S_{b+1}$ matters in $K_b$. Set
$$
 m_s=K_R\psi_h(0),\qquad z_u=K_R A_u,\quad
 a_u=K_{2R+1} A_u,\qquad M_u=\sup_{\omega}a_u(\omega).
$$
The supremum is over every outer field, equal to the essential supremum by continuity and full support. In particular $z_u/Z_u$ and $a_u/Z_u$ are the two projected densities of $P_u$ against $P$. The core reads bases within $\lfloor R/2\rfloor+1$.

**O. First-layer test (4892D5, equation 18).** Fix positive $c_h,r_*$ and seek $J_s,J_t,\gamma>0$ before $\delta$. For each head and each fixed $0<\delta\le r_*$ allow $C_{h,\delta},m_0$, then require every $m\ge m_0$ to satisfy
$$
 T=\{|m_s|\le J_s R^{-5}\}\ \cap\
 \bigcap_{u=\pm32R/c_h}\{z_u\ge e^{-J_t} M_u\},\qquad
 P(T^c)\le C_{h,\delta}e^{-\gamma R}.                                      \tag{1}
$$
The symbols $m_s$ and $m$ distinguish the response from the level. In particular the tests are one-sided on partitions. $M_u$ is neither $Z_u$ nor $\sup z_u$. All bounds below that use a fixed $J$ or $\gamma$ respect this order. Estimates called eventual can start after fixing the head and $\delta$.

**Tuple use.** After fixed constants take any finite $n\ge1$, any ordered list of these heads, with repetitions, and $\delta$ as above. Allow an exceptional coefficient and onset depending on these, then all later levels and all placements with $a\,d_\infty(z_i,z_j)\ge\delta/3$. All signs use one event. Put $u_i=\varepsilon_i32R/c_{h_i}$, $C_i$ the translated cores, $S=\sum_i u_i C_i$, $X=d\sum_i u_i\psi_{h_i}(z_i)$. For $0\le j<R$ use the joint exterior at $R+j$, with
$$
 dP_t=\frac{e^{tS}}{P e^{tS}}\,dP,\qquad h_j=P[X\mid\mathcal F_j],\qquad
 f_{j,t}=\frac{P[e^{tS}\mid\mathcal F_j]}{P e^{tS}} .
$$
Here and below an indexed $P_t$ in a tuple means interpolation of the joint source. A subscript $u$ in the one-origin formulas denotes the specified source. The outer balls are separated since $d_\infty\ge16R/3$ eventually exceeds $4R+4$. Haar factorization conditional on the joint exterior gives $P e^S\le\prod_i M_{u_i}$ and $P[e^S\mid\mathcal F_0]=\prod_i z_{u_i}$. Thus (1) would give $f_{0,1}\ge e^{-nJ_t}$ and $|h_0|\le32 nJ_s/\min c_h$ on the intersection, with ordinary exceptions added. This uses $d\le R^4$ eventually and $d|u_i|\ge 2R^5/c_{h_i}$. There is no product assertion for the global normalizer.

The signed sufficient moment uses $\exp[\lambda R^{-1}\sum_{j<R}(h_j-\log f_{j,1})]$ with fixed positive $\lambda$. Nesting gives each summand at most $P[h_0-\log f_{0,1}\mid\mathcal F_j]$. Delete where the average conditional exceptional probability exceeds $e^{-\gamma R/2}$. Markov costs at most $C_{n,h,\delta}e^{-\gamma R/2}$. Else the omitted contribution is bounded by $96d\sum_i|u_i| e^{-\gamma R/2}$ since $|\psi|\le32$. This proves the conditional transfer to a $D^n$ budget with fixed $D$. No exchange of a source limit and a level limit occurs.

**A different event threshold.** In 4892D5 §7 (20), $A,L_0,\kappa>0$ are fixed before the tuple. In the same order as above, for every sign vector one tests events $D$ of the joint first layers with $p=P(D)\ge e^{-\kappa R}$, using
$$
 |P[1_D X]|\le p(An+L_0\log(1/p)),\qquad
 P_1(D)\ge e^{-An}p^{1+L_0}.
$$
The tilted probability uses the full normalized tuple. For (1) to imply these tests take $\kappa<\gamma$ and enlarge the onset so that $C_{n,h,\delta}e^{-(\gamma-\kappa)R}\le1/2$. Indeed the intersection of the slot events covers at least $p/2$ of $D$. Use its lower density and bounded score above, charging at most $32d\sum_i|u_i| C_{n,h,\delta}e^{-(\gamma-\kappa)R}$ per unit mass for the remaining score. In the reverse direction these event tests control ordinary tails of $|h_0|$ and $-\log f_{0,1}$ above $An+v$ by $2e^{-v/L_0}$ and $e^{-v/L_0}$ only for $0\le v\le L_0\kappa R$, by testing the corresponding level sets. Excision at the upper endpoint costs at most $3\cdot2^n e^{-\kappa R}$ over the signs. Integration on the remaining event works for $0<2\lambda L_0<1$, followed by the same nested transfer. It gives neither (1) nor an unrestricted high moment by this reasoning. A lower bound for every possible detector of nearby layers is absent from these tests. In particular a detector measured under an auxiliary law, on a moving boundary or on a single conditional fiber requires a new comparison before using these inequalities.

**Source ledger.**

| Path and lines | Content used |
|---|---|
| `EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean` 1610–1615, 1655–1667, 1732–1741 | `su2_complete_of_cold_schedule_on_scalar_loop_rows` takes the cold schedule and other premises. The binary choices precede the two towers and the wired hypothesis. |
| `SignedWilsonIntervals4D.lean` 125–128, `TwoLoopRescaledSchedule4D.lean` 144–153, 246–264, 439–456, `EndTheoremOfSU2WithThreeTowerCarriesAndTheRemainingConjunctsOfTheNamedTower4D.lean` 240–251 | Slope, schedule, side, spacing and remainder. |
| `LatticeGaugeModel4D.lean` 334–342, 469–472, 499–503, 566–576, 604–611 | Carrier, orientation, base, local gauge action, sign in the weight. |
| `IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean` 162–178, 456–464, 4696–4708, `TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean` 329–335, 369–381, 714–757, `OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean` 913–919, 1743–1758 | `icnrCurvQuadCovDerivRem`, mixed loop expansion, exponent, row and centering. |
| `UVCompositeOperatorLocalization4D.lean` 369–374, 501–508, 522–527, 925–944, 2424–2444, `MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean` 342–352, 367–375 | Normalized ball integral, radius and averaging, core and site-to-core correction. |
| `SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean` 124–137, 174–185, 235–251, 704–716, 766–794 | `sourceSum`, `jointExcessVar`, normalized exponential, derivative, `boxTilt`, `JointExcessVarianceHyp`. The last asks for all labels, an event per placement, every field there, every radius, all signs and all interpolation parameters in $[0,1]$, plus an oscillation moment and an exceptional bound. |

Equation (1) is a paper route to the signed moment for two representatives. It does not supply those pointwise second derivatives, the other channels or a continuum conclusion.

## 3. P · How much a permitted exceptional set can hide

Use round distance on unit quaternions. Given any subset of the other links, the ordinary density of $B$ links is at least $e^{-24\beta B}$ against product Haar. At most $6B$ terms vary, with oscillation $4\beta$ each. Normalize with every other link fixed, then mix. The argument allows any positive tilt independent of the selected links. Haar mass of a ball of radius $0<v\le1$ is at least $b_0v^3$, $b_0=8/(3\pi^3)$, by integrating $(2/\pi)\sin^2 s$ with $\sin s\ge 2s/\pi$.

For a unit tangent on one observed link $e$ let $T_e$ be the derivative of the sum of incident real traces. It has absolute value at most 12. Differentiating compact finite integrals gives
$$
 \partial_e m_s=\beta\,\operatorname{Cov}_{K_R}(\psi_h(0),T_e),\qquad
 \partial_e\log z_u=\beta(K_R^u T_e-K_R T_e),\qquad dK_R^u=A_u\,dK_R/z_u . \tag{2}
$$
Pure exterior terms cancel. By the half-ranges the respective Lipschitz constants per observed link are $192\beta$ and $24\beta$. The log estimate holds for every positive interior weight independent of that link, however large.

Let $L=\lfloor R/\log^2 R\rfloor$ for large $R$. If (1) holds, then except for ordinary layer probability $\le C_{h,\delta}e^{-\gamma R+o_\delta(R)}$, **simultaneously for all sets of at most $12L$ links of $S_{R+1}$ and every replacement of their values**, one has
$$
 |m_s|\le B_s=(J_s+1)R^{-5},\qquad z_u\ge B_u=e^{-J_t-1}M_u
 \quad(u=\pm32R/c_h).                                                       \tag{3}
$$
For a fixed set of size $B$, an offending assignment forces failure of (1) on its product neighborhood of radii $R^{-8}$, since $192\beta B R^{-8}<R^{-5}$ and $24\beta B R^{-8}<1$. This costs at least $\rho_B=e^{-24\beta B}(b_0 R^{-24})^B$ in conditional mass. The projection of strict failure is measurable by continuity and a countable dense set. Its remaining-background probability is at most $P(T^c)/\rho_B$. Both $\log(1/\rho_B)$ and the log number of subsets of size at most $12L$ out of $O(R^3)$ are $O_\delta(R/\log R)$. Union proves (3). Any fixed decay rate below $\gamma$ works. Conversely the empty replacement recovers (1) with changed constants.

This extends to the projection at $b=R+j$, $0\le j<R$, up to fixed constants. The site is an average of $m_s$ losing at most $32P(T^c\mid\mathcal F_j)$ beyond the threshold. The partition is an average of $z_u$, retaining at least $1-P(T^c\mid\mathcal F_j)$ times the lower threshold. Delete where this probability of failure exceeds $R^{-6}$, then repeat the proof and sum over the $R$ radii. All failures here are measured under $P$.

**A finite moment order adequate for the actual outer maximum.** Integrating (1) gives $1\le M_u/Z_u\le e^{J_t}/P(T)$. Conversely a fixed upper bound on $M_u/Z_u$ plus the high-probability lower test for $z_u/Z_u$ suffices for the partition part. The upper bound is equivalent up to constants to
$$
 \|a_u/Z_u\|_{L^{p_R}(P)}\le C,\qquad p_R=\lceil R^3\log R\rceil .            \tag{4}
$$
Apply (2) to $S_{2R+2}$ of size $B=4[(4R+5)^4-(4R+3)^4]$. On the product neighborhood of a maximizer, log loss is at most $24\beta B R^{-8}=o(1)$. Thus $M_u/Z_u\le e^{o(1)}\rho_B^{-1/p_R}\|a_u/Z_u\|_{p_R}$. The multiplier is bounded with a constant chosen before $\delta$ since eventually $\beta\le(c_1+1)\log R$ at each $\delta$. A fixed moment order would lose a diverging factor by this proof. Equation (4) tests only the projected outer density.

## 4. P · Exact tests by changing the crossing faces

### A geometry for both heads

For the finite inequalities in §§4–5 one may replace $L$ there by **any** integer $L\ge1$ fitting the indicated spacing. All asymptotic rates in those sections use $L=\lfloor R/\log^2 R\rfloor$ and the original coupling schedule unless explicitly specified. Use integers $R\ge32$, $N>8R+8$, periodic boundary conditions and $\beta\ge4096$ for the explicit inverse below. No divisibility is needed here. The ball kernels freeze links outside the indicated ball and integrate every link based inside. No extra boundary gauge or held coarse field is imposed. A default choice is $j_i=4i-2(L-1)$, $0\le i<L$, when $2(L-1)\le b/2-3$. If several normals work, use the smallest spatial one.

Let $3R/4\le b\le2R+1$ be integral. Work in an unwrapped ball about zero. At $L$ sites
$$
 x_i=(j_i,-b,-b,-b),\quad |j_i|\le b/2-3,\quad |j_i-j_{i'}|\ge4\ (i\ne i')
$$
use either translated head at each site, denoted by raw $E_i^\partial$. Each link base has at most one spatial coordinate shifted by one, including in the transported plaquette. For each distinct stencil link $e=(w,d')$ choose a spatial $\nu\ne d'$ with $w_\nu=-b$. In particular all these links lie on $S_b$. Select the exterior link $(w-\hat\nu,d')$. With $J_w=U_\nu(w-\hat\nu)$, use the pin variable
$$
 V_e=J_w^{-1}U_{d'}(w-\hat\nu)J_{w+\hat d'} .
$$
Both $J$'s use this $\nu$. Up to cycling and inversion the crossing trace reads $U_{d'}(w)V_e^{-1}$ and equals $2\langle X_e,V_e\rangle$ for $X_e=U_{d'}(w)\in S^3$. Each selected exterior link occurs in exactly one face meeting the ball. Only the positive step in its deficient coordinate reaches it. That face reads just the indicated inner link. Each pin has a unique coordinate at $-b-1$, so the pins are distinct and no normal transporter is selected. With the other exterior links fixed, changing to $V_e$ preserves product Haar. They need not be independent under the physical law.

Write $\mu$ for the normalized interior law with these selected crossings removed, other exterior links fixed. It can include the actual core multiplier $e^{tuC}$ for any real $t$, or the appropriate slot of the joint tilt. At every pin assignment the true inside kernel is
$$
 dK(V)=D(V)^{-1}\prod_e k_\beta(X_e,V_e)\,d\mu,\qquad
 k_\beta(x,v)=\frac{\exp(2\beta\langle x,v\rangle)}
 {\int\exp(2\beta\langle x,v'\rangle)\,dv'},\qquad
 D(V)=\mu\prod_e k_\beta(X_e,V_e).                                          \tag{5}
$$
The denominator in $k_\beta$ is independent of $x$. Pure exterior terms cancel in $K(V)$. They must be restored in the physical pin marginal.

### Exact extraction of an interior polynomial

Let $T_\beta$ integrate against the product of $k_\beta$ on **one** stencil. Put $H_i=E_i^\partial/64$, $|H_i|\le1/4$. For large enough $\beta$ there is a real polynomial $D_i'$ of the pin coordinates with $T_\beta D_i'=H_i$ and $\|D_i'\|_\infty\le1/2$.

Indeed restrict to the finite-dimensional space of real polynomial restrictions on the product of spheres of degree at most a fixed bound per link sufficient for the trace words. Quaternion multiplication and inversion on the sphere give such polynomials. The space is preserved since the law at $x$ is left translation by $x$ of the law at 1, with translation linear in quaternion coordinates. Outside distance $\epsilon$ from 1 the latter puts mass at most $\exp[-2\beta(\cos(\epsilon/2)-\cos\epsilon)]$ divided by the mass of the cap of radius $\epsilon/2$. Uniform continuity gives convergence to the identity on each basis element, hence in operator norm on this finite space. Invert by a geometric series. Only two stencil types enter the threshold, regardless of $L$. The inverse is used on the fixed polynomial, never on a growing exponential. It commutes with changes of endpoint frames by bi-invariance of the simultaneous kernel.

For $\lambda_i\in[-1,1]$ let $W_\lambda=\prod_i(1+\lambda_i H_i)$. Mix the true kernels against
$$
 d\pi_\lambda(V)=\frac{D(V)\prod_i(1+\lambda_i D_i'(V))}{\mu W_\lambda}\,dV .
$$
By disjoint stencils and Fubini this is a probability and for each integrable interior test $F$,
$$
 \int K(V)F\,d\pi_\lambda(V)=\frac{\mu(F W_\lambda)}{\mu W_\lambda}.         \tag{6}
$$
The inner normalizer $D(V)$ matters. The physical pin density given the remaining exterior links is proportional to $D(V)e^{B_{\rm out}(V)}$ with $B_{\rm out}$ the action of exterior-only faces involving pins. Its oscillation is at most $24\beta B$ for $B\le12L$ pins. Comparing ranges before normalizing,
$$
 \left|\log\frac{d\pi_\lambda}{d\pi_{\rm phys}}\right|
 \le24\beta B+L\log 3=o_\delta(R).                                         \tag{7}
$$
The comparison (7) uses the same core tilt on both sides. Any deletion of marginal probability $C e^{-\gamma R}$ costs at most $C e^{-\gamma R+o_\delta(R)}$ after averaging other exterior coordinates in their original law. For one fixed remaining background use its conditional deletion probability. The mixture tests the family of real Wilson conditionals. Its mixing law is auxiliary.

**An explicit, conservative inverse threshold.** In the displayed head word the temporal transporter appears at most three times, every other link at most twice. Degree three per link suffices. On a unit-speed great circle a single-link section is a trigonometric polynomial of degree at most three. Each Fourier coefficient has modulus at most the sup norm of the section, so its second derivative costs at most $2(1+4+9)=28$ times that norm. Pair the two opposite tangent directions in the spherical average. Taylor gives a one-link operator difference from identity bounded in sup operator norm by $14 E\theta^2$, with $\theta$ the round angle to the center under $k_\beta$. Now
$$
 E\theta^2\le(\pi^2/2)E(1-\cos\theta),\qquad
 E(1-\cos\theta)\le E\sin^2\theta+2P_{\rm link}(\cos\theta<0)
 \le 3/(2\beta)+2e^{-\beta}/b_0\le 2/\beta
$$
for $\beta\ge4096$. The transverse rotation identity in §5 gives the sine bound. The cap of radius 1 has mass at least $b_0$ and $\cos1>1/2$, proving the probability bound. Thus each single-link inverse has norm at most $(1-140/\beta)^{-1}$ and the stencil inverse has norm at most $(1-140/4096)^{-12}<2$. This gives an explicit finite polynomial prescription $D_i'=T_\beta^{-1}H_i$ and verifies positivity of both mixing laws.

### Consequence at the true origin and true sources

Use $b=R$ and the untilted $\mu$. Equations (3) and (6) give on the remaining backgrounds of §3, simultaneously for all $\lambda$,
$$
 |\mu(\psi_h(0) W_\lambda)|\le B_s\,\mu W_\lambda,\qquad
 \mu(A_u W_\lambda)\ge B_u\,\mu W_\lambda\quad(u=\pm32R/c_h).                \tag{8}
$$
The maximum $M_u$ does not change with a replacement. Failure here on more than the allocated background mass would witness failure of (1) for the specified constants. With a single boundary head, adding and subtracting the tests at opposite endpoints gives
$$
 |\mu(\psi_h(0)E_i^\partial)|\le64 B_s,\qquad
 |\mu[(A_u-B_u)E_i^\partial]|\le64(\mu A_u-B_u).
$$
The first uses $\mu(1+H_i)+\mu(1-H_i)=2$. The second uses nonnegativity of both pairings. With many heads the endpoints test the whole cube by multi-affinity. The law has only the indicated crossings dropped. The site and source in (8) have stayed fixed. This is a necessary family. These products alone need not recover every exterior.

## 5. P · A matched obstruction to contracting every adjacent-layer test

Use the real Wilson kernel from $S_{b+1}$ to $S_b$ for each $b$ of §4. Allow the actual core source with either sign, any interpolation parameter, or no source. In particular it does not involve the boundary stencils. Freeze other slots in the joint setting outside this ball. All constants below are independent of those fields. The two probe signs below denote boundary tests, independent of the signs of the core tilts.

### Uniform noise after the selected crossings have been removed

Under $\mu$ fix all inner links except pairs
$$
 \xi_i=U_0(x_i+\hat1),\qquad \eta_i=U_k(x_i+\hat0+\hat l).
$$
No face contains two of these pivots. Within a pair their bases differ in coordinate $l$ outside their direction pair, and the time spacing separates different pairs. They do not enter the core weight. Thus they are independent conditional on the fixed links. Each pivot law in quaternion coordinates is proportional to $\exp(t\,n\cdot q)$ for a unit vector $n$ and $0\le t\le12\beta$, since at most six real traces are linear in it. This remains true after the deletions.

For any unit direction perpendicular to $n$, the mean in that direction is zero and the variance is at least
$$
 v_0=\frac{1}{4e(1+12\beta)} .
$$
In fact with $n$ the zeroth axis and $t>0$, differentiation under rotation in the 01 plane of $q_1e^{tq_0}$ gives $P_t^{\rm link} q_1^2=P_t^{\rm link}q_0/t$. For $0<t\le1$ the numerator of the axial mean is the Haar integral of $q_0\sinh(t q_0)\ge t q_0^2$ and the denominator is at most $e$. The mean increases for $t\ge1$ by its variance. The Haar case gives $1/4$.

With the other links fixed, $\operatorname{Im}A$ and $\operatorname{Im}D$ are independent rank-three orthogonal projections after orthogonal coordinate changes of $\xi_i,\eta_i$, respectively. This includes $112$ where other links in the two faces coincide. The lower magnetic face is fixed. Each imaginary covariance dominates $v_0$ times projection onto a plane in $\mathbb R^3$ by the transverse bound. These planes intersect in a line or more. In $H_i=\operatorname{Im}A\cdot(\operatorname{Im}D-\operatorname{Im}B)/8$ the bilinear term in the two centered vectors is orthogonal to both linear terms by independence. Its variance is the trace of the product of their covariances divided by 64. Therefore
$$
 \operatorname{Var}_\mu(H_i\mid\text{nonpivots})\ge v=v_0^2/64 .             \tag{9}
$$
The fields of the different stencils are independent given these nonpivots. No statement of independence after averaging them is needed.

### A large total variation distance on invariant tests

Fix any signs $\epsilon_i$. Use $W_\pm=\prod_i(1\pm\epsilon_i H_i)$ in (6), with respective mixing measures $\pi_\pm$. The affinity (integral of the square root of the product of the densities) between the two interior mixtures is
$$
 \frac{\mu\prod_i\sqrt{1-H_i^2}}{\sqrt{\mu W_+\,\mu W_-}}\le e^{-Lv/2}.
                                                                            \tag{10}
$$
Indeed with $a_i$ the conditional mean of $\epsilon_i H_i$, Jensen and (9) bound each conditional numerator by $\sqrt{1-a_i^2-v}\le e^{-v/2}\sqrt{1-a_i^2}$. Multiply using conditional independence, then apply Cauchy to the two products in the remaining integration. The likelihood ratio depends only on the invariant vector of heads on $S_b$. Its threshold at 1 is therefore an invariant event on that layer. As $\min(p,q)\le\sqrt{pq}$, the total variation distance (supremum over events) is at least $1-e^{-Lv/2}$ already there.

For precision, let $D_b$ be any allowed set of **observed exteriors** of complement mass at most $C e^{-\gamma R}$ under the ordinary law. One can also use any of the core tilted laws if the exception is measured in that law. Choose a remaining exterior background where the conditional pin deletion probability in that reference law is at most $e^{-\gamma R/2}$, possible by averaging. Even if the kernel being tested uses another core tilt, every product neighborhood of radius $R^{-8}$ has reference probability at least $\rho_B=e^{-o_\delta(R)}$ by §3. Thus each pin assignment has retained assignments arbitrarily within this tolerance, also for essential bounds. For an exponentially accurate TV statement use instead (7). If the tilt differs from that of the reference, the two physical pin marginals given this background have density ratio at most $e^{48\beta B}$ by the bounded-action argument of §3. Truncating the two mixing laws to retained pins and renormalizing costs at most $2e^{-\gamma R/2+o_\delta(R)}$ in their TV comparison. Averaging the invariant detector from (10) now yields
$$
 \sup_{y,y'\in D_b}\ \sup_{0\le F\le1\ {\rm invariant\ on}\ S_b}
 |K_b^{\rm tilt}(y)F-K_b^{\rm tilt}(y')F|
 \ \ge\ 1-e^{-Lv/2}-2e^{-\gamma R/2+o_\delta(R)} .                           \tag{11}
$$
Here $y$ can denote the whole exterior. The kernel sees only $S_{b+1}$. Essential bounds are obtained by choosing the background also in the full-measure set for the pairwise comparison, or by continuity on the support of the restricted exterior law. For the latter, almost every retained exterior belongs to that support, and a strict violation there persists on positive-mass neighborhoods. The finite measures on the compact layers have continuous kernel densities. The inequality is about the oscillation **coefficient**. The nearly optimal detector may differ with the background and the radius.

Thus multiplying these worst-case coefficients over $O(R)$ consecutive layers in this interval gives a product tending to 1 since $Lv=\Omega_\delta(R/\log^4 R)$. This cannot deliver an $R^{-5}$ gain or useful spatial decay. It says nothing adverse about cancellation in the product of the actual operators applied to a particular distant source. The event $G^+$ at $b=R$ is an allowed exterior restriction by §8. For $b>R$ it can read inside the ball. Do not use (11) for an arbitrary further cut of the inside kernel.

### Minimal finite certificate with two retained backgrounds

Here are the detector, selection rule and probability thresholds without asymptotic notation. Use the finite geometry and inverse threshold of §4, and set
$$
 \eta=e^{-Lv/2},\qquad D_* =72\beta B+ L\log3,\qquad B=\#\text{pins}\le12L .
$$
In the same-law case $24\beta B+L\log3$ suffices. Let $\nu$ pay for the exterior deletion, with $\nu=P$ or a normalized core tilt. Let the kernel being tested use any of those core tilts, including zero. They need not coincide for **exterior** deletions. Take $0<p< e^{-D_*}/4$ and any measurable deleted exterior set of $\nu$-mass $\le p$. Require $\eta<1/4$ for a positive gap below.

1. Choose remaining exterior values $w$ with conditional deleted pin mass at most $2p$ under $\nu$. At least half of those backgrounds qualify by Markov. With no deletion one can take $w$ identically the unit configuration. Construct $\mu=\mu_w$ as in (5) using the kernel to be tested. Use the normalized observable
   $$
   F_w(X)=1_{\{ W_+(X)\,\mu_w(W_-)\,\ge\, W_-(X)\,\mu_w(W_+)\}},
   $$
   where the scalar factors are expectations under the opened law. It reads only $S_b$ and lies in $[0,1]$. The detector is fixed for both backgrounds.
2. Compute the continuous row probability $g_w(V)=K(V)F_w$. Continuity follows by dominated integration since the detector is fixed. Use the two pin sets $g_w(V)\ge1-2\eta$ and $g_w(V)\le2\eta$, respectively. Their $\pi_+$ and $\pi_-$ masses are each at least $1/2$. Indeed the sum of the two integrated classification errors is the overlap of the mixtures, at most $\eta$ by (10). Apply Markov to each. Thus **each** pin set has conditional reference mass at least $e^{-D_*}/2$ by (7) and the two-law comparison. After deletion each still has at least $e^{-D_*}/2-2p>0$.
3. Pick $V^+$ and $V^-$ from the respective retained sets. The two exterior fields $y^\pm$ equal the **same** $w$ off the pins and have pin links $J_w V_e^\pm J_{w+\hat d'}^{-1}$ in the notation of §4, where the subscript on $J$ denotes the link base. Then
   $$
   K_b^{\rm tilt}(y^+)F_w\ge1-2\eta,\qquad K_b^{\rm tilt}(y^-)F_w\le2\eta .
   $$
   Without deletion one may take the maximizing and minimizing pin arrays of $g_w$, breaking ties lexicographically in real coordinates. With an arbitrary measurable deletion the positive-mass sets are the selection prescription. No two preassigned configurations could survive every null deletion. For an essential comparison choose backgrounds in the support of the retained law as explained above.

This certifies gap at least $1-4\eta$ independently of the sharper asymptotic estimate (11). For $L=\lfloor R/\log^2 R\rfloor$, $D_*=o_\delta(R)$. Thus the two pin sets are larger than $e^{-\kappa R}$ for every fixed $\kappa>0$ eventually on the indicated good remaining fibers. These are conditional masses for a detector that can depend on $w$. They do **not** exhibit a violation of a global event test for the original site. If a full-configuration exception is used only to assert that an exterior-measurable inequality holds off it, the failing exterior rows have marginal mass at most that same exception.

For a **change of kernel by actual interior restriction**, a same-law variant is available. Suppose the joint law $\nu$ of the kernel being tested loses probability $p_0$ to an arbitrary configuration event. Delete the exterior rows with conditional loss greater than $\tau\in(0,1)$, costing at most $p_0/\tau$. If that cost is below $e^{-D_*}/4$, choose the two remaining backgrounds as above. Conditioning the row on survival changes the expectation of $0\le F_w\le1$ by at most $\tau$ by the mixture identity. The restricted gap is therefore at least $1-4\eta-2\tau$. For $p_0\le C e^{-\gamma R}$ take $\tau=e^{-\gamma R/2}$ eventually. This use of Markov requires loss under the very law being restricted. A small ordinary loss alone gives no such conclusion under a different tilted law.

**Deterministic specialization for the charge cut at $b=R$.** With no other deletion, take all off-pin exterior links equal to 1. For any pin values every test cube of §8 reads at most $32(k+1)^3$ links of the layer. At most six tested faces per changed link can contribute, with charge at most 4. Thus if $768(k+1)^3<48((8+6\log50)/6+4)s/\beta$, all pin choices belong strictly to $G^-$ and $G^+$, including the maximizing and minimizing ones. This holds eventually since $\beta/k\to0$. By continuity, their neighborhoods are retained and have positive ordinary mass. Extra arbitrary exceptional sets require the selection argument above. An identity background alone has no such protection against an arbitrary deletion.

**A finite arithmetic instance.** Choose $N=2^{88}$ periodic, $R=b=2^{84}$, $L=2^{56}$, $\beta=4096$, every $\epsilon_i=+1$, and either stencil list. Choose $c_h=32$ if testing with core source $u=\pm R$. These are explicit finite parameters illustrating the certificate, with no claim that this finite example is a designated cold level. The spacing fits. Since $e<3$,
$$
 Lv/2>\frac{2^{56}}{2048\cdot9\cdot49153^2}>1600,\qquad
 D_*\le(72\cdot4096\cdot12+2)2^{56}<R/64 .
$$
An exterior deletion of mass $e^{-R}$ therefore leaves two fields as in steps 1–3 with gap above $1-4e^{-1600}$. The existence proof uses finite integrals and level sets. No such volume was simulated.

### A projective price and tests of growing strength

The log oscillation of the density ratio of the two mixtures in (10) is exactly $2L\log(5/3)$. Both endpoints of every $H_i$ are achievable. Set links to identity except for the two inverse magnetic $k$ links at $x_i+\hat l,x_i+\hat0+\hat l$ and the inverse temporal link at $x_i+\hat1$. Choose the oriented faces to be $B=-I_*,D=I_*,A=\pm I_*$ for the same purely imaginary unit quaternion $I_*$. This works even when $k=1$, since those changed magnetic links are absent from the electric word. Choose the orientations independently across the separated copies. Use full support and continuity. The normalizers cancel in the oscillation. A four-point bound on the **uncut adjacent-layer kernel** passes to any two positive mixtures by integrating the cross inequality over the two mixing variables. It also passes to the invariant vector by testing sets. Its log price must therefore be at least $2L\log(5/3)$. This does not evaluate the integrated kernel of a thick ring.

For one boundary copy the oscillation of $K(V)E^\partial$ is at least $128v$ by subtracting the two averages in (6), since the difference for $H$ is $2\operatorname{Var}_\mu H/(1-(\mu H)^2)$. In particular a uniform $R^{-5}$ claim for every translated site right up to the boundary would fail.

Consider also the boundary exponential
$$
 F_\partial=\exp\!\left(\sum_{i=1}^L t_i\epsilon_i E_i^\partial\right),
 \qquad t_i=32R/c_{h_i},\qquad d\mu_\partial=F_\partial\,d\mu/\mu F_\partial .
$$
A deterministic centering cancels in every comparison. For any fixed choice of signs, the log oscillation of $K(V)F_\partial$ is at least
$$
 \log\frac{\mu_\partial W_+}{\mu_\partial W_-}
 -\log\frac{\mu W_+}{\mu W_-} \ \ge\ 2Lv                                    \tag{12}
$$
eventually. The first inequality follows from (6) and positivity. Here is a uniform proof of the second.

* Given the nonpivots, $|H_i|\le1/4$ and (9) imply $\epsilon_i\mu(H_i\mid\text{nonpivots})\le\sqrt{1/16-v}\le1/4-2v$. This upper bound persists upon weighting by any positive product of the other stencils.
* Under $\mu_\partial$ condition instead on all links except the **whole** $i$th stencil. Other source terms are constant. Uniformly in these fixed links, a product neighborhood of radius $R^{-1}$ about the indicated maximizing pattern has untilted mass at least $e^{-288\beta}(b_0R^{-3})^{12}$. The signed head there is at least $16-C_0/R$ by a fixed Lipschitz constant for the two words. Thus the log moment of $t_i\epsilon_i E_i^\partial$ on this fiber is at least $t_i(16-C_0/R)-288\beta+12\log(b_0R^{-3})$. Convexity of the log moment from zero bounds the derivative at $t_i$ from below by this secant. Hence the conditional mean of $\epsilon_i H_i$ is at least $1/4-O_c((1+\beta+\log R)/R)\ge1/4-v$ eventually. The same holds with arbitrary positive products of the other stencils.
* Telescope each ratio of product expectations, replacing one minus by one plus at a time. Each log increment is $\log((1+x)/(1-x))$ at the appropriate weighted mean $x$, with derivative at least 2. Subtract to obtain (12). The neighborhood argument following (10) and the log Lipschitz bound (2) lose at most $48\beta B R^{-8}=o(1)$ for the oscillation after an allowed exterior deletion. An indicator transfer with a full exponential supremum is unnecessary.

**Boundary of the conclusion.** The growing strength is real and the signs are arbitrary. The diagnostic $F_\partial$ is supported immediately next to the observation, with a growing number of copies. In (1) one has a single filled core at distance of order $R$ from that layer. Moreover (12) concerns two extreme rows, whereas (1) compares a lower row with an outer **average maximized at a different radius**. Neither (11) nor (12) proves failure of (1). The tests that keep the real positions are (8).

## 6. P and C · A directional estimate for the actual site and both full partitions

Here is one way to bypass the all-observable coefficient. Only a deterministic link order and conditional expectations of the **actual** fields are used. Expose the links of $S_{R+1}$ one at a time under $P$, with prefix sigma fields $\mathcal B_i$. No outside field is frozen initially. Write
$$
 m_i=P[\psi_h(0)\mid\mathcal B_i],\qquad
 l_i^u=\log(P[A_u\mid\mathcal B_i]/Z_u).
$$
Each starts at zero. The endpoints are $m_s,\log(z_u/Z_u)$. At a given prefix of length $i-1$ let $s_i,w_i^u$ be the ranges (sup minus inf) over the next link of $m_i,l_i^u$ respectively. These are predictable. All other links are **integrated**, including unexposed layer links. In particular the following costs are exact directional quantities one could bound, for unit tangent $v$ on the newly exposed link:
$$
 s_i\le\pi\beta\sup_{x,v}|\operatorname{Cov}_{P(\cdot\mid\mathcal B_{i-1},x)}
                 (\psi_h(0),T_{e_i,v})|,\qquad
 w_i^u\le\pi\beta\sup_{x,v}
 |P_u[T_{e_i,v}\mid\mathcal B_{i-1},x]-P[T_{e_i,v}\mid\mathcal B_{i-1},x]| . \tag{13}
$$
This is (2) on a prefix followed by integration along a shortest great circle. The conditional $P_u$ has its own positive normalizer at this exact prefix. The torque $T$ is a sum of at most six trace derivatives. Full strength $u$ enters through the change of law. Bounding each mean separately by 12 would erase the difference. No statement about another interpolation or a single seam is used.

**C. Sufficient budget.** For some fixed $A,B,\kappa>0$, require off ordinary probability $C_{h,\delta}e^{-\kappa R}$ that
$$
 \sum_i s_i^2\le A R^{-11},\qquad
 \sum_i(w_i^u)^2\le B/R\quad\text{for both signs}.                          \tag{14}
$$
In addition require (4) for both signs, or bound $\sum_i w_i^{u,\rm outer}\le B_*$ **on every path** in a fresh reveal of $S_{2R+2}$ alone, using the analogous $l_i^u$. The latter gives $a_u/Z_u\le e^{B_*}$, since each log increment has conditional exponential mean 1 and is bounded above by its range. For example over $O(R^3)$ links sufficient individual ranges are $O(R^{-7})$ for the site, $O(R^{-2})$ for first-layer log likelihood and $O(R^{-3})$ for the uniform outer log test. These are ranges of the **prefix responses**, including the $\beta$ factor in (13).

**Proof.** If a conditional variable has range width $w$, the centered log moment at $s$ is at most $s^2w^2/8$. Its second derivative is a tilted variance at most $w^2/4$ and its value and first derivative vanish at zero. Site increments have mean zero. For a log increment $D_i=l_i^u-l_{i-1}^u$, $P[e^{D_i}\mid\mathcal B_{i-1}]=1$ implies
$$
 -(w_i^u)^2/8\le P[D_i\mid\mathcal B_{i-1}]\le0.
$$
For each process stop **before** adding a term that would exceed its predictable budget, and stay stopped. Iterating the centered bound gives upper and lower tails $\le\exp(-2x^2/V)$ per side at distance $x$ with squared-range budget $V$, by exponential Markov optimized at $4x/V$. No conditioning on a future good path is involved. Thus off the budget failure the two site tails at $J_s R^{-5}$ together cost at most $2e^{-2J_s^2R/A}$ in ordinary probability, and each log lower tail below $-x-B/(8R)$ costs at most $e^{-2x^2R/B}$. Take any fixed positive $J_s,x$. Add the fixed outer log price and 1 to $x$ to get $J_t$. This gives (1) with a common positive exponent and the allowed onsets. A high-probability outer estimate at the same exception rate would not justify maximizing over all outer fields.

**Necessary diagnostic at intermediate prefixes.** If (1) holds, the event that any prefix has $|m_i|>2J_sR^{-5}$ has probability at most $32 R^5 P(T^c)/J_s$. Indeed at the first such prefix the conditional probability of $T^c$ is at least $J_s R^{-5}/32$ by boundedness of the terminal mean. For each sign, any first hit of $e^{l_i^u}< e^{-J_t} M_u/(2Z_u)$ requires conditional failure probability at least $1/2$ by positivity of the terminal density. Sum over the disjoint stopping events. Conversely the endpoints include the original tests with the slack displayed. This checks the direction of the tilted lower test without assuming that the stronger variance budgets (14) are necessary.

## 7. P · An actual regime where the directional estimates hold

For $0\le\beta\le\beta_0$ with $q_0=18\tanh(2\beta_0)<1$ the three conditions in (1) hold eventually for **every exterior**, uniformly even for arbitrary finite strengths of either core sign. This assertion is independent of the two-loop schedule. It also illustrates why (11) is a statement about a particular method in a different coupling regime.

Changing a single neighbor in one common plaquette changes the one-link log weight by a function of oscillation at most $8\beta$. For positive probabilities with log density ratio of oscillation $\le w$, TV is at most $\tanh(w/4)$. Indeed if the ratio lies in $[l,h]$ and has mean 1, the chord bound on its positive excess gives $(1-l)(h-1)/(h-l)$ for $l<h$. Maximizing for $h/l\le e^w$ gives the formula. A link sees at most $6\cdot3$ neighbors counted with multiplicity. Distinct links in this volume share at most one plaquette. Thus changes can be coupled with total row cost at most $q_0$.

For clarity, on a source-free set with two frozen boundaries start from the corresponding exact Gibbs marginals and update a uniformly chosen free link by maximum coupling of its two one-link kernels. The marginals remain correct by conditioning. If mismatch probabilities are $p_e$, then when updating $e$ the new mismatch probability is bounded by $\sum_f c_{ef}p_f$ by changing neighbors successively. Use $c_{ef}=\tanh(2\beta_0)$ per shared face and boundary indicators for fixed links. Time-average the recursion including the no-update probability and take a convergent subsequence of these finitely many numbers. Telescoping gives $p_e^*\le\sum_f c_{ef}p_f^*$ on free links, $p^*\le1$. Iteration up to graph distance $s$ to a changed boundary gives $p_e^*\le q_0^s$. Differences of expectations of a bounded test are at most its range times the sum of those probabilities over its support, by the same coupling and averaging. Graph distance is at least sup distance of bases.

* For $\psi_h(0)$ at most 12 links have bases within 1. Every exterior change is at distance at least $R$ from them. Comparing to the mean over the second boundary gives $|m_s|\le384 q_0^R$.
* Put $b_0'=\lfloor R/2\rfloor+1$. In (2) fix also every link up to $b_0'$. Between this ball and the fixed exterior the buffer has the **same** source-free specification under both laws. The varying parts of $T_e$ touch at most 18 buffer links at distances at least $R-b_0'$ from the inner fixed set. The range of their sum of trace derivatives is at most 24. Compare any two inner assignments by the preceding coupling, then mix with the two possibly very different inner distributions. This bounds the derivative of $\log z_u$ by $432\beta q_0^{R-b_0'}$ for every observed link. Integrating along geodesics link by link gives
$$
 \operatorname{osc}\log z_u\le432\pi\beta\cdot4[(2R+3)^4-(2R+1)^4]q_0^{R-b_0'} .
$$
Since $a_u$ is an average of $z_u$, this also bounds $\log M_u-\inf\log z_u$.

Both right sides beat the required prices at fixed $q_0<1$. On the stipulated $\beta_m\to\infty$ sequence this argument runs out of range. Neither the failure of this row bound nor (11) implies failure of the directional differences in (13).

## 8. P · Sharp covariance audit and what the common collar preserves

### Independent audit

I checked `DOCS/CONDITIONAL_EXPONENTIAL_MOMENT_CRITERIA_2026-12-27_SKYDIVE.txt` lines 34–42, SHA-256 `953C2B186232134BF5E4788935B346DF22E83863659014C39DFA1C4A8BC741E0`. The sharp factor, both equality constructions and the sign example are correct.

Let $\theta=\nu(A^c)<1$, use subscripts $A,B$ for conditioning on the event and complement, and normalize by subtracting range midpoints and dividing by positive half-ranges $M_1,M_2$. Zero ranges and zero deletion are immediate. With conditional mean pairs $(a,b)$ and $(c,d')$, the covariance defect divided by $\theta M_1M_2$ is the difference of the two normalized conditional covariances minus $(1-\theta)(a-b)(c-d')$. Cauchy on the two covariance bounds and this third term bounds its absolute value by $\sqrt{Q(a,b)Q(c,d')}$, where
$$
 Q(a,b)=2-(a+b)^2/2+(1/2-\theta)(a-b)^2 .
$$
For $\theta\le1/2$ maximize using $|a-b|\le2$. Above $1/2$ drop both nonpositive terms. Thus
$$
 |\operatorname{Cov}_{\nu_A}(U,V)-\operatorname{Cov}_\nu(U,V)|
 \le K(\theta)M_1M_2,\qquad K(\theta)=\theta\max(4(1-\theta),2).
$$
The first branch increases to 1 and the second increases from 1. On the first branch use both variables equal to the event sign. On the second take balanced signs equal on $A$, opposite on $B$. The conditional covariances are then $1,-1$ and all conditional means vanish. Both constructions attain equality at the join.

For the sign test put $d_0=\epsilon/4$, $P(U=u,V=v)=(1-d_0uv)/4$ on two signs, retaining all equal signs and fraction $1-\epsilon$ of each unequal cell using independent randomness. Both means vanish before and after. The exact retained covariance is
$$
 \frac{\epsilon/4+\epsilon^2/8}{1-\epsilon(1+\epsilon/4)/2}>0
$$
versus $-\epsilon/4$ originally, with loss at most $\epsilon$ conditional on both variables. Uniform conditional retention alone does not protect sign.

A sharper **sign-only** rule when conditional loss really is bounded by $\epsilon<1$ follows by scaling to $[0,1]$ and independently Bernoulli-randomizing the two coordinates given their values, independently of selection. Their means and covariance are preserved in each law, and each randomized cell retains fraction in $[a,1]$, $a=1-\epsilon$. For binary cell masses $p_{ij}$ a positive sign survives every such cell reweighting exactly when $a^2p_{11}p_{00}>p_{10}p_{01}$, by the determinant formula. For general bounded variables this is sufficient. In terms of $b=P(V=1\mid U=1)$ and $c=P(V=1\mid U=0)$ in the randomized table, $b-c>\epsilon/(2-\epsilon)$ suffices. Indeed the retained difference is at least $f_a(b)+f_a(1-c)-1\ge 2 f_a((1+b-c)/2)-1$, $f_a(x)=ax/(1-x+ax)$ convex. The sign margin is sharp at $b=1-c$ with diagonal cells minimally retained. Constant variables and empty rows give no strict positive sign. This argument needs a bound given both observables. It cannot be inferred from the small unconditional $\theta$ in the sharp absolute lemma.

### The actual event, kernels and thresholds

Use [4892D5 §§3,8](SKYDIVE_WILSON_EXTERIOR_RETENTION_AND_RING_TESTS_20261227_4892D5.md#L50), SHA-256 `076581638DFFD8C7E181C6DA9A3B4CEF7EA45AE5649EBE0B7557A5F453FBC3F0`. Fix $k=\lceil R^{1/4}\rceil$ or $\lfloor R/8\rfloor$, $s=6k^4$, $q=(4R+1)^4e^{-2s}$. At each slot use every translate of $\{0,\ldots,k\}^4$ contained in base radii $R+1$ through $2R-1$. Test the six faces per base of the translated $\{0,\ldots,k-1\}^4$. Let $G^-$ require each charge sum of $2-\operatorname{Re\,tr}U_p$ at most $48((8+6\log50)/6+4)s/\beta$. Double that ceiling for $G^+$. Use $G^-$ for evaluation, $G^+$ for restriction.

For the explicit normalized kernels, on the required late sequence $P_t((G^+)^c)\le nq$ even given the core links, first layers and outer exterior, for all their assignments. For every $W\in G^-$, $0\le j<R$, the normalized conditional law $Q_{ij,W;t}$ in the $i$th ball at $R+j$, tilted by $tu_iC_i$, loses at most $q$ on restricting to $G_i^+$, simultaneously for all real $t$ and signs. General versions only give almost sure assertions. The retained events never use a shrinking source.

For the key size check, `LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean` 61, 75–79, 109, 146–160, 440–444, `joint_moment`, supplies the ordinary charge exponential at $\beta/48$ for doubled twice sides and $0\le\beta\le N$. It is used before any change of density. On freezing a first layer at most $32(k+1)^3$ links per cube are lost. Dropping their incident faces and comparing the free-link density to the ordinary marginal costs $O(\beta k^3)$ in the exponential Markov estimate $e^{-4s}$, giving $\le e^{-2s}$ since $\beta/k\to0$. The core weight reads no free link there. With a partially frozen cube at $W\in G^-$ the frozen faces use at most the first threshold, leaving the same allowance under $G^+$. The free rectangle has at most $96(k+3)^3$ crossing faces by expanding and eroding its sides by one. Their full charge costs at most 4 each and normalized comparison costs at most $8\beta$ in log per face. The same eventual bound follows. Union over cubes gives the stated $q$ prices. This argument is on the unmodified carrier, independent of the held coarse field chart.

**Prices compared to the actual margins.** Take $nq\le1/2$ eventually and $\ell(x)=-\log(1-x)$.

* At $j=0$, on the retained exterior, $m_s$ and $z_u$ do not change at all. In a single slot the new normalized outer conditional partition equals $a_u$ times the conditional tilted retention divided by ordinary retention at that outer field. Consequently $|\log M_u^+-\log M_u|\le\ell(q)$ for each sign. A restriction that recenters the field changes the site by at most $32q$ in a single slot and multiplies both partitions by the same constant. With original centering there is no such drift. Retention at every first layer also means that an ordinary layer event of probability $p$ has restricted probability between $(1-q)p$ and $p/(1-q)$, with the same property in the matching tilted law. Thus the exceptional exponent in (1) is stable. There is no gain in a missing directional bound.
* For a nonnegative first-layer tester $B'$ of any rarity, the loss conditional on the core and layer is at most $nq$. Relative density error on these variables is at most $e_q=nq/(1-nq)$. Center a bounded $U$ of half-range $M'$ at its midpoint. Comparing the product expectation and telescoping the two means gives covariance error $\le3M'e_q P_t B'$. For $\psi_h(0)$ this is $48e_q P_t B'$, negligible against a fixed positive multiple of $R^{-5}P_t B'$. Without the conditional statement, an indicator has absolute error $\le8K(nq)$ and relative control via that error only if its mass is large enough. For example $p\ge e^{-\kappa R}$, $\kappa<12$, suffices with the smaller cubes for any fixed polynomial accuracy. No floor follows for arbitrary exterior tests that read the boxes. In the first-layer diagnostic the exponent $\kappa$ must also be chosen below the available exception exponent when using a truncated premise. None of these comparisons bounds an untruncated exponential from event averages.
* For $V_0=d\sum_i|u_i|$ the half-ranges of $C_i,S$ are $16d,16 V_0$. For the actual conditional-minus-global quantity $J_j(t,W)=\sum_i u_i^2\operatorname{Var}_{Q_{ij,W;t}} C_i-\operatorname{Var}_{P_t} S$, normalized restriction changes the result by at most
$$
 \Delta=256\big[d^2 K(q)\sum_i u_i^2+V_0^2K(nq)\big]
 \le1024 q(d^2\sum_i u_i^2+nV_0^2).
$$
  The global term retains every signed mixed covariance. On $G^-$ the first term is unnecessary for $j=0$. Integration against $1-t$ on $[0,1]$ and averaging over $j$ cost at most $\Delta/2$. Directly, conditional and global retention ratios in the normalized logarithms cost at most $n\ell(q)+\ell(nq)$ and the conditional $X$ score costs at most $32qV_0$. Thus $\Delta=O_c((n+n^3)R^{10}q)=o(1)$ for each fixed tuple in the required order, and the direct errors are smaller in scale. A proved restricted bound $J_j^+\ge-nC_v+\Delta$ suffices for the same uncut floor. A fixed per-slot slack works eventually. Strict sign at zero or an exact sharp threshold without slack would require a measured margin. I found no such signed Wilson margin in the cited statements.

### What this leaves for the full ring

`TheMixedDifferenceOfAWeightPassesToTheNextLevelWithTheFactorOneAcrossARingOfBlocks4D.lean` 678–688 and 1122–1139, `RingDensity.four` and `abs_log_integrals_fourPoint_le`, require a comparison after integrating the ring, plus retention of four integrals in the cut version. The $G^+$ estimate pays those numerical retention prices for the core weight and nonnegative first-layer or outer testers. The adjacent-layer coefficient in (11) concerns a different kernel. Neither calculation determines the mixed comparison through a thick ring. The required decay could still hold on the actual site and on the two signed changes of law.

## 9. Verification and next experiments

* **Source checks.** Read the pinned declarations as source and compared the cited module files with their pinned blobs. The mathematical derivations here are paper arguments. None is promoted to an axiom-checked theorem. No build or project script was run.
* **Geometry controls.** I enumerated the incident oriented positive faces of each selected pin at $b=6,13$ in lifted coordinates, using the exact four-link formula in the law module. The $112,123$ stencils gave respectively 10 and 12 distinct inner links, as many distinct pins, no selected normal transporter, exactly one crossing per pin with exactly one inner link and no face shared by the named pivot pair. These are local checks on the symbolic geometry, independent of choosing a physical cutoff.
* **Finite checks.** On the covariance formula I tested two conditional binary tables with each marginal in tenths, both extreme possible overlaps in each table, and $\theta=i/40$, $1\le i<40$. The maximal defect at each $\theta$ agreed with $K$ within $5\cdot10^{-16}$ in floating arithmetic. The proof above covers the continuum. The finite-volume example in §5 is an inequality certificate, independent of simulation.
* **Priority for the owners.** For a potential disproof of (1), test (8) against the original centered site and the actual two signs, keeping the uncut $M_u$ and the probability of remaining backgrounds. For a positive result, seek estimates on the differences in (13) at the budgets in (14) and the outer test (4), or on the weaker joint event tests of 4892D5 §7. None of the observed boundary detectors was shown to equal the propagated central observable. The physical full-annulus moment, all-label hypothesis, and continuum mass gap remain separate and unproved here.

