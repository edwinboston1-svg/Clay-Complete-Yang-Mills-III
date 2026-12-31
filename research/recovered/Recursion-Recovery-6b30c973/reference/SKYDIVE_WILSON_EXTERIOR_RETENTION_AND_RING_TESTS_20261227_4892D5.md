# III/master · Exterior retention under the Wilson core tilts and the ring comparison

**2026-12-27 UTC · Additive paper snapshot.** Source pin `4892d5454d7baa51dea753ed15351536c8803d97` on master. This follows [5E7040 §§4–9](SKYDIVE_PROJECTED_WILSON_LIKELIHOOD_20261227_5E7040.md#L148) and [6C4C54 §§2–7](SKYDIVE_WILSON_E112_E123_TILTS_20261227_6C4C54.md#L34). Throughout, S means source inspection, P means proved on paper, C means an implication with an unproved input, and O marks the missing Wilson estimate. All Lean module paths are relative to `LEAN/aperanton/Aperanton/`.

## 1. Decisions for integration

* **P. A common exterior event exists with excellent tilted retention.** The charge of every tested box in the annulus has a common upper budget. The complement costs $\le C n e^{-R}$ under the torus law and under **every** simultaneous signed tilt, including after conditioning on the outer exterior and the first exposed layer. The proof uses local projection and the actual Wilson density. It also gives a second test at which Hölder using the entire exterior succeeds and Hölder using the full source fails for every $p>1$.
* **P. This event cannot improve the uniform ring tests.** Every first-layer configuration remains accessible. The optimal logarithmic partition price in (17) of 5E7040 changes by $o(1)$ at most. The site comparison still requires the uncut uniform $R^{-5}$ estimate. Controlling a single good-event indicator is much weaker than controlling all tests on that event.
* **P. There is a separate obstruction to one direct specialization of root 2880.** In the physical law a single fixed-background ring chart has exponentially small mass in the number of blocks, under either sign and even without a tilt. Residual coarse-corner gauge rotations prove this. The argument does not apply unchanged to a step with the coarse field held.
* **P/C. Exact criteria.** Section 6 characterizes existence of the exterior cutoffs for the uniform tests of 5E7040 §7 by upper tails of three explicitly projected functions of the first layer. Section 7 gives a weaker, event-based criterion for the signed moment itself. It asks for lower tilted masses of specific events and a site covariance at the proper scale. The full pointwise Lean premise remains separate.

## 2. S · Which measures, fields and quantifiers

Fix the actual SU(2) carrier, the two-loop parameters, the schedule $K(m)\ge m$, and the wired tower $T'$ after the binary choices of `EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean` 1610–1615, 1655–1667, 1732–1741. Use $a=\ell/(2^mM)$, $N=2^{1+K(m)+m}M$, $R=\lfloor\delta/(16a)\rfloor$ and the same $\beta=\beta_m$ as there. At **each fixed** $0<\delta\le r_*$, eventually $4\mid N$, $N>8R+8$, $0<\beta\le N$, $\beta=\Theta_\delta(\log R)$. These follow from `SignedWilsonIntervals4D.lean` 125–128, `TwoLoopRescaledSchedule4D.lean` 144–153, 246–264, 439–456 and the SU(2) slope identification used in `EndTheoremOfSU2WithThreeTowerCarriesAndTheRemainingConjunctsOfTheNamedTower4D.lean` 240–251. We use the asymptotics of that schedule and do not prove the cold condition.

Write $P$ for the unmodified probability and for expectation, $dP\propto \exp(\beta\sum_p\operatorname{Re\,tr}U_p)\prod_e dU_e$ with probability Haar, unnormalized fundamental trace and one face for each ordered pair $\mu<\nu$ at each site. See `LatticeGaugeModel4D.lean` 334–342, 469–472, 499–503, 566–576, 604–611. For $h=(1,k,l)=(1,1,2)$ or $(1,2,3)$ let $E_h=8\mathbf a\cdot(\mathbf c-\mathbf b)$, where the vectors are the imaginary quaternion parts of the 01 face, the parallel-transported next-time $kl$ face and the present $kl$ face respectively, in the order $\mathbf a,\mathbf c,\mathbf b$. In particular $|E_h|\le16$. Put $\psi_h=E_h-P E_h(0)$ with the subtraction understood sitewise. This is the late-cutoff field after cancellation of $a^5$ with $a^{-5}$. See `IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean` 162–178, 456–464, 4696–4708, `TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean` 329–335, 369–381, 714–757 and `OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean` 913–919, 1743–1758.

For slot $i$ put
$$
 Y_i=z_i+\{0,\ldots,\lfloor R/2\rfloor\}^4,\quad d=|Y_i|=(\lfloor R/2\rfloor+1)^4,\quad
 C_i=\sum_{y\in Y_i}\psi_i(y),\quad u_i=\varepsilon_i\,32R/c_{h_i}.
$$
Here $c_h>0$ is fixed for each head, $\varepsilon_i=\pm1$, $S=\sum_i u_i C_i$ is the full simultaneous source, $X=d\sum_i u_i\psi_i(z_i)$ is the linear site observable. The symbol $H$ in the proposed retention inequality is **$S$** here. It differs from the projected linear score called $H$ in 5E7040. All laws below keep the source at full strength unless an interpolation $t$ is displayed.

The target order is fixed $c_h,\lambda,\gamma,r_*>0,D\ge1$, then every finite $n\ge1$, ordered head list with repetitions and mixtures, $0<\delta\le r_*$, then some $C_{n,h,\delta}\ge0,m_0$, then every $m\ge m_0$ and every placement with $a\,d_\infty(z_i,z_j)\ge\delta/3$ for $i\ne j$. This gives $d_\infty\ge16R/3\ge4R+5$ eventually. One event can depend on level and placement and must work for every sign, with base complement at most $C_{n,h,\delta}e^{-\gamma R}$. No extra cutoff is chosen after seeing a sign or exterior. Onsets here may be enlarged after fixing $n,h,\delta$.

For $0\le r<R$ integer let $\mathcal F_r$ be the exterior of the union of balls of link **bases** at radii $R+r$. Denote by $\mathcal O$ the analogous exterior at $2R+1$. Write $Q_{ir,W}$ for the one-ball Wilson conditional and $P_*^\omega$ for the conditional on the outer balls. The fields $C_i$ read bases within $\lfloor R/2\rfloor+1$. No face meets two of the relevant balls at a common radius, so the interiors are independent **conditional on the exterior**. This follows by factoring their normalized product Haar integrals. Define
$$
\begin{aligned}
 Z(t)&=P e^{tS},& L_t&=e^{tS}/Z(t),& dP_t&=L_t\,dP,\\
 Z_{ir,t}(W)&=Q_{ir,W} e^{tu_i C_i},&
 f_{r,t}&=P[L_t\mid\mathcal F_r]=\prod_i Z_{ir,t}/Z(t),&
 h_r&=P[X\mid\mathcal F_r].
\end{aligned}
\tag{1}
$$
The joint denominator generally differs from the product of the one-origin denominators. The normalized inner tilted kernel is $e^{t u_i C_i}dQ_{ir,W}/Z_{ir,t}(W)$. Under $P_*^\omega$ replace $Z(t)$ by $P_*^\omega e^{tS}$ for the tilt of that conditional law. The notation $f_r$ means $f_{r,1}$. It is the density of $P_1|_{\mathcal F_r}$ against $P|_{\mathcal F_r}$ lifted back using the base interior conditional. For $r\le s$, $\mathcal F_s\subseteq\mathcal F_r$ and $P[f_r\mid\mathcal F_s]=f_s$.

The signed paper target is
$$
 B_\varepsilon=\frac1R\sum_{r=0}^{R-1}(h_r-\log f_r),\qquad
 P[1_G e^{\lambda B_\varepsilon}]\le D^n .
 \tag{2}
$$
This is the exact sign of the integrated conditional-minus-global variance test, including the core oscillation. Differentiate $\log P[e^{tS}\mid\mathcal F_r]-\log Z(t)$ twice. The result is $\sum_i u_i^2\operatorname{Var}_{Q_{ir,W;t}} C_i-\operatorname{Var}_{P_t}S$. At zero the first derivative is $P[S\mid\mathcal F_r]$, so the difference to $h_r$ is the signed site-to-core correction. Integrating against $1-t$ gives (2). The fraction $\lambda$ is outside this calculation. The average of logs is used, with no implicit renormalization of the geometric mean. In particular (2) does not divide the exception allowance by a tilted mass.

**Source pointers.** `UVCompositeOperatorLocalization4D.lean` 369–374, 501–508, 522–527, 925–944, 2424–2444 gives the balls, normalization, average and floor. `MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean` 342–352, 367–375, 507–511 and `SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean` 124–137, 174–185, 235–251, 461–482, 704–716 give the core, full tilt, normalization, derivative sign and source. The latter's `JointExcessVarianceHyp` 766–794 asks for a pointwise bound on the same event for every field in it, every radius, signed source and $0\le t\le1$, plus the oscillation exponential and exception. `FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D.lean` 312–358 allows an existential annulus moment witness for all labels. This note studies the sufficient signed moment for two representatives. Neither Lean clause follows from retention alone.

## 3. P · A common purely exterior event retained on every relevant fiber

### Definition and assertion

The argument needs $N>8R+8$, $4\mid N$, $0<\beta\le N$, $R\to\infty$, $\beta\to\infty$, $\beta=o(R^{1/4})$, and the separated supports in §2. Take either
$$
 k=\lceil R^{1/4}\rceil\quad\text{or}\quad k=\lfloor R/8\rfloor .
$$
More generally one can take any integer $R^{1/4}\le k\le R/8$ eventually. In each annulus of bases $R+1\le d_\infty(x,z_i)\le2R-1$, take every translate $B$ of $\{0,\ldots,k\}^4$ wholly contained in that annulus. Use all six faces at each base in its translated $\{0,\ldots,k-1\}^4$. These $s=6k^4$ distinct faces read only links based in $B$. Define
$$
 D_p=2-\operatorname{Re\,tr}U_p,\qquad C_*=8+6\log50,\qquad K_D=48(C_*/6+4),
$$
$$
 G_k=\bigcap_{i,B}\left\{\sum_{p\in\mathcal P_B}D_p\le K_D s/\beta\right\},
 \qquad q_k=n(4R+1)^4 e^{-2s}.
 \tag{3}
$$
The intersection uses one fixed $k$ at a time. Both events can also be intersected at the sum of their costs. A box fits, for example by starting at offset $(R+1,0,0,0)$ from the center for large $R$. They are local gauge-invariant events in $\mathcal F_0$. They need not be measurable in every smaller sigma field $\mathcal F_r$. In particular one should not move the indicator through an arbitrary radius conditioning.

Let $\mathcal S_i$ comprise the links based at **exact** sup distance $R+1$ from $z_i$ and $\mathcal S$ their joint sigma field. Use $\mathcal S_i$ also for its sigma field. For all sufficiently late cutoffs, all allowed placements, all signs, and **every real $t$**, we have
$$
 P_t(G_k^c)\le q_k,\qquad
 P_t(G_k^c\mid\mathcal S\vee\mathcal O)(s_0,\omega)\le q_k
 \quad\text{for every fixed }(s_0,\omega).
 \tag{4}
$$
This is a statement about the explicit normalized positive finite-volume Haar kernel. For an arbitrary version of conditional expectation the statement is almost sure. The same conclusion holds on fixing only $\mathcal O$, only $\mathcal S$, or neither. With one slot it holds under every $P_*^\omega$ and its normalized tilt. For a general tuple one may use the single-slot bound without $n$ for the single annulus, even with other core sources present. Neither volume outside the annuli nor the magnitude or signs of the core coefficients enter the price. In fact any strictly positive continuous multiplier reading only the core links cancels in the local conditioning used below.

At $k=\lceil R^{1/4}\rceil$, $s\ge6R$ and $q_k\le n e^{-R}$ eventually. Thus the exceptional coefficient can be $n$, the decay exponent 1, and the geometric and coupling onset precedes placement, boundary, sign and $t$. For $k=\lfloor R/8\rfloor$ the cost is $n\exp(-\Omega(R^4))$ up to the displayed polynomial. For fixed $n$ take the onset so $q_k\le1/2$. The tilted partition **retained fraction** then is at least $1-q_k$, its negative logarithm at most $2q_k$. For example given the outer exterior it is
$$
 \frac{P_*^\omega[1_{G_k}e^{tS}]}{P_*^\omega e^{tS}}\ge 1-q_k.
$$
Conditional on $\mathcal F_0$ itself the event is already decided. There is no uniformly positive lower bound on that indicator at every entire exterior.

### Proof with a fixed first layer

1. On a test cube freeze all other links, and also any layer links being prescribed. At most $m_B\le32(k+1)^3$ links in the cube are frozen by $\mathcal S$. Each relevant sup sphere is contained in eight coordinate hyperplanes, each contributing at most $(k+1)^3$ bases, with four directions per base. Separation excludes any other slot's layer in this cube. The outer exterior is disjoint from it. No source reads the remaining links. Even the transport link of a core summand lies in its own radius $\lfloor R/2\rfloor+1$ ball. Thus conditioning the **normalized** $P_t$ on all these fixed links gives exactly the ordinary Wilson kernel on the free ones.

2. Drop the at most $6m_B$ tested faces reading a frozen link inside the cube. They cost at most $24m_B$ in charge since $0\le D_p\le4$. Let $\mathcal P'$ be the remaining fixed set, determined by geometry. Its charge depends only on free links. If the cube fails (3), its remaining charge exceeds $K_D s/\beta-24m_B$.

3. Compare the free-link kernel at two different frozen fields. Only faces crossing from the free set to its complement can affect its normalized density. For a whole cube at most $6[(k+3)^4-(k-1)^4]$ faces cross, by enlarging and eroding the cube of bases by one. Removing the prescribed links adds at most $6m_B$. Each term in the action changes by at most $4\beta$ and the normalization doubles the logarithmic bound. Terms independent of free links cancel. The density ratio is bounded above by $e^{w_B}$ where
$$
 w_B=48\beta[(k+3)^4-(k-1)^4+m_B] .
$$
Compare to **every** frozen field and integrate the reference field using its ordinary $P$ marginal. This compares the kernel to the unconditional $P$ marginal of the free links at the same $N,\beta$. All denominators are positive for every frozen field.

4. `LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean` 61, 75–79, 109, 146–160, 440–444, `joint_moment`, gives
$$
 P\exp\left[(\beta/48)\sum_{p\in\mathcal P'}D_p\right]\le e^{C_*|\mathcal P'|/6}.
$$
This is used only under its original isotropic law with sides divisible by 4 and $0\le\beta\le N$. The comparison in step 3 and exponential Markov give the conditional failure bound
$$
 \exp\big[-4s+\beta m_B/2+w_B\big]\le e^{-2s}.
 \tag{5}
$$
The last inequality holds whenever $\beta m_B/2+w_B\le2s$, eventually since $\beta/k\to0$. All estimates hold for every assignment of the fixed links. Integrating the other links at a fixed $(s_0,\omega)$ is legitimate by finite Haar integration of the strictly positive density. There are at most $n(4R+1)^4$ tests. A union bound proves (4) without independence of the overlapping cubes.

### Nonvacuity and comparison of scales

For either choice of $k$, eventually
$$
 P(G_k^c)\ \ge\ e^{-C s}
 \tag{6}
$$
for an absolute constant $C$. In a single tested cube take $j=\lfloor K_Ds/(2\beta)\rfloor+1$ disjoint 01 faces. Using even offsets in every direction supplies at least $k^4/16$ such faces, enough eventually since $\beta\to\infty$. On each force one link near $-I$ and the other three near $I$ in operator distance $1/16$. The holonomy lies within $1/4$ of $-I$, giving deficit greater than 2. The $4j$ individual constraints each cost at worst a probability factor $p_H e^{-24\beta}$, $p_H>0$ the Haar mass of that ball, by the six faces incident on one link. Successive integration gives (6) since $\beta j=O(s)$ here. The event is therefore genuinely selective and at the smaller choice of $k$ the logarithm of the failure probability has order $R$ for fixed $n$.

### The projected Hölder test on these very events

For an exterior event $A\in\mathcal F_0$, $p>1$ and $f=f_{0,t}$,
$$
 P_t(A^c)=P[1_{A^c} f]\le P(A^c)^{1-1/p}\|f\|_{L^p(P)},\qquad
 \|f\|_p\le\frac{Z(pt)^{1/p}}{Z(t)} .
 \tag{7}
$$
The second bound is conditional Jensen. The same identity applies on an outer fiber with its own normalization. Write $D_p^{\rm ext}=\log P f^p/(p-1)$. The log of the first upper bound in (7) is $(1-1/p)(D_p^{\rm ext}+\log P(A^c))$. To infer retention at least $\zeta$ by this route it is enough that this number be at most $\log(1-\zeta)$. A margin matters for $p$ approaching 1. At each fixed box, some $p>1$ makes the bound strictly less than one exactly when $D_{\rm KL}(P_t|_{\mathcal F_0}\Vert P|_{\mathcal F_0})<-\log P(A^c)$, by convexity of $\log P f^p$ and differentiation at 1. This is the **forward** divergence.

At radius $R$, the crossing-face argument of step 3 gives for every $t$ and sign
$$
 e^{-nw}\le f_{0,t}\le e^{nw},\qquad
 w=48\beta[(2R+3)^4-(2R-1)^4].
 \tag{8}
$$
It compares positive interior expectations at any two exteriors and then with their mean. Thus $D_p^{\rm ext}\le nw$ for all $p>1$ by $P f=1$. This holds on the outer fibers as well. For the large cubes, (3)–(4) and $nw=o(s)$ at each fixed $n$ make the **entire exterior** Hölder test work already at $p=2$. The bound is $q_k^{1/2}e^{nw/2}$, eventually at most $e^{-s/2}$. For the small cubes (6) and $w=\Theta(\beta R^3)$ show that substituting this surface price into (7) cannot certify retention, even with a varying $p$. No lower bound of order $w$ for the actual projected divergence is inferred.

There is also a successful **smaller projection** for the small cubes. For each single test cube $B$ project $L_t$ to its own links. Step 3 with $m_B=0$ bounds the ratio of the $P_t$ and $P$ marginals on that cube by $e^{w_B}$, by mixing the same conditional kernels with their two different exterior laws. This is an essential bound for $P[L_t\mid U_B]$ and costs $o(s)$. Each original test failure has $P$ probability $\le e^{-4s}$. Hölder at $p=2$ therefore bounds its tilted probability by $\exp(-2s+w_B/2)$. The union bound suffices. The stronger bound (5) also treats the frozen layer and gives (4) directly. These are actual estimates for the proposed events, without a global smallness assumption on $D_p^{\rm ext}$.

**Check on Half-Bit's full-law obstruction.** For $t=1$ under the joint growing source, let $U=\sum_{i,y\in Y_i}|E_i(y)|$. For every fixed $\epsilon>0$,
$$
 P_1[U\ge(16-\epsilon)nd]\to1
$$
if the $c_h$ are fixed. Indeed $V=d\sum_i|u_i|$ and after deterministic centering cancels the uncentered log partition is at least $16V-144 V/R-12nd[24\beta+\log(3\pi^3/8)+3\log R]$ by 5E7040 §8 (21). On the opposite event the exponent is at most $16V-\epsilon nd\min_i|u_i|$. The nonnegativity of the deficits $16-\varepsilon_iE_i$ justify the use of the minimum coefficient. Under $P$, $P e^{(\beta/384)U}\le e^{C_*nd/2}$ by the charge estimate on at most $3nd$ faces with total coefficient at most 8 on any one deficit. The entropy inequality, obtained by nonnegativity of divergence to the $U$-tilt, gives
$$
 D_{\rm KL}(P_1\Vert P)\ge(\beta/384)P_1 U-C_*nd/2
 \ge(1/24-o(1))nd\beta .
$$
This lower bound holds for all Rényi divergences $D_p(P_1\Vert P)$, $p>1$, by convexity. The same extremizer bounds $\log\|L_1\|_\infty=O_{c,\delta}(nd\beta)$. In particular (6) makes the full-law Hölder certificate fail for **both** cube sizes for every $p>1$ eventually. The distinction persists even though (4) holds. Half-Bit's single exterior plaquette example has the same local mechanism. A four-link set touches at most 24 faces, giving the claimed uniform price $192\beta$ by step 3's density comparison. Its particular event and the many-box event (3) are distinct.

## 4. P/C · What root 2880 buys on an uncut ring

**S.** Write Ring for `TheMixedDifferenceOfAWeightPassesToTheNextLevelWithTheFactorOneAcrossARingOfBlocks4D.lean`, imported at `LEAN/aperanton/Aperanton.lean` 2880. Ring 410–430, 458–464 define the tree reconstruction, integrate the ring variables and recover the Haar integral. At 678–688, `RingDensity.four` is a **hypothesis** about the ring-integrated kernel $K(x,y)$, at all inside pairs $x,x'$ and outside pairs $y,y'$,
$$
 K(x,y)K(x',y')\le e^\eta K(x,y')K(x',y).
 \tag{9}
$$
Ring 571–573, 631–638, 653–661, 812–817 and 845–851 give the inside/outside hypotheses and `RingDensity.ratio`, `RingDensity.cov` with exponent $\eta+b$ for allowed outside oscillation $b$. For pure outside tests $b=0$. Ring 992–1002 retains the weighted losses after cutting. Ring 1122–1139, `abs_log_integrals_fourPoint_le`, requires the cutoff fraction in all **four** integrals. Ring 1431–1443, 1494–1512, 1529–1555 use a chart or a held weight, positivity, explicit cutoff, and further step hypotheses.

Take blocks of side 2, inside covering the source support and inside plus ring within radius $R$. There is room for a thick ring at all late cutoffs. For the physical uncut law the density is positive and gauge invariant. The inside traces read the inside links in tree gauge. In an integral against an invariant function one can average a pure exterior tester over gauge transformations equal to the identity at the block corners. That averaging leaves it a function of the exterior links only, since the gauge transform of a link uses that link and the two gauge values. It now reads only outside non-tree links in tree gauge. This matches the Ring support restrictions, as detailed in 5E7040 §7.1. The same reasoning works with invariant cutoffs. One cannot assume a general tester is gauge invariant from the outset.

For one origin and $u=\pm32R/c_h$ write
$$
 A_u=e^{uC},\qquad m=P[\psi(0)\mid\mathcal F_0],\qquad
 z_u=P[A_u\mid\mathcal F_0],\qquad
 a_u=P[A_u\mid\mathcal O],\qquad M_u=\sup_\omega a_u(\omega).
 \tag{10}
$$
Here $a_u,M_u$ are **positive partitions**, so $\log M_u$ is $b_u$ of 5E7040. They include the same deterministic centering as $z_u$. The all-configuration supremum equals the essential supremum by continuity and full support. When referring to one origin, the sigma fields in (10) concern that one ball.

For every bounded nonnegative $B$ on $\mathcal F_0$ and $B'$ on $\mathcal O$, integrating (9) against $A_u(x)B'(y)B(y')$ gives
$$
 P[A_u B']P B\le e^{\eta_t} P B'\,P[A_u B] .
 \tag{11}
$$
This costs one $\eta_t$, independent of how large $|u|$ is. The source on the inside cancels from the four-point ratio itself. Equivalently a bound on the oscillation of $\log z_u$ by $\eta_t$ suffices. The **optimal** price for (11) is the weaker one
$$
 \eta_t^{\rm opt}(u)=\log M_u-\log\operatorname*{ess\,inf}z_u .
 \tag{12}
$$
Test upper and lower level sets separately to prove necessity. The converse is immediate from conditioning. In particular (11) is a directional partition ratio. A bound for all inside probes or both orientations is stronger.

For the site the desired estimate is
$$
 |\operatorname{Cov}_P(\psi(0),B)|
 \le (e^{\eta_s}-1)P|\psi(0)|\,P B,\qquad
 e^{\eta_s}-1\le K_s\beta/R^5 .
 \tag{13}
$$
Its exact relative constant is $\|m\|_\infty/P|\psi(0)|$. By the charge and two-link bounds of 5E7040 §8,
$$
 \frac1{64(1+12\beta)}
 \le P[|\psi(0)|\mid\mathcal F_0],\qquad
 P|\psi(0)|\le384 C_*/\beta .
 \tag{14}
$$
The lower bound holds for every exterior for the physical kernel. The two pivot links $(\hat1,0),(\hat0+\hat l,k)$ lie inside. Conditional on the remaining links two independent fair transverse signs give magnitude at least $1/[8(1+12\beta)]$ with probability at least $1/8$, for any fixed center. Integrate out the remaining links. Thus (13), up to a change of fixed constants, is precisely $\|m\|_\infty=O(R^{-5})$.

**A part of the four-integral test that is now paid.** Take $\rho$ equal to the physical Wilson weight, $\chi=1_{G_k}$, $f=A_u$ (or $e^{tS}$ for the tuple), and $g$ a bounded nonnegative test of $\mathcal S\vee\mathcal O$ with nonzero base mean. Then (4) gives
$$
 P[\chi f^i g^j]\ge(1-q_k)P[f^i g^j]\qquad(i,j=0,1).
$$
Indeed condition $g$ against (4) in the base law for $i=0$ and in the normalized tilted law for $i=1$. This supplies exactly the four numerical retention premises `hc00`, `hc10`, `hc01`, `hc11` in Ring 1129–1135 at $\eta_{\rm loss}=-\log(1-q_k)$. Such testers suffice to detect the uncut extrema of (11) because $z_u$ only reads the first layer, as proved in §6. They also suffice to detect the site extrema. Gauge averaging preserves the indicated tester supports. For the one-core application the ring can be chosen with all its blocks and the inside contained in radius $R$, so these really are outside tests. This does not prove the separate `RingDensity` premise at 1123 or a single ring decomposition for an arbitrary union of cores. For an unrestricted $\mathcal F_0$ tester such as $1_{G_k^c}$ even the ordinary retained mass can be zero.

**Where the direct argument stops.** The bare Wilson action has zero mixed difference between separated inside and outside at a **fixed** intervening field, as no face meets both. After integration, even a weight $D(x,v,y)=e^{Jxv+Jvy}$ on three fair signs gives $K(x,y)=\cosh(J(x+y))$ and ratio $\cosh^2(2J)$ on opposite pairs. The same logical distinction applies to Ring 82–85 versus 678–688. The term $M=0$ for a pointwise potential in `RingData.mixed` does not erase the term `covAcross` after integration. The physical upper bound available by (8) and comparison at two exteriors is $\eta_t^{\rm opt}\le w$: compare $z_u$ directly between any two fields, then average one to obtain $a_u$. This is $O(\beta R^3)$, whereas (11) needs $O(1)$. For a site, comparing densities across a fixed-size ball around the operator gives at best a crude log cost $O(\beta)$ by this method, with no gain with $R$.

**A test on the integrated kernel.** For fixed $x,x'$ let $L(y)=K(x,y)/K(x',y)$, with positive minimum $l$ and maximum $h$. Then
$$
 \sup_\nu\frac{\operatorname{Var}_\nu L}{(\nu L)^2}
 =\frac{(h-l)^2}{4hl}.
$$
Indeed $(h-L)(L-l)\ge0$ gives the upper bound after optimizing at $\nu L=2hl/(h+l)$, attained by a two-point law at the extremes. Hence (9) is equivalent to a bound $\sinh^2(\eta/2)$ for all inside pairs and all outside probability laws $\nu$. The natural law proportional to $K(x',y)\,dy$ gives the necessary $\chi^2$ bound between the **normalized exterior rows**. In particular a witness $g$ with
$|P_x g-P_{x'}g|>\sinh(\eta/2)\sqrt{\operatorname{Var}_{P_{x'}}g}$
would rule out that four-point price by Cauchy–Schwarz. This diagnostic requires integrating all ring links. A violation for some inside probe need not violate the two specific directional tests (11).

## 5. P · Why a direct fixed chart does not have the required mass

There are two distinct issues with the chart specialization. Holding $V$ in a block step changes the weight. Even if the weight is set to the original Wilson density, one fixed chart as defined in the source has a mass obstruction.

**S.** `RelativeMixingOfAMeanAcrossARingOfBlocksWithAnyCouplingsOfTheWeight4D.lean` 260–281 defines `ringCutoff` as the indicator of `regNonTreeChartEvent4D` multiplied by inside and outside cutoffs in $[0,1]$. Lines 476–487, 623–645, 648–663 give `ChartFourPoint`, `RingData` and the number $M+\mathrm{covAcross}$ under the chain, inner, outer and mixed hypotheses. `LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D.lean` 757–771, 842–847, 1181–1196 assigns non-tree links by base block and requires membership in a translated exponential cube for **every** such link in $\Gamma$. There are 49 per block. `CovariantStapledBlockGauge4D.lean` 530–531, 816–849, 873–884 and `SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D.lean` 285–291 give the residual corners, the 15 tree edges, the path from the block corner, and the tree-gauge-fixed link.

**P. Residual gauge bound.** Fix a nonempty set of blocks $\Gamma$, a deterministic background $W_{\rm bg}$, and chart half-side $r_{\rm sf}>0$ satisfying the radius bound of Ring 1437–1439. Denote the Haar mass of the one-link exponential cube in the carrier by $p_{\rm ch}$. Then for the physical law and all simultaneous tilts of §2,
$$
 P_t(\mathrm{ringCutoff})\le p_{\rm ch}^{\,\lceil|\Gamma|/2\rceil},
 \qquad p_{\rm ch}\le 1/2 .
 \tag{15}
$$
This uses the actual residual gauge freedom. It does not require an independence approximation to the Gibbs law.

* The coarse side $N/2$ is even. Choose the more numerous parity of the time coordinate of the blocks in $\Gamma$. For each selected block $b$ take the fine temporal link $2b+\hat0\to2b+2\hat0$. It is a non-tree link assigned to $b$, crossing to $b+\hat0$. The selected starts and destination blocks are disjoint, including at the periodic seam.
* Perform a gauge rotation constant on each selected block, independently Haar at the selected starts and identity on all other blocks. Under a general block-constant rotation $g$, the intra-block path is conjugated by $g_b$. Thus the tree-fixed value on a crossing link transforms by $g_b W_e g_{b+\hat0}^{-1}$, by the definitions above. For the selected edges this is $g_b W_e$. At each fixed original field these values are independent Haar after the auxiliary rotations. The full Wilson weight times $e^{tS}$ is invariant because the fields are traces of closed transported expressions. Integrating the rotated indicator first proves (15). This remains valid on an outer conditional if the gauge changes fix every frozen link, for example for selected blocks contained in the radius $R$ ball with exterior beyond $2R+1$.
* To verify $p_{\rm ch}\le1/2$, `BallInteriorGaugeAndAnisotropicCubeSubGamma4D.lean` 644–662 and `SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D.lean` 1383–1390 put the Euclidean norm below $\sqrt{\mathrm{blockFibreLieDim}}\,r_{\rm sf}<\mathrm{haarChartRadius}$. `LieExpHaarJacobian4D.lean` 194–195, 1998–2007, 2044–2045, 2115–2140 gives the Frobenius isometry, radius at most $1/10$ and $\|\exp X-I\|_F\le2\|X\|_F$. Hence the cube is within operator distance $1/5$ of $I$ and is disjoint from its negative. The carrier is the fundamental SU(2) image, containing $-I$, by `ClayYangMillsDefs.lean` 988–994, the law module 334–342, 469–472 and `SimpleLieMatrixReduction4D.lean` 215–223. Haar invariance gives the claim.

In particular the uncut physical law cannot have near-unit mass in that single fixed chart. For a growing ring the retained fraction tends to zero even for the actual gauge-invariant tilted weights. The four-integral lower bounds of Ring 1129–1135 would have to pay at least $\lceil|\Gamma|/2\rceil\log 2$ already in the base integral if this were the chosen cutoff. A union of $J$ fixed charts costs at most $J\,2^{-\lceil|\Gamma|/2\rceil}$ in retained probability. The argument also works for a background fixed by data invariant under these rotations. It does **not** cover a background that tracks those rotations or the held law `heldWeight k W V` at a fixed coarse field. The invariance required of that density in Ring 1496–1500 fixes coarse corners, while the rotations in this proof change them.

**Minimal repair of this particular loss.** For a chart condition on just the selected edges, the auxiliary orbit average is exactly $p_{\rm ch}^{\#\mathrm{selected}}$. It multiplies every integral of a fully gauge-invariant test by that same factor and cancels in normalized comparisons. For the full chart the remaining constraints on other edges can couple to these rotations. The selected-edge observation alone cannot remove their loss. Possible next steps are to derive the needed four-point inequality directly for the uncut ring mass, or to integrate the residual rotations and prove a comparison for the resulting quotient law, including the new weights. A small unnormalized chart mass by itself does not disprove (9). No claim about the effectiveness of the active held-field ladder is made.

## 6. P · Exact obstruction to gaining the uniform tests just by retaining a collar

The finite Markov property here has a specific width. A face based at $y$ uses only bases $y,y+\hat\mu,y+\hat\nu$. These have pairwise periodic sup distance at most 1. Therefore any face crossing the ball of radius $R$ reads outside it only at distance $R+1$. The exterior-only terms cancel in the normalized quotient. Thus $z_u$ and $m$ of (10) are functions of $\mathcal S_1$ at one origin. This sharper fact follows from the face formula at law lines 566–571 even though the general Lean lemma uses a two-site padding.

### Exact constants for a purely exterior cut

Let $G\in\mathcal F_0$, $P(G)>0$, $P^G=P(\cdot\mid G)$, $p=P[G\mid\mathcal O]$. Write $P[G\mid\cdot]$ for conditional probability. On $G$, the cut conditional site mean given $\mathcal F_0$ is still $m$, and its cut conditional partition is still $z_u$. This holds almost surely for the cut law. Consequently the optimal cut versions of the relative site price and the logarithmic comparison price in (13) and (11) are exactly
$$
 \frac{\operatorname*{ess\,sup}_{G}|m-P^G\psi|}{P^G|\psi|},\qquad
 \log\operatorname*{ess\,sup}_{p>0}\frac{P[1_G A_u\mid\mathcal O]}{p}
 -\log\operatorname*{ess\,inf}_{G}z_u .
 \tag{16}
$$
The proof tests nonnegative functions of the indicated sigma fields, using upper and lower level sets. Zero cut mass fibers impose no test. The denominator of the site ratio is positive by (14). The retention price used in 5E7040 (18) is a separate **unnormalized** outer test
$$
 \operatorname*{ess\,sup}P[1_G A_u\mid\mathcal O]\ge\zeta M_u.
 \tag{17}
$$
The supremum is over outer fields under the base law. A lower bound on the tilted fraction for every outer field suffices for (17). Base or tilted mass averaged over the torus alone need not imply it.

For $G=G_k$ at one origin, every set of positive layer mass has positive intersection with $G$ by (4). Hence the essential infimum in (16) is the uncut infimum. Both $p$ and $P[1_G A_u\mid\mathcal O]/a_u$ are between $1-q_k$ and 1. The difference between the cut price in (16) and (12) has absolute value at most $-\log(1-q_k)$. Also $|P^G\psi|\le32 q_k/(1-q_k)$ and $P^G|\psi|$ differs from $P|\psi|$ by at most $32q_k/(1-q_k)$. Thus a relative site price $O(\beta/R^5)$ on this cut is equivalent to the same order uncut. This is a matched limitation on the actual retained event. Testing just $1_G$ would only see $|\operatorname{Cov}_P(\psi,1_G)|\le32q_k$.

There is a larger class with the same issue. If $\chi$ is a strictly positive function only of the outside variables of a fixed ring, multiplication by $\chi$ cancels in (9) pointwise. For a zero-one exterior cut it merely restricts the pairs of outside observations. If the conditional test functions depend only on an exposed layer and every layer value remains available up to null sets, their extreme values cannot improve. For example an event on a single plaquette whose links are strictly beyond the layer has positive conditional probability at every layer whenever it has positive Haar probability. For the outer price one should still check (17) or the upper-law retention. A small mean error in a correlation against the cutoff does not address arbitrary rare testers on the event.

### A necessary and sufficient first-layer condition for the uniform exterior route

Here is a way to decide which purely exterior cuts could help. Keep all constant and cutoff quantifiers of §2 at **one origin**. Allow fixed changes of positive constants. Define the following event on the first exposed layer for $J_s,J_t\ge0$ fixed before $\delta$,
$$
 T=\{|m|\le J_s/R^5\}
   \cap\bigcap_{u=\pm32R/c_h}\{z_u\ge M_u e^{-J_t}\}.
 \tag{18}
$$
Then the following are equivalent as existence statements.

* There is an exterior good event with exponentially small ordinary complement, site price $\le K_s\beta/R^5$ in (16), core log price $\le K_t$ there for each sign, and (17) for some fixed $\zeta>0$. Separate events for the site and the individual partition tests are also allowed in this direction.
* For some fixed $J_s,J_t,\gamma>0$, $P(T^c)\le C_{h,\delta}e^{-\gamma R}$ eventually at each fixed $\delta$.

**Forward.** The site condition on its event implies the first inequality in (18) with a fixed $J_s$, by the upper bound in (14), $P^G|\psi|\le P|\psi|/P(G)$ and $|P^G\psi|\le32P(G^c)/P(G)$. The cut normalized outer supremum in (16) is at least $\zeta M_u$ by (17) and $p\le1$. Thus $z_u\ge\zeta e^{-K_t}M_u$ on the corresponding event almost surely. Intersect those finitely many events and sum their exceptional coefficients. Only the conclusion about $T$ needs to survive this intersection.

**Reverse.** Write $q=P(T^c)$ and define
$$
 V=\{P[T\mid\mathcal O]\ge1/2\},\qquad G=T\cap V.
$$
Then $P(G^c)\le3q$ by Markov. On $V$, $p\ge1/2$ and $P[1_G A_u\mid\mathcal O]/p\le2 M_u$ for both signs. Off $V$ there is no cut mass. Hence the log price in (16) is at most $J_t+\log 2$. The site numerator is at most $2J_s/R^5$, since $P^G\psi=P^G m$. Its denominator is at least $1/[64(1+12\beta)]$ by (14). This pays the stated relative price with fixed coefficient once $\beta\ge1$. Moreover on $V$,
$$
 P[1_G A_u\mid\mathcal O]\ge\tfrac12 e^{-J_t} M_u
$$
by the tower property, so (17) holds. In the global normalized tilt,
$$
 P_u(G)=\frac{P[1_G A_u]}{P A_u}\ge e^{-J_t}P(G).
$$
This verifies fixed positive global retention for both signs on **one** event. On outer fields outside $V$ the fraction for this auxiliary $G$ is zero. The construction proves exactly the required supremum criterion. It does not establish uniform retention on every outer field for that $G$. For the stronger requirement one could, for example, impose a uniform positive lower bound on $P[T\mid\mathcal O]$ and use $T$ itself.

**Locality and tuples.** The auxiliary filter $V$ reads the outer exterior. It is unnecessary in the event fed to the product argument. Use $T$ itself, which reads only the layer at $R+1$. Translate it to each slot, intersect, and write $T^{(n)}$ for the intersection. The exception coefficient adds. For each sign vector $Z(1)\le\prod_i M_{u_i}$ by conditioning on the outer exterior, since each $M_{u_i}$ is a one-ball maximum and no face meets two outer balls. On $T^{(n)}$,
$$
 f_0\ge e^{-nJ_t},\qquad |h_0|\le n\,32 J_s/\min_h c_h .
 \tag{19}
$$
In particular the simultaneous tilted fraction is at least $e^{-nJ_t}P(T^{(n)})$. This is an exponential-in-length bound with fixed per-slot price. Equation (4) gives stronger retention for its different event. The constants in (19) never use $n$ in a source or a single-slot exponent. The smallest-radius truncation below transfers (19) to (2).

**O.** The bad set in (18) is the exact missing input for existence of the uniform exterior tests with (17). Removing sufficiently rare *specific* first-layer values could help. The charge event (3) cannot do so. This result neither proves that (18) holds nor requires it for a more flexible moment argument.

## 7. P/C · A weaker test using only probabilities of projected events

In this section all tests use the **whole tuple** of (1), the same cutoff, and all its signs. There is no worst-case outer partition. Put $B_{\varepsilon,0}=h_0-\log f_0$. Let $T$ now denote an arbitrary event of the joint first layers $\mathcal S$, $p=P(T)$. With some fixed $A\ge0$, $L,\kappa>0$ before the tuple, suppose for $p\ge e^{-\kappa R}$ that
$$
 \left|P[1_T X]\right|\le p\big(An+L\log(1/p)\big),\qquad
 P_1(T)\ge e^{-An}p^{1+L}.
 \tag{20}
$$
The first term is a covariance since $PX=0$. The second is a **lower** bound on tilted event mass, with $P_1$ recomputed for each signed tuple. It is neither an upper tail of the forward density nor a requirement that the tilted complement of each good set be small. For one origin the first bound requires
$$
 |P[\psi(0)\mid T]|\le\frac{c_h}{2R^5}\big(A+L\log(1/p)\big)
$$
as a consequence, since $d|u|\ge2R^5/c_h$. The actual test uses $d|u|$ as in (20).

**Sufficiency.** The two functions $h_0$ and $f_0$ are $\mathcal S$ measurable by factorization and the one-layer Markov calculation. Apply the first test to the two tails of $h_0$, and the second to $\{f_0<e^{-An-v}\}$. For $0\le v\le L\kappa R$ each of these three tails at height $An+v$ has probability at most $e^{-v/L}$. For instance on the last one $P_1(T)\le e^{-An-v}p$, so either $p$ is below the floor already or $p^L\le e^{-v}$. Delete the three tails at $v=L\kappa R$ for every sign vector. This costs at most $3\cdot2^n e^{-\kappa R}$ under $P$. On the remaining event $G_0$, integrating the tail of the maximum of $|h_0|,-\log f_0$ gives
$$
 P[1_{G_0}e^{\lambda B_{\varepsilon,0}}]
 \le e^{2\lambda An}\left(1+\frac{6\lambda L}{1-2\lambda L}\right),
 \qquad 0<2\lambda L<1 .
$$
Indeed $B_{\varepsilon,0}$ is at most twice that maximum. Only the specified tails need be tested. Costs independent of $n$ can be absorbed into the per-slot constant. Excision is part of the target. No untruncated moment is inferred.

**Necessity up to constants for the smallest-radius version.** Suppose the smallest-radius signed bound holds at $\lambda>0$ and $D^n$ off one common exception $C e^{-\gamma R}$. Hölder as in 5E7040 §3 gives for $q=\lambda/(1+\lambda)$ and $s=\lambda/(2+\lambda)$,
$$
 P[1_{G_0} e^{\pm q h_0}]\le D^{n/(1+\lambda)},\qquad
 P[1_{G_0} f_0^{-s}]\le D^{2n/(2+\lambda)} .
$$
For the second inequality multiply the two opposite signed exponentials raised to $s/\lambda$ by $f_{0,-}^s$, where $f_{0,-}$ here means the full opposite-source exterior density. The three Hölder shares sum to 1 and $P f_{0,-}=1$. Choose $0<\kappa<\gamma$. Uniformly for $p\ge e^{-\kappa R}$ one has $P(T\cap G_0)\ge p/2$ eventually. Hölder gives
$$
 P_1(T)=P[1_T f_0]\ge
 (p/2)^{1+1/s}\,(D^{2n/(2+\lambda)})^{-1/s}.
$$
Jensen applied to $1_{G_0}(\pm h_0)$ conditional on $T$ bounds either mean by $q^{-1}\log(1+D^{n/(1+\lambda)}/p)$. The discarded part of the mean is at most $32d\sum_i |u_i|\,C e^{-(\gamma-\kappa)R}$, eventually $\le n$. This proves (20) with enlarged fixed coefficients. No uniform bound for arbitrary outer backgrounds has been inserted.

**Transfer to the required radii.** For each $r$,
$$
 h_r-\log f_r\le P[B_{\varepsilon,0}\mid\mathcal F_r]
$$
by nesting and convexity of $-\log$. A restricted moment cannot be substituted directly. Set $p_r=P[1_{G_0^c}\mid\mathcal F_r]$ and take $G=\{\overline{p_r}\le e^{-\gamma R/2}\}$ where the bar is the exact $1/R$ average. Markov gives $P(G^c)\le C e^{-\gamma R/2}$. On $G$,
$$
 B_\varepsilon\le \overline{P[1_{G_0} B_{\varepsilon,0}\mid\mathcal F_r]}
    +96d\sum_i |u_i|e^{-\gamma R/2},
$$
using $|X|\le32d\sum|u_i|$ and $|\log f_0|\le64d\sum|u_i|$. Jensen on the truncated score now gives (2) with a fixed change of $D$. If starting from (20) use its new exceptional coefficient and $\gamma=\kappa$. The same transfer applies to (19), using the event and constants in §6. This is one-way for the radius average. The nested two-point family of 5E7040 §3 shows the reverse need not hold.

**Even weaker if only the averaged criterion is needed.** Set $h=\overline{h_r}$ and $W=\prod_r f_r^{1/R}$ on the common base. In (20) test all $T\in\mathcal F_0$ above the floor and use $P[1_T h]$ and $P[1_T W]$. This is equivalent up to fixed changes of constants to (2) itself. The same two tail proofs apply verbatim with $P W\le1$ by Hölder, the two opposite geometric means and the same polynomial envelope. $P[1_T W]$ is an unnormalized overlap. Replacing it by a probability under $W/PW$ would drop the cost of $PW$. In particular one can pursue the weaker averaged tests without proving a pointwise uncut kernel bound. Whether the actual Wilson functions pass the tests is open.

## 8. P/C · Absolute covariance transfer, including every intermediate radius

I checked `DOCS/CONDITIONAL_EXPONENTIAL_MOMENT_CRITERIA_2026-12-27_SKYDIVE.txt` lines 16–34. Its uniform-probe and sign-reversal example at 28–32 applies to any loss estimate of this type. In the example the signed integral before restriction is $-\epsilon/4$ and after restriction it is $\epsilon/4+\epsilon^2/8$. Positivity of the normalizing probability preserves that reversal.

### A sharp small-loss constant

For a law $\nu$, $\theta=\nu(A^c)<1$, $\nu_A=\nu(\cdot\mid A)$ and observables with half-ranges $M,N_0$, the proposed $6\theta M N_0$ follows by centering each range at its midpoint and telescoping the three bounded expectations. In fact, for $0\le\theta\le1/2$,
$$
 |\operatorname{Cov}_{\nu_A}(U,V)-\operatorname{Cov}_{\nu}(U,V)|
 \le 4\theta(1-\theta) M N_0 .
 \tag{21}
$$
For positive half-ranges shift and rescale to $[-1,1]$. Let the two conditional means of $U$ on $A,A^c$ be $a,b$ and those of $V$ be $c,d'$. Ignore $\theta=0$ and constant variables, where the conclusion is immediate. By total covariance, the absolute difference divided by $\theta$ is bounded by
$$
 \sqrt{(1-a^2)(1-c^2)}+\sqrt{(1-b^2)(1-d'^2)}
 +(1-\theta)|a-b|\,|c-d'|.
$$
Cauchy on these three terms gives a product of two norms. The square of the first is
$2-a^2-b^2+(1-\theta)(a-b)^2=2-(a+b)^2/2+(1/2-\theta)(a-b)^2\le4(1-\theta)$,
and the same holds for the second. Restore the ranges. Equality is possible with both variables $+1$ on $A$ and $-1$ on $A^c$. The implication is absolute. Strict sign follows only with a margin larger than the error.

### Why two charge thresholds handle the frozen boundaries

Use $G^-=G_k$ of (3) for evaluation and $G^+$ with **twice** its threshold for restriction. Write $G_i^\pm$ for the one-slot events, $q=(4R+1)^4e^{-2s}$, so $q_k=nq$. Choose the allowed onset with $nq\le1/2$. On $G^-$ the following holds simultaneously for every $W$, every $0\le r<R$, every sign vector and every real $t$,
$$
 Q_{ir,W;t}[(G_i^+)^c]\le q,\qquad
 P_t[(G^+)^c]\le nq .
 \tag{22}
$$
The second inequality already follows from (4). The first is stronger than conditioning only on the first exposed layer. Fix a cube $B$ and freeze as in the inner kernel at $W$. Its free bases within that cube are the intersection of $B$ with the radius $R+r$ ball. In lifted coordinates this is an axis-aligned rectangle, possibly empty. The small torus arcs lift consistently since $N>8R+8$. Freeze all other links as well. The remaining law has no core term on this rectangle. Fully frozen tested faces have total charge at most $K_Ds/\beta$, since they agree with $W\in G^-$ and all deficits are nonnegative.

For clarity, for any such rectangle of side counts $l_j\le k+1$, at most
$$
 H_k=6\cdot16(k+3)^3
$$
plaquettes cross from its bases to their complement. For a nonempty rectangle use $6[\prod_j(l_j+2)-\prod_j(l_j-2)_+]$ with $(x)_+=\max(x,0)$ and telescope the products. An empty rectangle has no crossing. Thus all crossing tested faces cost at most $4H_k$. The normalized conditional law on free links costs at most $e^{8\beta H_k}$ relative to their ordinary marginal by the same argument as (5). If the doubled threshold fails, the fully free faces have charge greater than $K_Ds/\beta-4H_k$. Applying `joint_moment` to these faces and then the density comparison bounds the failure probability by
$$
 \exp[-4s+(\beta/12)H_k+8\beta H_k]\le e^{-2s}
$$
eventually, since $\beta/k\to0$. This includes very thin nonempty rectangles. Integrate out the extra frozen links and sum over cubes. All constants are uniform in $W,r,t$, including at $t=0,1$. This proof needs no net in $t$ and applies pointwise for the source kernels. The event $G^+$ itself is generally not $\mathcal F_r$-measurable for $r>0$. The slack between the thresholds is what controls partial cubes.

### Actual observables and the signed margin

Put $V_0=d\sum_i|u_i|$, $\ell(v)=-\log(1-v)$. Write $P_t^+=P_t(\cdot\mid G^+)$ and $Q^+_{ir,W;t}=Q_{ir,W;t}(\cdot\mid G_i^+)$ on the patched ball. These are normalized restrictions and agree with tilting the corresponding restricted base laws. Because the caps depend only on links within the corresponding $2R-1$ balls, no other cap reads an inner integration variable. Conditional on the union exterior at $W\in G^-$ the restricted law factors into the displayed inner laws. For the original
$$
 J_r(t,W)=\sum_i u_i^2\operatorname{Var}_{Q_{ir,W;t}} C_i-\operatorname{Var}_{P_t} S
$$
define $J_r^+$ by those two replacements, retaining the same observables. The half-ranges of $\psi_i,C_i,S$ are at most $16,16d,16 V_0$. Centering by the original deterministic means does not change them. By (21)–(22),
$$
 |J_r^+-J_r|
 \le \Delta_J=1024 q\left[d^2\sum_i u_i^2+n V_0^2\right].
 \tag{23}
$$
At $r=0$ on $G^-$ the inner restriction changes nothing since the entire event is exterior. For the torus expansion into mixed covariances the bound on each $\operatorname{Cov}(C_i,C_j)$ is $1024nq d^2$ before multiplying by signs and magnitudes. Summing absolute prices gives the same global part of (23), preserving every signed term in the actual quantity.

On averaging the integrals against $1-t$ from 0 to 1 the error is at most $\Delta_J/2$. For each slot define
$O_i=d\,\overline{Q_{ir,W}\psi_i(z_i)}-\overline{Q_{ir,W} C_i}$,
and $O_i^+$ by the restricted inner laws at zero. Expectation transfer gives $|O_i^+-O_i|\le64dq$. Thus the signed difference $\sum u_i O_i-\overline{\int(1-t)J_r(t)\,dt}$ changes by at most $64q V_0+\Delta_J/2$. The same price $64qV_0$ applies to the oscillation exponent $\sum_i|u_i||O_i|$. Keep the original centering. The cut torus law need not be translation invariant.

One can do better for the projected likelihood itself. Let $f_{r,t}^+$ use the conditional and global expectations in (1) under $P^+=P(\cdot\mid G^+)$. At $W\in G^-$,
$$
 \log f^+_{r,t}-\log f_{r,t}
 =\sum_i\log\frac{Q_{ir,W;t}(G_i^+)}{Q_{ir,W;0}(G_i^+)}
   -\log\frac{P_t(G^+)}{P(G^+)},\qquad
 |\log f^+_{r,t}-\log f_{r,t}|\le n\ell(q)+\ell(nq).
$$
The restricted site score changes by at most $32qV_0$ at each radius. A signed test defined as the restricted site score minus the restricted log likelihood therefore transfers with loss at most $32qV_0+n\ell(q)+\ell(nq)$. If instead starting from the restricted integrated $J_r^+$ and $O_i^+$, subtract $P^+ S$ from that restricted score-minus-log expression because the log derivative at zero now subtracts $P^+ S$. This drift has absolute value at most $32nq V_0$ as $P S=0$. The direct (23) argument avoids any recentering ambiguity.

For fixed $n,h,\delta$ the price in (23) is $O_c((n+n^3)R^{10}q)$ and hence $o(1)$ in the allowed order. For any fixed $\xi>0$ it is eventually $\le n\xi$. Consequently a proved cut bound $J_r^+\ge-nC_v+\Delta_J$ would give the same uncut lower bound $-nC_v$ on $G^-$. Even a bound $J_r^+\ge-nC_v$ there would transfer with $C_v+\xi$ if the constants are free. For an exponential bound intersect its cut good event with $G^-$. Its complement under $P$ costs at most the cut-law exception plus $nq$, since $G^-\subseteq G^+$. On the intersection convert expectation by $P(G^+)$ and exponentiate the deterministic comparison error. A fixed per-slot slack suffices. No signed estimate or positive margin of this type follows from the archived retention or comparison premises alone.

**Probe limits.** With a bounded probe $B$, (21) gives at most $64nq\|B\|_\infty$ for the global covariance with $\psi(0)$ under the same $P_t$, and half that for $0\le B\le\|B\|_\infty$. At $t=0$ this beats the $R^{-5}$ scale for indicators of probability at least $e^{-\kappa R}$ when $\kappa$ is below the decay rate. For example the small-cube bound $q=(4R+1)^4 e^{-12 k^4}$ permits any fixed $\kappa<12$. For $X$ replace $16$ by $16V_0$. Absolute transfer alone gives no uniform relative estimate as $P B/\|B\|_\infty$ tends to zero without a floor. For $A_u=e^{uC}$ or the normalized full likelihood, supremum prices can overwhelm (21). Use the four positive integral comparisons of §4 for the indicated testers instead. There is no proved restricted signed margin in these calculations that establishes (11), (13), (20) or the pointwise Joint bound.

**Stronger transfer for the actual detecting probes.** For $\mathcal D$ generated by the core links, the first layers and the outer exterior, the proof of (4) gives $P_t[(G^+)^c\mid\mathcal D]\le nq$ as well. The core links are disjoint from every test cube and may be frozen from the start. On $\mathcal D$ the cut density relative to $\nu=P_t$ is $\nu[G^+\mid\mathcal D]/\nu(G^+)$, within $e=nq/(1-nq)$ of 1 in absolute difference. For $U,B$ measurable there, $U$ of half-range $M$, $B$ integrable,
$$
 |\operatorname{Cov}_{P_t^+}(U,B)-\operatorname{Cov}_{P_t}(U,B)|
 \le 3 e M\,P_t|B| .
 \tag{24}
$$
Center $U$ at its range midpoint. The product expectation costs $eM P_t|B|$. Telescope the product of means with the cut $U$ mean bounded by $M$ and the ordinary $B$ mean by $P_t|B|$. This pays the other two terms. For $U=\psi(0)$ the bound is $48e P_t|B|$. At $t=0$ it is negligible even relative to $\beta R^{-5}P|\psi| P B$ for nonnegative **layer** probes by (14). For a tuple score $X$ it is $48eV_0 P_t|B|$. This improvement is uniform in the rarity of such probes. It transfers a hypothetical restricted covariance estimate. It cannot provide the missing restricted covariance itself. Tests reading the charge boxes beyond $\mathcal D$ do not have this argument. In particular the event $G_k$ should not be added to the conditioning variables in (4).

## 9. Verification and handoff

**S.** I read the source statements at the pin above and compared the relevant module blobs with their working copies. The advancing master added root 2882 at `998a52f778280e373037bfe40e474d85012322ca`. Its separate first-rung result is not an input to these estimates. The later peer note `LEAN/aperanton/SignedWilsonBandAndTheFirstBlockedLayer4D.md` at `60432445ca` concerns a different signed seam law. The archived `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/build_set1224jb.verdict.txt` 1–7 records the module build exit, import elaboration and 60 probe answers. In `LEAN/aperanton/Probes/<stem>/Axioms_<stem>.out`, Ring 112–117, 142–144, 172–174 and 178–180 and the charge module 28–30 attribute the cited Lean implications to `propext`, `Classical.choice` and `Quot.sound`. No new kernel invocation or proof registration was made. The read of the user's diagnostic at lines 16–34 had SHA-256 `C04E4CD3C682F0D26CF1538D0F8D8E580190A98A89DE9441A0C903E49B7E3F9E`.

**P.** As finite arithmetic checks, I enumerated face supports for cubes at $k=1,2,3,5,8$ with and without one frozen coordinate plane. The counts of tested faces were $6,96,486,3750,24576$ and both crossing bounds in (5) held. I checked the parity matching including wrap at coarse sides $2,4,6,8,16$. A two-state variance check on means in steps of $1/10$ and loss in steps of $1/20$ up to $1/2$ reached equality in (21) within floating precision. These checks illustrate the proofs, with no Wilson simulation or numerical onset assertion. The eventual inequalities (5) and (22) can require large radii.

**Decisions for III/master.**

| Status | What can enter a later proof |
|---|---|
| P | Use (4) for actual joint retention and for the four numerical cutoff prices in Ring with the specified testers. Use (22)–(24) to transfer a separately proved conditional signed bound with its error. |
| P | For this common charge event, the extreme layer tests in (16) still have the uncut cost up to vanishing errors. The direct fixed-background chart on the physical law fails the required near-unit mass by (15). Neither obstruction applies automatically to other exterior events or held-coarse-field constructions. |
| C | To obtain the uniform exterior route it suffices and is necessary up to constants to prove (18) has exponentially small failure. Test both lower partition levels and the projected site mean under the same unmodified law. No independent tilted-fraction estimate is then needed for the supremum version. |
| O | For the weaker signed route prove (20) on the actual joint first layers or its averaged version. A lower tilted-mass estimate for every relevant tail event and the projected $R^5$ site covariance remain unpaid. No verified signed margin is available from the cited results. The full wired labels, pointwise variance hypothesis and continuum conclusion remain separate obligations. |

The common event, normalized formulas, retained fractions and covariance limits were relayed to Half-Bit and the active III/master coordination thread. No conclusion is drawn about the different two-seam heat-bath law. This paper note is additive and does not replace 5E7040.
