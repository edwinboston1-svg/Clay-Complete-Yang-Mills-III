# The Wilson schedule, transfer normalizations and the stress charge

**A paper calculation for the SU(2) implication at root 2908 · 27 December 2026**

Source snapshot **`7015b28d7442eee2532e19c57405aa2601b0c02f`** of III. Paths in links are relative to this page. Root numbers are import lines in [Aperanton.lean](../LEAN/aperanton/Aperanton.lean). The source register at the end gives the entry commits, local papers and evidence grades.

## What the estimates decide

* **The box quantifiers differ.** Side 256 suffices on the original interval. Keeping the numerical slack of 2882 proves a common side of 1024 through $\beta=.3295703$ and the one-face estimate extends this to $.3295712$ on paper, with $1/700$ on every side from 32768. The bounds $.07677$ and, with additional inputs, $.07465$ on the second bracket use numerical estimates. The minimum allowed coupling at rung two is already above both intervals. Section 2 specifies the missing growth rate.
* **An obstruction on the original normalized Wilson measure.** At either of the two time periods of the scheduled box, restricting even **one** time layer to indices $o(\sqrt\beta)$ on every bond retains a vanishing fraction of the periodic trace. Section 3 proves an exponential bound in the spatial volume. A separate estimate in §4 excludes a uniform small excited trace at any fixed time even after division by the exact Perron eigenvalue. Neither estimate excludes coldness at the required time.
* **Cancellation depends on how one groups the terms.** Sections 3.2–3.5 distinguish one marked step, two opposite marks and the actual cut in every step. An explicit Wilson history has negative weight. Grouping by maximum index does give positive normalized laws. The relative entropy and $\chi^2$ tests then apply conditionally. For the existing absolute error estimate the sharp leading cutoff on the schedule is about $9.31463\,\beta$, with a logarithmic correction. A four-link estimate lets us truncate **all** faces at $D+1=\lceil8\beta\rceil$ with error tending to zero.
* **What the correlations cost.** Section 5 gives a positive, finite-volume test using the true two-period normalizers. Every individual open line can pass a marginal test with zero error while the joint test has strictly positive cost. For two parallel rows with the rungs held, the cost of replacing their joint law by the product of the exact row marginals grows at least as the length times a quantity going to infinity. Section 5.4 proves that a tilt cannot remove the strong curvature of the window law. Separate reweighting between successive couplings has relative entropy at least of order $16^m/m^2$ on the scheduled boxes.
* **The cost of refilling a Wilson box.** Sections 6.1–6.2 prove concentration of the Wilson energy conditional on the exterior. Any refill satisfying the new energy bound of 2911 at a fixed physical scale is exponentially distinguishable from the original fine field, even when the choice of refill is randomized.
* **What survives projection.** Sections 6.3–6.6 compute the signed seam response on a single retained strip. The original straight-blocked Wilson law and the first moved law separate exponentially even on one row of observed squares. The refill conclusion is different. A single choice can copy the two seam scores with uniform relative likelihood error $\exp(-c R^{7/2})$ at a physical scale. Another construction preserves both the entire straight field and all 192-path averages except with this small probability. Neither comparison estimates the still unknown signed integral (13h).
* **Terminal depth.** Sections 6.7–6.8 prove a lower bound matching the leading depth constant of 2819. All-side coldness of the actual hierarchy first occurs at $8\beta+O((\log\beta)^2)$. The schedule has only $(7.76663\ldots+o(1))\beta$ moves. At every reachable level the terminal defect is $\tfrac32\log\beta+\log\log\beta+O(L^4)$ at side parameter $L$. This excludes a bounded cold terminal. On any nonzero exact blocking depth the straight slice law and the hierarchy slice law separate in total variation. The replica comparison after retaining only long straight wires has the opposite behavior.
* **Two different conditional costs.** Section 6.9 tests the new 2914 mixture after the actual normalized soft observation. Section 7.2.1 proves that the positive and negative scalar core sources have conditional relative entropy at least of order $R^4/\beta^2$ after the annulus exterior is held, whereas the exterior costs at most order $\beta R^3$. The score changes its fine conditional even when the exterior is fixed.
* **Charge and expansion.** Under the earlier schedule, reflection and Ward inputs, §7 proves weak vacuum decay and reduces the charge to one positive test per channel, direction and qualifying system. Sections 7.7–7.8 construct the normalized generators on the actual Wilson slices and isolate their comparison with the local stress using only separated moments of order at most four. Section 8 proves the scalar pair expansion with no spectators from the scalar steps and limit hypotheses. It also forces the convergence of $z_{\rm off}$ and the signed coefficient $\zeta_p$ under the specified pair and expansion hypotheses.

**Open.** I have neither an infinite cold schedule for the Wilson measure nor the normalized translation contact identity nor the general product expansion. These are obstructions to specific constructions, and necessary conditions on any successful one. The existence of the continuum theory remains undecided here.

**Reading guide for the projection question.** The estimates below concern five different pairs of normalized measures.

| Comparison | What is actually retained | Verdict |
|---|---|---|
| Short versus long period | One complete middle strip, other strip integrated at its own tilt | Exact signed formula (13h). The scheduled bound remains open. |
| Straight product versus moved law | One spatial slice of the coarse band | Separation at every nonzero depth by (13u). |
| Two short replicas versus their endpoint swap | Only long straight wires on four endpoint slices | Overlap tends to one by (13v). The conditional part in (13l) remains. |
| Original versus refilled | Both seam scores, or all coarse means | (13m) controls the seam likelihoods for a particular choice. Section 6.6 proves a distinct coupling of the full means. Section 6.9 gives a detectable flat repair. |
| Positive versus negative scalar annulus source | Common exterior, optionally also a soft observation | (14b) locates a large posterior cost. The exterior alone has the smaller bound (14d). |

**Grades.** **L** denotes the indicated Lean statement with its hypotheses. **P** denotes an argument on this page, including deductions from L. **P/N** denotes an earlier paper with numerical inputs. **C** is conditional on the named missing estimate. The earlier numerical enumeration has not been rerun here. The Lean draft in the appendix has not been checked by the kernel. No claim marked P or P/N depends on a successful build of that file.

| To check | Read | Main formula |
|---|---|---|
| All rungs and the side bound | §§1–2 | (3) and (4) |
| What a positive cut really samples | §§3.2–3.4 | (7a) and (7c)–(7f) |
| A finite calculation on every scheduled torus | §3.6 | (7i) |
| Why small unconditional losses are insufficient | §§4–5 | (8), (10) and (11a) |
| The measure of a field after refilling | §6 | (13c)–(13e) |
| Normalized translations and the local stress | §§7.4–7.8 | (16h)–(16j) |
| Which products are controlled | §8 | (17)–(21) |
| Missing estimates and sources | §9 | Final table and source register |

## 1. The three different indices

Use probability Haar on positive links and one factor $\exp(\beta\chi(U_p))$ per positively based face, $\chi=\operatorname{Re\,tr}_{\bf 2}=2\cos\theta$. Thus $\beta_W=2\beta$ in the convention with half the trace. For $N>0$, $\beta\ge0$, set $S=2N$ and write $Z(P;S)$ for periods $(P,S,S,S)$. Then

$$
 A(\beta,N)=\log\frac{Z(N;2N)^2}{Z(2N;2N)}.
 \tag{1}
$$

The two volumes are $8N^4$ and $16N^4$. Each site has four positive links and six faces. Never use the default value at $N=0$. See [LatticeGaugeModel4D](../LEAN/aperanton/Aperanton/LatticeGaugeModel4D.lean#L1126) and [ColdCoupling](../LEAN/aperanton/Aperanton/ColdGainOneTargetWeakCoupling4D.lean#L52).

### 1.1 What can be uniformized

**L.** [2882, lines 1514–1553](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean#L1514) gives

$$
 \forall\beta\in[0,32957/100000]\quad\exists N\ge1\quad A(\beta,N)\le1/80 .
$$

The proof actually goes through the side-four spatial slice. Its last application uses $\epsilon=804/10000$. Read [2851, lines 128–175](../LEAN/aperanton/Aperanton/SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean#L128). The intermediate inequality is $A(\beta,2)\le1549/10000$. The statement exported by 2882 hides this side. Its proof supplies the premise needed to repeat the intermediate argument.

There is also a direct answer without opening that proof. [`uniform_side_Icc`](../LEAN/aperanton/Aperanton/UnboundedColdDichotomy4D.lean#L162) gives **one** $N_*$ such that for **all** those couplings and **every** $N\ge N_*$ the defect is at most $1/700$. The mechanism is continuity, compactness and [`carrier_far`](../LEAN/aperanton/Aperanton/SwapDefectEnlargement.lean#L1243), which gives $1/700$ from $1/80$ on every side at least 32 times as large at the same coupling. This argument gives no growth rate for $N_*$ as the compact set varies.

**P from L.** [2850, `wilson_box_under_the_mirrors`](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L923) gives, for $A(\beta,L)<31/200$,

$$
 A(\beta,2L)\le(32/5)A(\beta,L)^2,\qquad
 A(\beta,2^k L)\le(5/32)(124/125)^{2^k}.
 \tag{2}
$$

Indeed $(32/5)(31/200)=124/125<1$. At $k=9$ the bound is below $1/80$ since $(124/125)^{512}\le e^{-512/125}<2/25$. Thus $N=1024$ works for all of 2882 by the intermediate reading. The weaker bar $31/200$ itself has a uniform amplification margin. A separate margin is required when an approximation has to certify that bar.

**Stronger fixed-side statement [P].** On the entire original interval one actually has $A(\beta,2)\le1531/10000$. The same four-walk computation gives for the centred square
$$
 \big(.0003+\rho^4[1.0003\cdot.41305-191.72\,T^4]\big)^2
 \le(.2819)^2=.07946761<.07947.
$$
Here $T=R_1(.32957)$, $.1618759\le T\le.1619$ and $\rho=R_1(\beta)/T\in[0,1]$. The bracket is between zero and $.2816$ by these two rational bounds. This repeats the [numerical lemma of 2882](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean#L1477) before its last rounding. Use [the trial wave projection](../LEAN/aperanton/Aperanton/TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D.lean#L538) and [the normalized trace bound](../LEAN/aperanton/Aperanton/FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D.lean#L67) with $e^{.07655}\ge1+.07655+.07655^2/2>1.07947$.

At half-side two [the Lipschitz constant](../LEAN/aperanton/Aperanton/ColdSetStructure4D.lean#L111) is $192\cdot2\cdot2^4=6144$. Thus on the additional interval from $.32957$ through $.3295703$ the side-two reading is at most $.1531+6144\cdot.0000003=.1549432<.155$. Apply (2), then `carrier_far`. This proves
$$
 \boxed{\quad 0\le\beta\le.3295703\quad\Longrightarrow\quad
 A(\beta,1024)\le1/80,\qquad \forall n\ge32768,\ A(\beta,n)\le1/700.\quad}
 \tag{2a}
$$
Already on the original interval $A(\beta,256)\le(5/32)(6.4\cdot.1531)^{128}<.01153<1/80$, so every side from 8192 has the $1/700$ bound.

This increment of $3\cdot10^{-7}$ is unconditional on the Wilson law. It uses no second-rung numerical enumeration. The [appendix](#appendix-finite-boxes-and-the-schedule-criterion-in-lean-syntax) also formulates the version of the size test with the shrinking bands centred at $B_b(m)$, $b\ge2c$, and positive integral prefactor $B$. The conversion there uses a base $16384 B$ before the library's `schedule_of_nearby` enlargement and shift.

### 1.2 What the end theorem takes

Let $F=F_2$ be the defining carrier, and set

$$
 c=\frac{11}{6\pi^2},\qquad \gamma=\frac{51}{121},\qquad d=c\gamma,\qquad s=c\log2,\qquad
 B_b(m)=b+ms+d\log(b/c+m\log2).
$$

The character is the one in (1), $c_R=4$, the Killing coupling ratio is one and the faithful and group schedules agree. See [carrier](../LEAN/aperanton/Aperanton/EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D.lean#L107), [identification](../LEAN/aperanton/Aperanton/EndTheoremOfSU2WithThreeTowerCarriesAndTheRemainingConjunctsOfTheNamedTower4D.lean#L214) and [slope and schedule](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean#L604).

**L.** A use of [2908, lines 1326–1395](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1326) needs the following data. [`ColdSchedule`](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125) gives the conjunction, with `NeZero M` separately in 2908.

$$
 \exists M\in\mathbb N_{>0},\ b\ge2c,\ e:\mathbb N\to\mathbb R,\quad
 e_m\to0,\quad \forall m\ge0:\quad
 e_m\ge-c,\qquad A(\underbrace{B_b(m)+e_m}_{\beta_m},\underbrace{2^m M}_{N_m})\le1/80.
 \tag{3}
$$

For fixed $\ell>0$ and a single $K:\mathbb N\to\mathbb N$ with $K(m)\ge m$, the [mesh and large torus](../LEAN/aperanton/Aperanton/TwoLoopRescaledSchedule4D.lean#L439) are

$$
 a_m=\ell/N_m,\qquad L_m=2^{1+K(m)}N_m,\qquad L_m a_m=2^{1+K(m)}\ell,\qquad
 \Lambda=(M/\ell)e^{-b/c}.
$$

| Index | What changes | What stays fixed |
|---|---|---|
| UV rung $m$ | $\beta_m=sm+d\log m+O(1)$, $N_m=2^m M$, $a_m\downarrow0$ | $M,b,\ell$ and the rule $e$ |
| IR doubling $k$ at rung $m$ | half-side $2^kN_m$ and the physical size | $\beta_m,a_m$ |
| Hierarchy level $i$ | the face weight and coarse geometry in a comparison | the initial Wilson coupling of that comparison |
| Continuum indices $\nu,\mu$ | strictly increasing extractions, first scalar, then mixed along $\nu\circ\mu$ | the underlying schedule and tower |

The mixed observables live on $L_m^4$. The two smaller tori in (1) certify the cold reading. From (3) and (2) one gets $A(\beta_m,2^kN_m)\le(5/32)(2/25)^{2^k}$. The older $68A^2$ bound gives $(17/20)^{2^k}/68$. The OS rate appearing in the premises below is **$\log(20/17)/\ell$**. A positive eigenvalue separation at each cutoff alone has no such physical implication.

### 1.3 Two readings with the right indexing

Let $T(y)=y+s+sd/y$ for $y>0$, $y_i=T^i(1/10)$. The [first](../LEAN/aperanton/Aperanton/FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D.lean#L62) and [second](../LEAN/aperanton/Aperanton/SecondRungOfSU2FromTheDoublyCentredLayerOnAnIntervalOfCouplings4D.lean#L106) brackets are $y_1\in[.32956,.32957]$, $y_2\in[.48890,.48892]$. These inequalities locate couplings.

**P/N.** The [raised-weight paper, §8](../LEAN/aperanton/RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md#L192), amended in `7015b28d74`, reports $A(\beta,2)\le.12108$ on the second bracket. At level zero the centred Hilbert–Schmidt contributions are $.0782,.13534,.06874$ from degree four, degrees six through ten, and degree at least twelve. The last uses $z=1.4875$, $8.0661z^{-12}<.06874$. The last two parts together obey

$$
 (.13534+.06874)^2=.0416486464<.042025=(.205)^2.
$$

This is the paper's route to [2851 `hoth`](../LEAN/aperanton/Aperanton/SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean#L246), **for every** coupling in the bracket and **every** cutoff $D+1$. With raw slice partition $q$, `wcov` is $q^2$ times covariance, so the ordered squared sum has allowance $.042025q^4$. The high-degree allowance from the triangle inequality is $.06966$, leaving $.00092$. With $\alpha>1.13$ the full norm $.28228$ gives $2\log(1+(.28228/1.13)^2)<.12108$. These arithmetic implications check. The enumeration and rounding estimates remain P/N. The alternative `hnear` and `hrest` of 2877 are different premises. The first blocked weight $v_{4\beta}^{*4}$ and its [$.126$ bound](../LEAN/aperanton/AllSpinAssignmentsOfTheFirstBlockedWilsonLayerAtTheSecondRung4D.md) are also different.

**Update [P/N].** The [second evaluation, §§11–12](../LEAN/aperanton/RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md#L300) uses $z=1.46$ and $5.0839z^{-12}<.05420$. It gives
$$
 (.13534+.05420)^2=.0359254116,\quad
 2\log(1+(.26774/1.13)^2)<.10925 .
$$
Even using the kernel levels in the list calculation, $(.13616+.05420)^2=.0362369296<.042025$. This last computation still uses numerical sums. For the $.10925$ bound, three doublings already suffice, since $(5/32)(6.4\cdot.10925)^8<.00893<1/80$. Thus $N=16$ and every $N\ge512$ are available on the second bracket at this evidence grade. The [updated handoff](HANDOFF_2026-12-27_COLD_INTERVAL_AND_SECOND_RUNG_OF_SU2.md#L15) distinguishes this evidence from a proof term for `hoth`.

**Combining the second evaluation with the ordered contact estimates [P/N].** There is more room than the triangle estimate uses. On the same bracket I obtain
$$
 A(\beta,2)<.07677,\qquad A(\beta,8)<.009106,\qquad
 \forall n\ge256,\quad A(\beta,n)\le 1/700 .
 \tag{3a}
$$
These depend on the numerical inputs stated next. I verified the subsequent scalar comparisons by integer arithmetic. In particular (3a) is conditional on the earlier numerical work.

**Tail convention.** The [audit of the first omitted coefficient, §2](../LEAN/aperanton/SignedStapleLawAtTheFirstWindingAndRaisedTailAudit8B1B1AA248.md#L52) finds an incorrect $10^{-30}$ comment at index 24 in the earlier version. The revised source corrects the comment. Its correction factor $(1+3.28\cdot10^{-12})^{32}$ also works at $1.46$. Indeed on parity $o$ the temporal relative coefficient at $m\ge2$ is proportional to $z^{m-o}$ and the binary base term is unchanged. Thus each of its Hölder majorants decreases and the lower bound $1/4096$ on each retained vertex sum persists. The [recorded second run](../STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/sw/level0_1226/raise/high_degrees_z1.46.out) prints $25.843619$. Even taking $25.8457$ as the finite upper input gives an infinite bound below $25.845701$, which suffices below. This accounts for omitted indices subject to the retained calculation and its rounding. It does not certify the floating-point computation.

Use $z=1.46$, the probability $\pi$ on the spatial slice of side four, $J_i$ the transfer terms of total degree $i$ and $K_i$ their compressions off the constant in $L^2(\pi)$. Thus $K_i\ge0$ and $\operatorname{Tr}K_i K_j\ge0$ by the common feature law. Odd degrees vanish by the central flip on one color of the bipartition. The constant disappears, and degree four is the first nonzero compression. Retain the ordered pairs, including both orders of every cross term. The corrected raised input $25.845701$ and the [constant entry from the four responses](../LEAN/aperanton/SignedWilsonFourResponsesAndBinaryContacts720D9AEBCD.md#L260) give
$$
 \Big\|\sum_i z^i K_i\Big\|_{\rm HS}^2
 \le25.845701-(1+.13z^4+.00610z^8)^2 < 4.78529^2 .
$$
Indeed subtracting even just the constant–constant square from the full squared norm is valid by orthogonal block decomposition. For $b_i=1-z^{i-12}$ at $i=4,6,8,10$, bound the original compression by $z^{-12}$ times the raised compression plus $\sum b_iK_i$ in form order. This bounds the Hilbert–Schmidt norm by positivity of trace products. The raised contribution is below $.051013$. The same estimate starting at degree six, using the [nested norms](../LEAN/aperanton/BinaryFarContactFromTheRaisedWilsonKernel615C4AB5CB.md#L92), gives
$$
 \left\|\sum_{i\ge6}K_i\right\|_{\rm HS}
 \le4.78529 z^{-12}+.059280(b_6-b_8)+.115934(b_8-b_{10})+.135333 b_{10}
 <.158656 .
$$
Its square is below $.025172$. This gives an allowance $.025172q^4$ in `hoth`, valid on sublists by nonnegativity of each ordered covariance square.

For the whole compression use the [weighted sharing and conditional bounds](../LEAN/aperanton/BinaryFarContactFromTheRaisedWilsonKernel615C4AB5CB.md#L175) on $R=\sum_{i=6,8,10}b_i K_i$,
$$
 m_*=.001186 b_6^2+.004341 b_6b_8+.002427 b_6b_{10}+.000287 b_{10}^2,
 \qquad s_*=.039272(b_6-b_8)+.068268(b_8-b_{10})+.074452 b_{10}.
$$
The first pays the ordered sharing pairs according to their maximum degree and the mixed orders at ten. The second adds the three nested conditional bounds with nonnegative differences. In the eight winding sectors write $s_p$ for those conditional sums with $\|(s_p)\|_2\le s_*$. Disjoint partners are measurable outside the first support. Project the first column on that exterior and sum its squared inner products against the other columns in its sector, giving $\|R\|_{\rm HS}^2\le m_*+\sum_p s_p\|R_p\|_{\rm op}$. Subtract $D$, equal to $s_p/2$ times a top rank-one projection on each nonzero block. Then $\|R-D\|_{\rm HS}^2\le m_*+s_*^2/4$. For the four-cycle part use [the bounds $.0061$ for the squared norm and $.045$ for the vector of sector operator norms](../LEAN/aperanton/SignedWilsonFourResponsesAndBinaryContacts720D9AEBCD.md#L293). Thus
$$
 \|b_4 K_4+D\|_{\rm HS}\le\sqrt{.0061 b_4^2+.045 b_4s_*+s_*^2/4}<.095258,
 \qquad\sqrt{m_*+s_*^2/4}<.078485 .
$$
The sum with $.051013$ is $.224756$. With constant entry $>1.1362$ the excited squared ratios sum to at most $(.224756/1.1362)^2$ by compression interlacing and the top Rayleigh bound. This is below $x+x^2/2+x^3/6$ at $x=.07677/2$. Use (5) and two doublings in (2), with $(5/32)(6.4\cdot.07677)^4<.009106$, proving (3a). This does not estimate a difference between the original and blocked laws.

**Later normalization improvement.** The [prefix and raised calculation, §§9.4 and 10](../LEAN/aperanton/SignedStapleLawAtTheFirstWindingAndRaisedTailAudit8B1B1AA248.md#L438) at `e35c614934e0dc4c5c27204ff41b8263312be207` reports two useful variants. With only prefixes below eight and ten it obtains $.041436q^4$ in `hoth`. For the full list it uses the spatial partition lower bound $(1+64(.23525)^6)^4$. Even with the above allowance $25.845701$ in the numerator one has
$$
 25.845701/(1+64(.23525)^6)^8-(1+.13z^4+.00610z^8)^2<4.557^2 .
$$
Using $.06303$ in place of $.068268$ in $s_*$ gives the reported $.221568$ full norm and $A(\beta,2)<.07465$ with the additional inputs of that paper. The stronger estimate remains P/N. The companion Lean implication below the $.07677$ bar accepts either upper input.

**P.** Choose $M=1024,\ b=2c,\ K(m)=m$ and

$$
 e_0=y_1-B_{2c}(0),\qquad e_1=y_2-B_{2c}(1),\qquad e_m=0\quad(m\ge2).
$$

The two corrections are approximately $-.0962164,-.0889255$. Both exceed $-c$. The two readings at **1024 and 2048** are cold by (2), the second conditional on P/N. The smaller base $M=256$ works for these same couplings at 256 and 512, by the seven doublings and either numerical second-rung estimate. For the fixed orbit itself, $M=1024$ gives the horizon $0,1,2$ on $1024,2048,4096$ with the same qualification. The initial $.1$ cannot be rung zero of (3). Even with §1.4 these results do not cover the open interval $(.3295712,.488855)$. The all-spin bound through $.48892$ for **high degrees alone** does not fill it.

Indeed the minimum allowed coupling at $m$ is $c[1+m\log2+\gamma\log(2+m\log2)]$. At $m=0,1,2$ it lies respectively in $(.2400,.2401),(.3920,.3921),(.5387,.5388)$. These bounds follow, for example, from $3.14159<\pi<3.14160$ and $\log x=2\sum_{j\ge0}u^{2j+1}/(2j+1)$, $u=(x-1)/(x+1)$, retaining 24 terms with tail at most $2u^{49}/(49(1-u^2))$ at positive $u$. Thus **no choice** of allowed parameters puts rung two back in either bracket. Changing $M$ or $K$ cannot lower this floor. Coldness on the rest of this candidate schedule is unproved.

### 1.4 A one-face derivative estimate for the actual coupling [P]

For $\beta>0,\ N\ge2$ put $R_k(t)=I_{k+1}(2t)/I_1(2t)$ as in §3. Then
$$
 |\partial_\beta A(\beta,N)|
 \le 192 N^4\,[R_1(6\beta)-R_1(\beta)] .
 \tag{3b}
$$
To prove this, give one face its own parameter $t$, leaving every other face unchanged. The raw log derivative at $t=\beta$ is the expectation of $\chi$ on the face. It is **at least** $2R_1(\beta)$. Indeed divide that one weight by $Q(t)=\int e^{t\chi}\,dg$. The resulting integral increases in $t$. Orient time along an edge of the marked face and expand just that face as $\sum_k(k+1)R_k(t)\chi_k$. Each insertion integral is nonnegative by the single marked transfer argument of §3.6. It uses no four-link independence and still works at period two. Each $R_k$ is a product of ratios $I_{j+1}/I_j$ at $2t$, $1\le j\le k$. Each ratio is a mean of $x$ under density proportional to $e^{2tx}(1-x^2)^{j-1/2}$ on $[-1,1]$, so its derivative is twice a variance. Finally $(\log Q)'=2R_1$.

For the **upper** estimate condition on all but one link of the face. This link occurs once on each of six faces, including at period two. Its mean quaternion has norm $R_1(\beta|\sum_{a=1}^6 u_a|)$ for unit staple quaternions $u_a$. Hence the derivative is at most $2R_1(6\beta)$. In (1) each sign accounts for $96N^4$ faces with multiplicity. Subtract the lower estimate on one sign from the upper on the other to get (3b).

Here are conservative rational applications at $N=2$.

* On $[.32957,.33]$, $R_1(.32957)>.16$ and $R_1(1.98)<.67$. Thus **(2a) holds through $.3295712$** on paper, since $.1531+1566.72\cdot.0000012=.154980064<.155$.
* On $[.48,.5]$, $R_1(.48)>.23$ and $R_1(3)<.8$. Thus **conditional on the $.10925$ input**, (2) yields the same $1024$ and $32768$ conclusions throughout $[.488874,.488946]$, since $.10925+1751.04\cdot.000026=.15477704<.155$. Using (3a) extends that interval to $[.488856,.488964]$, since $.07677+1751.04\cdot.000044=.15381576$. The later normalization bound extends it to $[.488855,.488965]$ since $.07465+1751.04\cdot.000045=.1534468$.

To check these rational comparisons set $B_i(t)=\sum_{j=0}^{12}t^{2j}/(j!(j+i)!)$, $b_i$ its last term. For $i=1,2$ and $0<t\le3$, successive ratios after that term are below $1/16$. Bound $R_1(t)$ between $tB_2/(B_1+b_1/15)$ and $t(B_2+b_2/15)/B_1$. This method uses only the Wilson insertion and the unconditioned face count. Its volume loss is still quartic.

## 2. The growth rate and the cost of changing the Wilson coupling

**P.** Existence in (3) is equivalent to the following test. There are a finite $C>0$, a phase $b_*\in\mathbb R$ and, for **each sufficiently large** $j$, a coupling $t_j>0$ and an integer $1\le n_j\le C2^j$ satisfying

$$
 t_j-js-d\log(j\log2)\longrightarrow b_*,\qquad A(t_j,n_j)<31/200 .
 \tag{4}
$$

Necessity follows by expanding $B_b$. For sufficiency, (2) gives $1/80$ at $512 n_j$. Choose a positive integer $M'\ge32\cdot512 C$. By `carrier_far` the reading at $2^jM'$ is at most $1/700$. Take $J$ sufficiently late, $M=2^J M'$, $b=b_*+Js\ge2c$, $e_m=t_{m+J}-B_b(m)$. The difference tends to zero, since the extra logarithmic shift is $d\log(1+b_*/(c(m+J)\log2))$. Choosing $J$ later enforces $e_m\ge-c$ throughout. This is a constructive conversion from witnesses of (4), with uniform slack. It changes the base and intercept. Other premises must be obtained for the resulting data.

Equivalently $n_j$ may be bounded by a constant times $\exp(t_j/c)(t_j/c)^{-\gamma}$ at these couplings. A size estimate with an unbounded extra factor does not give (4). Nor can one discard intermediate rungs from (4) without a separate interpolation result. Even pointwise strict crossings need no uniform extra slack **if** the exact sides satisfy the bound. For approximate readings a uniform additive error must be smaller than the available slack, or one needs a proved error budget at each $j$.

**Fixed orbit versus selection.** $T$ has minimum $s+2\sqrt{sd}\simeq.32956197$ and derivative $1-sd/y^2$. It is increasing on $[c,\infty)$, not on the entire positive axis. Its orbit gives a schedule of the required form after a shift by [`twoLoopOrbit_explicit_schedule`](../LEAN/aperanton/Aperanton/ColdBoxesAlongTheOrbitAtEverySize4D.lean#L474). In the other direction even $e=0$ need not be a step orbit. Put $u=b+ms$. The discrepancy $B_b(m+1)-T(B_b(m))$ is

$$
 d\left[\log(1+s/u)-\frac{s}{u+d\log(u/c)}\right]
 =\frac{sd^2\log(u/c)-ds^2/2}{u^2}+O(\log^2 u/u^3).
$$

Thus even an eventual fixed $C/B_b(m)^2$ step error is too strong for this pure schedule. See [the Lean obstruction](../LEAN/aperanton/Aperanton/PureTwoLoopScheduleViolatesTheStepSandwichOfTheLastColdSchedule4D.lean#L238). Choosing a new seed for every finite horizon needs one compact positive seed set and one base as in [the finite-horizon theorem](../LEAN/aperanton/Aperanton/ColdBoxesAlongTheOrbitAtEverySize4D.lean#L147).

**A band where phase selection is free.** For [the reference sequence](../LEAN/aperanton/Aperanton/LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D.lean#L47), $r_0=.187$ and $r_{j+1}=r_j+s+sd/(r_j+d)$. Exactly $r_{j+1}+d=T(r_j+d)$. Hence *any* selection in $[r_{j+1},T(r_j)]$ has the same limiting phase in (4), since its width is $sd^2/[r_j(r_j+d)]$. The open estimate on this route is a successful box of size $O(2^j)$ in every late band. The [source witness](../LEAN/aperanton/Aperanton/LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D.lean#L151) uses $256L\le2^kM$ and $A\le1/45$. In [`SignedWilsonIntervals4D`](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L50) the alternative integral uses $e^{-rt}(46 Z_{\rm full}-45 Z_{\rm half}^2)$ on a nondegenerate interval within a vanishing band. Varying $r$ cannot change an everywhere negative sign.

**Price of using the actual slope bound on successive rungs.** For an even half-side $L=2N$ and a positive reading, [`su2_slope`](../LEAN/aperanton/Aperanton/SameBoxPowerBoundForTheRisingWilsonSlope4D.lean#L344) gives
$$
 \partial_\beta A(\beta,L)\le15360 N^4 A(\beta,L)^{1-1/L},
 \qquad \partial_\beta A(\beta,L)^{1/L}\le960 L^3 .
$$
Use the ordinary integral at fixed volume, or start at a rightmost zero by continuity. With an initial bound $A(\beta,L)\le a<31/200$, this estimate alone certifies the bar for positive increments strictly below $[(31/200)^{1/L}-a^{1/L}]/(960 L^3)$. Even at $a=0$ these budgets are summable along $L=2^m M$. Their sum from a starting side $L_0$ is at most $1/(840L_0^3)$. They cannot pay the unbounded total increase in (3). The Lipschitz argument for (2a) has the same problem with fourth powers. This is a limitation of applying these upper bounds as the available budgets. It gives no lower bound on the true cost.

## 3. An actual Wilson obstruction at both scheduled periods

Here and in §4 let $S=2N\ge4$, $V=S^3$, $E=3V$, $\beta\ge1$. Set $D(g)=2-\chi(g)=|1-g|^2$ in unit-quaternion distance, $Q=\int e^{-\beta D}$, $v=e^{-\beta D}/Q$. Put

$$
 Z_s'=\int e^{-\beta\sum_{p\ {\rm spatial}}D_p}\,dX,\qquad
 \pi(dX)=\rho(X)dX=(Z_s')^{-1}e^{-\beta\sum_{p\ {\rm spatial}} D_p}\,dX .
$$

Write $W$ for product convolution by $v$ on the $E$ links, $G$ for gauge averaging, and $\mathcal T$ for the operator on $L^2(\pi)$ with kernel

$$
 J(X,Y)=\int\prod_{e=(i,j)} v(X_e g_jY_e^{-1}g_i^{-1})\,dg .
$$

Under multiplication by $\sqrt\rho$ this is $\sqrt\rho\,WG\sqrt\rho$ on Haar space. The link multipliers are $R_n=I_{n+1}(2\beta)/I_1(2\beta)$, each with multiplicity $(n+1)^2$. Equivalently expand $e^{2\beta\cos\theta}$ against $\sin((n+1)\theta)/\sin\theta$ with weight $(2/\pi)\sin^2\theta$ and use the Bessel recurrence. They are strictly positive, at most one and summable with multiplicity by the factorial series. Thus $\mathcal T$ is positive semidefinite and trace class, in addition to having a strictly positive kernel. The top eigenvalue $\lambda$ is simple with a continuous positive eigenfunction $f$, $\int f^2d\pi=1$. Positivity improving gives this directly by taking the absolute value of a maximizing vector and excluding sign changes. The gauge-invariant spatial density and central convolution commute with gauge transformations. The **ungauged** operator with kernel $\prod v(X_eY_e^{-1})$ on $L^2(\pi)$ has the same top value, since its unique positive normalized top vector is gauge invariant.

The exact periodic formula is

$$
 Z(P;S)=\left[e^{12\beta V}Z_s' Q^{3V}\right]^P Z_P,\qquad
 Z_P=\operatorname{Tr}\mathcal T^P,\qquad
 F_P=Z_P/\lambda^P,\qquad \log F_N\le A=2\log F_N-\log F_{2N}\le2\log F_N .
 \tag{5}
$$

Integrate the time links between successive slices to see the factor, and use $1\le F_{2N}\le F_N$. In particular changing the scalar per step cancels in $A$. Changing $\pi$, deleting modes, or conditioning on an endpoint does not count as changing that scalar.

### 3.1 Cutoff theorem [P]

Let $\mathcal T_D$ keep spin indices $0,\ldots,D$ on every temporal bond of one step, with their original multipliers, and **the same** $\pi$. Below $D$ as a subscript denotes a cutoff. Let $B_D=(D+1)(D+2)(2D+3)/6$ and $b_S=2(S-1)S^2$. Then

$$
 \log\frac{\|\mathcal T_D\|}{\lambda}
 \ \le\ H_D=(2V+1)\log B_D+(60+3\log6)V-\tfrac32 b_S\log\beta .
 \tag{6}
$$

In particular with $S=2^{m+1}M$, $\beta=\beta_m$ of **any** admissible numerical schedule, $D_m=o(\sqrt{\beta_m})$ gives $H_{D_m}/V\to-\infty$. For either $P=N,2N$, eventually

$$
 \frac{\operatorname{Tr}(\mathcal T_{D_m}\mathcal T^{P-1})}{Z_P}\le e^{-V},\qquad
 \frac{\operatorname{Tr}(\mathcal T_{D_m}^{P})}{Z_P}\le e^{-PV}.
 \tag{7}
$$

No cold or gap premise enters. The first ratio is a probability on spin assignments of one distinguished layer under the normalized periodic trace. Indeed $\mathcal T$ is a sum of the positive, spatially weighted gauge projections times their multipliers, so every summand paired with $\mathcal T^{P-1}$ has nonnegative trace. This argument makes no assertion about signs of products of three different projections.

**Proof.** In radial coordinate $r=|1-g|$, the Haar density is $(2/\pi)r^2\sqrt{1-r^2/4}$ on $[0,2]$. Hence

$$
 p=\Pr_{\rm Haar}(r\le\beta^{-1/2})\ge\tfrac16\beta^{-3/2},\qquad
 p/e\le Q\le(2\sqrt\pi)^{-1}\beta^{-3/2}\le\beta^{-3/2}.
$$

Keep only spatial squares in planes $12,13$ based at first coordinates $0,\ldots,S-2$ in $Z_s'$, deleting factors at most one. Integrate transverse links at coordinate $S-1$ first, then $S-2$ down through 1, keeping direction 1 fixed. Each outgoing transverse link at the top of the remaining stack occurs in just one retained square and contributes $Q$. Thus $Z_s'\le Q^{b_S}$ without an independence assumption on the original faces.

Let $B$ require all $3V$ links in the Haar ball above. Triangle inequality gives $\beta D_p\le16$ on $B$ and $\beta D(X_eY_e^{-1})\le4$ on $B^2$. Use the normalized indicator of $B$ in the **ungauged** Rayleigh quotient. This gives

$$
 \lambda\ge \pi(B)e^{-12V}Q^{-3V}
 \ge e^{-60V}(p/Q)^{3V} Q^{-b_S}
 \ge e^{-(60+3\log6)V}\beta^{3b_S/2}.
$$

For the upper bound use the unweighted Haar projector onto gauge invariants with the indicated cutoff. Gauge fix a spanning tree, leaving $3V-(V-1)=2V+1$ chord variables. Restricting tree links to one preserves the Haar norm of invariant functions by successive Haar changes of variables. Evaluation at tree identity preserves the degree bound on each chord. The squared norm of evaluation on the whole chord space with this cutoff is $B_D^{2V+1}$ by the single-link addition formula. Restriction to a subspace decreases it. Thus the projector diagonal, and also the diagonal with multipliers $\le1$, are bounded by $B_D^{2V+1}$ everywhere. Integration against probability $\pi$ bounds the trace of $\mathcal T_D$ and therefore its norm. This proves (6).

Since $B_D\le(D+1)^3$, the leading bound per site is $6\log((D+1)/\sqrt\beta)+60+3\log6$ plus $3(\log\beta)/S+3\log(D+1)/V$. These last terms vanish on the schedule. Also $\lambda\ge1$ by the constant harmonic in $W$ and $\operatorname{Tr}\mathcal T\le Q^{-3V}$. Log convexity of $F_p$ by Hölder gives

$$
 \log(F_{P-1}/F_P)\le\log F_1/(P-1)
 \le3V(1+\log6+\tfrac32\log\beta)/(P-1)=o(V).
$$

The first log ratio in (7) is at most $H_D+\log(F_{P-1}/F_P)$. The second is at most $(2V+1)\log B_D+P H_D$ by rank. Both estimates imply (7). The same proof works on the still larger tori when the periods grow with their side.

**Limits of this refutation.** The discarded fraction at one step tends to one. This rules out budgeting it as a small positive error relative to the actual trace, even at time $N$. It does not rule out a cancellation between *two* large log losses. At $D=0$ the kernel is exactly one and the truncated defect is zero for every $\beta$, whereas $\mathcal T$ has more than one positive eigenvalue and $A>0$ at every $\beta>0$. For a proposed cutoff write $\ell_P=\log(Z_P/\operatorname{Tr}\mathcal T_D^P)$. The correction is $2\ell_N-\ell_{2N}$. A usable approximation must price this signed quantity, or otherwise control the true ratio. A cutoff growing faster than the range of (6) is not certified by (6).

### 3.2 Which positive model applies to which trace [P]

The [source cutoff, §§4–5](../LEAN/aperanton/WindingObstructionsAndASignedRelativeSpinCutForWilsonBoxes4D.md#L306) at `4347c430395592a56700153a150d15873d49d425` uses its $L=N$ and its $M=D$. It keeps **all** assignments with $\max_e a_e\le D$ at **every** time step. It uses the full spatial law $\pi$ even in the cut powers. The [raised weight, §§1–2](../LEAN/aperanton/RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md#L21) uses $v_\beta=v$ and slice normalizer $Z=Z_s'/Q^{3V}$. Its degree tail and the centred squared norm in `hoth` are different tests. In this section $T=\mathcal T$ and $T_D=\mathcal T_D$.

**One mark.** For any compact positive $T$ with $0<Z_P=\operatorname{Tr}T^P<\infty$ at the periods used, take an effect $0\le\Pi\le1$. On the positive eigenvalues with multiplicity set
$$
 \mathsf L_P(j,b)=\frac{\lambda_j^P}{Z_P}\operatorname{Bern}_{s_j}(b),
 \qquad s_j=\langle j,\Pi j\rangle .
$$
This gives $\mathsf L_P(b=1)=\operatorname{Tr}(\Pi T^P)/Z_P$. For the actual Wilson insertion one needs $T_D=T^{1/2}\Pi_D T^{1/2}$. Define the form on $\operatorname{ran}T^{1/2}$ by giving $(T^{1/2}x,T^{1/2}y)$ the pairing $\langle x,T_D y\rangle$. Since $0\le T_D\le T$ this extends to a positive contraction on the closure, taken zero on the kernel. In particular $s_j=\langle j,T_Dj\rangle/\lambda_j$ and the probability is exactly the **first** ratio of (7). Simply inserting a Haar harmonic projector against the spatially weighted transfer would require a separate identification.

For $P_2>P_1>0$ the common conditional law of $b$ cancels. With $\delta=P_2-P_1$,
$$
 \begin{aligned}
 D_{\rm KL}(\mathsf L_{P_2}\|\mathsf L_{P_1})
 &=\log(Z_{P_1}/Z_{P_2})+\delta\,E_{\mathsf L_{P_2}}\log\lambda_j,\\
 1+\chi^2(\mathsf L_{P_2}\|\mathsf L_{P_1})
 &= Z_{P_1} Z_{2P_2-P_1}/Z_{P_2}^2 .
 \end{aligned} \tag{7a}
$$
Finiteness at $P_1$ suffices for the log moment by the extra power. Compactness alone would not guarantee the traces. Both formulas are unchanged by a common rescaling per step. They measure the change of the entire spectral law, independently of which effect is read. For $P_1=N,P_2=2N$, $Z_{3N}$ is on **the same spatial slice**, with no change of $\beta$.

**A mismatch that actually diverges.** Let $m_P=\mathsf L_P(b=1)$ for $\Pi_D$. Comparison by (7a) concerns $m_{2N}/m_N$. If one marks once in each trace before using (1), the signed correction instead uses $m_{2N}/m_N^2$. On the schedules and low cutoffs of (7) it satisfies
$$
 \log(m_{2N}/m_N^2)\ \ge\
 A+\frac{3V\log Q-N H_D}{N-1}.
 \tag{7b}
$$
The excess on the right divided by $V$ tends to $+\infty$. Thus one mark in each trace can even give a large **negative** apparent defect. This asymmetric count has one mark in a full period and two across the independent halves.

To prove it, put $t_P=F_Pm_P=\sum_j y_j(\lambda_j/\lambda)^{P-1}$, $y_j=\langle j,T_D j\rangle/\lambda$. The trace bound used for (6) gives $t_1\le e^{H_D}$. The constant kernel in $T_D$ gives $t_N\ge(\int f\,d\pi)^2/\lambda$. Since $J\le Q^{-3V}$, the top Rayleigh quotient gives $\lambda\le Q^{-3V}(\int f\,d\pi)^2$. Hence $t_N\ge Q^{3V}$. Log convexity between $1$ and $2N$ gives $t_N^{2N-1}\le t_1^N t_{2N}^{N-1}$. Substitute and use (5). The lower bound on $Q$ makes $|\log Q|/(N-1)=o(1)$.

**One matched mark per half.** There is a positive common assignment model for two opposite marks. Write $T=\sum_a T_a$ for the weighted assignment operators and put
$$
 B_a=T^{(N-1)/2}T_aT^{(N-1)/2},\quad
 P_0(a,b)=\frac{\operatorname{Tr}B_a\,\operatorname{Tr}B_b}{Z_N^2},
 \qquad P_1(a,b)=\frac{\operatorname{Tr}(B_aB_b)}{Z_{2N}}.
$$
Each $B_a$ is positive and they sum to $T^N$ in trace norm. The numerator in $P_1$ is $\|B_a^{1/2}B_b^{1/2}\|_{\rm HS}^2$. Both laws have mass one and zero trace blocks vanish, giving $P_1\ll P_0$. Retaining both assignments below the cutoff gives masses $(\operatorname{Tr}B_{\le D}/Z_N)^2$ and $\operatorname{Tr}(B_{\le D}^2)/Z_{2N}$, where $B_{\le D}=\sum_{\max a_e\le D}B_a$. The second numerator is $\operatorname{Tr}(T_DT^{N-1}T_DT^{N-1})$. The ratio of the masses is the purity $\operatorname{Tr}[(B_{\le D}/\operatorname{Tr}B_{\le D})^2]$ divided by $e^{-A}$. This keeps the correlation between marks. It still leaves $N-1$ uncut steps per half.

### 3.3 A negative Wilson history and a positive alternative [P]

**Fine assignments can have negative weight.** This issue is real even with the Wilson spatial density. Fix $S=2N$ with $N\ge6$ and $P=N$ or $2N$. Here take $\beta>0$ sufficiently **small** for this fixed box. On spatial Haar space an assignment with index one on the edges of a graph $H$ and zero elsewhere contributes
$$
 T_H=R_1^{|H|}\sqrt\rho\,P_H\sqrt\rho ,
$$
where $P_H$ is the orthogonal projection to the invariant harmonics of that assignment. This is the [gauge Gram expansion](../LEAN/aperanton/SignedWilsonBandAndTheFirstBlockedLayer4D.md#L196) before summing. Use the following four graphs.

* $H$ is the union of the straight winding along $y$ through the origin and the boundary of the square $[0,2]\times[0,2]$ in the $xz$ plane at $y=0$. They meet only at the origin. Its four outgoing arms there are $+x,+y,+z,-y$.
* For $j=+y,+z,-y$ take the elementary face $C_j$ spanned by $+x,j$ at the origin. Put $H_j=H\mathbin{\triangle}\partial C_j$, toggling its four edges. This removes the $+x,j$ arms and connects their outer ends by the other two edges. The new corner was unoccupied. Every graph has $S+8$ edges.

The invariant space of $H$ has dimension two. All other occupied vertices are bivalent. Each $H_j$ has only bivalent occupied vertices, so its space has unit generator $f_j$ given by the product of the fundamental traces of its disjoint cycles. Here is a direct normalization check. Link orthogonality contracts the normalized fundamental matrix entries to identity on each end index. Gauge averaging leaves one singlet at a bivalent vertex and at the origin the invariant part of four doublets, using self-duality. Pairing the $+x$ arm with $j$ and the two remaining arms together gives a unit vector $u_j$ there, with the other vertices fixed. In tensor notation the three pairings, up to signs, are
$$
 \epsilon_{12}\epsilon_{34}/2,\quad
 \epsilon_{13}\epsilon_{24}/2,\quad
 \epsilon_{14}\epsilon_{23}/2 ,
$$
where $\epsilon$ is the antisymmetric two-index tensor with entries $\epsilon(1,2)=1=-\epsilon(2,1)$ on the two-dimensional representation and subscripts on the products indicate tensor slots. The singlet and triplet in $2\otimes2$ give the dimension two. Contracting the tensors gives absolute overlap $1/2$ between any two. Their cyclic product is $-1/8$ by the vanishing three-vector Gram determinant. The sign is independent of the orientation conventions.

At fixed volume $\rho=1+\beta\sum_C\chi_C+O(\beta^2)$ uniformly. Only $C_j$ connects $H_j$ to $H$ at first order, by parity under independent central link flips. In $P_H(\chi_{C_j} f_j)$ integrate the two new edges, absent from $H$. Their path product is Haar. The identity $\int\chi(AU)\chi(U^{-1}B)\,dU=\chi(AB)/2$ reconnects the two removed arms through the origin, leaving the pairing $u_j$ up to sign. The resulting cycle trace or product of traces has norm one before the factor $1/2$, by integration over disjoint edge sets for the two original loops. Thus
$$
 P_H\rho P_{H_j}\rho P_H=(\beta^2/4)|u_j\rangle\langle u_j|+O(\beta^3)
$$
on the two-dimensional space. The location of the pairing also follows because the two new arm indices at the origin come from the same plaquette.

In cyclic order take $H,H_{+y},H,H_{+z},H,H_{-y}$, padding with $P-6$ more copies of $H$. Strip the common positive factor $R_1^{P(S+8)}$ from the trace of this product of $T$ pieces. Between consecutive projections sits exactly $\rho$. Each extra compression $P_H\rho P_H$ is identity plus $O(\beta)$ on the range. The stripped trace is
$$
 \left(\frac{\beta^2}{4}\right)^3(-1/8)+O(\beta^7)
 =-\beta^6/512+O(\beta^7).
$$
Consequently the ordered assignment expansion itself cannot generally serve as a probability law. This example is inside index cutoff one. It asserts no sign at a specified large $\beta_m$. Squared covariances at the second rung are unaffected.

**Positive sectors for the exact cut.** Put $Z_{P,k}=\operatorname{Tr}T_k^P$, $Z_{P,-1}=0$, and $A_D=2\log Z_{N,D}-\log Z_{2N,D}$. The following *aggregate* masses group all histories by maximum link index over all times and, in the first law, both replicas.
$$
 a_k=Z_{N,k}^2-Z_{N,k-1}^2,\qquad b_k=Z_{2N,k}-Z_{2N,k-1},\qquad
 P_0(k)=a_k/Z_N^2,\qquad P_1(k)=b_k/Z_{2N}.
 \tag{7c}
$$
Indeed $T_k$ increases in form order and converges in trace norm by the summable positive expansion. Ordered eigenvalues increase by min–max. If $x_i(k)=\lambda_i(T_k)^N$ in that order, $b_k$ is the increase of $\sum x_i^2$ and $a_k$ that of $(\sum x_i)^2$. Thus $0\le b_k\le a_k$ by the cross terms. This proof requires no operator monotonicity of powers. Both laws sum to one, $P_1\ll P_0$, and the event $I=\{k\le D\}$ has
$$
 p=P_0(I)=Z_{N,D}^2/Z_N^2,\qquad q=P_1(I)=Z_{2N,D}/Z_{2N},\qquad
 \boxed{\ A-A_D=\log(q/p)\ } .
 \tag{7d}
$$
Both masses are positive by the constant assignment. The scalar in (5) occurs $2N$ times on each side. This also explains why a separately fitted normalization for each retained sector would change the comparison.

**A more detailed positive model can be the wrong one to estimate.** Draw $i,j$ independently with probabilities $w_i=\lambda_i^N/Z_N$ on the positive spectrum. Given each index independently draw a threshold whose cumulative probability at $k$ is $x_i(k)/\lambda_i^N$. In the second law condition on $i=j$, keeping the two threshold draws independent given the indices. Their maximum has exactly the two laws (7c). The pairing by rank is numerical and does not identify eigenvectors across cutoffs. Before forgetting the indices, the conditioning probability is $\sum w_i^2=e^{-A}$, so the relative entropy is **exactly $A$** and $\chi^2=e^A-1$. On the low cutoffs in (7), $p\le e^{-2NV}$. For the eventually even scheduled $N$, (8) below gives $A\ge V\kappa^N/24$. Thus both divergences divided by $p$ diverge on this refinement. This obstruction does not pass to (7c) by data processing, which bounds divergences of the coarser laws from above.

### 3.4 What the divergence benchmarks would buy [P, C]

For common probability sectors with $P_1\ll P_0$, $p>0$, $q>0$, write $r=dP_1/dP_0$ and $h(z)=z\log z-z+1$ with $h(0)=1$. Cauchy–Schwarz on $E_0[(1_I-p)(r-1)]$ and Jensen separately on the two cells give, for $p<1$,
$$
 \left|\frac qp-1\right|\le\sqrt{\frac{1-p}{p}\chi^2(P_1\|P_0)},\qquad
 D_{\rm KL}(P_1\|P_0)\ge p\,h(q/p)+(1-p)h((1-q)/(1-p))\ge p\,h(q/p).
 \tag{7e}
$$
At $p=1$ domination gives $q=1$. Either $\chi^2=o(p)$ or $D_{\rm KL}=o(p)$ suffices for $\log(q/p)\to0$. The latter is weaker by $D_{\rm KL}\le\log(1+\chi^2)$. For strictness take baseline masses $(p,p^4,1-p-p^4)$ and alternatives $(p,p^2,1-p-p^2)$ with the first cell retained and $p\downarrow0$. The entropy is at most $2p^2\log(1/p)$ while $\chi^2\ge(1-p^2)^2$.

**Counterexample.** For $0<p<1/2$ put $r=2$ on $I$ and $r=(1-2p)/(1-p)$ elsewhere. Then $E_0r=1$, $\chi^2=p/(1-p)$ and $D_{\rm KL}=(2\log2-1)p+O(p^2)$. Both tend to zero while the error is $\log2$. Choosing the two cells freely to minimize divergence attains the binary bound, so the content must come from an estimate on a specified law.

For the bar let $\Delta=31/200-A_D>0$. Either strict bound
$$
 D_{\rm KL}<p\,h(e^\Delta)
 \qquad\text{or}\qquad
 (1-p)\chi^2<p(e^\Delta-1)^2
$$
suffices, since only the upper side of $\log(q/p)$ needs payment. For shrinking slack $h(e^\Delta)\sim\Delta^2/2$. An unspecified $o(p)$ does not pay every shrinking slack.

There is a version of the entropy test without the unknown full-period normalizer in the integrand. On (7c) put $g_k=b_k/a_k$ where $a_k>0$. Choose a trial number $g_*>0$, for instance $e^{-A_D}$. With $m=E_0 g/g_*$, direct expansion gives
$$
 E_0 h(g/g_*)=mD_{\rm KL}(P_1\|P_0)+h(m).
$$
Consequently $\sum_k a_k h(g_k/g_*)=o(Z_{N,D}^2)$ would suffice. Terms with zero mass are omitted. This inequality uses unnormalized increments and a retained denominator. It is **open**. At cutoff zero, $A_0=0$, and the whole correction is precisely $A$.

**How a single mark can still be used.** Interpolate $U_s=T_D+sE$ with $E=T-T_D$, $0<s\le1$. Use the effect for $sE\le U_s$ as in §3.2 and let $m_P(s)=s\operatorname{Tr}(E U_s^{P-1})/\operatorname{Tr}U_s^P$. Cyclic differentiation gives
$$
 A-A_D=2N\int_0^1 [m_N(s)-m_{2N}(s)]\,\frac{ds}{s}.
 \tag{7f}
$$
The constant assignment prevents zero denominators and at fixed size the probabilities are $O(s)$. This is the marked form of the [source interpolation](../LEAN/aperanton/WindingObstructionsAndASignedRelativeSpinCutForWilsonBoxes4D.md#L341). Formula (7a) applies at each $s$ to $U_s$, with its **own** traces. For example, writing $d_s$ for the corresponding $\chi^2$, it suffices that
$$
 2N\int_0^1\sqrt{m_N(s)(1-m_N(s))d_s}\,\frac{ds}{s}<\Delta .
$$
The factor $2N$ matters. An estimate at $s=1$ alone gives no such bound. The tests (7e) and (7f) express conditional implications, with no claim of Wilson divergence decay.

### 3.5 Sharp scaling of the existing absolute tail test [P]

There is an unconditional way to pay the truncation error at a larger cutoff. It also shows exactly where a *particular estimate* loses uniformity. From the [two-end calculation](../LEAN/aperanton/OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L123) and the [relative cutoff](../LEAN/aperanton/WindingObstructionsAndASignedRelativeSpinCutForWilsonBoxes4D.md#L313), set
$$
 \epsilon_D=3S^3\sum_{k>D}(k+1)^2 R_k(\beta)R_k(5\beta)^2,\qquad
 |A-A_D|\le S[-\log(1-\epsilon_D)]\quad(\epsilon_D<1).
 \tag{7g}
$$
To check the factors, summing the other indices while fixing one bond leaves, upon removing its weight, independent temporal ends each with five neighbours. The two matrix means cost at most $R_k(5\beta)^2$ times the corresponding zero-index kernel, with $(k+1)^2R_k(\beta)$ from the marked character and its dimension. Integrate the absolute bound on a cyclic product of $P$ such kernels. The zero-index kernel is pointwise nonnegative and its operator is below $T$. By eigenvalue comparison and the Schatten triangle inequality, summing all marks bounds $\|T-T_D\|_P$ by $\epsilon_D\|T\|_P$ for $P=N,2N$. The sum of marks dominates the omitted assignments in positive order, even with repeats. Both log norm losses lie in $[0,-\log(1-\epsilon_D)]$. Their **difference** is multiplied by $2N=S$.

The [earlier sufficient choice](../LEAN/aperanton/WindingObstructionsAndASignedRelativeSpinCutForWilsonBoxes4D.md#L374) takes $0<\tau\le1/2000$,
$$
 H=\log(6S^4(8\beta+7)^3/\tau),\qquad D=\left\lceil 2H+\sqrt{4H^2+(8\beta+2)H}\right\rceil-1 .
$$
It gives $S\epsilon_D\le\tau$, hence error $<.001$ for $S\ge4$. See the [check at fixed coupling](CHECK_OF_THE_WINDING_PAGE_AND_THE_RELATIVE_SPIN_CUTOFF_2026-12-26.md#L77). For fixed $\tau$ on (3) this sufficient $D/\beta$ tends to $8/c+\sqrt{64/c^2+32/c}\simeq88.0903$.

**A smaller explicit cutoff and the threshold for (7g).** For $x\ge0$ define
$$
 \phi_a(x)=x\operatorname{arsinh}(x/(2a))-\sqrt{x^2+4a^2}+2a,\qquad
 \Phi=\phi_1+2\phi_5.
$$
Write $l=D+1\ge1$, $z=\exp[-\Phi'(l/\beta)]$. The following bounds apply at $\beta>0$.
$$
 \begin{aligned}
 3S^4(l+1)^2 e^{-\beta\Phi(l/\beta)-2\Phi'((l+1)/\beta)}
 &\le S\epsilon_D\\
 &\le 3S^4 e^{-\beta\Phi(l/\beta)}
 \left(\frac{(l+1)^2}{1-z}+\frac{2(l+1)z}{(1-z)^2}
                  +\frac{z(1+z)}{(1-z)^3}\right).
 \end{aligned} \tag{7h}
$$
Use the **least** $l$ for which the right side is $\le\tau$. This is a finite, gap-independent prescription at each rung.

Indeed $v_j=I_{j+1}(2t)/I_j(2t)$ satisfies
$$
 e^{-\operatorname{arsinh}((j+1)/(2t))}\le v_j
 \le e^{-\operatorname{arsinh}((j+1/2)/(2t))}.
$$
The lower bound is proved in §4.1. For the upper bound, the same integral representation gives $v_j'(t)=2\operatorname{Var}(x)>0$, while the recurrence gives $2-2v_j^2-(2j+1)v_j/t$ for that derivative. Solve the quadratic. For $t=a\beta$ sum minus the logarithms from $j=1$ to $k$. Monotonicity bounds the sum below by the integral on $[0,k]$ of $\operatorname{arsinh}(u/(2t))$, and above by that integral plus twice the value at $k+1$ (compare the right-endpoint sum with its left-endpoint sum). The integral is $\beta\phi_a(k/\beta)$. Keep the first term for the lower bound in (7h). For the upper bound use the tangent at $l/\beta$ by convexity and sum $(l+n+1)^2z^n$ for $n\ge0$.

Let $x_*>0$ solve $\Phi(x_*)=4/c$ and $u_*=(2-4\gamma)/\Phi'(x_*)$. These are unique since $\Phi'$ is positive on the positive axis. Numerically $x_*\simeq9.31463$, $u_*\simeq.08038$. Along (3),
$$
 S=2M e^{-b/c} e^{\beta/c}(\beta/c)^{-\gamma}(1+o(1)).
$$
Thus for $l/\beta\to x\ge0$ finite, $\log(S\epsilon_D)/\beta\to4/c-\Phi(x)$ by (7h). At $l=x_*\beta+u\log\beta+O(1)$ the more precise formula is
$$
 \log(S\epsilon_D)=(2-4\gamma-u\Phi'(x_*))\log\beta+O(1).
$$
Here $2-4\gamma=38/121$. In particular the least successful $l$ for a fixed positive tolerance on $S\epsilon_D$ is $x_*\beta+u_*\log\beta+O(1)$. To see the bounded error, offset that expression by fixed $\pm C$. The two sides of (7h) have positive finite prefactors times $e^{\mp C\Phi'(x_*)}$ up to integer rounding, and $\epsilon_D$ decreases. The upper prescription has the same leading and logarithmic terms. The bounded offset depends on $M,b,\tau$. Taking $u>u_*$ pays a vanishing log error. For other spatial sides use (7h) with their actual $S$, especially if $K(m)$ is allowed to grow faster than $m$.

This threshold is for the **bound**, even if its exact input series is summed. It is no necessity theorem for cancellation of (7d). In particular (7) and (7h) address different ranges. The second costs a per-link harmonic dimension of order $\beta^3$ on the schedule and still requires exact spatial integration and the finite transfer ratio. One equivalent version of (3) now asks for the phase and size in (4) with $n_j\ge2$ and $A_D(t_j,n_j)<.154$ using (7h) at $\tau=1/2000$. Necessity uses the actual late sides of (3) and $1/80+.001<.154$. Sufficiency uses $.154+.001=31/200$ and the uniform conversion in §2. This specifies the truncation independently of the desired gap. The finite ratio estimate remains open.

### 3.6 All plaquettes can be cut at once [P]

We can also remove the untruncated spatial integration with a smaller leading cutoff. The tool is a **single plaquette insertion with four conditional links**, as in the [four responses calculation, §4](../LEAN/aperanton/SignedWilsonFourResponsesAndBinaryContacts720D9AEBCD.md#L72). Work with $N\ge3$, so all periods are at least three. The earlier relative-cutoff calculation keeps $\pi$ fixed. Here the spatial weight changes too, so we differentiate the **entire partition integral**, including its spatial factors.

Write $d_k=k+1$, $v_D=\sum_{k=0}^D d_kR_k(\beta)\chi_k$ and put
$$
 H_a(l)=\sum_{k\ge l}d_k^2 R_k(\beta)R_k(5\beta)^a,\qquad
 \delta=e^{4\beta} H_0(l),\qquad
 \eta=\left(\frac{1+\delta}{1-\delta}\right)^5-1,\qquad l=D+1 .
$$
Assume $\delta<1$. Let $\widehat A_D$ use $v_D$ on **every face** of the two tori in (1). Then
$$
 \boxed{\quad |A-\widehat A_D|\le
 6 S^4\sum_{k\ge l}d_k^2 R_k(\beta)(R_k(5\beta)+\eta)^4
 \le48 S^4[H_4(l)+\eta^4H_0(l)].\quad}
 \tag{7i}
$$
For a cut on just the time faces as in §3.5, a separate bound, valid **without** $\delta<1$, is
$$
 |A-A_D|\le-\log(1-3S^4 H_4(l))\quad\text{if }3S^4 H_4(l)<1 .
 \tag{7j}
$$

**Proof.** Use $v_s=v_D+s(v-v_D)$ for $0\le s\le1$. All harmonic coefficients are nonnegative. Since $|\chi_k|\le d_k$ and $v\ge e^{-4\beta}$, the ratio to $v$ is between $1-\delta$ and $1+\delta$. Thus every intermediate spatial law is positive in every choice of time direction. Use $\mathcal Z_P(s)=\int\prod_p v_s(U_p)$ with product Haar measure. The factor between $\mathcal Z_P(1)$ and the raw partition in (1) is a constant per face and cancels.

In the derivative of $\log\mathcal Z_P(s)$ fix one marked face and one index $k\ge l$. Reorient time along a side of the face. The single insertion has nonnegative integral, because its harmonic convolution, the other one-step convolutions and gauge projection commute on Haar space, then the spatial square roots sandwich the result. Its trace against the remaining positive transfer power is nonnegative. The same reasoning on every harmonic of the marked weight gives $\mathcal Z_{P,\mathrm{deleted}}(s)\le\mathcal Z_P(s)$ from the constant harmonic. This step is essential before passing to a conditional expectation.

Under the deleted probability, fix all links except the four of the marked face. No other face contains two of them. This follows by inspection of the two adjacent edges or two opposite edges in a unit square, using periods at least three. Each of the four independent conditional laws has five factors. With $v$ instead of $v_s$ these combine into a translated Wilson law with parameter at most $5\beta$, whose mean representation matrix at index $k$ has norm at most $R_k(5\beta)$. The ratio of **normalized** conditional densities in either direction is at most $1+\eta$. By unitarity the mean changes by at most $\eta$ in norm. Independence, matrix multiplication and the trace bound give the fourth power in (7i). The original character coefficient and the trace supply the two factors $d_k$. Absolute summability permits differentiation and integration. Each log derivative is between zero and $6PS^3$ times the displayed series. Twice the first and once the second have the **same** upper bound. Integrating their difference and using $(x+y)^4\le8(x^4+y^4)$ proves (7i).

For (7j), convexity along the segment of positive operators from $T_D$ to $T$ gives
$$
 0\le Z_P-Z_{P,D}\le P\operatorname{Tr}((T-T_D)T^{P-1}).
$$
Indeed the second derivative is a sum of nonnegative multiples of $\operatorname{Tr}(E U_s^i E U_s^{P-2-i})$, squared Hilbert–Schmidt norms. Dominate the omitted operator by the sum of all bad single bonds. Now every unmarked weight is the full Wilson weight. Apply the same deleted-plaquette proof with $\eta=0$ to conclude $1-Z_{P,D}/Z_P\le3PS^3 H_4(l)$. With $\tau=3S^4 H_4(l)$, the half loss counted twice costs at most $-2\log(1-\tau/2)\le-\log(1-\tau)$, and the full loss has this last bound. This proves (7j). Neither proof takes absolute values termwise on an ordered history.

**Scaling and an explicit finite calculation.** Replace $\Phi$ in the proof of (7h) by $\Phi_a=\phi_1+a\phi_5$ and remove $3S^4$ on both sides to bound $H_a$. Define $x_4$ by $\Phi_4(x_4)=4/c$ and $u_4=(2-4\gamma)/\Phi_4'(x_4)$. We obtain
$$
 x_4\simeq7.75905266,\qquad u_4\simeq.06383067,\qquad
 l=\lceil x_4\beta+u\log\beta\rceil,\quad u>u_4 .
$$
At this $l$, $S^4 H_4(l)\to0$. Also $\phi_1(x_4)-4>\phi_5(x_4)$, since $7.75<x_4<7.76$, $\phi_1(7.75)>9.9$ and $\phi_5(7.76)<3$. These loose bounds follow from $\operatorname{arsinh}y=\log(y+\sqrt{1+y^2})$ and the series of §1.3. Hence $\delta\to0$, $\eta=O(\delta)$, and $\eta^4 H_0/H_4\to0$ exponentially. The two errors vanish on the actual schedule. For a simpler choice use $l=\lceil 8\beta\rceil$. To cover **every** rung with a prescribed error, increase $l$ until the upper bounds just given certify $\delta<1$ and (7i) below that error. This terminates at each finite size by summability. No claim about an optimal exponent for the Wilson defect follows.

The fully cut partition is a finite contraction. Expand $\chi_k$ by $\chi_{k+1}=\chi_1\chi_k-\chi_{k-1}$ and use quaternion multiplication. Odd coordinate moments vanish and the single-link even moment for multi-index $b\in\mathbb N^4$ is
$$
 E\prod_{i=1}^4 x_i^{2b_i}=\frac{\prod_i(1/2)_{b_i}}{(2)_{\sum_i b_i}} ,
$$
by writing a radial Gaussian as independent length and uniform direction. The notation $(t)_j$ denotes a rising factorial. Only the scalar Bessel coefficients remain to be enclosed for a numerical evaluation. In particular the phase and size test (4) can use this **finite** ratio with $.154$ and error $<.001$, by the same two implications as in §3.5 on the late scheduled sides. Nothing in the moment formula bounds its value uniformly.

## 4. Even the exact ground normalization has a time cost

**P.** For the same original Wilson transfer and any integer $p\ge1$,

$$
 \boxed{\quad \log F_{2p}\ \ge\ \frac{V}{24}\kappa^{2p},
 \qquad \kappa=e^{-8370}/9 .\quad}
 \tag{8}
$$

The constant is deliberately conservative. The content is the spatial volume in the **log** of the trace with the exact vacuum energy removed. In particular no fixed-time trace bound with a fixed excited allowance works on growing scheduled boxes. If $A(\beta,N)\le h$ and $N$ is even, then $N\ge\log(V/(24h))/\log(1/\kappa)$ when the numerator is positive. The scheduled $N$ of (3) easily clears this logarithmic lower bound. This result concerns short times, not a lower bound at fixed physical time independent of $m$.

The one-square idea in [WilsonStarBounds, §7.3](../LEAN/aperanton/WilsonStarBoundsAndRelativeTransferComparison0B88CC92D3.md#L284) is useful here. We need many tests after conditioning. The centered residual in the proof below is used on only **one** side of a pairing, so that the inverse convolution never acts on an arbitrary function of previous squares.

### 4.1 Conditional variance and the Rayleigh bound

Use the stationary probability $\nu=f^2\pi$, put $h=\rho f$, and let $\mathcal P g=\mathcal T(fg)/(\lambda f)$. This reversible Markov operator is positive semidefinite on $L^2(\nu)$ and unitarily equivalent to $\mathcal T/\lambda$. We have $Wh=\lambda f$ on invariants. For a spatial square $C$, write $Y=\cos(n\theta_C)$, $n=\lceil64\sqrt\beta\rceil$, where $\chi_C=2\cos\theta_C$. Take any invariant history $\mathcal H$ of previously read squares missing one bond of $C$. Set $u=Y-E_\nu[Y\mid\mathcal H]$ and $\sigma^2=E_\nu u^2$.

Condition on every other link under $\nu$. Expanding both copies of $f$ by the positive ungauged equation, the selected link has a mixture of translated densities proportional to $e^{2t x}$ on $S^3$, $x$ a unit coordinate, $0\le t\le6\beta$. Four spatial staples and two temporal factors combine linearly in that quaternion. The law of the square holonomy is also such a mixture. The mixing weights include each component's integral.

Here are bounds independent of the translations. With $w$ one normalized component, integration by parts gives
$\int |\nabla\log w|^2 w=-\int \Delta\log w\,w=6t E_w x\le36\beta$.
For polar angle $\theta$ from the identity, $\Delta\log\sin\theta=\cot^2\theta-1$. Integrating off two polar caps and letting their radii decrease to zero (boundary term $O(\text{radius})$), one obtains $X=E_w\cot^2\theta\le1+\sqrt{36\beta X}$, hence $X\le36\beta+2$. Integrating $\cos(k\theta)$ once against $\sin^2\theta\,w$ gives
$$
 |E_w\cos(k\theta)|\le(2\sqrt{36\beta+2}+6\sqrt\beta)/k .
$$
At $n,2n$ these are below $.29,.145$. Thus $\sigma^2\ge(1-.145)/2-.29^2>1/3$ by conditioning. In particular no independence of the squares was used.

Let $P_0$ cut just the four indices of $C$ at $D_0=\lceil24\sqrt\beta\rceil$. On one bond $-\Delta v/v=6\beta x-4\beta^2(1-x^2)\le6\beta$, and the spherical eigenvalues are $j(j+2)$. Pair the differentiated product kernel with the nonnegative $h$ at both ends. Summing over the four bonds gives
$$
 \|W^{1/2}(1-P_0)h\|\le\sqrt\lambda\,\sqrt{24\beta}/(D_0+1).
$$

Now $\lambda\sigma^2=\langle u h,YWh\rangle$ in Haar space. Its high part has absolute value at most $\lambda\sigma\sqrt{24}/24$, by the top Rayleigh bound applied to $uYf$ and $|Y|\le1$. In the low part use Cauchy–Schwarz on $W^{1/2}uh$ and $W^{-1/2}YWP_0h$. The second norm is at most $R_{D_0+n}^{-2}\sqrt\lambda$. Indeed multiplication by $Y$ raises each of the four indices by at most $n$, the outside convolutions commute through it, and on the four links the remaining full convolution is bounded by its square root in norm. One can first cut outside indices and then pass to the limit. Consequently

$$
 \frac{\langle u,\mathcal P u\rangle_\nu}{\sigma^2}
 \ge (\sigma-\sqrt{24}/24)^2 R_{D_0+n}^4\ge\kappa.
$$

For the last constant, $R_k\ge\exp[-k(k+3)/(4\beta)]$. Indeed the adjacent ratios $v_j=I_{j+1}(2\beta)/I_j(2\beta)$ decrease in $j\ge1$. In the integral for $I_j$ they are means of $x$ with density proportional to $e^{2\beta x}(1-x^2)^{j-1/2}$, by differentiating the normalized power series. Increasing $j$ weights $|x|$ by $1-x^2$, decreasing the mean of $|x|\tanh(2\beta|x|)$. The recurrence $v_j=\beta/(j+1+\beta v_{j+1})$ then gives $v_j\ge e^{-\operatorname{arsinh}((j+1)/(2\beta))}$. Multiply for $j=1,\ldots,k$. Here $k\le90\sqrt\beta$ and $(\sigma-\sqrt{24}/24)^2>1/9$.

### 4.2 Accumulating information without factorizing the rows

Take $V/4$ disjoint $12$ squares based at even first and second coordinates, with the third coordinate unrestricted. Let $X_0,X_p$ be stationary slices, $\mathcal H_i$ the previous readings $Y_1,\dots,Y_{i-1}$ at $X_0$, and $u_i$ their next residual as above. By positivity and Jensen on the spectral measure,

$$
 E[u_i(X_0)u_i(X_p)]\ge\sigma_i^2\kappa^p.
$$

The function $u_i(X_p)$ uses the same regression function evaluated on the second slice. Cauchy–Schwarz gives $E|E[u_i(X_0)\mid X_p,\mathcal H_i]|^2\ge\sigma_i^2\kappa^{2p}$. For a variable in $[-1,1]$ the relative entropy of two laws is at least half the squared mean difference, by the exponential tilt inequality and the bound one on every tilted variance. Apply this conditionally to $Y_i(X_0)$ given $(X_p,\mathcal H_i)$ versus given $\mathcal H_i$ alone. The chain rule and data processing give

$$
 I(X_0:X_p)\ge\sum_i I(Y_i(X_0):X_p\mid\mathcal H_i)
 \ge V\kappa^{2p}/24 .
$$

If $k_p$ is the kernel of $\mathcal P^p$ against $\nu$, Jensen gives $I=\int k_p\log k_p\,d\nu^2\le\log\int k_p^2d\nu^2=\log F_{2p}$. This proves (8). This calculation uses the stationary infinite-time slice law **only** to bound the exact finite periodic trace by a spectral identity. It never replaces the finite-period Gibbs marginal by $\nu$.

## 5. A positive test that retains the signed cancellation

### 5.1 Two replicas, four endpoints [P]

For even $N$ let $H$ be the kernel of $\mathcal T^{N/2}$ on $L^2(\pi)$. On $x_1,x_2,y_1,y_2$ with base measure $\pi^4$, put $H_{ij}=H(x_i,y_j)$ and

$$
 p=\frac{H_{11}^2 H_{22}^2}{Z_N^2},\qquad
 q=\frac{H_{12}^2 H_{21}^2}{Z_N^2}.
$$

Both integrate to one. The product around the four-cycle gives

$$
 \int\sqrt{pq}=\frac{Z_{2N}}{Z_N^2}=e^{-A},\qquad
 1-e^{-A}=\frac{\int(H_{11}H_{22}-H_{12}H_{21})^2}{2Z_N^2}.
 \tag{9}
$$

The numerator integral uses $\pi^4$. No infinite-time limit, eigenvalue estimate or assumed clustering appears. At rung zero an odd base may be avoided by one doubling under (2) or by starting the construction on a tail.

Reveal endpoint data in any fixed finite order exhausting the fields. Write $p_{<i},q_{<i}$ for history densities in a **common** product reference measure, with the slice densities included if using link Haar. Let $B_i(w)=\int\sqrt{p_i(\cdot\mid w)q_i(\cdot\mid w)}$. Telescoping the prefix affinities gives the exact positive budget

$$
 1-e^{-A}=\sum_i\int\sqrt{p_{<i}q_{<i}}\,(1-B_i(w))\,dw.
 \tag{10}
$$

This follows by disintegration, including each history normalizer. With noisy or incomplete observations the right side gives only the observed cost until the unresolved conditional term is added. In particular a selected parameter or map must specify **which law of histories** its bound uses. If a common positive kernel is retained on one block up to a pointwise ratio in $[e^{-u},e^u]$ *before* normalization, the normalized ratio lies in $[e^{-2u},e^{2u}]$, giving $1-B_i\le(e^u-1)^2/2$ by the squared difference of square roots. A common multiplicative scalar can be removed first.

**C.** A bound on (10) of $1-e^{-1/80}$ suffices on the actual sides, or strictly below $1-e^{-31/200}$ in (4). For $J$ comparable blocks a uniform local upper estimate of order $J^{-1/2}$ on $u$ needs a sufficiently small coefficient. More precisely $\sum_i (e^{u_i}-1)^2/2<1-e^{-31/200}$ suffices. There are $12S^3$ individual positive endpoint links in this representation. In the band of §2 one could instead retain blocks and estimate (10) in their actual conditional laws. The identity (10) alone earns no upper bound.

### 5.2 Precisely where open lines lose the signal

**P.** Both laws of (9) are invariant under independent vertex gauges on each endpoint slice. Average over these gauges. The links of any forest on each slice become independent Haar, even jointly with gauge-invariant data, by integrating leaf gauges successively. In particular every individual open-line marginal is identical under $p,q$. The complete cost is strictly positive for $\beta>0$ since the transfer has rank at least two. For example the constant and a square trace are invariant harmonics with positive multipliers and $\sqrt\rho$ is invertible at fixed size. Thus summing **unconditional** line costs gives exactly zero in an instance of the requested ratio with a strictly positive answer.

Here is a quantitative example on the same fields. A single endpoint of $p$ or $q$ has density $(\mathcal T^N)(x,x)/Z_N$ relative to $\pi$, the spatial slice marginal on the actual $N\times S^3$ Wilson torus. Take two adjacent parallel open rows of length $k\le S-1$ with all $k+1$ transverse rungs held. The rungs with either row are a forest. Thus either row conditionally has product Haar law. The conditional expectation of every invariant function of the rectangle equals its unconditional expectation because the rungs alone form a forest. One can use continuous versions at any fixed rungs, or gauge them to one.

To bound the plaquette energy let $U=NS^3$, take $N\ge2$, and let $Z'$ use $e^{-\beta\sum D_p}$. The same small ball as in §3 on all $4U$ links gives

$$
 -\log Z'\le U(96+4\log6+6\log\beta).
$$

Relative entropy to product Haar is nonnegative, so $\beta E\sum D_p\le-\log Z'$. By translations the mean of any one spatial face is at most
$\varepsilon_\beta=(96+4\log6+6\log\beta)/\beta$, also given the rungs. Under the product of the two conditional row marginals the $k$ squares are independent Haar, since each reads a fresh pair of row links. Testing relative entropy by $-t\sum_{i=1}^k D_i$ yields

$$
 {\rm KL}(\text{joint rows}\,\|\,\text{product rows}\mid\text{rungs})
 \ \ge\ k\big[\tfrac32\log(1/\varepsilon_\beta)-1\big]
 \quad(\varepsilon_\beta\le1),
 \tag{11}
$$

using $t=1/\varepsilon_\beta$ and $Q(t)\le t^{-3/2}$. The obstruction holds on the actual scaling $\beta_m\sim sm$. It is internal to a slice. A large common dependence in both $p,q$ can cancel, so (11) is **not** a lower bound on (10).

**L.** [Root 1763, `product_bound` and `spaced`](../LEAN/aperanton/Aperanton/LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D.lean#L188) controls a product on **one** line with the same pieces in the four endpoint entries. The kernel cross ratio $k(x,z)k(y,w)/(k(x,w)k(y,z))$ is at most $1+R^2e^{-n/R}$ under the stated step bounds. In the reference band, for every fixed base the spacing $4(\lceil e^{j/3}\rceil+1)$ has twice its value at most $e^{7j/20}$ eventually. The cross factor can be chosen with its $2^jM$ power at most two. This is compatible with (11). Conditional comparison of two different histories changes staples and the distributions of the unobserved links. The missing estimate must handle these changes jointly. The theorem's arbitrary common pieces are not four independently chosen pieces.

### 5.3 Which blocked comparisons could replace (10)

[Root 2878](../LEAN/aperanton/Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L105) gives $W_i(n)=A_{i+1}(n)-A_i(2n)$ at the **same starting coupling**, and

$$
 A_0(2^h n)=A_h(n)-\sum_{i=0}^{h-1}W_i(2^{h-1-i}n).
$$

For (4) this needs $2^h n\le C2^j$. A bound on the whole signed sum can serve, while a per-level loss repeated $h$ times must fit the **total** budget. The [return criterion](../LEAN/aperanton/Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L490) for fixed bounded coupling ranges instead allows cofinally many sides at each unpaid level. After the side comes a continuous majorant on the seam square, then every interior pair $(\tau,u)$, then cofinally many **common** horizons. The signed log coefficients are $2,-1,-2,1$ on the coarse half, coarse full, fine half and fine full. The positive upper budget uses $2,1,2,1$. The four normalized laws differ. For the large-side calculation use sides at least six. The choice $3/20$ leaves only $1/200$ to the next level, with strict inequality for the sum. See [the seam audit](WHAT_STAYS_CONDITIONAL_IN_THE_GROUPED_RETURNS_WELD_2026-12-26.txt). Neither cofinality nor fixed-box convergence bounds the first successful side as a function of coupling.

A separate same-side comparison of $v_\beta$ and $v_{4\beta}^{*4}$ on side four would suffice there with $A_1(2)<.126$ and $\Delta=A_0(2)-A_1(2)\le.029$. The [four responses paper](../LEAN/aperanton/SignedWilsonFourResponsesAndBinaryContacts720D9AEBCD.md) keeps the two spatial and two temporal responses. In general an interpolation of the log weight with score $U$ costs $2E_{N}U_N-E_{2N}U_{2N}$ in the derivative of (1). A constant per step cancels. The direct $.12108$ upper bound and a second upper bound on $A_1$ cannot be subtracted to prove the $.029$ comparison.

### 5.4 Reweighting the coupling on the same box [P]

The two adjacent scheduled couplings give almost disjoint Wilson laws at the same large side, even though their ratio tends to one. Here is a quantitative proof with an exterior-uniform local estimate. It applies to the original measure **before** any blocking. Use either period of (1), all periods at least three. Let $v$ denote the number of sites and $L(\beta)$ the log of its raw partition. Write $P_\beta$ for its normalized law. For $1\le x<y$ and $C_{\rm F}=(8\cdot600^2\cdot17^2\cdot81)^{-1}$,
$$
 \begin{aligned}
 L''(\beta)&\ge C_{\rm F} v/\beta^2 &&(\beta\ge1),\\
 \int\sqrt{dP_x\,dP_y}
 &=\exp[L((x+y)/2)-(L(x)+L(y))/2]\\
 &\le\exp[-C_{\rm F}v(y-x)^2/(8y^2)],\\
 D_{\rm KL}(P_x\|P_y),\ D_{\rm KL}(P_y\|P_x)&\ge C_{\rm F}v(y-x)^2/(2y^2).
 \end{aligned}
 \tag{11a}
$$
In particular total variation tends to one and $1+\chi^2$ diverges at least exponentially in $v(y-x)^2/y^2$ when that quantity diverges. These statements already hold for the distribution of the single sufficient statistic $\sum_p\chi_p$.

**Local variance.** On one translated SU(2) link let $t\ge0$ be its Wilson parameter and $D=2-\chi$ in its own preferred frame. The Haar density of $D$ is $\pi^{-1}\sqrt{D(1-D/4)}$ on $[0,4]$. Put $w=(1+t)^{-1}$. Its Laplace transform $Q(t)$ is at most $3w^{3/2}$ by §3 and $Q\le1$. Under the tilt each interval $[w/4,w/2]$ and $[w,5w/4]$ thus has probability at least $e^{-5/4}/(48\pi)>1/600$. Indeed the Haar density there exceeds $\sqrt w/(4\pi)$. Using independent copies in the variance identity gives $\operatorname{Var} D\ge w^2/(4\cdot600^2)$.

At each chosen site keep the two outgoing links $X,Y$ of directions 0 and 1 free. Hold everything else fixed. Exactly one face contains both links. For fixed $Y$ the total character score as a function of $X$ is a constant plus $2X\cdot(A+O Y)$ for a fixed vector $A$ and orthogonal quaternion map $O$. Put $r=|A+O Y|$. For each fixed $X$ the law of $Y$ has parameter at most $6\beta$ and therefore density at most $6e(1+6\beta)^{3/2}$ against Haar. The set $r<1/(16\beta)$, if nonempty, fits inside a chord ball about a point on the sphere of radius $1/(8\beta)$. The bound of §6 gives probability at most
$$
 6e(1+6\beta)^{3/2}\frac{2}{3\pi(8\beta)^3}<1/2 .
$$
This persists after integrating $X$. On the complementary event the conditional variance in $X$ of the score is at least $r^2/[4\cdot600^2(1+\beta r)^2]\ge1/[4\cdot600^2(17\beta)^2]$. Thus the two-link conditional variance is at least $1/[8\cdot600^2(17\beta)^2]$ for **every exterior**.

Choose bases two sites apart in every direction, using $\lfloor n/2\rfloor$ choices on a cycle of length $n$. A face cannot read links of two different chosen bases. There are at least $v/81$ bases. Conditional on all remaining links, the pairs are independent and the score is a constant plus their sum. Total variance and $L''=\operatorname{Var}\sum_p\chi_p$ give the first assertion. Subtract the quadratic of constant second derivative $C_{\rm F}v/y^2$ on $[x,y]$ and apply midpoint convexity and the tangent inequalities to obtain the other two. For $\chi^2$ use Jensen on the likelihood ratio under the numerator law. The likelihood ratio depends only on the score.

**Consequence on (3).** At either period $v$ is $8N_m^4$ or $16N_m^4$. Since $y-x=\beta_{m+1}-\beta_m=s+o(1)$, the cost in (11a) grows at least as a constant times $16^m/m^2$. This is also an obstruction to reweighting across the *whole* reference band of §2 at $N\asymp2^m$, since its width is of order $m^{-2}$. Bounded relative entropy for separate laws requires $|y-x|=O(y/N^2)$. This conclusion does not compare two different dimensional spaces of links. It tests the same-box change of coupling used before or after a doubling.

Let $\mathcal B_P$ be the affinity in (11a) at period $P$. The exact cancellation left after such changes is
$$
 \log(\mathcal B_N^2/\mathcal B_{2N})
 = A((x+y)/2,N)-[A(x,N)+A(y,N)]/2 .
$$
Thus the estimate on either affinity separately does not decide this ratio. The leading fluctuation cost can occur on **both** sides.

**A tilt in the signed window cannot undo this curvature.** Let $Z_+=(Z(2N;2N)+Z(N;2N)^2)/2$, as in the [signed-window calculation](WILSON_SIGNED_WINDOWS_AND_TRANSFER_PURITY_20261227_615C4A_6F42.md#L597). For any tilt $r$ the log density of the corresponding window measure proportional to $e^{-rt}Z_+(t)$ has second derivative at least $k=16 C_{\rm F}N^4/y^2$ on $[x,y]$. Indeed the derivative of the log sum gives a weighted average of the log second derivatives plus a nonnegative variance. For $0<d<(y-x)/2$, the probability of $[x+d,y-d]$ is at most $2e^{-kd^2/2}$. Translate each point by $d$ in the direction of the sign of its log derivative. The unnormalized density increases by at least $e^{kd^2/2}$, and each of the two translations is injective. This proves the bound even if one endpoint dominates.

In the notation of that paper at `fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2` the normalized signed integrand $1-91(1-e^{-A})/(1+e^{-A})$ is in $[-90,1]$. Replacing its average by the average conditioned within $d$ of the endpoints costs at most $182e^{-kd^2/2}$. Taking $d=y\sqrt{\log N}/(\sqrt{C_{\rm F}}N^2)$ gives $182N^{-8}$ if the window is wide enough. Otherwise the endpoint strips cover it. The remaining sign in these strips is still a joint Wilson question. The result is compatible with arbitrarily thin windows and the freedom to move the endpoints in root 1501.

## 6. What R2907 can put in a Wilson integral

**L.** [Root 2907, `exists_filling`](../LEAN/aperanton/Aperanton/AFieldOfSU2OnTheBoundaryOfACubeExtendsToTheCubeAtTheSizeOfItsBoundary4D.lean#L1789) gives $C>0$ for a fixed finite ambient index type and bound $\eta_0\ge0$, before the field, location, integer side $L\ge1$, two to four axes and $0\le\eta\le\eta_0$. Unit quaternions on the links, rim plaquettes of defect $\le\eta/L^2$, and in two axes a boundary product error $\le\eta$, give an extension keeping all rim links with every plaquette defect $\le C\eta/L^2$. [`exists_filling_all`](../LEAN/aperanton/Aperanton/AFieldOfSU2OnTheBoundaryOfACubeExtendsToTheCubeAtTheSizeOfItsBoundary4D.lean#L1927) even gives a single extension per field and cube for every admissible $\eta$ with a monotone $C(\eta)$. In these conventions

$$
 D_p=2-\operatorname{Re\,tr}U_p=\mathtt{defect}^2=\tfrac12\|U_p-I\|_F^2 .
$$

For the fixed-bound version the proof at lines 961, 970, 1175–1176 and 1799 allows $n_0>6(126\eta_0+3)^2$ integral, $C_5=4+7\cdot2160 n_0^2$ and $C=1250((1+16 C_5^2\eta_0)/2+C_5)+(16\cdot625^2+2)C_5^2\eta_0$. These are sufficient constants. They cannot be held fixed while sending $\eta_0$ to infinity.

A four-cube has $6L^2(L+1)^2$ plaquettes. Thus the extension costs at most $6(1+1/L)^2\beta C^2\eta^2$ in action. A point has zero product Haar volume when a link is free.

**P.** For an embedded cube $L\ge2$ with only its strict interior links free, write $n=4L(L-1)^3$, $p=6L^2(L-1)^2$ for free links and faces touching them. Integrating balls of radius $0<r\le1$ about the filling gives conditional partition at least $(r^3/6)^n\exp[-p\beta(C\eta/L^2+4r)^2]$ with frozen factors removed. Hence for $t>\eta/L^2$ the conditional probability of any defect $>t$ in the cube is at most

$$
 \min\{1,\exp[n\log(6/r^3)+p\beta(C\eta/L^2+4r)^2-\beta t^2]\}.
 \tag{12}
$$

The radial estimate in §3 gives the 6. Compare the independent [2906/2907 handoff §3](../STDLIB/build/aperanton/exothen2/unify/hand_20261210b/handoff_1227/c917_roots_2906_2907.md) with 7. For fixed positive $\eta$ and $r=\eta/L^2$, the entropy term alone grows like $24L^4\log L$. At $L\asymp1/a_m$, $\beta_m=O(\log L)$ and bounded $t$, this upper bound becomes one.

There is a stronger obstruction to applying the hypothesis directly to a **typical microscopic** rim at those sides. On a fixed three-dimensional face choose at least $\lfloor L/2\rfloor^3$ plaquettes of one orientation at even offsets in its three axes. Mark one common-direction link per plaquette. No face reads two marked links. Given all other links the marked links are independent translated one-link Wilson laws with parameter at most $6\beta$. Their densities are at most $6e(1+6\beta)^{3/2}$ by the same Haar lower bound with radius $(1+6\beta)^{-1/2}$. The Haar probability of defect $\le u$ is at most $2u^3/(3\pi)$. Thus, in the ordinary periodic law without a boundary cut,

$$
 \Pr(\text{every rim defect}\le\eta/L^2)
 \le\left[\min\left(1,\frac{4e}{\pi}(1+6\beta)^{3/2}\frac{\eta^3}{L^6}\right)\right]^{\lfloor L/2\rfloor^3}.
 \tag{13}
$$

This tends to zero for bounded $\eta$ on the stated scaling. Take a nonwrapping cube with a spare lattice layer. The result concerns a prescribed raw rim. It does not exclude selecting a good coarse boundary, repairing a rough one, or using a multiscale collar with different tolerances. Such a map must include its measure and normalization cost. A field extension by itself provides none of those comparisons.

**Later local repair [L, P].** [Root 2910](../LEAN/aperanton/Aperanton/RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D.lean#L845) takes a different action. It changes every link whose two ends are in the cube to a pure gauge, including the rim links, and keeps all other links. For $L+1$ strictly below every period it gives [exact flatness inside](../LEAN/aperanton/Aperanton/RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D.lean#L1108). Under `CleanSurface` at $\epsilon\ge0$ for a conjugation-invariant length $f$ satisfying `ConjLength`, [every plaquette after repair](../LEAN/aperanton/Aperanton/RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D.lean#L1180) has $f$ at most its old value plus $17 L^2\epsilon$.

On the fine SU(2) links this map has **singular image law**, even on a positive-probability clean event. For $L\ge1$ fix one contained face. Flatness gives its holonomy equal to one almost surely in the image. Under the original finite-$\beta$ Wilson probability, condition on every link except one edge of this face. Flatness determines that edge uniquely and its conditional density is absolutely continuous with respect to nonatomic Haar measure. The event has probability zero. This proves singularity and excludes any finite relative entropy comparison of these full laws. It leaves open a randomized repair, integration of the omitted variables, or comparison only after projection to fewer observables.

### 6.1 A uniform Wilson energy estimate with fixed exterior [P]

The [graded refill of root 2911](../LEAN/aperanton/Aperanton/AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D.lean#L2602) removes the need to start with a clean microscopic rim for its energy conclusion. There is a different, quantitative measure obstruction. We first prove the estimate it needs.

Use an embedded cube of $l$ **vertices** on each side, $v=l^4$, and write $E$ for the sum of $D_p$ over contained faces. Let $\beta\to\infty$ and $l/\beta\to\infty$. Condition on the complement of the links having both ends in the cube, or keep also the boundary links fixed. For any fixed $t>0$ the partition integral $Z_l(t\beta)$ with deficit weight obeys
$$
 \frac1v\log\frac{Z_l(t\beta)}{Z_l(\beta)}
 =-\frac92\log t+o(1).
 \tag{13a}
$$
The error is uniform in the exterior and in $t$ in compact subintervals of $(0,\infty)$. Crossing faces can either be included or omitted. There are only $O(l^3)$ of them and $0\le D_p\le4$. The same proof works on a torus with shortest period $\gg \beta$ in the sense that its ratio to $\beta$ tends to infinity.

**Proof.** Tile the interior by disjoint vertex blocks of side $d=\lceil(\log\beta)^2\rceil$, leaving one layer near any fixed boundary and any final remainders. Put $n_d=4(d-1)d^3-d^4+1$. For a single open block the integral over internal links is
$$
 Z^{\rm op}_d(t\beta)=(t\beta)^{-3 n_d/2}\,C_d\,(1+o(1)),
 \qquad |\log C_d|=O(d^4\log d).
 \tag{13b}
$$
The point is uniformity at this **growing** $d$. Fix a rooted tree given by walking to each vertex in increasing coordinate order. Set its links to the identity by successive site gauges. Haar integration of the tree links costs exactly one, since for fixed tree links the remaining changes are fixed left and right multiplications. This leaves $n_d$ free quaternions. Each remaining link is a holonomy around the two tree paths and that link. Commuting the added step left past later axes uses at most $4d$ elementary squares, with conjugations cancelling in the norm. Thus each link distance from one is bounded by $4d\sqrt{E_{\rm block}}$.

Use imaginary quaternion coordinates $y$ near one, with real part $(1-|y|^2)^{1/2}$. Near the identity the single-link Haar density is $(2\pi^2)^{-1}(1-|y|^2)^{-1/2}$. The quadratic part $Q_d$ of the block energy is the sum over faces of the squared linear curls. The same path argument on the linear field gives
$$
 (16 n_d d^2)^{-1}\|y\|^2\le Q_d(y)\le24\|y\|^2.
$$
The upper estimate uses four entries per curl and at most six faces per link. Thus $C_d=(2\pi^2)^{-n_d}\int e^{-Q_d(y)}dy$ has the claimed bound. On $E_{\rm block}\le\beta^{-3/4}$, the exponent error in replacing $E_{\rm block}$ by $Q_d$ is $O(\beta d^4(d\beta^{-3/8})^3)=o(1)$ by Taylor expansion of each four-link product. The product density relative to its value at zero is $1+o(1)$ there. The same estimates on $Q_d\le\frac12\beta^{-3/4}$ show this latter ellipsoid lies in the first region. Its Gaussian mass fraction tends to one since $E_{\rm Gauss}Q_d=3n_d/(2t\beta)$, while the omitted Wilson integral is bounded by $e^{-t\beta^{1/4}}$, negligible against the main term. This proves (13b).

For the upper bound on the full integral drop all other faces. For a lower bound we need *compatible representatives* near every block boundary. Use site coordinates for this purpose. For each nonroot site take as variable the product along its tree path. These products are independent Haar under the tree measure by triangular substitution. Restrict only the products at boundary sites to distance at most $1/\sqrt\beta$ from one. The price in minus log measure is $O(d^3\log\beta)$ per block. The gauge-fixed open integral is independent of the products.

Require also the gauge-fixed nontree links with both endpoints on the boundary to have distance at most $2/\sqrt\beta$ from one. This costs $O(d^3\log d+1)$ per block in minus log of the open integral fraction. In fact in the Gaussian coordinates $x=\sqrt{t\beta}\,Q_d^{1/2}y$ (matrix square root), project onto the span of the rows of $Q_d^{-1/2}$ reading those boundary components. Its rank is $O(d^3)$ and row norms are at most $4d\sqrt{n_d}$. Constrain this projection to a Euclidean ball of radius $c/(d\sqrt{n_d})$ for sufficiently small fixed $c>0$. An inscribed coordinate cube in an orthonormal basis gives the claimed cost. The independent complementary projection has probability at least $1/2$ of keeping $Q_d(y)\le\frac12\beta^{-3/4}$ together with this restriction, by the same first moment estimate. The uniform density and Taylor comparisons therefore apply on this restricted integral too. Undoing the site gauges leaves the original boundary links within $4/\sqrt\beta$ of one.

All remaining free links outside the blocks are restricted within $1/\sqrt\beta$ of one, at cost $O((v/d+l^3d)\log\beta)$. Each face crossing blocks reads only such links and boundary links of blocks. It costs $O(1)$ in the exponent, except for $O(l^3)$ faces at any frozen outer boundary which cost $O(\beta)$ each. Hence the two log bounds differ by at most
$$
 O\big((v/d+l^3 d)\log\beta+\beta l^3\big)+o(v)=o(v).
$$
The very same blocks can be used at $t\beta$ and $\beta$. Their $\log C_d$ terms cancel, their vertex fraction tends to one and $n_d/d^4\to3$. This proves (13a). For rectangular tori replace $l^3/v$ in the estimates by a constant times the reciprocal shortest side.

Consequently, with $\lambda_*=9/2$ and $h_*(x)=x-1-\log x$,
$$
 \Pr\big(\beta E/v\ge \lambda_*x\mid{\rm exterior}\big)
 \le\exp\{-v[\lambda_* h_*(x)+o(1)]\}\quad (x>1),
 \tag{13c}
$$
with the reverse tail for $0<x<1$. Apply exponential Markov to $e^{(1-1/x)\beta E}$ and (13a) with $t=1/x$. Changing whether crossing faces are read costs $o(v)$ in the exponent. This concentration is for the sum on a full box. It makes no claim of independent plaquettes.

**An actual cancellation in the signed coupling derivative.** For the tori of (1), if $N/\beta\to\infty$ and $\beta\to\infty$, we obtain
$$
 \left|\partial_\beta A\right|
 =O\!\left(\frac{N^4}{\beta}\sqrt{\beta^{-1/32}\log\beta+\beta/N}\right).
$$
Use $d=\lceil\beta^{1/32}\rceil$ and energy threshold $\beta^{-27/32}$ in the block proof. The Taylor error is $O(\beta^{1+7/32-81/64})=O(\beta^{-3/64})$. The Gaussian ellipsoid occupies a fraction tending to one and the omitted exponential rate is $\beta^{5/32}$, dominating $d^4\log\beta$. Thus the error in (13a) is $O(\delta)$ on $[1/2,2]$, $\delta=\beta^{-1/32}\log\beta+\beta/N$, including the interface and remainder charges. Convexity of the normalized log integral in $t$ bounds its derivative at one by the two secants of length $\sqrt\delta$. Hence $\beta\mathbb E E/v=9/2+O(\sqrt\delta)$ on each torus. On the isotropic one every face consequently has mean deficit $(3/4+O(\sqrt\delta))/\beta$. In $\partial_\beta A=\mathbb E_{\rm full}E-2\mathbb E_{\rm half}E$ the leading terms cancel with exactly the volumes of (1). This improves the volume coefficient in (3b) at high coupling. On the actual schedule the resulting upper bound still grows exponentially in the rung.

### 6.2 A measure obstruction for every refill satisfying 2911 [P from L]

Let $r=2^j,\ R=8r$ with $\beta\to\infty$, $r/\beta\to\infty$ and room for the embedded box on the Wilson torus. In particular one can use dyadic $r\asymp1/a_m$ along (3) without the cold inequality. Use the [precise energy and link convention](../LEAN/aperanton/Aperanton/AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D.lean#L2461). Set $v=(2R+1)^4$, $w=(2r+1)^4$, $\theta=8^{-4}$ and $D=E_R-E_r$. Root 2911 at `a249012fa059fca94ca081cfb130ffe3358e029e` gives one finite $C$ for fields refilled on the inner links with
$$
 E_R^{\rm out}\le D+C\min(D,D^{4/5}).
 \tag{13d}
$$
The same field can meet the maximum-defect bound of that theorem. Only (13d) is needed here.

**Claim.** Starting with the original Wilson draw, for any measurable or randomized choice satisfying (13d) almost surely, the distribution of the resulting field on the big cube and the original Wilson distribution there have total variation distance at least $1-e^{-c v}$ for some $c>0$ eventually. The relative entropy of the former with respect to the latter is at least $c'v$. This remains true if the choice uses the entire original configuration.

Indeed $w/v\ge\theta$. Apply (13c) to the original large box at $x=1+\theta/8$ and the small box at $x=7/8$. Conditioning and integrating gives both estimates together off a set of probability $\le e^{-c_1 v}$ for some $c_1>0$. Thus
$$
 \beta D/v\le\lambda_*(1-3\theta/4).
$$
The added term in (13d) contributes at most $C\lambda_*^{4/5}(\beta/v)^{1/5}=o(1)$ in these units. With probability at least $1-e^{-c_1v}$ the image therefore lies in $\{\beta E_R/v\le\lambda_*(1-\theta/2)\}$. Its original probability is at most $e^{-c_2v}$ by (13c) at $1-\theta/2$. Testing this event proves the variation bound. Binary data processing gives the entropy lower bound $(1-e^{-c_1v})c_2v-\log2$. One may take $c_1$ smaller than both $\lambda_*h_*(1+\theta/8)$ and $\theta\lambda_*h_*(7/8)$, and $c_2<\lambda_*h_*(1-\theta/2)$ positive.

In fact **one scalar measurement** already gives
$$
 \liminf\frac1v D_{\rm KL}(\mathcal L(E_R^{\rm out})\,\|\,\mathcal L(E_R))
 \ \ge\ \frac92\big[-\theta-\log(1-\theta)\big]>0 .
 \tag{13e}
$$
By (13c) and $w/v\to\theta$, $\beta D/v\to\lambda_*(1-\theta)$ in probability. The added cost in (13d) tends to zero in these units. Test the two energy laws at $\lambda_*(1-\theta+\epsilon)$ for any fixed $0<\epsilon<\theta$ in the scaled variable. The output probability below the threshold tends to one and (13c) bounds the input probability. Apply the same binary inequality, divide by $v$, then let $\epsilon\downarrow0$. Any observable retaining this energy exactly inherits the bound by data processing.

A reweighting with density bounded by $e^{o(v)}$ cannot realize this refill law on the fine fields. To use the energy theorem for a transfer comparison one must integrate the missing fluctuations, allow enough energy back into the image, or exhibit a projection on which the separation disappears. The estimate concerns the full image even if no single face is forced flat. Conversely (13a) only cancels the **volume terms** in (1). Its error $o(N^4)$ is far larger than the constant needed in (3).

The later [root 2912, lines 290–343](../LEAN/aperanton/Aperanton/AnEventWithRoughPlacesIsRareAsSoonAsTheSameEventWithoutOneIs4D.lean#L290) at `31d9b6d6ab0d5a31a0199ed1740f25d7b911bb81` conditions and averages. It needs a probability cap $q$ in each resampled ball **at every exterior**, auxiliary events that do not read their corresponding balls and a clean-event cap $\phi$. With $n$ places it gives $\phi+nq(\phi+nq)$. This does not use the image law of (13d). One must still prove the conditional caps for the actual weights and events. Concentration of the energy of a full microscopic box does not itself supply those caps.

### 6.3 The actual separator and signed response [L, P]

Use III at `5a71b6337304359cf8847c13491aab4b11eaa033` through root 2913. Write $\mathcal B$ for probability affinity. With $P=P_X K$ and $Q=Q_X L$,
$$
 \mathcal B(P,Q)=\int\sqrt{dP_X\,dQ_X}\,\mathcal B(K_x,L_x),\qquad
 D_{\rm KL}(P\|Q)=D_{\rm KL}(P_X\|Q_X)+E_{P_X}D_{\rm KL}(K_x\|L_x).
 \tag{13f}
$$
Factor the densities against $P_X+Q_X$ and $K_x+L_x$ and integrate the product of square roots or sum of log ratios, allowing infinite entropy. For a score $F$ and test $G$,
$\operatorname{Cov}(F,G)=\operatorname{Cov}(E[F\mid X],E[G\mid X])+E\operatorname{Cov}(F,G\mid X)$.
Even a common conditional law need not give the same conditional expectation for two different insertions.

**Which links are read.** Use $L\ge6$, $S=2L$, $V=S^3$, $P=jL$, $j=1,2$. Write $(b,s)$ for the [current coupling and face function](../LEAN/aperanton/Aperanton/ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D.lean#L99), initially $(\beta,\chi)$. The [two cuts](../LEAN/aperanton/Aperanton/CutSlabHeatBathCrossover4D.lean#L2291) are temporal faces with bases $L-1$ and $a-1$ modulo $L$, $a=\lfloor L/2\rfloor$. Their couplings are $\tau b$ and $ub$, all others $b$. The [raw scores](../LEAN/aperanton/Aperanton/SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D.lean#L251) are $f=b\sum_{\rm cut}s$ and $g=b\sum_{\rm mid}s$. There is no factor $\tau$ in $f$ or $u$ in $g$. The [signed response](../LEAN/aperanton/Aperanton/SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D.lean#L379) is $2\operatorname{Cov}_1(f,g)-\operatorname{Cov}_2(f,g)$.

Use raw weights and probability Haar. For a spatial slice $X$ set $J_s(X)=\exp(b\sum_{\rm spatial}s)$ and for time links $h=(h_i)$ between $X,Y$ put
$$
 B_t(X,h,Y)=\exp\!\left(tb\sum_{e=(i,k)} s(X_e h_k Y_e^{-1} h_i^{-1})\right),\quad
 M_t=\sqrt{J_s(X)J_s(Y)} B_t,\qquad T_t=\int M_t\,dh .
$$
Here $e$ runs over positive spatial bonds. Inverting the square makes no difference by symmetry of the class function. Put $T=T_1$ and
$$
 R_\tau=T^{L-a-1}T_\tau T^{a-1},\qquad
 Z_j(\tau,u)=\operatorname{Tr}[(T_u R_\tau)^j],\qquad
 A_{\tau,u}=\log(Z_1^2/Z_2).
$$
Products of kernels mean composition. The [middle band](../LEAN/aperanton/Aperanton/SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D.lean#L156) consists of $j$ triples $(X_i,h_i,Y_i)$, each of $7V$ links, with spatial slices at $iL+a-1,iL+a$. Its density is
$$
 p_j=\frac1{Z_j}\prod_{i=0}^{j-1} M_u(X_i,h_i,Y_i)\,R_\tau(Y_i,X_{i+1}),\qquad X_j=X_0 .
 \tag{13g}
$$
Indeed the remaining bridges are conditionally independent. A bridge reads the $L-a-1$ ordinary steps leaving $Y_i$, the cut step and $a-1$ more steps. Its density is their product of $M$ factors **divided by** $R_\tau(Y_i,X_{i+1})$ on interior slices and time links. Half spatial weights recombine once at every slice. Thus
$$
 \operatorname{Cov}_j(f,g)
 =\operatorname{Cov}_{p_j}\!\left(\sum_i\partial_\tau\log R_\tau(Y_i,X_{i+1}),\,g\right).
$$
Centering the first argument subtracts $\partial_\tau\log Z_j$. We can also forget $h_i$. Its conditional density is $B_u/\int B_u\,dh$ independently on each strip given the endpoints. The scores then have zero conditional covariance and $g$ becomes $\sum_i\partial_u\log T_u(X_i,Y_i)$. This keeps every cross-sheet term. All derivatives are under compact integrals with smooth parameter dependence.

On **two labelled bands**, $p_2/(p_1\otimes p_1)$ is $e^{A_{\tau,u}}$ times
$$
 \frac{R_\tau(Y_0,X_1)R_\tau(Y_1,X_0)}
 {R_\tau(Y_0,X_0)R_\tau(Y_1,X_1)} .
$$
The mean of the fraction under the two short tori is $e^{-A_{\tau,u}}$. Its square root enters their affinity with the long torus. The bridges pair different ends. The exact affinity (9) instead swaps two endpoints of two short tori. Confusing the operations changes the normalizer.

**A smaller signed test.** Keep just the first triple and let $g_0=\partial_u\log M_u$ there. At $\tau=1$ put $R=T^{L-1}$. The two marginal densities are
$$
 \rho_{1,u}=M_u(X,h,Y)\frac{R(Y,X)}{Z_1(1,u)},\qquad
 \rho_{2,u}=M_u(X,h,Y)\frac{(R T_u R)(Y,X)}{Z_2(1,u)} .
$$
Since $T_0$ has rank one, $A_{1,0}=A_{0,u}=0$. By cyclic symmetry, differentiation and integration,
$$
 A_{1,1}
 =2\int_0^1(E_{\rho_{1,u}}g_0-E_{\rho_{2,u}}g_0)\,du
 =\int_0^1\!\!\int_0^1(2\operatorname{Cov}_1(f,g)-\operatorname{Cov}_2(f,g))\,d\tau\,du .
 \tag{13h}
$$
In particular the second marginal changes through its *other* strip. With no interpolated measures, removing all middle factors gives the equivalent scalar identity
$$
 e^{A_{1,1}}=\frac{E_{p_2(1,1)} e^{-g_0-g_1}}
 {(E_{p_1(1,1)}e^{-g_0})^2}.
$$
Here $Z_2(1,0)=Z_1(1,0)^2$ is essential. Averaging two independent single-strip removals would lose exactly the dependence under test.

For (4) the first integral without its 2 must be strictly below $31/400$ on the chosen sides. For $A\le1/80$ it must be at most $1/160$. Translation and cubic symmetry give $E g_0=3bV E s_{\rm one\ middle\ face}$, so at level zero the corresponding last budget for the integrated signed difference per face is $1/(480\beta V)$. Subtract (13h) at fine side $2L$ from (13h) at the next level on side $L$ to obtain the signed move with its four coefficients. No positive comparison of the two levels' probability laws is a hypothesis of 2908. The stronger [grouped return bound](../LEAN/aperanton/Aperanton/SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D.lean#L159) uses $\sqrt{(\sum_{\rm band}{\rm charge})(\sum_{\rm band}{\rm hit}(g,g))}$ in each law, with full conditional sweeps at one common horizon. Its first square is taken **after collecting** returns to the same link. Conditioning (13h) does not bound those squares.

### 6.4 Which separate costs survive on the band [P]

**Different couplings on one geometry.** Even on retaining only one entire middle strip, at level zero compare $x=u\beta$, $y=u'\beta'$ with $1\le x<y$. The two cut parameters can be arbitrary. Conditional on $X,Y$, $h$ is a nearest-neighbour spin field with the $B$ density above. Each time link has six incident terms, each translated trace linear in that link. An adjacent pair has exactly one shared term with an orthogonal quaternion map. The local proof of (11a) therefore holds in this conditional law. Use adjacent pairs in direction 1 starting at multiples of four in all three spatial directions, with $\lfloor S/4\rfloor$ choices on each cycle. No term meets two pairs and there are at least $V/343$ pairs. Consequently the log partition of the conditional has second derivative at least $c_b V/t^2$ in its effective parameter $t\ge1$, with $c_b=(8\cdot600^2\cdot17^2\cdot343)^{-1}$. For the strip laws $P_x,P_y$,
$$
 \mathcal B(P_x,P_y)\le e^{-c_b V(y-x)^2/(8y^2)},\qquad
 D_{\rm KL}(P_x\|P_y),\,D_{\rm KL}(P_y\|P_x)\ge c_b V(y-x)^2/(2y^2).
 \tag{13i}
$$
Apply (13f) **on the strip**, using the uniform conditional bounds at every pair of endpoints. Thus adjacent late couplings tested at a common scheduled side and $u=u'=1$ still cost at least order $8^m/m^2$ in entropy. If $u=0$ the time links are Haar. For the two periods in (13h) at the **same** $u,\beta$, the conditional contribution of these time links is identically zero. Their cost in (13i) cannot be assigned to that signed response.

**The first move at one common coupling.** Let the coarse geometry be $P\times S^3$ as above and double every length on the fine torus. Let $B$ be the [straight two-link product](../LEAN/aperanton/Aperanton/CovariantSoftBlockStep4D.lean#L141) at doubled sites. Compare the following two **normalized** laws on coarse links at $\tau=u=1$.

* $\mu$ is $B$ applied to the original Wilson draw on the fine torus at $\beta$.
* $\nu$ is $B$ applied after tilting that draw by $e^{U}$, where the [move score](../LEAN/aperanton/Aperanton/QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D.lean#L203) is $U=\beta(4\sum_{\rm planes}\chi-\sum_{\rm all}\chi)$. Exactly the four small faces tiling each coarse face remain at $4\beta$.

By the [arbitrary-test identity](../LEAN/aperanton/Aperanton/FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D.lean#L894) with $w=e^{4\beta\chi}$, $\nu$ has Haar density proportional to $\prod_p w^{*4}(U_p)$, the [first level](../LEAN/aperanton/Aperanton/FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D.lean#L963) with setting **one**. This identity integrates the patch interiors at fixed wires. It applies to the moved endpoint. At intermediate tilt $t$, let $E_0$ mean expectation before moving. The projected density relative to $\mu$ at $z$ and the conditional likelihood ratio on its fiber are respectively
$$
 \frac{E_0(e^{tU}\mid B=z)}{E_0 e^{tU}},\qquad
 \frac{e^{tU}}{E_0(e^{tU}\mid B=z)} .
$$
The reference conditional is given by the original Wilson weight divided by its integral on the fiber. For fiber Haar one takes the first link on each wire Haar, the second determined by the product and all unused links Haar, independently before weighting. The score after projection is $E_t(U\mid B)-E_t U$. If a different source is inserted before projection, its expectation and any conditional covariance must also be transported. In particular a bare ordinary Wilson plaquette function of $B$ cannot replace a fine insertion.

**Theorem.** Let $\beta\to\infty$, $L/\beta\to\infty$. On one spatial slice of the coarse band take the sum $F$ of $D_p=2-\chi_p$ over the $k=S^3$ plaquettes of orientation 12. Eventually, at either period,
$$
 \mu\{\beta F\le k\}\le e^{-k/100},\qquad
 \nu\{\beta F\ge k\}\le e^{-k/100}.
 \tag{13j}
$$
In fact this holds for any deterministic selection of $k$ distinct plaquettes of that orientation, even just one row. Thus at the actual sides the affinity on a single spatial slice is at most $2e^{-S^3/200}$, total variation at least $1-2e^{-S^3/100}$, and either entropy at least $(1-e^{-S^3/100})S^3/100-\log2$, by the two-set test. No inaccessible fine energy is being measured.

**Proof of the bulk exponential moments.** First mark every plaquette of orientation 12 on the coarse grid, $K=PS^3$ marks in all, and write $F_*$ for the resulting sum. We prove at $h=1/16$
$$
 K^{-1}\log E_\mu e^{-h\beta F_*}\le -\tfrac{48}{35}h+o(1),\qquad
 K^{-1}\log E_\nu e^{h\beta F_*}\le \tfrac45 h+o(1).
 \tag{13k}
$$
Use the growing open blocks of §6.1, of even vertex side $d=2\lceil(\log\beta)^2\rceil$ aligned with the even grid on the fine lattice. Use a separate tiling on the coarse lattice. Work in deficit weights, since the scalar per face cancels in each moment.

On the fine lattice the marked observable is the $2\times2$ loop deficit. For a wholly internal mark let $a$ indicate the four oriented faces it encloses. Its quadratic term per color is $(a\cdot d_1 y)^2$, where $d_1$ is the full linear curl. The Gaussian curl covariance after scaling by $\sqrt\beta$ is $\Pi/2$ for the orthogonal projection onto $\operatorname{im}d_1$. Indeed subtracting a site gradient kills the tree links without changing a curl. Tree gauge is injective on the remaining coordinates by the path estimate of §6.1. The change to curl coordinates therefore has constant Jacobian onto this image.

Write $b_0=d_1^* a$ for the oriented perimeter. Then $\|b_0\|^2=8$ and $\|d_1 b_0\|^2\le56$. Each of eight edges enters at most six faces, and the only pairs in a common face are the four corner pairs, each giving two more. Hence
$$
 \|\Pi a\|^2\ge \frac{\langle a,d_1 b_0\rangle^2}{\|d_1 b_0\|^2}\ge\frac{64}{56}=\frac87 .
$$
The fine Gaussian mean per mark is at least $12/7$ for the three colors. The marks have disjoint face supports with $\|a\|^2=4$. The operator $D=\sum_a|\Pi a\rangle\langle\Pi a|$ on the image satisfies $0\le D\le4I$. The moment of the block contributes $-\frac32\operatorname{Tr}\log(I+hD)$ to its Gaussian log ratio. Use $\log(1+hx)\ge hx/(1+4h)$ on this spectrum. The loss of marks along block boundaries is $o(K)$.

On the coarse lattice represent each convolution by three auxiliary Haar variables $q_1,q_2,q_3$ and $q_4=(q_1 q_2 q_3)^{-1}U_p$. Its energy is $4\sum_i |1-q_i|^2\ge D_p$ by the product triangle inequality. In tree gauge conjugate the auxiliaries at the base site. Their ordinary quadratic contribution is
$$
 4\left(\sum_{i=1}^3|z_i|^2+\big|(d_1 y)_p-\sum_{i=1}^3 z_i\big|^2\right).
$$
Completing the square at $z_i=(d_1 y)_p/4$ leaves exactly $|(d_1 y)_p|^2$ in the marginal, and the same auxiliary determinant in both integrals. The positive tilt subtracts $h|(d_1 y)_p|^2$ at a mark. Now $D$ is the compression of the diagonal marking projection, so $0\le D\le I$. Its trace per block is $n_d/6$ by coordinate permutation symmetry of the open curl image and rank $n_d$. In particular the coarse Gaussian mean per mark tends to $3/4$. Use $-\log(1-hx)\le hx/(1-h)$, giving $(3/4)/(1-h)=4/5$ in (13k).

For clarity, the block approximation is a bound on the actual integrals. For the numerator drop each crossing fine face and each crossing fine mark, or the entire nonnegative augmented coarse face including its tilt. Only the denominators need gluing. On coarse crossing faces restrict each of the three extra Haar variables to distance $1/\sqrt\beta$ from one, an extra $O(\log\beta)$ per crossing. The block quadratic forms stay uniformly comparable to the unmarked forms. On the fine side the sum of the marked deficits is at most four times the elementary energy by the same product inequality, with conjugations on transported faces. On the coarse side the tilted energy is at least $1-h$ times the unmarked one, controlling both the coarse tree variables and each auxiliary. Thus on the region of unmarked energy at most $\beta^{-3/4}$, the same $O(d\beta^{-3/8})$ chart and $O(\beta d^4(d\beta^{-3/8})^3)$ remainder as in (13b) work for all the products of bounded length. Off that region the upper bound is $e^{-(1-h)\beta^{1/4}}$. For the denominator the glued lower bound of §6.1 applies also to the augmented Gaussian since the link marginal is unchanged and the full Gaussian energy has expectation $O(d^4/\beta)$. All new dimensions are $O(d^4)$, with quadratic eigenvalues between inverse polynomials and polynomials in $d$ by completion of squares. The two interface costs are $o(K)$, including the fixed factor 16 between volumes. This proves (13k).

**Reduction to the observed marks.** For a perpendicular direction with $n$ coarse slices let $U_0$ be its ordinary raw transfer, two steps on the fine lattice and one on the coarse. It is positive semidefinite. For the convolution this follows by taking the fourth convolution power of a symmetric central function, then using the gauge projection and half spatial weights as in §3. For a pattern of marked source multipliers $M_i$ on the slices, Schatten Hölder applied to the cyclic product of $U_0^{1/2} M_i U_0^{1/2}$ bounds its log moment by the average of the log moments of the $n$ patterns obtained by repeating just slice $i$. The common denominator is $\operatorname{Tr} U_0^n$. In particular a single marked slice costs at most $1/n$ of its fully repeated log moment.

In a parallel direction use the slab kernel with the marks starting on its first wall, one coarse step or two fine steps. Reflection interchanges the walls, reverses the marked rectangles up to cyclic order and inversion, and preserves the unmarked measure and half weights. Thus the kernel is self-adjoint, and $n=S$ is even. Its Schatten $n$-norm to the power $n$ is the trace of its $n$th power, without a positivity assumption on that marked kernel. All kernels are bounded on compact slices and Hilbert–Schmidt. Hölder gives the same averaging. Repeat along all four axes. Each final pattern is all marked or empty, with marked fraction $k/K$. The log moment is at most $k/K$ times the corresponding one in (13k). Exponential Markov at the threshold one per mark gives rates $13/560+o(1)$ and $1/80+o(1)$. Both exceed $1/100$ eventually. This proves (13j).

The result also holds with the two settings $\beta,\beta'$ in the fine and moved constructions if $\beta'/\beta\to1$, by replacing $h$ in the second moment calculation by $h\beta/\beta'$. This includes adjacent late rungs. For the full slice the separation persists for interior seam parameters sufficiently close to 1. Changing the two seam weights changes each normalized log density by at most a constant times $\beta S^3(|1-\tau|+|1-u|)$, also before the straight projection on the doubled geometry. Use $|\log w^{*4}|\le32\beta$. A sufficiently small fixed multiple of $1/\beta$ for the sum of deviations keeps a positive exponential rate. This last extension uses the seam tilt **of each level**. The fine strip and the lifted coarse strip have different thickness.

**Scope.** This disproves even a fixed positive overlap for that separate comparison of the two laws. It does not disprove small $A$ or the signed comparison of §5.3. For instance the statistic in (13j) has the same separation direction for *both* periods. To apply a projection $C$ to the replica test (9) one owes exactly
$$
 1-e^{-A}=1-\mathcal B(Cp,Cq)
 +\int\sqrt{d(Cp)\,d(Cq)}\,(1-\mathcal B(p_z,q_z)).
 \tag{13l}
$$
Here $p_z,q_z$ are the posterior endpoint laws after observing $z$, including their different normalizers. For a common stochastic observation append it to each original law before applying (13f). A matched projected marginal cannot remove the last term.

### 6.5 A refill with uniformly accurate seam likelihoods [P from L]

**Theorem.** Consider any level $k\ge0$ of the hierarchy in §5.3 at starting coupling $\beta\ge1$, either period, all $\tau,u\in[0,1]$. Use a nonwrapping $R=8r$ box with a spare layer, $r$ dyadic and $\beta\le C_0\log R$. This includes the scheduled physical scale for a suitable fixed $C_0$. An observation may keep the exterior, boundary and **all links of both seams**, including their spatial walls, or any fixed number of such strips of bounded thickness. It may include all fine links used to compute the coarse seam observations of a fixed number of blocking steps. For large $R$ there is a common randomized choice of 2911 refill, with one enlarged finite constant, such that the output and input laws on those links satisfy
$$
 1-\epsilon_R\le \frac{dP^{\rm out}_{\rm obs}}{dP^{\rm in}_{\rm obs}}
 \le1+\epsilon_R,\qquad \epsilon_R=\exp(-c R^{7/2}).
 \tag{13m}
$$
The choice does not use a cold estimate, the seam partition functions or the input conditional distribution of the observed links. The constants may depend on $C_0$ and strip geometry. For (13d) alone one can use $\exp(-cR^4)$ for $\beta=o(R)$. These are existence statements for the conclusions of 2911. The theorem in Lean does not prescribe this kernel.

**Uniform conditional control.** Let $V_k=b s$ be the face log weight before the seam multipliers. We claim
$$
 V_0=\beta\chi,\quad V_{k+1}=\log[(e^{4V_k})^{*4}],\qquad
 (V_k\circ\gamma)''\ge-2\beta
 \tag{13n}
$$
on every unit-speed great circle of the quaternion sphere. The first case follows from $\chi=2\operatorname{Re}$. At $g(t)=e^{tA}g$ use the Haar prefix variables $p_0=1,p_4=g,p_1,p_2,p_3$ in the convolution and substitute $p_i(t)=e^{itA/4}p_i$ where $i$ is the integer index. Then $p_{i-1}(t)^{-1}p_i(t)=p_{i-1}^{-1}e^{tA/4}p_i$ has speed $1/4$. The exponent $4\sum_i V_k$ has second derivative at least $-2\beta$. Differentiating the log integral adds a nonnegative variance. Smoothness follows by induction on compact integrals. This proves (13n), and integration from a maximum gives $\operatorname{osc} V_k\le\pi^2\beta$. In fact the maximum is at one by convolution and Cauchy–Schwarz. Hence
$0\le V_k(1)-V_k(g)\le\beta\,{\rm dist}(1,g)^2$ for every level.

The log of a one-link conditional has second derivative at least $-12\beta$ along every unit geodesic, since there are six incident faces and the two seam factors lie in $[0,1]$. Integrating a ball of radius $(1+\beta)^{-1/2}$ at its maximum bounds its Haar density by $C(1+\beta)^{3/2}$. This is uniform over all other links. For any marked incident face the probability that its defect exceeds a small fixed $\delta>0$ is at least $c_\delta e^{-150\beta\delta^2}$. Indeed intersect the chord ball of radius $4\delta$ at the mode with the complement of the good chord ball of radius $\delta$. Its Haar measure is at least $c_\delta>0$, its geodesic radius at most $5\delta$ for small $\delta$, and the density at the mode is at least one.

**A large reserve of shell energy.** Write $I$ for the retained inner links, $n=|I|=O(R^3)$, and $J$ for the other retained links, including the exterior. Choose a subcube of side at least $cR$ in the shell avoiding all the specified layers. For example place it in a spatial outer quarter and use a longest available time interval. In it mark $\ge c'R^4$ faces with one selected link each at spacing four. No face contains two selected links. Conditional on the other links their Wilson-type densities factor, even given arbitrary $I,J$. If $D=E_R-E_r<C_1R^3$ then at least half these faces have defect at most $C_2/\sqrt R$. Each has conditional probability at most $C_3((1+\beta)/R)^{3/2}$ by the density bound. Sum over subsets to bound the probability by $\exp(-cR^4\log(R/(1+\beta)))$ when $\beta=o(R)$. With $\beta\le C_0\log R$, choose $\delta$ so small that $150C_0\delta^2<1/2$. The probability that the shell maximum is below $\delta$ is at most $\exp(-c_\delta'R^{4-150C_0\delta^2})$. Let $B$ be the union of these failures, omitting the second for energy only. Thus $P(B\mid I,J)\le\eta$ uniformly, with $\sqrt\eta$ small enough to absorb $\exp(O(R^3(\beta+\log R)))$ at the claimed rates.

**The kernel.** Off $B$ leave $I,J$ fixed and make all other inner links one. Only $O(R^3)$ faces can now be nonflat. Choose $C_1$ above four times the corresponding counting constant, so $E_R^{\rm out}\le D$ regardless of the values on $I$. Every defect is at most two and the shell maximum is at least $\delta$. On $B$ use a 2911 witness. A measurable choice is possible on the finite box. The graph is compact with nonempty fibers by the two continuous inequalities, using the shell maximum as the parameter. For instance successively intersect the witness fiber with the first closed ball meeting it from a finite cover of radii $2^{-j}$, retaining all previous intersections. The tests at each finite history project compact sets, and the nested intersections give a measurable limit.

To control densities on $B$ jitter every output link of $I$ independently by uniform Haar on its chord ball of radius
$\rho=R^{-4}\min(1,D)$ for $D>0$. The event $D=0$ is null and one may use the unchanged witness there. At most $6n$ faces are affected, defect changes by at most $4\rho$ and energy changes by at most $96n\rho$. This is absorbed by increasing the constant in (13d). Also $\rho\le C\sqrt{D/v}$, bounded by a constant times the shell maximum, so the simultaneous second clause holds.

**Pointwise payment for the exceptional draws.** Given $J$, the original $I$ density $q_J$ against product Haar is at least $\exp(-6\pi^2\beta n)$, by first conditioning on everything else and using (13n). The good output contributes between $(1-\eta)q_J$ and $q_J$. The bad output density $a_J$ is bounded by
$$
 a_J\le (6R^{12})^n\,\sqrt\eta\,
 \big[E(\max(1,D^{-6n})\mid J)\big]^{1/2}.
$$
Take $6n$ of the separated shell faces. Their deficits have sum at most $D$, so $D^{-6n}\le\prod D_p^{-1}$ by arithmetic and geometric means. The Haar integral of one inverse squared chord is finite in dimension three. Conditioning on the unselected links, the moment is therefore at most $1+(C(1+\beta)^{3/2})^{6n}$ including the 1. The case $n=0$ needs no jitter. Dividing by the lower bound for $q_J$ proves (13m), including the lower likelihood bound. A common further randomized observation preserves the bounds by averaging. In particular both KL directions, all positive moment ratios and all signed bounded tests are controlled. This is stronger than total variation alone for seam removal.

If dependence on the exact target law is allowed, even **equality** of the observed laws is possible. Given $J$ let $\eta_J=P(B\mid J)$. On good draws replace $I$ with a fresh sample from $(q_J-a_J)/(1-\eta_J)$, which is nonnegative, integrates to one and still meets both bounds. This identity consumes the desired marginal. The preceding common kernel avoids that circular use.

**What this proves about the signed test.** Applying (13m) to both seam scores changes each covariance by at most $3\epsilon_R\|f\|_\infty\|g\|_\infty$ after any fixed constant subtractions. By (13n) one can take each norm at most $3j\pi^2\beta V$. Even at $R\asymp L\asymp2^m$ the error is $o(1)$ after integration and the four signed coefficients. The same holds for the log ratio of removal moments by (13m). But the copied variables retain their original correlations. Replacing the other links by identity does **not** give the product Haar distribution or an independently normalized local Gibbs model on the observed links. It leaves the unknown signed value in (13h) intact.

One can make a different admissible selection with the opposite projected behavior. When the box contains a retained face in its strict interior, replace **all** inner links by one on good draws, dropping the copy of $I$. That face is flat with probability tending to one, while the unmodified projected law gives it probability zero. The same argument works for a contained straight coarse square. Thus the conclusions of 2911 alone determine neither projected closeness nor projected separation. By contrast [2913, `RefillsCells`](../LEAN/aperanton/Aperanton/AFieldOfSU2IsCutOffRoundABoxAtTheSizeOfItsPlaquettesThere4D.lean#L199) keeps every grid edge exactly. On a compatible grid its edge products survive that construction identically. Its [cutoff](../LEAN/aperanton/Aperanton/AFieldOfSU2IsCutOffRoundABoxAtTheSizeOfItsPlaquettesThere4D.lean#L1158) also keeps inner box links exactly. Neither fact adds (13d) to the respective map.

### 6.6 The soft kernel, its posterior and a single choice preserving the coarse field [P]

There is another coarse operation in the source. For the [192 paths](../LEAN/aperanton/Aperanton/CovariantStapledBlockGauge4D.lean#L338) let $m_e(U)$ be the quaternion mean of the paths for edge $e$. Eight transverse offsets, each with the 24 orders of axes, travel out, cross by two longitudinal links and return in reverse. The exact [normalized observation](../LEAN/aperanton/Aperanton/CovariantStapledBlockGauge4D.lean#L390) at sharpness $a\ge0$ for $s=\chi$ is
$$
 K_a(U,z)=\prod_e\frac{\exp(2a\,m_e(U)\cdot z_e)}{Q_{\rm raw}(a|m_e(U)|)},\qquad
 Q_{\rm raw}(t)=\int e^{t\chi(q)}\,dq=e^{2t}Q(t).
 \tag{13o}
$$
For a positive fine weight $W$ the [pushed weight](../LEAN/aperanton/Aperanton/UVMultiscalePolymerDescent4D.lean#L142) is $W_a(z)=\int W(U)K_a(U,z)dU$. It has total mass $\int W$. The posterior given $z$ has density $WK_a/W_a(z)$. For [`chanceOn`](../LEAN/aperanton/Aperanton/AnEventWithRoughPlacesIsRareAsSoonAsTheSameEventWithoutOneIs4D.lean#L168) additionally freeze the complement $y$ of the specified set of links $D_0$. The [denominator](../LEAN/aperanton/Aperanton/RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D.lean#L141) is now $\int W(u,y)K_a((u,y),z)\,du$ over exactly $D_0$. The one-link normalizers in (13o) vary with $u$. They cannot be pulled out. For a change $W\mapsto e^F W$ with kernel fixed, the output likelihood ratio is $E[e^F\mid z]/E e^F$ and the posterior likelihood ratio is $e^F/E[e^F\mid z]$. At $a=0$ the observation has lost all information about $U$.

**A uniform posterior version of (13m).** For this one step, $a\le C_a\beta$ and every fixed $z$, (13m) holds also in the posterior with the entire box free and arbitrary exterior, for the hierarchy weights of §6.5. Here take $\beta\le C_0\log R$. To prove this, any one link enters only a bounded number of factors, by the finite path support. The log of each numerator has first and second derivatives bounded by $C a$ along unit geodesics. The first derivative of the log normalizer is the average derivative, and the second adds a variance bounded by $C a^2$. Thus a one-link density is bounded by $C(1+\beta)^3$ by integration at a mode on scale $(1+\beta)^{-1}$. At the posterior mode the derivative of the original log density cancels the kernel log derivative, so its magnitude there is at most $Ca$. The downward variation of the posterior log density from the mode within $5\delta$ is at most $150\beta\delta^2+C a\delta$ by (13n) and the first derivative bound for the kernel. Its global oscillation is $O(\beta+a)$. Use a larger fixed spacing of the selected shell links so no kernel factor sees two. The probability for one small defect is now bounded by $C(1+\beta)^3 R^{-3/2}$, still tending to zero. Choose $\delta$ smaller to make the shell maximum failure at most $\exp(-cR^{7/2+\xi})$ with some $\xi>0$. The inverse moment gains only another $O(n\log(1+\beta))$ in its logarithm. These substitutions prove the same likelihood estimate. This statement keeps the posterior fixed while refilling. It does not estimate the effect of changing $z$ across a clean region.

**A simultaneous projection theorem.** On a compatible doubled torus at level zero, fix the straight map $B$, *all* the means $m_e$ and any fixed number of seam strips. For an ordinary Wilson draw, even with the two seam tilts of §6.3, there exists a selection in 2911 which preserves all these values pointwise except on an event of probability at most $\exp(-c R^{7/2})$ at the scheduled scale. For just (13d) the exception is at most $\exp(-c v)$ under $\beta\to\infty$, $R/\beta\to\infty$. The selection works before sampling (13o), and thus gives the same variation bounds for every sharpness and for further common kernels. This theorem uses a different construction from (13m). Here the entire set of straight wires has positive density.

**Proof.** Fix a direction $\mu$. For each candidate coarse edge with doubled base in the interior, consider the eight **second** longitudinal links, whose $\mu$-coordinate at the tail is odd. Each is used in only this one mean. Transverse paths start at all-even sites and traverse each chosen axis once at most, so a transverse $\mu$-edge always has even $\mu$-tail, also when read backwards. Freeze the wire of offset zero so every straight product is unchanged. Allow the other seven links to vary. Choose one parity of the sum of the three transverse coarse coordinates in an integer lift of the box, trimming at the box boundary and omitting bounded neighbourhoods of the prescribed strips and tilts. This leaves $(1+o(1))v/32$ groups. A face meets at most one group, since transverse neighbouring groups have opposite parity and longitudinally consecutive groups use different $\mu$-layers. Conditional on the other links the groups are independent.

For a group use the patch with longitudinal coordinates $0,1,2$ and each transverse coordinate $-1,0,1,2$ from the doubled base. Call the exterior good if there is a gauge putting all needed unselected links within $C/\sqrt\beta$ of one. The links needed are those on the paths and the incident plaquettes, all unselected ones among them held fixed by the common conditioning. The test depends only on those links and is measurable by compactness. If the whole original patch has scaled energy at most $D_*$, a tree gauge as in §6.1 serves with $C=C(D_*)$. Patches overlap a bounded number of times. Thus at least $v/40$ groups are good off an event of probability $e^{-c v}$, by taking $D_*$ large after bounding $\beta E_R\le6v$ by (13c). Also $\beta E_r\le6w$ except at such a cost. These estimates hold with the two seam tilts since only $O(R^3)$ faces meeting the box change weight, with log cost $O(\beta R^3)=o(v)$, uniformly conditional on the exterior.

We show uniformly in each good exterior that with conditional probability at least $2/5$ one can save $2/5$ in scaled energy while keeping the mean exactly. Work in the good gauge, put $\epsilon=\beta^{-1/2}$ and write the contribution from variable link $U_i$ to eight times the mean as $M_i U_i$. The real linear map $M_i$ is the average of 24 orthogonal left and right quaternion multiplications near the identity. Its left polar decomposition $M_i=S_i Q_i$ satisfies
$$
 Q_i=I+O(\epsilon),\qquad S_i=I+O(\epsilon^2).
$$
Indeed $I-M_i M_i^*$ is the average of the squared deviations $(O-M_i)(O-M_i)^*$ of the orthogonal summands. Set $Q_i U_i=v_i=(\sqrt{1-\epsilon^2|x_i|^2},\epsilon x_i)$. Equality of the mean is exactly preservation of $\sum S_i(v_i-1)$. Read its imaginary coordinates divided by $\epsilon$ and real coordinate multiplied by $-2/\epsilon^2$. On each fixed compact set the resulting map is
$$
 \Phi_\epsilon(x)=\left(\sum x_i,\sum |x_i|^2\right)+O_{C^1}(\epsilon).
$$

The scaled conditional energy of the incident faces on these compacts has the form
$$
 x^\top Hx-2d\cdot x+c+O(\epsilon),\qquad
 H=(6I-\operatorname{Adj}(Q_3))_{\widehat0,\widehat0}\otimes I_3 ,
$$
where $Q_3$ is the binary cube graph, the subscript deletes the offset zero row and column, and $d,c$ are uniformly bounded for fixed $C$. Each variable is in six faces, and for adjacent variable links the linear curl has opposite signs. Polar rotations and exterior shifts contribute to the linear and constant terms. The conditional law in this chart is uniformly close in variation to the corresponding Gaussian as $\beta\to\infty$, counting the complement of the chart as an error. To see tightness, each variable has an incident outward face with only that variable free, giving a separate deficit at least $\tfrac12|1-U_i|^2-O(\epsilon^2)$. A product ball of radius $\epsilon$ gives an integral lower bound $c_C\epsilon^{21}$. Outside a fixed small chart the integral is exponentially small. Inside, after scaling, the Haar densities divided by $\epsilon^{21}$ are bounded there and the tails dominated by $C' e^{-c'|x|^2}$. On compact sets the Taylor errors tend uniformly to zero. This proves the variation assertion without any uniformity claim in unbounded $C$.

The full cube matrix has eigenvalues $3,5,7,9$ by the binary characters, with multiplicities $1,3,3,1$ per color. At eigenvalues 5 and 7 take vectors vanishing at offset zero and then delete that coordinate. They remain eigenvectors of $H$, have coordinate sum zero and span at least six dimensions each after the colors. In each space take five orthogonal directions perpendicular to $d$. Move the entire squared length of the five 7-components into the 5-space, preserving its previous squared length plus the transferred amount. All other orthogonal components stay fixed. The vector sum and total squared norm stay fixed, the linear term stays fixed and the gain is twice the old squared length in the five 7-directions. Under the Gaussian the latter length squared is $\chi^2_5/14$. In particular gain at least $1/2$ has probability greater than $.47$, since already $\Pr(\chi^2_4\ge7/2)=e^{-7/4}(1+7/4)>.47$. The centered radius is then at least $1/2$. Restrict to a sufficiently large compact ball losing less than $.03$ in probability.

At the candidate after the move, allow a common vector translation and a scalar dilation of the centered part. For $\Phi_0$ the derivative in these four parameters has diagonal blocks $7I_3$ and twice the squared centered radius, with zero upper right block. Its inverse is uniformly bounded here. The $C^1$ estimate and the inverse function theorem give a correction of size $O(\epsilon)$ solving $\Phi_\epsilon(x')=\Phi_\epsilon(x)$ exactly. Equivalently, use the inverse of this derivative for the fixed-point iteration on a ball of radius a large constant times $\epsilon$, where the derivative of the iteration has norm below $1/2$. The gain remains at least $2/5$ eventually, and the probability after the Gaussian approximation is at least $2/5$. This proves the conditional assertion. The argument with local gauges is legitimate because all the paths have the same two endpoints and equal means transform to equal means.

Conditional independence and the binomial lower tail give at least $v/125$ successful groups except at cost $e^{-cv}$, since $(2/5)/40=1/100>1/125$. Use the closed constraint of saving $2/5$ on the compact mean fiber and the measurable selection argument of §6.5, leaving the other groups alone. The scaled saving $2v/625$ exceeds $6w$ eventually since $w/v\to1/4096$. Hence $E_R^{\rm out}\le D$. This proves the energy-only assertion. On the scheduled scale impose the shell maximum test of §6.5 and use the unmodified 2911 witness on failures. This proves the theorem.

**A limit on pathwise preservation.** The stronger exceptional rate $e^{-cv}$ for the energy alone cannot be required for exact preservation of all means with the maximum-defect clause for a fixed constant $C\ge1$. The glued lower-bound domain in §6.1 has probability at least $e^{-o(v)}$ and every contained defect $o(1)$, leaving every link with both ends in the box free, including the boundary links. Thus the shell maximum can be below $1/(24C)$ at this price. On a fixed deep inner path support prescribe four of the eight second links near $-1$ and the rest of the support near $+1$. Given everything else this costs at most $O(1+\beta)$ in minus log probability by the bounded number of incident terms. It leaves the shell unchanged and makes the norm of this mean at most $1/2$. But all output defects must be at most $1/24$. Commuting the two longitudinal steps past at most three transverse steps compares every path with the straight path within $6/24$. The output mean has norm at least $3/4$. Thus on inputs of probability at least $e^{-o(v)}$ no such exact copy can exist. This argument concerns coupling a given input to its output, not a lower bound for total variation between the projected marginal laws.

### 6.7 The depth threshold for an all-side terminal estimate [P, L]

[Root 2819](../LEAN/aperanton/Aperanton/ColdBoundaryOfTheWilsonHierarchyFromBothTransverseDirectionsOfSU24D.lean#L566) gives $|A_k(L)|\le21/2048$ at every positive side from level $\lceil8\beta+8\log(512\beta)\rceil+4$ onward for large $\beta$. On (3) or (4), the available depth in a chain with $2^k L\le C2^m$ is at most
$$
 m+O(1)=(6\pi^2/(11\log2)+o(1))\beta,\qquad 6\pi^2/(11\log2)=7.76663\ldots .
$$
The difference is genuine for a terminal estimate **on all sides**.

**Theorem.** For each $\zeta\in(0,8)$ there are constants $c_\zeta,C_\zeta>0$ such that for all large $\beta$, all integers $0\le k\le(8-\zeta)\beta$, and every angle $r\in[0,\pi]$, the actual face cost $W_k(r)=V_k(1)-V_k(g)$ with $\operatorname{Re}g=\cos r$ satisfies
$$
 c_\zeta\beta r^2\le W_k(r)\le\beta r^2 .
 \tag{13p}
$$
Moreover for every integer $L\ge1$,
$$
 \left| A_k(L)-\tfrac32\log\beta-\log\log\beta\right|\le C_\zeta L^4 .
 \tag{13q}
$$
In particular the first level at which **every** positive side is at most $1/80$ has ratio to $\beta$ tending to 8. The same holds for the first level after which this remains true. In either case the upper bound is 2819 and the lower bound follows already at $L=2$. This concerns the actual convolution hierarchy. We do not identify its flow with the ordinary Wilson pushforward.

**Proof of (13p).** Normalize $f_k=e^{-W_k}$, so $f_k(1)=1$ in group notation. The recursion is fourfold Haar convolution of the pointwise fourth power followed by normalization at one. The upper estimate follows from (13n). The profiles $f_k$ are radial nonincreasing in $r$. Indeed convolution is the overlap integral of radial weights about two centers on the sphere. For a nearer and a farther position of the second center, reflect across their bisecting great sphere. The first center lies on the nearer side. Pairing reflected points, the change toward the nearer center integrates a product of two nonnegative differences. This proves preservation of monotonicity.

Let $j(r)=\sin r/r$, $j(0)=1$. Use Euclidean radial functions on $\mathbb R^3$ near zero and put $G_k(x)=j(|x|) f_k(|x|)$. We propagate
$$
 \nabla^2(-\log G_k)\ge 2 b_k I\qquad (|x|\le\delta)
 \tag{13r}
$$
for a small **fixed** $\delta>0$. Choose $b_0=(1-e)\beta$ and $b_k=b_0-(1+e)k/8$ with $e>0$ small enough that $b_k\ge b_*\beta$ for some $b_*>0$ over the stated range. Take $4\delta<\pi$, $\cos\delta\ge1-e$ and
$0\le\nabla^2(-\log j)\le (1+e/2)I/3$.
These choices are possible by the Taylor series at zero. The initial bound follows from $W_0=2\beta(1-\cos r)$, whose radial and transverse Hessian eigenvalues are $2\beta\cos r$ and $2\beta\sin r/r$.

For profiles $p,q$ supported in balls with sum of radii below $\pi$, multiplying their group convolution by $j$ gives the Euclidean convolution of $jp$ and $jq$ times $1/(2\pi^2)$, within the principal ball and zero beyond the sum of supports. Indeed spherical integration at angle $r$ gives
$$
 \frac{1}{\pi\sin r}\int_0^\pi p(s)\sin s
 \int_{|s-r|}^{\min(s+r,\,2\pi-s-r)}q(t)\sin t\,dt\,ds .
$$
This follows by integrating the uniform cosine between two imaginary directions. On the supports the upper restriction $2\pi-s-r$ removes nothing, since $s+t<\pi$. Euclidean spherical integration gives the same double integral with prefactor $2\pi/r$ for $jp*jq$. Limits give the value at zero. Apply successively to four small factors.

Cut each input $f_k^4$ by a smooth radial log-concave factor $\psi$ equal to one through $r_0=(1-\eta)\delta$ and vanishing at and beyond $\delta$. For example at $0<t=(r-r_0)/(\delta-r_0)<1$ take $\psi=\exp(-e^{-2/t}/(1-t))$. Its negative log is increasing and convex by differentiation. The transformed input is
$$
 j\psi f_k^4=\psi G_k^4 j^{-3}.
$$
Its negative log Hessian on the open ball is at least $(8b_k-1-e/2)I$. The fourfold Euclidean convolution has negative log Hessian at least $(8b_k-1-e/2)I/4$. Indeed for curvature $a$ factor $e^{-a|x|^2/2}$ out of each input, put $x_i=x/4+y_i$ with $\sum y_i=0$ and take out $e^{-a|x|^2/8}$. The remaining integrand is jointly log-concave. For completeness, integration preserves log-concavity one real coordinate at a time. Normalize the two endpoint sections in that coordinate to unit mass and join corresponding quantiles at fraction $t$. If their original densities there are $p,q$ and masses $P,Q$, the interpolated coordinate has derivative $(1-t)P/p+tQ/q$ in the quantile parameter. Multiplying by the lower bound $p^{1-t}q^t$ for the intermediate density and using weighted arithmetic-geometric means gives at least $P^{1-t}Q^t$. Integrate over quantiles. Zero sections are immediate and endpoints follow by limits. This proves the marginal assertion used here.

**Removing the cutoff with derivatives.** Let $H$ be the unnormalized group convolution and $H_c$ its cut version. From (13r), $W_k''\ge2(b_k-1)$ within $\delta$, whereas $W_k''\le2\beta$ by (13n). By convexity after subtracting $(b_k-1)r^2$, and $W_k'(r)\le2\beta r$,
$$
 W_k(r_0)-4W_k(\delta/4)
 \ge [\tfrac34(b_k-1)-2\eta\beta]\delta^2\ge c\beta .
$$
Choose $\eta<b_*/8$. At any radius $r\le\delta$ the convolution with cutoff is at least
$c'\beta^{-9}\exp(-16 W_k(r/4))$. In the three Haar prefix integrals restrict each prefix to radius $1/\beta$ about the matching point on the evenly divided shortest arc. Each step moves at most $2/\beta$ from its intended value. The first derivatives of the profile are $O(\beta)$ in log scale by radial integration from zero.

Telescope $H-H_c$ into four convolutions each with a tail factor $(1-\psi) f_k^4$. It has sup norm at most $\exp(-4W_k(r_0))$ by monotonicity. For derivatives through order two place each derivative on a **different nontail factor**. Commute central factors to put the tail inside, then use a left translation at one end and a right translation at the other. Mixed left and right derivatives control all second derivatives in a fixed small coordinate ball since both frames are smooth bases. Each differentiated factor is bounded by $C(1+\beta)$. The same placement on $H$ gives $|\nabla H|+|\nabla^2 H|\le C(1+\beta)^2H$ by differentiating two separate copies of the positive uncut weight. Thus by the quotient rule $(H-H_c)/H$ and its derivatives through order two are $O(e^{-c''\beta})$ uniformly on the ball. The same holds for $\log H-\log H_c$. All constants are independent of the level. Scalar renormalization has zero Hessian. The spare curvature $e/8$ absorbs this error at every step, proving (13r) by induction. On the ball $W_k(r)\ge(b_k-1)r^2$. Outside use monotonicity and $r\le\pi$. This proves (13p).

For the actual schedule one may take $k\le7.78\beta$, $b_0=.998\beta$, loss $.126$ per step, $b_*=.017$, $\delta=.05$, $\eta=.001$. Indeed $.998-.126(7.78)=.01772$, and the radial and transverse Hessians of $-\log j$ are $\csc^2 r-r^{-2}$ and $(1/r-\cot r)/r$. The first is at most $(1/3)(1-r^2/6)^{-2}$ by $\sin r\ge r(1-r^2/6)$, and the second is the average of the first from zero. This gives $3\nabla^2(-\log j)\le1.002 I$, with positive slack against $8(.126)=1.008$. The tail gap $4W_k(r_0)-16W_k(\delta/4)$ exceeds $.0001\beta$ eventually. No small practical onset is asserted.

**The normalizers, including the almost commuting modes.** Use $P=L$ or $2L$, $S=2L$, $v=PS^3$. For any cost satisfying (13p) write $Z'_k$ for the integral after subtracting the peak per face. Then
$$
 \log Z'_k(P;S)=-\tfrac{9v-3}{2}\log\beta+\log\log\beta+O_\zeta(v).
 \tag{13s}
$$
Here and below the log-log contribution is essential at fixed side. Let $E$ be the total chord deficit. The total cost lies between $c_\zeta\beta E$ and $(\pi^2/4)\beta E$ by the chord and arc comparison.

Fix the ordered tree of §6.1 on representatives $0,\ldots,n_\mu-1$ of each cyclic direction, with $n_0=P$ and $n_i=S$ otherwise. Of the $3v+1$ links remaining, keep the four axial wraps $g_\mu$ from $(n_\mu-1)e_\mu$ to the origin. Assign distinct faces to the other $3v-3$ variables as follows.

* Process nonwrap nontree $\mu$-links at $x$ first in increasing coordinate sum. Choose the largest $\nu>\mu$ with $x_\nu>0$, which exists by the tree definition. The $\mu\nu$ square at $x-e_\nu$ reads two tree $\nu$-links and a preceding $\mu$-link.
* Process each direction's remaining wraps by increasing transverse coordinate sum. Choose any $\nu\ne\mu$ with $x_\nu>0$ and again use the square at $x-e_\nu$. Its two $\nu$-links are nonwrap and the other $\mu$-wrap is earlier.

Each square reads its new variable once and the rest earlier, proving distinctness. When $P=1$ the two transverse links of a temporal square may coincide, but the new time wrap and its predecessor are still distinct. Reverse integration on these faces using half the lower cost gives an upper factor $(C_\zeta\beta^{-3/2})^{3v-3}$ by Haar invariance. Reserve the other half for the generators. The boundary of the lifted $n_\mu\times n_\nu$ rectangle reads their commutator. A product of the conjugated faces and Cauchy–Schwarz give
$$
 M^2:=\max_{\mu<\nu}|1-[g_\mu,g_\nu]|^2\le4L^2 E .
$$

For four independent Haar generators the distribution function $J(t)=\Pr(M\le t)$ satisfies
$$
 c\,t^6\log(1/t)\le J(t)\le C\,t^6\log(1/t)
$$
for sufficiently small $t>0$. Indeed for imaginary parts $x_i$, the commutator chord is $2|x_i\times x_j|$. Choose an index of maximal radius $r=|x_i|$, with Haar radial density proportional to $r^2/\sqrt{1-r^2}$. Each other imaginary vector must have radius at most $r$ and transverse radius at most $t/(2r)$ relative to this axis. Its probability is at most $C\min(r^3,t^2/r)$. For $r\le1/2$ use bounded density, and above that integrate $(1-|x|^2)^{-1/2}$ along an entire axial chord first. Cube the bound and integrate, splitting at $\sqrt t$ and $1/2$. The middle integral is bounded by $Ct^6\int_{\sqrt t}^{1/2}dr/r$. Conversely take the first radius in $[2\sqrt t,1/4]$, the next three axial coordinates in $[r/2,3r/4]$ and transverse radii at most $t/(16r)$. All pair constraints hold, and these tubes give the matching lower integral.

Consequently the remaining upper integral of $\exp(-c_\zeta\beta M^2/(8L^2))$ is at most $C_\zeta L^6\beta^{-3}\log\beta$. Integrate $J$ against the negative derivative of the exponential at scale $L/\sqrt\beta$, extending the trivial bound by one at large scales. The $6\log L$ term is absorbed in $O(v)$. For the lower bound take $M\le\beta^{-1/2}$. Put every remaining nontree link within chord $\beta^{-1/2}$ of one on nonwrap edges and of its $g_\mu$ on wraps. The reference squares are flat or generator commutators. Each actual chord is at most $5/\sqrt\beta$, so total cost is $O(v)$. The product of the $3v-3$ ball volumes and $J(\beta^{-1/2})$ gives the matching lower bound. This proves (13s).

Twice the short logarithm minus the long logarithm cancels the peak terms and all terms proportional to $v\log\beta$. It leaves exactly (13q). In particular the terminal side for a fixed defect budget on the allowed depth must be at least $c'_\zeta(\log\beta)^{1/4}$ eventually. This includes a necessary size estimate on the original lattice itself.

**Consequence for the real signed response.** If $L^4=o(\log\beta)$ and $2^k L\le C2^m$, the one-strip signed integral in (13h) at level $k$ is
$\tfrac34\log\beta+\tfrac12\log\log\beta+O(L^4)$.
Thus the projected small-response claim at such a terminal is false, irrespective of overlap hypotheses. If the starting scheduled box is cold then [the exact signed sum](../LEAN/aperanton/Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L271) **must be positive and grow** as $\tfrac32\log\beta+\log\log\beta+O(L^4)$. An absolute sum bounded independently of the rung cannot achieve this combination. A sufficiently large positive signed sum is allowed. Neither a terminal side growing faster than this lower bound nor the original scheduled side is excluded.

**A thinner depth interval.** In fact the first all-side threshold lies in
$$
 [\,8\beta-O((\log\beta)^2),\ 8\beta+8\log(512\beta)+5\,].
 \tag{13t}
$$
Here is a quantitative refinement of the lower proof. Write $d_i=\beta-i/8$. By [the source stiffness convention](../LEAN/aperanton/Aperanton/TransverseVarianceAndTheLossOfStiffnessAlongTheWilsonHierarchyOfSU24D.lean#L282) and [the two-plane improvement](../LEAN/aperanton/Aperanton/ColdBoundaryOfTheWilsonHierarchyFromBothTransverseDirectionsOfSU24D.lean#L448), the second derivative of $W_i$ along unit geodesics is at most $2D_i$, with
$$
 D_0=\beta,\qquad D_{i+1}=D_i-1/8+1/(8(D_i+1)).
$$
Divide the lower second difference of the log weight by the squared increment and pass to zero. Conjugation rotates the diagonal direction to any unit direction. Thus $d_i\le D_i\le d_i+\log(\beta/d_i)$ for $d_i>0$, by summing the correction and comparing to the integral of $1/x$.

Fix $M_0=5000$. For $d_i\ge C_0(\log\beta)^2$ use
$$
 \delta_i^2=M_0\log\beta/d_i,\qquad
 b_i=d_i-M_0\log\beta\left(1+\sum_{s<i}1/d_s\right).
$$
Take $C_0$ sufficiently large, for instance $1000M_0$. Then eventually $.9d_i\le b_i$, $D_i\le1.1d_i$, $\delta_i=o(1)$ and $\delta_{i+1}\le1.01\delta_i$ in this range. At zero the cosine estimate gives (13r) on $\delta_0$. Cut at $.99\delta_i$ with the transition scaled to end at $\delta_i$. The transformed curvature loss in $b$ is at most $(1+\delta_i^2)/8$ by the sine bound above. The allowed decrement is $1/8+\delta_i^2$. On $r\le\delta_{i+1}$ the same tail comparison works, since
$$
 W_i(.99\delta_i)-4W_i(r/4)
 \ge [.99^2(b_i-1)-1.01^2D_i/4]\delta_i^2
 \ge \tfrac12 d_i\delta_i^2 .
$$
The prefix lower bound is unchanged. First derivatives of the cutoff are $O(\delta_i^{-1})=O(\beta)$, and the two-derivative quotient bound above is at most $C(1+\beta)^{16}\exp(-2M_0\log\beta)$, which is $o(\delta_i^2)$. This proves (13r) on the next ball, including its slightly larger radius.

Inside the ball the cost is now between $.8d_i r^2$ and $1.1d_i r^2$. Outside it is at least $.8M_0\log\beta$. At $L=2$ the larger volume is 256, hence the integral on configurations with **any** angle outside this ball is bounded by $\beta^{-4000}$, negligible even against $d_i^{-(9\cdot256-3)/2}$. On the remaining configurations the proof of (13s) with $d_i$ replacing $\beta$ applies. The lower-bound set has all chords at most $5/\sqrt{d_i}$ and is inside the ball eventually. Thus $A_i(2)=\tfrac32\log d_i+\log\log d_i+O(1)$ uniformly there. Since the minimum $d_i$ in the range diverges, this proves (13t).

A useful consequence of the two stiffness bounds at any fixed $\zeta>0$ is the following local comparison. For every small $e'>0$ there is a fixed $\delta'>0$ such that for all large $\beta$ and all $i\le(8-\zeta)\beta$,
$$
 (1-e')d_i r^2\le W_i(r)\le (1+e')d_i r^2\qquad(0\le r\le\delta').
$$
Use the fixed-ball proof with $e$ sufficiently small relative to $e'\zeta$ in (13r) and the upper estimate $D_i\le d_i+O_\zeta(1)$. Thus the stiffness on small angles has a specified leading coefficient even for a varying level.

### 6.8 Separation at every reachable nonzero depth and loss of the replica signal [P]

These two projected comparisons have different answers. Take an actual late rung $N=2^m M$, $\beta=\beta_m$ obeying the asymptotics of (3), without assuming its coldness. Factor $N=nL$, $n=2^k$, $k\ge1$. The straight map iterated $k$ times reads products of length $n$ at the $n$-grid vertices. At either period compare the resulting field from the original torus and the level $k$ torus of side parameter $L$, at common starting $\beta$. Denote their laws by $\mu_k,\nu_k$. Use homogeneous weights, and project **both** laws to just the first spatial slice of a coarse middle strip, or any specified coarse slice if $L<6$.

**Claim.** Uniformly over these factorizations,
$$
 \|\mu_k^{\rm slice}-\nu_k^{\rm slice}\|_{\rm TV}\longrightarrow1 .
 \tag{13u}
$$
Both entropy directions diverge and affinity tends to zero. If $n\to\infty$, even one spatial square suffices. In contrast, for $n/(\beta\log N)\to\infty$ the straight observations of the two replica laws of (9) have density ratio tending uniformly to one faster than every power of $N^{-1}$. Thus a uniform small-error transfer from the level $k$ spatial laws to the projected originals fails, while the projected **original swap** can be nearly invisible.

**Growing $n$.** At the terminal level choose the orientation 12. By (13p), subtracting $c_\zeta\beta D/2$ from the face costs there leaves the two quadratic bounds used in (13s), with a smaller lower constant. The proof of (13s) works for these orientation-dependent costs unchanged. The log moment of $c_\zeta\beta/2$ times the sum of deficits in this orientation is at most $C_\zeta PS^3$. By Jensen and translations, $E_{\nu_k}\beta D_p\le C'_\zeta$ even for a single square on a bounded side.

Under the original measure condition on the complement of one length $n$ straight side of its lifted square. These $n$ links enter no common plaquette. Their conditional factors each have log Hessian along geodesics at least $-12\beta$. Applying the prefix change of variables from (13n) with $n$ steps and no fourth power bounds the log Hessian of the product density below by $-12\beta/n$. Hence its supremum is at most $C(1+\beta/n)^{3/2}$ by a ball at a mode. All other boundary products are fixed. For $T=\sqrt{\min(n,\beta)}$ the event $\beta D_p\le T$ has probability at most $C[T(1/n+1/\beta)]^{3/2}$ under $\mu_k$ by the chord ball volume, and at least $1-C'_\zeta/T$ under $\nu_k$. This proves the growing-$n$ claim and provides a direct comparison of the same measured square.

**Bounded $n$.** It suffices to fix $n\ge2$ along a subsequence. In (13k) replace the fine square by $n\times n$. For its face indicator $a$, $\|d_1^*a\|^2=4n$ and $\|d_1d_1^*a\|^2\le24n+8$ by the same edge and four corner count. Thus the fine Gaussian mean is at least $3n^2/(3n+1)\ge12/7$, and the marking operator has norm at most $n^2$. Use $h=1/(4n^2)$, which retains the same coefficients $48/35$ and $4/5$ multiplying $h$.

To justify the coarse Gaussian at arbitrary fixed $k$, take any small fixed $e>0$ in (13r) with $k$ fixed as $\beta\to\infty$. On a fixed ball the cost is between $(1-2e)\beta r^2$ and $\beta r^2$ eventually. Outside the ball use (13p). In the growing-block proof the lower comparison for the denominator thus uses the ordinary angle-squared energy, which has exactly the same quadratic part and Taylor control as the deficit. For the marked upper numerator retain the positive tilt $h\beta D_p$. If necessary decrease $h$ below $c_\zeta/2$, keeping the coefficients above. The total tilted energy still dominates a fixed multiple of the original deficit energy. The region beyond the local chart therefore costs at least a constant times $\beta^{1/4}$ in the block exponent as in (13b). Inside the chart the Gaussian upper comparison uses stiffness $1-2e$ and marked coefficient $h$. Relative to the unmarked unit denominator its additional log determinant cost per site is $O(e)$ uniformly in the block size, since marking is a contraction and $h\le1/16$. Let $e\downarrow0$ after the limsup. The unmarked transfer is positive by the convolution recursion. Thus the same trace argument applies to the chosen slice, yielding error at most $\exp(-c_n S^3)$ in each direction for all sufficiently late rungs. This proves (13u) by the subsequence alternative. These comparisons also hold for the periodic slice marginals of each short replica in (9).

**One actual move starting at a varying level.** More generally take adjacent reachable levels $i,i+1$ with fine and coarse sides $2L,L$ and $L/\beta\to\infty$. The slice proof of (13j) works with $d_i$ from §6.7 in place of $\beta$ in the observable, uniformly in $i$. Here one may take an eventual error $\exp(-c S^3)$ for some common $c>0$. Indeed at both levels the last local comparison of §6.7 holds relative to $d_i$ with arbitrarily small relative error, since $d_{i+1}/d_i\to1$ uniformly. The positive and negative marked open-block calculations then use the same two Gaussian compressions as before. A stiffness change of relative size $e'$ changes either log determinant by $O(e')$ per site, by bounding each eigenvalue of the relative perturbation. Take fixed $h>0$ below $1/16$ and $c_\zeta/2$ and let $e'\downarrow0$ after the limsup. The single-slice rates remain positive. This argument compares the actual moved marginal to the straight projection at each step, without identifying different levels by their one-face couplings.

**What the straight observations actually see in (9).** The following argument extends the private-segment calculation of the [physical cuts paper, §5.2](III-WILSON-PHYSICAL-CUTS-AND-CONDITIONAL-NOISE-01A2B687.md#L227) at `228d17914742099601ea45d98633012d36180567`. Let
$$
 b=\max(1,\lceil6\pi^2\beta/\log(3/2)\rceil),\qquad \delta_n=2^{-\lfloor n/b\rfloor}.
$$
A segment of length $b$ conditioned on the complete complement has product density between $2/3$ and $3/2$ by the same log Hessian estimate and integration from its maximum over distance at most $\pi$. Along a straight segment the conditional law factors. The uniform deviations from one multiply under convolution because the cross terms of the centered densities integrate to zero. Thus for $n\ge b$ each observed product has conditional density within $\delta_n$ of one. This survives conditioning down to any previous revealed products on disjoint wires, by integrating the omitted coordinates. No independence of parallel lines is used. For $J$ such wires the joint density is between $(1-\delta_n)^J$ and $(1+\delta_n)^J$ relative to product Haar. The argument works also with the seam tilts and at each level by (13n), for straight segments with distinct links and six ordinary incident faces counted with multiplicity.

Take $J=12(2L)^3$ endpoint wires for the four spatial slices of (9). Each law comes from two original short tori with the endpoint labels possibly interchanged. The wire density estimates apply to each. In particular
$$
 0\le 1-\mathcal B(Cp,Cq)\le 1-(1-\delta_n)^J\le J\delta_n ,
 \qquad
 \left|\log\frac{dCp}{dCq}\right|\le J\log\frac{1+\delta_n}{1-\delta_n}.
 \tag{13v}
$$
Here $C$ keeps only those wires. For $n/(\beta\log N)\to\infty$ the right sides are smaller than every power of $1/N$. This is a proved high projected overlap. By (13l) it puts the full budget, up to that error, into the posterior comparison. On any first-failure crossing with $A\ge.035$ the missing conditional term is at least $1-e^{-.035}-J\delta_n$. A projected proof of coldness on the other rungs must control this term even though the retained variables pass the comparison.

For the reverse contrast use the actual level $k$ replica experiment on a fixed even terminal $L$. Its *own* endpoint affinity is $e^{-A_k(L)}=\Theta_L(\beta^{-3/2}/\log\beta)$ by (13q), tending to zero. Its numerator and denominator are the level traces. Neither the retained straight law nor the near-Haar estimate replaces them.

**The common rectangular slab.** A second signed comparison in the [rectangular crossing paper, §1](WILSON_RECTANGULAR_CROSSING_AND_TERMINAL_HISTORY_20261227_B5E59E_6F42.md#L13) at `ea9f0a7d60a48b36bde224969a42ae292bbfee39` uses one short and one long torus restricted to the *same* half-length slab. Take $4\mid N$, let $T$ be the homogeneous raw transfer at coupling $t$, $H=\operatorname{Tr}T^N$, $F=\operatorname{Tr}T^{2N}$, $B=T^{N/2}$. The two endpoint densities are $B(x,y)^2/H$ and $B(x,y)T^{3N/2}(x,y)/F$. Conditional on the two endpoints the interior slab has exactly the same bridge kernel in both laws, obtained by dividing the product of raw steps by $B(x,y)$. The density ratio on the slab and its second moment are
$$
 D=\frac{H T^{3N/2}(x,y)}{F B(x,y)},\qquad
 E_H D^2=\frac{H\operatorname{Tr}T^{3N}}{F^2}.
$$
Thus projection to the two complete endpoints loses no divergence here. If $h$ is the 24-face scalar cube divided by 48 in character units, $|h|\le1$, then
$\partial_t A=-192N^4 E_H[(D-1)h]$
by counting the four cells per face. The insertion after projection is the mean of $h$ in that common bridge.

One can quantify exactly what a further straight observation misses **on a putative crossing**, without assuming a spectral gap. If $.035\le A\le.1$, divide eigenvalues by the simple top one and let $x$ and $y$ be the sums of excited $N$th and $2N$th powers. Then $0\le y\le\min(x,x^2)$ and $e^A=(1+x)^2/(1+y)$. Hence $.0175<x\le e^{.1}-1<.106$. It follows that
$$
 E_H(D-1)^2\ge\frac{1+x}{(1+x^2)^2}-1>.016 .
$$
The displayed fraction is increasing on that interval by differentiation. Let $X$ keep the straight wires on the two endpoints with $n/(t\log N)\to\infty$ and $n\mid N$. The product-density proof of (13v) applies to the short and long slab endpoints, separately realized on their original periodic fields. Therefore $\ell=E_H(D\mid X)$ obeys $\|\ell-1\|_\infty=o(N^{-p})$ for every fixed $p$, and
$$
 E_H(D-\ell)^2>.016-o(1),\qquad
 E_H[(D-1)h]=E_H[(D-\ell)h]+o(N^{-p}).
$$
On this observation the signed derivative at the decisive $N^{-4}$ scale thus comes entirely from the forgotten conditional law, up to a vanishing error even after multiplication by $N^4$. The lower bound is a mismatch in squared density. It gives no lower bound of either sign on its pairing with the actual cube. A proof ruling out the crossing would have to control that pairing or another equivalent signed quantity.

**Holding only one endpoint.** The [held-slice calculation, (1)–(2)](WILSON_JOINT_ENDPOINT_CURRENTS_AND_THE_HELD_SLICE_20261227_59EA01_6F42.md#L24) at `0a7f2776443c62c9af67c7ed5fc189eddc8e79e8` retains a different separator. Write $J=T^{3N/2}$. The short and long first-slice marginals are $\mu(x)=T^N(x,x)/H$ and $\nu(x)=T^{2N}(x,x)/F$. The conditional continuations have densities $P_x(y)=B(x,y)^2/T^N(x,x)$ and $Q_x(y)=B(x,y)J(x,y)/T^{2N}(x,x)$. Set $d=\nu/\mu$. Then $D=d(x)Q_x(y)/P_x(y)$, so for the shared bridge insertion $\bar h(x,y)$,
$$
 E_H[(D-1)h]=(\nu-\mu)(P\bar h)+\nu((Q-P)\bar h).
$$
Dropping the first term is unjustified. Even a complete collection of long straight wires on the **other** endpoint gives almost none of the second likelihood. Indeed all its links are disjoint from the held slice, so the product proof of (13v) applies with that slice fixed under both periodic laws. For its observation $Y$, writing $J_0=3(2L)^3$,
$$
 \left|\log\!\left(\frac{E_H[D\mid x,Y]}{d(x)}\right)\right|
 \le J_0\log\frac{1+\delta_n}{1-\delta_n}.
$$
On integrating against the short law, $E_H d=1$. Thus at long-wire scales replacing $D$ by its projection onto $(x,Y)$ recovers the marginal contribution up to negligible error for every bounded insertion. The omitted term still requires the conditional difference on the unrevealed part of the second slice. This identifies exactly which contribution the coarse continuation can lose, without a mixing hypothesis.

### 6.9 What a flat repair leaves visible through the normalized noise [P from L]

A later source makes the choice of repair important. [Root 2914](../LEAN/aperanton/Aperanton/KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D.lean#L620), at `eeb95e46ef8a5bf33fb525de8b7232e23891255e`, uses a list of 2910 repairs chosen from marks, followed by a field kernel. The conditional is
$$
 K'(U,z)=\sum_m w_m(U)K(R_m U,z),\qquad
 w_m(U)=\prod_{i\in m}p_i(U)\prod_{i\notin m}(1-p_i(U))
$$
over all mark sets, with the specified plaquette probabilities. The posterior on $U,m$ given $z$ is proportional to $W(U)w_m(U)K(R_m U,z)$. The output normalizer integrates the sum over $U$. The [kernel theorem](../LEAN/aperanton/Aperanton/KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D.lean#L661) allows arbitrary list rules. It proves normalization, continuity, positivity and gauge covariance. It does not compare the output with the unrepaired law. If every supported draw avoids the path supports of a retained coarse set, its law under (13o) is exactly unchanged. More generally a joint sampling gives variation at most the probability of touching those supports.

Here is a result in the opposite direction, even though the output densities are everywhere positive. Use (13o) with $a=\alpha\beta$ for fixed $\alpha>0$ and ordinary Wilson input. On a coarse spatial slice choose $J$ squares of one orientation separated by a fixed sufficiently large spacing so that their path supports and incident fine plaquettes are disjoint. Suppose a repair makes the fine field pure gauge on a cube containing **all** these paths. A single fixed cube in the list is a valid example. For a physical cube intersecting the strip with room on either side one can take $J\ge c R^3$. Then the repaired and unrepaired coarse observations have total variation at least $1-2e^{-c_\alpha J}$ for large $\beta$. This is a test on the output strip itself. If the specified flattening occurs only with probability $p$, the same test gives at least $p-2e^{-c_\alpha J}$.

**Proof.** Fix $t>0$ and test each coarse square by $Y=\exp(-t\beta |1-z_p|^2)$. Given the fine field, its four noisy factors are independent with concentrations $\alpha\beta r_i$, $r_i=|m_i|\le1$, and centers in the directions of $m_i$ when nonzero. Use the oriented inverses on reversed links. In a pure gauge patch every $r_i=1$ and the oriented product of the centers is one. Thus
$$
 E(Y\mid\text{flat patch})\longrightarrow L_\alpha(t)=(1+4t/\alpha)^{-3/2}.
$$
For arbitrary centers the limsup is at most $L_\alpha(t)$, with a strict uniform loss if some $r_i\le.99$ or the product of centers has chord from one at least $\eta/\sqrt\beta$ for any fixed $\eta>0$.

To verify these uniform statements take subsequences of the $r_i$. If one tends to zero, the bound $C(1+\alpha\beta r_i)^{3/2}$ on that link density times $Q(t\beta)$ gives limit zero. Otherwise translate each link by its center and scale its imaginary coordinates by $\sqrt\beta$. The Haar chart and the chord Gaussian bound give independent limiting centered Gaussians with per-color variances $1/(2\alpha r_i)$ at the limiting radii. Indeed in a fixed small chart the scaled densities are dominated by a constant times $e^{-c|x|^2}$, and on the complement the mass is exponentially small. Multiplication conjugates the linear terms by orthogonal maps. If the scaled center chord tends to $d<\infty$, the limiting mean is
$$
 (1+tB)^{-3/2}\exp[-td^2/(1+tB)],\qquad B=\sum_i1/(\alpha r_i).
$$
If it diverges, tightness and the triangle inequality give zero. These alternatives prove uniformity by compactness, including an expectation loss proportional to $t$ for sufficiently small fixed $t$ in the two strict cases.

For the unrepaired input hold all fine links but one per square. Use the second longitudinal link on the zero-offset wire of one chosen side. No other participating mean reads this link. Its mean is $H+O U/8$ with $O$ orthogonal and $|H|\le7/8$. Conditional on all other links the Wilson density of $U$ is at most $C\beta^{3/2}$. The event that $|H+O U/8|>.99$ and the direction lies within $\eta/\sqrt\beta$ of a given unit vector has probability at most $C'\eta^3$. Indeed on this cap, writing $w=O U$, $v=(H+w/8)/|H+w/8|$, one has $w\cdot v\ge8(.99-7/8)$. The equation $|s v-H|=1/8$ for $s>.99$ has only the positive-root branch
$s=v\cdot H+\sqrt{1/64-|H|^2+(v\cdot H)^2}$, with square root bounded below by $.99-7/8$. Hence the eligible $w$ lie in a chord ball of radius $C\eta/\sqrt\beta$ by subtracting the formulas at two solutions. The other three links fix the target direction. Choose $\eta$ to make this probability at most $1/2$. The conditional mean of $Y$ after integrating the free link and the noise is therefore at most $L_\alpha(t)-b$ for a constant $b=b(\alpha,t)>0$ eventually, with $b\ge c_\alpha t$ for small fixed $t$.

Given the held fine links, the remaining fine variables and noises for these squares are independent across squares. On the repaired side condition instead on the entire field and mark set before sampling the noise. The means in the flattening event are at least $L_\alpha(t)-b/4$ eventually. Test the sample average at $L_\alpha(t)-b/2$. The bounded independent-variable exponential inequality gives errors at most $e^{-b^2 J/8}$ on each side. Averaging proves the claim. This proof uses the *conditional normalized* factors throughout.

**A further comparison at the sharpness of a block step.** For $0<\alpha\le8$, the **unrepaired** one-step soft observation also separates from the first convolution level on this strip as $J\to\infty$. Indeed the latter has $\beta\sum_{p=1}^J D_p\le(3/4+\epsilon)J$ with probability $1-e^{-c_\epsilon J}$ eventually for each fixed $\epsilon>0$ on the scheduled boxes. Use the coarse proof of (13k) with arbitrarily small $h$ and coefficient $(3/4)/(1-h)$, followed by the pattern bound. Jensen then gives an average of $Y$ at least $\exp(-t(3/4+\epsilon))$. Since $6/\alpha\ge3/4$, the expansion $L_\alpha(t)=1-(6/\alpha)t+O_\alpha(t^2)$ and $b\ge c_\alpha t$ allow $\epsilon$ and then $t$ small enough to separate it from the unrepaired mean bound. This includes equality at 8. For $a=0$ the output is Haar and the same separation follows directly. The threshold 8 here is a sufficient range for this particular noise test. There is no assertion that the paper's free parameter is forced into that range, or that every mark rule flattens a prescribed large set.

#### 6.9.1 The isolated two-threshold rule on the Wilson input [P from L]

The more specific [isolated repair rule](../LEAN/aperanton/Aperanton/RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D.lean#L630) at `bda54672b4fdce3caf4a48f359d9eaddc0f10107` needs its own check. It does not require flattening a given large cube. Use the chord length $f$, the two [threshold functions](../LEAN/aperanton/Aperanton/RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D.lean#L584) with ask threshold $r>0$, and the source size assumptions with integer repair parameter $s$. Start with an ordinary Wilson torus of even periods, $\beta\ge1$. Let
$$
 p_*=\min\!\left(1,\ 6\cdot192\cdot8\,(2s+3)^4\,
 (6\pi^3)^{16} e^{384}\,\beta^{24} e^{-\beta r^2/4}\right).
$$
One output edge of (13o) can be affected only if one of at most $192\cdot8$ fine links has a face of chord greater than $r/2$ based within $s+1$. This uses `drawn_eq_of_far` on every supported mark draw, before averaging. There are at most $6(2s+3)^4$ such faces per link. Apply the [even-box Wilson estimate](../LEAN/aperanton/Aperanton/EvenBoxPlaquetteChessboard4D.lean#L735) at deficit $r^2/4$ with its [rate constant](../LEAN/aperanton/Aperanton/PlaquetteLargeFieldRate4D.lean#L373). Thus the probability of a potentially affected edge is at most $p_*$.

For any $J$ retained output links, let $P,Q$ be their unrepaired and repaired laws, using the same Wilson input, marks and sharpness. Then
$$
 \|P-Q\|_{\rm TV}\le Jp_*,\qquad
 D_{\rm KL}(P\|Q),\ D_{\rm KL}(Q\|P)\le4aJp_* .
$$
First couple identical edge kernels identically. For the entropy compare the laws with input and marks still present. Conditional on them the entropies add over edges. In a single exponential density with vector parameter $\theta=2a m$, the sum of both directed entropies equals $(\theta-\theta')\cdot(E_\theta z-E_{\theta'}z)$, bounded by $8a$. For the sharper $4a$ per direction, write $r_i=|\theta_i|$, $l(r)=\log\int e^{r z_0}dz$, $0\le l'\le1$. The cost from 1 to 2 is at most $(r_1+r_2)l'(r_1)+l(r_2)-l(r_1)$. If $r_2\le r_1$ it is at most $2r_1$, and otherwise at most $2r_2$ by the Lipschitz bound. Both are at most $4a$. Apply (13f) to discard the extra variables. This accounts also for the one-edge normalizers.

For fixed $s,r$ and $a=\alpha\beta$, the two outputs thus agree in variation and both entropy directions on every polynomial-in-$\beta$ set of edges. On a scheduled physical strip the union estimate may exceed one. But for $J$ **squares**, the expected fraction with a touched edge is at most $4p_*$. In the common coupling the change in the empirical mean of $Y$ from §6.9 exceeds $u>0$ with probability at most $4p_*/u$. Thus when $p_*\to0$ the separation from the first convolution level proved there for $0<\alpha\le8$ persists for this repaired law on the scheduled strip. For fixed parameters the exponential sample errors acquire the additional $O_{\alpha,t}(p_*)$ term. The statement includes varying thresholds when the displayed $p_*$ tends to zero. It is a first-step Wilson estimate. It is silent on the distance between repaired and unrepaired *whole* strips when $Jp_*$ is large, and on general later effective weights. An ordinary probability estimate also cannot certify the every-exterior cap of 2912.

## 7. One tower and the normalization of the charge

### 7.1 The remaining antecedents [L]

The [end theorem](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1326) is an implication for SU(2). Besides the schedule it takes the [cover, annulus orders, two-point and stress steps](../LEAN/aperanton/Aperanton/CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D.lean#L483), and [`PairRungStepsFrequently`](../LEAN/aperanton/Aperanton/CarriesOfTheThreeTowerPairsOfSU2FromStepsAtInfinitelyManyLevels4D.lean#L126) for the pseudoscalar, stress 01 and curvature difference. The first uses all gaps, the last two $15|n|^2\le16n_0^2$. For each pair a window sequence $t_j\to\infty$ must eventually satisfy $16t_j^{36}\le L_j$, $t_j^{300}\le\beta_j$. Infinitely many $j$ must give relative step errors, nonnegative with every finite sum from $j$ bounded by $\sigma_j\to0$, **for all** $m\ge j$ and **all** pairs in the window measured at $j$. The good $j$ need not coincide for the three pairs.

Choose the row data, polynomial bounds and inverse loop bounds, tensor decomposition with required signs and reflection law, positive $z_{\rm diag},z_{\rm off}$ of polynomial growth, $z_{\rm off}\ge z_{\rm lo}>0$, $z_{\rm tr}\to z_{\rm tr,0}\ne0$, four growth-controlled factors with $\zeta_W>0$, and polynomially bounded further mixing $X$ zero at four different indices. The exponents are four at the pseudoscalar and stress 01, with the stated linear bound by dimension plus one on loop monomials. One may take every exponent equal to four. After these inputs the theorem produces binary sequences $c_w,c_l$. On the resulting **one** tower it still needs

1. the joint excess variance package on its raw fields,
2. reflection asymptotics at tuples containing a curvature channel,
3. rotation at the assigned ranks and the off-diagonal Ward limit,
4. the charge at every qualifying mixed limit and the expansion at every qualifying scalar limit.

It proves state and floor results from the earlier premises and reflection away from curvature under the indicated bounds. [`withFurtherMixing`](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L184) changes only curvature mixing. It cannot repair the stress 01 normalization. The wired extra heads of 2769 do not automatically constrain this tower. The conclusion is the three inhabited SU(2) structures. The [general target](../LEAN/aperanton/Aperanton/ClayCompleteJaffeWittenTarget4D.lean#L1573) quantifies over groups.

### 7.2 The separate cost of an annulus [P from L]

The word “charge” can also refer to a price in a finite comparison. Keep it distinct from the translation generator below. For [`JointExcessVarianceHyp`](../LEAN/aperanton/Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L766), fix channel constants $c_\alpha>0$, $r_{\rm UV},\gamma_{\rm lf}>0$, $C_v,D\ge0$ before the list of $n\ge1$ channels and $0<\delta\le r_{\rm UV}$. A prefactor and onset may depend on that list and $\delta$. At every later $m$ and every placement of physical torus sup-distance at least $\delta/3$, put

$$
 R=\lfloor\delta/(16a_m)\rfloor,\quad H_i=\sum_{x\in z_i+\{0,\ldots,\lfloor R/2\rfloor\}^4}\psi_{i,m}(x),\quad
 u_i=\pm32R^{p_i-4}/c_{\alpha_i}.
$$

One event $E$ per level and placement must cover every $j<R$, every sign vector and $0\le r\le1$. For the exterior of the balls of radius $R+j$ write $Z_i(r,W)$ for the **normalized** conditional expectation of $\exp(r u_i H_i)$ under the original law, and $Z(r)=E\exp(r\sum_i u_iH_i)$. Exactly

$$
 \partial_r^2\left(\sum_i\log Z_i(r,W)-\log Z(r)\right)
 =\sum_i u_i^2\operatorname{Var}_{i,r,W} H_i
 -\sum_{i,l}u_i u_l\operatorname{Cov}_{r}(H_i,H_l)
 \ \ge -n C_v
 \tag{14}
$$

is required on $E$. The equality follows by differentiating bounded integrals at fixed size. The inequality is open. Also required are $P(E^c)\le C_{\rm lf}e^{-\gamma_{\rm lf}R}$ and $E_P[1_E\exp(\sum_i |u_i|\,|\mathrm{coreOsc}_i|)]\le D^n$ under the untilted law. [`coreOsc`](../LEAN/aperanton/Aperanton/MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean#L349) averages over the $R$ radii the sum of conditional site-mean differences from the centre. With the separation and locality hypotheses the [tilted mean of the left side](../LEAN/aperanton/Aperanton/MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D.lean#L339) is **minus** the variance of the weighted conditional means. This is neither a pointwise lower bound nor a license to replace the tilted probability of $E^c$ by its original probability.

For fixed channels, [`idcRawField`](../LEAN/aperanton/Aperanton/IdentityCoverLayer3BBridgeDischarge4D.lean#L163) equals $a_m^{p_i}$ times the lattice row after the switch. Thus the effective coefficient on the physical row is exactly $\pm32(a_m R)^{p_i}/(c_{\alpha_i}R^4)$. In particular at $p=4$ the raw source strength is constant, but the raw off-diagonal stress already contains $\beta_m z_{\rm off}(m)$. Arbitrarily raising $p$ does not buy an extra power of the mesh at fixed $\delta$. At $p=5$ the raw strength is $32R/c_\alpha$, the value relevant to the distinct wired-head calculations. None of (14) follows by separately bounding individual unconditional lines.

#### 7.2.1 A source-dependent cost in the unresolved links [P]

Consider the scalar channel, one core, any fixed admissible physical separation and a late rung after the switch. Keep the schedule conventions of 2908. By [the scalar branch](../LEAN/aperanton/Aperanton/MultiChannelWightmanAndEMT4D.lean#L331), [the centered scale](../LEAN/aperanton/Aperanton/RescaledScheduleGroundedBridge4D.lean#L545), [the ratio four](../LEAN/aperanton/Aperanton/ClayCompleteJaffeWittenTarget4D.lean#L871) and [the 24-face cell](../LEAN/aperanton/Aperanton/ContinuumO4Restoration4D.lean#L644), the raw scalar is $a_m^{p-4}(C_x-E C_x)/4$, $C_x=\sum_{q\subset\text{cell }x}\chi_q/48$. Take the positive [box tilt](../LEAN/aperanton/Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L704) and denote its product with the raw core sum by $F$. Each interior face belongs to four cells. Thus modulo a constant the exponent $sF$, $|s|\le1$, changes the coupling of each deep interior face by precisely
$$
 s\gamma_m,\qquad \gamma_m=\frac{2}{3c_\alpha}(a_m R)^{p-4}
 \ \longrightarrow\ \frac{2}{3c_\alpha}(\delta/16)^{p-4}>0 .
 \tag{14a}
$$
Boundary coefficients are smaller and nonnegative before applying $s$. Deep interior here only needs a fixed-width margin inside the [actual core](../LEAN/aperanton/Aperanton/MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean#L507). Denote the normalized input by $P_s=e^{sF}P_0/E_0 e^{sF}$.

**Posterior claim.** Let $X$ keep the [annulus exterior](../LEAN/aperanton/Aperanton/UVCompositeOperatorLocalization4D.lean#L371) for any of the specified radii and optionally a fixed number of full seam strips, all straight two-link products, and the coarse output of (13o) at $a\le C\beta_m$ on a compatible torus. Then for almost every retained configuration with the natural fixed data, writing $K_{s,x}$ for the conditional of the remaining fine variables,
$$
 \begin{aligned}
 \frac{dK_{s,x}}{dK_{0,x}}&=\frac{e^{sF}}{E_0(e^{sF}\mid X=x)},\\
 \operatorname{Var}_{K_{s,x}}F&\ge c\,\gamma_m^2 R^4/(1+\beta_m+a)^4,\\
 -\log\mathcal B(K_{s,x},K_{t,x})&\ge c\,\gamma_m^2(s-t)^2 R^4/[8(1+\beta_m+a)^4],\\
 D_{\rm KL}(K_{s,x}\|K_{t,x})&\ge c\,\gamma_m^2(s-t)^2 R^4/[2(1+\beta_m+a)^4].
 \end{aligned}
 \tag{14b}
$$
The same lower bounds apply with the conditioning omitted. With the soft observation omitted the power 4 can be replaced by 2, with a changed constant. The constants are uniform in $s,t\in[-1,1]$, in the radius index and in the exterior for large $m$. We have used no marks or repairs in (14b). For the two signs at unit tilt the lower bounds grow at least as $16^m/m^4$ for fixed physical $\delta$ in the soft case, and $16^m/m^2$ without it.

**Proof.** The minimum width of the core is of order $R$. Take pairs of outgoing fine links of directions 0 and 1 based well inside it, off the retained strips. Choose coordinate 2 odd to avoid both kinds of straight wire, and use a fixed even stride large enough that no face or path factor in (13o) reads different pairs. There are at least $c_1 R^4$ such pairs. Condition further on the other fine links. The direct observations read none of the chosen variables. The conditional densities factor across pairs, each proportional to its Wilson factors with modified couplings times its normalized noise factors at the observed values. The score $F$ is a constant plus the sum of the pair scores. Without the soft kernel, each pair is exactly the conditional of §5.4 at $\beta_m+s\gamma_m$, and its score is $\gamma_m$ times the character sum up to a constant. This proves the stronger variance bound in that case.

For the soft kernel consider one pair $U,V$. Its log density is Lipschitz in the sum of the two geodesic distances with constant $B\le C'(1+\beta_m+a)$. Indeed there are a bounded number of factors, and differentiation of each log noise normalizer gives the mean of a derivative bounded by $2a$ in magnitude for a participating link. Multiplicity can also be absorbed in $C'$. The pair score, apart from single-variable and constant terms, is exactly $2\gamma_m U\cdot O V$ for a fixed orthogonal map $O$, since only one face contains both links.

For $0<h=1/(1+B)\le1$ take the mixed difference of the score using right multiplications by $\exp(\pm h e_i)$ and $\exp(\pm h e_j)$ in the two variables, with $e_i$ the three imaginary quaternion units. It equals
$8\gamma_m\sin^2 h\, (Ue_i)\cdot O(Ve_j)$.
The sum of the nine squared inner products is the trace of the product of the two tangent projections in $\mathbb R^4$, at least two. Conversely subtract the pair mean before differencing. Each of the four shifted squared terms integrates to at most $e^{2Bh}$ times the variance by Haar invariance and the log Lipschitz bound. By Cauchy–Schwarz each squared difference therefore integrates to at most $16 e^2$ times the variance. This yields the explicit lower bound $128\gamma_m^2\sin^4 h/(144 e^2)$ for the variance of one pair. Sum over pairs and apply total variance. The log conditional moment generating function has this full variance as second derivative. Midpoint convexity and the tangent bound as in (11a) prove (14b).

**The actual projected cancellation.** For one exterior alone its likelihood ratio is exactly
$$
 L_s(X)=\frac{E_0(e^{sF}\mid X)}{E_0 e^{sF}},\qquad
 (\log L_s)''=\operatorname{Var}_{K_{s,X}}F-\operatorname{Var}_{P_s}F .
 \tag{14c}
$$
In particular at zero the *averaged* difference is $-\operatorname{Var}_{P_0}(E_0[F\mid X])$. With separated cores the corresponding simultaneous exterior gives the product of conditional integrals by finite range, keeping the global denominator joint. These are exactly the two terms in (14). Both separately contain the large local variance. Discarding one because a projection was taken is unjustified.

One can bound the **integrated** signed difference without any hypothesis on overlap. Let $B_R$ be the number of plaquettes touching both free and held links of the conditioning ball. Then $B_R=O(R^3)$ uniformly in the radius index. Comparing any two exteriors, the part of the ordinary log weight depending on the free links changes by at most $4\beta_m B_R$ after removing exterior-only factors. The source is internal. Hence its two normalized conditional moments differ by a factor in $[e^{-8\beta_m B_R},e^{8\beta_m B_R}]$. Average over the second exterior. This proves
$$
 |\log L_s(X)|\le8\beta_m B_R,\qquad
 \left|\int_{-1}^1(1-|s|)(\log L_s(X))''\,ds\right|\le16\beta_m B_R .
 \tag{14d}
$$
The last integral is the sum of the two endpoint logs as $L_0=1$. Thus the exterior entropy costs at most surface order times $\beta_m$, while the forgotten conditional entropy is at least volume order divided by $\beta_m^2$ at fixed distinct tilts. This separates their orders on the scheduled scale. The surface bound still diverges and integration permits cancellation in $s$. Neither (14b) nor (14d) gives the required pointwise one-sided constant in (14).

### 7.3 The charge condition and a normalization obstruction

[`ChargeRelationAtSignsHyp`, lines 200–280](../LEAN/aperanton/Aperanton/EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean#L200) starts with $C_0\ge1,c_{\rm AF}>0$, every strictly increasing $\nu$, scalar limit $S$ with its off-diagonal laws, rotations, reality, convergence, Euclidean bound with $(2^{16}\pi^4 C_0,8)$, OS gap $\log(20/17)/\ell$, zero one-point function, nonzero separated fourth cumulant and the stated two-point AF control. Then for every strictly increasing $\mu$, every qualifying mixed limit along $\nu\circ\mu$, every compatible tensor system and reflection law, it uses that system's continued distributions and GNS states. The gap inside this implication is a condition on a limit. It may not be used to pay for (3) or to produce the limit.

For every pair of compact product words $F,G$ with lengths $r,s\ge1$, **all** channel lists, a common support ball of radius $R_0>0$, and $\nu'=0,1,2,3$, the target is

$$
 \lim_{R\to\infty}\langle F,T_{0\nu'}(h_R)G\rangle
 = i\langle F,\partial_{\nu'}^{\rm all}G\rangle .
 \tag{15}
$$

Here the right derivative acts on the test in every coordinate simultaneously. The stress is prepended to the right word. [The canonical cutoff](../LEAN/aperanton/Aperanton/MultiChannelWightmanAndEMT4D.lean#L1707) is unit-integral time bump supported in $[-1,1]$ times the smooth transition at $(R+2)^2-|\mathbf x|^2$, one in space through $R+1$. [The Wick phases](../LEAN/aperanton/Aperanton/ClayCompleteJaffeWittenTarget4D.lean#L217) for 00 and 01 are $-1$ and $-i$. Conservation against [off-diagonal tests](../LEAN/aperanton/Aperanton/FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D.lean#L403) does not set the contact coefficient in (15).

**P, conditional on the indicated limit data.** Put $G=B\Omega$. For any fixed integer $R_*>4R_0+4$, locality on compact product words gives for $R\ge R_*$

$$
 \langle F,T(h_R)B\Omega\rangle =
 \underbrace{\langle F,[T(h_{R_*}),B]\Omega\rangle}_{J(F,B,\nu')}
 +\langle B^*F,T(h_R)\Omega\rangle .
 \tag{16}
$$

The difference of cutoffs is spacelike to the word, since on its support $|\mathbf x|>R_*+1$ and $|x^0|\le1$. The formula is a distributional matrix element on the word domain. It needs no norm convergence of $T(h_R)\Omega$. The [KRS argument in the library](../LEAN/aperanton/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L24187) gives vanishing of the last term **when** its full field system, one-point, conservation and trace premises are available. See also [the construction of the finite subtraction](../LEAN/aperanton/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L24488). Do not import an already complete theory to prove its inputs. Section 7.4 derives weak vacuum decay for the systems in 2908. This leaves the local identity $J=i\langle F,\partial^{\rm all}_{\nu'}G\rangle$.

**Scale test.** The [base multipliers](../LEAN/aperanton/Aperanton/FreeBaseTowerClassLayer3BReduction4D.lean#L2577) are $z_{\rm diag/off}\beta_m a_m^{-4}$. The diagonal has the [additional quarter trace term](../LEAN/aperanton/Aperanton/MultiChannelWightmanAndEMT4D.lean#L323). Scale $z_{\rm diag},z_{\rm off},z_{\rm tr}$ together by a constant $b_s>0$ and center consistently. This scales each stress row by $b_s$. It preserves the relevant positivity and growth conditions with rescaled constants, the homogeneous divergence equation, and the underlying Wilson measure and transfer exactly. The step test `stressPair` does not even contain $z_{\rm off}$. In a mixed system and its corresponding rescaled system, a word with $k$ stress occurrences gains $b_s^k$ by multilinearity. The two sides of (15) therefore acquire factors $b_s^{k_F+k_G+1}$ and $b_s^{k_F+k_G}$ respectively. The same obstruction applies before any use of (16).

When one derivative entry is nonzero, **at most one scale works**. In a nontrivial reconstruction with the scalar AF two-point behavior such an entry must exist. Otherwise all scalar compact two-test pairings have zero distributional derivative in every translation of the second test. The scalar two-point distribution is constant by translation invariance and density of product tests, and its analytic Euclidean continuation is constant, contradicting the nonzero AF singularity. This argument requires the actual scalar continuation. It is not an assertion that the universally quantified class of limits is already inhabited.

Write $D_i=i\langle F_i,\partial^{\rm all}G_i\rangle$ and $J_i$ for (16), calculated at a reference scale. With the weak vacuum estimate the exact calibration test is some $D_*\ne0$, $J_*\ne0$, $D_*/J_*\in\mathbb R_{>0}$ and **all** $J_iD_*=D_iJ_*$, including zero entries and all qualifying systems with the same scale. The unique choice is $b_s=D_*/J_*$. This removes one free scalar. Proving the common proportionality is the missing local translation statement. This refutes a deduction of the charge normalization from homogeneous bounds. It does not claim that two rescalings both satisfy all other hypotheses.

### 7.4 The vacuum term follows before imposing the contact [P from L]

**Claim.** Fix a qualifying system in §7.3. Use the schedule, tower bounds, reflection and off-diagonal Ward premises **earlier than the charge** in 2908. For any compact word vector $Y$ and every $d>0$,
$$
 |\langle Y,T_{0\nu'}(h_R)\Omega\rangle|=O_{Y,d}(R^{-d}).
 \tag{16a}
$$
This conditional result applies to the *specified* subsequence and system. It does not take a mass gap for that system as a new premise.

**Order of inference.** Fix $\eta=\nu\circ\mu$ and the [mixed limit along it](../LEAN/aperanton/Aperanton/MultiChannelGoodEventAndContinuumSynthesis4D.lean#L2083). Here is how to supply the spectral input without using (15).

1. The [row bounds in 2908](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L923) give polynomial bounds and the trace limit and combine curvature reflection with the other rows. Use [the class laws](../LEAN/aperanton/Aperanton/FreeBaseTowerClassLayer3BReduction4D.lean#L422) and the [radius, switch and reindexing argument](../LEAN/aperanton/Aperanton/IdentityCoverSpecSO4LatticeLimitCorrelatorWeld4D.lean#L1693) at lines 1693–1726, 1753–1761, 1790–1798 and 1845–1849. For a fixed list all switches eventually fire. The scaled raw channels then have the mixed lattice limit along this same $\eta$. The [reflection difference](../LEAN/aperanton/Aperanton/EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean#L487) tends to zero for each test. Thus their [cell reflection partners](../LEAN/aperanton/Aperanton/IdentityCoverClusterDischarge4D.lean#L282) have that limit too. The partner laws supply continuity, gauge invariance, exact signed reflection, time shifts, range $r_m a_m\to0$ and the per-channel subexponential bounds.
2. These are the hypotheses of [the mixed dyadic theorem](../LEAN/aperanton/Aperanton/MultiChannelGapFromColdBoxesCorrelatorWeld4D.lean#L122) with the OS data and signs of [this system](../LEAN/aperanton/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L396). Use (3) and $K(m)\ge m$. Its conclusion is the mixed OS bound at $\Delta=\log(20/17)/\ell$. Use the [GNS isometry and positive energy shell](../LEAN/aperanton/Aperanton/IdentityCoverSpecSO4LatticeLimitCorrelatorWeld4D.lean#L975) at lines 975–980, 1003–1005, 1014–1016 and 1042–1045, before forming a complete theory. The [one-point term vanishes by lattice centering](../LEAN/aperanton/Aperanton/IdentityCoverSpecSO4AndReflDischarge4D.lean#L2502). Thus a single smeared stress vector on the vacuum has energies in $[\Delta,\infty)$. The scalar gap alone would leave the orthogonal mixed channels uncontrolled.
3. For conservation, enlarge the compact support of any fixed [off-diagonal test](../LEAN/aperanton/Aperanton/ClayMillenniumSpec4D.lean#L156) slightly, keeping half its separation. On the Fréchet space of smooth functions supported in this compact set the convergent sequences of mixed lattice functionals are equicontinuous. Indeed the closed sets on which the sup of the sequence is bounded by an integer cover that space. Baire and subtraction give a neighborhood of zero on which the sequence is uniformly bounded. The symmetric test differences tend in this space to the derivatives by Taylor's formula in each seminorm. Thus one can use the moving tests in [lattice summation by parts](../LEAN/aperanton/Aperanton/MultiChannelLatticeUVAndCover4D.lean#L1582) and then the Ward premise. This gives the continuum divergence tested on the required ordered Euclidean supports. [Continuation of the divergence identity](../LEAN/aperanton/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L20437) with the system's tube and Wick phases yields the Wightman conservation law with signs $(+,-,-,-)$.

**Weak vacuum proof.** Write $h_R=\chi_0\otimes\eta_R$ with the canonical real time bump. In the $+i\omega t$ Fourier convention take a smooth function $\kappa_0$ zero through $\Delta/3$ and one from $2\Delta/3$ on. Set
$$
 \widehat b(\omega)=\frac{\kappa_0(\omega)\widehat\chi_0(\omega)}{-i\omega}.
$$
This is Schwartz, defined as zero near zero. For a fixed spatial test $d_0$, $V(g)=T_{\alpha\nu'}(g\otimes d_0)\Omega$ is continuous in $g$. For a smooth compact approximate identity $\rho_\epsilon$, covariance gives $V(g*\rho_\epsilon)=\widehat g(H)V(\rho_\epsilon)$ with energy operator $H$. By step 2 and passage to the limit, $V(\chi_0-b')=V(\bar b)=0$. This holds separately for every spatial test and tensor entry. By conservation,
$$
 T_{0\nu'}(h_R)\Omega=\sum_{i=1}^3 T_{i\nu'}(b\otimes\partial_i\eta_R)\Omega .
$$
Split $b$ into a core equal to $b$ on $|t|\le R/4$, supported in $|t|\le R/2$, and its remainder by a scaled smooth cutoff. The remainder tensored with $\partial_i\eta_R$ decays faster than every inverse power in every Schwartz seminorm. Indeed the spatial derivatives and weights cost only powers of $R$. For large $R$ the core times the spatial derivative is spacelike to every insertion of $Y$. Commute its adjoint through that word by locality. The entire conjugate test kills the vacuum, leaving only a conjugate remainder. Temperedness of each fixed word pairing now proves (16a). This proves the part of (16) often lost when replacing a charge by a commutator.

### 7.5 A fixed positive test for the entire local contact [P]

The following reduces the remaining calculation to orders two through four. It still requires a Wilson estimate. For a compact smooth test $g$ supported in a ball of radius $r_g$, a channel $\alpha$, a direction $\nu'$ and an integer $L>4r_g+4$, define on compact words
$$
 U_{\alpha\nu'}(g)=[T_{0\nu'}(h_L),\Phi_\alpha(g)],\qquad
 V_{\alpha\nu'}(g)=i\Phi_\alpha(\partial_{\nu'}g),\qquad C(g)=U_{\alpha\nu'}(g)-V_{\alpha\nu'}(g).
$$
The commutator is independent of further enlargements, by locality. Use one real compactly supported test for all systems. For a real compact smooth unit-integral $\varphi$ set
$$
 f=\sum_{n=1}^\infty 2^{-n^2}\varphi_n*\check\varphi_n,\quad
 \varphi_n(x)=2^{4n}\varphi(2^nx),\quad \check\varphi_n(x)=\varphi_n(-x).
$$
All derivatives converge uniformly with a fixed support bound. Moreover $\widehat f(p)=\sum_n2^{-n^2}|\widehat\varphi(2^{-n}p)|^2>0$ on real momentum space by continuity at zero.

**Claim.** Under §7.4, (15) on the system is equivalent to one nonnegative Gram number vanishing for each channel and direction,
$$
 \mathcal G_{\alpha\nu'}=
 \|U_{\alpha\nu'}(f)\Omega\|^2
 -2\operatorname{Re}\langle U_{\alpha\nu'}(f)\Omega,V_{\alpha\nu'}(f)\Omega\rangle
 +\|V_{\alpha\nu'}(f)\Omega\|^2=0 .
 \tag{16b}
$$
Each term uses the same boundary distributions, with the prescribed order of arguments. No independent random sampling of the two factors is implied.

**Proof.** Necessity follows from (16) and (16a) with right length one. Test on the left against each of the three words in $C(f)\Omega$. Their lengths are one and two, both admitted. The left supports can be included by increasing the common support radius in (15), leaving the local commutator unchanged.

Conversely (16b) gives $C(f)\Omega=0$. For each compact word $F$ the vector $X=C(f)^\dagger F$ pairs to zero with all words applied to $\Omega$ in an open ball spacelike to the supports of $f,h_L$, by locality. Here the dagger means the reversed adjoint word sum on the common domain. To see density, allow arbitrary translates successively from the last factor to the first. At each stage a pairing has the form $\langle B^\dagger X,U(te)D\Omega\rangle$, now with $U(te)$ the translation group for a future timelike $e$. The suffix $D$ starts with one factor supported strictly in the ball, followed by factors already free to translate. It vanishes as a pairing near zero. Positive energy gives upper half-plane holomorphy and continuity to the real axis. Reflection across the zero interval and uniqueness give zero for all $t$. Using four independent future timelike directions gives arbitrary translations by repeating the argument with previous shifts fixed. A partition of unity then treats arbitrary compact tests. Thus $X$ pairs to zero with the word domain, giving $C(f)=0$ on that domain.

The local commutator is translation covariant. For any fixed shift first enlarge the spatial plateau until its shifted collar is spacelike to the translated compact test. Replacing one translated spatial plateau by the other makes zero change. The difference of the two translated time profiles has integral zero and a compact primitive, so conservation moves the derivative to the same remote spatial collar. This also makes zero change. Thus $C$ kills every translate of $f$. For compact words $F,G$ the functional $g\mapsto\langle F,C(g)G\rangle$ is tempered. Use a smooth partition into translates of bounded cubes, taking $L=O(1+|n|)$ on cube $n\in\mathbb Z^4$. The fixed word distributions use finitely many seminorms and those of $h_L$ grow polynomially in $L$. Extra Schwartz weights on $g$ make the sum absolutely convergent. Fourier transformation of the zero convolution with the reflected test now gives zero by local division by the nowhere-zero transform on each compact momentum set. This proves $C(g)=0$ for every compact test. Leibniz on a right word with one common large $L$, followed by (16a), proves (15).

For one reference normalization write $u=U(f)\Omega$, $v=V(f)\Omega$ in a fixed channel. If $u\ne0$, the least possible squared error under real rescaling is $\|v\|^2-(\operatorname{Re}\langle u,v\rangle)^2/\|u\|^2$. The optimizing scale must be positive and common across all channels, directions and corresponding systems. If $u=0$ one needs $v=0$. A channel with nonzero $v$ exists under the nontrivial scalar hypothesis of §7.3, by the same density and translation argument. This is a concrete calibration test on four-point data. The inequality from positivity goes in the direction $\mathcal G\ge0$. Proving the reverse bound for the actual tower is still required.

### 7.6 A charge estimate stated entirely on separated Wilson fields [P]

There is a useful way to bring (16b) back to the lattice. **All adjacent Euclidean time gaps can be kept between 1 and 2**. In particular no lattice expectation at coincident insertions has to be identified with a continuum contact term. The cost is a family of explicit, signed test functions of increasing order. The estimate required on them is given below.

Fix a summand $W_n(\mathcal A,F)$ of (16b), where $n=2,3,4$, $\mathcal A$ is the ordered list of channels and $F$ is a compact smooth product test, with the [left word reversed and conjugated](../LEAN/aperanton/Aperanton/MultiChannelOSReconstruction4D.lean#L633). Use exactly the [system phases and tube bridge](../LEAN/aperanton/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L10422) and put $\omega_\mathcal A=\prod_i\mathrm{fullWickPhase4D}(\mathrm{canonicalWickPhaseInr}(\theta))(\mathcal A_i)$. Write $S_{m,n}^{\mathcal A}$ for the centered **Wilson** mixed lattice functional in [the definition of the mixed limit](../LEAN/aperanton/Aperanton/MultiChannelGoodEventAndContinuumSynthesis4D.lean#L2083), before extraction. All $n$ slots are on one torus at the same coupling.

Use indices $i=0,\ldots,n-1$, gaps $j=0,\ldots,n-2$. Let $\xi,\rho_0$ be smooth real nonnegative probability bumps supported in $(1,2)$ and $(-1,1)$ respectively. For $1\le u\le2$ use the strip map and its inverse
$$
 Z_u(w)=u\left(i+\frac2\pi\log\frac{1+iw}{1-iw}\right),
 \qquad b_u(z)=-i\tanh\!\left(\frac{\pi}{4}(z/u-i)\right).
$$
The logarithm is principal. The unit disk maps to $0<\operatorname{Im}Z<2u$. For real $w$ near zero, $Z_u(w)=iu\,q(w)$, $q(w)=1+(4/\pi)\arctan w$.

For integer $J\ge2$ and multi-index $0\le\alpha_j\le J^2$, define the following single Euclidean test. Write $y_i=(s_i,\mathbf y_i)$, $\tau_j=s_{j+1}-s_j$ and $v_j=\tau_j/q(w_j)$. Use **real** differentiation at zero,
$$
 K_{J,\alpha}(y)=
 \frac{\rho_0(s_0)}{\alpha!}\,
 \partial_w^\alpha\bigg|_{w=0}
 \left[
 \prod_j\frac{\xi(v_j)}{q(w_j)}
 \int_{\mathbb R^n} F((t_i,\mathbf y_i)_i)
 \prod_j b_{v_j}(t_{j+1}-t_j+i/J)^{\alpha_j}\,d^nt
 \right].
 \tag{16c}
$$
Interpret a factor as zero wherever its bump vanishes, with smooth extension outside a neighborhood of the bump support. The support after differentiation has every $\tau_j\in[1,2]$, bounded initial time and spatial coordinates in the projection of the support of $F$. This compact support bound is independent of $J$. Keep $J$ fixed in taking each lattice limit.

**Recovery formula.** For any qualifying system and its actual extraction $\eta=\nu\circ\mu$,
$$
 W_n(\mathcal A,F)=\lim_{J\to\infty}\lim_{k\to\infty}
 \omega_\mathcal A\sum_{0\le\alpha_j\le J^2}
 S_{\eta(k),n}^{\mathcal A}(K_{J,\alpha}).
 \tag{16d}
$$

**Proof.** The inner limit exists term by term. Before differentiating for real $w$ near zero, use the bridge on strictly ordered supports. Change from $s_i$ to $s_0$ and gaps, then set $\tau_j=u_jq(w_j)$. The Jacobians cancel all $1/q(w_j)$. Integrate $\rho_0$ to one. Now the only $w$-dependence is in the continued kernel with time gaps $Z_{u_j}(w_j)$ and spatial gaps $\mathbf y_{j+1}-\mathbf y_j$. Thus differentiation in (16c) extracts its Taylor coefficients. Everything here is on a compact subset of the tube, so passage through the integrals is justified. The weights multiplying the coefficients are the corresponding monomials in $b_{u_j}(t_{j+1}-t_j+i/J)$. Hence the sum evaluates a rectangular Taylor truncation, averaged over the $u_j$ with density $\prod_j\xi(u_j)$.

For bounded real $t$ and $u\in[1,2]$,
$$
 1-|b_u(t+i/J)|^2
 =\frac{2\sin(\pi/(2Ju))}{\cosh(\pi t/(2u))+\sin(\pi/(2Ju))}
 \ \ge c_F/J
$$
for a fixed $c_F>0$ determined by the compact support. Decrease $c_F$ to at most one. On the polydisk of radius $1-c_F/(4J)$ the imaginary time gaps are bounded above by four and below by $c'/J$, since the extreme arguments of $(1+iw)/(1-iw)$ at radius $r$ are $\pm2\arctan r$. Real parts are $O(1+\log J)$. The [bounded imaginary part estimate](../LEAN/aperanton/Aperanton/OffDiagTubePolyBoundAndLocality4D.lean#L66) therefore bounds the kernel by a polynomial in $J$ for this fixed system and list. Cauchy estimates followed by geometric summation bound the omitted terms by a polynomial times $e^{-c''J}$, since the evaluation radii are at most $1-c_F/(2J)$. The exact value at those arguments is independent of $u_j$. It has precisely the [forward shifts](../LEAN/aperanton/Aperanton/ClayMillenniumSpec4D.lean#L1200) $+i/J$ in every time gap. Its pairing tends to [the specified boundary distribution](../LEAN/aperanton/Aperanton/MultiChannelWightmanAndEMT4D.lean#L1174). This proves (16d).

For precision, let the three words be $(T(h_L)\Phi_\alpha(f),\,\Phi_\alpha(f)T(h_L),\,\Phi_\alpha(\partial_{\nu'}f))$ with coefficients $c=(1,-1,-i)$. Form $G_{m,J}$ by replacing every one of their nine inner products in $\sum_{a,b}\bar c_a c_b\langle a\Omega,b\Omega\rangle$ by the finite expression on the right of (16d) at rung $m$. No assumption of finite-lattice positivity of this signed sum is used. One **sufficient Wilson input** for all the prescribed limits is, for each $\alpha,\nu'$,
$$
 \liminf_{J\to\infty}\ \limsup_{m\to\infty}\operatorname{Re}G_{m,J}\le0 .
 \tag{16e}
$$
Indeed the inner limit along each qualifying extraction is bounded above by the inner limsup, while the outer limit along that extraction exists and equals the nonnegative (16b). The full-sequence version can be stronger than necessary. The exact extracted version uses equality to zero after the two limits of (16d).

This is a test of normalized Wilson moments of order at most four at fixed positive Euclidean separations. Its construction uses neither an inverse mass inferred from the target nor Wilson samples at complex coupling. The Taylor argument bounds an error **after** convergence on fixed tests. The norms of the tests in (16c) can be very large. Neither absolute term bounds nor interchanging $m,J$ is justified. I do not have (16e).

### 7.7 The normalized generators on the actual Wilson torus [P]

There is a more direct calculation. It avoids the growing Taylor tests altogether. We can construct a **translation charge** and prove all its separated matrix elements with no stress ansatz. The remaining question for 2908 is its identification with the integral of a particular **local** field. I give an exact comparison for that question in §7.8.

Fix the mixed list, with nonempty left and right parts, and smooth compact Euclidean tests on the two parts, supported compactly inside the strictly time-ordered region including within each word, with a fixed open gap between the words. Work at the actual $\beta_m$, mesh $a=a_m$, and side $L=L_m$ of §1.2. Use (5) with $S=P=L$ and normalize
$$
 U=\mathcal T/\lambda,\qquad \Pi=|f\rangle\langle f|,\qquad
 H=-a^{-1}\log U,\qquad D_0=-H,\qquad D_j=a^{-1}\log V_j\quad (1\le j\le3).
 \tag{16f}
$$
Use the spectral logarithm on $(\ker U)^\perp$, extended by zero on $\ker U$. Only the bounded multiplier $U^h\log U$ for $h>0$ is used. Here $V_j$ is the unitary translating a spatial insertion by one site in direction $+j$ under conjugation. Explicitly, if $\tau_j$ acts on a slice by shifting configurations forward, $V_j\psi(X)=\psi(\tau_j^{-1}X)$. Spatial invariance gives $V_j U=UV_j$ and $V_j f=f$. Use the branch $-\pi<\arg\le\pi$. The spatial operators are skew-adjoint. Time evolution here is Euclidean and $D_0$ is nonpositive.

With $B,C$ the two word kernels, write the mixed expectation and the insertion as
$$
 \frac{\operatorname{Tr}(B U^h C U^b)}{F_L},\qquad
 \mathcal D_{m,\nu'}(B,C)=
 \frac{\operatorname{Tr}(B U^h D_{\nu'} C U^b)}{F_L}.
 \tag{16g}
$$
Take fixed slabs containing the supports with extra room. The forward gap has $h\ge c_0/a$ for some $c_0>0$, and the outside gap has $b=L-O(1/a)$. To form each word kernel, integrate the time links and interior slices over that slab with all the fields present, dividing by $\lambda$ per step as for $U$. There is no change to the conditional law within a slab. Site sums are weighted by the integrals of the tests over the [actual floor cells](../LEAN/aperanton/Aperanton/LatticeSchwingerO4.lean#L646). The [channel laws](../LEAN/aperanton/Aperanton/MultiChannelWightmanAndEMT4D.lean#L665) give translation covariance and locality. The ranges in physical units tend to zero, so the padding fits. The block with a bounded insertion of size $M_0'$ over $w$ steps is dominated in kernel absolute value by $M_0' U^w$, and hence in operator norm by $M_0'$. For this fixed list one may take
$$
 \|B\|\,\|C\|\le M_m\le C_1 a^{-p}
$$
for some $p$ and constant depending on test $L^1$ norms. Indeed the [absolute weighted row sums](../LEAN/aperanton/Aperanton/IdentityCoverFullLayer3BWeldAndWeibullGram4D.lean#L179) absorb the matrix dimensions to the power of the length, finite curvature permutations cost constants, and centering costs at most twice a supremum. The scalar factor is bounded by a power of $a^{-1}$ on (3). The same argument works with any fixed derivatives of the tests. There is no volume factor from the cell integrals.

**Theorem.** Assume (3) and these earlier row and geometry bounds. Along every qualifying mixed extraction, with $g$ the right test and $f_{\rm L}$ the left test,
$$
 \lim_m\mathcal D_{m,\nu'}(B,C)
   =-S_{\rm mix}(f_{\rm L}\otimes\partial_{\nu'}^{\rm all} g).
 \tag{16h}
$$
The limit in this display is along that extraction. No conservation, charge hypothesis, continuum gap or expansion is needed for this computation. It applies in particular to every list used to test the contact.

**Proof, including the return around the torus.** At fixed $m$, (2) at the same coupling starts at $1/80$. By (5), with $k=K(m)$,
$$
 \|U^q-\Pi\|_1=F_q-1\le
 E_m:=\exp\!\left[\frac5{32}\left(\frac2{25}\right)^{2^k}\right]-1
 \quad(q\ge L/2),\qquad 1\le F_L\le1+E_m .
 \tag{16i}
$$
Here $\|\cdot\|_1$ denotes trace norm. The spatial side for this use of (5) is exactly $2(2^kN_m)$. Since $k\ge m$, $E_m$ beats every power of $a$. This is where the original cold hypothesis enters.

First use the forward difference $a^{-1}(W-I)$ with $W=U$ for time or $V_j$ for space. Displacing the whole right word forward $l$ sites in time changes $U^h,C,U^b$ to $U^{h+l},C,U^{b-l}$. Displacing it in space changes $C$ to $V_j^l C V_j^{-l}$. These identities are exact before any cold estimate, for fixed nonnegative $l$ and all sufficiently large $m$. Keep $F_L$ in both fractions. For time, moving just the forward gap and omitting the return change costs at most $M_m E_m$, since $U^{b-l}-U^b\ge0$ has trace at most $E_m$. For space the omitted inverse translation costs at most $2M_m E_m$, since $(V_j^{-l}-I)\Pi=0$. Thus a single difference has error at most $2 M_m E_m/a$. This calculation would fail for an unnormalized transfer with an uncancelled power of its top eigenvalue.

In the unmodified periodic expectation a forward displacement of the word replaces $g(y)$ by $g(y-la e_{\nu'}^{\rm all})$, exactly by the cell rule. The first divided difference of the tests tends to $-\partial_{\nu'}^{\rm all}g$ in compact smooth topology. Every fixed higher difference divided by just **one** $a$ tends to zero. Mixed convergence along the extraction and the uniform boundedness argument in §7.4 justify the moving tests. Consequently (16h) holds with $\log W$ replaced by
$$
 P_r(W)=\sum_{d=1}^r (-1)^{d+1}(W-I)^d/d
$$
for any fixed $r\ge1$. The finitely many return errors are negligible.

Now choose $r>p$. For $0<t\le1$,
$$
 t^h|\log t-P_r(t)|
 \le\frac{t^{h-1}(1-t)^{r+1}}{r+1}
 \le\frac1{r+1}\left(\frac{r+1}{h+r}\right)^{r+1}.
$$
This follows by summing the scalar series and maximizing. Thus the time remainder in (16g) is $O(a^{r-p})$ since $F_b/F_L\le1+E_m$. On the unit circle $\log z-P_r(z)=(z-1)^{r+1} b_r(z)$ for a bounded Borel function $b_r$. Replace $U^b$ by $\Pi$ at cost $O_r(M_m E_m/a)$. Now
$$
 (V_j-I)^{r+1}C f
   =\sum_{l=0}^{r+1}(-1)^{r+1-l}\binom{r+1}l V_j^l C V_j^{-l} f .
$$
This replaces the test by a difference of $L^1$ norm at most $a^{r+1}\|(\partial_j^{\rm all})^{r+1}g\|_1$. The same block bound gives $O_r(a^{r-p})$ after division by $a$. This proves (16h) for both logarithms. In particular the branch at the end of the spatial momentum interval does not affect these limits.

### 7.8 What remains to identify the prescribed stress [P, C]

For a fixed qualifying system with the earlier premises of §7.4, the following comparison is **necessary and sufficient** for (15). Use only left lengths **one and two**, right length **one**, and all channel choices at those lengths. Take product tests as in §7.7 with successive Euclidean times strictly ordered, including a smooth real unit-mass time test $\xi_*$ in the gap. One can restrict all adjacent time gaps, including the two new ones, to $(1,2)$. Let $\mathcal S_{m,\nu',R}$ be the mixed Wilson moment with the **prescribed tower** stress $0\nu'$ inserted against $\xi_*\otimes\eta_R$ between the words. Then the comparison is
$$
 \lim_{R\to\infty}\lim_{m\ {\rm along\ extraction}}
 \left(\mathcal S_{m,\nu',R}-\mathcal D_{m,\nu'}(B,C)\right)=0 .
 \tag{16j}
$$
Each spatial cutoff is held fixed at the lattice limit. For a full-sequence sufficient test take $\liminf_R\limsup_m$ of the absolute value and require zero for each fixed list and test. The limits in the extracted version exist by the argument below. This comparison has ordinary smooth tests, a fixed number of fields, and an explicit generator on the *same Wilson slice*. It involves neither analytic samples nor large derivatives of the lattice data.

**Proof of the bridge.** Smear the spatial variables of the external fields in compact smooth tests and the stress spatial variable in $\eta_R$. Keep all real times as distribution variables. In the Wightman ordering left, stress, right, these distributions have a limit in tempered distributions as $R\to\infty$. Here are the details needed for using the limit at positive Euclidean separations.

* On compact time supports, commute the stress past the right word. In the commutator its spatial radius can be frozen above a constant times one plus the largest absolute time and spatial support radius. This is locality, as in (16). The vacuum term tends to zero by the proof of (16a) with an arbitrary smooth compact time profile in place of $\chi_0$. Its time integral need not be one. In the commutator only that integral matters. A zero-integral profile has a compact primitive, and conservation leaves a spatial derivative on a spacelike collar.
* The convergence extends to Schwartz tests with a uniform finite-seminorm bound. Partition the time variables into unit boxes about integer translates $n$. If $R\le C(1+|n|)$, use temperedness directly, since the spatial test costs only a polynomial in $R$. Otherwise freeze the commutator at that radius and apply the core and remainder proof of (16a) to the vacuum term. The time Fourier multiplier there is smooth with polynomially bounded derivatives. For a profile on the translated unit interval its Schwartz seminorms after this operation cost only powers of $1+|n|$ and a fixed finite number of test derivatives. In the core argument take $C$ large enough for spacelike separation. The resulting bounds are polynomial in $1+|n|$, uniformly in $R$. They extend from products to a test on each box by a Fourier series on a larger box with fixed smooth cutoffs equal to one on the smaller box. Integration by parts in the series coefficients more times than the sum of the derivative orders plus the dimension gives absolute convergence. Summing the boxes with extra Schwartz weights proves the assertion.
* Time translation invariance reduces to successive real time differences. In the convention $e^{iEt}$ each gap energy is nonnegative by the positive-energy spectral condition, including before taking $R\to\infty$. To see this at each cut, translate all fields of the suffix by the same real time $t$, changing exactly that gap. For compact product tests the pairing is $\langle X,U_{\rm time}(t)Y\rangle$ with nonnegative spectrum. Integrate against any Schwartz test annihilating the nonnegative energies. By continuity and density of compact products the resulting gap Fourier multiplier kills the entire distribution. Intersect these statements over the cuts. The support condition survives the distribution limit. Multiplication on that orthant by $\exp(-\sum E_i \tau_i)$, $\tau_i>0$, gives the holomorphic continuation at positive imaginary gaps. For precision, extend the multiplier by a smooth cutoff in each $E_i$ equal to one above $-1$ and zero below $-2$. Including $e^{i\sum E_i t_i}$ this gives Schwartz tests varying continuously on compact subsets of the product of upper half-planes. Hence the continued kernels converge there, locally uniformly. They are the continuations in §7.6 by the spectral representation, or by Fourier transformation of the Cauchy–Riemann equations on each compact frequency set with the given distributional boundary. Indeed $\partial_{\tau_i}\widehat W_\tau=-E_i\widehat W_\tau$ implies that $e^{E\cdot\tau}\widehat W_\tau$ is constant on each compact frequency set as the gaps vary. The [common-shift limit](../LEAN/aperanton/Aperanton/MultiChannelWightmanAndEMT4D.lean#L1186) determines that constant. The stress spatial support was compact for each finite $R$.

For (15), the continued right side is the continuation of $-i$ times the simultaneous derivative of the **kernel** in the right slots, independent of the extra stress time. In space, division by the stress phase $-i$ gives the Euclidean derivative with positive sign. In time $\partial_{t}=i^{-1}\partial_{\tau}$ at imaginary time, and division by the phase $-1$ again gives the positive derivative. The other channel phases cancel. Integrating by parts gives exactly the minus sign on the test in (16h). The stress time profile integrates to one. This proves necessity of (16j).

Conversely the comparison identifies the two continued distributions on an open set of ordered imaginary gaps. Unit-mass bumps in arbitrarily small time intervals suffice by concentration at positive separations. Uniqueness in each complex gap successively gives equality on the product of upper half-planes, hence of the real boundary values. Products of spatial and time tests suffice by the same compact Fourier expansion argument. This gives (15) at the indicated short lengths. Testing with the three words of §7.5 yields (16b), and its sufficiency proves (15) for the whole domain.

**Remaining estimate.** Formula (16h) constructs the generator, including its scale. It does not identify that generator with the local plaquette combinations. In (16j) the left insertion contains the diagonal sign change, the quarter trace term and the common tower multipliers. Its comparison with (16f) is the missing Wilson charge estimate. Positivity cannot identify the scale, by §7.3. An arbitrary replacement of the stress channel by (16f) is excluded by the definition in 2908.

## 8. A forced limit from the expansion

### 8.1 What the remainder actually says [L]

[`ExpansionConjunctsOfTheTowerAtScheduleLimitHyp`, lines 658–790](../LEAN/aperanton/Aperanton/FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D.lean#L658) has the same scalar antecedents as §7.3. For **each** qualifying scalar limit one obtains one $r_*>0$, exponents $M_q$ with [`M₀ ≥ −5` and $M_q\to+\infty$](../LEAN/aperanton/Aperanton/MultiChannelWightmanAndEMT4D.lean#L2068), and coefficient data. No linear rate in $q$ is required. In particular the following indices have different roles.

* For each pair of tags $A,B$ and order $q$ the $q$ basis channels $C_k$ and coefficient functions $w_k(z)$ are fixed before the spectator list, positions and lattice rung. The identity coefficient $I_{AB}(z)$ is independent of $q$. For scalar–scalar it is the prescribed radial two-point function of that limit. Otherwise it is part of the data. At $0<r=|z|\le r_*$,
  $|w_k(z)|\le A_k r^{\dim C_k-8}(1+|\log r|)^{p_k}$.
  [The grading](../LEAN/aperanton/Aperanton/MultiChannelWightmanAndEMT4D.lean#L207) is four on tags and $4\max(1,\mathrm{length})$ above them.
* For fixed spectator channels $\Gamma$ of length $n$, centre $x_0$, separation $\delta>0$, packet ball radius $R_{\rm pkt}>0$, $0<r\le\min(r_*,\delta/2)$ and $0<4\rho\le r$, require $\rho\le r^{\lceil\max(0,M_q)\rceil+9}$. First two points are within $\rho$ of $x_0\pm z/2$. Spectators are $\delta$ away from the centre and one another. All points satisfy the $r/2$ shell and both ball bounds $R_{\rm pkt},L_m a_m/4$.
* There is an error $\epsilon_m\to0$ after fixing these data, **eventually on the full sequence of rungs $m$**, uniformly over the allowed positions. The coefficient of $r^{M_q}$ may depend on $A,B,q,n,\Gamma,x_0,\delta$, and is independent of $z,\rho,R_{\rm pkt},m$. With $C_m$ denoting the normalized centered [site correlations](../LEAN/aperanton/Aperanton/ClayCompleteJaffeWittenTarget4D.lean#L704) and $y$ the spectators, the inequality is

$$
 \left| C_m(A,x;B,x';\Gamma,y)-I_{AB}(z) C_m(\Gamma,y)
 -\sum_{k<q} w_k(z) C_m(C_k,x-z/2;\Gamma,y)\right|
 \le C_+ r^{M_q}+|\epsilon_m|.
 \tag{17}
$$

The basis insertion is $x-z/2$ with $x$ the actual first point. The error onset may depend on $z$. Using $z=z_m$ before taking the tail at fixed $z$ would reverse two quantifiers.

### 8.2 A restriction on the allowed stress renormalizations [P]

**Theorem.** Suppose the numerical schedule has the stated form, the stress hypothesis `h1` of 2908 holds, $z_{\rm off}(m)\ge z_{\rm lo}>0$, and there is one instance of the expansion data satisfying (17) for the stress 01 pair, even just at $n=q=0$. Then

$$
 z_{\rm off}(m)\longrightarrow z_\infty\in(0,\infty),\qquad
 r_j^8 I_{01,01}(r_j e_0)\longrightarrow-\frac{3z_\infty^2}{8\pi^4}
 \tag{18}
$$

along $r_j=2t_j a_j$ for the sufficiently late good windows of `h1`. The sign is Euclidean. This theorem requires no mass gap. Nonvacuity of the expansion instance is essential when applying it to the implication in 2908.

**Proof.** For $n=0$, the empty product has expectation one. For every higher order the single inserted centered channel has expectation zero, by translation invariance and the definition of [`centredShiftScale`](../LEAN/aperanton/Aperanton/RescaledOffDiagShellBound4D.lean#L521). In particular the $q=0$ identity has no adjustable basis term. Use the late good windows of §7.1. Write $x_j=(t_j a_j e_0,-t_j a_j e_0)$, $e_0$ here the time unit vector. Since $t_j^{300}\le\beta_j=O(j)$ while $a_j=\ell/(M2^j)$, $r_j\to0$. The two [cell indices](../LEAN/aperanton/Aperanton/LatticeSchwingerO4.lean#L646) have gap $-2t_j e_0$, in the required window and cone.

Let $S_m(x)$ be the unmultiplied [`stressPair`](../LEAN/aperanton/Aperanton/FloorsOfTheReflectedPairsOfThePseudoscalarAndStressFieldsOfSU2FromACarry4D.lean#L575), including $\beta_m^2 a_m^{-8}$. The off-diagonal mean is zero as used [at lines 538–545](../LEAN/aperanton/Aperanton/FloorsOfTheReflectedPairsOfThePseudoscalarAndStressFieldsOfSU2FromACarry4D.lean#L538). The [off-diagonal sign is unchanged](../LEAN/aperanton/Aperanton/LatticeStressFieldWithTheSignOfItsDiagonalComponentsChanged4D.lean#L151). The [window law](../LEAN/aperanton/Aperanton/LawsOfThePseudoscalarFieldAndOfAStressComponentOfSU2AtTheScaleOfTheLattice4D.lean#L522) and [its axial value](../LEAN/aperanton/Aperanton/LawsOfThePseudoscalarFieldAndOfAStressComponentOfSU2AtTheScaleOfTheLattice4D.lean#L369) give

$$
 r_j^8 S_j(x_j)\longrightarrow -3/(8\pi^4).
$$

Indeed $r_j^8 a_j^{-8}=(2t_j)^8$ is exactly the fourth power of the squared cell norm. For each good $j$ the relative-step inequalities at this **fixed** $x_j$ imply
$$
 |S_m(x_j)|\le e^{\sigma_j}|S_j(x_j)|,\qquad
 \sum_{m\ge j}|S_{m+1}(x_j)-S_m(x_j)|
 \le \sigma_j e^{\sigma_j}|S_j(x_j)|.
$$
Hence $S_m(x_j)\to s_j$ as $m\to\infty$ and $r_j^8s_j\to-3/(8\pi^4)$ as $j$ runs through the good windows. In particular $s_j\ne0$ eventually.

After the switch, the lattice pair in (17) is exactly $z_{\rm off}(m)^2 S_m(x_j)$ by the multipliers, mean zero and cancellation of $a_m^4$ with $a_m^{-4}$. Take $x_0=0$, $\delta=1$, $R_{\rm pkt}=2$ and any sufficiently small allowed $\rho>0$ for each $z=r_j e_0$. The exact centres obey all packet conditions for late $j$ and then late $m$. Thus with **one** finite $C_+$,

$$
 \limsup_{m\to\infty}
 |z_{\rm off}(m)^2 S_m(x_j)-I_{01,01}(r_j e_0)|\le C_+r_j^{M_0}.
$$

One fixed late $j$ already bounds $z_{\rm off}(m)$ eventually. Any two cluster values $u,v$ of its square satisfy $|u-v||s_j|\le2C_+r_j^{M_0}$ for every late good $j$. Multiplying by $r_j^8$ and using $8+M_0\ge3$ forces $u=v$. Positivity bounded away from zero gives the claimed limit, and the same inequality gives the coefficient in (18). This proves the theorem.

**Counterexample to free tuning.** The sequence $z_{\rm off}(2j)=1,\ z_{\rm off}(2j+1)=2$ fulfills positivity, the uniform lower bound and the polynomial bound. It leaves the bare stress pair of `h1` unchanged. Under `h1` it makes (17) impossible for **every** identity function, even with arbitrary further curvature entries. Taking just even $m$ would hide the error. This is a source-specific incompatibility of those choices. A convergent multiplier passes this necessary test only.

### 8.3 Two further tests with no adjustable spectators [P]

For any two qualifying scalar limits on the same data, their scalar radial functions at small $r$ differ by $O(r^b)$ for **every** fixed $b>0$. Use empty spectators in both instances, choose a sufficiently large order separately in each, then compare to the same full-sequence lattice values at exact centres. Equality of leading AF coefficients is much weaker. The bound does not prove equality of the functions.

For fixed tags and order $q$, choose finitely many displacements of length $r$ as columns and finitely many allowed spectator configurations as rows, using exact centres. Subtract the identity term of (17) in each entry. For a matrix with $a$ rows and $b$ columns, $a,b>q$, the $(q+1)$st singular value must satisfy

$$
 \limsup_{m\to\infty}s_{q+1}\le\sqrt{ab}\,(\max_i C_{+,i})\, r^{M_q}.
$$

Indeed the residual matrix before errors factors through $q$ columns of spectator correlations with insertion exactly at the common centre, and the errors have the displayed Frobenius bound. Finite choices let the onsets be combined at each fixed $r$. A fit with basis or coefficients chosen separately after seeing a spectator row has no such implication. Proving this rank test alone would still leave realization by the **specified channels**, their engineering bounds, and the uniform packet error.

### 8.4 The scalar pair with no spectators, at every order [P from L]

Here a part of (17) can be **proved**, including its full-sequence quantifier. Assume the numerical schedule conditions, the scalar steps in [the layer hypothesis](../LEAN/aperanton/Aperanton/CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D.lean#L483) and any qualifying scalar limit. Let $G(r)$ be that limit's specified radial function. For scalar–scalar and $n=0$ the inequality (17) holds for every allowed sequence of exponents, independent of the basis, with the identity term $G(r)$. Moreover all such qualifying radial functions for these data coincide on $r>0$.

**Proof.** Write $u_m(x)$ for [the actual torus pair](../LEAN/aperanton/Aperanton/TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D.lean#L254). The [scalar raw identity](../LEAN/aperanton/Aperanton/FloorsOfTheWordAndLoopChannelsFromTheScalarChannelByZeroOrOneFiniteRenormalization4D.lean#L835) and $c_R=4$ identify it with the scaled scalar pair after the switch. [TwoPointStepsBeyondReach](../LEAN/aperanton/Aperanton/CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D.lean#L610) uses monotone $t_j\to\infty$, eventually $(8t_j)^{300}\le\beta_j$, and **every sufficiently late** window $W_j$ of pairs with cell gap $d_j$ in the sup norm satisfying $t_j\le d_j$ and $d_j+1\le8t_j$.

The [reach estimate and its proof](../LEAN/aperanton/Aperanton/LimitOfTheTwoPointFunctionOfSU2AlongTheRungsFromItsStepsBeyondTheReachOfItsLaw4D.lean#L243) at lines 243–301 work uniformly on $W_j$. Indeed if at $j+d$ a pair with gap at least two at $j$ remains in reach, then $d\log2\le\log(1/a_j)$. Thus fix an integer $D_j>\log(1/a_j)/\log2$ and put $J=j+D_j$. All steps from $J$ satisfy the relative inequalities there. At fixed $J$ there are finitely many site pairs with finite values, bounded in absolute value by $B_j$. Write $e_{jk}$ for the nonnegative step errors with total at most $\sigma_j$. Iterating the multiplicative bound $1+e_{jk}\le e^{e_{jk}}$ and summing differences gives
$$
 \sup_{x\in W_j}|u_l(x)-u_m(x)|
 \le B_j e^{\sigma_j}\sum_{k\ge m} e_{jk}\longrightarrow0
 \qquad(l\ge m\ge J).
 \tag{19}
$$
No uniformity in $j$ is needed at this step.

For a small positive $d=\|x_1-x_0\|_\infty$ choose the first late $j$ with $t_ja_j\le d/2$. Such $j$ exists since $\beta_j=O(j)$ and $a_j$ halves. Shrink the initial radius so that the preceding level is still late. By monotonicity of $t_j$ we have $d/4<t_j a_j\le d/2$. The gap in lattice units therefore lies between $2t_j$ and $4t_j$ before rounding. The rounding error is less than one. A whole neighborhood lies in $W_j$. On a closed interval of sufficiently small positive separations only finitely many $j$ are needed. This proves the uniform Cauchy estimate there.

To identify the limit including grid boundaries, fix $m$ and a point of such a neighborhood. Take nonnegative smooth unit-mass tests concentrating at that point from **inside the same cell of level $m$** in both slots. On each support $u_m$ is constant by [the cell integral](../LEAN/aperanton/Aperanton/LatticeSchwingerO4.lean#L699). Hold the test fixed and send $l$ along the qualifying subsequence in (19). The [radial limit theorem](../LEAN/aperanton/Aperanton/RadialTwoPointAndStressWard4D.lean#L646) gives the pairing with $G(|x_0-x_1|)$. Now concentrate the tests using continuity. This proves the same estimate for $|u_m(x)-G(|x_0-x_1|)|$ at each point with the same bound. It proves uniform convergence on each of those shells. Uniqueness first follows on a nonempty interval and then everywhere by [real analyticity on the imaginary time ray](../LEAN/aperanton/Aperanton/RadialTwoPointAndStressWard4D.lean#L95).

Reflection positivity on the difference of spatially coincident packets at times $s/2,t/2>0$ gives $G(s)+G(t)\ge2G((s+t)/2)$ by concentration, hence convexity. The scalar AF inequality at exact centres gives $|G(r)|\le C r^{-8}$ for small positive $r$. Secant slopes to $r/4$ and $2r$ bound the Lipschitz constant on $[r/2,3r/2]$ by $C' r^{-9}$. Take $r_*$ small enough for all these estimates. The allowed displacements have
$$
 |G(|x-x'|)-G(r)|\le 2 C'\rho r^{-9}\le2 C' r^{M_q}.
$$
The other error is the uniform shell error at fixed $r$, which tends to zero by (19). The empty correlation is one and every single basis insertion has zero mean by centering. This proves the asserted case of (17). Neither the frequently good stress windows nor an isolated good scalar window could justify the shell covering.

### 8.5 A second forced normalization, with the sign retained [P]

Use the tower in 2908 after the switches. Denote the scaled pseudoscalar by $P$ and set $Q_c=Q_{0123}+Q_{0231}+Q_{0312}$ for the three scaled curvature tags. At every such rung and integer $n$,
$$
 E\!\left[ Q_c(0)\frac{P(ne_0)+P(-ne_0)}2\right]
   =24\,\zeta_p(m)\,E[P(0)P(ne_0)] .
 \tag{20}
$$

**Proof.** By the [four-kind row formulas](../LEAN/aperanton/Aperanton/RowsOfTheTowerWithFourKindsAtTheTwoTagsOfTheDifferenceOfCurvatureComponents4D.lean#L386), the cyclic sum gets $\zeta_W$ from the diagonal and $\zeta_p-\zeta_W$ from the three mean rows, with common $a_m^{-4}$. [Further mixing vanishes here](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L356). The [raw bilinear identity](../LEAN/aperanton/Aperanton/LawOfTheDifferenceOfTwoCurvatureComponentsOfSU2AtTheScaleOfTheLattice4D.lean#L150) gives twice the corner dual density $D_0$ at the base corner, since the second term reverses plane $13$. Thus $Q_c$ is $2\zeta_p a_m^{-4}$ times that corner density centred. On the other hand $P=a_m^{-4}\sum_{\epsilon}D_\epsilon/192$ by [the sixteen corners and $96\chi(1)$](../LEAN/aperanton/Aperanton/GaugeCurvatureDualAndStress4D.lean#L1011) and the [pseudoscalar multiplier](../LEAN/aperanton/Aperanton/OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean#L883).

By [axis flips on the corners](../LEAN/aperanton/Aperanton/GaugeCurvatureDualAndStress4D.lean#L747), [pseudoscalar parity](../LEAN/aperanton/Aperanton/GaugeCurvatureDualAndStress4D.lean#L1246) and [Wilson invariance](../LEAN/aperanton/Aperanton/WilsonLatticeGroup4D.lean#L725), pairing $D_\epsilon$ with the displayed symmetric average gives the same result for all corners. Both factors acquire the same sign. The common base shift disappears by translation and a time flip only interchanges the two terms. The mean subtraction vanishes against $P$. For the $P,P$ pair the two signs of the displacement agree by translation and exchange. Therefore the factor is $2\cdot192/16=24$. This proof does not equate a single corner with the averaged density as a field.

Assume the pseudoscalar steps `h0` and (17) for a qualifying scalar limit. Take the good windows for `h0` and $r_j=2t_j a_j$. Use exact opposite centres $\pm r_j e_0/2$, first in one order and then the other, keeping the channel order fixed. Their separation in lattice units at any $m\ge j$ is $2^{m-j}2t_j$. By [the pseudoscalar law](../LEAN/aperanton/Aperanton/LawsOfThePseudoscalarFieldAndOfAStressComponentOfSU2AtTheScaleOfTheLattice4D.lean#L501) and the same summation as in §8.2, the [pseudoscalar pair](../LEAN/aperanton/Aperanton/FloorsOfTheReflectedPairsOfThePseudoscalarAndStressFieldsOfSU2FromACarry4D.lean#L562) has a limit $p_j$ with $\beta_j^2r_j^8 p_j\to-1/(4\pi^4)$. Let $I_c(r)$ be the sum of the three curvature–pseudoscalar identity coefficients averaged over displacements $\pm re_0$. By (20) and the empty-spectator order zero bound,
$$
 \limsup_m |24\zeta_p(m)\,\mathrm{pseudoPair}_m(r_j)-I_c(r_j)|\le C r_j^{M_0}.
$$
One fixed late good $j$ bounds $\zeta_p(m)$ eventually. Two cluster values differ by at most $2C r_j^{M_0}/(24|p_j|)$, tending to zero since $\beta_j^2 r_j^{8+M_0}\to0$ on the actual scaling. Hence
$$
 \zeta_p(m)\to\zeta_\infty\in\mathbb R,\qquad
 \beta_j^2 r_j^8 I_c(r_j)\to -6\zeta_\infty/\pi^4 .
 \tag{21}
$$
This recovers the **sign** as well. Alternation of $+1,-1$ in the freely selected $\zeta_p$ passes the size test and is incompatible with these hypotheses even with constant $z_{\rm off}$. No common good windows for `h0` and `h1` were used.

## 9. What would close the remaining steps

| Input | A concrete remaining lemma | What the obstructions exclude |
|---|---|---|
| Cold schedule | On every late reference band find one $t_j$ and even $n_j\le C2^j$ with the total conditional affinity cost (10) below $1-e^{-31/200}$, or meet (4) by another phase. | Arbitrary sides, just one open line, bounded-step trace smallness, or dropping the low-cutoff losses separately. |
| Projected comparison | Bound the unresolved conditional affinity in (13l), the signed strip response (13h) or a sufficient signed sum for a reachable growing terminal. | The all-side guarantee begins too late. Bounded terminals fail, and near-Haar long wires can miss the full swap cost. |
| Transfer approximation | Prove $\widehat A_D<.154$ with the explicit all-face cutoff (7i) on the phase and sides of (4), or pay the actual signed loss (7d) by a finer bound. | Treating ordered histories as probabilities, using a one-mark law for every step, or ignoring the square in $p$. |
| Annulus | Prove (14) on one high-probability event for the whole sign and radius family, with the oscillation moment on that event. | Separate marginal signs, changing the normalizer, or treating a deterministic filling as a frequent raw boundary. |
| Charge | Identify the local stress with the normalized transfer generators by (16j), or prove (16e) or (16b) with a single tower scale. | Ward conservation off the diagonal or a homogeneous estimate alone. |
| Expansion | Produce the common basis and bounds of (17) for the remaining tag pairs and spectators with full-sequence errors at each fixed separation. | Subsequence fits, arbitrary alternating stress factors and individual spectator fits. |
| Remaining tower and group inputs | Supply the cover and three pair steps, reflection at curvature, rotation and Ward on the same data. Address other groups separately. | Inferring these from an SU(2) box or from the existence of free parameters. |

**Controls on scope.** The trace and affinity identities also work for positive transfers of other groups. In four-dimensional U(1) they do not give the needed size rate. For four-dimensional $\mathbb Z_2$ and $Q_8$ finite harmonic sets invalidate the unbounded-spin argument. For SO(3) the defining SU(2) trace does not descend. For SU(5) the quaternion ball, two-dimensional fundamental trace and one-link Fourier formulas do not apply as written. In five-dimensional SU(2) the cube-filling theorem stops at four axes, the face count and slice power change, and (3) has not been justified there. A massless free Gaussian has a positive transfer on regularized finite volumes without a uniform positive physical rate. None of these controls has been used to infer the phase of the SU(2) Wilson law.

### Source register

* **Later updates.** The second evaluation in §1.3 is pinned at `aa954afc99a309efde111784de685a43d9700c88`. The repair in §6 is [2910](../LEAN/aperanton/Aperanton/RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D.lean) at `f187c6bf227f63eaf0383af22e0f3179e0c9db3b`.

* **Pinned L.** Entries [2882](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean) `998a52f778280e373037bfe40e474d85012322ca`, [2907](../LEAN/aperanton/Aperanton/AFieldOfSU2OnTheBoundaryOfACubeExtendsToTheCubeAtTheSizeOfItsBoundary4D.lean) `a70d150717b64d7cfdb4d991653ffe0c0cd0356b`, [2908](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean) `c51d0165f83ad6570919cfe384a5a9f4270cdc13`. The respective stored [2882](../LEAN/aperanton/Probes/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D/Axioms_EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.out), [2907](../LEAN/aperanton/Probes/AFieldOfSU2OnTheBoundaryOfACubeExtendsToTheCubeAtTheSizeOfItsBoundary4D/Axioms_AFieldOfSU2OnTheBoundaryOfACubeExtendsToTheCubeAtTheSizeOfItsBoundary4D.out) and [2908](../LEAN/aperanton/Probes/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D/Axioms_EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.out) probe records show `propext, Classical.choice, Quot.sound` for the principal declarations discussed here. Probes of implications leave their binders intact.
* **Current papers.** [Mirror milestone](MILESTONE_FROM_THE_MIRRORS_TO_THE_COLD_INTERVAL_OF_SU2_2026-12-26.md), [spectrum](../LEAN/aperanton/SecondRungWilsonSpectrumAndFullBoxCredit4D.md), [degree ten](../LEAN/aperanton/SignedContractionsOfTheWilsonSpinAssignmentsThroughDegreeTen4D.md), [winding and relative cut](../LEAN/aperanton/WindingObstructionsAndASignedRelativeSpinCutForWilsonBoxes4D.md), [binary audit](CHECK_OF_THE_BINARY_SPIN_SUM_AND_OF_THE_GROWING_TRANSFERS_2026-12-27.md), [raised weight](../LEAN/aperanton/RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md) at `8e1c814bd01989cdd462638441bbda3340aeb32c` with §8 amended at the opening pin. The amendment identifies the precise remaining Lean premise. The [updated cold handoff](HANDOFF_2026-12-27_COLD_INTERVAL_AND_SECOND_RUNG_OF_SU2.md) and milestone §10 at `0d99349b3b358787088b90dd3f83a8395bf36faf` confirm the separation of `hoth` from the entered implication. The [tower handoff](../STDLIB/build/aperanton/exothen2/unify/hand_20261210b/handoff_1227/6d48.md) is at `720d9aebcd`. The later [2906/2907 comparison](../STDLIB/build/aperanton/exothen2/unify/hand_20261210b/handoff_1227/c917_roots_2906_2907.md) is at `8b1b1aa24884227f7116f6ed02189c6e4dfcfe85`.
* **Later source checks.** The two local cuts and the convolution recursion in §§6.3–6.8 are pinned to `5a71b6337304359cf8847c13491aab4b11eaa033`. Section 6.9 uses 2914 at `eeb95e46ef8a5bf33fb525de8b7232e23891255e`. The [rough-place paper, §§11.5–11.8](THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md#L230), inspected copy SHA-256 `5fb8b0b885a2f530967afc9c2c9952407686e711a1653e1092f647c68c4fb046`, sets out a distinct comparison of posteriors at two different exterior coarse fields. A fixed-$z$ refill cannot stand in for that exchange. The [later single-prefix audit, §11](../LEAN/aperanton/SignedStapleLawAtTheFirstWindingAndRaisedTailAudit8B1B1AA248.md) at `74fbb78568651fed0e948cd3e9a4370672309069` uses $\|L_8^c\|\le.11226$ and simultaneous cofinally large cutoffs at each coupling with $\|P_K\|^2\le23.7084$ and mean at least $1.716$ for $z=73/50$. Its $.041717q^4$ remainder is conditional on those inputs. It preserves the difference between a cutoff on one fixed spatial box and a sequence of physical box sizes.
* **Ordered estimates at `3daee02aaf1973485a5408ebcf8dcbff5f1f9768`, SHA-256.** [One long member](../LEAN/aperanton/BinaryFarContactFromTheRaisedWilsonKernel615C4AB5CB.md) `694828845a643c91a183f0b7d8db036ca525826e76268b2f9c8154bfbc386458` supplies the low block bounds used for (3a). [Exterior variances](../LEAN/aperanton/Binary14ConditionalWilsonStars615C4AB5CB.md) `3cfc6bd08ab4bbd474f27182580ed128e290ff33c59d42e252552b0cb2479255` uses another conditional sum through degree 110. I have not used it as a full tail bound.
* **Local reading copies, SHA-256 at inspection.** [WilsonStarBounds](../LEAN/aperanton/WilsonStarBoundsAndRelativeTransferComparison0B88CC92D3.md) `f4610772943f0b97757c6cb0c1013b71266015bafba170ab08c6044e35149fbf` with [shell correction](../LEAN/aperanton/WilsonStarShellCorrectionAndSurvivingSideTests720D9AEBCD.md) `b5feed4f059c1d4b6eccbc34e60ed9aef072fdf9507139f121f8489e9f8a015c`. The correction withdraws the inequality at line 137 and retains the **necessary** tests $\beta<64S/25$ and $\beta<8$ at $S=4$ under $A<31/200$. Neither supplies an upper bound on a successful side. [Four responses](../LEAN/aperanton/SignedWilsonFourResponsesAndBinaryContacts720D9AEBCD.md) `67799bd31efe200098e5deabd14010c3c9206278b6bb18483ca9f910bb0fb1b6`. The earlier [bridge audit](../SKYDIVE_PROOF_BRIDGE_AUDIT_20261227.md) `72771f5429bd675e8c45c25ccfc7f777f5d65597ce6e34870a2932e4a2a3d692` and [forest comparison](../SKYDIVE_CLAUDE_HANDOFF_AXIAL_WILSON_AUDIT_20261227_59B7CE.md) `849cb0b66795c0aa760c89f3ae0552f4ffd204e0cb927ecbf3b237f0492897e1` concern related arguments. Local papers may change independently of Git.
* **Final check at `6e0495e89317af0ab10affb1e7f7b23c196bc686`.** The [signed rank paper, §§4–6](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L247) gives necessary alternatives on a putative crossing. Its rank response and smaller-cell upper bound remain inputs. The smaller cell there has side $N/2$ and the original face weight. It differs from the terminal at $L$ after $k$ convolutions in (13q). The [master import file](../LEAN/aperanton/Aperanton.lean) can move under concurrent work. The names and commit pins above identify the statements independently of later line numbers.

## Appendix. Finite boxes and the schedule criterion in Lean syntax

**Unverified draft.** The shared compilation slot stayed occupied for the full two-hour queue request. Lean did not start on this file, so no elaboration verdict or axiom output is available. The draft has no registry entry. It is included here so that the paper preserves the exact proposed formalization. The arguments in §§1–2 and 7 are independent of this draft. In particular `side_eight_of_reading` assumes its reading, and `scheduled_prefix` proves a statement on paper about two coupling values with only the first cold estimate.

<details>
<summary>Show the standalone draft and its proposed axiom checks</summary>

```lean
import Aperanton.EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D
import Aperanton.ColdSetStructure4D
import Aperanton.SignedWilsonIntervals4D
import Aperanton.SwapDefectEnlargement

/-!
# Uniform SU(2) Wilson boxes through 0.3295703 and the sizes on a scheduled tail

Retain the slack and the side from ColdUpToTheFirstRung4D, Section 7.
Move the coupling at side two, before increasing the volume.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Aperanton.WilsonScheduledSizes4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SpinsOfSU2OnTheLattice4D Aperanton.BallotMomentsOfSU2
open Aperanton.ColdUpToTheFirstRung4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D
open Aperanton.SwapDefectEnlargement Aperanton.EachZoom4D
open Aperanton.BarThirtyOneTwoHundredths4D
open Aperanton.SignedWilsonIntervals4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.StapledPolymerTwoLoopTrajectoryAndTransfer4D
open Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.CentredConditionFromTheTraceThePairsAndTheFloor4D (centred_lt_of_trace_pairs_floor)
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
  (su2_carrierTwoLoopStep_tenth_bounds)

local notation "su2Car" =>
  (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful)

noncomputable section

local notation "A" => swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)

-- Re-evaluate the bound of centred_number_lt before its last rounding.
private theorem centred_slack {ρ T : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hT1 : 1618759 / 10000000 ≤ T)
    (hT2 : T ≤ 1619 / 10000) :
    (Real.sqrt ((ρ * T) ^ 8 * (4588 / 100) ^ 2) +
      ((1 + 3 / 10 ^ 4) * (1 + ρ ^ 4 * (41305 / 100000)) - 1 -
        240 * (99 / 100) * (ρ * T) ^ 4)) ^ 2 < 7947 / 100000 := by
  have hT0 : 0 ≤ T := by linarith
  have e : Real.sqrt ((ρ * T) ^ 8 * (4588 / 100) ^ 2) = (ρ * T) ^ 4 * (4588 / 100) := by
    have e1 : (ρ * T) ^ 8 * (4588 / 100) ^ 2 = ((ρ * T) ^ 4 * (4588 / 100)) ^ 2 := by ring
    rw [e1]
    exact Real.sqrt_sq (by positivity)
  rw [e]
  have a0 : 0 ≤ ρ ^ 4 := pow_nonneg h0 4
  have a1 : ρ ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have b1 : 68663 / 100000000 ≤ T ^ 4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT1 4)
  have b2 : T ^ 4 ≤ 68705 / 100000000 := (pow_le_pow_left₀ hT0 hT2 4).trans (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : ℝ,
      c = (1 + 3 / 10 ^ 4) * (41305 / 100000) - 19172 / 100 * T ^ 4 := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by
    rw [hc]
    linarith
  have c1 : c ≤ 2816 / 10000 := by
    rw [hc]
    linarith
  have e2 : (ρ * T) ^ 4 * (4588 / 100) +
      ((1 + 3 / 10 ^ 4) * (1 + ρ ^ 4 * (41305 / 100000)) - 1 -
        240 * (99 / 100) * (ρ * T) ^ 4) = 3 / 10 ^ 4 + ρ ^ 4 * c := by
    rw [hc]
    ring
  rw [e2]
  have d0 : 0 ≤ ρ ^ 4 * c := mul_nonneg a0 c0
  have d1 : ρ ^ 4 * c ≤ 2816 / 10000 := (mul_le_of_le_one_left c0 a1).trans c1
  have f : (3 / 10 ^ 4 + ρ ^ 4 * c) ^ 2 ≤ (2819 / 10000) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact f.trans_lt (by norm_num)

/-- The actual box of side two with a tighter trace allowance. -/
theorem side_two {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    A β 2 ≤ 1531 / 10000 := by
  obtain ⟨T, hT⟩ : ∃ T, T = spinLevel 1 (32957 / 100000) := ⟨_, rfl⟩
  have hT1 : 1618759 / 10000000 ≤ T := by
    rw [hT]
    exact Aperanton.FloorOfTheFamilyFourSix4D.level_one_window_ge (by norm_num)
  have hT2 : T ≤ 1619 / 10000 := by
    rw [hT]
    exact Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D.level_one_window_le (by norm_num)
      le_rfl
  have hT0 : 0 < T := by linarith
  have ht0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg hβ
  have htT : spinLevel 1 β ≤ T := by
    rw [hT]
    exact spinLevel_one_mono hβ2
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = spinLevel 1 β / T := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact div_nonneg ht0 hT0.le
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]
    exact (div_le_one hT0).mpr htT
  have hρT : ρ * T = spinLevel 1 β := by
    rw [hρ]
    exact div_mul_cancel₀ _ hT0.ne'
  have htr := trace_le_upto hβ hβ2 hρ0 hρ1 (le_of_eq (by rw [← hT, hρT]))
  have hnum := centred_slack hρ0 hρ1 hT1 hT2
  rw [hρT] at hnum
  have hlt := projectedTotals_lt_of_centred SU2Group
    (posLayer_wilsonP SU2Group su2FundRep hβ (fun _ : Fin 3 ↦ 2 * 2))
    (show (0 : ℝ) < 7947 / 100000 by norm_num)
    (centred_lt_of_trace_pairs_floor hβ walkG walkStart chained_walkG nodup_walkG
      walkG_ne_nil walkG_differ (by positivity) htr (pairs_walkG_le hβ hβ2)
      (floor_walkG_le hβ hβ2) hnum)
  have hev := eventually_excited_le_of_wilson SU2Group su2FundRep hβ
    (fun _ : Fin 3 ↦ 2 * 2) hlt
  refine swapDefect4D_le_of_eventually_normTrace_le_exp SU2Group su2FundRep hβ 2 ?_
  filter_upwards [hev] with k hk
  have he' : 1 + (1531 : ℝ) / 20000 + (1531 / 20000) ^ 2 / 2 ≤ Real.exp (1531 / 20000) :=
    Real.quadratic_le_exp_of_nonneg (by norm_num)
  rw [show (1531 / 10000 : ℝ) / 2 = 1531 / 20000 by norm_num]
  linarith only [hk, he']

/-- At this side the Lipschitz factor is 6144. -/
theorem side_two_extended {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 3295703 / 10000000) :
    A β 2 < 31 / 200 := by
  by_cases h : β ≤ 32957 / 100000
  · exact lt_of_le_of_lt (side_two hβ h) (by norm_num)
  have hu := (abs_le.mp (Aperanton.Psychrotes.swapDefect4D_lipschitz su2FundRep
    (32957 / 100000) β 2)).2
  rw [abs_of_nonneg (sub_nonneg.mpr (lt_of_not_ge h).le)] at hu
  norm_num only [Nat.cast_ofNat] at hu
  linarith only [side_two (β := 32957 / 100000) (by norm_num) le_rfl, hu, hb]

/-- Uniform enlargement at the same coupling, with no cold premise. -/
theorem nine_doublings {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (h : A β n < 31 / 200) :
    A β (512 * n) ≤ 1 / 80 := by
  have hs := reached_wilson su2FundRep hβ
  have hw := defect_setting (charPlaq SU2Group su2FundRep) hβ n
  have hn := defect_nonneg hs n
  rw [hw] at hn
  have hm := (kept_squares_mirrors hs (N := n) (by rw [hw]; exact h) 9).2
  simp only [defect_setting (charPlaq SU2Group su2FundRep) hβ] at hm
  change 32 / 5 * A β (512 * n) ≤ (32 / 5 * A β n) ^ 2 ^ 9 at hm
  have hp : (32 / 5 * A β n) ^ 2 ^ 9 ≤ (124 / 125) ^ 2 ^ 9 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [h]) _
  have h1 : ((124 : ℝ) / 125) ^ 64 ≤ 61 / 100 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 8
  rw [← pow_mul] at h2
  have h3 : (32 / 5 * A β n) ^ 2 ^ 9 ≤ (61 / 100) ^ 8 := hp.trans h2
  linarith only [hm, h3]

/-- Keep the input allowance in all the mirror doublings, at the same β. -/
theorem mirror_allowance {β u : ℝ} (hβ : 0 ≤ β) {n : ℕ} (ha : A β n ≤ u)
    (hu : u < 31 / 200) (k : ℕ) :
    32 / 5 * A β (2 ^ k * n) ≤ (32 / 5 * u) ^ 2 ^ k := by
  have hs := reached_wilson su2FundRep hβ
  have hw := defect_setting (charPlaq SU2Group su2FundRep) hβ n
  have hn := defect_nonneg hs n
  rw [hw] at hn
  have hm := (kept_squares_mirrors hs (N := n) (by rw [hw]; exact ha.trans_lt hu) k).2
  simp only [defect_setting (charPlaq SU2Group su2FundRep) hβ] at hm
  exact hm.trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) hn)
    (mul_le_mul_of_nonneg_left ha (by norm_num)) _)

/-- The original interval needs only seven doublings. -/
theorem uniform_256 {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 32957 / 100000) :
    A β 256 ≤ 1 / 80 := by
  have h := mirror_allowance hβ (side_two hβ hb) (by norm_num) 7
  change 32 / 5 * A β 256 ≤ (32 / 5 * (1531 / 10000)) ^ 128 at h
  have hsmall : ((32 : ℝ) / 5 * (1531 / 10000)) ^ 128 ≤ 2 / 25 := by norm_num
  linarith only [h, hsmall]

/-- A conditional side for the second bracket. The side-two reading is a premise. -/
theorem side_eight_of_reading {β : ℝ} (hβ : 0 ≤ β) (hr : A β 2 ≤ 7677 / 100000) :
    A β 8 ≤ 1 / 80 := by
  have h := mirror_allowance hβ hr (by norm_num) 2
  change 32 / 5 * A β 8 ≤ (32 / 5 * (7677 / 100000)) ^ 4 at h
  linarith only [h]

/-- Defect on the half-side of the large torus, used for the return in (16i). -/
theorem large_torus_defect {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (ha : A β n ≤ 1 / 80) (k : ℕ) :
    A β (2 ^ k * n) ≤ 5 / 32 * (2 / 25) ^ 2 ^ k := by
  have h := mirror_allowance hβ ha (by norm_num) k
  rw [show (32 : ℝ) / 5 * (1 / 80) = 2 / 25 by norm_num] at h
  linarith only [h]

/-- One explicit Wilson box for every coupling of the extended interval. -/
theorem uniform_1024 {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 3295703 / 10000000) :
    A β 1024 ≤ 1 / 80 :=
  nine_doublings hβ (side_two_extended hβ hb)

/-- The side can be prescribed arbitrarily from 32768 onward. -/
theorem uniform_far {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 3295703 / 10000000)
    {n : ℕ} (hn : 32768 ≤ n) : A β n ≤ 1 / 700 :=
  (carrier_far su2GaugeCarrier β (by decide : 0 < 1024) (uniform_1024 hβ hb) hn).2

open Aperanton.SecondRungOfSU2FromTheDoublyCentredLayerOnAnIntervalOfCouplings4D
  (su2_carrierTwoLoopStep_twice_tenth_bounds)

local notation "σ₁" => faithfulOneLoopSlope su2Car

private theorem slope_bounds : 0.185755 ≤ σ₁ ∧ σ₁ ≤ 0.185756 := by
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have hπlo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hπhi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hπ2lo : (9.8696 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hπ2hi : Real.pi ^ 2 < 9.86961 := by nlinarith
  have hcR : (su2Car).c_R = 4 :=
    Aperanton.ClayCompleteJaffeWittenTarget4D.killingRatio_su2_eq_four
  unfold faithfulOneLoopSlope
  rw [hcR, div_mul_eq_mul_div, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith

/-- Both orbit readings can be scheduled using a single vanishing correction.
Only the first cold reading is asserted here. -/
theorem scheduled_prefix :
    ∃ e : ℕ → ℝ, (∀ m, -σ₁ ≤ e m) ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ m, 2 ≤ m → e m = 0) ∧
      faithfulTwoLoopBetaSchedule su2Car (2 * σ₁) e 0 = carrierTwoLoopStep su2Car (1 / 10) ∧
      faithfulTwoLoopBetaSchedule su2Car (2 * σ₁) e 1 =
        carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10)) ∧
      A (faithfulTwoLoopBetaSchedule su2Car (2 * σ₁) e 0) (dyadicConfBase 1024 0) ≤ 1 / 80 := by
  let x := carrierTwoLoopStep su2Car (1 / 10)
  let y := carrierTwoLoopStep su2Car x
  have hx : 32956 / 100000 ≤ x ∧ x ≤ 32957 / 100000 := su2_carrierTwoLoopStep_tenth_bounds
  have hy : 48890 / 100000 ≤ y := su2_carrierTwoLoopStep_twice_tenth_bounds.1
  have hc : 0 < σ₁ := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos su2Car
  have hl : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h0 := mul_le_mul_of_nonneg_left hl hc.le
  have h1 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + Real.log 2 by positivity)) hc.le
  have hd : 2 * σ₁ / σ₁ = 2 := (div_eq_iff hc.ne').mpr rfl
  let b := center su2Car (2 * σ₁)
  have hbx : b 0 ≤ x + σ₁ := by
    simp only [b, center, faithfulTwoLoopBetaSchedule, hd, Nat.cast_zero, zero_mul, add_zero]
    linarith only [hx.1, h0, slope_bounds.2]
  have hby : b 1 ≤ y + σ₁ := by
    simp only [b, center, faithfulTwoLoopBetaSchedule, hd, Nat.cast_one, one_mul, add_zero]
    linarith only [hy, h0, h1, slope_bounds.2]
  let e : ℕ → ℝ := fun m ↦ if m = 0 then x - b 0 else if m = 1 then y - b 1 else 0
  have he : ∀ m, 2 ≤ m → e m = 0 := by
    intro m hm
    simp [e, show m ≠ 0 by omega, show m ≠ 1 by omega]
  have heq (m : ℕ) : faithfulTwoLoopBetaSchedule su2Car (2 * σ₁) e m = b m + e m := by
    simp [b, center, faithfulTwoLoopBetaSchedule]
  have hfirst : faithfulTwoLoopBetaSchedule su2Car (2 * σ₁) e 0 = x := by
    rw [heq]
    norm_num [e] <;> ring
  refine ⟨e, ?_, ?_, he, hfirst, ?_, ?_⟩
  · intro m
    by_cases hm : 2 ≤ m
    · rw [he m hm]
      exact neg_nonpos.mpr hc.le
    have hm' : m ≤ 1 := by omega
    interval_cases m <;> norm_num [e] <;> linarith
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun m hm ↦ (he m hm).symm)
  · change faithfulTwoLoopBetaSchedule su2Car (2 * σ₁) e 1 = y
    rw [heq]
    norm_num [e] <;> ring
  · rw [hfirst]
    exact uniform_1024 (by linarith only [hx.1]) (by linarith only [hx.2])

/-- The two currently certified brackets cannot supply any later rung, even
with arbitrary admissible errors chosen individually. -/
theorem third_and_later {b : ℝ} (hb : 2 * σ₁ ≤ b) {e : ℕ → ℝ}
    (he : ∀ m, -σ₁ ≤ e m) {m : ℕ} (hm : 2 ≤ m) :
    49 / 100 < faithfulTwoLoopBetaSchedule su2Car b e m := by
  have hc : 0 < σ₁ := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos su2Car
  have hl : 69 / 100 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 := mul_le_mul_of_nonneg_left hl hc.le
  have h2 := mul_le_mul_of_nonneg_right hm' (mul_pos hc h0).le
  have h3 : 2 ≤ b / σ₁ + (m : ℝ) * Real.log 2 :=
    ((le_div_iff₀ hc).mpr hb).trans (le_add_of_nonneg_right (by positivity))
  have h4 := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) h3) hc.le
  change 49 / 100 < b + (m : ℝ) * (σ₁ * Real.log 2) +
    σ₁ * (51 / 121 : ℝ) * Real.log (b / σ₁ + (m : ℝ) * Real.log 2) + e m
  linarith only [hb, he m, h1, h2, h4, slope_bounds.1]

/-- Every late rung requires one successful box with a controlled side.
The coupling can be chosen anywhere in its shrinking window. -/
def SizedWindows (B : ℕ) (b : ℝ) : Prop :=
  ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧
    ∀ᶠ m : ℕ in atTop, ∃ (t : ℝ) (n : ℕ), 0 ≤ t ∧
      |t - center su2Car b m| ≤ ρ m ∧ 0 < n ∧ n ≤ dyadicConfBase B m ∧
        A t n < 31 / 200

/-- Enlarge before choosing the late tail. No rate of decay of the window
radii is needed. The actual witness in Nearby has defect at most 1/700. -/
theorem nearby_of_sized {B : ℕ} {b : ℝ} (h : SizedWindows B b) :
    Nearby su2Car (16384 * B) b := by
  obtain ⟨ρ, hρ, hw⟩ := h
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨t, n, ht, he, hn, hsize, hA⟩ := hm
  have hbig : 32 * (512 * n) ≤ dyadicConfBase (16384 * B) m := by
    unfold dyadicConfBase at hsize ⊢
    rw [show 2 ^ m * (16384 * B) = 16384 * (2 ^ m * B) by ring]
    omega
  have hf := (carrier_far su2GaugeCarrier t (Nat.mul_pos (by decide : 0 < 512) hn)
    (nine_doublings ht hA) hbig).2
  exact ⟨t, he, hf.trans (by norm_num)⟩

/-- Exact schedule criterion on the defining SU(2) Wilson law. The right
side still asks for a dynamical estimate at all sufficiently late rungs. -/
theorem schedule_iff_sized :
    (∃ (M : ℕ) (b : ℝ) (e : ℕ → ℝ), 0 < M ∧ ColdSchedule su2Car M b e) ↔
    (∃ (B : ℕ) (b : ℝ), 0 < B ∧ 2 * faithfulOneLoopSlope su2Car ≤ b ∧ SizedWindows B b) := by
  constructor
  · rintro ⟨M, b, e, hM, hb, hlo, hlim, hc⟩
    refine ⟨M, b, hM, hb, (fun m ↦ |e m|), by simpa using hlim.abs, ?_⟩
    refine Eventually.of_forall fun m ↦ ?_
    let t := faithfulTwoLoopBetaSchedule su2Car b e m
    have hs := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos su2Car
    have ht : 0 ≤ t := le_trans
      (by have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two; positivity)
      (faithfulTwoLoopBetaSchedule_linear_lower_bound su2Car hb hlo m)
    exact ⟨t, dyadicConfBase M m, ht, by simp [t, center, faithfulTwoLoopBetaSchedule],
      dyadicConfBase_pos hM m, le_rfl, (hc m).trans_lt (by norm_num)⟩
  · rintro ⟨B, b, hB, hb, hw⟩
    obtain ⟨j, e, he⟩ := schedule_of_nearby su2Car hb (nearby_of_sized hw)
    exact ⟨_, _, e, dyadicConfBase_pos (show 0 < 16 * (16384 * B) by positivity) j, he⟩

end

end Aperanton.WilsonScheduledSizes4D

#print axioms Aperanton.WilsonScheduledSizes4D.side_two
#print axioms Aperanton.WilsonScheduledSizes4D.uniform_256
#print axioms Aperanton.WilsonScheduledSizes4D.side_eight_of_reading
#print axioms Aperanton.WilsonScheduledSizes4D.large_torus_defect
#print axioms Aperanton.WilsonScheduledSizes4D.uniform_1024
#print axioms Aperanton.WilsonScheduledSizes4D.uniform_far
#print axioms Aperanton.WilsonScheduledSizes4D.scheduled_prefix
#print axioms Aperanton.WilsonScheduledSizes4D.third_and_later
#print axioms Aperanton.WilsonScheduledSizes4D.schedule_iff_sized
```

</details>
