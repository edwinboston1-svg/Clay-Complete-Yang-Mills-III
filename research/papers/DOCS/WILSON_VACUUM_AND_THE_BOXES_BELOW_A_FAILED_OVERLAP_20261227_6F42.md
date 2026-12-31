# The exact Wilson vacuum and the boxes below a failed overlap

**27 December 2026 · 6F42 · four-dimensional SU(2)**

The finite results concern the exponential Wilson weight at the stated real coupling. The last section gives a conditional theorem on a supplied Osterwalder–Schrader datum. The conditional theorem does not construct that datum.

## 1. The independent-start test

Use the conventions of [Wilson rare pairs, §1](WILSON_RARE_PAIRS_AND_THE_COST_HIDDEN_BY_THE_OPPOSITE_SLICE_20261227_6E906F_6F42.md). Set $p=2(m+1)=n/2$, $n\ge 2^{21}$, and take spatial side $2n$. At fixed $\beta$, let $T$ be the symmetric one-layer kernel with temporal links integrated and half of the spatial weight on each boundary. Write $J=T^{p/2}$, $r(x)=\int J(x,y)^2dy$ and $Z_p=\int r$. All slice integrals use probability Haar.

Draw $x,z$ independently from $r/Z_p$. The affinity of the two opposite-slice laws with densities $J(x,y)^2/r(x)$ and $J(z,y)^2/r(z)$ is
$$
c(x,z)=\frac{\int J(x,y)J(z,y)dy}{\sqrt{r(x)r(z)}}.
$$
Let $P_\beta$ be the probability that $c\ge e^{-.03n}$. The full-period factor appears exactly once in the second moment
$$
E c^2= Z_{2p}/Z_p^2=e^{-D},\qquad D=2\log Z_p-\log Z_{2p}.
$$
See [root 2956](../LEAN/aperanton/Aperanton/IndependentWilsonStartsAndTheOppositeCutAffinity4D.lean#L197) and [root 2957](../LEAN/aperanton/Aperanton/WilsonRarePairsAtTheStoppedAttenuationThreshold4D.lean#L72). The test uses neither vacuum starts nor a source tilt. No radial, spherical or hard-event indicator has been inserted into this probability.

Write $A(b,\beta)$ for the swap defect on temporal side $b$ and spatial side $2b$. The following statements use the original wide probability throughout.

* For $0\le\beta\le .32957$, $P_\beta\ge .99999$.
* For any $\beta\ge0$, if $P_\beta<e^{-.0465n}$, at that very coupling $A(b,\beta)\ge31/200$ for **all** integers $1\le b\le p/512$, and also for **all** $b$ satisfying $2^k b=p$ with $k\ge0$.
* Suppose $\beta$ is in step $i$ of the signed schedule and $p=2^k\,\mathrm{side}(j,i)$ with $\mathrm{side}(j,i)=2^i2^{22+j}$. The same failure implies some $r\le i$ and $l<u\le\beta$ with $\mathrm{First}(j,r,l,u)$. In particular the crossing occurs within the elapsed schedule, with an upper hit at $.10$ and the last lower contact at $.035$. The witnessing step and coupling can depend on $j$. This assertion applies only to bases satisfying that equation.

### Cost of changing the spatial side

The [transverse comparison at the same period](../LEAN/aperanton/Aperanton/ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D.lean#L90) gives $D\le27A(p,\beta)$. On spatial side $2p$, let $x$ denote the excited trace at period $p$. Then $A(p,\beta)/2\le\log(1+x)\le x$ by [the temporal free-energy bounds](../LEAN/aperanton/Aperanton/BalabanSeamCancellation4D.lean#L794). Consequently a trace bound $x\le q^{p/b}$ gives
$$
D\le54q^{p/b},\qquad P_\beta\ge 1-54q^{p/b}-e^{-.06n}.
$$
The first interval takes $b=512$, $q=(28/125)^2$ by [root 3043](../LEAN/aperanton/Aperanton/ExactWilsonTemporalTraceBetweenDyadicBoxes4D.lean#L146). Even $p/b\ge8$ suffices for the power estimate. The exponential debit is at most $1/120000$ at the stated threshold.

For the second result suppose $A(b,\beta)<31/200$. The [unrounded doubling estimate](../LEAN/aperanton/Aperanton/CommonWilsonSeedAndColdDoublings4D.lean#L85) gives
$$
(32/5) A(2^k b,\beta)\le ((32/5)A(b,\beta))^{2^k}\le(124/125)^{2^k}.
$$
When $2^k b=p$ this already bounds $D$ by $27\cdot5/32$. For arbitrary $512b\le p$, take nine doublings. The exact inequalities $(124/125)^{64}\le64/100$ and $(64/100)^8\le.08$ give $A(512b,\beta)\le1/80$. Apply [all_sizes](../LEAN/aperanton/Aperanton/ExactWilsonTemporalTraceBetweenDyadicBoxes4D.lean#L110) at spatial parameter $p$ and period $p$. Now $D\le54(.08)^{p/(512b)}\le54$. Either upper bound implies $D\le.0465n-1$, enough by the one-unit margin of root 2957.

For the third result apply the dyadic conclusion at $b=\mathrm{side}(j,i)$. If the preceding endpoint already reached $.10$, recurse one rung earlier. Otherwise doubling at that endpoint supplies the initial $.035$ bound on this rung. Apply [first_of_hit](../LEAN/aperanton/Aperanton/PhysicalWilsonTraceOnTheSignedTwoLoopSchedule4D.lean#L168) only up to the queried coupling. The induction starts with the unconditional [initial](../LEAN/aperanton/Aperanton/PhysicalWilsonTraceOnTheSignedTwoLoopSchedule4D.lean#L219) bound.

### A positive width on the first real step

The [positive probe](../LEAN/aperanton/Probes/AllTimesForTheCenteredWilsonTransferAtOneColdBox4D/Axioms_AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.lean#L47) applies the registered theorem on all smaller sizes. The [side-two seed](../LEAN/aperanton/Aperanton/CommonWilsonSeedAndColdDoublings4D.lean#L35) gives $A(2,.32957)\le.1549$. The [coupling Lipschitz constant](../LEAN/aperanton/Aperanton/ColdSetStructure4D.lean#L111) is $192\cdot 2\cdot2^4=6144$ **on this one box**. Hence for every $.32957\le\beta\le.329570016$,
$$
A(2,\beta)\le.1549+6144(.000000016)=.154998304<31/200.
$$
Since $512\cdot 2\le p$, failure is impossible. This proves the required lower bound $e^{-.0465n}$ throughout that interval, uniformly in $n$ at and above the threshold. The extension is a Lean application in the probe. The general theorem it exercises is in the root module. The stronger $.99999$ statement in that module has the original endpoint $.32957$.

## 2. Which vacuum enters the trace

For any positive finite spatial sizes and any real coupling, one fixed continuous wave $v>0$ satisfies $\int v^2=1$, $Tv=\lambda v$ with $\lambda>0$, and $v(gx)=v(x)$ for every spatial gauge rotation. Take the iterates $T^k1$, rescale at one point and compare ratios of successive iterates. If $d$ is the minimum kernel value divided by its maximum, comparison of two rows contracts the range of ratios by $1-d^2$. The rescaled iterates are uniformly Cauchy. The eigenfunction inherits invariance from [the integrated gauge projection](../LEAN/aperanton/Aperanton/UniformGaugeProjectionOfTheFullWilsonSlab4D.lean). This argument requires no representation cutoff.

Taking $c=\min(\lambda/2,\min T(x,y)/(v(x)v(y)))>0$ leaves $T-cv\otimes v$ pointwise nonnegative. The weighted Schur inequality with weight $v$ bounds its action by $\lambda-c$ in Haar norm. This gives strict contraction on continuous centered waves at each finite cutoff. The constant may deteriorate with the size.

For any even period $p$, put $B_p=Z_p/\lambda^p$, $s_p=B_p-1$, $D_p=2\log Z_p-\log Z_{2p}$, with the spatial volume fixed in both traces. The entire squared kernel mass remaining after subtracting the leading mode of $T^{p/2}$ is $\lambda^p s_p$. Composition of centered rows gives $s_{2p}\le s_p^2$. The exact relations are
$$
e^{D_p/2}\le B_p\le e^{D_p},\qquad B_p^2=e^{D_p}B_{2p}.
$$
The second factor on the right remains in the rare-pair bound. In particular (29) gives $B_p^2\le e^{.1065n}B_{2p}$ on the wide box. At an individual period, $D_p\le.10$ gives $s_p<.052732$, $D_p\le.28$ gives $s_p<.16602$, and $D_p\ge.28$ gives $s_p>.15027$. These inequalities include the vacuum subtraction once, with no tracking of eigenvectors through crossings.

For $\beta\ge0$, the source temporal free energy $f$ satisfies the same interval bounds for $\log Z_p-pf$ as for $\log B_p$. Both intervals are bounded independently of $p$ by the [period-one comparison](../LEAN/aperanton/Aperanton/BalabanSeamCancellation4D.lean#L300). An arbitrarily large even $p$ forces $\log\lambda=f$. This identifies the normalized exact wave with the normalization in the concurrent [excited-trace theorem](../LEAN/aperanton/Aperanton/WilsonGramVacuumAndTheExactExcitedTrace4D.lean#L109).

### One likelihood on the original field space

For opposite cuts $x,y$ in the circle of length $p$, set
$$
\rho=\frac{Z_p v(x)v(y)}{\lambda^{p/2} J(x,y)}.
$$
The cut density $J^2/Z_p$ is exactly the projection of the four-dimensional law for continuous insertions by [the normalized replica identity](../LEAN/aperanton/Aperanton/NormalizedReplicaIdentityForTheWilsonMeasure4D.lean#L402). The reweighted density is $v(x)J(x,y)v(y)/\lambda^{p/2}$. Hence $E\rho=1$ and $E(\rho-1)^2=s_p$. Every continuous real insertion $F$ on the whole field satisfies
$$
(E[F\rho]-E[F])^2\le E[F^2]s_p.
$$
The likelihood leaves the conditional interiors at fixed endpoints unchanged. For an insertion on both arcs this describes a particular reweighted periodic law. It does not remove an occupied arc. At spatial side $2H$ a trace estimate with $p\ge H$ gives the corresponding upper bound $E[F^2]q^{p/b}$. The wide pair test in §1 has $p<H$. This is why the comparison changing the spatial size is necessary.

## 3. All transfer times

For $E_k=\|T^k f\|^2$ symmetry gives $E_{k+1}^2\le E_k E_{k+2}$. If $E_1>z E_0$ for $z\ge0$, the strict violation propagates, contradicting any tested $E_L\le z^L E_0$ at $L>0$. The proof includes zero energies. Iteration on the centered subspace then controls all times. With the same $v,\lambda$ before the choice of fields, for every continuous real $f\perp v$, continuous real $g$, and integer $k\ge0$,
$$
\|(T/\lambda)^k f\|\le e^{-ka\gamma}\|f\|,\qquad
|\langle g,(T/\lambda)^k f\rangle|^2\le e^{-2ka\gamma}\|g\|^2\|f\|^2.
$$

| Input | Sizes and rate |
|---|---|
| One cold box $A(b,\beta)\le1/80$, $\beta\ge0$ | Short period $p=2^j b$ even, spatial side $2p$, $ba=\ell>0$. The rate is $\log(25/2)/\ell$ by [root 2929](../LEAN/aperanton/Aperanton/WilsonCubeLossAgainstASeamLoopWithOneLongPrivateArc4D.lean#L581) with its eigenfunction premise supplied here. |
| $D_p\le.28$ | Any spatial sizes, $p$ even, $a>0$. The rate is $\log 6/(pa)$. |
| $0\le\beta\le .32957$ | Every even spatial side $2H\ge1024$. In lattice units the rate is $\log(125/28)/256$. |
| [Exchange](../LEAN/aperanton/Aperanton/PhysicalWilsonTraceOnTheSignedTwoLoopSchedule4D.lean#L200) at fixed $j$ | Every step $i$, every $\beta\in[\mathrm{start}(i),\mathrm{target}(i)]$, every $H\ge4\,\mathrm{side}(j,i)$. With $a=\ell/\mathrm{side}(j,i)$ the rate is $\log(125/28)/(2\ell)$. |

The last line uses [schedule_trace](../LEAN/aperanton/Aperanton/PhysicalWilsonTraceOnTheSignedTwoLoopSchedule4D.lean#L279) and is conditional. The independent [slab-word return limit](../LEAN/aperanton/Aperanton/WilsonSlabLimitAndOneLagOnTheSignedSchedule4D.lean#L135) proves convergence for its specified insertions in the seed interval. The present norm argument tests arbitrary continuous slice waves.

## 4. The remaining physical steps

**Where the interval ends.** The first real stopped path starts at $.32957$. The uniform seed estimate reaches its left endpoint, and the side-two probe extends (29) by $1.6\times10^{-8}$. Root 2957 also gives an interval with $n^3|\beta-a|\le.000242$ from a starting comparison $A(p,a)\le.28$. These estimates do not cover a fixed-width two-loop step. The previously derived [cost of lifting the comparison to two whole arcs](WILSON_RARE_PAIRS_AND_THE_COST_HIDDEN_BY_THE_OPPOSITE_SLICE_20261227_6E906F_6F42.md) is a paper obstruction specific to that lifting. It does not prove failure of the slice estimate.

**A target at the same coupling.** It would suffice to find even one $b$ with $A(b,\beta)<31/200$ among the sizes in §1 for every relevant $\beta$. That witness may depend on the coupling for this test. Using an ancestor at an earlier coupling would change the assertion. The non-dyadic result requires no integrality of $p/b$. A failure of the stronger high-mode test $D>.10652n$ also entails $A(p,\beta)>n/254$ by [root 2957](../LEAN/aperanton/Aperanton/WilsonRarePairsAtTheStoppedAttenuationThreshold4D.lean#L131). Conversely, the $.0465$ pair exponent alone does not imply that stronger high-mode inequality upon failure.

Each crossing produced in §1 yields [a simultaneous twist and contact obstruction](../LEAN/aperanton/Aperanton/PhysicalWilsonTraceOnTheSignedTwoLoopSchedule4D.lean#L331) at some point in its interior. Neither the choice of that point nor the existence of an earlier crossing identifies operators on different masks. The full signed comparison still needs the controlled contact or another estimate with its specified law. The statements here about (29) make no deletion of couplings. They do not prove the compensated $.22$ integral or the $.4$ rank mean.

**Which continuum implication is checked.** Fix $M>0$, $\ell>0$ and a nonbottom filter on the natural cutoff indices refining the tails. Use [the original schedule](../LEAN/aperanton/Aperanton/TwoLoopRescaledSchedule4D.lean#L249) with $b_i=2^i M$, $a_i=\ell/b_i$,
$$
\beta_i=\beta_*+i c_1\log2+c_1(51/121)\log(\beta_*/c_1+i\log2)+e_i,
\qquad \beta_*\ge2c_1,\qquad e_i\ge-c_1 .
$$
The physical asymptotic trajectory additionally takes $e_i\to0$. The signed comparison uses zero correction and its specified faithful coupling. An application must use the same normalization of the action. The theorem allows any $K_i\ge0$ integral, with short period $2^{K_i+1}b_i$ and spatial side twice that period. Assume $A(b_i,\beta_i)\le1/80$ eventually along the chosen filter. The rate is then $\gamma=\log(25/2)/\ell$ for the same choices of waves before testing any generator.

For a supplied OS datum let $C_x(t)$ be its connected diagonal form. On a set spanning its real test space assume that to each $x$ corresponds a sequence of continuous waves $f_i$ eventually centered against the chosen $v_i$, such that for every fixed integer $k\ge0$
$$
\left\langle f_i,(T_i/\lambda_i)^{\lfloor k/a_i\rfloor} f_i\right\rangle
\longrightarrow C_x(k+1).
$$
Here $k=0$ matches the squared norms to a **positive-time** form. There is no estimate on a possibly divergent unshifted contact. Taking limits uses $a_i\lfloor k/a_i\rfloor\to k$ and gives $C_x(k+1)\le e^{-k\gamma}C_x(1)$. OS monotonicity gives all positive times, with the harmless prefactor $C_x(0)e^{2\gamma}$ on the supplied datum. [Span closure](../LEAN/aperanton/Aperanton/TheOsterwalderSchraderDatumOfTheOutsideLimitAndItsMassGap4D.lean#L113) and [the completion theorem](../LEAN/aperanton/Aperanton/ColdBoxesAlongTheOutsideCouplingsGiveTheGapOfTheOutsideLimit4D.lean#L1230) give [the full norm bound, diagonal bound and fixed-space identity](../LEAN/aperanton/Aperanton/W4RetypedWeld.lean#L505). A uniform positive lower bound for one matched squared norm implies a perpendicular vector surviving time one.

For an actual infinite-volume limit, one can take the return time to infinity at fixed cutoff and volume, then send the spatial size to infinity at fixed cutoff before removing the cutoff. This requires the corresponding convergence. A diagonal construction with $K_i\to\infty$ can instead use the checked filter theorem once its own matching is proved. No exchange of limits follows. Constructing nontrivial gauge-invariant fields, matching and normalizing them, proving their generation and survival, the Euclidean and reconstruction axioms, and identifying the resulting theory with continuum Yang–Mills remain independent requirements. No continuum mass gap is established by this calculation.

## 5. Source map

| Registered module | Statements to check |
|---|---|
| [ThePositiveEigenfunctionOfTheExactWilsonLayer4D](../LEAN/aperanton/Aperanton/ThePositiveEigenfunctionOfTheExactWilsonLayer4D.lean) | [`positive_wave`](../LEAN/aperanton/Aperanton/ThePositiveEigenfunctionOfTheExactWilsonLayer4D.lean#L136), [`wilson_wave`](../LEAN/aperanton/Aperanton/ThePositiveEigenfunctionOfTheExactWilsonLayer4D.lean#L273) |
| [TheWholeThermalRemainderOfTheExactWilsonTransfer4D](../LEAN/aperanton/Aperanton/TheWholeThermalRemainderOfTheExactWilsonTransfer4D.lean) | [`finite_contraction`](../LEAN/aperanton/Aperanton/TheWholeThermalRemainderOfTheExactWilsonTransfer4D.lean#L107), [`doubled_remainder`](../LEAN/aperanton/Aperanton/TheWholeThermalRemainderOfTheExactWilsonTransfer4D.lean#L241), [`wilson_strip`](../LEAN/aperanton/Aperanton/TheWholeThermalRemainderOfTheExactWilsonTransfer4D.lean#L392), [`stopped_pair_bound`](../LEAN/aperanton/Aperanton/TheWholeThermalRemainderOfTheExactWilsonTransfer4D.lean#L413) |
| [VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D](../LEAN/aperanton/Aperanton/VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D.lean) | [`wilson_endpoints`](../LEAN/aperanton/Aperanton/VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D.lean#L131), [`wilson_moments`](../LEAN/aperanton/Aperanton/VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D.lean#L143), [`signed_replacement`](../LEAN/aperanton/Aperanton/VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D.lean#L173) |
| [AllTimesForTheCenteredWilsonTransferAtOneColdBox4D](../LEAN/aperanton/Aperanton/AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.lean) | [`VacuumEstimate`](../LEAN/aperanton/Aperanton/AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.lean#L160), [`all_times_of_cold`](../LEAN/aperanton/Aperanton/AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.lean#L216), [`log_wave`](../LEAN/aperanton/Aperanton/AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.lean#L289), [`every_step`](../LEAN/aperanton/Aperanton/AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.lean#L355), [`seed_pair`](../LEAN/aperanton/Aperanton/AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.lean#L396), [`periodic_error`](../LEAN/aperanton/Aperanton/AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.lean#L423), [`every_smaller_box`](../LEAN/aperanton/Aperanton/AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.lean#L446), [`every_dyadic_ancestor`](../LEAN/aperanton/Aperanton/AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.lean#L471), [`crossing_before_failure`](../LEAN/aperanton/Aperanton/AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.lean#L511), [`side_two_of_winding`](../LEAN/aperanton/Aperanton/AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.lean#L531) |
| [TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D](../LEAN/aperanton/Aperanton/TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.lean) | [`Matches`](../LEAN/aperanton/Aperanton/TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.lean#L119), [`gap_of_matching`](../LEAN/aperanton/Aperanton/TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.lean#L155), [`survives_of_floor`](../LEAN/aperanton/Aperanton/TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.lean#L166), [`two_loop_bridge`](../LEAN/aperanton/Aperanton/TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.lean#L195) |

The [verification record](../STDLIB/build/aperanton/relay_6f42_2957/build_relay.verdict.txt) identifies the actual root numbers, import-list blob, target builds and per-module axiom checks. The side-two winding implication additionally uses the [class-sum comparison](../LEAN/aperanton/Aperanton/TorusOfSU2WithSignsAtItsPlanesFromTheSumsOverTheWindingClassesAtItsSites4D.lean) and the [full side-four lower bound](../LEAN/aperanton/Aperanton/PartitionFunctionOfSU2OnTheTorusOfSideFourFromBelow4D.lean). It still requires the specified upper envelope for the winding classes and its three-means inequality.
