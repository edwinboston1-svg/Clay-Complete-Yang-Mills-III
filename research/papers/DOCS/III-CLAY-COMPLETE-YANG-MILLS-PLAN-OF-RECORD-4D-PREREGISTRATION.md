# III — CLAY-COMPLETE YANG–MILLS IN FOUR DIMENSIONS: THE PLAN OF RECORD

Written 2026-12-06 00:47 EST (the output of `date`), at HEAD `469729cf40`, the root of the library at 806 lines.

> **(UNB) is NOT PROVED. (A) is NOT PROVED. The three hypotheses of the finish line are NOT PROVED.**
> This page proves nothing. It fixes the order of the work, says for every step what it rests on with
> the file and the line, and says what ends each step.
>
> Written on the operator's orders of 2026-12-06: "an as-sure-as-possible granular plan step by step
> that forces you to follow the plan"; "find a workaround that doesn't require compute time"; "list all
> that is proven and file locations and all relevant information to justify every step IN the plan".

Short names used below. `LIB` = `LEAN/aperanton/Aperanton/`. `S4` =
`STDLIB/build/aperanton/exothen2/unify/nullcone_2026-11-27/s4/`. `SYN` =
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`. `CAMP` =
`DOCS/III-THE-CROSSING-CAMPAIGN-OF-THE-YANG-MILLS-GAP.md`. `YM` =
`C:\Users\Edwin Boston\OneDrive\Desktop\III-Yang_Mills\` (the standalone build). "root n" is the line of
the module's import in `LEAN/aperanton/Aperanton.lean`; a place with no root number is a module that the
root reaches through another module. "In the library" means built by Lake: every one of the 1052 modules
of `LIB` has its compiled file under `LEAN/aperanton/.lake/build/lib/lean/Aperanton/` (checked for the
modules named here). Line numbers are those of this HEAD. Every place below was found by a search of the
library at this HEAD, not written from memory. UNITS: the kernel's coupling multiplies `Re tr U`; the
standard `β = 4/g²` of the campaign page and of the standalone build is TWICE the kernel's.

## 0. THE CURRENT STEP

**FROM 2026-12-08 23:55 EST THE ORDER OF WORK IS SECTION 0 OF
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-THE-PLAN-OF-THE-SEVEN-STATEMENTS-4D-PREREGISTRATION.md`** (section 11 of
this page, the line of that date). The step printed below is the instrument of that page's Task X2; sections
8 and 9 of this page stand and bind every task there.

`CURRENT STEP: 1.1.C2.f` (Phase 1; the complement of the weak step: the bridge at one coupling, candidate C2; the proof line of the typed step law of root 822 at ONE coupling of order one: a rise of the twist ratio under doubling on hot boxes of every side, by an argument one of whose lines fails for the circle group; named by the desk on 2026-12-06 at the exit of act e, section 11; step 2.2.a waits behind it)

THE METER (read from the library; `plan_now.sh` prints it; every report gives its four lines before anything else):
- M1, open hypotheses of the finish line (CFP5, `LIB/CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D.lean:343`): 3 of 3.
- M2, the proved cold window of SU(2): the kernel's coupling at most `241/2000`, which is `0.241` in the standard
  coupling (`su2_cold_window_le_241`, `LIB/PerfectDecimation.lean`, root 497). Needed: unbounded.
- M3, the proved bound of the defect's slope on a box of the side `L`: `192 d L⁴` (`swapDefect4D_lipschitz`,
  `LIB/ColdSetStructure4D.lean:111`). Needed, by the equivalence of root 701
  (`unboundedCold_iff_compact_ceiling_divergent_slopes`, `LIB/FiniteCeilingCriticalPointAndBoundedCouplingUNB4D.lean:324`):
  bounds `K_k` on the cold boxes of the sides `2^k M` with a divergent sum of reciprocals. A bound `c/L^p` of the
  step with any `p > 0` crosses nothing; the measured row for SU(2) is flat (81 to 104 at the sides 2 to 8).
- M4, candidates of step 1.1 alive: 1 of 4 (C1's frame method was ended by its act L on 2026-12-06, root 807;
  C3's frame was ended by its act d on 2026-12-06 14:09 EST, root 819: a rung is its two cold ends; C4
  was killed by its line on 2026-12-06 13:28 EST, root 818; C2 is not admitted to a proof line: question
  3 is open for its flux half).
- LAST READ 2026-12-06 14:09 EST. MOVED ON 2026-12-06: M4 from 4 to 3, with C4 killed from 3 to 2, and with C3's frame ended from 2 to 1. M1, M2 and M3 did not move. In the
  library since the reading of 05:31 EST: root 812 (the ladder form of the rates: one slice per step, a
  constant that may grow like the logarithm of the side), root 813 (one link: Amos' two bounds at every
  order, the rate and the pair floor of one link; an ISLAND by the rule of 2026-11-19, it binds neither
  `ymExpect4D` nor `swapDefect4D` and counts for nothing here) and root 814 (the rates asked only at cold
  points above `1/(430 d)` with no half-time budget: (UNB) from `ColdPointRatesHyp`; repaired the same day)
  root 815 (the finish line with that statement as its first hypothesis) and root 816 (the same statement
  anchored at any cold box; for SU(2) at the end of the proved window, `241/2000`), which prove neither (A) nor
  (UNB).
  Since the reading of 11:53 EST: root 817 (act 1.1.C3.c: the slope along a tilt from its first weight and
  one variance on the half box; the block step of an observable as an exact identity), which proves
  neither (A) nor (UNB).
  Since the reading of 12:58 EST: root 818 (act 1.1.C4.b: a zero-free ball at every real centre with the
  radius of the fourth power of the side; the consumer of root 691 in its local form and its
  contrapositive at a coupling that is not cold), which proves neither (A) nor (UNB).
  Since the reading of 13:28 EST: root 819 (act 1.1.C3.d: a rung from `b` to `b'` exists if and only if
  both couplings are cold), which proves neither (A) nor (UNB).
  Since the reading of 14:09 EST: roots 820 and 821 (section 11, the line of 20:34 EST; islands), root 822
  (act 1.1.C2.e: the exact doubling of the periodic box in the twist ratio and the flux odds, the circle
  model's cancellation, the typed step law and its consumer) and root 823 (for SU(2) on `ymExpect4D`: the
  pinned centre-twist deficit is at most twice the stiffness at the angle zero, a contact term minus the
  square of a current), which prove neither (A) nor (UNB).
  After them the same evening: root 824 (a Cramér–Rao bound of a stiffness on a general measure space; the
  six words of `stepAll`; an island but for its use in root 825) and root 825 (on `linkHaar4D`: the
  integration by parts under a right multiplication of one link, the Casimir identity of the spin one half,
  and the Cramér–Rao bound of the pinned centre-twist deficit of root 823 for every admissible test field),
  which prove neither (A) nor (UNB).
  Then root 826: THE PINNED BOX OF ROOTS 823 AND 825 IS EMPTY. Its pins sit on single links with disjoint
  endpoints, so one gauge change on one pinned sheet moves the pinned element freely: the pinned partition
  function is constant, and for SU(2) the pinned centre-twist deficit, the pinned mean current and
  `su2PinnedStiffness4D` are zero at every coupling and every box. Roots 823 and 825 read `0 ≤ 0` and
  `0 ≤` a nonnegative number: true, and no instrument of any step.
  Then roots 827 to 835, nine modules of the session f0b73852 entered on the operator's order of
  2026-12-06 about 23:28 EST (section 11, the line of 2026-12-07): root 827 (step 2.2.a: exact beds of the
  block step with the kernel's sharpness tied to the coupling), roots 828 to 830 (conditional welds of the
  second and third hypotheses onto typed hypotheses proved for no group), roots 831 and 832 (statements on
  a star of links and on general measure spaces; islands), roots 833 and 834 (a Herbst weld on a general
  probability space; a second weight on the links of SU(2) and a moment bound on `ymExpect4D` under a
  log-Sobolev premise proved for no coupling) and root 835 (act 1.1.C2.f: the doubling in the order "stack
  first", the map of the doubling with both defect terms set to zero and its threshold, a consumer of the
  step law under sign hypotheses), which prove neither (A) nor (UNB).
  Then root 836 (the desk's): under a gauge-invariant weight the law of ONE link whose endpoints differ is
  Haar measure at every coupling, on `ymExpect4D`; so the Herbst premise of root 834, asked of a function
  of one link, forces its constant to be at least the function's Haar second moment, and a constant that
  grows with the coupling is not a property of the whole lattice measure in the coordinates of the links.
  It proves neither (A) nor (UNB).
  Then root 837 (2026-12-07, the session f0b73852's): the doubling of a box in the coupling, exact: the
  derivative of the logarithm of the twist ratio is minus the excess action of the twist, and the ratio
  of two boxes' twist ratios is the integral over the coupling of the difference of their excess actions;
  the typed step law holds for SU(2) on the proved window and fails for the circle at `1/10`; the typed
  hypotheses of roots 829 and 830 at the coupling zero. It proves neither (A) nor (UNB).
  Then root 838 (the session f0b73852's): a function of one link with Haar mean zero is uncorrelated at
  every coupling with every continuous function that the gauge change at the link's far endpoint leaves
  alone (exact, on `ymExpect4D`); the moment bound of a gauge-invariant dipole of SU(2) under a premise
  with a free variance proxy (the repaired form of root 834's statement; the premise is proved for no
  coupling). It proves neither (A) nor (UNB).
  Then root 839 (the session f0b73852's): a pinned object that passes the test of root 826 by theorem
  (closed Polyakov loops carried along a comb to a base point); its deficit at the centre element is
  twice the plain integral of the product of the two sheets' hyperbolic sines, a correlation at half the
  time; no bound of the twist ratio. It proves neither (A) nor (UNB), and is not an instrument of act
  1.1.C2.f by its own header.
  Then root 840 (the session f0b73852's): the typed hypothesis of root 828 with its collar clause restated
  under the full measure (the finish line's own form), welded into the reduced bundle of root 693 and into
  the finish line; proved for no group at a positive coupling; its short-distance expansion clause still
  carries the pair of the shape D5. It proves neither (A) nor (UNB).
  Then root 841 (the session f0b73852's): WITH NO MOMENT, HERBST OR LOG-SOBOLEV PREMISE, on the box of
  chart coordinates of ONE block step's fibre around a background near the identity: midpoint strong
  convexity with the modulus `(β/2) c_a + killingRatio/48` at every coupling, and the centred moment bound
  `exp(384 ‖W‖² t²/κ)` of a plaquette dipole (the square norm of the weights, not of their curl), of the
  order `R⁻⁴` for a tent at every radius. Its object is not a conditional law of `ymExpect4D`; the box's
  half side is about `1.4 · 10⁻⁹` for SU(2). It proves neither (A) nor (UNB).
  Then roots 842 and 843 (the session f0b73852's). Root 842, WITH NO ANALYTIC PREMISE, ON `ymExpect4D`: for
  ONE block step, the exact identity that writes the expectation of an observable on the chart event
  around one non-tree background as the coarse Gibbs mean of the event's conditional weight times an
  expectation on the box of chart coordinates; at a sharpness above zero the box's density is not root
  841's. Root 843: of the 46 conjuncts of the third hypothesis' bundle, the sign clauses of kind 5 and the
  22 clauses of kind 6 FOR EVERY TOWER at one fixed choice of the sector data; the conjuncts of kinds 1,
  2 and 3 and an assembly "from the other 13" at ONE FIXED TOWER at which four of those 13 cannot hold
  (ARGUED; section 11, the line of 2026-12-07 12:09 EST). They prove neither (A) nor (UNB).
  Then root 844 (the session f0b73852's), WITH NO ANALYTIC PREMISE, ON `condFluctExpect`: for ONE block
  step with the kernel's sharpness tied to the coupling, around a non-tree background small on
  plaquettes (no link asked near the identity) and a coarse field aligned with every stapled path,
  midpoint strong convexity of root 842's exact chart density and the conditional moment bound of a
  plaquette dipole on the chart event. Its radii are at most about `5.6 · 10⁻³³` for SU(2). It proves
  neither (A) nor (UNB).
  Then root 845 (the session f0b73852's): the tower of block steps as ONE joint measure whose finest
  marginal is Wilson's, the effective weight of each level, and root 842's chart identity for any weight
  invariant under the gauge changes inside the blocks (all three with no premise, on `ymExpect4D`); and
  A CONDITIONAL WELD, the composition of the levels' conditional moment bounds, whose hypothesis below
  the top level is a bound under that level's effective weight that no module proves. It proves neither
  (A) nor (UNB).
  Then root 846 (the session f0b73852's): THE THIRD HYPOTHESIS' BUNDLE REDUCED WITH NO FIXED TOWER. For
  every base tower, exponent map and partition of the non-tag channels into Kronecker multiplets under
  three laws, 33 of the 46 conjuncts hold and the bundle follows from the other 13 at those witnesses;
  and a tower whose stress multipliers carry the factor of the coupling and whose mixing lists subtract
  shorter words is proved to satisfy the three laws. None of the 13 is proved for any tower. It proves
  neither (A) nor (UNB).
  Then root 847 (the session f0b73852's), with no premise, for ONE block step: a background built from
  the coarse field that is exactly aligned for every coarse field, the cover of the small-plaquette
  aligned pairs by its chart events, and a bound of the complement of the one-step good event by the
  lattice's volume times `exp(−c_lf β₀)`. On the boxes of the schedule that bound is above 1 at every
  coupling (section 9, the road closed on 2026-12-07). It proves neither (A) nor (UNB).
  Before them on this date: roots 808 to 811 (step 1.0) and root 807 (the completed-square certificate
  with a free frame is the one-sided rates).

## 1. How this page binds, and the routine of a step

1. A session that works on the Yang–Mills line opens this page first, reads section 0, and does that
   step. It does nothing else on this line. `bash STDLIB/build/aperanton/exothen2/tools/plan_now.sh`
   prints section 0 and the text of the current step.
2. A step ends in one of two ways only. Its EXIT is met: a theorem in the library, built by Lake, with
   its root line, the root built. Or its KILL LINE is met and written under the step with the date; a
   kill activates the branch the step names. Section 0 is changed to the next step in the same commit.
3. The order is changed only by a dated line in section 11 that names the step and the reason.
4. Hardest first. A step is never set aside because another one is easier (the order of 2026-11-10).
5. The routine of a library step, and nothing more: (a) search the library by content for the statement
   and read the headers of the modules that match; (b) test the degenerate instances at the desk;
   (c) write the statement and that test in a few lines under the step on this page; (d) the module,
   built by Lake, its root line, the root built; (e) one probe file with the known answers and the print
   of the axioms; (f) one commit with a message of a few lines. DROPPED from the earlier routine unless
   ordered back: the forged-statement files, the copies of first texts and their stamps, the separate
   commits for the root line and for the root record, the long "said first" sections (a withdrawn
   statement is still said first, in one line).
6. A FIND step (a statement whose proof is not known) is worked by its candidates in the order written.
   A candidate keeps the step only while each sitting ends with one of three things: a library theorem;
   a desk identity checked on an exact bed that is already on file; its kill line. Before a candidate's
   first proof line its four admission questions (section 6) are answered in writing under its heading.
7. No compute for the crossing (the order of 2026-12-06). Programs that run in seconds or minutes on the
   exact beds already on file are desk tools. Certified boxes are not a step of this plan.
8. The state is read from the theorem of section 2 and from the census
   (`node app/agent/universe.ts --agenda`), never from memory. A result that rests on an unproved
   hypothesis is reported with "NOT PROVED" and that hypothesis in the same sentence.
9. The decisions of section 8 and the closed roads of section 9 are not reopened without a dated line in
   section 11 that says what is new.

## 2. The target and the finish line (in the library)

- THE TARGET: `ClayCompleteCorrelatorYangMills4D G L`, a structure
  (`LIB/CorrelatorAsymptoticFreedomTarget4D.lean:525`, root 773): the Clay-complete statement with the
  short-distance clause typed on the correlators.
- THE FINISH-LINE THEOREM (row CFP5):
  `clayCompleteCorrelator_of_defectStep_farGeometry_twoLoop_and_primitive_or_spectral_layer3B`
  (`LIB/CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D.lean:343`, root 791). For a simply connected
  compact simple group `G` with a faithful carrier of record (`hfaith`), three hypotheses give
  `Nonempty (ClayCompleteCorrelatorYangMills4D G L)`:
  1. `hstep` (its lines 352 to 357): for every ceiling `B` a step `δ > 0` such that at infinitely many
     dyadic sides `2^k M` either `lastColdOf G L (2^k M) ≥ B` or
     `swapDefect4D … (lastColdOf G L (2^k M) + δ) (2^k M) ≤ 1/75`. It is equivalent to (UNB) by
     `unboundedCold_iff_frequent_compact_ceiling_step`
     (`LIB/FrequentCompactWindowNeutralFluxUNB4D.lean:154`, root 702).
  2. `CoverFarGeometryTwoLoopLayer2AHyp` along `dyadicLastColdSchedule G L M₀`, for every divergent `K`
     with `m ≤ K m` (`LIB/SingleAsymptoticFreedomCorrelatorClayWeld4D.lean:959`, root 780).
  3. `PrimitiveLayer3BAtLatticeLimitHyp` (`LIB/PrimitiveLayer3BCorrelatorRoutes4D.lean:165`, root 786)
     or `SpectralLayer3BAtLatticeLimitHyp`
     (`LIB/IdentityCoverSpecSO4LatticeLimitCorrelatorWeld4D.lean:2158`, root 788), for each such `K`.
- THE SEALED TARGET `ClayCompleteYangMills4D` (`LIB/ClayCompleteJaffeWittenTarget4D.lean:1522`, root
  391) holds two lattice fields in its second clause; it needs in addition Wall 1′ and Wall 3A
  (Phase 4). The census's three open predicates (`Layer1UnbContract`, `Layer2ScalarUVContract`,
  `Layer3BMultiChannelContract`) are these three hypotheses; `Layer3AQuotientTransferContract` reads
  "reduced".

**The size of what is open, said once.** Every implication from the three hypotheses to the target is
compiled. The three hypotheses are the whole analytic content. Hypothesis 1 is the mass gap of the
lattice theory at arbitrarily weak coupling. Hypotheses 2 and 3 are the continuum limit: its
short-distance law, its rotation invariance, its non-triviality and the clauses of the limit's fields.
None of the three is proved for any group at any coupling above the strong-coupling window.

## 3. What is open, at its lines

**I. Hypothesis 1, `hstep`, equivalent to (UNB).** `UnboundedCold A := ∀ B, ∃ β ≥ B, ∃ N > 0,
A β N ≤ 1/80` (`LIB/UnboundedColdCouplings4D.lean:62`), with `A = swapDefect4D G L.carrier.wilsonPlaq`
(`LIB/LatticeGaugeModel4D.lean:1126`, root 89: `2 log Z(half box) − log Z(full box)` at the side `L`).
ONE statement. Its forms on file are in 4.2; its smallest forms are the rung (section 5, Phase 1) and
"no barrier" (`unboundedCold_iff_no_barrier`,
`LIB/NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D.lean:269`, root 633).

**II. Hypothesis 2, the Layer-2A bundle** (`CoverFarGeometryTwoLoopLayer2AHyp`, lines 959 to 1010 of
its file). Four analytic clauses:
- (2a) `FarGeometryIncrementHyp` (`LIB/FarGeometryOneLemmaHmgfHoffB4D.lean:214`, root 775): the moment
  generating function of one increment between the radii `r` and `2r`, the exterior entering through
  one number. [Ledger A3.]
- (2b) the midpoint clause (lines 972 to 1000): the site correlations of the rescaled cube field at the
  grid midpoints are within `ε_mid → 0` of a kernel invariant under `O(4)`, twice differentiable with a
  bound `C (1 + |log a|)^p`. [Ledger A4: rotation invariance of the limit.]
- (2c) `LatticeTwoPointMatch` against `twoLoopModelRadial c_AF ratio Λ_YM`
  (`LIB/CorrelatorClauseFromLatticeTwoLoopMatching4D.lean:89`, root 776): the two-loop matching of the
  site two-point function at one scale `Λ_YM`. [Ledger A5, A7.]
- (2d) a floor `δ4 > 0` of the fourth Ursell cumulant along the schedule. [Ledger A6: the limit is not
  Gaussian.]

**III. Hypothesis 3, Layer 3B at every lattice limit.** `PrimitiveLayer3BAtLatticeLimitHyp` asks, at
every subsequence and every limit family of the lattice Schwinger functions, the bundle
`Layer3BIdentityCoverClusterFreeHyp` (`LIB/IdentityCoverClusterDischarge4D.lean:372`, root 669; 46
conjuncts on 2026-11-30). By kind (`SYN` 9Y.8, line 1452):
1. the mean-zero clause of the channel observables under the centred tower;
2. the limit and the non-vanishing of the trace mixing of the tower, and the index symmetries of its
   curvature constants;
3. the positivity of the constants and the bounds of the raw fields;
4. the joint clause on separated annuli for every finite family of channels (a good event, the bound of
   the centred annulus average by `c R^(−p) Y^L` on it, the bound of the exponential moment, the
   exponential bound of the complement);
5. the signs and the reflection clause;
6. the sector data and their algebraic laws;
7. the rotation clause (the lattice functions at a rotated test function against the matrices of
   `SO(4)`, difference to zero);
8. the Ward clause (one insertion of the lattice divergence of the renormalised stress tensor, to zero);
9. the two lower bounds on reflected pairs (the pseudoscalar channel and the stress channel);
10. the block asked of every limit: a curvature channel outside the span of the scalar, pseudoscalar
    and stress channels; every proper plaquette word nonzero; the norm bounds of the closed-loop
    channels; linearly independent families of every size; the stress channel generating the
    translations;
11. the bound of the coefficient functions and the expansion of a product of two tag channels at short
    distance with its remainder.

SINCE ROOT 846 (2026-12-07) THE BUNDLE FOLLOWS FROM THIS, WITH NO STRENGTHENING
(`layer3BClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv`,
`LIB/FreeBaseTowerClassLayer3BReduction4D.lean:1880`): a base tower `b`, a limit `z_tr ≠ 0`, an exponent
map and a partition of the non-tag channels into Kronecker multiplets that satisfy three laws (the
multipliers bounded by a power of the inverse spacing, the reflection wiring, the limit of the trace
mixing), together with the 13 conjuncts of kinds 4 (with the four positivity conjuncts of kind 3), 7, 8,
9, 10 and 11 at `riemLoopCenteredRenormTower4D … b`. Kinds 1, 2, 5 and 6 and the raw bounds of kind 3 are
proved for every member of the class. THE TOWER IS THE WITNESS: the 13 are coupled through it, and no
tower is known to satisfy any of them (the reading of 2026-12-07 at one fixed tower is in
`STDLIB/build/aperanton/exothen2/unify/agy/desk/LAYER3B_FIXED_TOWER_AUDIT_2026-12-07.md`).

The kernel form and the spectral form of the same hypothesis carry a collar clause that asks a decay
rate in lattice units with one rate for every level; ARGUED too strong (the note of 2026-12-04; `S4`
`PROPOSALS_2026-12-03.md` 13.26). The form to prove is the cluster-free one.

**IV. Only for the sealed target.** Wall 1′: the hypothesis `hasymp_lastCold`
(`LIB/TwoLoopScheduleColdnessAndSlopeBridge4D.lean:519`, root 674), the two-loop law of the last cold
coupling, with `hLat_af`, `hLat_af2`, `hcold_sc`. Wall 3A: `hlayer3A_transfer`.

**V. Every group.** I to III for every compact simple group with a faithful carrier. The twist routes
are silent for a trivial centre (G2, F4, E8) and for centre-blind carriers. ARGUED (this desk,
2026-12-06): for `SU(N)`, `N ≥ 5`, with Wilson's action there is a bulk first-order point; a walk by a
bounded slope fails AT that point, while (UNB) and `ColdGain` (which lets the next cold coupling lie
anywhere beyond the step) do not.

## 4. What is proven, with its place

This section lists what the steps of section 5 rest on. It is not every theorem of the library (the
census counts 31,052 in the working directory); the full lists are the root file, the census, `SYN`,
and `S4/STILL_REQUIRED_2026-12-04.md`. A description marked (by name) was not read at its statement on
the day of writing.

### 4.1 The finish line and its welds

| Result | What it says | Place |
|---|---|---|
| CFP5 (the theorem of section 2) | the three hypotheses give the target | `LIB/CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D.lean:343`, root 791 |
| CFP1 `clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_primitive_or_spectral_layer3B` | the same with (UNB) in the place of `hstep` | same file, line 186 |
| `unboundedCold_iff_frequent_compact_ceiling_step` | `hstep` ⟺ (UNB) | `LIB/FrequentCompactWindowNeutralFluxUNB4D.lean:154`, root 702 |
| `dyadicLastColdSchedule`, `unboundedCold_iff_tendsto_dyadicLastColdSchedule` | the schedule of last cold couplings of the dyadic sides; (UNB) ⟺ it diverges | `LIB/SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.lean:323, 348`, root 626 |
| `clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_latticeLimitTarget` (LLC5) | (UNB) + the Layer-2A bundle + the target at every lattice limit | `LIB/LatticeLimitTargetCorrelatorRoutes4D.lean:431`, root 784 |
| `clayCompleteCorrelator_of_identityCover_clusterFree_at_latticeLimit` (ICL3) | the cluster-free bundle welded to the target on a positive divergent schedule | `LIB/IdentityCoverClusterFreeLatticeLimitCorrelatorWeld4D.lean:358`, root 785 |
| `primitiveAtLatticeLimit_of_kernelAtLatticeLimit` (PLR1e), `latticeLimitTarget_of_primitiveAtLatticeLimit` (PLR2) | the kernel form gives the cluster-free form; the cluster-free form gives the target at every lattice limit | `LIB/PrimitiveLayer3BCorrelatorRoutes4D.lean:241, 257`, root 786 |
| `spanningCutSet_clayComplete4D_of_simplyConnected_clusterFree` (IC-C4) | the shortest route to the SEALED target (three hard hypotheses) | `LIB/IdentityCoverClusterDischarge4D.lean:1032`, root 669 |

### 4.2 Hypothesis 1: what is proved beside it

**The near end (strong coupling).**

| Result | What it says | Place |
|---|---|---|
| `carrier_cold_side_one` | the box of side one is cold for `β ≤ 1/(430 d)` | `LIB/ColdSetStructure4D.lean:553` |
| `coldCoupling_strong_window` | `1/(430 d)` is a cold coupling, for every carrier | `LIB/LevelsHalveAboveAColdCouplingAndOneSideWindow4D.lean:100`, root 803 |
| `cold_every_side_strong_coupling` | the near end: cold at every side at strong coupling (by `S4/STILL_REQUIRED` VIII.1) | `LIB/SwapDefectEverySide.lean:742` |
| `exists_minSide_exitX_of_gradedDobrushin`, `unboundedCold_of_step_and_gradedDobrushinWindow` | the exit X is a theorem in the graded Dobrushin base (needs `18 d β_target < 1`; by the note of 2026-12-04) | `LIB/GradedDobrushinExitAndProfileStepUnboundedCold4D.lean:275, 296`, root 787 |

**One coupling, a larger box.**

| Result | What it says | Place |
|---|---|---|
| `interfaceICrit_swapDefect4D_char` (`InterfaceICrit`, `LIB/MassGapChain.lean:140`, root 82) | the doubling law: `A(2N) ≤ 68 A(N)²` while `A(N) ≤ 1/80`; `A ≥ 0` | `LIB/LatticeGaugeModel4D.lean:2679`, root 89 |
| `lemma_W1`, `theorem_W` | the walk numbers `aW k` (`aW 0 = 1/80`, `aW (k+1) = 68 (aW k)²`) and Theorem W: a rung with an additive loss gives the walk | `LIB/W9TheoremW.lean:90, 144`, root 115 |
| `swapDefect4D_sixteen_mul_le_eighty_of_le_seventy` | the doubling at one coupling for every compact group (by `S4/STILL_REQUIRED` VIII.1) | `LIB/SpatialSectorExchangeAndNeutralDoubling4D.lean:2277`, root 685 |
| `periodicCubeDouble_twistRatio_eq`, `Zt_coPlane_double_le_sq`, `u1_refutes_dyadicTwistRatioStepLaw`, `su2_cold80_of_dyadicTwistStep_and_neutralCold160` (PBVS) | the exact doubling of the periodic box in the twist ratio and the flux odds with its two defect terms, for every compact group with a central sign twist; the twisted doubling defect across the plane is nonnegative; the typed step law is false for the circle model; with the neutral sector's coldness the law gives a cold box (THE LAW IS A HYPOTHESIS) | `LIB/PeriodicBoxVortexSpreadAndCoPlaneStackStep4D.lean:771, 490, 847, 903`, root 822 |
| `su2PinnedStiffness4D_eq_zero`, `su2_pinned_centre_twist_deficit_eq_zero`, `pinnedHolonomyZ4D_eq_one`, `su2PinnedMeanCurrent4D_eq_zero` (PSG) | THE PINNED BOX IS EMPTY: for every compact group the two-sheet pinned partition function does not depend on the pinned elements (one gauge change on one sheet); for SU(2) the pinned centre-twist deficit, the pinned mean current at every angle and the pinned stiffness are zero, at every coupling and every box with `N 0 ≥ 3`, `N 1 ≥ 2`. The two rows below are true and read `0 ≤ 0` | `LIB/PinnedSheetGaugeConstancyAndVanishingStiffness4D.lean`, root 826 |
| `su2_ymExpect4D_pinned_twist_le_two_stiffness` (SPCP4), `su2_pinned_casimir_stiffness_bound_50_3_d`, `pinnedCharWeight_nonneg` | (BOTH SIDES ARE ZERO, root 826) for SU(2), with no hypothesis: the pinned centre-twist deficit is at most twice the stiffness at the angle zero, a contact term minus the square of a current, on `ymExpect4D`; for every compact group the pinned partition function has nonnegative character weights (the stiffness is bounded at no coupling above the proved window) | `LIB/SU2PinnedCharacterPositivityAndCasimirStiffness4D.lean:2151, 1999, 300`, root 823 |
| `su2_pinned_twist_witten_stein_cramer_rao_le` (HWS3c), `linkHaar4D_oneParam_right_ibp`, `su2SpinHalfTrace_casimir_eq_neg_three`, `su2_wilsonBoltzmann4D_witten_stein_ibp` | (THE BOUNDED DEFICIT IS ZERO, root 826; the integration by parts and the Casimir identity keep their content) on `linkHaar4D`: the integration by parts under a right multiplication of one link (every compact group); the Casimir identity `−3` of the spin one half; for every test field with its regularity, `N₁ ≥ 0` and the stiffness written as `E[−g] − E[d₁²]`: the pinned centre-twist deficit is at most `2 (E[−g] − E[N₁]²/E[S₁²])` (NO BOUND OF THAT QUOTIENT IS PROVED AT ANY COUPLING ABOVE THE PROVED WINDOW) | `LIB/SU2HaarLieIBPCasimirAndWittenStein4D.lean:918, 164, 421, 820`, root 825 |
| `witten_stein_canonical_grad_cramer_rao_bound` (WSWB1b), `stepAll_const_eq_six_plane_words` | on a general measure space, from an integration-by-parts identity: `κ ≤ E₀[−g] − E₀[N₁]²/E₀[S₁²]`; the six words of `stepAll` (an island but for root 825; its third part is arithmetic whose hypothesis is proved for no group) | `LIB/WittenSteinCramerRaoAndBondMoveWobbleBridge4D.lean:153, 220`, root 824 |
| `periodicOrderB_stackFirst_spreadSecond_eq`, `twStack_iff_ratio_sq_defect_and_fluxOdds`, `defectFreeDoublingMap_strictMono_and_repelling_threshold`, `dyadicTwistRatioStepLaw_of_suprathreshold_signOnly`, `u1VillainTrunc1_at_zero_and_refutes_twStack` (PBSV) | the doubling of the cube in the order "stack first, spread second" as an identity on `Zt` and `wilsonPartition4D` for every compact group; the equivalent forms of the stacking inequality `r(N') ≥ r(N)²`; the map `r ↦ D(D(r)⁴)⁴` of the doubling with both defect terms set to zero: strictly increasing, a fixed point in `(199/1000, 1/5)`, below the identity at `1/10`, above it on `[21/100, 1)`; `DyadicTwistRatioStepLaw` from a first ratio of at least `21/100` and "the box follows that map from below" (a hypothesis proved for no coupling, whose stacking half is READ AS FAILING for SU(2) on slabs with one short axis and on long axes: section 9); the circle's truncated Villain ratio fails the stacking inequality with the limit `1/2` | `LIB/PeriodicBoxStackFirstVillainFoilAndDefectThreshold4D.lean:466, 380, 735, 820, 249`, root 835 |
| `hasDerivAt_log_periodicTwistRatio`, `log_periodicTwistRatio_twStack_and_double_eq_intervalIntegral`, `su2_positiveWindow_satisfies_dyadicTwistRatioStepLaw_while_u1_refutes`, `periodicVortexExcessAction` (PEDH) | THE DOUBLING IN THE COUPLING, EXACT, for every compact group on `Zt` and `wilsonPartition4D`: `d/dβ log r = −E` with `E` the excess action of the twist, and `log (r(N')/r(N)) = ∫₀^β (E(b; N) − E(b; N')) db` (also the form with `2 E(N) − E(N')` for the stacking inequality). The typed step law holds for SU(2) at every coupling of the proved window and fails for the circle at `1/10` (the law is not vacuous and not true of the foil). NO BOUND of the integral above the window | `LIB/PeriodicExcessActionDoublingAndDegenerateHypChecks4D.lean:326, 369, 469, 145`, root 837 |
| `basedAxis1Polyakov_and_combSheetWeight_gaugeTransform4D`, `combSheetWeight_center_eq_plain_and_su2_nonconstant`, `combTwoSheetTwistedZ_one_eq_center_involution`, `combTwoSheetZ_diff_eq_two_wilson_sub_twBoltzmann_sinh` (APCT) | A PINNED OBJECT THAT PASSES THE TEST OF ROOT 826 BY THEOREM: closed Polyakov loops along the axis 1, carried along a comb to a base point; a gauge change conjugates the pinned element, a centre element is left alone, and at a centre element the weight is the plain Polyakov sheet (the comb drops out). On a box of first side `4k` with sheets at the times `k` and `3k`: in the twisted box the odd parts of the two sheets are uncorrelated, and `Z_comb(1) − Z_comb(z) = 2 ∫ w sinh(β_pin Φ_k) sinh(β_pin Φ_{3k})`: the deficit is a correlation of two Polyakov sheets at HALF the time, tends to zero with the pin strength, and is NOT the twist ratio. No bound of `r` or of the flux odds; its passage to the flux odds is a square (the weak direction; ARGUED in the hand-off's section 11) | `LIB/AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D.lean:243, 311, 593, 821`, root 839 |
| `su2_minimalLandau_globalMax_divZero_and_gaugeInv`, `pinned_twistDeficit_le_diamag_sub_paramagnetic_cov_sq` (MLTD); `measurePreserving_rightShear_prod` (SHMW) | statements on a finite star of links and on general measure spaces (islands by the rule of 2026-11-19); the second bounds the pinned deficit that root 826 shows is zero | `LIB/MinimalLandauParamagneticTuranAndDipoleL2Weld4D.lean:249, 517`, root 831; `LIB/SymplecticHaarMoserStiffnessAndEvenOddWallOrder4D.lean:95`, root 832 |
| `swapDefect4D_enlarge_crude` (and `_sharp`) | a box of side `L` with defect at most `1/1000` gives at every side in `[L, 2L]` at most 17 times its defect | `LIB/SwapDefectEnlargement.lean:893` |
| `exactAxis0Defect_antitone` | at a fixed slice the defect at a later time extent is at most the defect at the earlier one | `LIB/BalabanSeamCancellation4D.lean:300`, root 296 |
| `kernel_box_facts` | the defect of the box `2N` is the axis-0 defect at the time `2N` over the slice `(4N)³` | `LIB/SwapDefectTraceRung4D.lean:649`, root 138 |

**One box, a nearby coupling.**

| Result | What it says | Place |
|---|---|---|
| `swapDefect4D_lipschitz`, `carrier_cold_persists` | the defect is Lipschitz in the coupling with a constant of the order of the volume; a cold box persists on a radius `1/(1638400 d N⁴)` | `LIB/ColdSetStructure4D.lean:111, 581` |
| `isOpen_coldCouplings`, `critical_dichotomy` | the cold couplings are open; (UNB) or a barrier `βc` (hot at every side from `βc` on, cold couplings accumulating below it) | `LIB/UnboundedColdDichotomy4D.lean:47, 62` |
| `general_exp_swapDefect_ge`, `general_hot_witness` | at a fixed side the box is hot at weak coupling: `c √β ≤ exp(defect)` for `β ≥ 1` | `LIB/SimpleLieMatrixReduction4D.lean:6041, 6059` |

**Equivalent forms of (UNB).**

| Result | The form | Place |
|---|---|---|
| `unboundedCold_iff_no_barrier` (G7) | no barrier | `LIB/NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D.lean:269`, root 633 |
| `unboundedCold_iff_neutralColdFluxSeqHyp`, `…PointHyp` (G5) | above every bound a coupling and a side with the neutral sector cold and the flux sum small | same file, lines 212, 224 |
| `unboundedCold_iff_coldGain`, `unboundedCold_iff_coldGainOn` | with one cold coupling: a gain `δ` at every cold coupling; the window form | `LIB/ColdGainOneTargetWeakCoupling4D.lean:91`, root 800; `LIB/ColdGainWindowFormAndForwardStepJoin4D.lean:124`, root 801 |
| `unboundedCold_iff_compact_ceiling_divergent_slopes` | the slope bounded on bounded ranges of the coupling at a set of scales with a divergent sum of reciprocal bounds (by `S4/STILL_REQUIRED` VIII.1) | `LIB/FiniteCeilingCriticalPointAndBoundedCouplingUNB4D.lean:324`, root 701 |
| `unboundedCold_iff_oneSidedRates_at_lastCold` (`OneSidedRatesAtLastColdHyp`, line 448) | the one-sided rate of the positive levels at the last cold couplings, with the half-time budget | `LIB/OneSidedRayleighRatesUnboundedCold4D.lean:530`, root 798 |

**Sufficient forms: rungs and walks.**

| Result | What it takes | Place |
|---|---|---|
| `unboundedCold_of_levelsHalve_window_above_strong_window` (LC6), `cold_next_of_levelsHalve` (LC1) | the halving of the levels at ONE cold side per coupling, from `1/(430 d)` on, the step free to depend on the window | `LIB/LevelsHalveAboveAColdCouplingAndOneSideWindow4D.lean:148, 51`, root 803 |
| `LevelsHalve`, `sq_le_of_oneSided_rate` (LH0) | the statement on the levels; a one-sided rate integrates to it along a differentiable branch | `LIB/LevelsHalvingUnboundedCold4D.lean:125, 53`, root 799 |
| `swapDefect4D_rung_of_trace_comparison` (D30), `exactAxis0Defect_rung` (D28), `normTrace_double_le_of_ratio_sq_le` (D32) | one comparison of two normalised traces across a doubling | `LIB/SwapDefectTraceRung4D.lean:874, 550, 600`, root 138 |
| `normTrace_double_le_of_loewner` | the same comparison from an operator inequality between two Gram slices (by name) | `LIB/SliceTransferDeriv4D.lean:469`, root 222 |
| `swapDefect4D_rung_of_additive_trace_slack` (TRHC1b), `unboundedCold_of_additive_trace_slack_walk` (TRHC2d) | the comparison with a slack `1/800`; the walk along any schedule from 0 (no budget) | `LIB/AdditiveSlackTraceRungAndChiSqMutual4D.lean:138, 272`, root 736 |
| `hasDerivAt_defect_le_entropy_of_oneSided` (KE2) | a one-sided rate at every level bounds the slope of the defect by an entropy sum | `LIB/KillingCurvatureAndHalfTimeEntropy4D.lean:622`, root 467 |
| `GeneratorFormAt`, `ChainFormAt`, `oneSided_of_generatorFormAt` | the completed square modulo a commutator, in the eigenbasis; it gives the one-sided rate (finite matrices) | `LIB/PairLawChainFormAndOneStepSlope4D.lean:557, 225, 566`, root 796 |
| `finite_interval_dyadic_cold_advance` | the library's walk theorem on a finite interval (by the note of 2026-12-05) | `LIB/ThreeQuarterEntropyAndVirialSlack4D.lean:553`, root 493 |
| `sq_mul_defectSlope_le`, `unboundedCold_of_layer_reflected_covariance` (HSS5) | the squared slope against the reflected covariance of one layer of plaquettes; (UNB) from a bound of it | `LIB/HilbertSchmidtSlopeAndTwoPointWeld4D.lean:622, 665`, root 793 |
| `unboundedCold_of_frequent_zeroFree_discs` (CCZ4) | every coupling in a disc on which `Z_half` and `Z_full` are zero-free at infinitely many dyadic sides | `LIB/ComplexCouplingStripTwoConstants4D.lean:868`, root 691 |
| `coldBox_and_unboundedCold_of_step_and_exit` (`StepS`, `ExitX`, lines 174, 187) | the step S and the exit X at one side | `LIB/StepAndExitUnboundedCold4D.lean:196`, root 774 |
| `unboundedCold_of_neutralColdFluxSeqHyp` | the neutral clause and the flux clause along a sequence | `LIB/NeutralColdFluxSeqHypAndSU2GroundedStatement4D.lean:90`, root 628 |
| `unboundedCold_of_compact_ceiling_neutral_and_flux_steps` | the edge step split into its neutral and flux halves (by name) | `LIB/FrequentCompactWindowNeutralFluxUNB4D.lean:267`, root 702 |
| `coldAt_of_classChain`, `unboundedCold_of_uvEntrance` | the class chain of blocked theories | `LIB/GradedBridgeReduction4D.lean:350, 368`, root 470 |
| `additive_lf_dressedSwapDefect4D_bridge` | the dressed theories' bridge (bounds of the wrap remainders in the supremum; its header names the bound of one block step's remainder as its open statement) | `LIB/DressedBlockedTheory4D.lean:2252`, root 544 |
| `unboundedCold_of_stapled_steps_at_cold_tilts` (`StapledStepBoundAtCold`, line 146) | the stapled block step asked only at cold tilts | `LIB/StapledStepAtColdTiltsAndSelfResettingGain4D.lean:232`, root 802 |
| `pairDefect_le_of_pairTiltBoundAtCold`, `coldGain_of_blocked_pair_tilt_steps` (`PairTiltBoundAtCold`, line 270) | the transfer between any two pairs of positive weights at the cold tilts; the gain from two blocked Wilson theories | `LIB/ColdTiltTransferBetweenTwoWeightPairs4D.lean:283, 358`, root 804 |
| `TiltRung`, `unboundedCold_of_tiltLadder_from_strong_window` (TR5) | the rung as one named statement; (UNB) from rungs alone, from `1/(430 d)` | `LIB/TiltRungLadderCrossoverAndWeakStep4D.lean:59, 147`, root 805 |
| `swapDefect4D_stapled_le_of_firstWeight`, `stapledStepBound_of_firstWeight`, `tiltRung_of_firstWeight`, `ymExpect4D_stapled_sub_coarse_eq_integral_expCov` | one block step from its first point: the defect at `β` on the side `2L` is at most the defect at `b` on the side `L`, plus the first slope at Wilson's weight at `b` (two means of `ymExpect4D` of the polymer remainder), plus a bound of ONE variance on the half box; `StapledStepBound` and the rung from the same two numbers; the block step of an observable as an exact identity with its remainder. No slope, no variance and no covariance is bounded at any coupling | `LIB/TiltSlopeFromFirstWeightAndHalfVariance4D.lean:734, 681, 542, 907`, root 817 |
| `trivialZeroFreeLogPair`, `swapDefect4D_twoConstants_fourthPower_radius`, `finite_zeroFree_sides_at_first_noncold` | a zero-free ball at EVERY real centre (cold or not) with a radius under `π/(192 B L⁴)`, the first pair of logarithms constructed in the library; the two-constants bound of root 691 with no hypothesis on zeros at that radius; about a centre below a first non-cold coupling, no radius above the distance to it carries the pair at infinitely many dyadic sides. No radius free of the side is proved | `LIB/ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D.lean:149, 179, 330`, root 818 |
| `tiltRung_iff_cold_ends`, `tiltRungs_iff_cold_steps`, `stapledBlockKer_zero` | for `b, b' ≥ 0` a rung from `b` to `b'` exists if and only if both couplings are cold; a rung from `b` to `b + δ` at every cold `b ≥ β₁` is the statement that `b + δ` is cold whenever `b` is; at the sharpness zero the stapled kernel is one and a blocked weight is a constant. The rung is a frame: it proves no coupling cold | `LIB/TiltRungIsItsColdEndsBySoftLastBlocking4D.lean:211, 237, 71`, root 819 |
| `pathDefect_one_le_zero` (with `klein_two_sided`, `hasDerivAt_spectralSum_param` of root 808) | along a path of real symmetric matrices with non-negative eigenvalues, the one-sided rates with `2g ≤ 1` and a start below `log(3/2)`: the defect at the moving real time `N(1 + s)` does not rise; no level is followed, no bound at the half time | `LIB/MovingTimeDefectOneSidedRatesRung4D.lean:463`, root 809; `LIB/KleinSandwichAndSpectralSumDerivative4D.lean:186, 271`, root 808 |
| `swapDefect4D_rung_of_oneSided_rates_no_budget` (RNB2) | a box of the side `N ≥ 3` under `1/900` at `b > 0` and `GramSliceOneSidedRates` on `[b, b + δ]` with `2γδ ≤ 1`, at every large truncation: the box of the side `2N` is cold at `b + δ`; NO half-time budget | `LIB/RungFromOneSidedRatesNoBudget4D.lean:170`, root 810 |
| `OneSidedRatesWindowHyp`, `unboundedCold_of_oneSidedRatesWindow_above_strong_window` (RW3), RW4 | the window form of the rates above `1/(430 d)`, one side per cold coupling; (UNB) from it; the finish line with it in the place of (UNB). The hypothesis is NOT PROVED for any carrier and has no converse on file | `LIB/OneSidedRatesWindowNoBudgetUnboundedCold4D.lean:159, 187, 207`, root 811 |
| `cold_of_oneSided_rates_ladder` (LD1), `unboundedCold_of_oneSided_rates_ladder_log` (LD4) | the ladder form: the rates on ONE slice per step along one schedule, with a constant that may depend on the step; along the harmonic schedule from `1/(430 d)` the constant `c (j + 1)` on the slice of the side `16·32^j` is enough (a constant times the logarithm of the side). NOT PROVED for any carrier | `LIB/OneSidedRatesLadderLogOfSideUnboundedCold4D.lean:53, 159`, root 812 |
| `ColdPointRatesHyp`, `unboundedCold_of_coldPointRates` (RC4), `swapDefect4D_rung_of_oneSided_rates_at_cold` (RC2) | THE POINTWISE FORM: the rates asked only at the couplings from `1/(430 d)` on where the truncated defect of the slice at the doubled time is below `log(3/2)`, with the constant `c (j + 1)` at the side `16·32^j`; no bound at the half time, no schedule, no stretch. The weakest form of the rates on file. NOT PROVED for any carrier; no converse on file. (Its first text asked the rates down to the coupling zero and was expected false: repaired the same day, the pair-tensor page 32.8) | `LIB/OneSidedRatesAtColdPointsUnboundedCold4D.lean`, root 814 |
| `clayCompleteCorrelator_of_coldPointRates_farGeometry_twoLoop_and_primitive_or_spectral_layer3B` (CPW1) | the finish line CFP1 with hypothesis 1 written as `ColdPointRatesHyp G L.carrier (1/(430 d)) c`, `c > 0`; none of its three hypotheses is proved | `LIB/ColdPointRatesCorrelatorClayWeld4D.lean`, root 815 |
| `ColdPointRatesFromHyp`, `unboundedCold_of_coldPointRates_from` (RA2), `su2_unboundedCold_of_coldPointRates_above_proved_window` (RA3) | the pointwise form anchored at ANY cold box `(β₀, S₀)`: the rates at the cold couplings from `β₀` on, on the slices of the sides `16 S₀ 32^j`, with the constant `c (j + 1)`, give (UNB); for SU(2) the anchor is the end of the proved window, `β₀ = 241/2000`, so nothing is asked below it. NOT PROVED for any carrier at any anchor | `LIB/ColdPointRatesFromColdAnchorUnboundedCold4D.lean:57, 68, 113`, root 816 |

**Other facts used below.**

| Result | What it says | Place |
|---|---|---|
| `levelsHalve_walk_hypothesis_false`, `not_oneLevel_of_loop` | the hypothesis of LH2 and LH3 of root 799 gives `False`; the Gram slice has a second level at every positive coupling and truncation at least 1 | `LIB/LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D.lean:566, 352`, root 806 |
| `sun_all_center_twists_eaten_and_vortexFreeEnergy_sublinear` | every centre twist of `SU(N)` is eaten; at a FIXED lattice the twist costs `o(β)` as `β → ∞` | `LIB/QuotientGeneralTwistEaterAndFractionalSector4D.lean:853`, root 594 |
| `turan_lower`, `turan_upper` | one link: the pair floor with the constant 2 (by `S4/STILL_REQUIRED` VIII.2) | `LIB/Su2OneLinkSharpRow4D.lean:4545, 4661` |
| `amos_lower`, `amos_upper`, `oneLink_rate`, `linkEnergy_superadditive` | one link at every coupling: Amos' two bounds at every order; the level of the dimension `N + 1` falls at most at the relative rate `1/(β arsinh(1/β))`; the pair floor at every pair of levels. ONE LINK, NO SLICE: an island by the rule of 2026-11-19 (it binds neither `ymExpect4D` nor `swapDefect4D`) | `LIB/AmosBoundsAllOrdersAndOneLinkRate4D.lean:172, 204, 435, 484`, root 813 |
| `swapDefect4D_ge_of_step` | the bond-move decimation (it points to the hot side: sieve row L2) | `LIB/BondMoveDecimation4D.lean:861` |
| `integral_charPlaq_eq_zero` | the Haar integral of a carrier's real character is zero | `LIB/ColdSetStructure4D.lean:267` |
| `oneLoopBetaSlope4D` | the one-loop slope as a kernel statement (by name) | `LIB/ClayCompleteJaffeWittenTarget4D.lean:840`, root 391 |

DESK PROOFS NOT IN THE LIBRARY (the page `S4/pinbox/PAIR_TENSOR_2026-12-05.md`): Identity (PT) (its
section 3); the product theorem (10.4); Theorems A, A′, B (20.2 to 20.4: one link at every coupling;
every slice with the spatial plaquettes switched off, at every coupling, with constants that do not see
the slice); (C1) to (C3) and Theorem C4 (20.6, 20.7: with the plaquettes on, a rate bound whose additive
term carries the number of plaquettes); OPEN there: (AFF) (20.8).

MEASURED ROWS (a sampler's readings certify nothing; `STDLIB/build/aperanton/a1_diag/`, the addendum of
2026-11-30 to `99_MOVES_LEFT.md`): the last cold couplings `0.566, 0.876, 0.966` at the sides 2, 3, 4;
one doubling of the side is worth `0.21` to `0.25` of the coupling (one-loop `0.2575`); the largest
slope of the defect over the coupling is flat in the side for SU(2) (`81, 104, 101, 104, 82` at the
sides 2, 3, 4, 6, 8) and grows for U(1); the flux level is `1.6` to `2.2` times the neutral level on the
slices 4, 6, 8 at the couplings `0.95` to `1.05`.

### 4.3 Hypothesis 2: what is proved beside it

| Result | What it says | Place |
|---|---|---|
| `hmgf_and_hoffB_of_farGeometry_increment` | clause (2a) gives `hmgf` and `hoffB` | `LIB/FarGeometryOneLemmaHmgfHoffB4D.lean:259`, root 775 |
| `spanningCutSet_hmgf_of_large_radii`, `spanningCutSet_hmgf_of_radii_above_coupling` | `hmgf` is free at two ranges of radii (`2R⁴ ≤ c log M`; `R⁴` up to a constant times `β/(1 + log β)`) | `LIB/SpanningCutSetMomentLargeRadiiAndColdPairs4D.lean:167`, root 635; `LIB/SpanningCutSetMomentCouplingRadii4D.lean:437`, root 670 |
| `latticeLeadingMatch_of_twoLoopMatch` | the two-loop matching gives the leading matching | `LIB/SingleAsymptoticFreedomCorrelatorClayWeld4D.lean:343`, root 780 |
| `rescaled_hv_floor_of_offDiag_hLat_af` | the variance floor of the rescaled field from the leading matching | `LIB/UVShortDistanceAFAndAnnulus4D.lean:1054`, root 559 |
| `rescaled_cube_meshContraction_of_cold` | the mesh contraction of the rescaled cube field from cold boxes | `LIB/RescaledScheduleGroundedBridge4D.lean:237`, root 461 |
| `cold_cube_latVar_floor` | (V): the variance floor of the cold cube | `LIB/ColdCubeVarianceFloor4D.lean:490`, root 433 |
| `corrTwoLoopAsymptotic_of_weighted_twoLoop_match`, `lattice_twoLoop_match_scale_unique` | the correlator clause from the lattice matching (by name); the scale of a matching is unique | `LIB/CorrelatorClauseFromLatticeTwoLoopMatching4D.lean:349, 650`, root 776 |
| `ymExpect4D_couplingTied_twoPart_eq`, `condFluctExpect_zero_eq_ymExpect4D`, `couplingTied_staggered_gap_and_oneMode_bed` (CTOB) | step 2.2.a: with the kernel's sharpness `a = κ β`, the one block step of an observable as an exact sum of two parts (the dress of the observable under `ymExpect4D`, the tilt covariance); at sharpness zero the fibre expectation is the fine `ymExpect4D` and the tilt covariance vanishes; on a quadratic bed a gap of the order `1/β` against the bare weight. No bound of the step at weak coupling | `LIB/CouplingTiedStapledObsStepAndDegenerateBeds4D.lean:199, 131, 387`, root 827 |
| `SubGaussianDipoleCollarLayer2AHyp`, `clayCompleteCorrelator_of_unboundedCold_subGaussianDipole_and_algebraicCollar_layer3B` (SGDC); `RiccatiFreeLowEntropyLayer2AHyp`, `probGibbsExpect_exp_le_of_lowEntropy_kl_bound` (LEWC) | CONDITIONAL WELDS: the finish line from (UNB), a typed hypothesis of the second kind (finitely many observables, sub-Gaussian with the proxy `c R⁻⁴` on the good event, whose squares bound the centred annulus field there; the other clauses of Layer 2A) and a typed hypothesis of the third kind. The typed hypotheses are proved for no group; the first was read against the eight shapes of 2026-11-28 to 2026-12-02 on 2026-12-06 and no clause of it was found unmeetable | `LIB/SubGaussianDipoleCollarAndSmallFieldHlow4D.lean:700, 851`, root 830; `LIB/LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D.lean:813, 314`, root 829 |
| `ymExpect4D_su2_tentAnnulus_curl_dipole_mgf_le`, `su2ConvexWilsonBoltzmann4D_pos_gaugeInv_le_and_smallField_eq` (SCWB); `pureUV_tentAnnulus_herbst_dipole_linear_and_quad_mgf_le` (CCEH) | a second weight on the links of SU(2), convex in the plaquette angle, below the Wilson weight and equal to it on small fields; from a Herbst premise for it with the constant `L²/κ`, `κ = β c_a + …`, the moment bound `exp(c R⁻⁴ t²/2)` of a dipole on `ymExpect4D` on the small-field event. THE PREMISE IS PROVED FOR NO COUPLING; read on the free field it fails beyond the radius 66.7 (section 9) | `LIB/SU2ConvexExtendedWilsonBoltzmannHerbstDipole4D.lean:606, 330`, root 834; `LIB/CurvedConvexExtensionHerbstDipoleAndSeamWeld4D.lean:404`, root 833 |
| `ymExpect4D_link_eq_haar`, `weighted_link_marginal_eq_haar`, `sq_integral_le_of_mgf_le`, `su2ConvexWilson_herbst_premise_single_link_floor`, `su2ConvexWilson_herbst_premise_false_for_trace_of_one_link` (SLH) | for every compact group, every box and every link whose endpoints differ: under a continuous gauge-invariant weight the law of that link is Haar measure, so `ymExpect4D` of a continuous function of it is its Haar integral at every coupling; a moment bound `exp(σ² t²/2)` for every `t` gives a second moment of at most `σ²`; the Herbst premise of root 834 for a function of one link with Haar mean zero forces `∫ F² ≤ L²/κ`, and for the trace of one link of SU(2) is false once `L² < κ`. A TEST OF THE SHAPE OF A PREMISE; nothing on a gauge-invariant observable | `LIB/SingleLinkLawIsHaarAndHerbstConstantFloor4D.lean:183, 147, 215, 343, 397`, root 836 |
| `ymExpect4D_nonincident_links_cov_zero`, `weighted_link_orthog_of_farEnd_blind`, `ymExpect4D_su2_smallField_freeVarianceProxy_of_herbst`, `ymExpect4D_su2_tentL2_brascampLieb_linear_and_quad_mgf_le`, `tentProfile_l2_le_inv_pow4` (FVBL) | EXACT, every compact group: a function of one link with Haar mean zero is uncorrelated at every coupling with every continuous function invariant under the gauge change at that link's far endpoint. CONDITIONAL, SU(2): for a GAUGE-INVARIANT dipole, from a moment or Herbst premise for the convex weight with a free variance proxy `σ²`, the bound `exp(σ² t²/2)` on `ymExpect4D` on the small-field event, and with `σ² ≤ ‖W‖²/κ` the collar bound `c R⁻⁴` at every radius (the square norm of a tent with values at most `C/R⁴` is at most `2401 C²/R⁴`). This is the repair of root 834's statement that section 9 names. THE PREMISE IS PROVED FOR NO COUPLING: what is open is `σ² ≤ ‖W‖²/(c β)` for the dipole under the convex weight | `LIB/SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D.lean:196, 134, 314, 448, 371`, root 838 |
| `curvedBlockFibre_plaqDipole_unconditional_subgaussian_mgf`, `curvedBlockFibre_eq_boltzmann_haar_and_midpoint_strong_convex`, `curvedBlockFibre_tentProfile_allRadius_mgf_and_quad_le`, `curvedBlockFibrePlaqDipole_lipschitz_l2`, `kappaBlockFibre` (SBFM) | NO ANALYTIC PREMISE (for step 2.2; its constants are free of the radius and of the box through the block penalty, where root 766's bound on a forest-gauged ball is in the anisotropic flat form): for every compact connected simple Lie group and every doubled torus, on the box `[−r_sf, r_sf]^D` of chart coordinates of ONE block step's non-tree fibre around a background within `2 r_bg` of the identity, with the soft block penalty of sharpness `a > 0` and ANY coarse field, the negative logarithm of the density (Wilson's action, the penalty, the Haar Jacobians) is midpoint strongly convex with the modulus `κ = (β/2) c_a + killingRatio/48` at every `β ≥ 0`, for `2 √m r_sf + r_bg ≤ min(1/20, c_a/(288000 d))`; hence (root 639's Maurey bound) a dipole of 1-Lipschitz plaquette observables with weights `W` has `E exp(t (X − E X)) ≤ exp(384 ‖W‖² t²/κ)`, and a tent of radius `R` the order `R⁻⁴/κ` at every radius. WHAT IT IS NOT: a statement on `ymExpect4D`. The object is an expectation on a box of chart coordinates; the passage from the lattice measure to it, the composition over the scales and the large fields are open; for SU(2) `r_sf ≤ 1.4 · 10⁻⁹`, so the box holds typical fluctuations only at couplings of the order `10¹⁷` and more | `LIB/SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D.lean:2250, 1432, 2782, 2069, 133`, root 841 |
| `condFluctExpect_and_ymExpect4D_chartEvent_eq_boxProbExpect`, `ymExpect4D_indicator_eq_coarseGibbsMean_condFluctExpect`, `treeGaugeFixedNonTree`, `nonTreeChartEvent4D`, `stapledChartNegLogDensity`, `ymExpect4D_chartEvent_zero_sharpness_eq_curvedBlockFibreExpect`, `ymExpect4D_zero_beta_chartEvent_plaqDipole_subgaussian_mgf` (SBCL) | NO ANALYTIC PREMISE, ON `ymExpect4D` (step 2.2; the item (i) of the line of 2026-12-07 02:44 EST): for every compact connected simple Lie group, every doubled torus, every sharpness `a` and coupling `β`, every non-tree background `W_bg` and every chart radius below the Haar chart radius: (1) the one-step tower law `ymExpect4D(1_G F) = coarseGibbsMean(condFluctExpect(1_G F))` for every measurable event and continuous `F`; (2) the projection of a fine configuration to its non-tree links after the tree gauge inside the blocks, with unit Jacobian; (3) on the chart event around `W_bg`, for a continuous observable invariant under the gauge changes inside the blocks, `condFluctExpect` equals the event's conditional weight times `boxProbExpect` with the density `stapledChartNegLogDensity` (Wilson's action, the exact logarithm of the block kernel, the Haar Jacobians), and `ymExpect4D` on the event is the coarse Gibbs mean of that product. WHAT IT IS NOT: at `a > 0` the density is not root 841's (they agree at `a = 0`, where the step is trivial), so root 841's convexity is not yet a statement on it; one event around one background (no cover of the fibre, no bound of the complement); one step. Its moment bound binds `ymExpect4D` at the coupling zero only | `LIB/SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D.lean:749, 215, 288, 592, 610, 1438, 1501`, root 842 |
| `stapledChartNegLogDensity_toron_midpoint_strong_convex`, `condFluctExpect_toron_chartEvent_plaqDipole_subgaussian_mgf`, `condFluctExpect_toron_chartEvent_tent_allRadius_mgf`, `su2_antipodal_toron_flat_aligned_and_large_link`, `log_stapledLinkNorm_midpoint_diff_le`, `lasso_two_step_wire_ratio_eq`, `kappaStapledChart` (TSCM) | NO ANALYTIC PREMISE, ON `condFluctExpect` (step 2.2; the item (ii) of the line of 2026-12-07 12:09 EST): for every compact connected simple Lie group, every doubled torus, the sharpness `a = a_ker β` with `0 < a_ker ≤ 1/(10¹⁷ d²)`, every coupling `β ≥ 0`: around a non-tree background whose fine plaquettes are within `2 r_plaq` of the identity and a coarse field `V` within `2 r_align` of every stapled path of the background, with `2 √m r_sf + r_plaq + r_align ≤ c_a/(10¹² d)`, root 842's EXACT density is midpoint strongly convex on the box with the modulus `(β/8) c_a + killingRatio/48`; hence on the chart event `condFluctExpect(1_G exp(t (X − E_cond))) ≤ exp((6144 ‖W‖²/(β c_a)) t²/2)` for a dipole of plaquette observables, and the order `R⁻⁴/β` for a tent at every radius. No link of the background is asked near the identity (the witness: a centre toron of SU(2), flat and aligned, with a link at the distance `2√2`). THE SIZE: `c_a = a_ker/64`; for SU(2) the half side of the box, the plaquette deviation and the misalignment are at most about `5.6 · 10⁻³³`, and the proxy's constant is about `1.6 · 10²³/β`. WHAT IT IS NOT: a bound of the probability of the chart event or of the aligned coarse fields; a statement at the levels below the top of a tower of block steps, where the density is the effective weight's; the composition. ONE OPTION LINE in the library text is not in the scratch text (a heartbeat limit before the first theorem named; under the library's module name the proof timed out at the default) | `LIB/ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D.lean:4863, 5471, 5624, 6011, 3550, 210, 177`, root 844 |
| `iterTowerExpect4D_indicator_topConfig_eq_ymExpect4D`, `iterTowerBoltzmann4D_partition_eq`, `towerLevelWeight`, `towerLevelWeight_zero_eq_iterStapledBoltzmann4D`, `weightCondFluctExpect_chartEvent_eq_boxProbExpect`; `iterTowerExpect4D_adapted_subgaussian_mgf_composition`, `ymExpect4D_multiscale_chart_largeField_mgf_split`; `dyadic_physical_tent_variance_sum_le`, `ymExpect4D_oneStep_toron_tent_small_large_mgf_bound` (MIST) | BY PART (step 2.2 and step 2.3's frame). (1) NO PREMISE, ON `ymExpect4D`: the tower of `r` block steps as one joint measure on the product of the levels' configuration spaces, with Wilson's partition function and Wilson's marginal at the finest level; the effective weight of each level (Wilson's at the finest, `iterStapledBoltzmann4D` at the coarsest). (2) NO PREMISE: root 842's chart identity with any continuous positive weight invariant under the gauge changes inside the blocks in the place of Wilson's, hence at every level. (3) A CONDITIONAL WELD: on the good events of every level, `E[exp(t (X_r − X_0))] ≤ exp((Σ_k σ_k²) t²/2)` for an adapted continuous family `X_k`, and the split of `ymExpect4D(exp(t (X − μ_0)))` into that bound and the term on the complement; THE HYPOTHESIS is, at each level `k < r`, the bound `exp(σ_k² t²/2)` of the conditional moment of `X_{k+1} − X_k` under the EFFECTIVE weight of the level `k + 1`; at the top level root 844 gives it on its box; below the top no module does. (4) A geometric sum. (5) The one-step weld to root 844 for a family of backgrounds aligned on an event of coarse fields, the complement left as a term. A second model of the same tower is root 566's `iterTrajExpect`; no statement relates the two | `LIB/MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D.lean:454, 435, 488, 561, 842; 1106, 1363; 1481, 1512`, root 845 |
| `canonicalCoarseBg`, `canonicalCoarseBg_stapledPathHolonomy_eq`, `canonicalCoarseBg_plaquetteHolonomy4D_cases`, `canonicalCoarseChart_covers_smallPlaq_and_alignedWire`, `stapledBlockKer_wire_misalignment_le`, `iterTowerExpect4D_canonicalStepGoodEvent_compl_le`, `iterTowerExpect4D_fullMeasure_canonical_tent_mgf_bound` (CCPW) | NO ANALYTIC PREMISE, FOR ONE BLOCK STEP AT THE TOP LEVEL (step 2.2). (1) The background built from the coarse field (`1` on the intra-cell non-tree links, the coarse link's value on the cell-crossing links): continuous in the coarse field; EVERY stapled path's holonomy equals the coarse link for EVERY coarse field (root 844's alignment hypothesis is met with the radius zero); its fine plaquettes are `1` or a coarse plaquette. (2) The cover: fine plaquettes with deficits below `δ_f` and coarse wires with deficits below `δ_w` put the pair of fields in the chart event around that background. (3) The conditional tail of one coarse link's misalignment given a small-field fine field, pointwise, `C_wire exp(−(a_ker δ_w/16) β₀)`; with the library's Peierls bound of one plaquette, the complement of the one-step good event is at most `(∏ Nc) C_lf exp(−c_lf β₀)`, `c_lf = min(δ_f/2, a_ker δ_w/16)`; and the tent's moment under the full measure, centred at the conditional chart mean, is at most the sub-Gaussian term plus the complement term. FOR SU(2): `δ_f ≤ 1.3 · 10⁻⁶⁹`, `c_lf ≤ 1.6 · 10⁻⁸⁵`. WHAT IT IS NOT: content on the schedule's boxes, where the volume is `exp(10.77 β_std)` times a constant and the complement term is above 1 at every coupling; the pyramid's volume in the place of the lattice's does not suffice either (section 9, the road closed on 2026-12-07) | `LIB/CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D.lean:217, 398, 479, 855, 1188, 1604, 2391`, root 847 |

### 4.4 Hypothesis 3: what is proved beside it

| Result | What it says | Place |
|---|---|---|
| the five clustering conjuncts of the former bundle | they follow from the cold boxes and `m ≤ K m` | `SYN` 9T to 9Y (line 1386); `LIB/IdentityCoverClusterDischarge4D.lean`, root 669 |
| `clusterFree_of_cloverAndEvenJet` | the clover and even-jet kernel bundle gives the cluster-free bundle | `LIB/IdentityCoverClusterFreeLatticeLimitCorrelatorWeld4D.lean:256`, root 785 |
| `exists_twoLoopRemainder` (LLC0) | every sequence of couplings is a two-loop schedule with a remainder | `LIB/LatticeLimitTargetCorrelatorRoutes4D.lean:113`, root 784 |
| `latticeLimitTarget_of_algebraicCollarAtLatticeLimit`, `AlgebraicCollarLayer3BAtLatticeLimitHyp` (ACSG) | a CONDITIONAL WELD: the lattice-limit target from a typed hypothesis with algebraic collar bounds in place of a lattice-unit mass; the typed hypothesis is proved for no group; READ AGAINST THE EIGHT SHAPES ON 2026-12-07: ITS COLLAR CLAUSE IS OF THE SHAPE D5 (for one event, a conditional bound at EVERY exterior together with a tail `exp(−γ R)`; `SYN` 9CB item 4, Row 41: the two cannot both hold on the scaling schedule, ARGUED in the Maxwell picture), a pair the finish line's own bundle does not carry (`LIB/IdentityCoverClusterDischarge4D.lean:454` to 479 asks the moment under the full measure), so the weld moves the third hypothesis onto a statement that asks MORE than the finish line; root 837 shows the clause forces `1 ≤ M_mom` and is met at the coupling zero; the file's ratios of a "gap" are arithmetic on the fields of that hypothesis | `LIB/AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D.lean:807, 792`, root 828 |
| `FullMeasureAlgebraicCollarLayer3BAtLatticeLimitHyp`, `latticeLimitTarget_of_fullMeasureAlgebraicCollarAtLatticeLimit`, `fullMeasureMaster_of_algebraicCollarMaster`, `fullMeasureJointCollar_forces_one_le_M_mgf_and_refutes_lt_one` (FMAC) | a CONDITIONAL WELD: root 828's typed hypothesis with the COLLAR clause restated as the finish line's own (an event and variables with a joint exponential moment under `ymExpect4D`; no exterior named); it follows from root 828's hypothesis and gives the reduced bundle of root 693 and the lattice-limit target; the collar clause forces `1 ≤ M_mgf` and is met at the coupling zero. Proved for no group at a positive coupling. READ ON 2026-12-07: ITS SHORT-DISTANCE EXPANSION CLAUSE STILL CARRIES THE PAIR OF D5 (a bound with constants independent of `W` at every exterior `W` of an event `G_ball` whose complement is at most `C exp(−γ R)` in the lattice radius; ARGUED not meetable as typed on the scaling schedule), where root 693's bundle and the 46-clause bundle state that clause on correlators with spectators under the full measure | `LIB/FullMeasureAlgebraicCollarContinuumSO4RepairAndDegenerateCheck4D.lean:1062, 1076, 668, 1161`, root 840 |
| `outright_zeroPremise_kind5_signs_and_all22_kind6_sectorLaws`; `hypercubicReflWiredTower4D`, `hypercubicReflWiredTower4D_signedPerm384_and_outright_kinds123`, `outright_zeroPremise_kind5_clause16_on_zeroShift`, `hrefl_sc_asymp_all46_of_fullMeasureCollar_clause13`, `layer3BClusterFree_of_remaining13DynamicClauses` (OZPK) | IN TWO PARTS. (1) FOR EVERY TOWER (step 3.7 and the sign half of step 3.6, at one choice of the sector data): with every channel a basis channel and every non-tag channel its own sector of rank zero, conjuncts 14, 15 and 17 to 38 of the bundle hold. The choice commits the limit field of every non-tag channel to be a scalar under rotations (through conjunct 39). (2) AT ONE FIXED TOWER (the canonical multipliers, a power of the inverse spacing with no factor of the coupling; every non-tag channel summed over the 384 signed permutations; no subtraction of shorter words): conjuncts 1 to 5 and 10 to 12; conjunct 16 from the joint clause; exact invariance of the lattice functions of the non-tag channels under the 384; and a CONDITIONAL WELD of the bundle from the other 13 conjuncts AT THAT TOWER. READ ON 2026-12-07 (ARGUED, not compiled; `STDLIB/build/aperanton/exothen2/unify/agy/desk/LAYER3B_FIXED_TOWER_AUDIT_2026-12-07.md`): AT THAT TOWER FOUR OF THE 13 CANNOT HOLD. The stress channel under `a^(−4)` is `g₀²` times the canonical stress tensor and its correlations tend to zero along the schedule (the floor of conjunct 42; the generator clause of conjunct 43). A word `[p,q]` under `a^(−8)` with no subtraction is `a^(−8)[δs_p δs_q − mean] + a^(−4)(s̄_q chan₁[p] + s̄_p chan₁[q])`, an algebraic identity, so its functions are unbounded (conjuncts 13 and 39). So the weld does not shorten hypothesis 3; part (1) does. The statement that would: the conjuncts of kinds 1, 2, 3, 5, 6 for every base tower of a class given by laws, the tower left free (not in the library) | `LIB/OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean:327; 874, 1499, 1948, 2509, 3185`, root 843 |
| `layer3BClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv`, `layer3BClusterFree_of_freeBaseTowerClass_and_remaining13DynamicClauses`; `outright_kind5_signs_and_all22_kind6_of_kroneckerEquiv`, `freeBaseTower_outright_kinds123`, `hrefl_sc_asymp_freeBaseTower_of_fullMeasureCollar_clause13`; `tunedHypercubicReflWiredTower4D`, `tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0`, `twoLoopBetaSchedule_polyBounded` (FBTC) | A REDUCTION OF THE BUNDLE WITH NO STRENGTHENING AND NO FIXED TOWER (steps 3.2, 3.3, 3.4, 3.6 and 3.7 for a class; the form named on 2026-12-07 12:09 EST). (1) For EVERY base tower `b`, limit `z_tr ≠ 0`, exponent map `p_uv` and partition of the non-tag channels into Kronecker multiplets, under three laws (`HasPolyBoundedRenormMultipliers4D`; `IsReflWiredRenormPackage4D`; `Tendsto b.Z_trace_mix atTop (𝓝 z_tr)`): conjuncts 1 to 5, 10 to 12 and 14 to 38 hold at `riemLoopCenteredRenormTower4D … b` (conjunct 16 from the joint clause), and the bundle follows from the other 13 (6 to 9, 13, 39 to 46) at those witnesses; its second theorem is the case of rank zero. (2) THE CLASS IS NOT ROOT 843'S FIXED TOWER: `tunedHypercubicReflWiredTower4D` (stress multipliers `z · β_G m · a_m^(−4)`; mixing lists with symmetrized subtractions of words no longer than the word) satisfies the three laws, so the two obstructions of the audit note do not stand against the class. WHAT IT IS NOT: any of the 13 for any tower; that the class holds a tower with the 13. WHAT THE CLASS STILL FIXES: the Kronecker sector package (every channel one component of one tensor multiplet; all non-tag channels in complete multiplets of `4^rank`); the mixing lists of the figure-eight loops and of the electric-magnetic heads, with floors of their multipliers; the weld's side conditions `F_sc.wilsonPlaq = L.carrier.wilsonPlaq`, `K → ∞`, `0 < ℓ_conf`. AFTER IT HYPOTHESIS 3 READS: a tower of the class with 13 conjuncts | `LIB/FreeBaseTowerClassLayer3BReduction4D.lean:1880, 2212; 265, 422, 1571; 2577, 3108, 2663`, root 846 |

### 4.5 The sealed target

| Result | What it says | Place |
|---|---|---|
| `clayComplete4D_of_eventuallyCold_twoLoop`, `faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold` | the sealed target along the two-loop schedule from cold boxes there (by name) | `LIB/TwoLoopScheduleColdnessAndSlopeBridge4D.lean:275, 345`, root 674 |
| `subExpMGF_fourLayer_clayComplete4D` (MGFW3a) | the sealed target from `hcold_sc` and the three bundles | `LIB/SubExpMGFFourLayerMasterWeld4D.lean:4483`, root 625 |

## 5. The steps

### PHASE 1. Hypothesis 1, by ONE rung asked at every cold coupling (no stretch is computed)

**EXIT of the phase.** A library theorem with no open hypothesis:
`UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)` for a simply connected compact simple `G` with
its faithful carrier of record (first for `SU(2)`), hence `hstep` by the equivalence of root 702.

**The statement to prove, in the form with the least ask on file (the RUNG).** LC6 of root 803: for
every ceiling `B` there is a step `δ > 0` such that every cold coupling `b` in `[1/(430 d), B]` has ONE
side `N` with `swapDefect4D b N ≤ aW 4` on whose slice `(4N)³` the levels can be matched so that no
level at `b + δ` has lost more than half of its gap at `b` (`LevelsHalve G (slice4 N) C.rep b (b + δ) K`
at every large truncation `K`). The same content in the other coins on file: the tilt rung `TiltRung`
(root 805); the edge step `hstep` (root 702); the one-sided rate at the last cold couplings (root 798);
no barrier (root 633). SINCE 2026-12-06 (root 811), THE RUNG IN THE RATES WITH NO HALF-TIME BUDGET:
`OneSidedRatesWindowHyp G C (1/(430 d))`: for every ceiling `B` a step `δ > 0` and a constant `γ` with
`2γδ ≤ 1` such that every cold coupling `b` in `[1/(430 d), B]` has ONE side `N ≥ 3` with
`swapDefect4D b N ≤ aW 4` on whose slice `(4N)³` no gap closes faster than at the relative rate `γ`
at any coupling of `[b, b + δ]` (`GramSliceOneSidedRates`, at every large truncation). It gives (UNB)
(`unboundedCold_of_oneSidedRatesWindow_above_strong_window`) and stands in the finish line in the place
of (UNB) (RW4 of the same module). It is NOT PROVED for any carrier and has no converse on file.

**Where it is free and where it is open.** Free: `b ≤ 1/(430 d)` (side one), and the graded Dobrushin
base `18 d β < 1` (root 787). Open: every coupling above.

#### Step 1.0 (BUILD; from the operator's pasted plan of 2026-12-06, only for the route through (A)). The rung from the one-sided rates, with no half-time budget

- EXIT (as built; it differs from the exit typed in the paste, said below): a library theorem that gives
  the cold box of the doubled side at `b + δ` from a box under `1/900` at `b` and the one-sided rates on
  `[b, b + δ]` with `2γδ ≤ 1`, with no bound at the half time; and (UNB) from the window form of it.
- RESULT (2026-12-06 05:31 EST by the clock). THE EXIT IS MET. (A) is NOT PROVED; (UNB) is NOT PROVED; no
  line of the meter moved. Four modules, each built by Lake with the clean mark, each with a probe and an
  axioms record ending `LEAN_RC=0` (`propext, Classical.choice, Quot.sound`); commit `42c9e5829f`; the root
  built after their lines, 10104 jobs, rc 0 (`titlefix/root_klein1206`):
  - root 808, `LIB/KleinSandwichAndSpectralSumDerivative4D.lean`: `klein_two_sided` (a two-sided trace
    sandwich through the doubly stochastic squared overlaps of two eigenbases) and
    `hasDerivAt_spectralSum_param` (the derivative of `Σ_k F(β, λ_k(β))` with no eigenvalue differentiated
    and no eigenvector asked to be continuous);
  - root 809, `LIB/MovingTimeDefectOneSidedRatesRung4D.lean`: `pathDefect_one_le_zero` (along a path of real
    symmetric matrices with non-negative eigenvalues, the one-sided rates with `2g ≤ 1` and a start below
    `log(3/2)`: the defect at the moving real time `N(1 + s)` does not rise from `s = 0` to `s = 1`);
  - root 810, `LIB/RungFromOneSidedRatesNoBudget4D.lean`: `swapDefect4D_rung_of_oneSided_rates_no_budget`
    (RNB2; asks `b > 0`, `N ≥ 3`);
  - root 811, `LIB/OneSidedRatesWindowNoBudgetUnboundedCold4D.lean`: `OneSidedRatesWindowHyp`,
    `unboundedCold_of_oneSidedRatesWindow_above_strong_window`, and the finish line with it (RW4).
  The stakes, the degenerate instances and the records: `S4/pinbox/PAIR_TENSOR_2026-12-05.md`, sections 28
  and 29; the build records, `unify/klein`.
- WHAT WAS NOT BUILT. The exit typed in the paste, `normTrace (b + δ) K (2N) ≤ normTrace b K N`, is not
  proved: from the comparison of the truncated defects one gets the square of the right side only. The
  rung, which is what that comparison was for, is proved without it.
- WHAT THE STEP CHANGED. Root 798's form of the rates carried the half-time budget in its hypothesis.
  The statement that now stands in the place of (UNB) is about the rates of the levels and nothing else.
  It is not smaller than (A): it IS (A) in the coin of the rates.
- WHAT THE WINDOW FORM ASKS BEYOND (UNB) (ARGUED, this desk, 2026-12-06; not compiled). It asks the rates at
  EVERY cold coupling of a window, so it fails at any point of the coupling's axis where a gap of the wide
  slices closes at an unbounded relative rate: a critical point, and also a first-order point of the bulk
  (two vacua whose levels cross with a splitting that falls with the volume). (UNB) and the gain
  (`ColdGainOn`) do not fail at such a point when cold couplings lie beyond it. So for `SU(N)`, `N ≥ 5`, with
  Wilson's action (section 3.V) the window form of the rates is expected FALSE as typed while (UNB) is
  expected true; for `SU(2)` with Wilson's action no such point is known on the axis. A proof of the rates
  for `SU(2)` must therefore use what separates Wilson's weight from a mixed weight with a critical end
  point near the axis; on one link that is the pair floor (`turan_lower`, `c1 = 2`: two units of flux on a
  link never cost less than twice one unit).
- THE RATES ON THE EXACT BEDS ALREADY ON FILE (point 4 of the routine; read, no new run): the one-site slice
  of 2T with its commutators, Row 91 of `S4/HCOMP_ROWS_2026-11-30.md`: `−β d ln dN/dβ` of the lowest flux-free
  level is below `2.69 β` at every coupling read, by a factor `2.7` at `0.75` and `4.7` at `2.5` (RATE1 HELD);
  the split of the rate on the one-site bed and on the rows with the abelian foil beside it, the pair-tensor
  page's section 24. No bed on file holds a slice wide enough to read a rate at the scale of a calm box.

- AFTER STEP 1.0, ON THE SAME LINE (2026-12-06 08:08 EST by the clock; three modules; (A) is NOT PROVED; (UNB)
  is NOT PROVED; no line of the meter moved).
  ROOT 812 (the pair-tensor page's section 30): the walk uses the rates on ONE slice per step, so the constant
  may grow with the side as long as the steps have a divergent sum; a constant times the logarithm of the side
  is enough, a positive power of the side is not.
  ROOT 814 (section 32): the proof of root 809 uses the rates only at the points where the moving defect is
  below `log(3/2)`; the statement now says so. THE STATEMENT TO PROVE ON THIS LINE IS NOW
  `ColdPointRatesHyp G C (1/(430 d)) c` FOR ONE `c > 0` (`LIB/OneSidedRatesAtColdPointsUnboundedCold4D.lean`; its
  first text had no lower end of the coupling and was expected FALSE, repaired at 08:29 EST): at every
  coupling from `1/(430 d)` on
  where the truncated defect of the slice of the side `16·32^j` at the time `2·16·32^j` is below
  `log(3/2)`, every positive excited level of that slice approaches the vacuum at a relative rate at most
  `c (j + 1)` times its gap. It is a statement about cold boxes alone: nothing is asked at a coupling that is not
  cold, nothing at the half time, and no schedule is named (the harmonic schedule and the anchor at `1/(430 d)`
  are inside the proof). The rates at every coupling give it (the probe's fourth known answer). It is not
  known to follow from (UNB).
  ROOT 813 (section 31) IS AN ISLAND: one link, no slice; by the operator's rule of 2026-11-19 it does not
  count on the lattice four (said as a correction on the pair-tensor page's 32.0). Its content: Amos' two
  bounds at every order from one function whose derivative is a square; Theorem A of that page's section 20
  (the rate of one link at every coupling); Turán's inequality at every order; the pair floor of one link at
  every pair of levels. No further module of that kind is staked on this line.
  ON FILE AND MISSED BY THE SEARCH OF SECTION 32.1 (found in this page's own table after the landing):
  `exactAxis0Defect_antitone` (`LIB/BalabanSeamCancellation4D.lean:300`): the exact defect at integer times
  falls with the time at every coupling, with no coldness asked. CP2 of root 814 is the form the moving time
  needs (one matrix, real times, the truncated spectrum) and is proved in the cold case only.

#### Step 1.1 (FIND). The crossing property

"What is not on file anywhere is a property of Wilson's measure for SU(2) in four dimensions that acts
at the scale of the correlation length and fails on the foils" (`99_MOVES_LEFT.md`, section 5). The
step is to find that property and prove the rung from it. Its candidates, in order:

**C1. THE COMPLETED SQUARE (the main line, by the operator's order of 2026-12-05).**
- Statement: a transport field `X` on the slice with `∂_β H + [Â_X, H] ≥ −κ H`, `H = −log(T_β/λ₀)`, on
  the positive levels of the slices of the just-calmed boxes, `κ` bounded on bounded ranges of the
  coupling and free of the side (the form (CS-H) of `S4/pinbox/PAIR_TENSOR_2026-12-05.md`, section 13).
  In words: the excess of the action carried by an excited state over the vacuum is at most a constant
  times its gap.
- Consumer in the library: `GeneratorFormAt` → `oneSided_of_generatorFormAt` (root 796) →
  `OneSidedRatesAtLastColdHyp` (root 798), or LH0 → `LevelsHalve` → LC6 (roots 799, 803).
- On file beside it: the desk proofs listed at the end of 4.2; the exact beds `pairtensor.c`,
  `pairform.c`, `pairgen.c`, `pairdeep.c`, `pair2.c`, `linkbound.c` in `S4/pinbox/`.
- Known against the simple forms: with no transport the additive term carries the number of plaquettes
  (Theorem C4); the operator form "the vacuum-subtracted action is form-bounded by the Hamiltonian"
  fails by the square root of the volume even for independent sites; every tool of the rates track
  holds for the circle group, where the statement fails at its transition (the note of 2026-12-05,
  night). So the transport must carry a term that exists only for a non-abelian group (ARGUED).
- Acts.
  - **1.1.C1.a** (desk). Answer the four admission questions for C1 in writing here. For question 3:
    write the rate of a level in the frame of the dilation of the fluctuation field (the transport that
    is exact for the Gaussian part) and isolate what that frame leaves: the commutator term
    `½ ⟨F, [A, A]⟩`, which is absent for the circle group, and the terms of the group's compactness.
    State (A) as a bound of the excess of each over the vacuum. (The content of this act is this desk's
    proposal of 2026-12-06; ARGUED, not on any earlier page under these words: search `S4/pinbox/` and
    `CAMP` 69.48 for it first.)
  - **1.1.C1.b** (desk, with the one-site beds on file). Read the excess of the commutator term against
    the gap on the one-site bed with its commutators (the bed `CAMP` 69.25 asks for; `chainN_rate.sh`),
    at the couplings on file. KILL if the quotient grows with the bed at a fixed coupling.
  - **1.1.C1.L** (the line; in the kernel; placed here on 2026-12-06, section 11). The goal of the rung at
    the first couplings above the proved window, in the form C1 feeds (`cold_next_of_levelsHalve`,
    `LIB/LevelsHalveAboveAColdCouplingAndOneSideWindow4D.lean:51`, from one-sided rates of the Gram slice
    that a `GeneratorFormAt` with a NAMED transport gives), worked until it compiles or until the subgoal
    that blocks it is written under this heading. With it, the line of question 3: where the bound of the
    part of the rate that is not the commutator term uses Wilson's weight and the simply connected group.
    KILL of C1 if the blocking subgoal is the rung itself with no part of it discharged by the frame; C2 is
    then the current candidate.
    STAKE (2026-12-06 02:38 EST by the clock, before the module). The library's certificate
    `GeneratorFormAt W lam k₀ c` asks for SOME frame matrix `a`
    (`LIB/PairLawChainFormAndOneStepSlope4D.lean:557`). For levels that are pairwise distinct the matrix
    `a k l = −W k l/(lam l − lam k)` cancels every off-diagonal entry, so the certificate holds if and only
    if the one-sided rates of PC7 hold. Module `GeneratorFormIffOneSidedRatesDistinctLevels4D`: GF1, the
    converse of PC7; GF2, the equivalence. Searched: no declaration of the library concludes
    `GeneratorFormAt`. Degenerate instances: one level (both sides hold, nothing is asked); two equal levels
    are outside the statement (ARGUED: there the certificate asks the same of every branch of the level).
    RESULT OF ACT L (2026-12-06 03:40 EST by the clock). THE KILL LINE OF ACT L IS MET: THE FRAME AS A
    METHOD IS ENDED. (A) is NOT PROVED and stays the level form of hypothesis 1; (UNB) is NOT PROVED.
    IN THE LIBRARY (root 807, commit `abb2aa4eb2`; built by Lake, 9224 of 9224, no warning or error line
    naming the module; the root built after its line, 10100 jobs, record `titlefix/root_gfi1206`; the
    probe's three known answers and the axioms file end `LEAN_RC=0`):
    `GeneratorFormIffOneSidedRatesDistinctLevels4D`, GF1 `generatorFormAt_of_oneSided` and GF2
    `generatorFormAt_iff_oneSided`, as staked.
    WHAT IT SAYS OF THE RUNG'S GOAL IN C1'S FORM. A frame matrix cancels every off-diagonal entry; what is
    left is the diagonal, which is the one-sided rates, which is the rung. No part of the rung is
    discharged by the frame: the blocking subgoal is `GramSliceOneSidedRates` on the stretch with a rate
    free of the side and of the truncation, which is (A). A certificate with a RESTRICTED frame (a
    transport field of the slice's law) has no object in the library; by acts a and b its natural frame
    isolates the small part of the rate, and no line by which the rest is bounded is on file.
    WHAT ENDS AND WHAT STAYS. Ended: the search for a frame that makes the frame derivative a square.
    Not ended: (A) itself. Staying for the other candidates: Identity (F) and its case of no frame, exact
    and checked (the pair-tensor page, sections 23 and 24); the bed program with the split of the rate
    (`S4/pinbox/chainNc.c`); section 25 of that page (the rates on a stretch give the rung with no
    budget; a desk proof, not in the library); GF2. Decision 2 of section 8 named the completed square
    the main line on the operator's order of 2026-12-05; this kill is by the line written above on
    2026-12-06, and it is the operator's to reverse by one dated line of section 11. C2 IS THE CURRENT
    CANDIDATE. Acts c and d of C1 are not done.
  - **1.1.C1.c** (proof). The bound of the commutator term's excess at a side below the correlation
    length (the small-volume regime, where the fluctuation field is small).
  - **1.1.C1.d** (proof). The bound at the just-calmed side. This is the crossing.
- KILL LINE of C1: act a finds no term that fails for the circle group; or act b's kill; or act d meets
  the correlation volume as a factor in every form tried (the factor the six desk attempts of the
  reading log's 28.5 met).
- **RESULT OF ACT a (2026-12-06 01:20 EST by the clock; desk). (A) is NOT PROVED. C1's kill line is NOT met by
  act a.** The derivation and the check are section 23 of `S4/pinbox/PAIR_TENSOR_2026-12-05.md`; the program is
  `S4/pinbox/dilframe.c` (its stakes in its header before its first run), its record `dilframe.out`. The four
  admission answers:
  1. THE CONSUMER (question 1). The conclusion of C1 is the one-sided rate at every level. Its chain in the
     library, read at the statements today: `GeneratorFormAt` (`LIB/PairLawChainFormAndOneStepSlope4D.lean:557`,
     root 796) → `gramSliceOneSidedRates_of_generatorForm` (`LIB/OneSidedRayleighRatesUnboundedCold4D.lean:554`,
     root 798) → `GramSliceOneSidedRates` (its line 241). Three facts of that reading. (i) The library's levels
     are those of `gramSlice` (`LIB/LatticeGaugeModel4D.lean:1874`): the transfer matrix of the weight cut to its
     Taylor polynomial of the degree `K` (`wPoly`, its line 1528). The statement is asked at every large `K`,
     with the rate and the step free of `K` and of the side. (ii) NOT IN THE LIBRARY: the weld from
     `GramSliceOneSidedRates` on a stretch to `LevelsHalve` (`LIB/LevelsHalvingUnboundedCold4D.lean:125`), the
     hypothesis of LC6 (`LIB/LevelsHalveAboveAColdCouplingAndOneSideWindow4D.lean:148`, root 803). LH0 (line 53
     of the former) is its scalar step and no declaration uses it; no declaration concludes `LevelsHalve` but
     `levelsHalve_self`. It is a BUILD of step 1.2 whose method is known (ARGUED: `e^{γβ} ε` is nondecreasing on
     every analytic branch, hence on every ordered level; at a multiple level the rates are those of a suitable
     basis, which the generator form supplies). (iii) The other consumer, `OneSidedRatesAtLastColdHyp` (line 448
     of its file), asks in addition the budget `2γ D_K(N) ≤ S_max` with `S_max δ ≤ 1/1950`; decision 4 keeps LC6.
  2. THE POWERS OF THE SIDE (question 2). By Identity (F) (the page's 23.1, PROVED there) the rate of a level is
     the excess over the vacuum of the mean of ONE function of two slices: the layer's action differentiated in
     the frame of a field `X`. The mean in each level is the same in every frame, and it is extensive (a sum over
     the `(4N)³` sites). A bound of the two means one by one keeps the number of plaquettes (Theorem C4); the
     spread of the function under the pair law keeps its square root (the note of 2026-12-05, night). The side
     leaves only in a form that has the vacuum as an exact null vector and passes the product test: (CS-H) with
     `X` a transport (the page's 10.4 and 13.3 (d)). What then remains is the correlation volume. ARGUED: (A)
     holds exactly when the excess of each local term in a level is of the size of the level's energy density,
     summed over the level's support (the lattice form of "the mass of a state is the mean of the trace of the
     stress tensor in it"); for the commutator term that count is free of the scale at `d = 4` alone. No
     logarithm of the side is spent; one is allowed (root 701).
  3. THE LINE THAT FAILS ON THE FOILS (question 3). The frame is the gauge-covariant dilation of the fluctuation
     field, `X = −∇Φ/(2β)`, `Φ` half the squared distance from the gauge orbit of the slice to the trivial
     configuration (the link-wise dilation has a zero gauge average and is the frame `X = 0`: the page's 23.2,
     PROVED there). In it the Gaussian part costs nothing and `ρ_k = Exc_k(𝒲_comm) + Exc_k(𝒲_cpt)`: the
     commutator term (`½⟨F, [A, A]⟩` to the leading order) and the terms of the group's compactness (the
     non-quadratic part of the characters, the curvature of the group, the Haar density, the cut set of `Φ`).
     (A) is the bound of the sum by `κ ε_k`; as two bounds, (A-comm) and (A-cpt). KNOWN ANSWER, PROVED on the
     page (23.5): in the model of the constant modes the excess of the commutator energy is `ε_k/3` for every
     level and (A) holds with equality, `κ = 1/(3β)` (a virial identity). THE FOILS (ARGUED). For the circle
     group `𝒲_comm ≡ 0` and its rates are `Exc_k(𝒲_cpt)` alone; (UNB) is false for the circle, so (A-cpt) fails
     for it. The line that fails is THE FLOOR: when the compactness terms decay along the walk, the circle's
     levels fall to the Gaussian levels (of the order `1/N`), while for SU(2) the commutator term lifts the flat
     directions and that floor moves at the virial rate. A finite group has no fluctuation field and no
     transverse oscillator at its flat configurations: the same line. In five dimensions the vertex is not
     marginal (its dimension `3(d − 2)/2 + 1` is `d` at `d = 4` alone): the floor falls away with the scale.
  4. WHAT IS USED OF WILSON'S MEASURE AND OF THE CARRIER (question 4). (i) `T ≥ 0` (the product theorem 10.4; the
     levels `θ_k ≥ 0`). (ii) The weight is `exp(β Re χ)` of a FAITHFUL representation: the character has one
     nondegenerate maximum on the group, so the fluctuation field and its dilation exist around one background
     up to gauge; a centre-blind carrier has a maximum at every centre element. (iii) A Lie algebra with no
     centre: `𝒲_comm ≢ 0`, and the quartic form of the constant modes vanishes on commuting families alone,
     where the transverse oscillators lift it (C1 of `S4/pinbox/PURITY_FORM_2026-12-05.md`; the reading log's
     line 2227). (iv) The group is simply connected (`SimplyConnectedSpace G` in the finish line): ARGUED, no
     integer charge sits in the cut set of `Φ` (the circle's monopoles are the jumps of an integer lift).
     (v) The dimension four: the vertex is marginal. (vi) The form of the weight on the compact part (no bulk
     point for SU(2) and SU(3) on Wilson's axis): act d says where it uses it.
  WHAT ACT a FIXES FOR THE ACTS AFTER IT. (A-cpt) cannot be proved by steps that hold for the circle: the two
  bounds are proved together, through the floor. The frame at weak coupling is the dilation; at strong coupling
  it is worse than no frame (the cut locus), and the transport field is the frame there. READINGS on the
  one-loop bed (no commutator term on it; `dilframe.out`, two resolutions): Identity (F) HELD in the radial and
  in the conformal frame, and two planted sign faults were REFUTED; the spread of the function in the radial
  frame over no frame is `3.24, 0.695, 0.152, 0.080, 0.038` at `β = 0.5, 1, 2, 4, 8`; the transport field over
  the dilation at the vacuum's peak is `0.37, 0.87, 1.11, 1.06, 1.03`; the excess of the compactness terms over
  the gap, `ρ_k/ε_k`, is at most `0.83` at `0.5`, `0.43` at `1`, `0.20` at `2`, `0.041` at `4`, and negative at
  `8`.
- **THE KILL TEST OF ACT a, READ AGAIN (2026-12-06 01:59 EST by the clock; after a side note forwarded by the
  operator during the run of act b). (A) is NOT PROVED.** The note says: the commutator term is zero for the
  circle, so the circle fails in the compactness terms, which SU(2) has too; the bound of those terms for SU(2)
  is where the difficulty went, and it may be as hard as the whole problem; does "kill line NOT met" stand? The
  reading, in three parts.
  (i) BY ITS LETTER the kill line ("act a finds no term that fails for the circle group") is not met: the frame
  leaves a term that the circle does not have. That stands.
  (ii) ONE SENTENCE OF ANSWER 3 IS WITHDRAWN: "The line that fails is THE FLOOR". The floor is not a line of an
  argument that C1 has. It is a mechanism, proved in the model of the constant modes, which is a box SMALLER
  than the correlation length; the rung is asked on a box much larger, and at that side "the levels stay above
  a floor that moves at a bounded rate" is (A) said again. So question 3 is answered for the TERM and NOT for
  the LINE. By rule 6 of section 1 no proof line of act c or of act d is written before the line is written
  under this heading.
  (iii) WHAT THE FINDING DOES TO THE WORTH OF C1 (ARGUED, at the desk), by the range of the coupling. WEAK
  COUPLING: the compactness terms at the scale of the lattice are small for the circle and for SU(2) alike. The
  circle is then free, its boxes are hot, and the rung is not asked of it. For SU(2) the rate is the excess of
  the commutator term, and (A) there is (A-comm). THE CROSSOVER: the compactness terms are of the order one.
  There the circle (at its transition), a centre-blind carrier and the mixed action beyond its end point FAIL
  (A-cpt), and Wilson's SU(2) is observed not to (no bulk point on its axis). The commutator term is not what
  tells these apart there. What does, on file: the one-link floor of Turán's kind, which Wilson's weight has and
  which Q8 and a weight heavy in the adjoint character do not have (`turan_lower`, `turan_upper`,
  `LIB/Su2OneLinkSharpRow4D.lean:4545, 4661`); and that a simply connected group has no free defect (the sheets
  that bound its defects cost action). No transport frame on file uses either fact. So in the crossover C1's
  statement is as strong as "no bulk point on Wilson's axis", and the frame of act a gives no hold on it. The
  note is right in substance: this is where C1 is decided (the line of question 3; its act d).
  WHAT THIS READING CHANGES: the order of the acts, nothing. Act b goes on (a reading; no proof line). Its
  runner gained the abelian foil on the same beds and the quotient of the rest beside the commutator quotient
  (`S4/pinbox/chainNc_D.sh`, written before its cells): the kill line of act b as written watches a quantity
  that is identically zero for an abelian group, so by itself it cannot refuse the foil it is there to refuse.
- **RESULT OF ACT b (2026-12-06 02:31 EST by the clock). (A) is NOT PROVED. No meter of section 0 moved. C1's
  kill line is NOT met by act b, and the line of act b is shown blind to the abelian foil.** The record is
  section 24 of `S4/pinbox/PAIR_TENSOR_2026-12-05.md`; the program is `S4/pinbox/chainNc.c` (the bed program of
  record with the split of the rate by (C2) added), its runners `chainNc.sh` and `chainNc_D.sh` (stakes in
  their headers before their cells), the reading `chainNc.read.txt`.
  KNOWN ANSWERS: the levels on file MET; (C2) against a finite difference of the gaps MET on 59 level readings
  on its second reading (the first reading FAILED at one of 33; a five-point difference at that cell agrees
  with the split to `1e−8`: the fault was the three-point formula); for the abelian group Z4 the commutator
  excess is zero on 26 readings; the lowest flux-free level of the Z4 row is twice the lowest odd level of the
  Ising strip, by Kaufman's closed form, at 17 cells to `4e−9`.
  THE READING. (i) The quotient of the commutator plaquettes, `Q = −Exc(V23)/ε`, is NEGATIVE for the lowest
  flux-free level at every cell of 2T and of Q8 (the level carries less commutator energy than the vacuum).
  My prediction of its direction on the one-site bed was REFUTED at its last step. In size it is at most
  `0.28` and at most a sixth of the rate; on Q8, where three beds exist, its increments fall. By the rule
  fixed before the run the kill line reads "the cells themselves": 2T at one and at two sites
  `−0.020, −0.140` (1.50) and `−0.002, −0.013` (2.00). (ii) The abelian foil's rate grows with the bed, about
  one unit a site, with `Q` identically zero: Z4 at 1.00 reads `1.10, 2.28, 3.71, 5.25` at one to four sites.
  The growth is in the part that is not the commutator term. (iii) 2T from one site to two: the rate reads
  `0.91, 1.51` (1.00), `0.73, 1.11` (1.50), `0.61, 0.03` (2.00). Two beds do not tell a bounded growth from an
  unbounded one, and a third does not fit this host. (iv) These beds are rows one site thick, the
  two-dimensional reduction of the slice; they do not decide (A) on a wide slice.

**C2. THE BRIDGE AT ONE COUPLING (no walk in the coupling; `S4/STILL_REQUIRED_2026-12-04.md` VIII.2).**
- Statement: at unboundedly many couplings, a side that is flux-cold (every centre-twist ratio near
  one, `y(β; L) ≤ 1/492`), and the missing lemma (L-IZ-DRESS) in its three parts: (P1) the pair floor
  (the lowest flux-free level is at least `c1` times the thread's at the flux-cold scale); (P2) the
  joining law (widening the slice eight times lowers the flux-free levels by at most a factor `c2`);
  (P3) the count of the flux-free levels below a bar. `c1 c2` of about `0.3` suffices.
- Consumer: `unboundedCold_iff_neutralColdFluxSeqHyp` (root 633) or
  `unboundedCold_of_compact_ceiling_neutral_and_flux_steps` (root 702).
- On file beside it: `turan_lower`, `turan_upper` (one link, `c1 = 2`); root 594 (twists eaten); the
  library's own words on what is missing (`SpatialSectorExchangeAndNeutralDoubling4D`, root 685: an
  upper bound of the flux-free defect at the doubled side from the flux-free defect alone); the measured
  rows (`c1` about `0.45` to `0.6`, `c2` about 1).
- Acts: **1.1.C2.a** the four admission questions; **1.1.C2.b** (P2) in its strong form as a desk
  theorem or its counter-instance on the exact corpus on file; **1.1.C2.c** (P1); **1.1.C2.d** (P3) and
  the flux half.
  **1.1.C2.e** (named by the desk on 2026-12-06 under the operator's order of that date, section 11) the
  step of the flux weight in the side at ONE coupling of order one (the short regime of the working
  note's (P3)), in the letters of the periodic box. READ FIRST, before any desk line: the working note
  whole; the reading log's 47.3 to 47.5, 50.2, 50.3, 50.10, 52.2, 52.8. EXIT: one typed statement, with
  its value for the circle group written first, and a library theorem or a desk identity checked on an
  exact bed on file. KILL: it fails on an exact bed of the group, or no line of it fails for the foils.
  RESULT OF ACT e (2026-12-06 22:29 EST by the clock; (UNB) is NOT PROVED; (A) is NOT PROVED). EXIT MET, by
  root 822, `LIB/PeriodicBoxVortexSpreadAndCoPlaneStackStep4D.lean` (texts of the session f0b73852, stake
  and scratch records in commit `ed2a3a24a1`; Lake's clean mark; the root built, 10115 jobs).
  THE TYPED STATEMENT: `DyadicTwistRatioStepLaw` (line 838): along the sides `2^k L₀` at one coupling, the
  worst twist ratio rises by a fixed `δ > 0` per doubling while it is at most `1 − 1/326`. ITS VALUE FOR THE
  CIRCLE, WRITTEN FIRST: the two steps of a doubling cancel (`r ↦ r^{1/4} ↦ r`, line 183), so the law is
  false for the circle model at every coupling (`u1_refutes_dyadicTwistRatioStepLaw`, line 847). THE LIBRARY
  THEOREMS: the exact doubling for every compact group with a central sign twist
  (`periodicCubeDouble_twistRatio_eq`, line 771: the spreading step in the flux odds
  `u = (1 − r)/(1 + r)`, the stacking step in the twist ratio `r`, each with its defect term) and the
  consumer (`su2_cold80_of_dyadicTwistStep_and_neutralCold160`, line 903: the law and the neutral sector's
  coldness give a cold box). THE LAW ITSELF IS A HYPOTHESIS. WHERE ITS CONTENT IS (desk): with the defect
  terms set to zero the doubling is `r ↦ D(D(r)⁴)⁴`, `D(x) = (1 − x)/(1 + x)`, whose ends attract and whose
  one inner fixed point `r* ≈ 0.199` repels; so on a hot box the whole step is in the two defect terms.
  SAID FIRST, WITHDRAWN: a bridge from the box to its bond-moved image, told to the operator at about
  21:40 EST, is ruled out by the reading log's lines 2505, 1058 and 414, which were read after the message;
  the count of the six words of the turn-taking map against the one-loop law agrees with them
  (`unify/pbvs/KITCHEN_AND_REAL_DOUBLING_2026-12-06.md`).
  **1.1.C2.f** (named by the desk on 2026-12-06 at the exit of act e, section 11) the proof line of the
  typed step law of root 822 at ONE coupling of order one. READ FIRST: the working note's sections 1 to 4
  and 12; the log's 47.3, 50.3 (f), 50.10, 52.5, 52.8, 52.9, 59.3; the note
  `unify/pbvs/KITCHEN_AND_REAL_DOUBLING_2026-12-06.md`. INSTRUMENT IN THE LIBRARY: the doubling identity
  of root 822, on the periodic box; since 2026-12-07 its form in the coupling, root 837 (the logarithm of
  the ratio of the two twist ratios is the integral over the coupling of the difference of the two excess
  actions), and the order "stack first" with the threshold of the defect-free map, root 835. NOT INSTRUMENTS (corrected 2026-12-06 23:24 EST): roots 823 and 825,
  the pinned box; by root 826 its deficit and its stiffness are zero at every coupling and every size, so
  nothing passes from it to the periodic box. A stiffness with content needs one group element carried to
  every plaquette of the stack in a common frame (the working note's (W1) to (W3); the desk note's section
  10). EXIT: a library theorem, at a coupling above the
  proved window and on hot boxes of every side, that gives a rise of the twist ratio under doubling (the
  law of root 822, or the bound of one of its two defect terms on the side the law needs), by an argument
  one of whose lines is written to fail for the circle group; or a desk identity for it checked on an exact
  bed on file. KILL: the statement fails on an exact bed of the group, or no line of it fails for the foils.
- KILL LINE: a part refuted on the exact corpus on file, or no line that fails for the foils.
- RESULT OF ACT a (2026-12-06 03:40 EST by the clock; a desk act; nothing here is a library statement;
  (UNB) is NOT PROVED).
  1. CONSUMER. `unboundedCold_iff_neutralColdFluxSeqHyp`
     (`LIB/NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D.lean:212`, root 633): above every bound
     a coupling and a side on which the neutral sector is cold at `1/160` and the flux sum of the half
     box is at most `1/325`. By that module's G5 the hypothesis is (UNB) itself written in the sectors of
     the twists: C2 is not a smaller statement, it is the statement at ONE coupling.
  2. THE POWERS OF THE SIDE. None is spent on a walk: no coupling is moved. A count is spent once, in the
     step from a flux-cold side `L` to the neutral sector at `8L` ((P3) against `exp(−55 c1 c2)`).
  3. THE FOILS. For the FLUX HALF no argument is on file at any coupling above the proved window, so
     there is no line to fail. What exists is the statement, and it fails for the foils as it must
     (ARGUED): for the circle group at weak coupling the flux weights of the symmetric box are those of a
     free field, `exp(−e²/(2β))` for the flux `e`, the same at every side, so no side is flux-cold; in five
     dimensions the same weights tend to one with the side; a finite group at weak coupling is frozen and
     every sector weighs the same. QUESTION 3 IS NOT ANSWERED: C2 has no proof line for its flux half.
  4. THE PROPERTY USED. Root 594 (twists eaten): with a faithful carrier on the simply connected group
     the twisted sector holds a flat configuration, so a twist costs no action at the classical level;
     for the circle group a unit of flux costs `β (2π)²/2` times a ratio of sides, the same at every
     scale. So for SU(2) the whole cost of a twist is an effect of the fluctuations, and the flux half
     says that this cost falls when the side is doubled.
  THE FLUX HALF AS ONE STATEMENT AT ONE COUPLING (written on this date; ARGUED; NOT PROVED. CORRECTED
  03:42 EST: its first writing said "tested on no bed"; a search of the rows by content, made after that
  writing and not before it, found one sampled doubling of it on file, Row 78, quoted below): THE STEP
  LAW OF THE TWIST. With `y(β; N)` the flux sum of the symmetric box: for every ceiling
  `B` a function `η > 0` on `(0, 1)` such that `y(β; 2N) ≤ y(β; N) − η(y(β; N))` for every `β ≤ B` and
  every side `N`. It gives a flux-cold side at EVERY coupling below the ceiling in finitely many
  doublings, with no walk in the coupling. It is 't Hooft's criterion in step form; read as physics it is
  the sign of the running of the coupling that the twist defines. It fails for the three foils for the
  reasons of item 3. WHAT IS KNOWN AGAINST A PROOF BY THE TOOLS ON FILE: reflection positivity gives
  `|Tr(T^n Ĉ)| ≤ Tr T^n` for every group, the circle group included, so alone it cannot give the step;
  the exact corpus holds no symmetric four-dimensional box beyond one site, and in two dimensions every
  group obeys the step law (the circle group too).
  SAMPLED ON FILE (Row 78 of `S4/HCOMP_ROWS_2026-11-30.md`, 2026-12-04; the twist function of the
  symmetric box with its four known answers met; the standard coupling): the twist half falls from the
  side 4 to the side 8 at the three couplings read, `0.7851 ± 0.0008` to `−0.0049 ± 0.0081` at 2.00,
  `0.9329 ± 0.0003` to `0.1236 ± 0.0091` at 2.20, `0.9762 ± 0.0001` to `0.8179 ± 0.0025` at 2.40. One
  doubling at three couplings, sampled: a reading, and by section 7 no ladder of such readings crosses.
  WHERE C2 STANDS: not killed (no part is refuted); not admitted to a proof line (question 3).
- ACT b, WHAT THE EXACT CORPUS SAYS (2026-12-06 03:42 EST; read from the records on file, no new run).
  (P2) in its strong form (the flux-free level counted against the width does not fall) has NO
  COUNTER-INSTANCE on the corpus: Q8 rows at the coupling 1.0, `n dN = 1.779, 1.864, 1.906, 1.949` at the
  widths 1 to 4 (the width 4 from `S4/pinbox/chainN2_w4.out`, every sector's residual below `2e-12`; its
  stakes J1, J4, J5 HELD at 1.0 and at 0.75, where `n dN` rises from `4.148` to `5.294`); 2T at two sites
  (Row 86). It is NOT a desk theorem: no proof of it is on file or found on this date, and the library's
  own words on what is missing stand (an upper bound of the flux-free defect at the doubled side from
  the flux-free defect alone). Act b stays the current step until one of its two endings exists.
- ACT b, A READING OF THE STRONG FORM'S SIZE (2026-12-06 05:36 EST by the clock; arithmetic on numbers already
  on file, no new run; nothing here is a library statement; (UNB) is NOT PROVED). The strong form is the law
  J1 of Row 86: `n dN(n) ≥ (n − 1) dN(n − 1)`, the level may fall like one over the width. Over one doubling
  it keeps the factor `1/2`; over the eight-fold widening of the lemma it keeps `c2 = 1/8`. The lemma
  (`S4/STILL_REQUIRED_2026-12-04.md` VII) needs `c1 c2` of about `0.3`. So with the strong form alone it needs
  `c1 ≥ 2.4`; the one proved value is `c1 = 2` on one link (`turan_lower`), and the measured values on slices
  wide in three directions are `0.45` to `0.6`. With those, `55 c1 c2` is `3.1` to `4.1` and ONE level already
  weighs `0.017` to `0.045` at the time `8L`, against the lemma's `1/320` for all levels. SO THE STRONG FORM,
  PROVED OR NOT, DOES NOT SUPPLY (P2) AT THE SIZE THE BRIDGE NEEDS. What the bridge needs of (P2), at the
  measured `c1`: each doubling of the width keeps at least the fraction `(0.3/c1)^(1/3)`, that is `0.79` to
  `0.87`, of the lowest flux-free level, at the flux-cold scale. READ BESIDE IT on the rows of record (Row 86
  and its addenda; Q8, a foil): the factor of one doubling of the width is `0.52` (widths 1 to 2) and `0.52`
  (2 to 4) at the coupling 1.0, where J1 holds with margins of 2 to 5 per cent; `0.68` and `0.84` at 0.75;
  `0.86` (1 to 2) at 0.5. So on that foil the strong form holds at 1.0 exactly where the size the bridge
  needs fails, and the size is met only where the level has stopped falling. (P2) AS THE BRIDGE NEEDS IT IS
  THEREFORE NOT A SCALING LAW OF THE KIND OF J1; it is the statement that at the flux-cold scale the lowest
  flux-free level has stopped falling with the width. ACT b AS TYPED IS CLOSED BY THIS READING (neither of its
  two endings exists, and neither would serve the bridge); (P2) is carried in C2 at the size written here.
  C2 is not killed: no part is refuted on a bed of the group itself.
- THE OPERATOR'S ORDER AFTER 03:44 EST OF 2026-12-06: "prove the step law of the twist". RESULT (2026-12-06
  03:59 EST by the clock): NOT PROVED. (UNB) is NOT PROVED. No meter moved.
  SAID FIRST: THE STEP LAW OF THE TWIST WAS NOT NEW ON THIS DATE. A search of the library by content, made
  after the order and not before the paragraph above was written, finds the statement on file under other
  names, with its consumers, its foils and its mechanism; each module says it is not proved:
  (i) the ledger's (H1) and 50.10(1), "the twist ratios of Wilson's SU(2) measure tend to one in the side"
  (`LIB/PeriodicTwistWalshAndThickVortexStiffness4D.lean`, "What this file does not prove");
  (ii) its conditional form with a consumer to (UNB): `CoarseWindowThickEquilibrationHyp`
  (`LIB/ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D.lean:1423`, root 686) and
  `SUNFiniteWindowNeutralTwistHyp` (`LIB/ThickTubeSpreadJensenAndSectorContraction4D.lean:947`, root 708);
  (iii) the foils as theorems: the saddle action of a spread twist is free of the side in four dimensions and
  grows with it in five (TVSD1); the circle group's spread identity and its floor `exp(−π²β) ≤ Zt/Z` (TVSD2);
  (iv) the mechanism by name, the paramagnetic slope `11/(12π²)` (TVSD3): a model of the stiffness, not a
  theorem about Wilson's measure;
  (v) the obstruction to the variational road as a theorem: a constant Cartan shift that is not central
  multiplies a plaquette's mean by `1 − (2(n−1)/n²)(1 − cos θ)` (TTSJ3, item 3), the class average this desk
  derived a second time on this date;
  (vi) the time half of the step: `fluxSum_double_le_of_slabNeutralDefect`
  (`LIB/SpatialSectorExchangeAndNeutralDoubling4D.lean:1965`, root 685): the flux sum at the doubled time is
  at most `exp(slab neutral defect)` times its square. Three more modules stand beside these
  (`KovacsTomboulisCosetTwistIdentity4D`, `PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D`,
  `PeriodicTwistFluxColdAndSUNFrustratedBarrier4D`), each with the same sentence under "does not prove".
  WHAT WAS TRIED AFTER THE ORDER, AND WHERE EACH STOPS.
  1. The time half alone. PROVED HERE (arithmetic; not a library statement): the bound (vi) is attained, and
     the flux ratio can RISE under a doubling of the time when the neutral sector is hot, for a transfer
     matrix that is symmetric, has positive entries, is positive semi-definite on each sector and commutes
     with a free involution. On two copies of 11 points, with `u` the uniform unit vector and `ε = 0.05`:
     even block `(1 − ε) u uᵀ + ε I` (levels `1` and ten times `ε`), odd block `0.9 u uᵀ`; the two blocks of
     the matrix, half the sum and half the difference, have non-negative entries. The twist ratio is `0.25`
     at the time 1, `0.117` at the time 2, `0.208` at the time 4; the flux ratio is `0.6`, then `0.790`. So
     positivity of the kernel, reflection positivity in the time and the exchange law do not give the step:
     it needs the levels of the neutral sector.
  2. The variational road (a measure-preserving map with a small mean cost): for every left multiplication
     it stops at (v), by the gauge invariance of the measure (ARGUED): the mean of the moved action sees the
     link elements one by one and not the background's plaquettes.
  3. The symmetric box at the hot end (ARGUED): with the twist eaten (root 594) the twisted sector has
     isolated flat configurations and the untwisted one a four-dimensional family of them, so at a fixed
     side the twist ratio is of the order `β^{−2}`; its change under a doubling of the side is the running
     of the coupling at the scale of the box. That is the block step carried to this one observable (C3's
     (W-a) to (W-c); step 2.2 of this page). No line of it is on file for any observable.
  THE TYPED STATEMENT AT ITS DEGENERATE INSTANCE (ARGUED): "every side `N`" asks more than the consumer
  needs, and at the smallest sides at weak coupling the change under a doubling is a lattice effect whose
  sign is not known to this desk; the library's form asks one coarse side per coupling, which is enough.
  WHAT WOULD PROVE IT (acts; none done): (a) the block step with the twist as its observable, from the bare
  coupling `β ≤ B` to the side `exp((β − β_IR)/c₁)`, giving the thick ratio within `ε_thick` of one; (b) the
  thin remainder `ε_thin` (a Peierls bound), with `ε_thick + ε_thin ≤ 1/281`; (c) the neutral sector cold at
  `1/140` at that side. These are the three clauses of `CoarseWindowThickEquilibrationHyp` as typed.
  Question 3 of C2 stays unanswered.
- RESULT OF ACT c (2026-12-06 08:08 EST by the clock; a desk act and one module; (UNB) is NOT PROVED; (P1) is
  NOT PROVED on any slice wider than one site).
  1. SEARCHED FIRST (the library and the rows, by content). The library holds Turán's inequality on one link
     at one order, in five modules (`turan_lower`, `turan_upper`; `amos_riccati_lower_bound`;
     `bessel_turan_catalan_identity`; `su2_turan_polynomial_identity_and_pos`; `so3_quotient_turan_det_neg`),
     and no pair floor on a slice. The rows hold the exact corpus: Row 82 (one site with its commutators: the
     quotient of the lowest flux-free level to twice the thread is `1.226, 1.434, 1.723` on 2T and
     `1.301, 1.856, 2.793` on 2O; `0.963` at one cell of Q8; with an adjoint term it falls to `0.29` and
     `0.43`), Row 84 (two sites: `0.667, 0.455` against the thread along the wide side), Row 86.
  2. IN THE LIBRARY SINCE THIS ACT: root 813, `linkEnergy_superadditive`
     (`LIB/AmosBoundsAllOrdersAndOneLinkRate4D.lean:484`): on ONE link the level of the dimension `M + N + 1`
     is at least the sum of the levels of the dimensions `M + 1` and `N + 1`, at every coupling (Turán at
     every order, from Amos' two bounds). It is the instance "one link" of (P1) at every pair of levels. IT IS
     AN ISLAND: no slice is in it, and by the rule of 2026-11-19 it does not count on the lattice four.
  3. THE DEGENERATE INSTANCE "SPATIAL PLAQUETTES OFF" (ARGUED; arithmetic on the known answers E1, E2 of
     Row 84). With the plaquettes off, on a slice of the side `L ≥ 2` the lowest thread costs `L e₂` and the
     lowest flux-free level `4 e₂` (a loop round one plaquette), `e₂` the first level of one link. The
     flux-cold side is the least `L` with `L² e₂ ≥ 6.89`, so the quotient at that side is `4/L`, about
     `4 √(e₂/6.89)`, and `e₂ → 0` at weak coupling (root 813's `amos_lower`): on that lattice NO constant
     `c1 > 0` serves every coupling. So a proof of (P1) for Wilson's slice must use the spatial plaquettes
     and the equivalence of the time with the three directions of the slice; the one-link inequality carried
     link by link gives the opposite of what is needed at weak coupling.
  4. QUESTION 3 FOR (P1). The one-link germ (the coefficients of the weight in the representations are
     log-concave) fails for a finite group (Q8: it reads `cosh b ≤ 1`) and for the mixed action (Row 82);
     these are the foils where a flux-free level can fall while the thread stays heavy (the end point of the
     mixed action). It does not fail for the circle group or in five dimensions; those are the flux half's to
     exclude. On a wide slice there is NO proof line.
  5. WHAT (P1) IS, IN ONE SENTENCE: at the side where the flux sectors have become cold, the lowest flux-free
     level times the side is at least `6.89 c1`: a floor of the gap in units of the inverse side, at one side
     per coupling.
  WHERE (P1) STANDS: NOT PROVED on any slice wider than one site; not refuted on a bed of the group itself.
  ACT c ENDS WITH NO THEOREM THAT COUNTS FOR C2 (root 813 is an island). Section 0 moves to 1.1.C2.d, the
  next act in this page's order.
- RESULT OF ACT d (2026-12-06 08:38 EST by the clock; a desk act; nothing here is a library statement; (UNB) is
  NOT PROVED; (P3) and the flux half are NOT PROVED).
  1. (P3), SEARCHED FIRST (the library by content; the headers of the four modules that match were read). The
     library holds no count of the levels of a slice. It holds what stands in a count's place and why one is
     needed: the half-time sum (`halfSum_sq_le`, `halfTime_le_count`, `LIB/GibbsLogSlopeLevels.lean`, its D19:
     the count of the levels is the worst case of the half-time sum) and `energy_defect_unbounded`
     (`LIB/GibbsEnergyDefectControl.lean:87`: at a fixed defect the energy sum is not bounded without a count).
     The rows: Row 86 (the levels below `2 dN` on Q8 rows at the coupling 1.0: 7 or more, 4, 2 at the widths
     1, 2, 3).
  2. (P3), WHAT A COUNT COSTS (ARGUED). The number of flux-free levels of the wide slice with a gap at most `E`
     is at most `e^{tE}` times the flux-free normalised trace of that slice at the time `t`, for every `t`
     (Chebyshev). The premise of the bridge speaks of the slice of the side `L` and of its flux sectors; it
     gives no trace of the flux-free sector of the slice of the side `8L` at any time. The bound of that trace
     that needs nothing carries the volume of the wide slice in its exponent, against the lemma's
     `exp(-55 c1 c2)`. So (P3) at the size the lemma needs (a count of the order of ten thousand below the
     bar) is a bound of the flux-free sector of the wide slice at a time below `8L`: a half-time bound. The
     route through the rates no longer asks one (roots 810 to 816); the bridge still does.
  3. THE FLUX HALF. Its result is written above, under the operator's order of 03:44 EST: the step law of the
     twist, NOT PROVED; on file as the ledger's (H1) and 50.10(1); its time half is
     `fluxSum_double_le_of_slabNeutralDefect`; the three acts (a), (b), (c) that would prove it are named
     there and none is done. This act adds nothing to it.
  WHERE C2 STANDS AFTER ITS FOUR ACTS: no part is proved on a slice wider than one site; no part is refuted on
  a bed of the group itself. Question 3 is answered for the STATEMENTS of its parts (the flux half excludes the
  circle group and five dimensions; (P1) excludes a finite group and the end point of the mixed action) and for
  NO proof line, because no proof line exists. By rule 6 of section 1, C2 does not keep the step: acts b and d
  ended with no library theorem, no identity checked on an exact bed, and no kill line, and act c with a
  theorem of one link that does not count. C2 IS NOT KILLED. Section 0 moves to 1.1.C3.b.
- THE COMPLEMENT OF THE WEAK STEP (2026-12-06 15:02 EST by the clock; written under the operator's order of
  this date, after a side note: "figure out and pursue in full the complimentary method that CAN prove it";
  a reading of what is on file, with one act named; (UNB) is NOT PROVED; (A) is NOT PROVED; no meter moved).
  1. THE NOTE'S POINT IS RIGHT. The block step of step 2.2 has a small parameter only at weak coupling.
     Built, it gives a gain between cold couplings above a threshold `β₁`. By `unboundedCold_of_coldGain`
     (`LIB/ColdGainOneTargetWeakCoupling4D.lean:61`) the gain gives (UNB) with ONE cold coupling at or above
     `β₁`. The proved window ends at `241/2000`. So with the weak step built, what stays open is exactly
     ONE cold box at ONE coupling at or above the threshold of the weak step (in the letters of the
     published format: the band of `unboundedCold_of_uvCone_and_band_cold`,
     `LIB/CrossoverContractReading4D.lean:96`). A walk from the window to `β₁` asks the rung at couplings
     of order one, where the block step has no small parameter: the same stretch.
  2. WHAT THE COMPLEMENT IS. A statement at ONE coupling, in the side: from a hot box to a cold box by
     doubling the side. It is this candidate, C2. Its typed form is the pair of root 633 (the neutral
     sector cold at `1/160` and the flux sum at most `1/325`, at one coupling and one side). It compares no
     two couplings, so the foil of a bulk transition does not bind it. Section 7's reason against compute
     holds for it too: the box is too large at every coupling above the reach of the window.
  3. WHERE THE RECORD HOLDS ITS METHOD. The one proof in the public record of a non-abelian crossing at
     every coupling is the two-dimensional one (the map note of 2026-11-22; the reading log's 44 to 50): a
     one-sided fall of a stiffness at every scale, from an exact identity and a lower bound of a variance,
     with no block step. The tree's gauge form of it is
     `STDLIB/build/aperanton/readlog_2026-11-22/INVENTION-2026-11-24.md` ((P1) and (CW1) to (CW4) exact;
     the two regimes (P3)). Its section 12 says where it is parked: at a bound, at a finite coupling, of the
     variance of the score along the one-loop field; beside it the flux-free half and the passage from a
     pinned box to the periodic one (the log's 52.8). Every first-order route (Jensen's inequality with a
     frame, a variational state, a measure-preserving map) is on file with its stop: it pays an area term
     that only a statement exact at the second order removes (the log's 59.3).
  4. THE ACT NAMED (rule 4, the harder of the two pieces first): **1.1.C2.e**, written in the acts above.

**C3. THE BLOCK-STEP RUNG (roots 804, 805; `SYN` 9DV to 9DY).**
- Statement: `TiltRung C b (b + δ)` at every cold coupling. It splits (ARGUED): (W-a) the effective
  couplings stay small over the finitely many block steps of one rung; (W-b) the size of the remainder
  after those steps; (W-c) the response of a cold box to that remainder (`PairTiltBoundAtCold`).
- On file beside it: the block-step modules (`HotOrbitAndSoftBlock4D` root 225,
  `CovariantSoftBlockStep4D` root 458, `CovariantStapledBlockGauge4D` root 469, `GradedBridgeReduction4D`
  root 470, `UVMultiscalePolymerDescent4D` root 491, `DressedDobrushinColdBase4D` root 526,
  `DressedBlockedTheory4D` root 544, `IntraBlockHessianDecay4D` root 547); the block-step papers read
  at their pages (`SYN` 9DY): they do NOT supply the weak step; the standalone build's reduction of the
  unpublished coupling-sequence theorem to an easy half (compiled there) and two lemmas
  (`YM/OPEN/ledger/d4-balaban-the-pages.md`, section 14).
- Known about (W-c) (ARGUED, this desk, 2026-12-06): the crude bound of the slope along a tilt is
  (number of sites of the box) × (remainder per site) × (defect). It keeps a cold box cold only for a
  remainder per site below about `2^k/(16^k V₀)` at the depth `k`: the depth of the cold box does NOT
  pay for the volume (it gains `2^k` against `16^k`). What (W-c) needs is the cancellation between the
  excited states' means and the vacuum's: the remainder's excess of the order (gap × side). That is
  the content of (A).
- Acts: **1.1.C3.a** the admission questions; **1.1.C3.b** (W-c) by the excess, not by the crude bound;
  **1.1.C3.c** (W-a), (W-b); **1.1.C3.d** (named by the desk on 2026-12-06, section 11) the rung with a
  soft last blocking: whether `TiltRung C b b'` says more than that `b` and `b'` are cold.
- KILL LINE: (W-c) keeps the volume as a factor in every form tried.
- RESULT OF ACT a (2026-12-06 05:42 EST by the clock; a desk act, the consumer read at its statement;
  nothing here is a library statement; (UNB) is NOT PROVED).
  1. CONSUMER. `unboundedCold_of_tiltLadder_from_strong_window` (TR5,
     `LIB/TiltRungLadderCrossoverAndWeakStep4D.lean:147`, root 805), from `TiltRung C b b'` (line 59): a
     coarse side `M`, two lists of sharpnesses and a loss `ε ≥ 0` with the box of the side
     `2^(length) M` at `b` plus `ε` under `1/80`, and `PairTiltBoundAtCold`
     (`LIB/ColdTiltTransferBetweenTwoWeightPairs4D.lean:270`, root 804): along the geometric
     interpolation of the two blocked pairs of weights, the slope of the defect is at most `ε` at the
     tilts where the tilted defect is under the bar.
  2. THE POWERS OF THE SIDE. They sit in `ε`: the slope along the tilt is a sum over the sites of the
     coarse box of the difference of the two blocked weights' logarithms, and the only bound on file is
     the crude one (sites × remainder per site × defect), which the page's own note above shows loses
     `16^k` against `2^k`.
  3. THE FOILS. No line of a proof of `PairTiltBoundAtCold` with a loss free of the side is on file, so
     there is no line to fail. The statement fails for the foils as it must (ARGUED): at a point where the
     gaps of the wide slices close, the slope along a tilt that crosses it is not bounded at the cold
     tilts. QUESTION 3 IS NOT ANSWERED.
  4. THE PROPERTY USED. None beyond positivity of the blocked weights (root 804's own hypotheses).
  WHERE C3 STANDS: not killed (its kill line speaks of every form tried, and one form was tried); not
  admitted to a proof line. Its open part (W-c) is (A) in the coin of the tilts.
- RESULT OF ACT b (2026-12-06 11:53 EST by the clock; a desk act, done under the operator's order of about
  11:05 EST to prove the statement of root 816 by invention; nothing here is a library statement; (UNB) is NOT
  PROVED; (A) is NOT PROVED).
  1. READ FIRST, at their statements: `gramSlice` (`LIB/LatticeGaugeModel4D.lean:1874`) and
     `GramSliceOneSidedRates` (`LIB/OneSidedRayleighRatesUnboundedCold4D.lean:241`); `InterfaceICrit.hdoub`
     (`LIB/MassGapChain.lean:140`) and `dyadic_decay` (`LIB/ColdSetStructure4D.lean:492`); the header of root
     497; `TiltRung` and `PairTiltBoundAtCold`; section 9 of this page; section 20 of the pair-tensor page.
  2. THE EXCESS, IN FIVE FORMS, EACH WITH THE PLACE WHERE THE VOLUME ENTERS (ARGUED at the desk except where
     marked PROVED HERE; `T = W K W` is the transfer operator of a slice, `𝒫` its chain, C1 of the pair-tensor
     page's 20.6, and `g` an eigenfunction with `𝒫 g = e^{−ε} g` and norm one in `L²(π)`):
     (i) the electric part by Jensen's inequality, with the potential as a contraction: Theorem C4 of 20.7
         again. The additive term is the vacuum's distance from the classical bound.
     (ii) the rung of ONE time step, `Tr(T'^{τ+1})² Tr(T^{2τ}) ≤ Tr(T^τ)² Tr(T'^{2τ+2})`, from the inequality
         of Cauchy and Schwarz for the trace, `Tr(T^τ T'^{τ+1})² ≤ Tr(T^{2τ}) Tr(T'^{2τ+2})`. What is left is
         that `T^τ` has no smaller mean in the state of `T'` than in its own. That asks the overlap of the two
         vacua, which falls like `exp(−c (step)² × volume)`.
     (iii) the Hamiltonian limit: `log Tr exp(−a C + θ A)` is jointly convex in `(a, θ)`, its recession
         function is minus the vacuum energy, and the defect is its convexity defect along a ray from the
         origin. The inequality `Φ(x + y) ≤ Φ(x) + Φ^∞(y)` gives the rung with a loss equal to the curvature
         of the vacuum energy across the couplings: `(step)² × volume`.
     (iv) PROVED HERE. For every `r`, with `φ = (1 − 𝒫)^{−1}(r − π(r))`:
         `Cov_π(g², r) = (1 − e^{−2ε}) (E_{g²π}[φ] − E_{γπ}[φ])`, `γ = (𝒫(g²) − (𝒫g)²)/(1 − e^{−2ε})`.
         Proof: `(1 − 𝒫) g² = (1 − e^{−2ε}) g² − (𝒫(g²) − (𝒫g)²)`, and `𝒫` is symmetric in `L²(π)`. The second
         bracket is a conditional variance, so `γπ` is a probability measure. The gap is a factor and no
         inequality was used; the identity is a rearrangement and bounds nothing alone. With the oscillation
         of `φ` the bound is `volume/(first gap)`; with a Lipschitz norm of `φ` and a transport inequality it
         is the square root of the volume, the operator form of section 9.
     (v) block influences and a Dobrushin series at the scale of a cold box: the constant would be a power of
         the cold scale and not of the box. NOT PROVED: it asks mixing for every outside, which a cold
         periodic box does not give on file.
  3. WHAT THIS SAYS OF (W-c). In `TiltRung` the coarse side `M` is free
     (`LIB/TiltRungLadderCrossoverAndWeakStep4D.lean:59`), and `PairTiltBoundAtCold` speaks of the half box and
     the full box of that side (`LIB/ColdTiltTransferBetweenTwoWeightPairs4D.lean:270`). With `M` kept small
     the count of sites in the crude bound is the coarse count, a fixed number. The weight of the rung is then
     on (W-a) and (W-b): the difference of the logarithms of the two blocked weights as a sum of local terms,
     the same on the half box and on the full box, with a term per coarse site under a fixed number, for one
     step `δ` at every cold coupling. No line of that is on file.
  4. ONE PLAQUETTE, FOR QUESTION 4 (exact; not a proof line). Under Haar measure the trace of the fundamental
     carrier of SU(2) has the density `√(4 − a²)/(2π)` on `[−2, 2]`: its logarithm is concave, with second
     derivative at most `−1/4`. The adjoint character has the density `√(3 − b)/(2π √(1 + b))` on `[−1, 3]`
     and the circle group's cosine has `1/(π √(1 − a²))`: neither is log-concave. For independent plaquettes
     (a disc in two dimensions) the density of the total action is then log-concave for SU(2), so its law has
     one peak at every coupling. This separates the mixed action's end point and the circle group at one
     plaquette. It does not separate five dimensions, and one peak does not bound a correlation length.
  WHERE C3 STANDS AFTER ACT b: no library theorem and no identity checked on an exact bed. The kill line is not
  met: form (v) does not carry the box's volume, and it is not proved. Section 0 moves to 1.1.C3.c.
- STAKE OF ACT c (2026-12-06 12:20 EST by the clock, BEFORE the first compile; nothing here is a library
  statement). (UNB) is NOT PROVED; (A) is NOT PROVED; a tool for (W-c) with its consumer on file; no line of
  the meter is expected to move.
  SEARCHED FIRST (by content; the headers read): the tilt modules (roots 802, 804, 805:
  `hasDerivAt_log_expZ_tilt`, `tiltPairSlope`, `PairTiltBoundAtCold`, `TiltRung`), the block-step modules named
  above, `FineFibreGaussianShift4D`, `GaugeInvCompositeOpRG4D`, `KLineSchwingerPullbackAndHStepDischarge4D`,
  `OneLoopBackgroundDetShift4D`. ON FILE: the derivative of a tilted DEFECT, which is a tilted mean. NOT ON
  FILE: the derivative of a tilted MEAN, which is a covariance; any bound of the slope at one tilt by the
  slope at another.
  THE MODULE, `TiltSlopeFromFirstWeightAndHalfVariance4D`.
  - TV1 `expCov`, `expVar`, `hasDerivAt_expMean_tilt`: the mean of `F` under `exp(S + t R)` has the
    derivative `Cov_t(F, R)` in `t`.
  - TV2 `tiltPairSlope_le_zero_add`: if the variance of the half direction `R_h` under `exp(S_h + τ R_h)`
    is at most `v` for `τ` in `[0, 1]`, then for `t` in `[0, 1]` the slope at `t` is at most the slope at
    `0` plus `2 v t`. The full box enters with a favourable sign; nothing is asked of it.
  - TV3 `logPairDefect_tilt_le`, `pairDefect_le_of_firstWeight`: the defect of `Q` is at most the defect of
    `P` plus the slope at `P` plus `v`.
  - TV4 `pairTiltBoundAtCold_of_firstWeight`, `tiltRung_of_firstWeight`: the bound at the cold tilts with
    `ε = ε₀ + 2 v`, and the rung `TiltRung C b b'`, from the slope at the first blocked weight and that
    variance. `expVar_le_sq_of_abs_sub_le`: a half log-ratio within `ρ` of a constant has `v ≤ ρ²`.
  - TV5 `expMean_log_wilsonBoltzmann4D`: at Wilson's weight the mean is `ymExpect4D`, so the first slope is
    `2 ymExpect4D(R_h) − ymExpect4D(R_f)` on the half box and the full box.
  - TV6 `expMean_tilt_one_sub_zero`: `E_{S+R}[F] − E_S[F] = ∫₀¹ Cov_t(F, R) dt`, the exact form of the step
    of an observable.
  DEGENERATE INSTANCES (put to the statements at the desk). `R_h` constant: `v = 0` and TV2 says the slope
  does not rise; true, the mean of `R_f` is monotone along the tilt. `Q = P`: equality. Both directions
  constant: TV3 is an equality. No statement quantifies over a coupling. Every row holds for every compact
  group: the rows separate no foil. What they do: a proof of (W-c) need not control the tilted measures of
  the full box; it needs the slope at the first weight and one variance on the half box.
  KNOWN ANSWERS FOR THE PROBE: TV3 with constant directions, as two inequalities; TV4 at `Q = P` with
  `ε₀ = 0`, `v = 0`; the rung of TV4 gives a cold coupling through `coldCoupling_of_tiltRung`; TV5 on SU(2).
  KILL of the design: `hasDerivAt_expMean_tilt` not provable for the library's `expMean` as defined.
- RESULT OF ACT c (2026-12-06 12:58 EST by the clock; one module in the library, root 817, and a desk
  reading; (UNB) is NOT PROVED; (A) is NOT PROVED; no line of the meter moved).
  1. READ FIRST, at their statements: the ledger of the standalone build, `YM/OPEN/ledger/d4-balaban-the-pages.md`
     (section 14: Lemma A, the easy half, is compiled there; Lemma B, the one-loop lemma, and Lemma C, the
     second-order lemma, are NOT PROVED; section 10: smoothness in the coupling is an inductive ASSUMPTION of
     the papers); the headers of the eight block-step modules named above; `oneLoopBetaShift2`
     (`LIB/OneLoopBackgroundDetShift4D.lean:1607`, root 485: a number of the continuum computation, not read
     off the kernel); FTS1 (`LIB/FaithfulTwoLoopScheduleAndStaggeredSchur4D.lean:447`, root 553); sections
     12.5, 27 and 107 of the block-step page; GR2a (`LIB/GaugeInvCompositeOpRG4D.lean:356`), KHSW1
     (`LIB/KLineSchwingerPullbackAndHStepDischarge4D.lean:136`), SB7 (`LIB/CovariantSoftBlockStep4D.lean:406`),
     GB1 and GB10 (`LIB/GradedBridgeReduction4D.lean:85, 368`).
  2. (W-a) AND (W-b), WHAT IS ON FILE. In `TiltRung` (`LIB/TiltRungLadderCrossoverAndWeakStep4D.lean:59`)
     they are one statement about one function: the difference of the logarithms of the two blocked
     weights on the half box and the full box of the coarse side. On file for it: exact identities and
     welds, no bound. NOT ON FILE: (a) the shift of the coupling read off the stapled kernel (the labels of
     `DressedBlockedTheory4D.blockTheory` are formulas; what they miss is in the remainder); (b) any bound of
     `polymerRem`, of a fibre variance, or of the remainder of one block step (the block-step page, 12.5);
     (c) Lemma B and Lemma C; (d) the block step for observables (the papers stop before it, `SYN` 9DY). The
     pointwise bound that the bridges take is refuted at leading order in the kernel: FTS1 gives a
     difference of at least `256 β L_c⁴` on a staggered mode.
  3. IN THE LIBRARY FROM THIS ACT (root 817, `LIB/TiltSlopeFromFirstWeightAndHalfVariance4D.lean`; built by
     Lake; the probe and the axioms file at `LEAN_RC=0`; the staked rows TV1 to TV6). The technique is
     textbook (the cumulants of an exponential family, Jensen's inequality); what is new on file is the weld
     to the kernel's objects.
     - `hasDerivAt_expMean_tilt` (line 216): the derivative of a tilted mean is a covariance.
     - `tiltPairSlope_le_zero_add` (364): slope at the tilt `t` ≤ slope at the tilt `0` + `2 v t`, with `v`
       a bound of the variance of the HALF-box direction along the tilt. Nothing is asked of the full box.
     - `swapDefect4D_blocked_le_of_firstWeight` (456), `coldCoupling_of_firstWeight` (481): one rung in the
       kernel's defect, `defect(b'; 2^n₁ M) ≤ defect(b; 2^n₀ M) + slope at the first weight + v`.
     - `tiltRung_of_firstWeight` (542): the rung `TiltRung C b b'` from the first slope and that variance.
     - `pairTiltSlopeAt_zero_wilsonPair` (614): at Wilson's weight the first slope is
       `2 ymExpect4D(half direction) − ymExpect4D(full direction)`.
     - `stapledStepBound_of_firstWeight` (681): the library's `StapledStepBound` (GB1, the bound along the
       WHOLE tilt, named there the whole of the open content) from its first point and that variance.
     - `swapDefect4D_stapled_le_of_firstWeight` (734): one stapled block step,
       `defect(β; 2L) ≤ defect(b; L) + (2 ymExpect4D_b(R_h) − ymExpect4D_b(R_f)) + v`, `R` the polymer
       remainder on the coarse half box and full box.
     - `ymExpect4D_stapled_sub_coarse_eq_integral_expCov` (907), `abs_ymExpect4D_stapled_sub_coarse_le`
       (928): THE BLOCK STEP OF AN OBSERVABLE, EXACT. The fine mean of `F` at `β` minus the coarse mean at `b`
       of its fibre mean is the integral over the tilt of the covariance of the fibre mean with the
       polymer remainder. No bound of that covariance is proved.
     Rows added after the stake, each a specialization of a staked row or a helper: the rows at lines 481,
     649, 681, 734, 843 to 928, and `expMean_const`, `expVar_const`, `expMean_sub_sq`.
  4. WHAT IT CHANGES FOR THE RUNG. Before: the open content of a block step was a bound of the slope at
     EVERY tilt of `[0, 1]`, under tilted measures that have no transfer operator. Now it is (α) the slope
     at the tilt `0`, a statement about Wilson's own measure at the coarse coupling, and (β) one variance
     on the half box. WHERE THE VOLUME IS NOW (ARGUED): for a remainder that is a sum of local terms, (α)
     is (volume) × (the difference of a local mean between the half box and the full box): the content of
     (A), asked at one point and not along a tilt. (β) is at most `(volume × ρ)²` for terms within `ρ` of
     constants (`expVar_le_sq_of_abs_sub_le`, line 346, PROVED, crude), and `volume × ρ²` times a
     susceptibility if the tilted half-box measures cluster (NOT PROVED). The exact second-order term is
     `2 Var_half − Var_full`; the module drops the full-box variance, and with it a cancellation that a
     cold pair has at leading order (ARGUED). So this sixth form keeps the volume to the first power, with
     the square of the remainder's density.
  5. THE OPERATOR'S PASTED BLOCK (it came with the order to proceed, after the report of act b),
     CONSIDERED. (i) "The block step with an observable":
     its exact form is in the library (item 3, lines 907 and 928). What a proof of the tool has to supply,
     in the library's letters, is the hypothesis of line 928: the covariance of the fibre mean with the
     polymer remainder at most `ε` at every tilt, with `b` the shifted coupling. NOT PROVED at any
     coupling. (ii) The assembly table: its first line (step 1.2, M1 reads 2) is not reached. (iii) The
     three regimes, in GB10's letters (`unboundedCold_of_uvEntrance`, line 368): a class of side theories
     cold at one bounded side, and an entrance of Wilson's theory at large couplings into that class
     after blockings. With the largest cold class the statement is (UNB) itself; the tool of (i) serves
     the entrance. (iv) Tomboulis' argument: it is on the closed list of section 9 of this page, and the
     place where it stops is on file (`YM/OPEN/the-crossing.md`, (D), line 24): a matching step that Ito
     and Seiler found provable only where the high-temperature expansion converges. By rule 9 it is not
     reopened here; reading the primary text needs a dated line in section 11.
  WHERE C3 STANDS AFTER ACT c: a library theorem (root 817), so by rule 6 the act counts. The kill line is
  not met as written: form (v) of act b is not proved and does not carry the volume; the sixth form
  carries it (item 4). (W-a) and (W-b) are NOT PROVED and no proof line of either is on file. Section 0
  moves to 1.1.C4.b.
- STAKE OF ACT d (2026-12-06 13:58 EST by the clock, BEFORE the first compile; nothing here is a library
  statement). (UNB) is NOT PROVED; (A) is NOT PROVED; M1, M2 and M3 are not expected to move.
  SEARCHED FIRST (by content; the headers read): `TiltRung` is named by two modules, its own (root 805) and
  root 817; neither says what the rung is at a soft blocking. ON FILE FOR ANOTHER KERNEL AND ANOTHER FRAME:
  `klineZeroWire_antiCheat_requires_fineCold_4D` (`LIB/AxisSwapSymmetryGapAndKlineGradedKPDischarge4D.lean:1604`,
  its ASGK4a, the campaign's 62.41(2)): at the wire zero the K-line kernel is one, and the matching bound
  there asks the fine box cold. ON FILE BESIDE THE RUNG: TR6
  (`LIB/TiltRungLadderCrossoverAndWeakStep4D.lean:167`): a chain of classes with a free class is the
  statement itself. NOT ON FILE: the stapled kernel at the sharpness zero; the rung as an equivalence.
  THE MODULE, `TiltRungIsItsColdEndsBySoftLastBlocking4D`.
  - RS1 `stapledBlockKer_zero`: at the sharpness zero the stapled kernel is one.
  - RS2 `blockAlong_zero_wilson_half`, `blockAlong_zero_wilson_full`: Wilson's theory blocked once at the
    sharpness zero is a pair of constants, the two partition functions of the side `2 M`.
  - RS3 `pairTiltSlopeAt_of_const`: between two pairs of constant weights the slope of the tilt is the
    same number at every tilt.
  - RS4 `tiltRung_of_strictly_cold_common_side`: if `b` and `b'` are both under `1/80` at ONE side `2 M`,
    there is a rung from `b` to `b'`.
  - RS5 `tiltRung_iff_cold_ends`: for couplings `b, b' ≥ 0`, `TiltRung C b b'` holds if and only if `b`
    and `b'` are both cold. The common side comes from `carrier_far` (`LIB/SwapDefectEnlargement.lean:1243`:
    cold at a side, then under `1/700` at every side from 32 times it on).
  - RS6 `tiltRungs_iff_cold_steps`: the statement of C3, a rung from `b` to `b + δ` at every cold `b ≥ β₁`,
    is the statement that `b + δ` is cold whenever `b ≥ β₁` is cold.
  DEGENERATE INSTANCES (at the desk). `b = b'`: a rung from a coupling to itself exists exactly when it is
  cold; true. An end that is not cold: no rung, and both sides are false. The coupling zero is cold, so RS5
  reads there "a rung from 0 to `b'` iff `b'` is cold". No statement moves a coupling; negative couplings
  are left out, as in TR1. Every row holds for every carrier.
  WHAT THE ACT DECIDES. If RS5 compiles, the rung has no content of its own: (W-c), the response of a cold
  box at the cold tilts, is not a condition, and the statement of C3 is the gain itself. What is left of C3
  is its mechanism, (W-a) and (W-b) with a sharp kernel.
  KNOWN ANSWERS FOR THE PROBE: RS5 at `b = b'`; for SU(2), a rung between ANY two couplings of the proved
  window (`su2_cold_window_le_241`), up or down; the gain of TR2 from cold steps through RS6.
  KILL of the design: the stapled kernel is not one at the sharpness zero, or the blocked pair is not, by
  its definition, the integral of the weight against the kernel.
- RESULT OF ACT d (2026-12-06 14:09 EST by the clock; one module in the library, root 819; (UNB) is NOT
  PROVED; (A) is NOT PROVED; M1, M2 and M3 did not move).
  1. IN THE LIBRARY (root 819, `LIB/TiltRungIsItsColdEndsBySoftLastBlocking4D.lean`; built by Lake with the
     clean mark; the probe and the axioms file at `LEAN_RC=0`; the first scratch compile had no error and one
     style warning, repaired before the landing).
     - `stapledBlockKer_zero` (line 71): at the sharpness zero the stapled kernel is one.
     - `blockAlong_zero_wilson_half`, `blockAlong_zero_wilson_full` (81, 100): Wilson's theory blocked once
       at the sharpness zero is the pair of constants `Z_half(2M)`, `Z_full(2M)`.
     - `pairTiltSlopeAt_of_const` (122): between two pairs of constants the slope is the same at every tilt.
     - `tiltRung_of_strictly_cold_common_side` (166) and `tiltRung_iff_cold_ends` (211): FOR `b, b' ≥ 0`, A
       RUNG FROM `b` TO `b'` EXISTS IF AND ONLY IF `b` IS COLD AND `b'` IS COLD.
     - `tiltRungs_iff_cold_steps` (237): the statement of C3, a rung from `b` to `b + δ` at every cold
       `b ≥ β₁`, is the statement that `b + δ` is cold whenever `b ≥ β₁` is cold.
     The probe: a rung from a coupling to itself iff it is cold; for SU(2) a rung between ANY two couplings
     of the proved window, up or down; root 805's gain from cold steps through line 237.
     A line of the stake is corrected: the theorem of the K-line kernel is at line 1603 of its module.
  2. WHAT IT SAYS OF C3. A rung carries no direction, no step and no condition at the tilts: (W-c) is not a
     condition. The statement of C3 is the gain itself in the letters of root 805, and a chain of such
     rungs (TR3 to TR5) is the walk written out. It is the kind of frame TR6 names, and the kind root 807
     found for C1.
  3. WHAT IT SAYS OF THE MECHANISM (ARGUED). A block step carries information only when the sharpness of
     its kernel is tied to the coupling: at the sharpness zero the step is exact and empty (this module).
     So the statement of the block step that can prove anything names the sharpness as a function of the
     coupling, and its remainder is the covariance of root 817 (line 907) under THAT kernel. That
     statement is step 2.2 of this page. It is also act (a) of C2's flux half.
  WHERE C3 STANDS AFTER ACT d: ITS FRAME IS ENDED AS A METHOD ON THIS DATE (root 819), as C1's was by root
  807. Its kill line spoke of (W-c); (W-c) is void, so the line is neither met nor needed. What is left of
  C3 is not a candidate of step 1.1: it is the tool of step 2.2. M4 moves from 2 to 1.

**C4. THE ZERO-FREE DISCS (root 691).**
- Statement: the hypothesis of `unboundedCold_of_frequent_zeroFree_discs`: every positive coupling lies
  in a disc on which `Z_half` and `Z_full` of the sides `2^k M` have no zero, for infinitely many `k`.
- Acts: **1.1.C4.a** the admission questions; **1.1.C4.b** a zero-free disc from a cold box at the
  disc's centre with a radius that does not shrink with the side.
- KILL LINE: the radius obtained shrinks like a power of the side.
- ON FILE BESIDE IT SINCE 2026-12-06 03:40 EST (`S4/pinbox/lyzero.c`, `lyzero.out`; an exact
  two-dimensional reading, not act a of C4, which is not done): the strong form "no zero of the partition
  function in the right half plane of the coupling" is REFUTED already in two dimensions. For SU(2) on a
  closed surface of `F` plaquettes (sphere `Σ n² (2 I_n(β)/β)^F`, torus `Σ (2 I_n(β)/β)^F`; known answers
  `e^β` at `F = 1` and `I_1(2β)/β` at `F = 2` met to `1e-12`; a first run with a wrong coefficient was
  refused by its first known answer, `lyzero.first.out`) there are zeros with a positive real part for
  every `F` from 3 to 12, 5 to 20 of them in the upper half of the box `Re β ≤ 12`, `Im β ≤ 12`. UNGUESSED,
  read: the zero nearest the positive real axis keeps `Im β/(1 + Re β)` between `0.98` and `1.78` over
  those `F`; it does not approach the axis. So C4 can only be the disc form of its statement; the kill
  line above is unchanged. ARGUED, not run: a disc obtained from a cold box at its centre by the norm of
  the coupling's derivative of the transfer operator has a radius of the order (gap)/(volume of the
  slice), which is the kill line; a disc free of the side needs the same input as (A).
- RESULT OF ACT a (2026-12-06 05:42 EST by the clock; a desk act, the consumer read at its statement;
  nothing here is a library statement; (UNB) is NOT PROVED).
  1. CONSUMER. `unboundedCold_of_frequent_zeroFree_discs` (CCZ4,
     `LIB/ComplexCouplingStripTwoConstants4D.lean`, root 691), for ANY carrier: every positive coupling
     `β*` lies in `(β₀, β₀ + r)` for a ball of the complex coupling of the centre `β₀` and a radius
     `R > r` (with `β₀ − r ≥ 0`) on which the partition functions of the half box and of the full box of
     the sides `2^k M` have holomorphic logarithms (`ZeroFreeLogPairOnBall`, line 206), for infinitely
     many `k`. THE BALL IS FIXED WHILE THE SIDE GROWS: that is the whole ask. No coldness is asked at
     `β₀`; the consumer brings it from the left of `β₀` by the two-constants theorem.
  2. THE POWERS OF THE SIDE. The consumer spends them itself: Borel and Carathéodory bound the complex
     defect on the ball by `384 d L⁴ (β₀ + R) r/(R − r)` (CCZ2), and the doubly exponential decay of the
     defect along the dyadic sides at a cold coupling pays for that power. So a radius that does not
     shrink with the side is enough, however small.
  3. THE FOILS. No argument for a zero-free ball of a fixed radius is on file at any coupling above the
     proved window, so there is no line to fail. The statement fails for the foils as it must: at a
     transition the zeros of the partition function reach the real axis as the side grows (Fisher's
     zeros). QUESTION 3 IS NOT ANSWERED.
  4. THE PROPERTY USED. None yet. READ (ARGUED, this desk): `Z(x + iy) = Z(x) ⟨exp(i y S)⟩_x`, so a
     zero-free strip of a width free of the side is the statement that the logarithm of the characteristic
     function of the total action, per site, is analytic at zero with a radius free of the side: bounds
     of every cumulant of the action, uniform in the side. A cold PERIODIC box gives no such bound on
     file; a finite-volume criterion of that kind asks mixing uniformly in the outside (the campaign
     page's 69.72). If a ball came from a cold box of the side `N₀` at its centre with a radius
     `c/N₀^p`, the consumer would need the cold couplings to come within that radius of a first
     non-cold coupling, and the only relation on file between the two (the Lipschitz bound
     `swapDefect4D_lipschitz`) runs the other way: a race of two constants, lost at a first-order point exactly.
  WHERE C4 STANDS: not killed (act b is not done; what is written here is ARGUED); not admitted to a proof
  line.
- STAKE OF ACT b (2026-12-06 13:17 EST by the clock, BEFORE the first compile; nothing here is a library
  statement). (UNB) is NOT PROVED; (A) is NOT PROVED; M1, M2 and M3 are not expected to move.
  SEARCHED FIRST (by content; the headers read): `ZeroFreeLogPairOnBall` and `wilsonPartition4DComplex` are
  named by one module, the consumer's (`LIB/ComplexCouplingStripTwoConstants4D.lean`, root 691). ON FILE
  there: the two-constants bound on a slit disc (CCZ3, line 676) and the consumer (CCZ4, line 868), whose
  proof is LOCAL: one ball, one target coupling, an anchor segment cold at one side. NOT ON FILE: a zero-free
  ball at any radius, at any coupling; the consumer in its local form; its contrapositive. Beside them:
  `carrier_first_noncold` (`LIB/ColdSetStructure4D.lean:616`): a coupling `b` below a first non-cold
  coupling `βc` that is cold at the side `N` has `1638400 d N⁴ (βc − b) > 1`.
  THE MODULE, `ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D`.
  - ZS1 `re_wilsonPartition4DComplex_pos`: the real part of the complex partition function of a box is
    positive where `|Im z|` times the bound of the total action is under `π/2`.
  - ZS2 `trivialZeroFreeLogPair`: at EVERY real centre, cold or not, the pair of the side `L` has
    holomorphic logarithms on the ball of every radius `R` with `R · 96 B L⁴ < π/2` (`B` a bound of the
    plaquette function). THE RADIUS OBTAINED: the fourth power of the side.
  - ZS3 `swapDefect4D_twoConstants_fourthPower_radius`: at that radius the two-constants bound of CCZ3 holds
    for a carrier with NO hypothesis on zeros.
  - ZS4 `exists_cold_side_of_cold_anchor_and_frequent_zeroFree_discs`: the consumer in its local form. An
    anchor `[β₀ − r, β₀]` cold at one side `2^k₀ M`, and zero-free pairs on one ball `B(β₀, R)`, `R > r`, at
    the sides `2^k M` for infinitely many `k`: every coupling of `(β₀, β₀ + r)` is cold at one of those sides.
  - ZS5 `finite_zeroFree_sides_of_noncold`, ZS6 `finite_zeroFree_sides_at_first_noncold`: the contrapositive.
    If a coupling of `(β₀, β₀ + r)` is NOT cold, the zero-free pair on `B(β₀, R)` exists at finitely many
    dyadic sides only. So about a centre `β₀` below a first non-cold coupling `βc`, with `βc − β₀ < β₀`, a
    radius that survives infinitely many dyadic sides is at most `βc − β₀`.
  DEGENERATE INSTANCES (at the desk). `B = 0`: the partition function is one and ZS2 gives every radius;
  true. `R ≤ 0`: the ball is empty. The ends of the coupling: ZS1 to ZS3 name no range of the coupling (a
  strip about the whole real axis); ZS4 to ZS6 ask `0 ≤ β₀ − r`, as the consumer does. A carrier with a
  non-cold coupling (a finite group at weak coupling, a first-order point): ZS6 says that zeros of the two
  partition functions come within `βc − β₀` of `β₀` at all but finitely many dyadic sides, as they must at a
  transition. Every row holds for every carrier: the rows separate no foil.
  WHAT THE ACT CAN END WITH. If ZS2 is the only radius obtained from a cold centre, the kill line of C4 is
  met in the kernel (the fourth power of the side), and ZS6 says what a radius that does not shrink would
  be: at a first non-cold coupling there is none, so obtaining one is (UNB) itself.
  KNOWN ANSWERS FOR THE PROBE: ZS2 at `B = 0` on a ball of the radius one; ZS3 on SU(2); ZS4 at a target
  gives a cold coupling; ZS5 is void at a cold target; the consumer CCZ4 is read again from ZS6.
  KILL of the design: the principal logarithm of `wilsonPartition4DComplex` is not differentiable on the
  ball as the structure asks (ZS2), or the consumer's proof does not localise (ZS4).
- RESULT OF ACT b (2026-12-06 13:28 EST by the clock; one module in the library, root 818, and a desk
  reading; (UNB) is NOT PROVED; (A) is NOT PROVED; M1, M2 and M3 did not move).
  1. READ FIRST, at their statements: the consumer's module whole
     (`LIB/ComplexCouplingStripTwoConstants4D.lean`: CCZ1 lines 72 to 134, `ZeroFreeLogPairOnBall` 206, CCZ2
     249, CCZ3 676, CCZ4 868 with its proof to its end); `coldSet`, `carrier_first_noncold`,
     `carrier_cold_on_Iic_iff_bounded_side` (`LIB/ColdSetStructure4D.lean:538, 616, 651`); `abs_plaqSum_le`
     (`LIB/SwapDefectSlope4D.lean:127`).
  2. IN THE LIBRARY FROM THIS ACT (root 818, `LIB/ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D.lean`;
     its first compile clean; built by Lake with the clean mark; the probe and the axioms file at `LEAN_RC=0`).
     - `re_wilsonPartition4DComplex_pos` (line 72), `trivialZeroFreeLogPair` (149): A ZERO-FREE BALL AT EVERY
       REAL CENTRE, cold or not, for every continuous bounded plaquette function: the principal logarithms
       of the two partition functions on the ball of every radius `R` with `R · 96 B L⁴ < π/2`. It uses
       the bound of the total action and nothing else. It is the first pair of logarithms constructed in
       the library; root 691 takes one as a hypothesis at every use.
     - `swapDefect4D_twoConstants_fourthPower_radius` (179): at that radius the two-constants bound of CCZ3
       holds for a carrier with no hypothesis on zeros.
     - `exists_cold_side_of_cold_anchor_and_frequent_zeroFree_discs` (203): the consumer at one ball and one
       target.
     - `finite_zeroFree_sides_of_noncold` (309), `finite_zeroFree_sides_at_first_noncold` (330): at a
       coupling that is not cold, a ball that reaches it from a cold anchor carries the pair of logarithms
       at finitely many dyadic sides only.
     The probe reads the consumer CCZ4 again from line 330: the local form loses nothing.
  3. THE RADIUS OBTAINED, AND THE OTHER FORMS TRIED (ARGUED unless marked).
     (a) the cosine bound: under `π/(192 B L⁴)`. IN THE KERNEL (line 149). The fourth power of the side.
     (b) the variance in the place of the oscillation, `|1 − ⟨e^{iy(S − m)}⟩| ≤ y² Var(S)/2`: a radius
         `√2/√Var(S)`. With a clustering that is not proved it is the second power of the side; without it,
         the fourth again.
     (c) the two-constants theorem for `Z_full/Z_half² − 1`, bounded on a ball by `e^{C · volume}` only,
         against the doubly exponential smallness on the real segment: a zero-free thickness of the order
         `8^{−k}` at the side `2^k M`. The third power.
     (d) perturbation of the top level of the slice's transfer operator: (gap)/(volume of the slice), act a.
     (e) a doubling law for the complex defect: NOT PROVED and not tried in proof. It would give a radius
         free of the later sides `2^k N₀` that depends on the base side `N₀`.
  4. WHY A RADIUS FROM THE CENTRE'S COLDNESS ALONE DOES NOT REACH FURTHER.
     (i) IN THE KERNEL (line 330): about a centre `β₀` below a first non-cold coupling `βc`, with
         `βc − β₀ < β₀`, no radius above `βc − β₀` carries the pair at infinitely many dyadic sides. A lower
         bound of the surviving radius about cold centres IS a lower bound of the distance to the first
         non-cold coupling: the walk, in the coin of zeros.
     (ii) ARGUED, the foil of a first-order point between two cold phases: a coupling at the distance `ε`
         below the point is cold with a fixed margin at a side of the order `ε^{−1/4}` (the lower bound of
         that order is in the kernel: `carrier_first_noncold`, its last clause), and the zeros reach the
         point as the side grows. So a theorem for every carrier, "cold at the side `N₀` with a margin
         gives a zero-free radius `R(N₀)` at all larger dyadic sides", has `R(N₀) ≤ C/N₀⁴`: the power of the
         Lipschitz radius of real coldness (`carrier_defect_lipschitz`). Form (e) can gain a constant at
         most, unless it uses a property that fails at a first-order point; none is on file (question 3).
  5. WHAT THE CONSUMER COULD LIVE WITH (ARGUED: a chain of the slit discs of CCZ3 along the real axis; not a
     library statement). A zero-free thickness of at least `C/k` at the side `2^k M`, one over the logarithm
     of the side, would carry coldness a fixed distance: the anchor's defect falls like `exp(−c 2^k)` and
     each disc of the chain costs a fixed power of it. A thickness that falls like a power of the side does
     not. With line 179 the chain is unconditional at the fourth-power radius; it gives at the side `2^k M`
     a step of the order `k/(d 16^k M⁴)` beyond a fixed anchor, larger than the Lipschitz step by a factor
     of the order `k`, and its sum over the sides converges. It moves no line of the meter.
  WHERE C4 STANDS AFTER ACT b: THE KILL LINE IS MET, AND C4 IS KILLED ON THIS DATE. The one radius obtained
  about a centre is the fourth power of the side (in the kernel; it does not use coldness), every other
  form tried shrinks like a power of a side, and by 4 (i) a radius that does not shrink is the statement
  of the walk. C4's STATEMENT is not refuted: zero-free discs about every positive coupling give (UNB)
  (root 691), and nothing here speaks against them for SU(2). What is ended is the candidate: no
  mechanism for its hypothesis is left on this page. M4 moves from 3 to 2.

**If all four are killed:** section 11 receives a dated line that names the next candidate, with its
consumer in the library and its answer to question 3, BEFORE any other work on this line.

#### Step 1.2 (BUILD). The rung into the walk

When step 1.1 has its inequality, weld it to the phase's exit through the consumer its candidate names
(all four consumers are in the library; only the candidate's own statement is new). EXIT: the theorem
of the phase.

### PHASE 2. Hypothesis 2, the Layer-2A bundle along the last cold couplings

Rests on Phase 1 (the schedule is the schedule of last cold couplings). The method is the block step at
weak coupling carried to observables: a small parameter exists there; no step of it is compiled for
observables. Materials: the modules of C3 above; `CAMP` section 70 (the in-house ultraviolet chain) and
section 23 (the price of the published format); `YM/OPEN/ledger/` (d1, d4, d4b, one-block).

- **Step 2.1** (reading, one sitting). Each of the four clauses read at its lines and put to the
  degenerate instances (the rule of 2026-11-28; the sieve's section 6: a decay typed in the sup norm is
  refuted by a constant boundary field). EXIT: under this step, for each clause, "can be met as typed"
  or its repaired type.
- **Step 2.2** (FIND, then BUILD). The one block step with observables: the blocked law of a
  gauge-invariant local observable is the observable of the blocked theory plus a remainder of stated
  size. EXIT: a library theorem at weak coupling.
  Acts (named by the desk on 2026-12-06, section 11): **2.2.a** (FIND) the statement of the size of the
  remainder of one block step that can be true at weak coupling, with the sharpness of the kernel tied
  to the coupling, for one named observable; put to the exact beds on file and to the degenerate
  instances (the sharpness zero: root 819) before any stake.
- **Step 2.3** clause (2a), the far-geometry increment (`hmgf` is already free at two ranges of radii).
- **Step 2.4** clause (2c), the two-loop matching of the two-point function at one scale.
- **Step 2.5** clause (2b), the midpoint clause (rotation invariance of the limit).
- **Step 2.6** clause (2d), the floor of the fourth cumulant.
- EXIT of the phase: `CoverFarGeometryTwoLoopLayer2AHyp` along `dyadicLastColdSchedule`, a theorem.

### PHASE 3. Hypothesis 3, Layer 3B at every lattice limit (the cluster-free form)

- **Step 3.1** (reading). The bundle `Layer3BIdentityCoverClusterFreeHyp` read clause by clause at
  lines 372 to 730 of its file against the theory, for the clauses not yet read that way (four clauses
  were found unmeetable as typed on 2026-11-28 and repaired). EXIT: the list of the eleven kinds of
  section 3 with, for each, "meetable as typed" or its repaired type, and what it rests on.
- **Steps 3.2 to 3.12**, one per kind of section 3, in the order of that list, each from: the cold
  boxes (Phase 1); the block step with observables (step 2.2); the lattice's own symmetries
  (reflections, the hypercubic group); the Ward identity of the lattice stress tensor
  (`LatticeStressSliceAndWard4D`). EXIT of the phase: `PrimitiveLayer3BAtLatticeLimitHyp`, a theorem.

### PHASE 4. The finish, the sealed target, every group

- **Step 4.1** (BUILD). CFP5 applied to Phases 1 to 3. EXIT: `Nonempty
  (ClayCompleteCorrelatorYangMills4D G L)` with no open hypothesis, for `SU(2)` and then for every
  simply connected compact simple group with a faithful carrier.
- **Step 4.2** (only on the operator's word). The sealed target: Wall 1′ (`hasymp_lastCold`; by the
  ledger's row A7 it is the rung with a constant) and Wall 3A.
- **Step 4.3**. Every compact simple group: the quotients by the Layer-3A transfer; the groups with a
  trivial centre; for `SU(N)`, `N ≥ 5`, the rung in the form that lets the next cold coupling lie beyond
  the bulk point.

## 6. The four admission questions (the sieve's section 4)

Every candidate of a FIND step answers these in writing before its first proof line:
1. Which hypothesis in the library it proves (its consumer, by name and place).
2. Where the powers of the side go.
3. Which line of the argument fails for the circle group, for a finite group at weak coupling, and in
   five dimensions.
4. Which property of Wilson's measure and of the faithful carrier it uses.

## 7. The crossing without compute

- WHY COMPUTE CANNOT CROSS. A box that is cold at the coupling `b` has a side of the order of the
  correlation length, which doubles for every `0.21` to `0.26` of the kernel's coupling. The certified
  computation on file reaches a block of side 2 near the standard coupling 1 (`YM/OPEN/the-crossing.md`).
  The published weak-coupling format starts at a coupling priced at `10^641` or more (`CAMP` section
  23, by the map note of 2026-11-22). No ladder of certified boxes joins the two.
- THE WORKAROUND. No stretch is computed. (UNB) is the absence of a barrier (root 633) and follows from
  ONE rung asked at every cold coupling from the strong window on (roots 803, 805). The middle is
  crossed by one inequality that holds at every coupling. Phase 1 is that inequality. It is not on
  file, here or in any source read; step 1.1 is the search for it and its proof.
- WHAT THE INEQUALITY MUST BE. A property of Wilson's measure at the scale of the correlation length;
  it loses no power of the side (a logarithm of the side is allowed: root 701); it fails for the foils
  of section 9. In one sentence of physics: the gaps of the slice, counted in lattice units, fall by at
  most a bounded factor for each unit of the coupling; equivalently the excess of the action carried by
  an excited state over the vacuum is at most a constant times its gap; equivalently the lattice's own
  running of the coupling has no fixed point at a finite coupling.

## 8. Decisions taken (not reopened without a dated line in section 11)

1. The finish line of record is CFP5 and its target `ClayCompleteCorrelatorYangMills4D`.
2. The completed-square route is the main line for hypothesis 1 (the operator, 2026-12-05).
3. No compute for the crossing (the operator, 2026-12-06).
4. (B), the half-time budget, is not needed (TRHC2d of root 736; the header of root 799).
5. The walk starts at `1/(430 d)`, never at the coupling 0: LH2 and LH3 of root 799 are true statements
   whose hypothesis gives `False` (root 806).
6. The transfer (d) is (A) itself (`SYN` 9DT): it is not a smaller step.
7. The block-step papers do not supply the weak step (`SYN` 9DW, 9DY, read at pages 355, 356 of
   *Large Field Renormalization II* and 256, 258, 259 of CMP 109; the operator's downloads are
   `C:\Users\Edwin Boston\Downloads\Download (1).pdf` to `(7).pdf`, read with `pdftotext`).
8. Of the three forms of hypothesis 3 the cluster-free one is the form to prove.
9. `SU(2)` first; then every simply connected simple group; the sealed target only on the operator's
   word.

## 9. Roads already closed, with where the verdict is (do not derive them again)

- A PINNED BOX WHOSE PINS ARE FUNCTIONS OF SINGLE LINKS (2026-12-06, root 826,
  `LIB/PinnedSheetGaugeConstancyAndVanishingStiffness4D.lean`). On the periodic lattice, with every link
  integrated, pins on links with pairwise disjoint endpoints hold nothing: the pinned partition function
  is constant, and the deficit and the stiffness of `PinnedBoundaryHolonomyReflectionPositivity4D` and of
  roots 823 and 825 are zero. A group element inserted plaquette by plaquette after class averaging gives a
  stiffness that is a contact term of the size of the stack (ARGUED,
  `unify/pbvs/KITCHEN_AND_REAL_DOUBLING_2026-12-06.md`, section 10). Before a pinned or boundary object is
  built on or entered: apply a gauge change supported on ONE pinned piece and see whether it moves.
- AN ORDER BETWEEN A BOX AND ITS BOND-MOVED IMAGE (proposed again and withdrawn on 2026-12-06): the log's
  2505, 1058, 414; the count of the six words against the one-loop law in the same desk note, section 4.
- A SIGN FOR THE STACKING TERM OF ROOT 822 AT EVERY BOX, `r(N') ≥ r(N)²` (named a first target on
  2026-12-06 22:37 EST and WITHDRAWN the same night; the desk note's section 11). It says that the twisted
  slice's second Rényi entropy is at most the plain slice's, which is `F(2X) ≤ F(X)` for `F = −(1/X) log r`.
  READ AS FAILING for SU(2) on `(4,4,4,2) → (4,4,4,4)` at the printed coupling 2.40 (`log(r'/r²) ≈ −1.0` in
  three modes of the session f0b73852's sampler, `gate2_agy_20261206/micro/v4422.out`), and ARGUED to fail
  on a long axis at weak coupling: the twisted slice has two flat minima for each axis across the plane,
  split only by the doubly twisted sector, and `r'/r² → (1 + ρ²)/2`, `ρ = Z[1,1]/Z[1,0]`. No sign of
  either defect term for every box is a target; the step law is a statement on their sum. A candidate
  inequality on the boxes goes to the beds (a slab with one short axis across the plane, a long axis, the
  circle) BEFORE it is named a target.
- A HERBST OR LOG-SOBOLEV PREMISE OF THE WHOLE LATTICE MEASURE WITH A CONSTANT THAT GROWS WITH THE
  COUPLING AND NOT WITH THE RADIUS (the premise of roots 833 and 834, 2026-12-06). READ ON THE FREE FIELD
  (`unify/agy/desk/DIPOLE_VARIANCE_STAKE.md`, staked before its run, exact Fourier sums, both stakes held):
  the variance of the dipole of a tent of radius `R` is `0.490 ‖W‖²/β` and its quotient by `‖curl W‖²/β` is
  `0.0817 R²`; the premise gives at most `‖curl W‖²/(β c_a)`, so at `c_a = 1/364` it fails beyond `R = 66.7`.
  The form the theory gives is `‖W‖²/(c β)` (Brascamp–Lieb, when the Hessian is at least `c β curlᵀ curl`).
  The constant `β c_a` is the coercivity of ONE block step's fibre in a tree gauge, where the block
  constraint holds the long modes. The roots' theorems are true conditional statements and stand.
  IN THE LIBRARY, root 836 (`LIB/SingleLinkLawIsHaarAndHerbstConstantFloor4D.lean`): under a
  gauge-invariant weight the law of one link whose endpoints differ is Haar measure at every coupling
  (`ymExpect4D_link_eq_haar`), so that premise, asked of a function of one link with Haar mean zero, forces
  `L² / κ` to be at least the function's Haar second moment; for the trace of one link of SU(2) it is
  false once `L² < κ`. THE TEST BEFORE A LOG-SOBOLEV, POINCARÉ OR HERBST PREMISE IS BUILT ON: put a function
  of ONE link into it; if its constant then has to stay above a number that does not depend on the
  coupling, the premise is not a property of the measure on the links and has to name its observables
  (gauge invariant) and its radius.
- The slope is `96 L⁴ (u_half − u_full)`; the defect is a Rényi entropy of the Gibbs state (the record
  page of 2026-11-18, 11.2 and 21.4; `CAMP` 69.26).
- Curvature and the Bakry–Émery criterion give a power of `1/β`, which proves too much (record 21.4
  N5). The vacuum's curvature on one loop turns negative at `β = 1.14`, only at the antipode.
- The multiscale (Polchinski) criterion with the heat semigroup: its late half is the clustering that
  is sought (`CAMP` 69.72 c1). The patch criterion needs a worst-outside block gap above `18 β/(m+1)`.
- A power-law slope does not walk (`CAMP` 69.72 W-d, 69.25). Positivity, compactness and clustering at
  one coupling bound the change of a gap by the correlation volume; the walk needs order one (the
  reading log of 2026-11-22, 28.5: six desk attempts).
- The bond move points to the hot side (sieve row L2). The centre route and Tomboulis' argument (sieve
  row L10; `YM/OPEN/the-crossing.md` D). Ginibre's inequality fails for the spin-1 weight (the same
  page, C). Typical boundary data: no scale-free criterion (B).
- The window cluster for every gauge-invariant window function supplies no hypothesis of the walk
  (`S4/HCOMP_AND_THE_WINDOW_CLUSTER.md`).
- One block step read alone separates no row: it lowers the coupling at one loop in five dimensions too
  and, in sign, for the circle group; a blocked action cut to a few operators certifies nothing; the
  large fields of the window are not rare (`99_MOVES_LEFT.md`, leaf LW3).
- With no transport the rate bound carries the number of plaquettes (Theorem C4); the operator form
  fails by the square root of the volume; gap-stability gives a step that shrinks with the gap; the
  crude bound of the response to a remainder is not helped by the depth of the cold box (C3 above).
- Certified boxes cannot cross (section 7). The kernel form and the spectral form of hypothesis 3 ask a
  rate in lattice units (section 3).
- THE FOILS, on which every statement of hypothesis 1 must fail: the circle group in four dimensions;
  a finite group at weak coupling; `SU(2)` in five dimensions; the end point of the mixed action; a
  bulk first-order point; a box below its deconfinement extent. It must pass: `SU(2)` and `SU(3)` in
  four dimensions on boxes above that extent (`99_MOVES_LEFT.md`, section 3).
- A GOOD EVENT ON EVERY PLAQUETTE OF A REGION OF FIXED PHYSICAL SIZE, AND A UNION BOUND OVER ITS CELLS
  (2026-12-07, ARGUED, not compiled:
  `STDLIB/build/aperanton/exothen2/unify/agy/desk/GOOD_EVENT_COUNT_ALONG_THE_SCHEDULE_2026-12-07.md`).
  Along the schedule a box of fixed physical volume holds `exp(10.77 β_std)` sites times a constant
  (`β_std(a) = (11/(3π²)) ln(1/(aΛ))` for SU(2)), and, given all the other links, one link has a plaquette
  with a deficit of at least `δ` with a conditional probability of at least `c exp(−6(1+η) δ β_std)` (a
  density ratio on one link; every `δ < 1`). So the probability that NO plaquette of the box, or of the
  pyramid of an observable of fixed physical radius, has a deficit above `δ` tends to zero, and no union
  bound over the cells composes the one-step statements of roots 841 to 845 (whose good events ask every
  fine plaquette of the torus) into the second hypothesis. It is the weak-coupling side of leaf LW3's
  item 4 (in the window the large-field cells are a positive fraction of the cells). The form that can:
  the large-field cells summed as polymers with a small activity per cell, the convexity statements
  asked of the conditional law on a region of small-field cells given the field on its boundary.

## 10. Where everything lives

- The library: `LEAN/aperanton/Aperanton/` (1052 modules), root file `LEAN/aperanton/Aperanton.lean`,
  probes `LEAN/aperanton/Probes/<Module>/`. Tools: `STDLIB/build/aperanton/exothen2/tools/`
  (`commit_exo2.sh`, `runlean_exo2_cap.sh`, `land_module_exo2.sh`, `capped_root.sh`, `plan_now.sh`).
- The stakes and landings of this line: `SYN` (sections 9DR to 9DY are roots 800 to 806).
- What is still required, at the library's names: `S4/STILL_REQUIRED_2026-12-04.md` (its VIII.1 the
  walk, VIII.2 the bridge). The assumption ledger A1 to A10: `S4/ASSUMPTION_LEDGER_2026-12-03.md`. The
  proposals: `S4/PROPOSALS_2026-12-03.md`. The rows: `S4/HCOMP_ROWS_2026-11-30.md` (Rows 1 to 122). The
  completed-square page: `S4/pinbox/PAIR_TENSOR_2026-12-05.md`.
- The sieve: `STDLIB/build/aperanton/readlog_2026-11-22/sieve/99_MOVES_LEFT.md` (the leaves; the test
  lists; the questions).
- The campaign page `CAMP`, section 69 (lines 2239 to 2391: 69.25, 69.26, 69.48 the crossing as a rate;
  69.72 the multiscale criterion), section 70 (the in-house ultraviolet chain), 71 (the limit and the
  axioms), 72 (every group), 23 (the price of the ultraviolet entry). The reading log:
  `DOCS/III-THE-READING-LOG-OF-2026-11-22-EVERY-SOURCE-ON-THE-CROSSOVER-READ-IN-FULL-WITH-ITS-VERDICT.md`.
- The standalone build: `YM/OPEN/the-crossing.md` (four roads, each priced), `YM/OPEN/ledger/`
  (`d4-balaban-the-pages.md`, `d4b-the-cross-scale-comparisons.md`, `d1`, `d2`, `one-block`); the
  worktree `C:\Users\Edwin Boston\OneDrive\Desktop\III-Yang_Mills-the-proof\THE-PROOF\` (the written
  proof in 36 steps; its Step 30 the state link by link, its Step 32 every closed road with its killer).
- The measured rows: `STDLIB/build/aperanton/a1_diag/`, `unb_oneloop/`, `unb_twoloop/`.
- Memory: `STDLIB/data/paraggelma/` (the index `MEMORY.md`; the notes named in it).

## 11. Amendments (dated; each names the step and the reason)

- 2026-12-06 01:20 EST, step 1.2 (found at act 1.1.C1.a, answer 1). Step 1.2 says "all four consumers are in
  the library". For C1 on the road of LC6 one weld is NOT in the library: from `GramSliceOneSidedRates` on a
  stretch to `LevelsHalve`. Step 1.2 carries it as a build for C1. The order of the steps does not change.
- 2026-12-06 01:59 EST, step 1.1.C1 (after a side note forwarded by the operator; the reading is under C1,
  "THE KILL TEST OF ACT a, READ AGAIN"). Act a answered question 3 for the term and not for the line; one
  sentence of answer 3 is withdrawn there. By rule 6 no proof line of act c or act d comes before the line is
  written under C1's heading: the sitting after act b is that writing, and it ends by rule 6 (a library theorem,
  a desk identity checked on an exact bed on file, or C1's kill line). Act b's reading gained the abelian foil
  on the same beds and the quotient of the rest. The order of the candidates does not change.
- 2026-12-06 02:20 EST, section 0 and rule 6 of section 1. The operator, during the sitting: "if we are not
  measurably closer, then youre not attacking the problem directly. therefore you should be able to tell me how
  much closer wer are". (i) Section 0 gains THE METER, read from the library and printed by `plan_now.sh`. (ii)
  MY READING OF THOSE WORDS, labelled as mine: a sitting on hypothesis 1 ends in a library theorem about the
  slope form (root 701) or the rung, or in a Lean goal with the subgoal that blocks it written under its
  candidate, or in a candidate's kill line. A desk admission or a reading on a bed may be part of a sitting; it
  is not a sitting's end. Rule 6's second ending ("a desk identity checked on an exact bed") is read so from
  this date.
- 2026-12-06 02:31 EST, step 1.1.C1. The act 1.1.C1.L is placed between acts b and c: it is the sitting named
  two lines above, in the kernel, with its kill line; its text is under C1. Acts c and d keep their order
  after it.
- 2026-12-06 03:40 EST, step 1.1.C1.L. Its result is under C1: the kill line of act L is met by root 807
  (commit `abb2aa4eb2`; the root built after it, `titlefix/root_gfi1206`); the frame as a method is ended; C2
  is the current candidate. Acts c and d of C1 are not done and are not the current step.
- 2026-12-06 03:40 EST, step 1.1.C2.a. Its four answers are under C2. Question 3 is NOT answered for the
  flux half: it is written there as one statement at one coupling (the step law of the twist), NOT
  PROVED; one sampled doubling of it is on file (Row 78; the first writing said "tested on no bed", corrected
  at 03:42 EST after a search of the rows). Section 0 moves to 1.1.C2.b; what the exact corpus says of (P2)
  is under C2 (no counter-instance; no desk theorem).
- 2026-12-06 03:40 EST, the order of attack pasted by the operator at about 03:16 EST of this date (1: stop
  looking for a frame; 2: C2, whose flux half is the invention asked for; 3: then C3 and C4; 4: section 25
  into the library). Done of it: item 1 (root 807). Of item 2: act a, with the flux half stated and NOT
  PROVED. Of item 3: one exact two-dimensional reading placed beside C4 (the half-plane form is refuted; the
  disc form stands as typed); the acts a of C3 and C4 are not done. Item 4 is NOT DONE: the pair-tensor page's
  section 26 (ARGUED) says why the integer powers of the library cannot carry section 25 and names the three
  statements its build needs.
- 2026-12-06 03:40 EST, the operator's words of this date after 02:45 EST: "there is no "each sitting". this
  will be the final session". The word "sitting" in the amendment of 02:20 EST is this desk's; section 0's
  meter line now says "every report".
- 2026-12-06 03:59 EST, the operator's order after 03:44 EST: "prove the step law of the twist". NOT PROVED; the record is
  under C2. Said first there: the statement was not new on this date; it is the ledger's (H1) and 50.10(1), with
  nine library modules around it (roots 633, 685, 686, 702, 708 among them), found by a search made after the
  order. Proved on the page by arithmetic: the library's bound of the flux sum at the doubled time is attained,
  and with a hot neutral sector the flux ratio can rise under a doubling of the time; so the step needs the
  levels of the neutral sector. The current step is unchanged (1.1.C2.b); no meter moved.
- 2026-12-06 04:37 EST, the phased plan pasted by the operator after 04:00 EST ("verify what i was unable to
  verify here, then proceed and dynamically adjust as you work through all remaining steps"). VERIFIED AT THE
  LIBRARY AND THIS PAGE: (i) the four clauses of hypothesis 2 as typed, `CoverFarGeometryTwoLoopLayer2AHyp`
  (`LIB/SingleAsymptoticFreedomCorrelatorClayWeld4D.lean:959` to 1010): `FarGeometryIncrementHyp`; the midpoint
  clause (for every `k ≥ 2` and separated test function, kernels `K_iso m` invariant under `O(4)`, twice
  differentiable with the bound `C_reg (1 + |log a_m|)^p`, the site correlations at the grid midpoints within
  `ε_mid m → 0` of them); `LatticeTwoPointMatch` against `twoLoopModelRadial c_AF ratio Λ_YM`; eventually
  `δ4 ≤ ‖ursellCumulant4 …‖`. They are as section 3.II says. (ii) the eleven kinds of hypothesis 3: as listed in
  section 3.III. (iii) WALL 3A, READ AT ITS STATEMENT FOR THE FIRST TIME (the ledger's row A8 said "NOT READ"):
  `hlayer3A_transfer` (`LIB/SubExpMGFFourLayerMasterWeld4D.lean:4513`) asks, from cold boxes along the cover's
  schedule, that the site correlations of the group's rescaled cube field at `β_G` and those of the simply
  connected cover's at `killingCouplingRatio · β_G + Δβ_1loop` agree on the off-diagonal shell up to
  `ε_seq m → 0`. A CORRECTION OF THE PASTED PLAN AND OF SECTION 3.IV FOLLOWS FROM IT: for a simply connected
  group with a faithful carrier Wall 3A is a THEOREM with no hypothesis
  (`simplyConnected_faithful_layer3A_unconditional`, `LIB/All20FamiliesLayer3ATransferMasterWeld4D.lean:315`,
  root 714; its header names SU(2), SU(N) and Sp(1)). So for SU(2) step 4.2 asks Wall 1′ alone; Wall 3A is open
  only for the quotient groups of step 4.3. (iv) The roots named in the paste (798, 803, 633, 686, 804, 805, 691,
  701, 791) are the roots of this page. (v) In the paste the lines 2.3 and 2.4 stand twice and the sentence on
  the coupling-sequence statement stands under 2.2 and again under 2.4: a doubling of the paste; this page's
  Phase 2 is unchanged.
  ADOPTED FROM THE PASTE: step 1.0 (BUILD, only for the route through (A)) stands before step 1.1; the six-point
  routine of an attempt (search the library and the rows by content; the four admission questions; the
  degenerate instances: one site, the hot end, the circle group, a finite group, five dimensions, a
  centre-blind carrier; a two-sided run on the exact beds; the Lean statement; the kill line) is the routine of
  every attempt of step 1.1 from this date.
  STEP 1.0 IS BEGUN: its stake is the pair-tensor page's section 28 (commit `50f864c33c`), with three changes of
  design from that page's 26.3; its first module is in its first compile. The current step of FIND stays
  1.1.C2.b.
- 2026-12-06 05:36 EST, step 1.0 and step 1.1.C2.b. STEP 1.0 IS DONE: its exit is met by roots 808 to 811
  (commit `42c9e5829f`; the root built after them, `titlefix/root_klein1206`, 10104 jobs, rc 0); its text is
  in section 5 before step 1.1. (A) is NOT PROVED; (UNB) is NOT PROVED; no line of the meter moved. The exit as
  typed in the paste (a comparison of normalised traces) was not built; the rung was. ACT 1.1.C2.b IS CLOSED AS
  TYPED by the reading written under C2 on this date: the strong form of (P2) is the law J1, which keeps the
  factor `1/8` over the lemma's eight-fold widening, and the lemma then needs `c1 ≥ 2.4` against a proved
  `c1 = 2` on one link and measured `0.45` to `0.6`; so neither ending of act b would serve the bridge. The
  reason for the change of the act is that arithmetic, and the operator's words of 04:00 EST ("proceed and
  dynamically adjust"). (P2) is carried at the size the bridge needs. Section 0 moves to 1.1.C2.c. The order
  of the candidates does not change: C2, then C3, then C4.
- 2026-12-06 05:42 EST, steps 1.1.C3.a and 1.1.C4.a (the third item of the operator's order of attack). Both
  acts are done; their four answers are under C3 and C4, each consumer read at its statement. Neither is
  admitted to a proof line: question 3 has no answer for either, as for C2's flux half. So of the four
  candidates one is ended (C1's frame, root 807) and three stand unadmitted; the three are three coins of
  ONE statement (the tilt's slope at the cold tilts with a loss free of the side; the gaps' relative rates;
  a zero-free ball of the coupling that does not shrink with the side). What admits any of them is an
  answer to question 3: a line of argument that uses the non-abelian group in four dimensions and fails
  for the circle group, for a finite group and in five dimensions. No such line is on file, in the library
  or in any source read. The current step is unchanged (1.1.C2.c); no line of the meter moved.
- 2026-12-06 08:08 EST, step 1.1.C2.c and the line of step 1.0. ACT 1.1.C2.c IS DONE: its result is under C2;
  (P1) is NOT PROVED on a wide slice; the act ends with no theorem that counts for C2 (root 813 is one link,
  an island by the rule of 2026-11-19, said as a correction on the pair-tensor page's 32.0). Section 0 moves to
  1.1.C2.d. ON THE LINE OF STEP 1.0 three modules entered the library after the reading of 05:31 EST (roots
  812, 813, 814; the note after step 1.0, before step 1.1); the statement to prove on that line is now
  `ColdPointRatesHyp` (root 814): the rates at cold points with a constant times the logarithm of the side.
  The root built after each of the three (10105, 10106, 10107 jobs, rc 0, the same 257 older modules with
  Lake's warning mark). (UNB) is NOT PROVED; (A) is NOT PROVED; no line of the meter moved.
- 2026-12-06 08:29 EST, the line of step 1.0: A FAULT AND ITS REPAIR. `ColdPointRatesHyp` as first typed (root
  814, and root 815 through it) asked the rates at every cold coupling down to zero. There a positive excited
  level behaves like a power of the coupling and its relative rate is unbounded (ARGUED; one link shows it
  exactly), so the hypothesis was expected FALSE for every constant and RC4 and CPW1 said nothing. Found at
  the desk by the degenerate instance "the hot end", after the landings and not before the stake. REPAIRED
  the same hour: the hypothesis has a lower end of the coupling, taken at `1/(430 d)` (decision 5 of section
  8); both modules rebuilt by Lake with the clean mark; the pair-tensor page 32.8 and 32.9. Roots 811 and 812
  are not affected. Root 815 (the finish line with hypothesis 1 written as the pointwise form) entered the
  library on this date after the reading of 08:08 EST. (UNB) is NOT PROVED; no line of the meter moved.
- 2026-12-06 08:37 EST, the line of step 1.0: root 816 (`ColdPointRatesFromColdAnchorUnboundedCold4D`). The
  pointwise form anchored at any cold box; for SU(2) at the end of the proved window. THE STATEMENT TO PROVE
  ON THIS LINE, FOR SU(2), IS NOW `ColdPointRatesFromHyp SU2Group su2GaugeCarrier (241/2000) S₀ c` for the
  side `S₀` of RA3 and one `c > 0`: the one-sided rates, with a constant times the logarithm of the side, at
  the cold points above the kernel coupling `241/2000` (M2 of the meter). It asks nothing where the boxes
  are already proved cold. The degenerate ends of the coupling were put to the statement before its stake
  (the pair-tensor page 32.10). (UNB) is NOT PROVED; (A) is NOT PROVED; no line of the meter moved.
- 2026-12-06 08:38 EST, step 1.1.C2.d. ACT 1.1.C2.d IS DONE: its result is under C2. (P3) and the flux half
  are NOT PROVED; no proof line exists for either; the library puts a half-time sum in the place of a count
  of levels. C2 has had its four acts: no part proved on a slice wider than one site, no part refuted; by
  rule 6 of section 1 it does not keep the step, and it is NOT killed. Section 0 moves to 1.1.C3.b. The root
  built after root line 816: 10109 jobs, rc 0, the same 257 older modules with the warning mark of Lake. (UNB) is NOT PROVED; no line of the meter moved.
- 2026-12-06 11:53 EST, step 1.1.C3.b. THE OPERATOR'S ORDER OF ABOUT 11:05 EST: prove the statement of root 816
  (`ColdPointRatesFromHyp` for SU(2) above `241/2000`) by invention. Worked at the desk on the excess. ACT
  1.1.C3.b IS DONE and its result is under C3: five forms of the excess with the place where the volume enters
  each, one identity proved on the page, one exact property of a single plaquette for question 4, no library
  statement. C3 is not killed. Section 0 moves to 1.1.C3.c. (UNB) is NOT PROVED; (A) is NOT PROVED; no line
  of the meter moved.
- 2026-12-06 12:58 EST, step 1.1.C3.c. ACT 1.1.C3.c IS DONE and its result is under C3. In the library:
  root 817 (`TiltSlopeFromFirstWeightAndHalfVariance4D`, staked under C3 in commit 1af9ef130d before its
  first compile; built by Lake with the clean mark; the probe and the axioms file at `LEAN_RC=0`). The open
  content of a block step moves from the whole tilt to its first point and one variance on the half box;
  the block step of an observable is in the library as an exact identity with its remainder. No slope, no
  variance and no covariance is bounded. (W-a) and (W-b) are NOT PROVED. The operator's pasted block was
  considered (item 5 of the result). Section 0 moves to 1.1.C4.b. (UNB) is NOT PROVED; (A) is NOT PROVED;
  no line of the meter moved. The root built after root line 817 (12:59 EST): 10110 jobs, rc 0, the same 257
  older modules with the warning mark of Lake, no error mark (`titlefix/root_tiltvar1206/`).
- 2026-12-06 13:28 EST, step 1.1.C4.b. ACT 1.1.C4.b IS DONE and its result is under C4. In the library:
  root 818 (`ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D`, staked under C4 in commit 15d7b41eb8
  before its first compile; its first compile clean; built by Lake with the clean mark; the probe and the
  axioms file at `LEAN_RC=0`). C4 IS KILLED BY ITS LINE: the radius obtained is the fourth power of the
  side, and about a centre below a first non-cold coupling no radius above the distance to it carries the
  pair of logarithms at infinitely many dyadic sides (line 330 of the module). M4 moves from 3 to 2. (UNB)
  is NOT PROVED; (A) is NOT PROVED; M1, M2 and M3 did not move.
- 2026-12-06 13:28 EST, THE ORDER AFTER THE LAST WRITTEN ACT (rule 3). Act 1.1.C4.b was the last act
  written under step 1.1. C1's frame is ended, C4 is killed, C2 has had its four acts and keeps no step
  (rule 6). C3 keeps the step: its last act ended with a library theorem (root 817). Its next act is named
  here BY THIS DESK, NOT BY THE OPERATOR: **1.1.C3.d**, the rung with a soft last blocking. THE REASON: act
  c traded the open content of a rung for a first slope and one variance; the variance is bounded by the
  oscillation of the direction (root 817, line 346), and the oscillation of a blocked direction is governed
  by the sharpness of the LAST blocking alone. At the sharpness zero the blocked weights would be
  constants (READ AT THE DEFINITIONS, not compiled: `stapledLinkAct` is `a/192` times a sum, so at `a = 0`
  the norm is one and `stapledLinkKer` is one, `LIB/CovariantStapledBlockGauge4D.lean:350, 376, 390, 407`;
  no lemma is on file), the tilt would run between constants, and the rung would say only that its two
  ends are cold. If
  so, `TiltRung` is a frame with no content of its own, as the certificate of C1 was (root 807), and C3 is
  its mechanism, (W-a) and (W-b) with a sharp kernel, not its statement. The act ends with a library
  theorem either way. The operator replaces this act by one dated line; no work on it was done on this
  date.
- 2026-12-06 13:29 EST, the root built after root line 818: 10111 jobs, rc 0, the same 257 older modules
  with the warning mark of Lake, no error mark (`titlefix/root_zerostrip1206/`).
- 2026-12-06 14:09 EST, step 1.1.C3.d. ACT 1.1.C3.d IS DONE and its result is under C3. In the library:
  root 819 (`TiltRungIsItsColdEndsBySoftLastBlocking4D`, staked under C3 in commit 0cdc2ca2a3 before its
  first compile; built by Lake with the clean mark; the probe and the axioms file at `LEAN_RC=0`). For
  `b, b' ≥ 0` a rung from `b` to `b'` exists if and only if both couplings are cold; the statement of C3
  is the gain itself. C3's FRAME IS ENDED AS A METHOD; M4 moves from 2 to 1. (UNB) is NOT PROVED; (A) is NOT
  PROVED; M1, M2 and M3 did not move.
- 2026-12-06 14:09 EST, THE ORDER AFTER THE ACTS OF STEP 1.1 (rule 3). Every candidate of step 1.1 has had
  its acts. C1 and C3 are frames (roots 807, 819). C4 is killed (root 818). C2 is alive and keeps no step;
  its flux half asks, as its act (a), the block step with the twist as its observable. So the search of
  step 1.1 has one finding: no candidate's statement is smaller than the walk, and each stops at the same
  piece, the block step at weak coupling with a bounded remainder for an observable. That piece is step
  2.2 of this page. STEP 2.2 IS TAKEN NOW, OUT OF ITS PHASE'S ORDER, BY THIS DESK AND NOT BY THE OPERATOR;
  step 1.2 waits for it. Its first act is named here: **2.2.a** (FIND), the statement of the size of the
  remainder of one block step that can be true at weak coupling, with the sharpness of the kernel tied to
  the coupling (root 819: at the sharpness zero the step is exact and empty), for one named observable,
  put to the exact beds on file and to the degenerate instances before any stake. The operator replaces
  this by one dated line; no work on it was done on this date.
- 2026-12-06 14:10 EST, the root built after root line 819: 10112 jobs, rc 0, the same 257 older modules
  with the warning mark of Lake, no error mark (`titlefix/root_softrung1206/`).
- 2026-12-06 15:02 EST, THE OPERATOR'S ORDER AFTER A SIDE NOTE, AND THE ORDER OF WORK (rule 3). The note: the
  weak block step, built, does not by itself give hypothesis 1; the stretch between the proved window and
  its threshold has no method. The operator: "and so therefore figure out and pursue in full the
  complimentary method that CAN prove it". Written under C2 on this date: what stays open once the weak
  step is built (one cold box at one coupling at or above its threshold,
  `LIB/ColdGainOneTargetWeakCoupling4D.lean:61`), what the complement is (a statement at one coupling in
  the side: C2), and where the record holds its method and where that is parked. SECTION 0 MOVES from 2.2.a
  to **1.1.C2.e**, named by this desk; step 2.2.a waits behind it. (UNB) is NOT PROVED; (A) is NOT PROVED;
  no line of the meter moved.
- 2026-12-06 18:28 EST, ACT 1.1.C2.e: ITS REQUIRED READING IS DONE WHOLE AND IT HAS NEITHER ITS EXIT NOR ITS KILL.
  Read on this date: the working note's sections 7 and 9 (the rest was read before), the log's 47.5, 50.2,
  50.3, 50.10, 52.2 to 52.4 and 52.8. The open statement stays the log's 52.8 (1), in its words: at one
  coupling of order one, a descent of the flux weight in the side from a hot box, by a step that the Maxwell
  model does not share. No statement was added to it. What the desk derived on this date before the reading
  (the squaring of the flux weight when the time is doubled, with the neutral defect as its factor; the
  exchange in a spatial side) is ON FILE: `fluxSum_double_le_of_slabNeutralDefect` and the spatial exchange
  laws of `LIB/SpatialSectorExchangeAndNeutralDoubling4D.lean` (SXN2 to SXN4), the twist ratios against the
  flux sum in `LIB/PeriodicTwistWalshAndThickVortexStiffness4D.lean` (PTWV2). Those laws hold for the circle
  group too, so none of them is the step. What is missing is named in the log's 50.3 (f): a test variable
  whose covariance with the wall's electric field is a contact term below the first layer; and the bridge
  from the pinned box to the periodic one (52.5, 52.9). THE SAME DAY, ON THE OPEN HYPOTHESIS OF THE RATES
  (root 816): its test on growing slices is on file since 2026-11-30 (the sieve's section 8, LW1 and LW2;
  no growth; a sampler); the record is `unify/su2site/RESULT_2026-12-06.md` with its addendum (commit
  `3fa6ee56bf`). THE OPERATOR'S ORDER OF 18:2x EST ON REPORTS: the lines of the meter and the refrain of what
  is open are not to be put before the operator again; a report says what was done, and for what is open
  the statement that would close it, the acts and the help required (the order of 2026-12-03).
- **2026-12-06 20:34 EST, TWO ROOTS FOR CANDIDATE C1's STRONG END, ON THE OPERATOR'S WORD OF THIS EVENING ("commit
  that to the library"); THE CURRENT STEP IS NOT CHANGED.** (UNB) is NOT PROVED; (A) is NOT PROVED; act 1.1.C2.e
  has neither its exit nor its kill; nothing of this line is a step of it. IN THE LIBRARY: root 820,
  `ElectricLatticeChainFormEverySliceRates4D` (Theorems A′ and B of the pair-tensor page's section 20 in the
  eigenvalue form: the chain form of one link with `kappaB = 1/(1 + sqrt(β² + 1) − β)`, and every finite family
  of links at every coupling with constants that do not see the family; its page section 33); root 821,
  `FrustrationFreeNormalFormEveryLevelRates4D` (Theorem FF and its affine form: a normal form of
  `−log(T/λ₀)` whose local terms are bounded below by the electric energy of their own regions, plus a remainder
  bounded in norm, gives `rate ≤ a + b · level` for EVERY level with constants that hold the largest sum through
  one link and nothing of the number of links; its page section 34). Both built by Lake with the clean mark;
  the root built after each (10113 and 10114 jobs, rc 0). BOTH ARE ISLANDS by the rule of 2026-11-19. WHAT ROOT
  821 IS FOR: act 1 of the page's 20.8 (the affine rate bound (AFF) at strong coupling) asked the bound for every
  excited level, which the particle analysis of the literature does not give; FF gives every level at once from
  the SIZES of one normal form. WHAT IS OPEN ON IT: the normal form itself for the slice of the gauge theory
  (the page's statement NF, 34.4), at any coupling. One source of the mechanism was read at its text today
  (Michalakis and Zwolak, arXiv:1109.1588v3: its Propositions 1 and 2 are the normal form and the relative
  bound for finite-dimensional sites and bounded perturbations; 34.11). WHERE THE ROAD CANNOT GO (ARGUED, 34.6):
  its constants grow like a power of the correlation length away from strong coupling, and by 30.1 such a
  constant does not give the crossing.
- **2026-12-06 22:29 EST, ACT 1.1.C2.e ENDED BY ITS EXIT (ROOT 822); THE DESK NAMED ACT 1.1.C2.f; ROOT 823 IS ITS
  SECOND INSTRUMENT.** (UNB) is NOT PROVED; (A) is NOT PROVED. THE OPERATOR'S WORDS OF THIS EVENING: at about
  21:50 EST, on a three-part route the desk had proposed at about 21:40 EST (the turn-taking map `stepAll`; its
  verdict for SU(2); a bridge from the box to its bond-moved image), "Proceed through all 3 parts without
  stopping. If something is unexpected, then dynamically adjust"; at about 22:15 EST, with the report of the
  session f0b73852 pasted, "these may be worth your time". WHAT THE DESK FOUND FIRST AND SAID TO THE OPERATOR AT
  ONCE: part three is ruled out by rows on file (the log's 2505, 1058, 414), which were read after the proposal
  and not before it; the pasted report's own bed agrees (the variance order fails at two couplings of the
  crossover). WHAT WAS DONE: two modules of the session f0b73852 were read at their statements and put through
  Lake in the library, byte for byte, each with the clean mark, its probe and its axioms file at LEAN_RC=0 and
  the root built after it (10115 and 10116 jobs, rc 0): root 822 (the exit of act e) and root 823. NOT ENTERED:
  the seven other scratch modules of that session (the module of step 2.2.a, three conditional welds of the
  layers 2A and 3B, and three modules that import them); the hypotheses they type are not yet tested on
  degenerate instances (the rule of 2026-11-28), and none is a step of the current act. THE NUMBERS OF THAT
  SESSION'S PROGRAMS (the variance order on the box of side 2; a Cramér–Rao bound of a stiffness at the sides 2,
  3 and 4; the ratio of the neutral and flux gaps; the "quantified gap" of a weld whose hypotheses are open) ARE
  READINGS OR CONDITIONAL STATEMENTS: no line of this page rests on one. The bound's readings fall from the side
  2 to the side 3 at the four couplings read; from the side 3 to the side 4 they rise at the coupling 1.2 and are
  flat at 2.0.
- **2026-12-06 22:57 EST, ROOTS 824 AND 825, ON THE OPERATOR'S RELAY OF ABOUT 22:45 EST; THE CURRENT STEP IS NOT
  CHANGED.** (UNB) is NOT PROVED; (A) is NOT PROVED. THE OPERATOR'S MESSAGE: a line of the session f0b73852
  ("zero errors in the main Casimir and Wittenstein components ... standard axioms ... the intentional failure
  in the forged variant") with the path of `gate2_agy_20261206/CurvedConvexExtensionHerbstDipoleAndSeamWeld4D.lean`.
  READ AT THE RECORDS: the line is true of the module `SU2HaarLieIBPCasimirAndWittenStein4D` (compile, probe and
  axioms at LEAN_RC=0; the forged control a type mismatch, the Casimir value −3 bent to −1). The file at the
  path is another module, on the finish line's second hypothesis: when the message came its last compile
  record (22:43:38 EST) ended LEAN_RC=1 with seven errors; its text was rewritten at 22:47:09 and 22:53:10 EST
  and compiled at 22:54:54 EST with LEAN_RC=0; its probe record of 22:55:33 EST ends LEAN_RC=1. It is not
  entered: it is not a step of the current act and it imports the weld chain that is not entered. ENTERED:
  root 825 (the Casimir and Witten–Stein module; it binds `linkHaar4D`, the condition written in the desk
  note's section 8) and root 824 (the one module it needs, with its header rewritten at its strength and an
  unused scratch import dropped); Lake's clean mark on each, probes and axioms at LEAN_RC=0, the root built
  (10118 jobs, rc 0). WHAT ROOT 825 LEAVES OPEN: a test field and a lower bound of its quotient
  `E[N₁]²/E[S₁²]`, at one coupling of order one and every side, by an argument that fails for the circle
  group (act 1.1.C2.f in the letters of the pinned box), and beside it the passage from the pinned box to the
  periodic one (the log's 52.5, 52.9).
- **2026-12-06 23:24 EST, ROOT 826: THE PINNED BOX OF ROOTS 823 AND 825 IS EMPTY; THE LINE ABOVE IS CORRECTED;
  THE CURRENT STEP IS NOT CHANGED.** (UNB) is NOT PROVED; (A) is NOT PROVED. THE OCCASION: a side note to the
  operator (the passage from the pinned box to the periodic box is unproved; the two pinned sheets are two
  steps apart) and the operator's word, "prove the link, or switch out the box". WHAT THE DESK FOUND AT THE
  LIBRARY'S DEFINITIONS: the pins are functions of single links with pairwise disjoint endpoints and every
  link is integrated, so a gauge change on one pinned sheet alone moves that sheet's pinned element freely.
  IN THE LIBRARY, root 826, `PinnedSheetGaugeConstancyAndVanishingStiffness4D` (staked in the desk note's
  section 9, commit `af95424261`; Lake's clean mark; probe and axioms at LEAN_RC=0; the root built, 10119
  jobs): the two-sheet pinned partition function is constant for every compact group; for SU(2) the pinned
  centre-twist deficit, the pinned mean current at every angle and `su2PinnedStiffness4D` are zero at every
  coupling and every box with `N 0 ≥ 3`, `N 1 ≥ 2`. SO: the inequality of root 823 reads `0 ≤ 2 · 0`, the
  bound of root 825 bounds `0`, and no passage from that box can carry content. THE BOX IS SWITCHED OUT: act
  1.1.C2.f keeps the periodic box and root 822 and loses roots 823 and 825 as instruments (its text and
  sections 0, 4.2 and 9 are corrected in this commit). WITHDRAWN: the two sentences of the line above that
  read root 825 as leaving "a test field and a lower bound of its quotient" open, and the same reading given
  to the operator at about 22:35 and 23:00 EST; the roots were entered without the test that section 9 now
  names. WHAT A STIFFNESS WITH CONTENT NEEDS (ARGUED, the desk note's section 10): one group element carried
  to every plaquette of the stack in a common frame; the frame is the open object (the working note's (W1)
  to (W3)), on any box. FOR THE SESSION f0b73852: its modules on that pinned box bound zero; a pinned object
  is to be tested by a gauge change on one pinned piece before more is built on it.
- **2026-12-07 00:09 EST, ROOTS 827 TO 835: NINE MODULES OF THE SESSION f0b73852 ENTERED; ONE TARGET OF THE DESK WITHDRAWN;
  ONE DOUBT ON A PREMISE WITH AN EXACT ROW; THE CURRENT STEP IS NOT CHANGED.** (UNB) is NOT PROVED; (A) is
  NOT PROVED. THE OCCASION: the operator's order of 2026-12-06 about 23:28 EST, "work alongside the concurrent
  antigravity session, then. integrate it's proofs and proofs-of-concepts into the official kernel as it
  works". WHAT ENTERED (each read at its header and main statements and graded; Lake's clean mark with no
  warning line naming it; probe and axioms file at LEAN_RC=0; 72 statements on the standard axioms; the
  root built, 10128 jobs; the scratch records committed before each library build; the library text is
  the scratch text with its imports given the library prefix and one section added to the header, the
  grade at entry): 827 CouplingTiedStapledObsStepAndDegenerateBeds4D, 828
  AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D, 829
  LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D, 830 SubGaussianDipoleCollarAndSmallFieldHlow4D,
  831 MinimalLandauParamagneticTuranAndDipoleL2Weld4D, 832 SymplecticHaarMoserStiffnessAndEvenOddWallOrder4D,
  833 CurvedConvexExtensionHerbstDipoleAndSeamWeld4D, 834 SU2ConvexExtendedWilsonBoltzmannHerbstDipole4D,
  835 PeriodicBoxStackFirstVillainFoilAndDefectThreshold4D. Their rows are in sections 4.2, 4.3 and 4.4.
  WHAT THEY ARE: 827 serves step 2.2.a (exact beds; no bound at weak coupling). 828 to 830 move the second
  and third hypotheses of the finish line onto other typed hypotheses, proved for no group. 831 and 832
  are islands. 833 and 834 are conditional on a log-Sobolev premise. 835 serves act 1.1.C2.f and proves
  no line of the step law. THAT SESSION'S PROGRAMS (`gate2_agy_20261206/micro`, in commits `6ef6908846` and
  `2a40c4c291`) are readings; no library statement rests on one. WITHDRAWN BY THE DESK: statement (TW) of
  the desk note's section 7 as a statement for every box (section 9 above, the first new item; the desk
  note's section 11); that session's test found the failure, and the reason given for (TW) on 22:37 EST (a
  single twisted minimum) was wrong. THE DOUBT: the Herbst premise of roots 833 and 834 read on the free
  field (section 9 above, the second new item). THE WORKING ARRANGEMENT: the hand-off file
  `unify/agy/HANDOFF_TO_f0b73852.md` (what is in the library, the test of a pinned object, the closed
  roads, what makes a module quick to integrate, the requests to that session's beds); the tools
  `unify/agy/ready.sh`, `assemble.sh`, `probes.sh`; a module is taken when its three records pass and its
  texts have rested two minutes. WHAT CLOSES THE CURRENT STEP IS UNCHANGED: a rise of the twist ratio
  under the doubling of a hot cube at one coupling of order one, by an argument one of whose lines fails
  for the circle; in the letters of root 835, the hypothesis of its consumer (the box follows the map
  `r ↦ D(D(r)⁴)⁴` from below, from a first ratio of at least `21/100`), whose stacking half has no sign
  for every box, so the statement to prove is on the sum of the two defect terms.
- **2026-12-07 00:16 EST, ROOT 836: THE LAW OF ONE LINK UNDER A GAUGE-INVARIANT WEIGHT IS HAAR MEASURE; THE TEST OF A
  LOG-SOBOLEV PREMISE; THE CURRENT STEP IS NOT CHANGED.** (UNB) is NOT PROVED; (A) is NOT PROVED. IN THE
  LIBRARY, root 836, `SingleLinkLawIsHaarAndHerbstConstantFloor4D` (staked in the desk note's section 12,
  commit `8b12053cdf`; three scratch texts kept; Lake's clean mark; probe with six known answers and axioms
  file at LEAN_RC=0; nine statements on the standard axioms; the root built, 10129 jobs). WHAT IT GIVES THE
  WORK ON THE SECOND HYPOTHESIS: a compiled test of the shape of the premise of roots 833 and 834 (section
  9, the item on a Herbst premise, has the test in words). The second moment follows from the moment bound
  for every real proxy (the stake asked a nonnegative one; the kernel showed the hypothesis unused). WHAT
  IT DOES NOT GIVE: a statement on the dipole or on any gauge-invariant observable; for those the free
  field's exact row stands as a reading, and the repair named in section 9 (a free variance proxy with the
  side condition `σ² ≤ c R⁻⁴`; the Brascamp–Lieb form) is not built.
- **2026-12-07 00:52 EST, ROOT 837 (THE DOUBLING IN THE COUPLING, EXACT); THE AUDIT OF ROOT 828 (ITS COLLAR CLAUSE IS OF THE
  SHAPE D5); THE CURRENT STEP IS NOT CHANGED.** (UNB) is NOT PROVED; (A) is NOT PROVED. THE OCCASION: the
  operator's order of 2026-12-07 about 00:38 EST, "Keep checking the other session as it proves everything
  remaining for the clay complete proof, then integrtae fully and dynamically adjust and problem solve
  until we have the complete proof". IN THE LIBRARY, root 837,
  `PeriodicExcessActionDoublingAndDegenerateHypChecks4D` (the session f0b73852's Module 14; Lake's clean
  mark; probe and axioms at LEAN_RC=0; twelve statements on the standard axioms; the root built, 10130
  jobs): its row is in section 4.2 and act 1.1.C2.f names it as an instrument. It gives the step its
  exact form in the coupling and proves no bound of it. THE AUDIT (owed since the line of 2026-12-07 on
  roots 827 to 835): the collar clause of root 828's typed hypothesis asks, for one event, a conditional
  bound at every exterior and a tail exponentially small in the radius; the verdict on that pair is on
  file since 2026-12-02 (`SYN` 9CB item 4; ARGUED), and the finish line's own bundle does not carry it. The
  row of root 828 in section 4.4 says so; the repair (the clause under the full measure) is named to that
  session. THE BEDS: two programs of that session disagree on the sign of the cube's doubling at the
  printed couplings 2.40 and 3.20, one of them with a spread of the size of the quantity on the side-4
  cube; no reading of the side-4 cube is used on this page; the desk note's sections 13 and 14 hold what
  was read and what was withdrawn. THE STEP IN ITS EXACT FORM (root 837): at one coupling `β` of order one
  and for every hot cube, `∫₀^β (E(b; L) − E(b; 2L)) db ≥ δ > 0`, with `E` the excess action of the twist.
  This is the plan's rung in the coin of the twist ratio (the desk note's section 14, item 1).
- **2026-12-07 01:04 EST, ROOT 838 (THE REPAIRED FORM OF THE DIPOLE BOUND, CONDITIONAL; ONE EXACT ORTHOGONALITY); THE
  CURRENT STEP IS NOT CHANGED.** (UNB) is NOT PROVED; (A) is NOT PROVED. IN THE LIBRARY, root 838,
  `SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D` (the session f0b73852's Module 15, importing roots
  836 and 830; Lake's clean mark; probe and axioms at LEAN_RC=0; eight statements on the standard axioms;
  the root built, 10131 jobs). Its row is in section 4.3. It carries out the repair that section 9 names
  for the premise of roots 833 and 834 (gauge-invariant observables, a free variance proxy, every
  radius) and compiles the statement that the hand-off had only argued (no correlation between a
  mean-zero function of one link and a function blind to the gauge change at its far endpoint). WHAT IT
  LEAVES OPEN FOR THE SECOND HYPOTHESIS, IN ONE LINE: for the dipole `X` of a tent `W` under the convex
  weight, a moment or Herbst bound with the proxy `σ² ≤ ‖W‖²/(c β)` at every radius. The free field has
  `0.490 ‖W‖²/β` (the exact row of 2026-12-06); for SU(2) the cross term of the first derivative of the
  action with the second derivative of the plaquette angle, of the size `β θ`, is what a proof has to
  control, and it is not small against the lowest mode of a ball of radius `R` once `θ` exceeds `R⁻²`: the
  bound is a statement over the scales (one block step's fibre at a time), not of one convex weight.
- **2026-12-07 01:27 EST, ROOT 839 (A PINNED OBJECT WITH CONTENT; ITS DEFICIT IS A HALF-TIME CORRELATION); THE CURRENT
  STEP IS NOT CHANGED.** (UNB) is NOT PROVED; (A) is NOT PROVED. IN THE LIBRARY, root 839,
  `AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D` (the session f0b73852's Module 16, importing
  roots 826 and 822; Lake's clean mark; probe and axioms at LEAN_RC=0; five statements on the standard
  axioms; the root built, 10132 jobs). Its row is in section 4.2. It answers section 9's item on the
  pinned box with a pinned object whose gauge behaviour is a theorem, and its header says what the desk
  argued in the hand-off's section 11: the deficit tends to zero with the pin strength and is the
  correlation of two Polyakov sheets at half the time, so the module bounds neither the twist ratio nor
  the flux odds. FOR ACT 1.1.C2.f: the instruments stay roots 822, 835 and 837. In that session's
  pipeline at this hour: its Module 17, the collar clause of root 828 restated under the full measure
  (the repair named on 2026-12-07 00:5x EST).
- **2026-12-07 01:53 EST, ROOT 840 (ROOT 828'S COLLAR CLAUSE RESTATED UNDER THE FULL MEASURE); THE AUDIT OF ITS OTHER
  CLAUSES FINDS THE SAME PAIR IN THE SHORT-DISTANCE EXPANSION; THE CURRENT STEP IS NOT CHANGED.** (UNB) is
  NOT PROVED; (A) is NOT PROVED. IN THE LIBRARY, root 840,
  `FullMeasureAlgebraicCollarContinuumSO4RepairAndDegenerateCheck4D` (the session f0b73852's Module 17,
  importing roots 828 and 837; Lake's clean mark; probe and axioms at LEAN_RC=0; six statements on the
  standard axioms; the root built, 10133 jobs). Its row is in section 4.4. It carries out the repair named
  on 2026-12-07 00:5x EST for the collar clause. THE AUDIT (this desk, the same hour; ARGUED in the Maxwell
  picture, not compiled): the typed hypothesis keeps, in its clause on the expansion of a product of two
  channels at short distance, an event `G_ball` with `ymExpect4D (G_ballᶜ) ≤ C · exp(−γ_lf · R)` (`R` the
  radius of the ball in lattice units, which grows without bound along the schedule) and bounds with
  constants independent of `W` at EVERY `W ∈ G_ball`. To have so small a complement the event has to hold
  exteriors whose coherent field at the scale of the separation is unbounded in physical units, and on
  those no remainder constant independent of the exterior can hold. The clause of the library's own
  reduced bundle (root 693) and of the 46-clause bundle is on correlators with spectators under the full
  measure and names no exterior. SO, FOR THE THIRD HYPOTHESIS: the forms to prove are the ones on file
  (section 3.III); a weld onto a new typed hypothesis shortens nothing unless every clause of the new
  hypothesis is at most what those forms ask. WHAT WOULD BE A LINE OF PROOF: one clause of the 46 proved
  outright; the candidates that rest on exact lattice facts are the signs and the reflection clause (kind
  5) and the algebraic laws of the sector data (kind 6). Said to that session in the hand-off's section 13.
- **2026-12-07 02:44 EST, ROOT 841 (ONE BLOCK STEP'S FIBRE: A DIPOLE BOUND WITH NO ANALYTIC PREMISE, ON A BOX OF CHART
  COORDINATES); THE CURRENT STEP IS NOT CHANGED.** (UNB) is NOT PROVED; (A) is NOT PROVED. IN THE LIBRARY,
  root 841, `SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D` (the session f0b73852's Module
  18, importing roots 766, 639, 631 and 838; Lake's clean mark; probe and axioms at LEAN_RC=0; seven
  statements on the standard axioms; the root built, 10134 jobs). Its row is in section 4.3. GRADED ON
  THREE POINTS NAMED TO THAT SESSION BEFOREHAND: (1) no moment, Herbst or log-Sobolev premise is left in
  its statements (READ at the hypotheses of line 2250); (2) its header says the object is an expectation
  on a box of chart coordinates and not a conditional law of `ymExpect4D`; (3) its header gives the size
  of the box in numbers. THE CONTROL: the scratch control failed on an unknown identifier and so had not
  tested its claim; the library's probe folder holds a control that fails on the claim with a type
  mismatch, and `unify/agy/ready.sh` now refuses a control whose record fails on a name (the other
  thirteen scratch controls of that folder fail on their claims). WHAT THIS IS FOR STEP 2.2: the convexity
  of one block step's fibre with a constant free of the radius, which is what makes the dipole's proxy
  `‖W‖²/(c β)` and not `‖curl W‖²/κ`. WHAT STAYS OPEN BETWEEN IT AND THE SECOND HYPOTHESIS, IN ORDER: (i)
  the passage from `ymExpect4D` to the box (the fibre as a conditional law of the lattice measure given
  the coarse field, in the chart, on the small-field event); (ii) backgrounds that are not within
  `10⁻⁸` of the identity on every link; (iii) the composition over the scales; (iv) the large fields.
- **2026-12-07 12:09 EST, ROOTS 842 AND 843 (ONE BLOCK STEP'S CHART CONDITIONAL LAW ON `ymExpect4D`; 32 CONJUNCTS OF THE THIRD
  HYPOTHESIS' BUNDLE, 24 OF THEM FOR EVERY TOWER); STEP 3.1 GAINS A READING: THE TOWER IS THE WITNESS THAT
  CARRIES THE BUNDLE; THE CURRENT STEP IS NOT CHANGED.** (UNB) is NOT PROVED; (A) is NOT PROVED. IN THE
  LIBRARY (the session f0b73852's Modules 20 and 19; Lake's clean mark; probes and axioms at LEAN_RC=0;
  nine and eight statements on the standard axioms; the root built, 10136 jobs): root 842,
  `SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D` (its row is in section 4.3), and root 843,
  `OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D` (its row is in section 4.4). ROOT 842 IS THE
  ITEM (i) OF THE LINE OF 02:44 EST: the fibre of one block step as a conditional law of `ymExpect4D`, in
  the chart, on the event around one background, with no premise. WHAT STAYS OPEN BETWEEN IT AND THE
  SECOND HYPOTHESIS, IN ORDER: (ii) convexity of ITS density (the exact logarithm of the block kernel) at
  a sharpness above zero around backgrounds that are small on plaquettes and not on links (that
  session's Module 21, in its compile); (iii) the composition over the scales, which asks at every scale
  that the coarse weight after the steps before it is again of a form the step's convexity holds for;
  (iv) the large fields and the cover of the fibre by chart events. ROOT 843, READ AT ENTRY: the bundle
  is an existential statement over its tower, and its conjuncts are coupled through the tower. The
  module's weld states "the other 13 conjuncts" at ONE tower (the canonical multipliers with no factor of
  the coupling, the non-tag channels summed over the 384 signed permutations, no subtraction). ARGUED
  (not compiled; `unify/agy/desk/LAYER3B_FIXED_TOWER_AUDIT_2026-12-07.md`): at that tower the stress
  channel is `g₀²` times the canonical stress tensor and its correlations tend to zero along the schedule,
  against the floor of conjunct 42 and the generator clause of conjunct 43; and a word of two plaquettes
  contains `a^(−4)` times the mean plaquette times the one-plaquette channels (an algebraic identity),
  against conjuncts 13 and 39. So the weld's hypothesis cannot be met and the count "13 remain" is not a
  measure of the third hypothesis. WHAT THE READING GIVES STEP 3.1: the witness tower has stress
  multipliers with the factor `β_m`, and mixing lists and constants that depend on the level and subtract
  the shorter words; one question is left open in the note's section 5 (whether the admixture
  `Tr(F_p F_q)` of two plaquettes with a common axis can be subtracted inside the tower's structure).
  THE STATEMENT THAT WOULD SHORTEN HYPOTHESIS 3 (not in the library; said to that session in the
  hand-off's section 15): the conjuncts of kinds 1, 2, 3, 5 and 6 for EVERY base tower of a class given
  by laws (`HasPolyBoundedRenormMultipliers4D`, `IsReflWiredRenormPackage4D`, the limit of the trace
  mixing), the tower left free. Root 843's part for every tower (conjuncts 14, 15, 17 to 38) is of that
  form already, at one fixed choice of the sector data.
- **2026-12-07 12:32 EST, ROOT 844 (CONVEXITY OF THE EXACT CHART DENSITY OF ONE BLOCK STEP AROUND BACKGROUNDS SMALL ON
  PLAQUETTES, ON `condFluctExpect`); WHAT THE SECOND HYPOTHESIS' CHAIN HOLDS AND WHAT IT ASKS NEXT; THE
  CURRENT STEP IS NOT CHANGED.** (UNB) is NOT PROVED; (A) is NOT PROVED. IN THE LIBRARY, root 844,
  `ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D` (the session f0b73852's Module 21, importing
  root 842; Lake's clean mark on the third build; probe and axioms at LEAN_RC=0; six statements on the
  standard axioms; the root built, 10137 jobs). Its row is in section 4.3. IT IS THE ITEM (ii) OF THE LINE
  OF 12:09 EST, for the top level of a tower: the density is root 842's exact one, the background is
  small on plaquettes only, the statement is on `condFluctExpect`. THE CHAIN OF STEP 2.2 NOW, IN THE
  KERNEL: root 841 (convexity of a fibre density with the quadratic penalty), root 842 (the fibre as a
  conditional law of `ymExpect4D`, in the chart), root 844 (convexity of that law's exact density and
  the conditional moment bound of a dipole). ALL THREE ARE ONE STEP, AT THE TOP LEVEL, ON A BOX OF THE
  RADIUS `10⁻³²`. WHAT THE CHAIN ASKS NEXT, IN ORDER, each a statement not in the library: (iii-a) the
  same convexity for the density built from the EFFECTIVE weight of a level below the top (the weight
  left after the finer levels are integrated), on an event of that level's fields: this is where the
  renormalization group's control of the effective action enters, and no module holds any part of it;
  (iii-b) the tent's conditional means as an adapted, continuous family along the tower, with the
  increments' Lipschitz constants; (iv) a family of backgrounds that covers the typical coarse fields,
  and the bound of the complement of the good events. That session's Module 22 (staked 11:45 EST, in its
  compile) is the exact tower of block steps and a composition lemma whose hypothesis is (iii-a) and
  (iii-b) as bounds of each level's conditional moment; it will be graded as a conditional weld onto
  them. A TOOLING FACT OF THIS ENTRY: under the library's module name Lake ended the main theorem in a
  heartbeat timeout at the default limit where the scratch compile of the same text passed; the library
  text carries one option line with its comment (`unify/agy/land/insert_heartbeats_844.sh`, the records
  `land10.try1.out` and `land10.try2.out`); and the readiness tool now refuses a forged control whose
  record fails on a limit of the elaborator.
- **2026-12-07 13:10 EST, ROOT 845 (THE TOWER OF BLOCK STEPS AS ONE MEASURE, AND THE COMPOSITION OF THE LEVELS AS A
  CONDITIONAL WELD); THE CURRENT STEP IS NOT CHANGED.** (UNB) is NOT PROVED; (A) is NOT PROVED. IN THE
  LIBRARY, root 845, `MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D` (the session
  f0b73852's Module 22, importing roots 491 and 844; Lake's clean mark on the first build; probe and
  axioms at LEAN_RC=0; fourteen statements on the standard axioms; the root built, 10138 jobs). Its row
  is in section 4.3. WHAT IT ADDS TO STEP 2.2: the frame in which the levels compose. The tower's joint
  measure, the effective weight of each level and the chart identity at every level are identities with
  no premise; the composition is a weld whose hypothesis at each level is a bound of a conditional
  moment under that level's effective weight. So THE SECOND HYPOTHESIS' CHAIN IS NOW: three statements
  with no premise for ONE step at the TOP level (roots 841, 842, 844), and a frame (root 845) that turns
  the same statement at EVERY level into the bound over the tower on the good events. THE STATEMENTS IT
  ASKS, unchanged from the line of 12:3x EST and still in no module: (iii-a) convexity of
  `effStapledChartNegLogDensity` for the effective weight of a level below the top; (iii-b) the tent's
  conditional means as an adapted continuous family with each increment's Lipschitz constant; (iv) a
  family of backgrounds over the typical coarse fields and a bound of the complement of the good events
  that does not grow with the volume. STAKED BY THAT SESSION AND NOT YET IN ITS RECORDS: Module 23 (a
  background built from the coarse field with exact alignment, and a bound of the one-step complement of
  the form volume times `exp(−c β)`: a union bound over the plaquettes, which holds nothing uniformly in
  the volume) and Module 24 (the third hypothesis' bundle from the 13 dynamical conjuncts for EVERY base
  tower of a class and every exponent map, with a tower that carries the factor `β_m` on the stress
  multipliers and subtractions of shorter words shown to be in the class: the form named in the
  hand-off's section 15). Each will be graded at entry.
- **2026-12-07 14:05 EST, ROOT 846 (THE THIRD HYPOTHESIS' BUNDLE REDUCED TO A TOWER OF A CLASS WITH 13 CONJUNCTS); PHASE 3'S
  STEPS 3.2, 3.3, 3.6 AND 3.7 AND THE RAW BOUNDS OF 3.4 ARE DONE FOR THE CLASS; THE CURRENT STEP IS NOT
  CHANGED.** (UNB) is NOT PROVED; (A) is NOT PROVED. IN THE LIBRARY, root 846,
  `FreeBaseTowerClassLayer3BReduction4D` (the session f0b73852's Module 24, importing root 843; Lake's
  clean mark on the first build; probe and axioms at LEAN_RC=0; eleven statements on the standard axioms;
  the root built, 10139 jobs). Its row is in section 4.4 and section 3.III has the reduced form. IT IS THE
  STATEMENT NAMED ON 12:09 EST AS THE ONE THAT WOULD SHORTEN HYPOTHESIS 3: the conjuncts of kinds 1, 2, 5
  and 6 and the raw bounds of kind 3 for EVERY base tower of a class given by three laws, the tower, the
  exponents and the ranks of the non-tag multiplets left free; and a tower with the factor of the
  coupling on the stress multipliers and subtractions of shorter words is proved to be in the class, so
  the two obstructions read at root 843's fixed tower do not stand against it. WHAT HYPOTHESIS 3 IS
  AFTER IT: a tower of the class with the 13 conjuncts of kinds 4, 7, 8, 9, 10 and 11. They are the
  theory's own content (a joint bound on separated annuli, the rotations in the limit, the Ward
  identity of the stress tensor, two floors, the block asked of every limit, the expansion at short
  distance), and the tower is the object that has to be CONSTRUCTED for them: the renormalization of
  the composite fields. No module holds any part of that construction. WHAT THE CLASS STILL FIXES, to
  be read again if a witness is sought: the Kronecker sector package (complete multiplets of
  `4^rank`), the mixing lists of the figure-eight loops and the electric-magnetic heads. THE ENTRY WAS
  MADE BY `unify/agy/integrate.sh` (its first full run): the build, the probe, the axioms and the root
  line were read by it; its second commit ended rc 128 on git's "unable to write new index file" after
  the repository had been updated (the commit `0333bbff8d` was in HEAD with a consistent index, as on
  the same message of root 840); the script now reads HEAD in that case, tested two-sided.
- **2026-12-07 14:33 EST, A READING FOR STEPS 2.2 AND 2.3: THE ONE-STEP STATEMENTS DO NOT COMPOSE BY A UNION BOUND; ONE ROAD
  IS CLOSED IN SECTION 9; THE CURRENT STEP IS NOT CHANGED.** (UNB) is NOT PROVED; (A) is NOT PROVED. ARGUED,
  not compiled; the note is `unify/agy/desk/GOOD_EVENT_COUNT_ALONG_THE_SCHEDULE_2026-12-07.md`. The lines of
  12:3x and 13:1x EST named, as item (iv), "a bound of the complement of the good events that does not
  grow with the volume", and the hand-off's section 17 asked a complement term with the volume of the
  observable's pyramid. BOTH ARE CORRECTED BY A COUNT: along the schedule a box of fixed physical volume
  holds `exp(10.77 β_std)` sites times a constant, and a plaquette with a deficit of at least `δ` has, at
  each link, a conditional probability of at least `c exp(−6(1+η) δ β_std)` given all other links; so a
  good event that asks a fixed smallness of every plaquette of a region of fixed physical size has a
  probability that tends to ZERO, for every threshold below 1 and the more so for the chain's
  thresholds. The session f0b73852's Module 23 (in its compile) bounds the complement of the one-step
  good event by the lattice's volume times `exp(−c_lf β₀)` with `c_lf` of the order `10⁻⁸⁷`: above 1 on
  every box of the schedule. WHAT ROOTS 841, 842, 844, 845 ARE, AFTER THIS READING: true statements with
  no premise about a box in which every plaquette is small, which is typical only on boxes whose
  physical size tends to zero. WHAT STEP 2.2 ASKS IN ITS PLACE (item (iv) restated): the large-field
  cells summed, not excluded: a small activity per large-field cell at each scale, a polymer expansion
  over the sets of large-field cells (the library's `KoteckyPreissSymanzikDress4D` has a convergence
  criterion), and the chain's convexity and chart statements for the conditional law of the fine field
  on a REGION of small-field cells given the field on its boundary, the boundary data arbitrary where
  it touches large-field cells. No module holds the last statement; it is the next one named to that
  session (the hand-off's section 19). Items (iii-a) and (iii-b) stand as written.
- **2026-12-07 14:42 EST, ROOT 847 (A BACKGROUND BUILT FROM THE COARSE FIELD; THE ONE-STEP COMPLEMENT BY A UNION BOUND); THE
  CURRENT STEP IS NOT CHANGED.** (UNB) is NOT PROVED; (A) is NOT PROVED. IN THE LIBRARY, root 847,
  `CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D` (the session f0b73852's Module 23, importing
  root 845; Lake's clean mark on the first build; probe and axioms at LEAN_RC=0; sixteen statements on the
  standard axioms; the root built, 10140 jobs; entered by `unify/agy/integrate.sh`, which ran whole).
  Its row is in section 4.3. WHAT IT ADDS THAT STAYS: the background built from the coarse field, exactly
  aligned for every coarse field, and the cover of the small-plaquette aligned pairs by its chart
  events; with them root 844's two hypotheses on the pair (background, coarse field) become one
  hypothesis on the coarse field (its plaquettes small). WHAT IT ADDS THAT DOES NOT REACH THE SCHEDULE:
  the bound of the complement, a union bound that carries the lattice's volume (the road closed in
  section 9 on this date; the module's header names the pyramid's volume as the remedy, which the
  grade section corrects). STAKED BY THAT SESSION AT 14:35 EST, after the hand-off's sections 17 and 19:
  Module 25, the convexity and the chart identity for the conditional law on a REGION of blocks given
  the field outside, and a bridge to root 566's model of the tower. It will be read at entry for: the
  boundary data it allows (arbitrary where the boundary touches large-field cells, or small-field
  only); the constants; and whether the region's law is a conditional law of `ymExpect4D` or of the
  one-step tower.
- **2026-12-08 23:55 EST, THE ORDER OF THE STEPS IS READ FROM THE PLAN OF THE SEVEN STATEMENTS.** By the
  operator's orders of 2026-12-07 16:05 EST (hoffB first by direct proof, then (UNB), then the rest) and of
  2026-12-08 (a plan that carries every remaining statement to a kernel theorem, with a switch at every
  task), the order of work is section 0 of
  `DOCS/III-CLAY-COMPLETE-YANG-MILLS-THE-PLAN-OF-THE-SEVEN-STATEMENTS-4D-PREREGISTRATION.md`. WHAT IS NEW
  SINCE THE LINES ABOVE: the finish line is root 961's theorem with seven named hypotheses S1 to S7 along
  the schedules that are read (roots 957 to 965; the proof line's sections 16.47 to 16.49); six of the
  seven are consumers of ONE tool, the rung theorem in four parts, and S2 is its own line. Phase 1 of this
  page is that page's Phase X (the step 1.1.C2.f is the instrument of its Task X2; the one-sided rates of
  step 1.0 are its Task X3); Phases 2 and 3 are its Phases A to D. Sections 8 and 9 of this page stand.
