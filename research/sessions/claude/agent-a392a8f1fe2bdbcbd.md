# Archived public research responses

Status: historical session record. Statements, proposed proofs, numerical prices and claims of successful checks are preserved as the session reported them. Inclusion does not certify them. Later corrections and the current PROGRESS.md take precedence. Only public assistant text was extracted; tool traffic, private reasoning, credentials and unrelated replies are excluded. Local source links are normalized where possible. Original message digests are recorded before link normalization.

Provider: claude  
Session: `agent-a392a8f1fe2bdbcbd`  
Public research responses: 1  
First retained response: 2026-11-21T21:37:21.936Z  
Last retained response: 2026-11-21T21:37:21.936Z

---

## Response 1 · 2026-11-21T21:37:21.936Z

Original response SHA-256: `a3657861b47cb0e8d0d3ac5b6f83acb2f55dcecdd7d3c41e2124ca96fdc7eb1b`

Persona read: `name: egm-implementation-readiness` (Mode: REVIEW followed). Standard read: `# Implementation Readiness Standard`. The target was read once, lines 1-105 only; it was never searched, and the DOCS folder was never searched.

Conventions:
- Bare file names resolve to the absolute paths under "Files cited" at the end.
- "As-built M2" is the `DressedBlockedTheory4D.lean` now on disk, used only as evidence of what the page's text leaves undetermined.
- "My arithmetic" marks hand computation; nothing was compiled or run.

FINDINGS

1.
- Severity: Blocker
- Affected lines: 53-64, 74, 93-98 (and the "complete, zero-assumed-hypothesis" claim at 15-18)
- Description: Row M4 stakes that `K_cross` exact blocking steps carry every member of `UVTargetDressedBall` (weak coupling) into `DressedSchurColdClass G d 2 512` (strong coupling), and the page gives no argument for that step. `β_strong(G, L)`, `β_target(G, L)`, `K_cross`, `M0_cross` and `UVTargetDressedBall` are never defined. The three lemmas that would carry the step (`uvTargetBall_heatKernel_regular`, `simplyConnected_no_center_twist_well`, `nonAbelian_rootSU2_turan_contraction`) are names without statements. The whole on-page argument is the one sentence at 56-64.
- Rationale:
  - What must be crossed: class membership needs `18|β| ≤ 1/2`, so `|β| ≤ 1/36`, and for every side `L ≥ 512` an identity between the theory's defect and a dressed strong-coupling defect with non-local remainder at most `1/640` (DressedDobrushinColdBase4D.lean:3926-3939). The ball is where the tube trajectory lands (line 73), so above the tube floor (as built, at least 4: DressedBlockedTheory4D.lean:1645-1650). No step theorem on the page or in a cited module covers the couplings in between.
  - The cited ingredients are not that theorem:
    - TR3 is a sign statement about three one-plaquette Weyl moments of SU(2), and of SO(3) with an adjoint weight (TwoScaleCrossoverTraceRung4D.lean:820-837, 877-888).
    - The KE1 module names the bound that would give (UNB) as its open input (KillingCurvatureAndHalfTimeEntropy4D.lean:50-55).
    - HK1 to HK3 are a self-convolved one-plaquette potential, uniqueness of its zero when the representation is injective, and preservation of integrals under the kernel (SimplyConnectedHeatKernelBridge4D.lean:27-62, 690-711).
    - The cold-base module says its results hold "for every compact topological group `G` (including `U(1)`)" and are not (UNB) (DressedDobrushinColdBase4D.lean:49-54).
    - GradedBridgeReduction4D.lean:43-44: "It proves no `StapledStepBound` for any coupling: that is the plan's step 3 and the whole of the open content."
  - None of the six classical inputs at lines 11-15 is a statement about this step.
  - The earlier page records the statement as open: "This seat knows no proof of it in the literature and none in the tree" (Gate-0 page line 163); "No statement of the library joins it to a larger coupling" than `241/2000` (line 128).
  - Recommendation: M4 cannot be written from this page without inventing its central argument. Either add it (definitions of the ball and `K_cross`, exact statements of the three lemmas, what is proved per step between the tube floor and `1/36`), or restate M4 and M5 as conditional on a named hypothesis.

2.
- Severity: Blocker
- Affected lines: 28-33, 37-45, 72-74, 81-86
- Description: The page follows a blocked theory by parameters (`β_orth`, `c_rect`, `Φ_loc'`, a polymer activity) and stakes "closure inside `DressedUVTube`" and "all 5 tube step bounds". It never states the relation between those parameters and the blocked weight itself. Without it the M2 guarantee is not a statement about the measure, and M3 and M4 inherit the gap.
- Rationale:
  - `DressedUVTube` is a predicate on two reals and one activity function (KoteckyPreissSymanzikDress4D.lean:629-634).
  - In `dressedUVTube_lattice_reblock_step` the five binders constrain free variables `β'`, `δ_rect`, `Φ_new` (SymanzikPolymerLatticeReblock4D.lean:835-846). That module says deriving them "from the 4D Haar integral" is the Stage 2 work (41-47). "Proved from scratch" (line 45) is undefined until the page says what those three objects are.
  - A scratch record of the same date already says so: the plan's step "concludes a dressed representation of the blocked theory", and "the plan does not define its `DressedTubeRepresentation`" (m2_4_sharpness_cap.lean:29-31, 47-51). `sharpness_law` takes that representation as hypotheses `hrep₀`, `hrep₁` (DressedBlockedTheory4D.lean:335-341).
  - As-built M2 meets every item of row M2 with labels alone:
    - `DressedUVTheory` has no field tying its labels to `sideTheory` (1717-1736).
    - `blockTheory` sets `β_orth'` and `c_rect'` by formula (1810-1811).
    - The new activity comes from a term that is nonzero only on the one-site polymer at the origin (1684-1691, 1814-1817).
    - The drift conclusion of `blockTheory_step_dressedTube` is closed by unfolding that definition (1983-1987).
    - Defect conservation is the normalisation of the kernel (1836-1846; GradedBridgeReduction4D.lean:265-279).
  - Consequence: if the ball is defined through such labels, membership says nothing about the weights, and `ColdAt` over it is either false or a restatement of the coldness of the Wilson boxes.
  - The earlier page placed the open content in the comparison of the blocked weight with a weight at the coarse coupling (Gate-0 page line 75). Lines 28-33 remove that comparison from the step without saying where it is made.
  - Recommendation: add the representation statement to row M2 in exact Lean form, and a probe that a label-only implementation cannot pass.

3.
- Severity: Blocker
- Affected lines: 16-18, 59-60, 74-75, 95, 100-101
- Description: The page equates "simply connected" with `hsc : L.quotientDatum.pi1Order = 1`, makes it the only hypothesis of M5, and says it is what excludes SO(3). In the library `pi1Order` is a free numeric field, the facts the page pairs with `hsc` do not need it, and the page does not say where `hsc` is consumed.
- Rationale:
  - `CentralQuotientDatum` is plain data (AllCompactSimpleLieGroups.lean:119-124). The only field of `IsCompactConnectedSimpleLieGroup` that mentions it is `hCenter_card` (ClayYangMillsDefs.lean:71-84).
  - The library itself builds data with `pi1Order := 1` and a root type chosen by arithmetic on the centre's order (PathHomotopyUniversalCover4D.lean:3160-3172, used at 3227).
  - SO(3) has a centre of cardinality 1 (CompactSimpleGaugeData4D.lean:2552-2553). Its record (4106-4125) with `quotientDatum` replaced by `canonicalSimplyConnectedDatum 1 _` keeps `hCenter_card` and has `pi1Order = 1` (PathHomotopyUniversalCover4D.lean:3174-3180). This is read from the definitions, not compiled. So M5 as staked quantifies over an SO(3) term, the Foil F4 that lines 60 and 95 say must be excluded.
  - The unique maximum follows from faithfulness alone (EventuallyUnboundedColdSimplyConnected4D.lean:267-287; SimplyConnectedHeatKernelBridge4D.lean:1019-1023). `0 < killingRatio L` holds for every `L` (SimpleLieKillingCasimir4D.lean:1085-1086).
  - `[SimplyConnectedSpace G]` supplies only the loop-contraction conjunct (SimplyConnectedHeatKernelBridge4D.lean:1015-1016). A search of the library shows it only as an instance hypothesis and as the instance on `UnivCover L` (PathHomotopyUniversalCover4D.lean:1298); nothing derives it from `pi1Order = 1`.
  - Existing convention echoes `hsc` into the conclusion without using it (GroundedYangMillsSimplyConnected4D.lean:1120, 1171, 1188; UVPropagatorAndAnisotropySymanzik4D.lean:873-914, whose comment says the forged probe "refuses when `hsc` is omitted"). "Forged1: omit `hsc`" (95, 101) passes for a decorative binder.
  - Line 59 pairs `hsc` with `[SimplyConnectedSpace G]`, a Prop-valued class. Whether M5 carries it is not said, and `explicit_prop = 1` (line 100) would not count it.
  - Recommendation: state which hypothesis the proof consumes and at which lemma, and add a positive probe of use.

4.
- Severity: Major
- Affected lines: 63-64, 84-85, 96 (and 38-45 for marking)
- Description: Declarations are cited that do not exist, and section 1 does not mark which cited names are baseline and which are staked.
- Rationale:
  - `DressedDobrushinColdBase4D.dressedSwapDefect4D_le_inv80`: no such name in the library or either scratch folder. Nearest are `abs_dressedSwapDefect4D_local_le_inv160` (3505), `dressedSwapDefect4D_cold_of_schur` (3711-3733) and `coldAt_dressedSchurColdClass` (3961-3966), all with strong-coupling and wrap hypotheses the page never mentions.
  - `CompactSimpleGaugeDatum` (line 96): zero occurrences in the library.
  - `β_uv_floor`, `Δβ_1loop` (84-85): not defined on the page; as built the objects are `betaUVFloor`, `oneLoopBetaShift2`.
  - `sharpness_law`, `nonTreeFlatHessian4D`, `nonTreeBlockDist`, `blockTheory_step_dressedTube` are cited in section 1 as facts but are M2's own deliverables.
  - Recommendation: correct the names and tag each citation "baseline" or "staked".

5.
- Severity: Major
- Affected lines: 33-36, 39-41
- Description: The estimate "`L_j^4 e^{-κ L_j / 2} ≪ 1/640` for `L_j ≥ 512`" uses an undefined `κ`, attributes to `doubled_cover_log_det_diff_le` something it does not state, and does not hold with the constants the page itself supplies.
- Rationale:
  - The cited theorem is linear algebra on nearest-neighbour cyclic block matrices with bound `2 * card γ * q ^ L_c / (1 - q)` (SmallFieldBrascampLiebFibre4D.lean:686-711). Its module says "no lattice object occurs", and that the decomposition which would connect it to a partition function is a hypothesis "proved nowhere" (30, 39-52, 969-982).
  - The inequality at `L_j = 512` needs `κ ≥ 2 ln(640 · 512^4) / 512 ≈ 0.123` (my arithmetic).
  - The only decay rate lines 39-41 give is Combes–Thomas from coercivity 2 and row sum `96 + 400|a_blk|`: at most `ln(1 + 1/96) ≈ 0.0104` (formula at DressedBlockedTheory4D.lean:415; my arithmetic).
  - "λ_min = 2" is proved only on the constrained fibre `InCovariantWalshFiber` (CovariantStapledHessianWeld4D.lean:1412-1430, 1488-1500). The library's constant for the non-tree form is `min (1/46208) (a/32)` (OneLoopBackgroundDetShift4D.lean:991-992). As-built M2 uses half of it (1504-1506), a rate near `5.5e-9` at `a_blk = 1` (my arithmetic). The earlier page had flagged the ambiguity of "λ_min = 2" (Gate-0 page line 84).
  - Recommendation: define `κ`, name the theorem that yields it, and state which declaration consumes the wrap bound.

6.
- Severity: Major
- Affected lines: 46-52, 73, 87-92
- Description: The M3 mechanism omits the hypotheses it needs, and the interface from M2 is not staked.
- Rationale:
  - With `δβ = 0` the inequality at 47-48 needs only `β_cross / c₁ > 1` (TwoLoopRescaledSchedule4D.lean:249-252). `exp(121/51)` belongs to a different case (Stage345VerifiedHelpers.lean:15-17). The page does not say which condition `exists_betaCross_for_target` carries.
  - "Within `≤ 1/2` for all `m`" needs a floor on `β_cross` quadratic in the step-remainder constant. The scratch helper has `betaCrossMatchedFloor = max (4c₁) (c₁ (2M / min c₁ 1)²)` with `M = 8c₁ + 16 max C_rem 0 / c₁²` (219-236), a hypothesis of the tracking lemma (591). This is the arithmetic of G1 (Gate-0 page line 71), which line 37 says is eliminated. For SU(2) it is at least `256 c₁ ≈ 47.6` (my arithmetic).
  - "Inverted from any `β_target`" (49-50): the scratch IVT lemma requires `twoLoopTargetCenter G L β_min ≤ β_target` (250-257).
  - Row M2 does not stake the per-step drift bound M3 consumes. As-built M2 has it (1944-1947), but its iterate theorem requires `betaUVFloor + 2k · oneLoopBetaShift2 ≤ β_orth` (2072). The schedule gains one such shift per step plus a logarithm, so that theorem cannot give "for all `m`" at fixed `β_cross`.
  - The only compile record of the telescoping proof is `LEAN_RC=1` with 19 error entries, five of them timeouts at the 200000 heartbeats that line 21 fixes (Stage345VerifiedHelpers.out:1-385, timeouts at 345-365). Lines 50-52 word the result as settled.
  - Recommendation: put the exact hypotheses in row M3 and the drift bound with its constant in row M2.

7.
- Severity: Major
- Affected lines: 56-57, 62-64, 73-75, 88-92, 103
- Description: Types, ownership and build order of shared objects are left to the implementer.
- Rationale:
  - `UVTargetDressedBall` is in M4's declaration list (74) but used in M3's guarantee, a declaration name and probes (73, 88-91). As the rows stand, M3 cannot build before M4.
  - Its type is not given. `ColdAt G` and `DressedSchurColdClass` need a `Set (SideTheory G)` (GradedBridgeReduction4D.lean:334-335; DressedDobrushinColdBase4D.lean:3912-3915), while lines 48-52 describe a ball in a coupling coordinate of a side-indexed record (as built, DressedBlockedTheory4D.lean:1717-1721). The coordinate, the radius in the other parameters and the role of its side argument are unstated, although class membership needs every side `L ≥ 512` (3930).
  - Two different `blockTheory` exist: the library's takes a sharpness (GradedBridgeReduction4D.lean:294-295), and row M2 stakes another. Row M4 does not say which, nor the sharpness during the crossover.
  - `d` in `DressedSchurColdClass G d 2 512` is unbound.
  - `32 ≤ M₀` (73, 90), `M₀ ≥ 4` (75, 103) and side `2^{K_cross} · 512` (55, 74) are not reconciled; no lemma is named that needs 32.
  - Sides are `dyadicConfBase M₀ m` on the page (TwoLoopRescaledSchedule4D.lean:144-145); as-built M2 had to introduce a different recursion (1586-1588).
  - Recommendation: give each shared object one owner module, a Lean signature and an import order.

8.
- Severity: Major
- Affected lines: 3-4, 53-64, 74, 94
- Description: `crossover_foil_gate.c` (among the scratch records of lines 3-4) does not test what item 4 and row M4 claim.
- Rationale:
  - Every quantity for the positive cases is a one-plaquette integral (65-107). The criterion is `0 < u < 1`, a Turán sign for SU(2) only, and `u³ < 1`, which the first implies (232-267). No blocking step and no defect of a non-abelian box is evaluated; the earlier page recorded the same limitation for earlier programs (Gate-0 page lines 120-122).
  - Foils are marked EXCLUDED by constants written into the source or by other formulae:
    - F1: `u1_b0 = 0.0Q` (277) and a free-photon determinant (129-166).
    - F4: `so3_pi1 = 2` (331), a moment that vanishes by symmetry, and `log 8 > 1/80` (345-346).
    - F3: `z2_lie_dim = 0` (321-324).
    - F5: a closed form with the constant 0.10 for a mixed action, plus a variance comparison (359-360, 383).
    - F6: `2^10 / 21 > 40` (390-393).
  - The positive criterion is never evaluated on a foil. `u1_norm_char(2.5)` is computed (282) and unused in `f1_caught` (283). The program cannot report a foil as passing.
  - F2 is excluded by one Migdal–Kadanoff step (289-318), the recursion lines 55-56 forbid.
  - The scan stops at 8.0 for SU(2) and 12.0 for SU(3) (235, 256); `β_target` is undefined (see finding 6). No other group is scanned, though M4 is staked for every group.
  - Foil labels disagree. F6 is a power-law slope in the gate (21-22) and "ultralocal" at line 74. F5 has three meanings: lines 58 and 97; gate 352-360; SimplyConnectedHeatKernelBridge4D.lean:583-602. F2, F3 and F6 are not defined on the page.
  - Recorded output is `FOIL_GATE=PASS` (m4_0_foil_gate.out:11).
  - Recommendation: run one criterion on positives and foils, and define each foil once.

9.
- Severity: Major
- Affected lines: 79-104
- Description: The probe plan cannot detect the failures that matter, and several probes cannot be written from their descriptions.
- Rationale:
  - Forged probes are staked by exit code only; any error satisfies `LEAN_RC=1`. The land record for the earlier module shows the first error is recorded per file (land_check.rec.txt:5-12), so an expected error class and location could be staked.
  - Omission forgeries (83, 90, 95, 101) fail on a missing argument whether or not the hypothesis is used (see finding 3). Line 89 fails on a type mismatch and does not test its parenthetical claim.
  - Not writable as described:
    - Line 96: the identifier does not exist, `0 < killingRatio L` is a theorem, and U(1) is not a term of the structure (Gate-0 page line 63).
    - Line 97: HK3 is integral preservation, not a smoothing hypothesis.
    - Line 84: no declaration is named. The scratch form of "-22" is the numeral identity `(-24 - 4 + 6 : ℝ) = -22`, in a theorem stated for SU(2) only (Stage345VerifiedHelpers.lean:76-84).
  - Line 86 places a non-vanishing claim in a failing file; a necessity witness should be a positive theorem.
  - No probe pins the representation of finding 2, or the non-vacuity of tube and ball.
  - `PlanAuditUNB.lean`, `explicit_prop = 1` and "7-anchor value reachability" (100) are undefined; no file of that name exists in the repository.
  - The six foil witnesses have no stated logical form, and four names are elided (74). The library's five-foil summary is a conjunction of side facts, none about `swapDefect4D` of a foil (TwoScaleCrossoverTraceRung4D.lean:1183-1212).
  - Recommendation: stake each probe as statement plus expected error, and add positive witnesses.

10.
- Severity: Major
- Affected lines: 72-75
- Description: Staked declarations are names plus slogans. The statements are left to the implementer, against the Zero-Decision Rule.
- Rationale:
  - `chartPullback_cancels_haarExpJacobian`: as built it is an identity of logarithms of positive numbers, independent of the lattice (DressedBlockedTheory4D.lean:1568-1581).
  - Form B (75) elides the defect expression and omits `2 * oneLoopBetaSlope4D G L ≤ β_cross` and the lower bound on `δβ`, which every consumer requires (TwoLoopRescaledSchedule4D.lean:492-496; GroundedYangMillsSimplyConnected4D.lean:1032-1037).
  - The `faithful_…` variant names no carrier class.
  - `aBlockUV G L` has no value (as built the constant 1, with a `max … 1`: 1606, 1802). The tube constants are not given (as built 1609-1650), nor the fields of `DressedUVTheory`.
  - Line 18-19 ("neither more nor less than it proves") cannot be audited without statements.
  - Recommendation: give a Lean signature for every staked declaration.

11.
- Severity: Major (current state unverifiable)
- Affected lines: 3-4, 42-45, 72
- Description: The scratch records the page points to do not show its prerequisites green.
- Rationale:
  - `splr_strict rc=1 … errors=9`, with the SPLR probes skipped (land_check.rec.txt:3, 13). The errors sit in the short-polymer routing lemmas (splr_strict.out, at SPLR lines 1168-1477), which lines 44 and 72 rely on as "SPLR4".
  - Stage345VerifiedHelpers.out ends `LEAN_RC=1`, while the source header says "Verified … 0 sorry" (Stage345VerifiedHelpers.lean:1-7).
  - Stage2HessianBandednessHelpers.out has 34 `error:` lines and no `LEAN_RC` line (counted by search, not read in full).
  - The four `m2_*` pieces do show `LEAN_RC=0`.
  - Recommendation: record the compile state of each prerequisite at the baseline commit.

12.
- Severity: Nit
- Affected lines: 5-9, 100
- Description: The file boundary is incomplete.
- Rationale:
  - Probe folders are given without a root (existing probes are under `LEAN/aperanton/Probes/UNB/`).
  - The twenty probe files, the location of `PlanAuditUNB.lean`, and any change to the package root file are not listed.
  - The page does not say that no existing module is modified.

13.
- Severity: Nit
- Affected lines: 20, 38-41, 49
- Description: Wording.
- Rationale:
  - "β-independent" (40) describes a bound proportional to `|β_orth|`; what is independent of β is the rate.
  - `sharpness_law` does not "give" coercivity (38-39); it is a conditional bound that motivates sharpness proportional to β (m2_4a_sharpness_law.lean:17-26).
  - "Zero-override" (20) names two overrides.
  - `exists_betaCross_for_target` (49) is `exists_betaCross_eq_target` in the scratch record (250).

COVERAGE

Checked:
- Every declaration cited in lines 1-105, against the library, by search and by reading statements.
- The definitions of `UnboundedCold` (UnboundedColdCouplings4D.lean:62-63), `EventuallyUnboundedCold` (EventuallyUnboundedColdSimplyConnected4D.lean:124-125) and `twoLoopBetaSchedule`.
- The five binder names of the reblock step, which match the page.
- `pairDefect_blockPair` (GradedBridgeReduction4D.lean:265-267), which matches.
- The ratio 51/121, which matches the library.
- The whole of the earlier page and of `crossover_foil_gate.c`, with its recorded output.
- As-built M2: its header and lines 300-460, 500-530, 600-630, 866-885, 1322-1344, 1486-2127.
- The scratch records cited above.

Not reached:
- The `Probes` folder contents (outside the reading list; existence only).
- `LatticeGaugeModel4D.lean` (`swapDefect4D` seen only through its uses), `RungOrbitUnboundedCold4D.lean`, `UVMultiscalePolymerDescent4D.lean`.
- Proof bodies in general.
- The `.py` and remaining `.sh` scripts, the `m2_1` and `m2_2` scratch sources, `Stage2HessianBandednessHelpers.lean`, the two `ddb_forged*_fixed.out` files.

Unverifiable with the tools available:
- Commits `0457f476ba` and `22b0c9bb04`.
- Every `LEAN_RC` prediction.
- Whether any file compiles now, including the SO(3) term of finding 3.
- Whether the `.exe` was built from the `.c` source.

Files cited (absolute paths)
- c:/Users/Edwin Boston/OneDrive/Desktop/III/DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md
- c:/Users/Edwin Boston/OneDrive/Desktop/III/DOCS/III-GATE0-CROSSOVER-SLAB-DECORRELATION-4D-PREREGISTRATION.md
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/GradedBridgeReduction4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/DressedBlockedTheory4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/DressedDobrushinColdBase4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/SymanzikPolymerLatticeReblock4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/KoteckyPreissSymanzikDress4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/SmallFieldBrascampLiebFibre4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/CovariantStapledHessianWeld4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/OneLoopBackgroundDetShift4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/SimplyConnectedHeatKernelBridge4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/EventuallyUnboundedColdSimplyConnected4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/TwoScaleCrossoverTraceRung4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/KillingCurvatureAndHalfTimeEntropy4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/TwoLoopRescaledSchedule4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/SimpleLieKillingCasimir4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/ClayYangMillsDefs.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/AllCompactSimpleLieGroups.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/PathHomotopyUniversalCover4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/CompactSimpleGaugeData4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/UVPropagatorAndAnisotropySymanzik4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/UnboundedColdCouplings4D.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/STDLIB/build/aperanton/unb_manual/crossover_foil_gate.c
- c:/Users/Edwin Boston/OneDrive/Desktop/III/STDLIB/build/aperanton/unb_manual/logs/m4_0_foil_gate.out
- c:/Users/Edwin Boston/OneDrive/Desktop/III/STDLIB/build/aperanton/unb_manual/m2_4_sharpness_cap.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/STDLIB/build/aperanton/unb_manual/m2_4a_sharpness_law.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/STDLIB/build/aperanton/unb_manual/land/land_check.rec.txt
- c:/Users/Edwin Boston/OneDrive/Desktop/III/STDLIB/build/aperanton/unb_manual/land/splr_strict.out
- c:/Users/Edwin Boston/OneDrive/Desktop/III/STDLIB/build/aperanton/unb_verifier_stage45/Stage345VerifiedHelpers.lean
- c:/Users/Edwin Boston/OneDrive/Desktop/III/STDLIB/build/aperanton/unb_verifier_stage45/Stage345VerifiedHelpers.out
- c:/Users/Edwin Boston/OneDrive/Desktop/III/STDLIB/build/aperanton/unb_verifier_stage45/Stage2HessianBandednessHelpers.out

