# Archived public research responses

Status: historical session record. Statements, proposed proofs, numerical prices and claims of successful checks are preserved as the session reported them. Inclusion does not certify them. Later corrections and the current PROGRESS.md take precedence. Only public assistant text was extracted; tool traffic, private reasoning, credentials and unrelated replies are excluded. Local source links are normalized where possible. Original message digests are recorded before link normalization.

Provider: claude  
Session: `agent-aff8fc73a0dbbdb97`  
Public research responses: 1  
First retained response: 2026-11-21T21:29:09.902Z  
Last retained response: 2026-11-21T21:29:09.902Z

---

## Response 1 · 2026-11-21T21:29:09.902Z

Original response SHA-256: `0d84127a20b65c68446120bf7043d2660ba78be9c9dd93631d2828b0a0a56ba6`

Persona read: `name: egm-design` (C:/Users/Edwin Boston/.claude/plugins/cache/egm/egm/0.1.1/agents/design_critic.md). Standard read: `# Feature Specification Standard` (C:/Users/Edwin Boston/.claude/plugins/cache/egm/egm/0.1.1/resources/document_standards/feature-spec-standard.md).
Target read once with `limit: 105`; nothing at or beyond line 106 was read, and the target was never grepped.

Roots used in cites (all absolute):
- LIB = c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton
- MAN = c:/Users/Edwin Boston/OneDrive/Desktop/III/STDLIB/build/aperanton/unb_manual
- VER = c:/Users/Edwin Boston/OneDrive/Desktop/III/STDLIB/build/aperanton/unb_verifier_stage45
- G0 = c:/Users/Edwin Boston/OneDrive/Desktop/III/DOCS/III-GATE0-CROSSOVER-SLAB-DECORRELATION-4D-PREREGISTRATION.md

Overall: three Blockers. As written, the page does not give what is needed to write M4, and M2/M3 can be satisfied without proving anything about the blocked measure.

**1. The crossover (row M4) has no stated mechanism**
- Severity: Blocker
- Affected lines: 53-64, 74, 93-98
- Description: Row M4 stakes that `K_cross` exact blocking steps carry every theory of `UVTargetDressedBall` into `DressedSchurColdClass G d 2 512`. The page names ingredients but gives no argument and no per-step lemma.
- Rationale:
  - The library's chain theorem needs, for every step, a proof that blocking maps one named class into the next (`hmap`, LIB/GradedBridgeReduction4D.lean:350-353). Row M4 lists no intermediate classes and no declaration described as such a map.
  - The two ends are far apart. The cold class requires `exp(…) * (18|β| + …) ≤ 1/2`, hence |β| ≤ 1/36 (my one-line consequence), plus a sup-norm bound of 1/640 on everything outside a range-2 patch potential (LIB/DressedDobrushinColdBase4D.lean:3926-3939). The M2 step on disk requires `betaUVFloor + 2·oneLoopBetaShift2 ≤ β_orth` with `betaUVFloor ≥ 4` (LIB/DressedBlockedTheory4D.lean:1941, 1645-1658). Nothing staked covers a step between those couplings.
  - The named ingredients are not statements about blocked weights. HK1–HK3 concern a different single-plaquette action, `menottiOnofriLogPlaq` (LIB/SimplyConnectedHeatKernelBridge4D.lean:27-62). TR3 is a Weyl-moment identity for SU(2) only (LIB/TwoScaleCrossoverTraceRung4D.lean:56-70). KE1 is a pointwise force identity (LIB/KillingCurvatureAndHalfTimeEntropy4D.lean:11-25).
  - The library and the earlier page record this step as open: "the whole of the open content" (LIB/GradedBridgeReduction4D.lean:43-44); "No mechanism known to this seat proves it" and "no proof of it in the literature and none in the tree" (G0:49, 163).
  - Recommendation: define the classes of the window and state the one-step class map with its hypotheses, or restate M4 and M5 as conditional on that map.

**2. Tube and ball coordinates are never tied to the blocked weight**
- Severity: Blocker
- Affected lines: 30-33, 42-45, 72-73, 81-92
- Description: The page does not say what relates `β_orth`, `c_rect`, `Φ_loc`, `K_poly` to the weight that blocking actually produces. Without that, "all 5 tube step bounds proved with zero assumed step binders" and M3's entry and landing can be met by arithmetic on labels.
- Rationale:
  - The five binders belong to a theorem about arbitrary reals and an arbitrary `Φ_new` (LIB/SymanzikPolymerLatticeReblock4D.lean:830-848). That file states what Stage 2 owes: the remainder and nucleated weights proved "from the 4D Haar integral" (:41-47). Rows 72-73 do not require it.
  - Lines 1-105 define no dressed representation. A scratch record in the folder named at line 3 says of the operator's plan: "the plan does not define its `DressedTubeRepresentation`" (MAN/m2_4_sharpness_cap.lean:47-51).
  - Corroboration from the M2 file on disk (written after the page; its header says it serves row M2):
    - `DressedUVTheory` has no field relating the labels to `sideTheory` (LIB/DressedBlockedTheory4D.lean:1717-1736).
    - `blockTheory` sets the new `β_orth` and `c_rect` by formula (:1810-1811), and the drift bound closes by `unfold blockTheory; ring` (:1983-1987).
    - The nucleation is nonzero only on the polymer `{0}` (:1683-1691).
    - `DressedUVTube` is three inequalities on numbers (LIB/KoteckyPreissSymanzikDress4D.lean:629-634).
  - Consequence for M4, conditional because `UVTargetDressedBall` is undefined:
    - If membership is bounds on labels, the ball contains Wilson's theory at every bare coupling, and `ColdAt` at a fixed side contradicts `exists_hot_threshold_of` (LIB/SimpleLieMatrixReduction4D.lean:6104-6108).
    - If membership pins the provenance, M4's statement is Form B itself.
  - "Exact defect conservation" is Fubini for a normalised kernel (LIB/GradedBridgeReduction4D.lean:195-214, 265-279). It holds for every group and weight and carries no dynamical information.
  - Recommendation: make the representation statement a required M2 declaration with its own forged control.

**3. `hsc` does not mean simply connected, and the foil-separating facts do not use it**
- Severity: Blocker
- Affected lines: 16-18, 59-62, 74-75, 95-96, 100-101
- Description: M5 quantifies over every `(G, L)` with `L.quotientDatum.pi1Order = 1`. That scope includes a term on which the mechanism's stated premise is false in the library.
- Rationale:
  - `spin4kIsCompactConnectedSimpleLieGroup` has `pi1Order = 1` and the chiral carrier (LIB/CompactSimpleGaugeData4D.lean:10226-10234, 197). That representation is not injective (:7021-7022). The library proves a non-identity element with zero potential for it, "a false vacuum invisible to `S_+`" (LIB/SimplyConnectedHeatKernelBridge4D.lean:546-557). So "unique identity carrier maximum" fails for `L.carrier` there.
  - The carrier structure has no faithfulness field (LIB/LatticeGaugeModel4D.lean:457-460).
  - `pi1Order` is a numeral; its only link to `G` is `Nat.card (center G) = centerOrder` (LIB/ClayYangMillsDefs.lean:71-84; LIB/AllCompactSimpleLieGroups.lean:119-124). By inspection of the field list, not compiled: SO(3) with the datum (`typeG2`, 1, 1) appears to satisfy every field.
  - `0 < killingRatio L` is a theorem for every `L` (LIB/SimpleLieKillingCasimir4D.lean:1085-1086), SO(3) included (LIB/CompactSimpleGaugeData4D.lean:4106). It is not a hypothesis.
  - The unique-maximum lemma uses only `F.faithful` (LIB/EventuallyUnboundedColdSimplyConnected4D.lean:267-287). `[SimplyConnectedSpace G]` is a separate instance binder there (:301-308).
  - G0:64 and G0:77 set the bar: a route that reads the same for SO(3) proves nothing. The M2 step on disk takes no `hsc` (LIB/DressedBlockedTheory4D.lean:1933-1941).
  - Recommendation: state M5 on a faithful carrier with `[SimplyConnectedSpace G]` explicit and counted, and name the lemma where simple connectivity is used.

**4. Gate-0 items G1–G3 are relocated, not eliminated; G4 is not addressed**
- Severity: Major
- Affected lines: 26-52
- Description: Section 1 is headed as eliminating G1–G3. Each reappears elsewhere in the plan.
- Rationale:
  - G3 (G0:75) already cited `pairDefect_blockPair` and predicted the burden becomes comparing the blocked weight with a controlled family. That comparison returns as cold-class membership (finding 1).
  - G1 (G0:71) is a floor from summing step errors. The scratch helper for item 3 carries `betaCrossMatchedFloor = max (4c₁) (c₁·(2M / min c₁ 1)²)` (VER/Stage345VerifiedHelpers.lean:217-236), the same form. The page states no floor. My arithmetic with on-disk constants for SU(2) gives about 8×10⁴.
  - G2 (G0:73), "the seed is an instance of the conclusion", applies equally to `ColdAt` of the ball (finding 2).
  - G4 (G0:77) is not mentioned.

**5. "λ_min = 2" names the wrong operator; the wrap bound at side 512 is unsupported**
- Severity: Major
- Affected lines: 34-41
- Description: The coercivity figure is taken from a fibre-restricted theorem, and `L_j⁴ e^{−κL_j/2} ≪ 1/640 for L_j ≥ 512` uses a κ the page never defines.
- Rationale:
  - Both `λ_min = 2` statements in the cited file hold only on `InCovariantWalshFiber` (LIB/CovariantStapledHessianWeld4D.lean:1484-1500, 1937). For the non-tree Hessian the proved constant is `min (1/46208) (a/32)` (LIB/OneLoopBackgroundDetShift4D.lean:990-992). G0:84 left this question open and recorded 0.074 to 0.100 numerically for the tree-gauge form.
  - `doubled_cover_log_det_diff_le` is linear algebra with the spectral bound `q` as a hypothesis (LIB/SmallFieldBrascampLiebFibre4D.lean:686-711).
  - The inequality at side 512 needs κ ≥ 0.123 (my arithmetic: ln(640·512⁴)/256).
  - If κ is the Combes–Thomas rate `ctRate` (LIB/DressedBlockedTheory4D.lean:415, 1504-1506), it is below 3×10⁻⁸ for every `a_blk`, and the claim fails.
  - If κ is `kappaBanachUV > 13/20` (LIB/KoteckyPreissSymanzikDress4D.lean:582-583), the arithmetic holds, but that is a weight in a polymer norm and the sentence cites the wrong lemma.
  - The cold class needs exactly this 1/640 (finding 1).

**6. The tube's polymer coordinate is volume-summed**
- Severity: Major
- Affected lines: 28-33, 73
- Description: Item 1 rejects comparison with Wilson because of an `O(L_j⁴)` factor, then adopts a tube whose polymer bound has the same scaling problem. Row M3 needs membership at every one of `m` steps.
- Rationale:
  - `DressedUVTube` bounds `polymerBanachNorm`, a sum over all polymers of the lattice, by a volume-free constant (LIB/KoteckyPreissSymanzikDress4D.lean:629-634; LIB/PerturbativeUVDriftCone4D.lean:248-249).
  - The library's own per-site norm exists because the summed norm grows with volume for translation-invariant gases (LIB/SymanzikPolymerLatticeReblock4D.lean:671-676).
  - Illustration for SU(2), my arithmetic: each halving of spacing multiplies volume by 16 = e^2.77, while large-field suppression gains e^(c_lf·Δ₁) = e^0.064 per rung (`cLfUV = 1/2`, LIB/DressedBlockedTheory4D.lean:1633; Δ₁ from MAN/logs/m4_0_foil_gate.out:2).
  - The on-disk code avoids this only through the origin-pinned nucleation of finding 2.
  - Recommendation: state the tube in the per-site norm, or say how the summed bound survives.

**7. M3/M4/M5 interfaces are under-specified**
- Severity: Major
- Affected lines: 46-52, 54-55, 63, 73-75, 88
- Description: An implementer cannot write M3–M5 from the page without inventing the interface objects.
- Rationale:
  - `UVTargetDressedBall` is listed under M4, yet M3's headline theorem and probe need it. Its definition, radius and type are absent; `ColdAt` needs a `Set (SideTheory G)` (LIB/GradedBridgeReduction4D.lean:334-335).
  - `β_strong`, `β_target`, `K_cross`, `M0_cross`, `d`, `c₁`, `F` are undefined. Which module fixes `β_target`, and why M3's reachable centres cover it, is not stated.
  - "Inverted from any `β_target`" holds only above a floor (VER/Stage345VerifiedHelpers.lean:247-257).
  - Row M3 gives only `32 ≤ M₀` and no floor on `β_cross`.
  - Form B on line 75 omits `2c₁ ≤ β_cross` and `−c₁ ≤ δβ m`, which the existing consumer requires (LIB/TwoLoopRescaledSchedule4D.lean:485-496).
  - Corroboration: the on-disk iteration lemma asks `betaUVFloor + 2k·oneLoopBetaShift2 ≤ β_orth` (LIB/DressedBlockedTheory4D.lean:2072), while the schedule gains one shift per rung (LIB/TwoLoopRescaledSchedule4D.lean:249-252). It cannot serve all `m` at fixed `β_cross` (my arithmetic).
  - Two different `blockTheory` exist (LIB/GradedBridgeReduction4D.lean:294; LIB/DressedBlockedTheory4D.lean:1796); line 31 and row M2 do not distinguish them.

**8. Cited declarations that are missing or say something else**
- Severity: Major
- Affected lines: 38-39, 57-62, 64, 74, 96, 100
- Description: Several names the page leans on are not in the library or have a different content.
- Rationale:
  - `DressedDobrushinColdBase4D.dressedSwapDefect4D_le_inv80` (line 64) does not exist. The nearest are `dressedSwapDefect4D_cold_of_schur` (:3711) and `coldAt_dressedSchurColdClass` (:3961), with the hypotheses of finding 1.
  - `CompactSimpleGaugeDatum` (line 96) has zero occurrences in the library folder.
  - `PlanAuditUNB.lean` (line 100) is not on disk; `explicit_prop` and "7-anchor value reachability" are undefined.
  - `sharpness_law` (line 39) is a conditional inequality bounding the coupling a kernel can transmit. It takes a dressed representation as hypotheses and gives no coercivity (MAN/m2_4a_sharpness_law.lean:200-214).
  - "SU(N ≥ 5) Bhanot–Creutz" (line 58): the library's statement is an SU(2) mixed-action lemma (LIB/SimplyConnectedHeatKernelBridge4D.lean:583-602).
  - `foil6_ultralocal_refused` (line 74): F2, F3, F6 are never defined on the page, and the gate's F6 is a power-law slope (MAN/crossover_foil_gate.c:21-22).

**9. The M4.0 gate does not test the mechanism**
- Severity: Major
- Affected lines: 53-64, 74
- Description: Lines 1-105 never name the gate file; your brief says item 4 and row M4 rest on it. It computes single-plaquette integrals and constants.
- Rationale:
  - The positive check passes whenever 0 < u < 1: `rho = u*u*u` adds nothing (MAN/crossover_foil_gate.c:239, 258). Turán is computed for SU(2) only (:240-245).
  - Grids are hard-coded to [1/60, 8.0] and [1/72, 12.0], for SU(2) and SU(3) only (:235, 256).
  - Foil flags are literals or closed forms (:277, 321, 331, 360, 390-393). The positive check is never evaluated on a foil. Verdict strings print unconditionally (:249-251, 285-287).
  - The header's "1-step MK rise" is not computed (:13 against :282).
  - F2 uses a Migdal–Kadanoff step (:295-313), the method line 55 forbids. G0:118 found that method sends U(1) and SO(3) the same way as SU(2).
  - No line reads a partition function of a gauge-theory box or a blocked weight (criterion C3, G0:120). The F1 number is a free-photon determinant with a hand-added zero-mode term (:165).

**10. The forgery design cannot detect findings 1–3**
- Severity: Major
- Affected lines: 79-104
- Description: Every forgery drops a binder or asserts a different statement, so `LEAN_RC=1` follows for type reasons whether or not the mathematics needs it.
- Rationale:
  - Existing records show the pattern: "expected to have type … ≤ 0" (MAN/land/forged_DressedDobrushinColdBase4D_4.out:1-6; VER/ddb_forged2_fixed.out:1-9).
  - M4 `Forged2`: `0 < killingRatio L` is not a hypothesis, and U(1) cannot be a term because a carrier is non-commutative (LIB/LatticeGaugeModel4D.lean:462-466; G0:63). The same limits what `foil1_u1_refused` can state.
  - M3 `Forged1` alters `twoLoopBetaSchedule`, a library definition (LIB/TwoLoopRescaledSchedule4D.lean:249).
  - M5 `Forged3`: under Form B as worded, the `M₀ = 1` statement appears to follow from the true one. This is my derivation: re-index the schedule and use δβ's freedom on finitely many rungs with the clamp `max β 0` (LIB/LatticeGaugeModel4D.lean:1126-1131).
  - Missing controls: M5 instantiated on the Spin(4k) chiral term, and a check that tube membership constrains `sideTheory`.

**11. The named scratch records show failing compiles**
- Severity: Major
- Affected lines: 3-4, 21, 43
- Description: The page carries a date only, so record times cannot be ordered against it. This reports what the two folders hold.
- Rationale:
  - The module line 43 cites has one compile record: `splr_strict rc=1 … errors=9` (MAN/land/land_check.rec.txt:3, 13). M2 imports it (LIB/DressedBlockedTheory4D.lean:18).
  - The helper for item 3 ends `LEAN_RC=1`, with timeouts at the 200000 heartbeats line 21 mandates (VER/Stage345VerifiedHelpers.out:345-369, 385). The file on disk has since changed; no passing record exists.
  - VER/Stage2HessianBandednessHelpers.out is all errors. The re-run outputs that VER/run_splr_and_all_helpers.sh:51, 58, 65 would write are absent.

**12. Standard compliance gaps**
- Severity: Major
- Affected lines: 1-105
- Description: The page does not meet the Alternatives rule or the Risks & Limits section, and a newcomer cannot resolve its terms.
- Rationale:
  - Alternatives: two inline rejections only. Migdal–Kadanoff is rejected by a bare hash (line 56) with no rationale on the page. No alternative is weighed for the crossover; the slope route G0:33-45 calls "the one statement that carries Phase 1" is not discussed.
  - Risks & Limits: none. There is no fallback if M4 fails. Lines 15-16 say in the present tense what "is earned here", and line 22 forbids editing.
  - Goals and non-goals: no statement of what is not claimed (continuum gap, non-simply-connected groups).
  - Undefined: (UNB), swap defect, "cold", Form A/B statements, "W = 0", "Law 51", G1–G3, SPLR3/4, KE1, TR3, HK1–HK3.

**13. Nits**
- Severity: Nit
- Affected lines: 20-21, 38, 40, 48, 72, 75, 84
- Description: Small inaccuracies in wording and naming.
- Rationale:
  - Line 48: positivity of the log term needs only `β_cross/c₁ > 1`, not `exp(121/51)`.
  - Line 40: bounds called "β-independent" are written proportional to `|β_orth|`.
  - Lines 20-21: a "zero-override" header made of two overrides.
  - Line 75: Form A lists two equivalent statements (LIB/EventuallyUnboundedColdSimplyConnected4D.lean:129-130).
  - Lines 72, 84: "−24 − 4 + 6 = −22" names no declaration; in scratch it is arithmetic on literals (VER/Stage345VerifiedHelpers.lean:73-88).
  - Line 72: `chartPullback_cancels_haarExpJacobian` is already in the library as a log identity (LIB/OneLoopBackgroundDetShift4D.lean:1704-1725).
  - Line 38: `aBlockUV G L` against the on-disk constant (LIB/DressedBlockedTheory4D.lean:1606). Row M3's `exists_betaCross_for_target` is `exists_betaCross_eq_target` in scratch.

**Coverage**
- Checked: every declaration name cited in lines 1-105 for existence, and the statements of those the findings rest on, read by region rather than whole files. The earlier page was read whole, as were the gate source and its log.
- Scratch read: both `m2_4*` sources, the rerun scripts, the land record with `splr_strict.out` and forged outputs 1 and 4, and everything in VER except the body of `Stage2HessianBandednessHelpers.lean`.
- Library files outside the fifteen named were read where the cites led (for example `TwoLoopRescaledSchedule4D`, `ClayYangMillsDefs`, `CompactSimpleGaugeData4D`, `SimpleLieKillingCasimir4D`).
- Not opened:
  - `m2_1_cover_rect_pullback.lean`, its `_v2`, and `m2_2_nontree_combes_thomas.lean`.
  - Both `inspect_*.py` scripts.
  - Forged outputs 2 and 3 in MAN/land.
  - The bodies of `RungOrbitUnboundedCold4D`, `UVMultiscalePolymerDescent4D` and `CovariantStapledBlockGauge4D`.
  - `m2_2_beta_uniform_combes_thomas.lean` beyond line 60.
- The Probes tree was checked for existence only: a directory exists for `DressedBlockedTheory4D`, none for the other three modules.
- Unverifiable with the tools available: the hashes `0457f476ba`, `22b0c9bb04`, `ec33e813be`; every predicted `LEAN_RC`; whether any file compiles today; the `.exe`.
- Disclosure: one Grep was issued against c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton.lean, outside the listed folder. It returned nothing and no finding rests on it.

