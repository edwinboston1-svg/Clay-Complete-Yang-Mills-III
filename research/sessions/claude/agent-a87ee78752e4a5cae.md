# Archived public research responses

Status: historical session record. Statements, proposed proofs, numerical prices and claims of successful checks are preserved as the session reported them. Inclusion does not certify them. Later corrections and the current PROGRESS.md take precedence. Only public assistant text was extracted; tool traffic, private reasoning, credentials and unrelated replies are excluded. Local source links are normalized where possible. Original message digests are recorded before link normalization.

Provider: claude  
Session: `agent-a87ee78752e4a5cae`  
Public research responses: 1  
First retained response: 2026-11-21T22:32:16.371Z  
Last retained response: 2026-11-21T22:32:16.371Z

---

## Response 1 · 2026-11-21T22:32:16.371Z

Original response SHA-256: `7c06447fbd567597a2719947d8e480490179d4dc6a5f5e480f8c69c7c31b4870`

PERSONA: egm-codebase-details, Codebase Details Goldfish (Pedantic Technical Quality Auditor) | STANDARD: none (persona is the standard)
READ: target lines 1-290; round-1 file lines 1-440 (the brief says 425; the file as read has 440); other files opened, with the short names used below: ROOT = c:/Users/Edwin Boston/OneDrive/Desktop/III; T = the target; R1 = ROOT/goldfish_review_round1.md; G0 = ROOT/DOCS/III-GATE0-CROSSOVER-SLAB-DECORRELATION-4D-PREREGISTRATION.md; MAN = ROOT/STDLIB/build/aperanton/unb_manual; CG = MAN/crossover_foil_gate.c; CGO = MAN/logs/m4_0_foil_gate.out; REC = MAN/land/land_check.rec.txt; VER = ROOT/STDLIB/build/aperanton/unb_verifier_stage45 (all `.out` by Grep; `splr_probe.out`, `Stage6HubsDraft.out`, `Stage345VerifiedHelpers_v2.out`, `run_helpers_v3.sh`, `Stage6HubsDraft.lean` read in part); LIB = ROOT/LEAN/aperanton/Aperanton, each `.lean`, read by region: DBT DressedBlockedTheory4D, UVE UVEntranceTwoLoopMatch4D, DDB DressedDobrushinColdBase4D, GBR GradedBridgeReduction4D, KPSD KoteckyPreissSymanzikDress4D, SPLR SymanzikPolymerLatticeReblock4D, SFBL SmallFieldBrascampLiebFibre4D, HK SimplyConnectedHeatKernelBridge4D, PHU PathHomotopyUniversalCover4D, SLKC SimpleLieKillingCasimir4D, SLMR SimpleLieMatrixReduction4D, CSGD CompactSimpleGaugeData4D, ACS AllCompactSimpleLieGroups, LGM LatticeGaugeModel4D, GYM GroundedYangMillsSimplyConnected4D, TLS TwoLoopRescaledSchedule4D, EUC EventuallyUnboundedColdSimplyConnected4D, UCC UnboundedColdCouplings4D, ROUC RungOrbitUnboundedCold4D, CSHW CovariantStapledHessianWeld4D, OLB OneLoopBackgroundDetShift4D, PUDC PerturbativeUVDriftCone4D, QCUV QuotientCoverAndUVEquiv4D; TwoScaleCrossoverTraceRung4D (TR) and KillingCurvatureAndHalfTimeEntropy4D (KE) by header Grep only. Outside the reading list: Glob of ROOT/LEAN/aperanton/Probes/UNB and Read of its `UVEntranceTwoLoopMatch4D/Forged2.lean` and `DressedBlockedTheory4D/Probe.lean`; Glob over ROOT/LEAN for `PlanAuditUNB*`; Grep counts over ROOT/LEAN/aperanton and over ROOT/STDLIB/build/aperanton/**/*.lean (hits in `exothen2/audit`, not opened); Grep counts on ROOT/.git/index; the git status snapshot attached to the session. Line numbers are as read; DBT has moved again since the round-1 synthesis, so names govern. Nothing was compiled or run.

FINDINGS

- ID: codebase_details-2-1
- Title: `H_cross`, at which rows M4 and M5 are now read, has no statement; on the definitions now on disk it is at least Form B and its classes do not constrain the blocked weight
- Severity: Blocker
- Class: (c)
- Target lines: 203-206 (with 144-151, 215-217, 229-235, 288-290)
- Description: Section 5.1 makes M4 and M5 "conditional on one named hypothesis" and lets a module land carrying it, yet gives it no Lean form: no classes, no number of steps, no sharpness sequence, and neither end of the coupling window is pinned. By library statements alone, `ColdAt` of the on-disk `UVTargetDressedBall` yields a cold Wilson box at `β_target` and, with the on-disk M3 theorem, Form B; so `H_cross` carries the whole of (UNB), and 5.1 does not say that M5 also remains subject to 5.2 and 5.3. Tube membership on disk places no bound on the remainder `R_fluct`, so a class map stated on it would not constrain the weight. As a single-reviewer derivation, read and not compiled: the ball then contains Wilson's theory at every bare coupling, `ColdAt` of it contradicts `exists_hot_threshold_of`, and a theorem carrying such an `H_cross` would be vacuous.
- Evidence: (1) No statement: `coldAt_of_classChain` needs `𝒜 : ℕ → Set (SideTheory G)`, `a : ℕ → ℝ` and `J` (GBR:350-353); `H_cross`, `K_cross`, `M0_cross` have 0 occurrences under ROOT/LEAN/aperanton. (2) Window ends: `betaUVFloor = max (max 4 (8 * oneLoopBetaShift2 G L)) (2 * Real.log (cKpUV G L + 1))` with `cPeierlsUV` a `Classical.choose` of an existence theorem (DBT:1678-1711; KPSD:527-539), and the step asks a further `2 * oneLoopBetaShift2` (DBT:2574); the class has the cap `6 d|β| + 18 d|c_rect| ≤ 2` and `exp(6 d|β| + …)` in its row (DDB:3926-3929), so at d = 2, `c_rect = 0`, `Φ = 0` it needs `18x·e^{12x} ≤ 1/2`, x ≤ 0.0215 < 1/36 (reviewer arithmetic); it asks the dressed identity at every side `L_min ≤ L` (DDB:3930-3939) while `DressedUVTheory` carries it at one side (DBT:1960-1969). (3) Statement-only: `bareWilson_mem_uvTargetDressedBall` (UVE:237-244) with `theoryDefect_wilsonTheory` (GBR:328-331); `twoLoopSchedule_lands_in_uvTargetDressedBall` (UVE:1106-1124); compare G0:49, 73. (4) Remainder: fields `R_fluct_h`, `R_fluct_f` with continuity and one vacuum value only (DBT:1955-1959); `InDressedUVTube` has no clause on them (DBT:2036-2049); `blockTheory` sets `R_h' := fun U ↦ Real.log ((ST' L_c).half U / (z_half' * base_h U))` (DBT:2200-2203); all 25 hits of `R_fluct|R_h'|R_f'` in DBT were read and none is a bound; 0 hits in UVE. (5) Derivation inputs: KPSD:179-186, GBR:304-306, 334-335, SLMR:6104-6108; R1:100 states the same consequence conditionally.
- Recommendation: Append the exact Lean statement of `H_cross` (classes, step count, sharpness, both window ends, the side quantifier) and one list of everything M5 is conditional on. Require its classes to meet 5.2 and to come with a positive witness that Wilson's theory at a hot coupling is not a member.

- ID: codebase_details-2-2
- Title: Section 5 drops round 1's record of what landed on disk during the round: the M3 module, a definition of `UVTargetDressedBall`, and the residual form of the M2 tie
- Severity: Major
- Class: (b)
- Target lines: 189-195, 215-217, 260-262, 278-280, 283
- Description: Round 1's "Evidence instant" reports four things: `UVEntranceTwoLoopMatch4D.lean` and its probe folder appeared and were not reviewed; `UVTargetDressedBall` is defined there; the revised `DressedUVTheory` ties its labels to the side theory through a remainder defined as a log residual, with no verdict attached; and the binders of 5.5.9 were re-confirmed in the changed file. Section 5 keeps "The file has changed since" and "listed under `M4` … undefined" and nothing else. The page as amended therefore does not say which rows have files or where the ball is defined, and gives row M3 no crediting condition. As read now all four reports still hold, the requirement of 5.2 ("a bound on its remainder") is not met by the on-disk module, and neither on-disk module mentions `hsc`, `pi1Order`, `SimplyConnectedSpace` or `killingRatio`, which is item G4 in library terms (G0:77).
- Evidence: R1:55, 58-60, 67, 437. Glob over LIB finds DBT and UVE and neither `DressedCrossoverWindowBridge4D.lean` nor `UnconditionalUNBSimplyConnected4D.lean`. UVE:6-7 ("Serves … Row `M3`"); `UVTargetDressedBall` at UVE:159-170, its docstring naming `P-M4`. DBT as read: `hLc : 4 ≤ L_c` 2571, `hβ_step` 2574, `def aBlockUV : ℝ := 1` 1667, `let a := max (aBlockUV * T.β_orth) 1` 2153, `β_orth'` and `c_rect'` by formula 2160-2161. Grep count 0 for `hsc|pi1Order|SimplyConnected|killingRatio` in DBT and in UVE. `hM₀ : 32 ≤ M₀` is consumed only as `hM4 : 4 ≤ M₀ := by omega` (UVE:1111, 1170); the floor is `hβc : betaCrossEntranceFloor G L ≤ β_cross` (UVE:100-106, 1112).
- Recommendation: Append a dated inventory per row (file, tracked or not, last compile record, definitions now fixed). State that M3 is not credited before the ball's membership meets 5.2.

- ID: codebase_details-2-3
- Title: The control of 4.5 cannot be carried out for U(1), and its numerical close is not supported by the gate it cites
- Severity: Major
- Class: (b)
- Target lines: 153-159 (and 147-148)
- Description: "Run the finished proof on the carrier `U(1)` … with `hsc` and the Killing hypothesis struck" is not executable as worded: a commutative group admits no carrier term, and `0 < killingRatio L` is a theorem, as 5.3 itself records. Only the SO(3) half can be run, and the page as amended holds no control for the non-abelian input. The closing sentence rests on three unsupported items: "β = 8" is the hard-coded end of the gate's SU(2) scan while `β_target` is undefined (5.5.4) and the tube floor has no numeral; the F1 number exceeds 12 only through the log-volume term added in the code; and "the same at every side" is not what the gate prints at its two sides. Section 5 accepts the facts that undercut 4.5 and leaves it standing.
- Evidence: LGM:457-466 (`CompactNonAbelianGaugeCarrier.not_mul_comm`, "structurally refuting `ℝ`, `U(1)`, and `ZMod n`"); G0:63; SLKC:1085-1086; T:222-223, 261. CG:235 (scan end `8.0Q`); CG:163-165 (`3.0Q * logq(Vh) - 1.5Q * logq(Vf)` with `Vh = 8 L^4`, `Vf = 16 L^4`); CG:283. CGO:5 prints `A(L=4)=8.51764533, A(L=8)=15.15442766`. Reviewer arithmetic: the added term is 6 ln L + ln 8, that is 10.397 at L = 4 and 14.556 at L = 8, leaving -1.880 and +0.598 for the determinant part; the two printed values differ by 6.64. R1:221 calls the number "a free-photon determinant with a hand-added zero-mode term". No physics is adjudicated here.
- Recommendation: Append a correction of 4.5 that restricts the control to terms of the type (the SO(3) record, its cover term, the chiral Spin(4k) term) and says Foil F1 lies outside the type. Withdraw or re-derive the side-independence sentence against the gate's two printed values.

- ID: codebase_details-2-4
- Title: The second remedy of 5.3 conflicts with the witnesses of 5.3, and the logical form of its controls is given two ways
- Severity: Major
- Class: (b)
- Target lines: 232-235, 275-277
- Description: Section 5.3 accepts "a staked lemma that derives both from `hsc`" as an alternative to an explicit faithful carrier and `[SimplyConnectedSpace G]`. Read as "`L.carrier` is faithful", the lemma is false at the chiral Spin(4k) term, which has `pi1Order = 1` and a carrier the library proves non-injective. Read as "some faithful carrier exists", it does not give the row's conclusion, which is stated on `L.carrier.wilsonPlaq`, and the chiral term would then be accepted, against the control that it "must be refused". Separately, 5.3 defines the two controls as refusals while 5.5.8 orders them "added as positive witnesses", after explaining that a refusal cannot tell why it fails; the positive statements are not given.
- Evidence: `pi1Order` of `.spinDeven` is 1 (CSGD:187-197) and passes to the datum (CSGD:245-248); `spin4kIsCompactConnectedSimpleLieGroup` uses `spin4kHalfSpinPlusCarrier` (CSGD:10226-10234, 7372-7374); `¬ Function.Injective (spin4kHalfSpinPlus k (by omega)).ρ` (CSGD:7021-7022), which is already a positive form of the second control. Cover term: `pi1Order = 1` (PHU:3174-3176, 3227) and carrier `(carrierRangeRep L).ρ (univProj L x)` (PHU:3215-3221). Conclusion on `L.carrier.wilsonPlaq`: T:267, G0:14, GYM:825. T:233 "must be refused" against T:277 "added as positive witnesses".
- Recommendation: Append a section that withdraws the second alternative or states it with its exact conclusion. Give each of the three controls as a named positive Lean statement.

- ID: codebase_details-2-5
- Title: Section 5 counts 17 findings and records 16: the Nit and the foil-label half of the gate finding are neither accepted nor declined
- Severity: Major
- Class: (b)
- Target lines: 192-194, 249, 272-274
- Description: The section says it "records what is accepted" of 17 findings; its 5.1 to 5.4 are the four Blockers and items 1 to 12 of 5.5 the twelve Majors, so the Nit (eleven items) has no disposition. Item 7 of 5.5 says the readers add "two facts" to the gate finding, whose title and body also report that the foil labels are inconsistent and that three foils are undefined on the page. The defects of sections 1 to 3 listed under Evidence, each checked in source here, therefore stand unrecorded. Row M4 still stakes six foil witnesses of which a reader can identify three.
- Evidence: R1:17, 210-224, 289-305. Checked: T:47-48 against TLS:249-252 (`> β_cross` needs only `β_cross / c₁ > 1`; `exp(121/51)` is the threshold for exceeding `β_cross + c₁`; reviewer arithmetic). T:40-41 "β-independent" against the bound `(96 + 400 * |a_blk|) * |β_orth|` (DBT:1452-1463). T:19-21 "zero-override" against a header of two `set_option` lines (DBT:20-21, UVE:15-16). T:75 two forms of Form A against the equivalence at EUC:129-130. T:72, 84 "-22" against `su2_twoloop_swap_log_coeff_alignment`, SU(2) only (UVE:54-60). Foils: F2 and F3 are defined only at CG:14-15; F6 is a power-law slope at CG:21-22, 389-397 and "ultralocal" at T:74; F5 is a mixed-action false vacuum and a variance comparison at CG:352-383 and a "coexistence pocket" at T:58; `foil1_u1_refused` (T:74) cannot instantiate U(1) (LGM:462-466).
- Recommendation: Append the disposition of the Nit item by item, and one line per foil F1 to F6 with the logical form of its witness.

- ID: codebase_details-2-6
- Title: Form B now has two forms, and the one called "in full" is not a Lean term
- Severity: Nit
- Class: (c)
- Target lines: 75, 103, 263-268
- Description: Row M5 writes Form B as `∃ M₀ ≥ 4, …`; 5.5.5 writes it with `[NeZero M₀]`, the two slope conditions and no `4 ≤ M₀`. The page does not say what becomes of `4 ≤ M₀` or of M5 `Forged3`, which removes that conjunct. `∃ M₀ [NeZero M₀] β_cross δβ, …` is not well-formed Lean (an instance binder under `∃`), in a section that asks exact Lean form of others. The other three declarations of row M5 still have no statement.
- Evidence: `canonical_twoLoop_unpacked_continuum_tuple` has binders `{M₀ : ℕ} [NeZero M₀]`, `hβc`, `hδ_lo`, `hδ_zero`, `hcold` (GYM:817-826), which match the four conjuncts quoted. A second consumer shows no `Tendsto δβ` among the binders read (GYM:1028-1037). The on-disk M3 theorem asks `32 ≤ M₀` (UVE:1111).
- Recommendation: Append Form B as one compilable `∃ (M₀ : ℕ) (_ : NeZero M₀) …` term, say whether `4 ≤ M₀` is part of it, and restake `Forged3` accordingly.

- ID: codebase_details-2-7
- Title: Sections 4 and 5 misstate details of the gate and of the cited Lean text (nine items, none changing a conclusion)
- Severity: Nit
- Class: (b)
- Target lines: 116-119, 126-129, 137-142, 167-175, 183, 201-202, 244-245, 251-253, 269-270, 273-274
- Description: (i) 4.2 lists three checks of `[P1a]`; its verdict has a fourth, `su2_b0_shift > 0`, on a literal, and `[P1b]` is not described. With U(1)'s own shift that conjunct fails, so "`[P1]` passes both foils" holds for the contraction conjuncts only. (ii) 4.3 quotes the F1 and F4 verdicts in part. (iii) The reason of 4.3 item 2, "`|χ_j| / d_j < 1` off a null set", fails for one-dimensional characters, U(1) among them; 4.7.1 corrects the sign claim and not the reason, and asserts the Turán conjunct for SO(3)'s own characters, which the gate does not compute. (iv) The header sentence quoted in 4.1 is about "Sections `DDB1`–`DDB5`", not the class, and ends "by themselves". (v) The full-box wrap bound is `2 * (1 / 640)`. (vi) 5.5.6 omits the hypothesis `L_min ≤ L`. (vii) 5.4 says no cited item is about a blocked weight; HK3a is. (viii) The gate's final verdict is conditional. (ix) 5.1 calls cold-class membership G2 and 5.5.1 calls it G3.
- Evidence: (i) CG:247-248, 253-267, 277. (ii) CG:283 (`cas_L8 > 12.0Q`); CG:331, 345-346 (`so3_pi1 != 1`, `so3_turan < 0.0Q`). (iii) On U(1) `|χ| = 1` everywhere; `|u_j| < 1` follows instead from a strictly positive weight and a non-constant `χ_j`; CG:343 forms the mixed determinant only. (iv) DDB:36-37, 49-53; the claim holds directly by the signatures at DDB:3912-3915, 3961-3966. (v) DDB:3934-3935. (vi) DDB:3965. (vii) `integral_stapledPushforwardWeight_eq` (HK:690-711; header HK:58-62), the conservation that 5.2 calls Fubini. (viii) CG:249-251, 285-287 against CG:399-405. (ix) T:201-202 against T:251-253, inherited from R1:84, 142-144.
- Recommendation: Append one correction list in the manner of 4.7.

- ID: codebase_details-2-8
- Title: Qualifiers of round 1 dropped or overtaken in 5.5 (four items)
- Severity: Nit
- Class: (b)
- Target lines: 251-256, 278-286
- Description: (i) 5.5.2 omits round 1's remark that the as-built module avoids the volume-summed norm by pinning. On disk the activities vanish off polymers containing the origin, so the tube's norm runs over origin-pinned polymers; that is an answer the page should name and assess. (ii) 5.5.1 places the floor in "the scratch tracking lemma"; it is now a hypothesis of the library theorem. (iii) 5.5.10 omits that the failing records predate the current files; later records now in the folder also contain errors and none ends `LEAN_RC=0`. (iv) Items 1, 2, 9 and 12 of 5.5 are single-lens findings in round 1; 5.1 to 5.4 say "all three" and 5.5 says nothing.
- Evidence: (i) R1:157; `hW_h_pinned`, `hW_f_pinned`, `hK_h_pinned`, `hK_pinned` (DBT:1934-1940); `pinnedLongPolymerAction4D` sums translates (DBT:1764-1766). (ii) UVE:89-106, 1112; VER/Stage345VerifiedHelpers.lean:229, 591. (iii) R1:262; VER/Stage345VerifiedHelpers_v2.out (3 `error:` lines); VER/Stage2HessianBandednessHelpers_v2.out (5, three at the 200000 heartbeat limit); VER/splr_probe.out:1 (the positive probe); VER/Stage6HubsDraft.out. `LEAN_RC=0` occurs only in the four `m2_*` records of MAN. (iv) R1:137, 149, 242, 278.
- Recommendation: Append the four qualifiers with their dates.

VERIFIED ACCURATE:
1. 4.1/4.7.3: `DressedSchurColdClass` at DDB:3912-3939, row at 3927-3929; `(r₀+1)^4 = 81` at `r₀ = 2`; `|β| ≤ 1/36` follows because `B_Φ ≥ 0` makes the exponential at least 1 (reviewer arithmetic); the cited range still matches.
2. 4.1: "for every compact topological group `G` (including `U(1)`)" is verbatim at DDB:50.
3. 4.1/4.7.2: `unboundedCold_of_linear_slopes` at ROUC:163-167, its `hslope` matching G0:37-41; "with rows `M2` and `M3` it would give `(UNB)`" has the shape of `unboundedCold_of_uvEntrance` (GBR:368-372).
4. 4.2: CG:232-246 has 200 points on [1/60, 8], `u = ch / (2 c0)`, `rho = u * u * u` with the quoted comment (239), Turán at 240 and 242.
5. 4.3: no line of the gate evaluates `[P1]` on a foil (CG:276-350).
6. 4.5/5.5.7: `u1_norm_char(2.5Q)` is computed at CG:282 and used only in the printf at 285-287; `A(L=8) = 15.154 > 12` (CGO:5).
7. Section 5 header: 17 findings, 4/12/1, three reviewers completed, scope lines 1-105 (R1:3-17).
8. 5.1: GBR:43-44 as paraphrased; `hmap` binders at GBR:341, 352, 387; exact conservation at GBR:265-267, 298-301.
9. 5.2: `DressedUVTube` is a `Prop` structure with three fields on `β`, `c_rect`, `K_poly` (KPSD:629-634).
10. 5.2: the five binders bound the free `β'`, `δ_rect`, `Φ_new` (SPLR:830-848).
11. 5.3: `pi1Order : ℕ` is a field of `CentralQuotientDatum` (ACS:119-124).
12. 5.3: `killingRatio_pos : 0 < killingRatio L` for the section variable `L` (SLKC:758-761, 1085-1086).
13. 5.3: `univCoverIsCompactConnectedSimpleLieGroup` for every `L`, with `pi1Order = 1` (PHU:3202-3229, 3174-3176; closed by `rfl` at 4148).
14. 5.3: `wilsonPartition4D (UnivCover L) (s ∘ π) β N = wilsonPartition4D G s β N` (PHU:4383-4396).
15. 5.3, the link the page left un-re-read: the cover's carrier is the pull-back, by PHU:3215-3221, PHU:4036-4037 and QCUV:298-300 (read, not compiled; no single declaration states it).
16. 5.3: `swapDefect4D` is two `wilsonPartition4D` logarithms (LGM:1126-1131).
17. 5.3: the only `SimplyConnectedSpace` instance declaration found by Grep in LIB is `instSimplyConnectedSpaceUnivCover` (PHU:1298); the other declaration-shaped hits are binders (e.g. PHU:4135, GYM:1029).
18. 5.3: the SO(3) record is a term with `pi1Order` 2 (CSGD:189, 4106-4111).
19. 5.4: `doubled_cover_log_det_diff_le` bounds by `2 * card γ * q ^ L_c / (1 - q)` (SFBL:697-711); `ln(640 · 512⁴) / 256 = 0.1227` (reviewer arithmetic).
20. 5.4: the rate is `ctRate c₀ K₀ 2` with `c₀ = (1/2) * nonTreeCoercivityConst a`, `K₀ = 96 + 400 a + c₀` (DBT:417, 1565-1567; OLB:990-992); its supremum is 2.81e-8 at `a = 32/46208`, and 5.45e-9 at `a = 1` (reviewer arithmetic).
21. 5.4: `sharpness_law` takes `hrep₀`, `hrep₁` and concludes an upper bound on `β' * (s 1 - s g)` (DBT:328-347); `λ_min = 2` only under `hfiber : InCovariantWalshFiber …` (CSHW:39, 1531, 1952); TR3 and KE1 by header titles only (TR:56; KE:11, 88).
22. 5.5.2: `polymerBanachNorm` sums over every polymer (PUDC:248-249); the bound `2 * C_kp * exp(-(c_lf * β_min))` has no volume (KPSD:633-634).
23. 5.5.3/5.5.4: `dyadicSide` (DBT:1647-1649) against `dyadicConfBase` (TLS:144-145); two `blockTheory` (GBR:294-295; DBT:2147-2152).
24. 5.5.5/5.5.6: the quoted conjuncts at GYM:820-826; 0 occurrences of `dressedSwapDefect4D_le_inv80`, `CompactSimpleGaugeDatum`, `PlanAuditUNB` under ROOT/LEAN/aperanton beside the control `CompactSimpleGaugeFamily` (80); `coldAt_dressedSchurColdClass` at DDB:3961-3966; `betaUVFloor` at DBT:1706.
25. 5.5.8 to 5.5.10: the on-disk M3 `Forged2.lean` (outside the list) hands `1 ≤ 2` for `32 ≤ M₀`, a binder-type failure; `hLc`, `hβ_step`, and `aBlockUV := 1` under `max` are still present (DBT:2571, 2574, 1667, 2153); REC:3, 13; VER/Stage345VerifiedHelpers.out:385.

NOT VERIFIABLE:
1. The commits `0457f476ba`, `22b0c9bb04`, `ec33e813be`, and every time stamp of sections 4 and 5 (14:48, 15:32, 15:56, 16:54, "16:5x").
2. Whether any file compiles now (DBT, UVE, SPLR, the probes), and every predicted `LEAN_RC`.
3. 4.7.3 and 5.3 "on disk and not in HEAD": git cannot be run. As an observation only, the path of DDB occurs in ROOT/.git/index and is absent from the untracked and modified lists of the attached status snapshot, while PHU and DBT are listed untracked.
4. The derivation of finding 2-1 item (5) and the equality of item 15 above: read from definitions, not compiled.
5. That the gate's F1 quantity is the swap defect of free Maxwell theory (normalisation and sign at CG:126, 165), and that the `.exe` was built from CG.
6. Turán positivity for SO(3) with its own characters over the scan (4.7.1); only two limits were checked by hand (β → 0 gives β²/2; β → ∞ gives `d₁² − d₀ d₂ = 4` times Z²; reviewer arithmetic).
7. 5.5.12 "defined in `CLAUDE.md` and in the library": `CLAUDE.md` is outside the reading list; `explicit_prop` has 0 occurrences under ROOT/LEAN/aperanton and occurs in two audit files under ROOT/STDLIB/build/aperanton/exothen2/audit (not opened).
8. 4.3 item 1 (exactness of Migdal's recursion in two dimensions) and the statement that (UNB) fails for SO(3): literature, not in the reading list.

