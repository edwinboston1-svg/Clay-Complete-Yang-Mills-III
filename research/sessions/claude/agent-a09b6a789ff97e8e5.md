# Archived public research responses

Status: historical session record. Statements, proposed proofs, numerical prices and claims of successful checks are preserved as the session reported them. Inclusion does not certify them. Later corrections and the current PROGRESS.md take precedence. Only public assistant text was extracted; tool traffic, private reasoning, credentials and unrelated replies are excluded. Local source links are normalized where possible. Original message digests are recorded before link normalization.

Provider: claude  
Session: `agent-a09b6a789ff97e8e5`  
Public research responses: 1  
First retained response: 2026-11-21T21:31:54.783Z  
Last retained response: 2026-11-21T21:31:54.783Z

---

## Response 1 · 2026-11-21T21:31:54.783Z

Original response SHA-256: `a0d1699fc2a51a3f6a9d2a78c87401dc62efb430cb84b8dd8491b3bbad69ba08`

Persona read: `name: egm-codebase-details` (Mode: REVIEW instructions and audit vectors followed; the persona is the standard).
Target read with `limit: 105` only (lines 1-105); never grepped; line 106 onward not read. Review is complete for the cited items; compile status, hashes and `LEAN_RC` values are unverifiable with Read/Grep/Glob.

## FILES RELIED ON

Absolute paths; short names are used in citations below.

- TARGET: `c:/Users/Edwin Boston/OneDrive/Desktop/III/DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`
- GATE0: `c:/Users/Edwin Boston/OneDrive/Desktop/III/DOCS/III-GATE0-CROSSOVER-SLAB-DECORRELATION-4D-PREREGISTRATION.md`
- Folder `c:/Users/Edwin Boston/OneDrive/Desktop/III/STDLIB/build/aperanton/unb_manual/`:
  - CGATE = `crossover_foil_gate.c`; CGATE.out = `logs/m4_0_foil_gate.out`; `logs/m4_0_quiet.log`
  - M24 = `m2_4_sharpness_cap.lean` (+`.out`); M24a = `m2_4a_sharpness_law.lean` (+`.out`)
  - `m2_1_cover_rect_pullback.out`, `m2_2_beta_uniform_combes_thomas.out`
  - `run_lean.sh`, `land_check.sh`, `land/land_check.rec.txt`, `land/splr_strict.out`
- Folder `c:/Users/Edwin Boston/OneDrive/Desktop/III/STDLIB/build/aperanton/unb_verifier_stage45/`:
  - S345 = `Stage345VerifiedHelpers.lean` (+`.out`); S2H = `Stage2HessianBandednessHelpers.lean` (+`.out`); S6 = `Stage6HubsDraft.lean`
- Folder `c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Aperanton/` (LIB):
  - DBT = `DressedBlockedTheory4D.lean`; GBR = `GradedBridgeReduction4D.lean`; SPLR = `SymanzikPolymerLatticeReblock4D.lean`
  - DDB = `DressedDobrushinColdBase4D.lean`; KPSD = `KoteckyPreissSymanzikDress4D.lean`; SFBL = `SmallFieldBrascampLiebFibre4D.lean`
  - HK = `SimplyConnectedHeatKernelBridge4D.lean`; TR = `TwoScaleCrossoverTraceRung4D.lean`; CSHW = `CovariantStapledHessianWeld4D.lean`
  - CSBG = `CovariantStapledBlockGauge4D.lean`; UVD = `UVMultiscalePolymerDescent4D.lean`; TLS = `TwoLoopRescaledSchedule4D.lean`
  - EUC = `EventuallyUnboundedColdSimplyConnected4D.lean`; UCC = `UnboundedColdCouplings4D.lean`; RO = `RungOrbitUnboundedCold4D.lean`
  - LGM = `LatticeGaugeModel4D.lean`; OLB = `OneLoopBackgroundDetShift4D.lean`; KE = `KillingCurvatureAndHalfTimeEntropy4D.lean`
  - CYD = `ClayYangMillsDefs.lean`; ACS = `AllCompactSimpleLieGroups.lean`; PHU = `PathHomotopyUniversalCover4D.lean`
  - SLMR = `SimpleLieMatrixReduction4D.lean`; SLKC = `SimpleLieKillingCasimir4D.lean`; GYM = `GroundedYangMillsSimplyConnected4D.lean`
  - CSGD = `CompactSimpleGaugeData4D.lean`; TAW = `TraceAmplitudeWeld4D.lean`; UVP = `UVPlanarSquareCumulantDischarge4D.lean`
- Existence only (Glob): `c:/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton/Probes/UNB/`

## VERIFICATION LEDGER

Format: target line(s) | item | presented as | status.

**Header and standing lines (1-22)**

1. L3 | baseline HEAD `0457f476ba` | existing | UNVERIFIABLE.
2. L4 | two scratch folders | existing | FOUND (Glob: 26 and 10 files).
3. L6 | `DressedBlockedTheory4D.lean` | staked ("Pre-Code", L68) | FOUND on disk now (2128 lines; DBT:6-7 says it serves this page's row M2).
4. L6 | `Probes/UNB/DressedBlockedTheory4D/` | staked | FOUND by Glob (Probe + Forged1-4; contents not read).
5. L7-9 | three other modules and probe folders | staked | NOT-FOUND (expected).
6. L11 | `W = 0` convention | existing | FOUND as a convention (SPLR:35-39, DDB:42-47, CSHW:48-52).
7. L14 | `11/3`, `34/3` | existing | FOUND-AND-MATCHES (ACS:106-114).
8. L15 | ratio `51/121` | existing | FOUND-AND-MATCHES as b1/(2 b0^2) (TAW:56-58, TLS:231-233).
9. L16-17 | Form B / Form A theorem names | staked | NOT-FOUND in LIB (expected); Form A statement quoted as objective at GATE0:12-14.
10. L18 | `L.quotientDatum.pi1Order = 1` as "simply connected" | existing field | FOUND-BUT-DIFFERENT (CYD:79, ACS:119-124: a natural-number field; see Finding 3).
11. L19-21 | Law 51 header and line rule | staked rule | on-disk M2: header matches (DBT:20-21); two lines exceed 100 code points (DBT:257, DBT:871); axioms UNVERIFIABLE.

**Section 1 item 1 (28-36)**

12. L28 | Gate-0 `G3` as "O(L^4) projection drift, O(L^4 β^-2) total variation" | existing | FOUND-BUT-DIFFERENT (GATE0:75 speaks of `hbnd`, `C β^{-3/2}`, and a volume-divided local-mean difference).
13. L30 | `stapledBlockKer` | existing | FOUND (CSBG:407-409).
14. L31 | `GradedBridgeReduction4D.blockTheory` | existing | FOUND-AND-MATCHES (GBR:294-295).
15. L32 | `pairDefect_blockPair`, `ε_j = 0` | existing | FOUND-AND-MATCHES (GBR:265-267).
16. L33 | `DressedUVTube` as a class of theories | existing | FOUND-BUT-DIFFERENT (KPSD:629-634: a Prop on real numbers and a polymer activity).
17. L34 | `doubled_cover_log_det_diff_le` | existing | FOUND-BUT-DIFFERENT (SFBL:697-711; Finding 4).
18. L35-36 | `L^4 e^{-κL/2} << 1/640` for `L >= 512` | existing | NOT-FOUND (κ undefined; `1/640` and `512` occur only at DDB:3934, 3944).

**Section 1 item 2 (37-45)**

19. L37 | Gate-0 `G1`, `2.47e7 C_UV^2` | existing | FOUND-AND-MATCHES (GATE0:71).
20. L38 | `aBlockUV G L` | pre-code | FOUND-BUT-DIFFERENT (DBT:1606 `def aBlockUV : ℝ := 1`; used as `max (aBlockUV * T.β_orth) 1`, DBT:1802).
21. L39 | `sharpness_law` | existing (scratch) | FOUND-BUT-DIFFERENT (M24a:17-24, M24a.out `LEAN_RC=0`; DBT:326-345).
22. L39-40 | `CovariantStapledHessianWeld4D` `λ_min = 2` | existing | FOUND-BUT-DIFFERENT (CSHW:1488-1500, only on `InCovariantWalshFiber`, CSHW:1412-1430).
23. L41 | `(96 + 400*|a_blk|)*|β_orth|`, zero outside `nonTreeBlockDist ≤ 1` | pre-code | FOUND-AND-MATCHES on disk (DBT:1337-1344); the pre-code record S2H.out is all errors.
24. L42 | `blockTheory_step_dressedTube` | staked | FOUND-BUT-DIFFERENT (DBT:1933-1949).
25. L43-44 | `dressedUVTube_lattice_reblock_step` and its five binders | existing | FOUND-AND-MATCHES (SPLR:830-848, binders at 840-846).
26. L44-45 | `SPLR4`, `torusSpan4D ≤ 2`, `localPatchAction4D` | existing | FOUND (SPLR:880-931, 1398-1417; general `r₀`, with hypotheses `hNc`, `hloc`, `hshift`).

**Section 1 item 3 (46-52)**

27. L46 | `twoLoopTargetCenter` | staked | NOT-FOUND in LIB; scratch definition S345:240-245.
28. L47 | value of `twoLoopBetaSchedule G L β_cross 0 0` | existing | FOUND-AND-MATCHES (TLS:249-252 at `m = 0`, `δβ = 0`).
29. L48 | threshold `exp(121/51)` | pre-code | found only in the scratch header (S345:15-17); not the sharp threshold (Finding 13).
30. L48, 56-57 | `UVTargetDressedBall` | staked (M4) | NOT-FOUND anywhere in the reading list.
31. L51-52 | "within ≤ 1/2 for all m via 1/√u telescoping" | pre-code | scratch statement S345:586-603; its only compile record ends `LEAN_RC=1` (S345.out:385) and is stale; UNVERIFIABLE.

**Section 1 item 4 (53-64)**

32. L53 | `G2` | existing | FOUND (GATE0:73, held on search GATE0:128).
33. L54-55 | `β_strong`, `β_target`, `K_cross`, `M_0` | staked | NOT-FOUND (no definition on the page or in the reading list).
34. L56 | `22b0c9bb04` | existing | UNVERIFIABLE (the hash is named at CGATE:13, 280 and S345:28, 786).
35. L57 | `HK1`-`HK3` | existing | FOUND-BUT-DIFFERENT (HK:27-62, 200, 284, 370, 474, 522, 583, 690, 786).
36. L58 | "bare single-plaquette SU(N ≥ 5) coexistence pocket" | existing | NOT-FOUND in the named file (HK2d is an SU(2) mixed action, HK:583-602).
37. L59 | `[SimplyConnectedSpace G]` | existing | FOUND only as an instance hypothesis (EUC:301, HK:1001); not derived from `hsc`.
38. L60 | `F.wilsonPlaq g = d ↔ g = 1` | existing | FOUND for `F : FaithfulGaugeCarrier G d` from `F.faithful` (EUC:267-270, 306); for `L.carrier` it needs `hinj` (HK:1003-1006).
39. L61 | `0 < killingRatio L` | existing | FOUND as a theorem for every `L` (SLKC:1085-1086), not a hypothesis.
40. L61 | `KE1`, `linkForceCurl` | existing | FOUND (KE:11-25, 130, 211-213, 324-326); identities.
41. L62 | `TR3` "embedded root-SU(2) Turán" | existing | FOUND-BUT-DIFFERENT (TR:56-70, 827-837, 883-888: SU(2) and SO(3) one-plaquette moments; no "embedded root" statement in LIB).
42. L63 | `DressedSchurColdClass G d 2 512` | existing | FOUND-AND-MATCHES in signature (DDB:3912-3939; cold by DDB:3961-3966).
43. L64 | `DressedDobrushinColdBase4D.dressedSwapDefect4D_le_inv80` | existing | NOT-FOUND (Finding 5).

**Section 2 (70-75)**

44. L72 | eight M2 declarations | staked | all FOUND on disk (DBT:1717, 1739, 1796, 1836, 1332, 1496, 1933, 2065).
45. L72 | `chartPullback_cancels_haarExpJacobian` | staked guarantee | FOUND, already existing (OLB:1710-1725); duplicated at DBT:1568-1581.
46. L72 | `-24 - 4 + 6 = -22` | staked | NOT-FOUND in LIB; only SU(2) scratch arithmetic (S345:73-88).
47. L72 | `PatchLinkIdx 2`; `SPLR3` `2 - √3 < 1/2` | existing | FOUND-AND-MATCHES (DBT:1725; SPLR:582-583, 603-613).
48. L73 | five M3 declarations | staked | NOT-FOUND in LIB; scratch analogues at S345:240, 250, 586 under partly different names.
49. L73 | `dyadicConfBase M₀ m` | existing | FOUND (TLS:144-145). `32 ≤ M₀` | NOT-FOUND as a requirement (DBT:1938, 2069 need 4).
50. L74 | all M4 declarations, `foil1_u1_refused`..`foil6_ultralocal_refused` | staked | NOT-FOUND (LIB and scratch). `ColdAt` FOUND (GBR:334-335, takes `Set (SideTheory G)`).
51. L75 | four M5 declarations | staked | NOT-FOUND in LIB (S6:8 names one as future).
52. L75 | `UnboundedCold`, `EventuallyUnboundedCold`, `swapDefect4D` | existing | FOUND-AND-MATCHES (UCC:62-63; EUC:124-125, 129-130; LGM:1126-1131).
53. L75 | `#print axioms` subset | staked | UNVERIFIABLE.

**Section 3 (79-104)**

54. L79 | "4 × 4" | 16 forgeries listed | MATCHES. All `LEAN_RC` predictions UNVERIFIABLE.
55. L82 | "zero external step hypotheses" | staked | FOUND-BUT-DIFFERENT (DBT:1938-1941).
56. L84 | `-22`, `Δβ_1loop` | staked | NOT-FOUND (on disk the shift is `oneLoopBetaShift2 G L`, OLB:1607-1612).
57. L85 | `β_uv_floor` | staked | FOUND as `betaUVFloor` (DBT:1645-1650).
58. L96 | `CompactSimpleGaugeDatum` | existing | NOT-FOUND in LIB.
59. L100 | `PlanAuditUNB.lean`, `explicit_prop = 1`, "7-anchor" | staked | NOT-FOUND (Glob over III); terms undefined in lines 1-105.

## FINDINGS

**1. The crossover theorem of row M4 has no stated mechanism, and its objects are undefined.**
- Severity: Blocker
- Affected lines: 53-64, 74, 93-98 (and 75, which rests on it)
- Description: `UVTargetDressedBall`, `K_cross`, `M0_cross`, `β_strong`, `β_target` are never defined. The step "K_cross exact steps map the ball into `DressedSchurColdClass G d 2 512`" is asserted with only a list of tags as its argument.
- Rationale:
  - Membership in the cold class is an equation on the number `theoryDefect G T L` with a strong-coupling dressed defect (DDB:3916-3939). Its row condition forces `|β| ≤ 1/36` (my arithmetic from DDB:3927-3929), while the tube floor is `≥ 4` (DBT:1650-1658).
  - Blocking preserves the defect exactly (GBR:298-301, 310-312). So "the blocked theory lies in the cold class" restates "the fine box's defect equals a cold dressed defect". That is Gate-0 `G2` (GATE0:73), not an answer to it.
  - The library's chain theorems take this map as hypothesis `hmap` (GBR:340-342, 385-389). GBR:43-44 calls the step bound "the whole of the open content".
  - The cited tags do not supply a step: `HK1`-`HK3`, `KE1`, `TR3` are one-plaquette or exact-integral identities (ledger rows 35, 40, 41). `TR4a`-`TR4d` take the rung as hypothesis (TR:1017, 1061, 1105, 1126).
  - The page gives no rule for a step below the tube floor; the on-disk step requires `betaUVFloor + 2Δ ≤ β_orth` (DBT:1941).
  - Recommendation: define the ball and `K_cross`, state the per-step lemma for the crossover with its hypotheses, and say which existing theorem discharges each.

**2. Rows M2 and M3 never tie the tube parameters to the blocked measure.**
- Severity: Blocker
- Affected lines: 28-33, 37-45, 51, 72-73, 81-86
- Description: The page says the module "tracks the exact pushforward while maintaining closure inside `DressedUVTube`" and proves five bounds "from scratch". It states no relation between `(β_orth, c_rect, Φ_loc, K_poly)` and the pushforward weight. The "exact m-step running coupling" (line 51) is not an object defined anywhere.
- Rationale:
  - `DressedUVTube` is three inequalities on numbers (KPSD:629-634).
  - SPLR:41-47 says Stage 2 must prove `|δ_rect| ≤ C_rect/β` and the `Φ_new` Peierls bound "from the 4D Haar integral".
  - In the statements read, the dressed form of a blocked weight is always a hypothesis: `hrep₀`, `hrep₁` in `sharpness_law` (DBT:335-341; M24a:17-21); the two decompositions in SFBL:39-52 ("NOT proved here or anywhere in the library"); `hstep` in UVD:856-860 and S345:594-598.
  - Corroboration from the module written after the page: the coupling fields are free fields (DBT:1717-1736); `blockTheory` assigns them by formula (DBT:1802-1817); the five bounds are then arithmetic on that formula (DBT:1983-2000).
  - So the staked guarantee can be met with no content about the measure, and M4 inherits either a false statement or the whole problem.
  - Recommendation: stake the representation invariant explicitly as a field or theorem of M2.

**3. `hsc : L.quotientDatum.pi1Order = 1` does not separate the SO(3) foil from the positive class.**
- Severity: Blocker
- Affected lines: 16-18, 59-60, 74-75, 95, 100-101
- Description: The page equates `pi1Order = 1` with simple connectivity plus a unique carrier maximum, and says this excludes Foil F4. In the library it supplies neither.
- Rationale:
  - `pi1Order` is a natural-number field constrained only by `hquot` and the centre count (ACS:119-124; CYD:71-84). The carrier has no faithfulness field (LGM:457-460).
  - The theorems carrying the two properties take `[SimplyConnectedSpace G]` and a faithful carrier or `hinj` as separate inputs (EUC:297-307; HK:997-1008). HK:982 itself says "excluding SO(3) even under forged metadata".
  - The library holds, for every `(G, L)`, a term `univCoverIsCompactConnectedSimpleLieGroup L` with `pi1Order = 1` whose carrier is `L`'s pulled back along the cover (PHU:3209-3229, 3174-3176).
  - It also proves the partition functions agree: `wilsonPartition4D (UnivCover L) (s ∘ π) β N = wilsonPartition4D G s β N` (PHU:4383-4396, with PHU:4036-4037 and SLMR:249-250). `swapDefect4D` is built from these alone (LGM:1126-1131).
  - Hence row M5, instantiated at that term, is a statement about the lattice theory of every `(G, L)`, including `so3IsCompactConnectedSimpleLieGroup` (CSGD:4106-4111). This is my reading of the statements; I found no single theorem stating the corollary and nothing was compiled.
  - Either F4 is not a foil of the staked statement or the statement is too strong. The page cannot hold both.
  - Recommendation: state M5 with `[SimplyConnectedSpace G]` and a faithful carrier, or derive both from `hsc` in a staked lemma.

**4. Three sentences describe existing declarations as saying things they do not say.**
- Severity: Blocker (persona rule: contradicts the code)
- Affected lines: 33-36, 38-41, 56-62
- Description and rationale:
  - Lines 33-36: `doubled_cover_log_det_diff_le` bounds a log-determinant difference of a cyclic nearest-neighbour block matrix by `2 * card γ * q ^ L_c / (1 - q)`, under spectral hypotheses (SFBL:697-711). It has no `L^4`, no κ, no `1/640`. The `L^4 exp(-κ L)` terms live in SFBL4 as hypotheses, and "no `κ` is exhibited" (SFBL:39-47).
  - κ is undefined on the page. For the stated inequality at `L = 512` one needs κ ≥ about 0.123 (my arithmetic). The only decay rate proved for the non-tree Hessian is `ctRate` (DBT:415, 1504-1506), at most about 3e-8 (my arithmetic from OLB:991-992).
  - Lines 38-41: `sharpness_law` is an upper bound on `β' * (s 1 - s g)` under a hypothesised representation (DBT:326-345). It gives no coercivity and no row bound. `λ_min = 2` holds only on `InCovariantWalshFiber` (CSHW:1488-1500). The Hessian the sentence names has modulus `min (1/46208) (a/32)` times `β_orth` (DBT:610-617; OLB:991-992). GATE0:84 had already asked which operator `λ_min = 2` names.
  - Lines 56-62: see ledger rows 35, 36, 40, 41.
  - Recommendation: quote each statement with its hypotheses, define κ, and give the number it must exceed.

**5. A declaration cited as existing does not exist.**
- Severity: Major
- Affected lines: 64
- Description: `DressedDobrushinColdBase4D.dressedSwapDefect4D_le_inv80` has no match in LIB or in either scratch folder.
- Rationale: The nearest real names are `dressedSwapDefect4D_cold_of_tilt` (DDB:3626), `dressedSwapDefect4D_cold_of_schur` (DDB:3711), `coldAt_dressedSchurColdClass` (DDB:3961) and `abs_dressedSwapDefect4D_local_le_inv160` (DDB:3505). Each carries hypotheses the page omits (`2 ≤ r₀`, `128 * r₀ ^ 2 ≤ L`, row bounds, wrap bounds). Replace the name and list the hypotheses.

**6. Row M3 omits hypotheses its own scratch lemmas need, and uses an object declared later.**
- Severity: Major
- Affected lines: 46-52, 73, 87-92
- Description: No lower bound on `β_cross` is staked, `UVTargetDressedBall` is used before row M4 declares it, and `32 ≤ M₀` is unexplained.
- Rationale:
  - Tube entry needs `β_min ≤ β` (KPSD:631). The tracking lemma needs `betaCrossMatchedFloor G L C_rem ≤ β_cross` (S345:229-236, 591), a quadratic floor of the same kind as Gate-0 `G1` (GATE0:71).
  - The on-disk iteration needs `betaUVFloor + 2k·Δ₁ ≤ β_orth` (DBT:2072). The schedule grows by `k·Δ₁ + O(log k)` (TLS:249-252; DBT:1954). So that theorem cannot give "for all m"; M3 must redo the induction on the single step.
  - M2 iterates over `dyadicSide` (DBT:1586-1588); M3 is staked on `dyadicConfBase` (TLS:144-145). The index transport is not mentioned.
  - The floor on disk is 4, not 32 (DBT:1938, 2069).

**7. The foil labels do not match the numerical gate, and the gate does not test the crossover.**
- Severity: Major
- Affected lines: 53-64, 74, 94-98
- Description: The page's foil labels disagree with the gate and with the library's existing foil labels. The gate's checks are mostly constants, and none reads a blocking step.
- Rationale:
  - The page's sixth foil is "ultralocal". The gate's F6 is a power-law slope (CGATE:21-22, 389-397). The library's existing "Foil F6" is Wick/GFF (UVP:1836-1839). F2, F3, F6 are undefined in lines 1-105.
  - The page's F5 is a bare-Wilson SU(N ≥ 5) pocket. The gate's F5 test is a hard-coded mixed action at ratio 0.10 (CGATE:359-360); at ratio 0 the same expression is positive (my arithmetic). The doc comment says 0.45, the code 0.50 (CGATE:170, 365).
  - Hard-coded: `u1_b0` (277), `so3_pi1` (331), `z2_lie_dim` (321), F6 (390-393).
  - Promised in the header but not computed: `1 - eta_min` and the `[beta_dob, beta_target]` interval (CGATE:7 against 235, 256); the SU(3) Turán check; the U(1) MK rise (CGATE:13 against 282).
  - The positive test `0 < u < 1`, `u^3 < 1` (CGATE:239-241) cannot fail and would pass U(1) (CGATE.out:5 prints `u1(2.5)=0.76499675`).
  - F2 is excluded by an MK step (CGATE:295), the method line 55-56 forbids.
  - No line reads a box partition function, `K_cross`, `β_strong` or `β_target`. CGATE.out:1-11 agrees with the source; the `.exe` is unverifiable.

**8. Several forgery predictions cannot discriminate, and some have no referent.**
- Severity: Major
- Affected lines: 83-85, 90, 95-97, 100-101
- Description: "Drop a hypothesis" forgeries fail on arity whether or not the hypothesis is used; other forgeries name things that do not exist.
- Rationale:
  - Arity-only forgeries: M2-F1, M2-F3, M3-F2, M4-F1, M4-F2, M4-F3, M5-F1. By Finding 3 this matters most for `hsc`.
  - M4-F2 drops `0 < killingRatio L`, which is a theorem for every `L` (SLKC:1085-1086), via `CompactSimpleGaugeDatum`, which does not exist. U(1) has no `L` at all (LGM:462-466; GATE0:63).
  - M2-F2 replaces `-22`, which appears nowhere in DBT.
  - M4-F3 calls `HK3` "smoothing"; it is integral preservation (HK:690-711).
  - `explicit_prop = 1` and "7-anchor value reachability" are undefined.

**9. The module written against row M2 departs from the row.**
- Severity: Major
- Affected lines: 38, 42-45, 72, 82-85
- Description: The on-disk step theorem has binders the row says it will not have, and the sharpness is not the staked one.
- Rationale:
  - "Zero assumed step binders" against `hLc : 4 ≤ L_c` and `hβ_step : betaUVFloor G L + 2 * oneLoopBetaShift2 G L ≤ T.β_orth` (DBT:1938-1941). DBT's own docstring repeats the claim (DBT:1929-1932).
  - `a = aBlockUV G L · β_orth` against `max (aBlockUV * T.β_orth) 1` with `aBlockUV := 1` (DBT:1606, 1802).
  - Tube membership is `InDressedUVTube G L T` (DBT:1748-1757), not `T ∈ DressedUVTube`.
  - Either the row or the module should be corrected in an appended section.

**10. Form B is not stated precisely enough to be consumed.**
- Severity: Major
- Affected lines: 16-17, 75, 102-103
- Description: Row M5 writes `swapDefect4D ... ≤ 1/80` with the coupling and side elided, and omits side conditions.
- Rationale: Existing consumers need `2 * oneLoopBetaSlope4D G L ≤ β_cross`, `∀ m, -oneLoopBetaSlope4D G L ≤ δβ m` and `[NeZero M₀]` (TLS:257-262; GYM:819-826, 1121-1127; S345:837-841). State the full statement with `(twoLoopBetaSchedule G L β_cross δβ m) (dyadicConfBase M₀ m)`.

**11. The scratch records the page names include failing compile records.**
- Severity: Major
- Affected lines: 3-4, 38-52
- Description: Facts presented in the present tense in section 1 rest on scratch files whose only recorded runs failed.
- Rationale:
  - `splr_strict rc=1 errors=9`, and "the module did not compile" (`land/land_check.rec.txt`:3, 13).
  - S345.out:385 `LEAN_RC=1`, with errors inside the telescoping lemma, while S345:6-7 says it "Proves from [propext, Classical.choice, Quot.sound]".
  - S2H.out is errors throughout, with no `LEAN_RC` line.
  - Passing records: `m2_1`, `m2_2`, `m2_4`, `m2_4a` (`LEAN_RC=0`).
  - The failing records' line numbers no longer match the current files, so they predate the current text; current status is unverifiable. The page should cite the record each claim rests on.

**12. The module list carries no Create/Modify marks.**
- Severity: Major (persona rule, reported once)
- Affected lines: 5-9, 70-75
- Description: The four target modules are listed without marks; "Pre-Code" implies all four are to be created.
- Rationale: One module and its probe folder exist on disk now. Two "key declarations" reuse existing names without saying so: `blockTheory` (GBR:294) and `chartPullback_cancels_haarExpJacobian` (OLB:1710).

**13. Nits.**
- Severity: Nit
- Affected lines: 20, 21, 28-29, 40-41, 47-48, 55, 62-63, 72, 84
- Description and rationale:
  - L47-48: `> β_cross` needs only `β_cross / c₁ > 1`; `exp(121/51)` is the threshold for exceeding `β_cross + c₁`.
  - L40-41: the "β-independent" bound contains `|β_orth|`.
  - L20: a "zero-override" header that sets `linter.style.header false`.
  - L21: on-disk M2 has lines of 101 and 103 code points (DBT:257, 871; my count). Whether a strict run fails is unverifiable.
  - L55, 62-63: "decimation" for a soft stapled blocking.
  - L72 against L84: `-22` is called "1-loop/2-loop" in one place and "1-loop" in the other, and is SU(2)-specific in the only record (S345:73-88).
  - L28-29: the `β^-2` exponent is not Gate-0's.

## COVERAGE

**Checked**
- Every name, tag, binder and constant in lines 1-105, by Grep over the library folder and by reading the statements at the cited lines.
- The Gate-0 page, the C gate and its output record in full.
- The statements and headers of the scratch `.lean` files, and all `.out` records except those listed below.

**Not opened or not verifiable**
- DBT lines 668-1317 (proof bodies; only statements at 1329-1344 and 1492-1581 read).
- The three `run_*.sh` scripts in `unb_verifier_stage45`; `ddb_forged2_fixed.out`, `ddb_forged3_fixed.out`; `land/forged_*.out`, `land/ddb_strict.out`, `land/splr_strict.out` beyond its error list.
- `m2_1_cover_rect_pullback_v2.lean` and `m2_2_nontree_combes_thomas.lean` (no `.out`); the bodies of the other `m2_*.lean` files.
- `inspect_more_deps.py`; `inspect_stage234_deps.py` beyond one grep.
- The contents of anything under `Probes/` (outside the reading list).
- RO and UCC beyond the cited definitions.
- Compile status of every file, both commit hashes, every `LEAN_RC` prediction, the `.exe`.
- The instantiation in Finding 3 was read, not compiled.

