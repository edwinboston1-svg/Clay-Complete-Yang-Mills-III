# Archived public research responses

Status: historical session record. Statements, proposed proofs, numerical prices and claims of successful checks are preserved as the session reported them. Inclusion does not certify them. Later corrections and the current PROGRESS.md take precedence. Only public assistant text was extracted; tool traffic, private reasoning, credentials and unrelated replies are excluded. Local source links are normalized where possible. Original message digests are recorded before link normalization.

Provider: claude  
Session: `agent-a98f0baf33111e9b2`  
Public research responses: 2  
First retained response: 2026-11-22T06:35:36.890Z  
Last retained response: 2026-11-22T06:48:36.372Z

---

## Response 1 · 2026-11-22T06:35:36.890Z

Original response SHA-256: `a970d355d476312b3d76626d26eda9d8a5bb995538e7bc97505680186e6f1f09`

**Report: `CentralQuotientLocalEquiv4D` is not DONE.** The module still fails to build. All 7 remaining error lines are inside two declarations I left in their original text under point 3, because their statements name an object that does not exist. Every other declaration now builds with no error, no warning and no info message. The first build had 51 errors and 6 warnings.

### 1. Final Lake line and counts (run of 01:33)
```
BUILD CB_RC=2
LAKE LINE FOR CentralQuotientLocalEquiv4D: 
  warning or error lines naming CentralQuotientLocalEquiv4D: 7
```
`build.out` reads `✖ [9558/9558] Building Aperanton.CentralQuotientLocalEquiv4D`. The errors are at 200:26, 212:14 and 207:51 (`exists_simplyConnected_universalCover_faithful_of_simple`), and at 1376:28, 1384:14, 1390:14 and 1397:5 (`twenty_family_quotient_cohomology_and_monopole_synthesis`).

Limit of the evidence: no `.olean` was produced, so I could not run `#print axioms` on anything. The claim that the other declarations are clean rests on two things: no message points at them, and a grep shows that only `twenty_family` uses the broken CQL1a. The module docstring still says "zero `sorry`"; I did not edit it, and the file does not establish it.

### 2. Proofs changed
- **`matrixPlaq_eq_dim_iff_one`** and **`matrixPlaq_deficit_pos_of_ne_one`**:
  - `carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq L` is an equation between functions, so applying it to `h` failed; the proof now uses the definitional equality.
  - `.wilsonPlaq_one` is not a field; it is the lemma `Aperanton.Peristrophe.wilsonPlaq_one C`.
  - `wilsonPlaq_le_dim` exists nowhere; replaced by `abs_charPlaq_le_dim`.
- **`exists_plaquette_deficit_threshold_for_open_nhds`**: the rewrite went the wrong way; replaced by a definitional restatement of `hg`.
- **`universalCover_subCube_bianchi_lift_and_peierls_suppression`** (CQL1):
  - Its statement's `∃ (G_sc : Type _)` is a universe parameter. The witness `UnivCover L` lives in `Type`, so the proof now uses `ULift (UnivCover L)` through the new helpers. It no longer depends on the broken CQL1a.
  - One `.symm` removed.
  - `wilsonMeasure4D` does not exist. It was in the proof, not the statement as the task note said. `wilsonProb4D` is a ratio of integrals, not a `Measure.real`, so the Peierls half was rebuilt on `PolymerSoftBlockAndCovariantWalsh4D.wilsonProb4D_biUnion_le` plus a monotonicity helper. The events are closed sets, hence measurable.
  - A trailing `ring` after a `field_simp` that already closed the goal was removed.
- **`killingMatched_schedule_and_lambdaYM_identities`**: the preimage-equals-image step is now proved by hand (the `simp` left a goal); a trailing `ring` was removed.
- **`hasenfratz_shifted_lambdaYM_and_schedule`**: a trailing `ring` and a `dsimp` that made no progress were removed. One `ring` became `ring_nf`, as Lean suggested, because the `exp` arguments `-(β/c)` and `-β/c` differ.
- **`quotient_unpacked_continuum_tuple_of_general_cover_schedule`**:
  - A missing `.symm` added.
  - `hmesh_G`: the original lemma (`…_of_hoffB`, called with a nonexistent argument name `Sk₁`) transfers *from* the family that carries `hoffB`, which is the wrong direction here.
  - It is replaced by `meshContraction_of_asymptotic_schwinger_diff_of_norm_bdd`, with the cover family as the source. The cover family's norm bound comes from `eventually_norm_bdd_latS_of_hoffB` on `G` plus `hschw_diff`.
  - Three names qualified: `SchwingerCauchyAndComputedMask4D.ursellCumulant4_limit_nonzero_of_cauchy`, and `OSBorchersPositivityAndWightmanTarget4D.groundedCore_of_offDiagLimit` and `.onePoint_laplace_schwartz_excited`.
- **`groundedYangMills4D_of_universalCover_transfer`**: the destructuring left two conjuncts in `hG`; it now uses `hG.2`.
- **`exists_tameSheetPlaq_universalCover_exact_and_penalized`**: `hmat_eq`, `hmat_le`, `Real.smoothTransition.continuous`, and the final step by definitional equality.
- **`cover_pullback_rescaledCubeField_and_schwinger_eq`**: deprecated name replaced by `continuous_finsetProd`; a `rw` under a beta-redex replaced by `simp only`.
- **`tomboulis_sheet_partition_of_unity_and_cochain_invariance`**:
  - `hden_shift` had a wrong factor order and an ambiguous `mul_inv_rev`; fixed with `_root_.mul_inv_rev`.
  - `hcochain`: explicit `Fintype.prod_sum` term; `continuous_plaquetteHolonomy4D`; deprecated names.
  - `measurePreserving_link_mul` is `CentreFluxSwapSplit4D`'s.
  - The final integral equation chained the wrong way and is reversed.
  - `dsimp only [RHS_fn]`, and unused simp arguments removed.
- **`schwinger_diff_tendsto_zero_of_shell_siteCorr_diff`**: the limit of the constant was undetermined; now a typed constant plus `max_self`.

### 3. Helpers added (all private; no instance declared)
- `ulift_mem_center_iff.{v,w} (z : ULift.{v} X) : z ∈ center (ULift X) ↔ z.down ∈ center X`
- `uliftSimpleLieGroup.{v,w}` is a **def (data)**: `[… X instances] [SecondCountableTopology (ULift.{v} X)] (LX : IsCompactConnectedSimpleLieGroup X) : IsCompactConnectedSimpleLieGroup (ULift.{v} X)`. The rep is composed with `down`, and the `quotientDatum` is the same.
- `exists_ulift_univCover_faithful.{v,w} (G) [inst] (L) : ∃ (G_sc : Type v) … (_ : SimplyConnectedSpace G_sc) L_sc d_sc (_ : FaithfulGaugeCarrier G_sc d_sc) (π : G_sc →* carrierRange L), L_sc.quotientDatum.pi1Order = 1 ∧ Continuous π ∧ Surjective π ∧ π.ker ≤ center ∧ π.ker finite ∧ map π probHaar = probHaar`
- `wilsonProb4D_mono_aux (hs : Continuous s) β (hF : MeasurableSet F) (hEF : E ⊆ F) : wilsonProb4D G s β N E ≤ wilsonProb4D G s β N F`

### 4. Not proved as written (left byte-identical to the snapshot)
- **`exists_simplyConnected_universalCover_faithful_of_simple` (CQL1a)**:
  - Statement: `L_sc.carrier = F_sc.toCompactNonAbelianGaugeCarrier`. No such projection exists: `FaithfulGaugeCarrier` drops `subspace_irred` by design, and no def in `Aperanton/` maps one to a `CompactNonAbelianGaugeCarrier`.
  - It would be ill-typed anyway: the two sides have dimensions `L_sc.repDim` and `d_sc`.
  - The proof also calls a nonexistent `withFaithfulCarrier`.
  - Inferred from the binder, not observed: its `Type _` would also need the ULift witness.
- **`twenty_family_quotient_cohomology_and_monopole_synthesis` (CQL4)**:
  - Statement: the same projection.
  - Proof defects: `torus4D_H2_card_ge` gets an extra argument; `central_quotient_lagrange_duality` is in `Aperanton.AllCompactSimpleLieGroups`; an `IsEmpty` is wrapped in `⟨…⟩`.
- **Both statements look false as intended.** I did not compile this argument.
  - An irreducible unitary representation sends the centre to scalars, a finite subgroup of U(1), which is cyclic. So a faithful irreducible carrier needs a cyclic centre.
  - The library has `spin4kIsCompactConnectedSimpleLieGroup` (`CompactSimpleGaugeData4D.lean:10226`, `Spin4kGroup k : Type`, k ≥ 2, centre ℤ/2×ℤ/2, already imported here). Its simply connected cover is itself.
  - So CQL4's conjunct `Function.Injective L_sc.carrier.rep.ρ` would fail at that `G`, and so would CQL1a's intended equality.
  - If the two statements are restated, the rest of each is provable by the same ULift route.

### 5. Statement check
I extracted every declaration header up to `:=`/`where` from both files and diffed them. The only difference is the four added helpers; all 19 original headers are unchanged. An md5 comparison of whole blocks shows `killingCouplingRatio`, `tameSheetPlaq`, `sheetWeight` and the two point-3 declarations identical to the snapshot. No `sorry`, `admit`, `axiom`, `native_decide` or new `set_option`; all lines are at most 100 characters.

### 6. Renames and context
- No rename in any statement.
- One context line changed. Removed `open Aperanton.LatticeSchwingerO4`: no such namespace exists, and that file's namespace `Aperanton.Peristrophe` is already opened. Added `open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)`.
- The addition is the identical `def EuclideanFields (S) (C : ℝ) (q : ℕ) : Prop`. It is what makes the statements of the two `quotient_unpacked_…` theorems elaborate.
- No import added: every module the task note listed is already transitively imported.

### 7. Closing theorems
- **CQL1** (`universalCover_subCube…`): no hypotheses. It states **both** Mathlib's `SimplyConnectedSpace G_sc` and the label `pi1Order = 1`. Its map goes onto `carrierRange L`, not `G`; there is no `π_G`. No open statement is taken.
- **CQL1a and CQL4**: no hypotheses; both state `SimplyConnectedSpace` and the label. They do not elaborate.
- **CQL2 and CQL2b**: CQL2 takes `π` continuous, surjective, with finite kernel; CQL2b takes only data. Algebraic identities; no open statement.
- **CQL5** (`exists_tameSheetPlaq_universalCover_…`) takes `π` continuous, surjective, finite kernel. **`univCover_pullback_…`** takes nothing; its `UnivCover L` is simply connected by a library instance, not by a stated proposition. Neither states simply connected or the label.
- **CQL6a, CQL6b, CQL6c** take continuity, central-kernel and data hypotheses only. CQL6c's inputs are `hIR` and the shell bound `hsite_diff`.
- **The three CQL3 theorems state neither simply connected nor the label.** They take no covering map; `G_sc` is tied to `G` only through `hschw_diff`. The docstring of `groundedYangMills4D_of_universalCover_transfer` says `pi1Order ≥ 1`, but its statement mentions no `pi1Order`.

Hypotheses of `quotient_unpacked_continuum_tuple_of_general_cover_schedule`, one per line:
- `hℓ : 0 < ℓ_conf`
- `[NeZero M₀]`
- `hβc : 2·c₁ ≤ β_cross`
- `hδ_lo : ∀ m, -c₁ ≤ δβ m`
- `hδ_zero : δβ → 0`
- `K` with `hK_top : K → ∞`
- `β_sc` with `hβ_sc_pos : ∀ m, 0 < β_sc m`
- `Z_sc`
- `hcold_sc : ∀ m, swapDefect4D G_sc F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₀ m) ≤ 1/80`: the cold box on the cover, every rung (an open statement taken as a hypothesis)
- `hdecay_sc : ∀ p, (17/20)^(2^K m)·(1+|Z_sc m|)^p → 0`
- `R, hR, t₀, ht₀, f, hf_bdd, hf_pos`: the test function
- `hv₀ : 0 < v₀`
- `hv_floor_sc`: eventually `v₀ ≤ Z_sc²·latVar(cover)`, a variance floor (open statement)
- `hC₀ : 1 ≤ C₀`
- `hoffB`: the off-diagonal shell bound on `G`'s `siteCorr` (open statement)
- `hrot_sc`: asymptotic invariance of the cover's Schwinger functions under the (3/5, 4/5) rotation (open statement, hrot type)
- `T₀`, `hδ4 : 0 < δ4`
- `hUrsell4_lb_sc`: eventually `δ4 ≤ ‖ursellCumulant4(cover) T₀‖` (open statement, hUrsell4_lb type)
- `hschw_diff`: the lattice Schwinger functions of `G` and the cover differ by a quantity tending to 0

It concludes `0 < Λ_YM`, a subsequence, both two-loop asymptotics, a limit `S` with its laws, O(4) invariance, reality, `EuclideanFields`, `OSHasMassGap (log(20/17)/ℓ_conf)`, `S 1 = 0`, a nonzero Ursell cumulant, and `Nonempty (GroundedYangMills4D G L)`.

**`quotient_unpacked_continuum_tuple_of_cover_transfer`** and **`groundedYangMills4D_of_universalCover_transfer`** take the same list. They have no `β_sc`, `hβ_sc_pos` or `Z_sc` argument: `β_sc = killingCouplingRatio F_sc L · twoLoopBetaSchedule G L β_cross δβ m` and `Z_sc = canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)` are built in. The second concludes only `0 < Λ_YM ∧ Nonempty (GroundedYangMills4D G L)`.

File: `https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/main/Aperanton/CentralQuotientLocalEquiv4D.lean`. Log: `C:\Users\Edwin Boston\OneDrive\Desktop\III\STDLIB\build\aperanton\exothen2\unify\repair_CentralQuotientLocalEquiv4D.log.txt`, with `build.out` in the folder of the same name. No other file was edited and no git command that changes state was run.

---

## Response 2 · 2026-11-22T06:48:36.372Z

Original response SHA-256: `851e8ec53f7467c163016ce2690624e936798e70da95d0c5ee30700c8b9cb212`

**Not DONE.** `CentralQuotientLocalEquiv4D` now builds, with the ⚠ mark: two warnings remain, and the only edit that removes them is one the restatement does not allow. The module has no errors, and the axiom check of every public theorem shows no `sorry`.

### Final Lake line and counts (run of 01:45:47)
```
BUILD CB_RC=0
LAKE LINE FOR CentralQuotientLocalEquiv4D: ⚠ [9558/9558] Built Aperanton.CentralQuotientLocalEquiv4D (32s)
  warning or error lines naming CentralQuotientLocalEquiv4D: 2
```
- **The two warnings:** `345:18` and `1376:20`, both reading ``Variable name `F_sc` is not explicitly referenced``.
- **Their cause is the restatement itself.** Deleting the conjunct removed the only use of the existential binder `(F_sc : FaithfulGaugeCarrier G_sc d_sc)` in CQL1a and in CQL4.
- **The fix needs your decision.** It is to write that binder as `(_ : FaithfulGaugeCarrier G_sc d_sc)` in the two statements. The proposition is the same, since a binder name does not change it. But it changes a binder, which the brief and your instruction forbid, and `set_option` is forbidden too, so I left both binders as they are.
- **Axiom probe:** `axioms_probe.lean`, in the repair folder, run through the runner, `LEAN_RC=0`. All 14 public theorems depend only on `[propext, Classical.choice, Quot.sound]`.

### Exact new text of the two statements
**CQL1a:**
```lean
theorem exists_simplyConnected_universalCover_faithful_of_simple
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ (G_sc : Type _) (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
      (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
      (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      (π_G : G_sc →* G) (π : G_sc →* carrierRange L),
      L_sc.quotientDatum.pi1Order = 1 ∧
      Continuous π_G ∧ Function.Surjective π_G ∧
      π_G.ker ≤ Subgroup.center G_sc ∧ (π_G.ker : Set G_sc).Finite ∧
      Measure.map π_G (probHaar G_sc) = probHaar G ∧
      Continuous π ∧ Function.Surjective π ∧
      π.ker ≤ Subgroup.center G_sc ∧ (π.ker : Set G_sc).Finite ∧
      Measure.map π (probHaar G_sc) = probHaar (carrierRange L) ∧
      (∀ u : G_sc, π u = carrierOnto L (π_G u)) := by
```
**CQL4:** the text as before, except that the inner existential now reads:
```lean
        (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G) (π : G_sc →* carrierRange L),
        L_sc.quotientDatum.pi1Order = 1 ∧
        Continuous π_G ∧ Function.Surjective π_G ∧
        π_G.ker ≤ Subgroup.center G_sc ∧ (π_G.ker : Set G_sc).Finite ∧
        Measure.map π_G (probHaar G_sc) = probHaar G ∧
        Continuous π ∧ Function.Surjective π ∧
        π.ker ≤ Subgroup.center G_sc ∧ (π.ker : Set G_sc).Finite ∧
        Measure.map π (probHaar G_sc) = probHaar (carrierRange L)) := by
```

### What changed in the two proofs
- **CQL1a:** the proof is now `exact exists_ulift_univCover_faithful G L`.
  - The old proof called `withFaithfulCarrier`, which does not exist.
  - The old `exact ⟨UnivCover L, …⟩` could not inhabit `Type _`, which is a universe parameter.
- **CQL4:**
  - `torus4D_H2_card_ge (boxFull4D 1) (ZMod 2)` no longer gets an extra argument; the `NeZero` instance is found automatically.
  - `central_quotient_lagrange_duality` is now called through `Aperanton.AllCompactSimpleLieGroups.`, with `Nat.lt_of_lt_of_le Nat.zero_lt_one` turning its `1 ≤` into `0 <`.
  - `su2Prod_not_compactConnectedSimpleLieGroup` is no longer wrapped in `⟨…⟩`.
  - `obtain`/`exact` no longer handle `hcar` or `hinj`.
- **CQL1** (`universalCover_subCube_…`) again obtains its cover from CQL1a, now proved, with one `_` fewer in the pattern.

### Helpers
- **Moved above CQL1a, text unchanged:** `ulift_mem_center_iff` and the private def `uliftSimpleLieGroup`.
- **Extended `exists_ulift_univCover_faithful.{v, w}`.** Its statement is now CQL1a's restated statement with `G_sc : Type v` and an anonymous carrier binder `(_ : FaithfulGaugeCarrier G_sc d_sc)`.
  - It adds `π_G := univProjOntoGroup L ∘ ULift.down`, with continuity, surjectivity, a central finite kernel (`univProjOntoGroup_ker_le_center`, `finite_univProjOntoGroup_ker`) and its Haar push-forward (`probHaar_map_of_continuous_surjective`).
  - It also adds `π u = carrierOnto L (π_G u)`, from `carrierOnto_comp_univProjOntoGroup L`. I checked each of these lemmas at its definition before using it.
- `wilsonProb4D_mono_aux` is unchanged.

### Check that the only statement differences are the three deleted lines
I extracted every declaration header up to `:=`/`where` from the snapshot and from the file, dropped the four private helpers from the file's list, and diffed. The output is exactly:
```
36d35
<       L_sc.carrier = F_sc.toCompactNonAbelianGaugeCarrier ∧
431,432d429
<         Function.Injective L_sc.carrier.rep.ρ ∧
<         L_sc.carrier = F_sc.toCompactNonAbelianGaugeCarrier ∧
```
- All 19 original declarations are present.
- An md5 comparison shows the bodies of `killingCouplingRatio`, `tameSheetPlaq` and `sheetWeight` identical to the snapshot.
- No `sorry`, `admit`, `native_decide`, axiom or new `set_option`; every line is at most 100 characters.
- Separately, `stmts.awk` in my scratchpad was replaced during the session by another version of the tool. Run on both files, it shows the same three deletions and nothing else removed.

### Prose changed
- **CQL1a docstring:** rewritten. `withFaithfulCarrier` is gone. It now says `pi1Order = 1` is the datum's label, that `F_sc` is a carrier of its own with nothing stated about `L_sc.carrier`, and that `π u = carrierOnto L (π_G u)`.
- **CQL4 docstring:** a clause added saying the same.
- **Header, overview item 1:** after "injective unitary representation `F_sc`" I added "(a carrier of its own; nothing is stated about the structure's carrier `L_sc.carrier`)".
- **Header, new last section:** `## What this file does not prove`, with the five facts you listed, one list item each.
- No other prose was changed.

### Not proved
Nothing in the file is left unproved. The single open item is the two binder warnings above.

Logs: `STDLIB/build/aperanton/exothen2/unify/repair_CentralQuotientLocalEquiv4D.log.txt` (build of record) and `…/repair_CentralQuotientLocalEquiv4D.probe.log.txt` (axiom probe run).

