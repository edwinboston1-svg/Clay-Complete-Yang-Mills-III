/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllTwentySimpleFamiliesComplete4D
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D

/-!
# All-20-Family 4D FILS Multi-Plaquette Chessboard, Spanning Rough-Path Cut-Set Duality,
# Unconditional `hlf` Discharge, and `hlf`-Free Sub-Exponential-MGF `hann_uv` / `hoffB` Reductions
# (`Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D`)

Serves `DOCS/III-CLAY-LAYER0-PETER-WEYL-EXCEPTIONAL-AND-UNIVERSAL-COVER-4D-PREREGISTRATION.md`,
Section 28 (`SCHF1`–`SCHF4`, staked strictly prior to code at `137b2c90f7`).

## Attribution (`W = 0`)

- Fröhlich–Israel–Lieb–Simon (FILS) reflection-positivity chessboard estimation, finite-graph
  reachability / separating cut-set duality, simple-walk counting, and Borel measurability carry
  classical credit `W = 0`.
- Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `decide +kernel`, no direct
  `Mathlib.*` import, single `set_option autoImplicit false`, and zero linter suppressions.

## What this file proves

1. **`SCHF1` (`PlaqPlane4D`, `PlaqClass24`, `plaqTransverseClass`,
   `ymExpect4D_even_slab_multi_axis0`, `ymExpect4D_even_odd_slice_multi_axis0`,
   `faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox`):**
   1D FILS multi-function chessboard on `ZMod m` for BOTH even and odd half-sides `n ≥ 1`, and
   4-axis volume-free multi-plaquette exponential moment bound
   `(C_rate * β ^ (8 * finrank ℝ F.lieAlg)) ^ J.card` (plus explicit `carrierRateConst d *
   β ^ (d * d * 16)`) across every `PlaqClass24` class and every `FaithfulGaugeCarrier G d` on
   every box of four even sides `N μ = 2 * n μ`.
2. **`SCHF2` (`isRoughSite4D`, `isSmallFieldSite4D`, `IsLInfPath4D`, `IsSpanningRoughPath4D`,
   `spanningCutSetGoodEvent4D`, `spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell`):**
   Open, Borel-measurable, `G`-gauge-invariant spanning-cut-set event `G_span` together with exact
   100%-small-field separating shell `Σ(U)` cut-set duality (`1 ≤ R`).
3. **`SCHF3` (`spanningCutSet_badEvent_expect_le_evenBox`,
   `spanningCutSet_hlf_discharge_of_tendsto_atTop`,
   `faithful_hann_uv_and_hoffB_hlfFree_of_spanningCutSet_subexp_mgf`,
   `mcSpanningCutSet_hann_and_shell_hlfFree_of_subexp_mgf`):**
   Unconditional all-family `hlf` discharge (`C_lf_univ = 48 * 81 * (4 / log (100 / 81)) ^ 4`,
   zero `(UNB)` premise) for every `0 < ε₀` and every `Tendsto β_sc atTop atTop`, eliminating
   `(G_good, hG_meas, C_lf, hlf)` from BOTH scalar `USAA3b` (`hann_uv` + linear-`k!` & `(k!)²`
   `hoffB`) and multi-channel `CLLC2` (`274`-tag `MCLU2a`), taking ONLY the mathematically sound
   sub-exponential MGF premise `hmgf` on `spanningCutSetGoodEvent4D` (never the false uniform
   sup-norm `hosc_good`).
4. **`SCHF4` (`all20_spanningCutSet_hlfFree_hoffB_and_twoLoop_synthesis`,
   `spanningCutSet_zeroThreshold_and_constField_foils_4d`):**
   Uniform all-20-family `twoLoopBetaSchedule` synthesis plus BOTH sharp foils (`ε₀ = 0` yielding
   `ymExpect4D = 1` at every `β`, and a `q_M = ⌊θ₀ * M / (2 * π)⌋ ≥ 1`-scaled constant small
   magnetic field on `SU(2)` valid for EVERY `M ≥ M_min(ε₀)` and EVERY `R ≥ 1`, lying in
   `spanningCutSetGoodEvent4D` with `0` rough sites yet `M, R`-independent `plaqCubeCellField`
   shift `≥ c₀(ε₀) / 48 > 0`, refuting `O(R⁻⁴)` uniform sup-norm `hosc_good` along every
   `twoLoopTorusSide` schedule).

## What this file does not prove (Law 51)

- Consistent with `#395` and `#406`, `SCHF1`–`SCHF4` do **not** claim the false uniform sup-norm
  bound `hosc_good` on `G_span`, do **not** prove the remaining curved small-field sub-exponential
  MGF premise `hmgf` on `spanningCutSetGoodEvent4D` (which remains an explicit hypothesis), and
  note explicitly per `#406` `[W1-3]` that while scalar `d = 4` `SCHF3a`'s linear MGF is sound on
  `G_span`, multi-channel `SCHF3b` (wrapping `HEAD` `CLLC2`) takes linear-exponential single-site
  MGF which for `fullChanDim4D α ≥ 8` routes in Wave B through fractional Weibull `4 / d_α` /
  joint `n`-collar `WJMC1` (`WeibullJointMGFAndCrossoverLipschitz4D`). Nor do they establish
  tighter finite-`β` Peierls thresholds (`SU(2) β_std ≥ 7.78` / `SU(3) β_std ≥ 20.33`) beyond the
  explicit chessboard threshold
  `C_rate * β ^ (8 * finrank ℝ F.lieAlg) * exp(-(β * ε₀)) ≤ (200 * exp kappaBanachUV)⁻¹ ^ 24`.
- **`(UNB)` is not proved, and nothing in this file shortens `(UNB)`.** Unconditional `hoffB`
  (without `hmgf`), `hv_floor`, `hrot`, `hLat_af`, `hUrsell4_lb`, `52.8(2)`, `52.8(3)` (`52.5`),
  `GroundedYangMills4D`, `ClayCompleteYangMills4D`, and the four-dimensional continuum
  Yang–Mills mass gap remain `OPEN`.
-/

set_option autoImplicit false

namespace Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

noncomputable section

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.WeakCouplingFloor4D
open Aperanton.SiteReflectionSchwarz4D Aperanton.EvenSideChessboard4D
open Aperanton.PlaquetteChessboard4D Aperanton.PlaquetteLargeFieldRate4D
open Aperanton.EvenBoxPlaquetteChessboard4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.RescaledOffDiagShellBound4D

/-! ## Section 1 (`SCHF1`): General 1D FILS Multi-Function Chessboard (Even & Odd `n ≥ 1`)
    and 4D Volume-Free Multi-Plaquette Exponential Moment Bound -/

section CycleFILS

private def adjCount {m : ℕ} [NeZero m] {α : Type*} [DecidableEq α] (c : ZMod m → α) : ℕ :=
  (Finset.univ.filter fun t : ZMod m ↦ c t = c (t + 1)).card

private lemma zmod_neg_sub_one_val {m : ℕ} [NeZero m] (t : ZMod m) :
    (-t - 1 : ZMod m).val = m - 1 - t.val := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have ht : t.val < m := ZMod.val_lt t
  have hlt : m - 1 - t.val < m := by omega
  have hsum : (m - 1 - t.val) + t.val + 1 = m := by omega
  have hcast : ((m - 1 - t.val : ℕ) : ZMod m) + t + 1 = 0 := by
    have h1 : (((m - 1 - t.val) + t.val + 1 : ℕ) : ZMod m) =
        ((m - 1 - t.val : ℕ) : ZMod m) + (t.val : ZMod m) + 1 := by
      simp only [Nat.cast_add, Nat.cast_one]
    rw [ZMod.natCast_zmod_val] at h1
    rw [← h1, hsum, ZMod.natCast_self]
  have heq : (-t - 1 : ZMod m) = ((m - 1 - t.val : ℕ) : ZMod m) := by
    linear_combination -hcast
  rw [heq, ZMod.val_natCast_of_lt hlt]

private lemma zmod_add_one_val_of_lt {m : ℕ} [NeZero m] {t : ZMod m} (ht : t.val + 1 < m) :
    (t + 1 : ZMod m).val = t.val + 1 := by
  have heq : (t + 1 : ZMod m) = ((t.val + 1 : ℕ) : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [heq, ZMod.val_natCast_of_lt ht]

private lemma zmod_neg_one_val {m : ℕ} [NeZero m] :
    ((-1 : ZMod m)).val = m - 1 := by
  have h := zmod_neg_sub_one_val (0 : ZMod m)
  simpa using h

private lemma exists_nonmatching_edge_of_nonconst {m : ℕ} [NeZero m] {α : Type*}
    {c : ZMod m → α} (hnc : ∃ t : ZMod m, c t ≠ c 0) :
    ∃ s : ZMod m, c (s - 1) ≠ c s := by
  by_contra hall
  push Not at hall
  have hstep : ∀ k : ℕ, c (k : ZMod m) = c 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hall ((k + 1 : ℕ) : ZMod m)
      have hsub : (((k + 1 : ℕ) : ZMod m) - 1) = (k : ZMod m) := by
        push_cast; ring
      rw [hsub, ih] at h1
      exact h1.symm
  obtain ⟨t, ht⟩ := hnc
  have ht0 := hstep t.val
  rw [ZMod.natCast_zmod_val] at ht0
  exact ht ht0

private def leftHalfEven {m : ℕ} (n : ℕ) {α : Type*} (c : ZMod m → α) (t : ZMod m) : α :=
  if t.val < n then c t else c (-t - 1)

private def rightHalfEven {m : ℕ} (n : ℕ) {α : Type*} (c : ZMod m → α) (t : ZMod m) : α :=
  if t.val < n then c (-t - 1) else c t

private lemma prod_leftHalfEven_mul_rightHalfEven {m n : ℕ} [NeZero m] (hm : m = 2 * n)
    {α : Type*} (w : α → ℝ) (c : ZMod m → α) :
    (∏ t : ZMod m, w (leftHalfEven n c t)) * (∏ t : ZMod m, w (rightHalfEven n c t)) =
      (∏ t : ZMod m, w (c t)) ^ 2 := by
  classical
  set A : Finset (ZMod m) := Finset.univ.filter fun t : ZMod m ↦ t.val < n
  set B : Finset (ZMod m) := Finset.univ.filter fun t : ZMod m ↦ ¬ t.val < n
  have hAB_disj : Disjoint A B :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hAB_union : A ∪ B = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hbij : ∀ f : ZMod m → ℝ,
      ∏ t ∈ B, f (-t - 1) = ∏ t ∈ A, f t := fun f ↦ by
    refine Finset.prod_bij (fun t _ ↦ -t - 1) ?_ ?_ ?_ ?_
    · intro t ht
      have htv : ¬ t.val < n := (Finset.mem_filter.mp ht).2
      have hlt : t.val < m := ZMod.val_lt t
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [zmod_neg_sub_one_val]; omega
    · intro a _ b _ hab
      linear_combination -hab
    · intro u hu
      have huv : u.val < n := (Finset.mem_filter.mp hu).2
      refine ⟨-u - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
      rw [zmod_neg_sub_one_val]; omega
    · intro _ _; rfl
  have hL : ∏ t : ZMod m, w (leftHalfEven n c t) = (∏ t ∈ A, w (c t)) ^ 2 := by
    rw [← hAB_union, Finset.prod_union hAB_disj]
    have hA : ∏ t ∈ A, w (leftHalfEven n c t) = ∏ t ∈ A, w (c t) :=
      Finset.prod_congr rfl fun t ht ↦ by
        simp [leftHalfEven, (Finset.mem_filter.mp ht).2]
    have hB : ∏ t ∈ B, w (leftHalfEven n c t) = ∏ t ∈ A, w (c t) := by
      have hrew : ∏ t ∈ B, w (leftHalfEven n c t) = ∏ t ∈ B, w (c (-t - 1)) :=
        Finset.prod_congr rfl fun t ht ↦ by
          simp [leftHalfEven, (Finset.mem_filter.mp ht).2]
      rw [hrew, hbij (fun u ↦ w (c u))]
    rw [hA, hB, sq]
  have hR : ∏ t : ZMod m, w (rightHalfEven n c t) = (∏ t ∈ B, w (c t)) ^ 2 := by
    rw [← hAB_union, Finset.prod_union hAB_disj]
    have hB : ∏ t ∈ B, w (rightHalfEven n c t) = ∏ t ∈ B, w (c t) :=
      Finset.prod_congr rfl fun t ht ↦ by
        simp [rightHalfEven, (Finset.mem_filter.mp ht).2]
    have hA : ∏ t ∈ A, w (rightHalfEven n c t) = ∏ t ∈ B, w (c t) := by
      have hrew : ∏ t ∈ A, w (rightHalfEven n c t) = ∏ t ∈ A, w (c (-t - 1)) :=
        Finset.prod_congr rfl fun t ht ↦ by
          simp [rightHalfEven, (Finset.mem_filter.mp ht).2]
      rw [hrew]
      refine (hbij (fun u ↦ w (c (-u - 1)))).symm.trans ?_
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hinv : -(-t - 1) - 1 = t := by ring
      rw [hinv]
    rw [hA, hB, sq]
  have hfull : ∏ t : ZMod m, w (c t) = (∏ t ∈ A, w (c t)) * (∏ t ∈ B, w (c t)) := by
    rw [← hAB_union, Finset.prod_union hAB_disj]
  rw [hL, hR, hfull, mul_pow]

private lemma adj_leftHalfEven_add_rightHalfEven {m n : ℕ} [NeZero m]
    (hm : m = 2 * n) (hn : 0 < n) {α : Type*} [DecidableEq α]
    {c : ZMod m → α} (hne : c (-1) ≠ c 0) :
    2 * adjCount c + 2 ≤ adjCount (leftHalfEven n c) + adjCount (rightHalfEven n c) := by
  set EA : Finset (ZMod m) := Finset.univ.filter fun t : ZMod m ↦ t.val + 1 < n
  set EB : Finset (ZMod m) := Finset.univ.filter fun t : ZMod m ↦ n ≤ t.val ∧ t.val + 1 < m
  set mid : ZMod m := ((n - 1 : ℕ) : ZMod m)
  set wrap : ZMod m := -1
  have hmid_val : mid.val = n - 1 := ZMod.val_natCast_of_lt (by omega)
  have hwrap_val : wrap.val = m - 1 := zmod_neg_one_val
  have hmid_ne_wrap : mid ≠ wrap := fun h ↦ by
    have hv := congrArg ZMod.val h; omega
  have hpart : ∀ f : ZMod m → α,
      adjCount f =
        (EA.filter fun t ↦ f t = f (t + 1)).card +
        (EB.filter fun t ↦ f t = f (t + 1)).card +
        (if f mid = f (mid + 1) then 1 else 0) +
        (if f wrap = f (wrap + 1) then 1 else 0) := fun f ↦ by
    have huniv : (Finset.univ : Finset (ZMod m)) = EA ∪ EB ∪ {mid} ∪ {wrap} := by
      ext t
      have ht : t.val < m := ZMod.val_lt t
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff, EA, EB]
      by_cases h1 : t.val + 1 < n
      · exact Or.inl (Or.inl (Or.inl h1))
      · by_cases h2 : t.val = n - 1
        · refine Or.inl (Or.inr ?_)
          exact (ZMod.val_injective m) (by rw [h2, hmid_val])
        · by_cases h3 : t.val + 1 < m
          · exact Or.inl (Or.inl (Or.inr ⟨by omega, h3⟩))
          · refine Or.inr ?_
            exact (ZMod.val_injective m) (by rw [hwrap_val]; omega)
    have hd1 : Disjoint EA EB := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hd2 : Disjoint (EA ∪ EB) {mid} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union]
      rintro (h | h) <;> simp only [EA, EB, Finset.mem_filter] at h <;> omega
    have hd3 : Disjoint (EA ∪ EB ∪ {mid}) {wrap} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_union,
        Finset.mem_singleton]
      rintro ((h | h) | h)
      · simp only [EA, Finset.mem_filter] at h; omega
      · simp only [EB, Finset.mem_filter] at h; omega
      · exact hmid_ne_wrap h.symm
    unfold adjCount
    rw [huniv, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd3)),
      Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd2)),
      Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd1))]
    simp only [Finset.filter_singleton]
    split_ifs <;> simp
  have hc_wrap : ¬ c wrap = c (wrap + 1) := by
    have hw : wrap + 1 = 0 := by simp [wrap]
    rw [hw]; exact hne
  have hmid1_val : (mid + 1 : ZMod m).val = n := by
    rw [zmod_add_one_val_of_lt (by omega), hmid_val]; omega
  have hmid_refl : -(mid + 1) - 1 = mid := by
    apply ZMod.val_injective m
    rw [zmod_neg_sub_one_val, hmid1_val, hmid_val]; omega
  have hL_mid : leftHalfEven n c mid = leftHalfEven n c (mid + 1) := by
    unfold leftHalfEven
    simp only [show mid.val < n by omega, show ¬ (mid + 1).val < n by omega, ↓reduceIte, hmid_refl]
  have hL_wrap : leftHalfEven n c wrap = leftHalfEven n c (wrap + 1) := by
    unfold leftHalfEven
    have h0 : wrap + 1 = 0 := by simp [wrap]
    have h0_lt : (0 : ZMod m).val < n := by simp [hn]
    rw [h0]
    simp only [show ¬ wrap.val < n by omega, h0_lt, ↓reduceIte]
    congr 1; simp [wrap]
  have hR_mid : rightHalfEven n c mid = rightHalfEven n c (mid + 1) := by
    unfold rightHalfEven
    have hmr : -mid - 1 = mid + 1 := by
      apply ZMod.val_injective m
      rw [zmod_neg_sub_one_val, hmid_val, hmid1_val]; omega
    simp only [show mid.val < n by omega, show ¬ (mid + 1).val < n by omega, ↓reduceIte, hmr]
  have hR_wrap : rightHalfEven n c wrap = rightHalfEven n c (wrap + 1) := by
    unfold rightHalfEven
    have h0 : wrap + 1 = 0 := by simp [wrap]
    have h0_lt : (0 : ZMod m).val < n := by simp [hn]
    rw [h0]
    simp only [show ¬ wrap.val < n by omega, h0_lt, ↓reduceIte]
    congr 1; simp [wrap]
  have hLA : (EA.filter fun t ↦ leftHalfEven n c t = leftHalfEven n c (t + 1)).card =
      (EA.filter fun t ↦ c t = c (t + 1)).card := by
    congr 1; ext t
    simp only [Finset.mem_filter, EA, Finset.mem_univ, true_and]
    refine and_congr_right fun ht ↦ ?_
    have ht1 : (t + 1).val < n := by rw [zmod_add_one_val_of_lt (by omega)]; omega
    simp [leftHalfEven, show t.val < n by omega, ht1]
  have hLB : (EB.filter fun t ↦ leftHalfEven n c t = leftHalfEven n c (t + 1)).card =
      (EA.filter fun t ↦ c t = c (t + 1)).card := by
    refine Finset.card_bij (fun t _ ↦ -(t + 1) - 1) ?_ ?_ ?_
    · intro t ht
      obtain ⟨htB, heq⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht1, ht2⟩ := (Finset.mem_filter.mp htB).2
      have htv1 : (t + 1).val = t.val + 1 := zmod_add_one_val_of_lt ht2
      have hval : (-(t + 1) - 1 : ZMod m).val = m - 1 - (t.val + 1) := by
        rw [zmod_neg_sub_one_val, htv1]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
      simp only [leftHalfEven, show ¬ t.val < n by omega, show ¬ (t + 1).val < n by omega,
        ↓reduceIte] at heq
      have hstep : -(t + 1) - 1 + 1 = -t - 1 := by ring
      rw [hstep]
      exact heq.symm
    · intro a _ b _ hab; linear_combination -hab
    · intro u hu
      obtain ⟨huA, heq⟩ := Finset.mem_filter.mp hu
      have huv : u.val + 1 < n := (Finset.mem_filter.mp huA).2
      set t : ZMod m := -(u + 1) - 1
      have hu1v : (u + 1).val = u.val + 1 := zmod_add_one_val_of_lt (by omega)
      have htv : t.val = m - 1 - (u.val + 1) := by
        dsimp [t]; rw [zmod_neg_sub_one_val, hu1v]
      have htB : t ∈ EB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
      have ht1v : (t + 1).val = t.val + 1 := zmod_add_one_val_of_lt (by omega)
      have hback : -(t + 1) - 1 = u := by dsimp [t]; ring
      have ht_refl : -t - 1 = u + 1 := by dsimp [t]; ring
      refine ⟨t, Finset.mem_filter.mpr ⟨htB, ?_⟩, hback⟩
      simp only [leftHalfEven, show ¬ t.val < n by omega, show ¬ (t + 1).val < n by omega,
        ↓reduceIte, ht_refl, hback]
      exact heq.symm
  have hRB : (EB.filter fun t ↦ rightHalfEven n c t = rightHalfEven n c (t + 1)).card =
      (EB.filter fun t ↦ c t = c (t + 1)).card := by
    congr 1; ext t
    simp only [Finset.mem_filter, EB, Finset.mem_univ, true_and]
    refine and_congr_right fun ⟨ht1, ht2⟩ ↦ ?_
    have htv1 : (t + 1).val = t.val + 1 := zmod_add_one_val_of_lt ht2
    simp [rightHalfEven, show ¬ t.val < n by omega, show ¬ (t + 1).val < n by omega]
  have hRA : (EA.filter fun t ↦ rightHalfEven n c t = rightHalfEven n c (t + 1)).card =
      (EB.filter fun t ↦ c t = c (t + 1)).card := by
    refine Finset.card_bij (fun t _ ↦ -(t + 1) - 1) ?_ ?_ ?_
    · intro t ht
      obtain ⟨htA, heq⟩ := Finset.mem_filter.mp ht
      have htv : t.val + 1 < n := (Finset.mem_filter.mp htA).2
      have htv1 : (t + 1).val = t.val + 1 := zmod_add_one_val_of_lt (by omega)
      have hval : (-(t + 1) - 1 : ZMod m).val = m - 1 - (t.val + 1) := by
        rw [zmod_neg_sub_one_val, htv1]
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, ?_⟩
      simp only [rightHalfEven, show t.val < n by omega, show (t + 1).val < n by omega,
        ↓reduceIte] at heq
      have hstep : -(t + 1) - 1 + 1 = -t - 1 := by ring
      rw [hstep]
      exact heq.symm
    · intro a _ b _ hab; linear_combination -hab
    · intro u hu
      obtain ⟨huB, heq⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu1, hu2⟩ := (Finset.mem_filter.mp huB).2
      set t : ZMod m := -(u + 1) - 1
      have hu1v : (u + 1).val = u.val + 1 := zmod_add_one_val_of_lt hu2
      have htv : t.val = m - 1 - (u.val + 1) := by
        dsimp [t]; rw [zmod_neg_sub_one_val, hu1v]
      have htA : t ∈ EA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have ht1v : (t + 1).val = t.val + 1 := zmod_add_one_val_of_lt (by omega)
      have hback : -(t + 1) - 1 = u := by dsimp [t]; ring
      have ht_refl : -t - 1 = u + 1 := by dsimp [t]; ring
      refine ⟨t, Finset.mem_filter.mpr ⟨htA, ?_⟩, hback⟩
      simp only [rightHalfEven, show t.val < n by omega, show (t + 1).val < n by omega,
        ↓reduceIte, ht_refl, hback]
      exact heq.symm
  rw [hpart c, hpart (leftHalfEven n c), hpart (rightHalfEven n c), hLA, hLB, hRA, hRB]
  simp only [hc_wrap, hL_mid, hL_wrap, hR_mid, hR_wrap, ↓reduceIte]
  split_ifs <;> omega

private def leftHalfOdd {m : ℕ} (h : ℕ) {α : Type*} (c : ZMod m → α) (t : ZMod m) : α :=
  if t.val ≤ h then c t else c (-t - 1)

private def rightHalfOdd {m : ℕ} (h : ℕ) {α : Type*} (c : ZMod m → α) (t : ZMod m) : α :=
  if t.val < h then c (-t - 1) else c t

private lemma prod_leftHalfOdd_mul_rightHalfOdd {m h : ℕ} [NeZero m] (hm : m = 2 * h + 1)
    {α : Type*} (w : α → ℝ) (c : ZMod m → α) :
    (∏ t : ZMod m, w (leftHalfOdd h c t)) * (∏ t : ZMod m, w (rightHalfOdd h c t)) =
      (∏ t : ZMod m, w (c t)) ^ 2 := by
  classical
  set A : Finset (ZMod m) := Finset.univ.filter fun t : ZMod m ↦ t.val < h
  set B : Finset (ZMod m) := Finset.univ.filter fun t : ZMod m ↦ h < t.val
  set mid : ZMod m := (h : ZMod m)
  have hmid_val : mid.val = h := ZMod.val_natCast_of_lt (by omega)
  have hdAB : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hdM : Disjoint (A ∪ B) {mid} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union]
    rintro (h1 | h1) <;> simp only [A, B, Finset.mem_filter] at h1 <;> omega
  have huniv : A ∪ B ∪ {mid} = Finset.univ := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ,
      true_and, iff_true, A, B]
    rcases lt_trichotomy t.val h with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inr ((ZMod.val_injective m) (by rw [h2, hmid_val]))
    · exact Or.inl (Or.inr h3)
  have hbij : ∀ f : ZMod m → ℝ,
      ∏ t ∈ B, f (-t - 1) = ∏ t ∈ A, f t := fun f ↦ by
    refine Finset.prod_bij (fun t _ ↦ -t - 1) ?_ ?_ ?_ ?_
    · intro t ht
      have htv : h < t.val := (Finset.mem_filter.mp ht).2
      have hlt : t.val < m := ZMod.val_lt t
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [zmod_neg_sub_one_val]; omega
    · intro a _ b _ hab; linear_combination -hab
    · intro u hu
      have huv : u.val < h := (Finset.mem_filter.mp hu).2
      refine ⟨-u - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
      rw [zmod_neg_sub_one_val]; omega
    · intro _ _; rfl
  have hL : ∏ t : ZMod m, w (leftHalfOdd h c t) = (∏ t ∈ A, w (c t)) ^ 2 * w (c mid) := by
    rw [← huniv, Finset.prod_union hdM, Finset.prod_union hdAB, Finset.prod_singleton]
    have hA : ∏ t ∈ A, w (leftHalfOdd h c t) = ∏ t ∈ A, w (c t) :=
      Finset.prod_congr rfl fun t ht ↦ by
        have htv : t.val < h := (Finset.mem_filter.mp ht).2
        simp [leftHalfOdd, show t.val ≤ h by omega]
    have hB : ∏ t ∈ B, w (leftHalfOdd h c t) = ∏ t ∈ A, w (c t) := by
      have hrew : ∏ t ∈ B, w (leftHalfOdd h c t) = ∏ t ∈ B, w (c (-t - 1)) :=
        Finset.prod_congr rfl fun t ht ↦ by
          have htv : h < t.val := (Finset.mem_filter.mp ht).2
          simp [leftHalfOdd, show ¬ t.val ≤ h by omega]
      rw [hrew, hbij (fun u ↦ w (c u))]
    have hM : leftHalfOdd h c mid = c mid := by
      simp [leftHalfOdd, hmid_val]
    rw [hA, hB, hM, sq]
  have hR : ∏ t : ZMod m, w (rightHalfOdd h c t) = (∏ t ∈ B, w (c t)) ^ 2 * w (c mid) := by
    rw [← huniv, Finset.prod_union hdM, Finset.prod_union hdAB, Finset.prod_singleton]
    have hB : ∏ t ∈ B, w (rightHalfOdd h c t) = ∏ t ∈ B, w (c t) :=
      Finset.prod_congr rfl fun t ht ↦ by
        have htv : h < t.val := (Finset.mem_filter.mp ht).2
        simp [rightHalfOdd, show ¬ t.val < h by omega]
    have hA : ∏ t ∈ A, w (rightHalfOdd h c t) = ∏ t ∈ B, w (c t) := by
      have hrew : ∏ t ∈ A, w (rightHalfOdd h c t) = ∏ t ∈ A, w (c (-t - 1)) :=
        Finset.prod_congr rfl fun t ht ↦ by
          have htv : t.val < h := (Finset.mem_filter.mp ht).2
          simp [rightHalfOdd, htv]
      rw [hrew]
      refine (hbij (fun u ↦ w (c (-u - 1)))).symm.trans ?_
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hinv : -(-t - 1) - 1 = t := by ring
      rw [hinv]
    have hM : rightHalfOdd h c mid = c mid := by
      simp [rightHalfOdd, hmid_val]
    rw [hA, hB, hM, sq]
  have hfull : ∏ t : ZMod m, w (c t) =
      (∏ t ∈ A, w (c t)) * (∏ t ∈ B, w (c t)) * w (c mid) := by
    rw [← huniv, Finset.prod_union hdM, Finset.prod_union hdAB, Finset.prod_singleton]
  rw [hL, hR, hfull]
  ring

private lemma adj_leftHalfOdd_add_rightHalfOdd {m h : ℕ} [NeZero m]
    (hm : m = 2 * h + 1) {α : Type*} [DecidableEq α]
    {c : ZMod m → α} (hne : c (-1) ≠ c 0) :
    2 * adjCount c + 2 ≤ adjCount (leftHalfOdd h c) + adjCount (rightHalfOdd h c) := by
  set EA : Finset (ZMod m) := Finset.univ.filter fun t : ZMod m ↦ t.val < h
  set EB : Finset (ZMod m) := Finset.univ.filter fun t : ZMod m ↦ h ≤ t.val ∧ t.val + 1 < m
  set wrap : ZMod m := -1
  have hwrap_val : wrap.val = 2 * h := by rw [zmod_neg_one_val]; omega
  have hpart : ∀ f : ZMod m → α,
      adjCount f =
        (EA.filter fun t ↦ f t = f (t + 1)).card +
        (EB.filter fun t ↦ f t = f (t + 1)).card +
        (if f wrap = f (wrap + 1) then 1 else 0) := fun f ↦ by
    have huniv : (Finset.univ : Finset (ZMod m)) = EA ∪ EB ∪ {wrap} := by
      ext t
      have ht : t.val < m := ZMod.val_lt t
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff, EA, EB]
      by_cases h1 : t.val < h
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : t.val + 1 < m
        · exact Or.inl (Or.inr ⟨by omega, h2⟩)
        · exact Or.inr ((ZMod.val_injective m) (by rw [hwrap_val]; omega))
    have hd1 : Disjoint EA EB := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hd2 : Disjoint (EA ∪ EB) {wrap} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union]
      rintro (h1 | h1) <;> simp only [EA, EB, Finset.mem_filter] at h1 <;> omega
    unfold adjCount
    rw [huniv, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd2)),
      Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd1))]
    simp only [Finset.filter_singleton]
    split_ifs <;> simp
  have hc_wrap : ¬ c wrap = c (wrap + 1) := by
    have hw : wrap + 1 = 0 := by simp [wrap]
    rw [hw]; exact hne
  have hL_wrap : leftHalfOdd h c wrap = leftHalfOdd h c (wrap + 1) := by
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · have hw1 : wrap + 1 = wrap := by
        apply ZMod.val_injective m
        have hlt1 := ZMod.val_lt (wrap + 1)
        have hlt2 := ZMod.val_lt wrap
        omega
      rw [hw1]
    · have h0 : wrap + 1 = 0 := by simp [wrap]
      have h0_le : (0 : ZMod m).val ≤ h := by simp
      unfold leftHalfOdd
      rw [h0]
      simp only [show ¬ wrap.val ≤ h by omega, h0_le, ↓reduceIte]
      congr 1; simp [wrap]
  have hR_wrap : rightHalfOdd h c wrap = rightHalfOdd h c (wrap + 1) := by
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · have hw1 : wrap + 1 = wrap := by
        apply ZMod.val_injective m
        have hlt1 := ZMod.val_lt (wrap + 1)
        have hlt2 := ZMod.val_lt wrap
        omega
      rw [hw1]
    · have h0 : wrap + 1 = 0 := by simp [wrap]
      have h0_lt : (0 : ZMod m).val < h := by simp [hh]
      unfold rightHalfOdd
      rw [h0]
      simp only [show ¬ wrap.val < h by omega, h0_lt, ↓reduceIte]
      congr 1; simp [wrap]
  have hLA : (EA.filter fun t ↦ leftHalfOdd h c t = leftHalfOdd h c (t + 1)).card =
      (EA.filter fun t ↦ c t = c (t + 1)).card := by
    congr 1; ext t
    simp only [Finset.mem_filter, EA, Finset.mem_univ, true_and]
    refine and_congr_right fun ht ↦ ?_
    have ht1 : (t + 1).val ≤ h := by rw [zmod_add_one_val_of_lt (by omega)]; omega
    simp [leftHalfOdd, show t.val ≤ h by omega, ht1]
  have hLB : (EB.filter fun t ↦ leftHalfOdd h c t = leftHalfOdd h c (t + 1)).card =
      (EA.filter fun t ↦ c t = c (t + 1)).card := by
    refine Finset.card_bij (fun t _ ↦ -(t + 1) - 1) ?_ ?_ ?_
    · intro t ht
      obtain ⟨htB, heq⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht1, ht2⟩ := (Finset.mem_filter.mp htB).2
      have htv1 : (t + 1).val = t.val + 1 := zmod_add_one_val_of_lt ht2
      have hval : (-(t + 1) - 1 : ZMod m).val = m - 1 - (t.val + 1) := by
        rw [zmod_neg_sub_one_val, htv1]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
      have hstep : -(t + 1) - 1 + 1 = -t - 1 := by ring
      rw [hstep]
      by_cases hth : t.val = h
      · have hmidt : -t - 1 = t := by
          apply ZMod.val_injective m; rw [zmod_neg_sub_one_val]; omega
        simp only [leftHalfOdd, show t.val ≤ h by omega, show ¬ (t + 1).val ≤ h by omega,
          ↓reduceIte] at heq
        rw [hmidt]; exact heq.symm
      · simp only [leftHalfOdd, show ¬ t.val ≤ h by omega, show ¬ (t + 1).val ≤ h by omega,
          ↓reduceIte] at heq
        exact heq.symm
    · intro a _ b _ hab; linear_combination -hab
    · intro u hu
      obtain ⟨huA, heq⟩ := Finset.mem_filter.mp hu
      have huv : u.val < h := (Finset.mem_filter.mp huA).2
      set t : ZMod m := -(u + 1) - 1
      have hu1v : (u + 1).val = u.val + 1 := zmod_add_one_val_of_lt (by omega)
      have htv : t.val = m - 1 - (u.val + 1) := by
        dsimp [t]; rw [zmod_neg_sub_one_val, hu1v]
      have htB : t ∈ EB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
      have ht1v : (t + 1).val = t.val + 1 := zmod_add_one_val_of_lt (by omega)
      have hback : -(t + 1) - 1 = u := by dsimp [t]; ring
      have ht_refl : -t - 1 = u + 1 := by dsimp [t]; ring
      refine ⟨t, Finset.mem_filter.mpr ⟨htB, ?_⟩, hback⟩
      by_cases hth : t.val = h
      · have hmidt : t = u + 1 := by
          apply ZMod.val_injective m; rw [hu1v]; omega
        rw [leftHalfOdd, leftHalfOdd]
        simp only [show t.val ≤ h by omega, show ¬ (t + 1).val ≤ h by omega, ↓reduceIte]
        rw [hback, hmidt]
        exact heq.symm
      · simp only [leftHalfOdd, show ¬ t.val ≤ h by omega, show ¬ (t + 1).val ≤ h by omega,
          ↓reduceIte, ht_refl, hback]
        exact heq.symm
  have hRB : (EB.filter fun t ↦ rightHalfOdd h c t = rightHalfOdd h c (t + 1)).card =
      (EB.filter fun t ↦ c t = c (t + 1)).card := by
    congr 1; ext t
    simp only [Finset.mem_filter, EB, Finset.mem_univ, true_and]
    refine and_congr_right fun ⟨ht1, ht2⟩ ↦ ?_
    have htv1 : (t + 1).val = t.val + 1 := zmod_add_one_val_of_lt ht2
    simp [rightHalfOdd, show ¬ t.val < h by omega, show ¬ (t + 1).val < h by omega]
  have hRA : (EA.filter fun t ↦ rightHalfOdd h c t = rightHalfOdd h c (t + 1)).card =
      (EB.filter fun t ↦ c t = c (t + 1)).card := by
    refine Finset.card_bij (fun t _ ↦ -(t + 1) - 1) ?_ ?_ ?_
    · intro t ht
      obtain ⟨htA, heq⟩ := Finset.mem_filter.mp ht
      have htv : t.val < h := (Finset.mem_filter.mp htA).2
      have htv1 : (t + 1).val = t.val + 1 := zmod_add_one_val_of_lt (by omega)
      have hval : (-(t + 1) - 1 : ZMod m).val = m - 1 - (t.val + 1) := by
        rw [zmod_neg_sub_one_val, htv1]
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, ?_⟩
      have hstep : -(t + 1) - 1 + 1 = -t - 1 := by ring
      rw [hstep]
      by_cases hth : t.val + 1 = h
      · have hmidt : -(t + 1) - 1 = t + 1 := by
          apply ZMod.val_injective m; rw [zmod_neg_sub_one_val, htv1]; omega
        simp only [rightHalfOdd, htv, show ¬ (t + 1).val < h by omega, ↓reduceIte] at heq
        rw [hmidt]; exact heq.symm
      · simp only [rightHalfOdd, htv, show (t + 1).val < h by omega, ↓reduceIte] at heq
        exact heq.symm
    · intro a _ b _ hab; linear_combination -hab
    · intro u hu
      obtain ⟨huB, heq⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu1, hu2⟩ := (Finset.mem_filter.mp huB).2
      set t : ZMod m := -(u + 1) - 1
      have hu1v : (u + 1).val = u.val + 1 := zmod_add_one_val_of_lt hu2
      have htv : t.val = m - 1 - (u.val + 1) := by
        dsimp [t]; rw [zmod_neg_sub_one_val, hu1v]
      have htA : t ∈ EA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have ht1v : (t + 1).val = t.val + 1 := zmod_add_one_val_of_lt (by omega)
      have hback : -(t + 1) - 1 = u := by dsimp [t]; ring
      have ht_refl : -t - 1 = u + 1 := by dsimp [t]; ring
      refine ⟨t, Finset.mem_filter.mpr ⟨htA, ?_⟩, hback⟩
      by_cases hth : u.val = h
      · have hmidt : t + 1 = u := by
          apply ZMod.val_injective m; rw [ht1v]; omega
        rw [rightHalfOdd, rightHalfOdd]
        simp only [show t.val < h by omega, show ¬ (t + 1).val < h by omega, ↓reduceIte]
        rw [ht_refl, hmidt]
        exact heq.symm
      · simp only [rightHalfOdd, show t.val < h by omega, show (t + 1).val < h by omega,
          ↓reduceIte, ht_refl, hback]
        exact heq.symm
  rw [hpart c, hpart (leftHalfOdd h c), hpart (rightHalfOdd h c), hLA, hLB, hRA, hRB]
  simp only [hc_wrap, hL_wrap, hR_wrap, ↓reduceIte]
  omega

private lemma fils_cycle_chessboard_abstract {m : ℕ} [NeZero m] {α : Type*}
    [Finite α] [DecidableEq α] (E : (ZMod m → α) → ℝ)
    (hE_pos : ∀ c, 0 < E c)
    (hE_rot : ∀ (c : ZMod m → α) (s : ZMod m), E (fun t ↦ c (t + s)) = E c)
    (hsplit : ∀ c : ZMod m → α, c (-1) ≠ c 0 →
      ∃ c₁ c₂ : ZMod m → α,
        E c ^ 2 ≤ E c₁ * E c₂ ∧
        (∏ t : ZMod m, E (fun _ ↦ c₁ t)) * (∏ t : ZMod m, E (fun _ ↦ c₂ t)) =
          (∏ t : ZMod m, E (fun _ ↦ c t)) ^ 2 ∧
        2 * adjCount c + 2 ≤ adjCount c₁ + adjCount c₂)
    (c₀ : ZMod m → α) :
    E c₀ ^ m ≤ ∏ t : ZMod m, E (fun _ ↦ c₀ t) := by
  let _ : Fintype α := Fintype.ofFinite α
  let Φ : (ZMod m → α) → ℝ := fun c ↦ E c ^ m / ∏ t : ZMod m, E (fun _ ↦ c t)
  have hden_pos : ∀ c : ZMod m → α, 0 < ∏ t : ZMod m, E (fun _ ↦ c t) :=
    fun c ↦ Finset.prod_pos fun t _ ↦ hE_pos _
  have hΦ_pos : ∀ c : ZMod m → α, 0 < Φ c := fun c ↦ div_pos (pow_pos (hE_pos c) m) (hden_pos c)
  have hΦ_rot : ∀ (c : ZMod m → α) (s : ZMod m), Φ (fun t ↦ c (t + s)) = Φ c := fun c s ↦ by
    dsimp only [Φ]
    rw [hE_rot c s]
    congr 1
    exact Fintype.prod_equiv (Equiv.addRight s) _ _ fun _ ↦ rfl
  have hne_univ : (Finset.univ : Finset (ZMod m → α)).Nonempty := ⟨c₀, Finset.mem_univ c₀⟩
  obtain ⟨c_max, _, hmax⟩ := Finset.exists_max_image Finset.univ Φ hne_univ
  set M_Φ : ℝ := Φ c_max
  set S_max : Finset (ZMod m → α) := Finset.univ.filter fun c ↦ Φ c = M_Φ
  have hS_ne : S_max.Nonempty := ⟨c_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨c_star, hc_star_mem, hc_star_adj⟩ := Finset.exists_max_image S_max adjCount hS_ne
  have hc_star_Φ : Φ c_star = M_Φ := (Finset.mem_filter.mp hc_star_mem).2
  have hconst : ∀ t : ZMod m, c_star t = c_star 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s, hs_ne⟩ := exists_nonmatching_edge_of_nonconst hnot
    let c_rot : ZMod m → α := fun t ↦ c_star (t + s)
    have hrot_ne : c_rot (-1) ≠ c_rot 0 := by
      dsimp only [c_rot]
      have h1 : (-1 : ZMod m) + s = s - 1 := by ring
      have h2 : (0 : ZMod m) + s = s := zero_add s
      rw [h1, h2]
      exact hs_ne
    have hrot_Φ : Φ c_rot = M_Φ := (hΦ_rot c_star s).trans hc_star_Φ
    have hrot_adj : adjCount c_rot = adjCount c_star := by
      unfold adjCount
      refine Finset.card_bij (fun t _ ↦ t + s) ?_ ?_ ?_
      · intro t ht
        have heq : c_star (t + s) = c_star (t + 1 + s) := (Finset.mem_filter.mp ht).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hrew : t + s + 1 = t + 1 + s := by ring
        rw [hrew]; exact heq
      · intro a _ b _ hab; linear_combination hab
      · intro u hu
        have heq : c_star u = c_star (u + 1) := (Finset.mem_filter.mp hu).2
        refine ⟨u - s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
        dsimp only [c_rot]
        have h1 : u - s + s = u := by ring
        have h2 : u - s + 1 + s = u + 1 := by ring
        rw [h1, h2]; exact heq
    obtain ⟨c₁, c₂, hcs, hprod_eq, hadj⟩ := hsplit c_rot hrot_ne
    have hΦ_cs : Φ c_rot ^ 2 ≤ Φ c₁ * Φ c₂ := by
      dsimp only [Φ]
      rw [div_pow, div_mul_div_comm, ← hprod_eq]
      refine div_le_div_of_nonneg_right ?_ (mul_pos (hden_pos c₁) (hden_pos c₂)).le
      rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) hcs m
    have h1_le : Φ c₁ ≤ M_Φ := hmax c₁ (Finset.mem_univ _)
    have h2_le : Φ c₂ ≤ M_Φ := hmax c₂ (Finset.mem_univ _)
    have hM_pos : 0 < M_Φ := hc_star_Φ ▸ hΦ_pos c_star
    have h1_eq : Φ c₁ = M_Φ := by
      nlinarith [hΦ_pos c₁, hΦ_pos c₂, hrot_Φ]
    have h2_eq : Φ c₂ = M_Φ := by
      nlinarith [hΦ_pos c₁, hΦ_pos c₂, hrot_Φ]
    have hc₁_mem : c₁ ∈ S_max := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1_eq⟩
    have hc₂_mem : c₂ ∈ S_max := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2_eq⟩
    have ha₁ : adjCount c₁ ≤ adjCount c_star := hc_star_adj c₁ hc₁_mem
    have ha₂ : adjCount c₂ ≤ adjCount c_star := hc_star_adj c₂ hc₂_mem
    omega
  have hM_eq1 : M_Φ = 1 := by
    rw [← hc_star_Φ]
    dsimp only [Φ]
    have hc_eq : c_star = fun _ ↦ c_star 0 := funext hconst
    rw [hc_eq]
    have hden : ∏ _t : ZMod m, E (fun _ ↦ c_star 0) = E (fun _ ↦ c_star 0) ^ m := by
      rw [Finset.prod_const, Finset.card_univ, ZMod.card]
    rw [hden, div_self (pow_pos (hE_pos _) m).ne']
  have hle1 : Φ c₀ ≤ 1 := (hmax c₀ (Finset.mem_univ _)).trans_eq hM_eq1
  exact (div_le_one (hden_pos c₀)).mp hle1

private lemma fils_cycle_chessboard_even {m n : ℕ} [NeZero m] (hm : m = 2 * n) (hn : 0 < n)
    {α : Type*} [Finite α] (E : (ZMod m → α) → ℝ)
    (hE_pos : ∀ c, 0 < E c)
    (hE_rot : ∀ (c : ZMod m → α) (s : ZMod m), E (fun t ↦ c (t + s)) = E c)
    (hE_cs : ∀ c : ZMod m → α, E c ^ 2 ≤ E (leftHalfEven n c) * E (rightHalfEven n c))
    (c₀ : ZMod m → α) :
    E c₀ ^ m ≤ ∏ t : ZMod m, E (fun _ ↦ c₀ t) := by
  classical
  exact fils_cycle_chessboard_abstract E hE_pos hE_rot
    (fun c hne ↦ ⟨leftHalfEven n c, rightHalfEven n c, hE_cs c,
      prod_leftHalfEven_mul_rightHalfEven hm (fun a ↦ E fun _ ↦ a) c,
      adj_leftHalfEven_add_rightHalfEven hm hn hne⟩) c₀

private lemma fils_cycle_chessboard_odd {m h : ℕ} [NeZero m] (hm : m = 2 * h + 1)
    {α : Type*} [Finite α] (E : (ZMod m → α) → ℝ)
    (hE_pos : ∀ c, 0 < E c)
    (hE_rot : ∀ (c : ZMod m → α) (s : ZMod m), E (fun t ↦ c (t + s)) = E c)
    (hE_cs : ∀ c : ZMod m → α, E c ^ 2 ≤ E (leftHalfOdd h c) * E (rightHalfOdd h c))
    (c₀ : ZMod m → α) :
    E c₀ ^ m ≤ ∏ t : ZMod m, E (fun _ ↦ c₀ t) := by
  classical
  exact fils_cycle_chessboard_abstract E hE_pos hE_rot
    (fun c hne ↦ ⟨leftHalfOdd h c, rightHalfOdd h c, hE_cs c,
      prod_leftHalfOdd_mul_rightHalfOdd hm (fun a ↦ E fun _ ↦ a) c,
      adj_leftHalfOdd_add_rightHalfOdd hm hne⟩) c₀

end CycleFILS

section AxisMultiChessboard

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma ymExpect4D_pos_of_cont_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {F : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hF_pos : ∀ U, 0 < F U) :
    0 < ymExpect4D G s β N F := by
  have hne : (Set.univ : Set (Link4D N → G)).Nonempty := ⟨fun _ ↦ 1, Set.mem_univ _⟩
  obtain ⟨U₀, -, hmin⟩ := isCompact_univ.exists_isMinOn hne hF.continuousOn
  have hm_pos : 0 < F U₀ := hF_pos U₀
  have hZ_pos : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  have hB_cont := continuous_wilsonBoltzmann4D G (N := N) hs β
  have hint_m : Integrable (fun U ↦ wilsonBoltzmann4D s β U * F U₀) (linkHaar4D G N) :=
    (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_F : Integrable (fun U ↦ wilsonBoltzmann4D s β U * F U) (linkHaar4D G N) :=
    (hB_cont.mul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono : F U₀ * wilsonPartition4D G s β N ≤
      ∫ U, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G N) := by
    have hconst : ∫ U, wilsonBoltzmann4D s β U * F U₀ ∂(linkHaar4D G N) =
        F U₀ * wilsonPartition4D G s β N := by
      rw [integral_mul_const, mul_comm]; rfl
    rw [← hconst]
    exact integral_mono hint_m hint_F fun U ↦
      mul_le_mul_of_nonneg_left (hmin (Set.mem_univ U)) (wilsonBoltzmann4D_pos s β U).le
  unfold ymExpect4D
  exact lt_of_lt_of_le hm_pos ((le_div_iff₀ hZ_pos).mpr hmono)

/-- **SCHF1a (`ymExpect4D_even_slab_multi_axis0`):**
    1D FILS multi-function chessboard along a slab axis `N 0 = 2 * n` (`n ≥ 1`):
    for any finite family of strictly positive, continuous, shift/reflection-covariant slab
    observables `f : α → (Link4D N → G) → ZMod (N 0) → ℝ` supported outside the negative half for
    `t.val < n`,
    `(E[∏ t, f (c t) U t]) ^ (2 * n) ≤ ∏ t, E[∏ u, f (c t) U u]`. -/
theorem ymExpect4D_even_slab_multi_axis0 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {α : Type*} [Finite α]
    (f : α → (Link4D N → G) → ZMod (N 0) → ℝ)
    (hf_cont : ∀ a t, Continuous fun U ↦ f a U t)
    (hf_pos : ∀ a U t, 0 < f a U t)
    (hf_supp : ∀ a (t : ℕ), t < n → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      f a U (t : ZMod (N 0)) = f a V (t : ZMod (N 0)))
    (hf_refl : ∀ a U t, f a (reflLinkConfig0 U) t = f a U (-t - 1))
    (hf_shift : ∀ a U (j : ℤ) t, f a (shift0Conf j U) t = f a U (t + (j : ZMod (N 0))))
    (c : ZMod (N 0) → α) :
    (ymExpect4D G s β N (fun U ↦ ∏ t : ZMod (N 0), f (c t) U t)) ^ (2 * n) ≤
      ∏ t : ZMod (N 0), ymExpect4D G s β N (fun U ↦ ∏ u : ZMod (N 0), f (c t) U u) := by
  let E : (ZMod (N 0) → α) → ℝ :=
    fun d ↦ ymExpect4D G s β N fun U ↦ ∏ t : ZMod (N 0), f (d t) U t
  have hE_pos : ∀ d, 0 < E d := fun d ↦
    ymExpect4D_pos_of_cont_pos hs β (continuous_finsetProd _ fun t _ ↦ hf_cont (d t) t)
      fun U ↦ Finset.prod_pos fun t _ ↦ hf_pos (d t) U t
  have hE_rot : ∀ (d : ZMod (N 0) → α) (r : ZMod (N 0)), E (fun t ↦ d (t + r)) = E d := by
    intro d r
    dsimp only [E]
    rw [← ymExpect4D_shift0Conf G s β N ((r.val : ℕ) : ℤ)]
    congr 1
    funext U
    have hrew : ∀ t : ZMod (N 0),
        f (d (t + r)) (shift0Conf ((r.val : ℕ) : ℤ) U) t = f (d (t + r)) U (t + r) := fun t ↦ by
      rw [hf_shift, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp_rw [hrew]
    exact Fintype.prod_equiv (Equiv.addRight r) _ _ fun _ ↦ rfl
  have hE_cs : ∀ d : ZMod (N 0) → α,
      E d ^ 2 ≤ E (leftHalfEven n d) * E (rightHalfEven n d) := by
    intro d
    set A : Finset (ZMod (N 0)) := Finset.univ.filter fun t : ZMod (N 0) ↦ t.val < n
    set B : Finset (ZMod (N 0)) := Finset.univ.filter fun t : ZMod (N 0) ↦ ¬ t.val < n
    have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hAB_union : A ∪ B = Finset.univ := Finset.filter_union_filter_not_eq _ _
    let FL : (Link4D N → G) → ℝ := fun U ↦ ∏ t ∈ A, f (d t) U t
    let FR : (Link4D N → G) → ℝ := fun U ↦ ∏ t ∈ A, f (d (-t - 1)) U t
    have hFL_cont : Continuous FL := continuous_finsetProd _ fun t _ ↦ hf_cont _ t
    have hFR_cont : Continuous FR := continuous_finsetProd _ fun t _ ↦ hf_cont _ t
    have hFL_supp : ∀ U V : Link4D N → G,
        (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → FL U = FL V := fun U V hUV ↦ by
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      have htv : t.val < n := (Finset.mem_filter.mp ht).2
      have h := hf_supp (d t) t.val htv U V hUV
      rwa [ZMod.natCast_zmod_val] at h
    have hFR_supp : ∀ U V : Link4D N → G,
        (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → FR U = FR V := fun U V hUV ↦ by
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      have htv : t.val < n := (Finset.mem_filter.mp ht).2
      have h := hf_supp (d (-t - 1)) t.val htv U V hUV
      rwa [ZMod.natCast_zmod_val] at h
    have hbij : ∀ (g : ZMod (N 0) → ℝ), ∏ t ∈ A, g (-t - 1) = ∏ u ∈ B, g u := fun g ↦ by
      refine Finset.prod_bij (fun t _ ↦ -t - 1) ?_ ?_ ?_ ?_
      · intro t ht
        have htv : t.val < n := (Finset.mem_filter.mp ht).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [zmod_neg_sub_one_val]; omega
      · intro a _ b _ hab; linear_combination -hab
      · intro u hu
        have huv : ¬ u.val < n := (Finset.mem_filter.mp hu).2
        have hlt : u.val < N 0 := ZMod.val_lt u
        refine ⟨-u - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
        rw [zmod_neg_sub_one_val]; omega
      · intro _ _; rfl
    have hcs := site_refl_schwarz hN0 hn hs hs_conj hs_inv β hFR_cont hFL_cont hFR_supp hFL_supp
    have hRL : ∀ U, FR (reflLinkConfig0 U) * FL U = ∏ t : ZMod (N 0), f (d t) U t := fun U ↦ by
      have h1 : FR (reflLinkConfig0 U) = ∏ u ∈ B, f (d u) U u := by
        dsimp only [FR]
        simp_rw [hf_refl]
        exact hbij fun u ↦ f (d u) U u
      rw [h1, mul_comm]
      dsimp only [FL]
      rw [← Finset.prod_union hAB_disj, hAB_union]
    have hLL : ∀ U, FL (reflLinkConfig0 U) * FL U =
        ∏ t : ZMod (N 0), f (leftHalfEven n d t) U t := fun U ↦ by
      have h1 : FL (reflLinkConfig0 U) = ∏ u ∈ B, f (d (-u - 1)) U u := by
        dsimp only [FL]
        simp_rw [hf_refl]
        have hrew : ∀ t ∈ A, f (d t) U (-t - 1) = f (d (-(-t - 1) - 1)) U (-t - 1) := fun t _ ↦ by
          have hi : -(-t - 1) - 1 = t := by ring
          rw [hi]
        rw [Finset.prod_congr rfl hrew]
        exact hbij fun u ↦ f (d (-u - 1)) U u
      rw [h1, mul_comm, ← hAB_union, Finset.prod_union hAB_disj]
      congr 1
      · exact Finset.prod_congr rfl fun t ht ↦ by simp [leftHalfEven, (Finset.mem_filter.mp ht).2]
      · exact Finset.prod_congr rfl fun t ht ↦ by simp [leftHalfEven, (Finset.mem_filter.mp ht).2]
    have hRR : ∀ U, FR (reflLinkConfig0 U) * FR U =
        ∏ t : ZMod (N 0), f (rightHalfEven n d t) U t := fun U ↦ by
      have h1 : FR (reflLinkConfig0 U) = ∏ u ∈ B, f (d u) U u := by
        dsimp only [FR]; simp_rw [hf_refl]; exact hbij fun u ↦ f (d u) U u
      rw [h1, mul_comm, ← hAB_union, Finset.prod_union hAB_disj]
      congr 1
      · exact Finset.prod_congr rfl fun t ht ↦ by simp [rightHalfEven, (Finset.mem_filter.mp ht).2]
      · exact Finset.prod_congr rfl fun t ht ↦ by simp [rightHalfEven, (Finset.mem_filter.mp ht).2]
    have h1 : (fun U ↦ FR (reflLinkConfig0 U) * FL U) = fun U ↦ ∏ t : ZMod (N 0), f (d t) U t :=
      funext hRL
    have h2 : (fun U ↦ FL (reflLinkConfig0 U) * FL U) =
        fun U ↦ ∏ t : ZMod (N 0), f (leftHalfEven n d t) U t := funext hLL
    have h3 : (fun U ↦ FR (reflLinkConfig0 U) * FR U) =
        fun U ↦ ∏ t : ZMod (N 0), f (rightHalfEven n d t) U t := funext hRR
    rw [h1, h2, h3, mul_comm] at hcs
    exact hcs
  have hres := fils_cycle_chessboard_even hN0 hn E hE_pos hE_rot hE_cs c
  calc (ymExpect4D G s β N (fun U ↦ ∏ t : ZMod (N 0), f (c t) U t)) ^ (2 * n)
      = E c ^ N 0 := congrArg (E c ^ ·) hN0.symm
    _ ≤ ∏ t : ZMod (N 0), E (fun _ ↦ c t) := hres

/-- **SCHF1b (`ymExpect4D_even_odd_slice_multi_axis0`):**
    1D FILS multi-function chessboard along an odd-slice axis `N 0 = 2 * n` for **EVERY `n ≥ 1`**
    (both even `n = 2 * q` and odd `n = 2 * h + 1`, using `Real.sqrt` on the mirror-plane slice
    when `n` is odd):
    `(E[∏ k : ZMod n, f (c k) U (2 k + 1)]) ^ n ≤
      ∏ k : ZMod n, E[∏ j : ZMod n, f (c k) U (2 j + 1)]`. -/
theorem ymExpect4D_even_odd_slice_multi_axis0 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} [NeZero n] (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {α : Type*} [Finite α]
    (f : α → (Link4D N → G) → ZMod (N 0) → ℝ)
    (hf_cont : ∀ a t, Continuous fun U ↦ f a U t)
    (hf_pos : ∀ a U t, 0 < f a U t)
    (hf_supp : ∀ a (t : ℕ), t ≤ n → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      f a U (t : ZMod (N 0)) = f a V (t : ZMod (N 0)))
    (hf_refl : ∀ a U t, f a (reflLinkConfig0 U) t = f a U (-t))
    (hf_shift : ∀ a U (j : ℤ) t, f a (shift0Conf j U) t = f a U (t + (j : ZMod (N 0))))
    (c : ZMod n → α) :
    (ymExpect4D G s β N (fun U ↦
        ∏ k : ZMod n, f (c k) U ((2 * k.val + 1 : ℕ) : ZMod (N 0)))) ^ n ≤
      ∏ k : ZMod n, ymExpect4D G s β N (fun U ↦
        ∏ j : ZMod n, f (c k) U ((2 * j.val + 1 : ℕ) : ZMod (N 0))) := by
  let oddPt : ZMod n → ZMod (N 0) := fun k ↦ ((2 * k.val + 1 : ℕ) : ZMod (N 0))
  have hodd_neg : ∀ k : ZMod n, -oddPt k = oddPt (-k - 1) := fun k ↦ by
    dsimp only [oddPt]
    rw [zmod_neg_sub_one_val]
    have hk : k.val < n := ZMod.val_lt k
    have hnat : (2 * (n - 1 - k.val) + 1) + (2 * k.val + 1) = N 0 := by omega
    have hcast : ((2 * (n - 1 - k.val) + 1 : ℕ) : ZMod (N 0)) +
        ((2 * k.val + 1 : ℕ) : ZMod (N 0)) = 0 := by
      rw [← Nat.cast_add, hnat, ZMod.natCast_self]
    linear_combination -hcast
  have hodd_shift : ∀ (k r : ZMod n),
      oddPt k + ((2 * r.val : ℕ) : ZMod (N 0)) = oddPt (k + r) := fun k r ↦ by
    dsimp only [oddPt]
    have hk : k.val < n := ZMod.val_lt k
    have hr : r.val < n := ZMod.val_lt r
    have hkr_val : (k + r).val = (k.val + r.val) % n := ZMod.val_add k r
    rw [← Nat.cast_add, hkr_val]
    by_cases hlt : k.val + r.val < n
    · rw [Nat.mod_eq_of_lt hlt]
      congr 1; omega
    · have hmod : (k.val + r.val) % n = k.val + r.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hnat : 2 * k.val + 1 + 2 * r.val = (2 * (k.val + r.val - n) + 1) + N 0 := by omega
      rw [hnat, Nat.cast_add, ZMod.natCast_self, add_zero]
  let E : (ZMod n → α) → ℝ :=
    fun d ↦ ymExpect4D G s β N fun U ↦ ∏ k : ZMod n, f (d k) U (oddPt k)
  have hE_pos : ∀ d, 0 < E d := fun d ↦
    ymExpect4D_pos_of_cont_pos hs β (continuous_finsetProd _ fun k _ ↦ hf_cont (d k) (oddPt k))
      fun U ↦ Finset.prod_pos fun k _ ↦ hf_pos (d k) U (oddPt k)
  have hE_rot : ∀ (d : ZMod n → α) (r : ZMod n), E (fun k ↦ d (k + r)) = E d := by
    intro d r
    dsimp only [E]
    rw [← ymExpect4D_shift0Conf G s β N ((2 * r.val : ℕ) : ℤ)]
    congr 1; funext U
    have hrew : ∀ k : ZMod n,
        f (d (k + r)) (shift0Conf ((2 * r.val : ℕ) : ℤ) U) (oddPt k) =
          f (d (k + r)) U (oddPt (k + r)) := fun k ↦ by
      rw [hf_shift, Int.cast_natCast, hodd_shift]
    simp_rw [hrew]
    exact Fintype.prod_equiv (Equiv.addRight r) _ _ fun _ ↦ rfl
  rcases Nat.even_or_odd' n with ⟨q, hnq | hnq⟩
  · have hq_pos : 0 < q := by omega
    refine fils_cycle_chessboard_even hnq hq_pos E hE_pos hE_rot (fun d ↦ ?_) c
    set A : Finset (ZMod n) := Finset.univ.filter fun k : ZMod n ↦ k.val < q
    set B : Finset (ZMod n) := Finset.univ.filter fun k : ZMod n ↦ ¬ k.val < q
    have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hAB_union : A ∪ B = Finset.univ := Finset.filter_union_filter_not_eq _ _
    let FL : (Link4D N → G) → ℝ := fun U ↦ ∏ k ∈ A, f (d k) U (oddPt k)
    let FR : (Link4D N → G) → ℝ := fun U ↦ ∏ k ∈ A, f (d (-k - 1)) U (oddPt k)
    have hFL_cont : Continuous FL := continuous_finsetProd _ fun k _ ↦ hf_cont _ _
    have hFR_cont : Continuous FR := continuous_finsetProd _ fun k _ ↦ hf_cont _ _
    have hFL_supp : ∀ U V : Link4D N → G,
        (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → FL U = FL V := fun U V hUV ↦ by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkv : k.val < q := (Finset.mem_filter.mp hk).2
      exact hf_supp (d k) (2 * k.val + 1) (by omega) U V hUV
    have hFR_supp : ∀ U V : Link4D N → G,
        (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → FR U = FR V := fun U V hUV ↦ by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkv : k.val < q := (Finset.mem_filter.mp hk).2
      exact hf_supp (d (-k - 1)) (2 * k.val + 1) (by omega) U V hUV
    have hbij : ∀ (g : ZMod n → ℝ), ∏ k ∈ A, g (-k - 1) = ∏ u ∈ B, g u := fun g ↦ by
      refine Finset.prod_bij (fun k _ ↦ -k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        have hkv : k.val < q := (Finset.mem_filter.mp hk).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [zmod_neg_sub_one_val]; omega
      · intro a _ b _ hab; linear_combination -hab
      · intro u hu
        have huv : ¬ u.val < q := (Finset.mem_filter.mp hu).2
        have hlt : u.val < n := ZMod.val_lt u
        refine ⟨-u - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
        rw [zmod_neg_sub_one_val]; omega
      · intro _ _; rfl
    have hcs := site_refl_schwarz hN0 hn hs hs_conj hs_inv β hFR_cont hFL_cont hFR_supp hFL_supp
    have hRL : ∀ U, FR (reflLinkConfig0 U) * FL U = ∏ k : ZMod n, f (d k) U (oddPt k) :=
      fun U ↦ by
        have h1 : FR (reflLinkConfig0 U) = ∏ u ∈ B, f (d u) U (oddPt u) := by
          dsimp only [FR]; simp_rw [hf_refl, hodd_neg]
          exact hbij fun u ↦ f (d u) U (oddPt u)
        rw [h1, mul_comm]
        dsimp only [FL]
        rw [← Finset.prod_union hAB_disj, hAB_union]
    have hLL : ∀ U, FL (reflLinkConfig0 U) * FL U =
        ∏ k : ZMod n, f (leftHalfEven q d k) U (oddPt k) := fun U ↦ by
      have h1 : FL (reflLinkConfig0 U) = ∏ u ∈ B, f (d (-u - 1)) U (oddPt u) := by
        dsimp only [FL]; simp_rw [hf_refl, hodd_neg]
        have hrew : ∀ k ∈ A, f (d k) U (oddPt (-k - 1)) =
            f (d (-(-k - 1) - 1)) U (oddPt (-k - 1)) := fun k _ ↦ by
          have hi : -(-k - 1) - 1 = k := by ring
          rw [hi]
        rw [Finset.prod_congr rfl hrew]
        exact hbij fun u ↦ f (d (-u - 1)) U (oddPt u)
      rw [h1, mul_comm, ← hAB_union, Finset.prod_union hAB_disj]
      congr 1
      · exact Finset.prod_congr rfl fun k hk ↦ by simp [leftHalfEven, (Finset.mem_filter.mp hk).2]
      · exact Finset.prod_congr rfl fun k hk ↦ by simp [leftHalfEven, (Finset.mem_filter.mp hk).2]
    have hRR : ∀ U, FR (reflLinkConfig0 U) * FR U =
        ∏ k : ZMod n, f (rightHalfEven q d k) U (oddPt k) := fun U ↦ by
      have h1 : FR (reflLinkConfig0 U) = ∏ u ∈ B, f (d u) U (oddPt u) := by
        dsimp only [FR]; simp_rw [hf_refl, hodd_neg]; exact hbij fun u ↦ f (d u) U (oddPt u)
      rw [h1, mul_comm, ← hAB_union, Finset.prod_union hAB_disj]
      congr 1
      · exact Finset.prod_congr rfl fun k hk ↦ by simp [rightHalfEven, (Finset.mem_filter.mp hk).2]
      · exact Finset.prod_congr rfl fun k hk ↦ by simp [rightHalfEven, (Finset.mem_filter.mp hk).2]
    have e1 : (fun U ↦ FR (reflLinkConfig0 U) * FL U) =
        fun U ↦ ∏ k : ZMod n, f (d k) U (oddPt k) := funext hRL
    have e2 : (fun U ↦ FL (reflLinkConfig0 U) * FL U) =
        fun U ↦ ∏ k : ZMod n, f (leftHalfEven q d k) U (oddPt k) := funext hLL
    have e3 : (fun U ↦ FR (reflLinkConfig0 U) * FR U) =
        fun U ↦ ∏ k : ZMod n, f (rightHalfEven q d k) U (oddPt k) := funext hRR
    rw [e1, e2, e3, mul_comm] at hcs
    exact hcs
  · refine fils_cycle_chessboard_odd hnq E hE_pos hE_rot (fun d ↦ ?_) c
    set A : Finset (ZMod n) := Finset.univ.filter fun k : ZMod n ↦ k.val < q
    set B : Finset (ZMod n) := Finset.univ.filter fun k : ZMod n ↦ q < k.val
    set mid : ZMod n := (q : ZMod n)
    have hmid_val : mid.val = q := ZMod.val_natCast_of_lt (by omega)
    have hmid_neg : -mid - 1 = mid := by
      apply ZMod.val_injective n; rw [zmod_neg_sub_one_val, hmid_val]; omega
    have hmid_odd_neg : -oddPt mid = oddPt mid := by rw [hodd_neg, hmid_neg]
    have hdAB : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hdM : Disjoint (A ∪ B) {mid} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union]
      rintro (h1 | h1) <;> simp only [A, B, Finset.mem_filter] at h1 <;> omega
    have huniv : A ∪ B ∪ {mid} = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ,
        true_and, iff_true, A, B]
      rcases lt_trichotomy k.val q with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inr ((ZMod.val_injective n) (by rw [h2, hmid_val]))
      · exact Or.inl (Or.inr h3)
    let FL : (Link4D N → G) → ℝ :=
      fun U ↦ Real.sqrt (f (d mid) U (oddPt mid)) * ∏ k ∈ A, f (d k) U (oddPt k)
    let FR : (Link4D N → G) → ℝ :=
      fun U ↦ Real.sqrt (f (d mid) U (oddPt mid)) * ∏ k ∈ A, f (d (-k - 1)) U (oddPt k)
    have hFL_cont : Continuous FL :=
      (Real.continuous_sqrt.comp (hf_cont _ _)).mul (continuous_finsetProd _ fun k _ ↦ hf_cont _ _)
    have hFR_cont : Continuous FR :=
      (Real.continuous_sqrt.comp (hf_cont _ _)).mul (continuous_finsetProd _ fun k _ ↦ hf_cont _ _)
    have hFL_supp : ∀ U V : Link4D N → G,
        (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → FL U = FL V := fun U V hUV ↦ by
      dsimp only [FL]
      have hm_eq := hf_supp (d mid) (2 * mid.val + 1) (by omega) U V hUV
      rw [show oddPt mid = ((2 * mid.val + 1 : ℕ) : ZMod (N 0)) from rfl, hm_eq]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkv : k.val < q := (Finset.mem_filter.mp hk).2
      exact hf_supp (d k) (2 * k.val + 1) (by omega) U V hUV
    have hFR_supp : ∀ U V : Link4D N → G,
        (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → FR U = FR V := fun U V hUV ↦ by
      dsimp only [FR]
      have hm_eq := hf_supp (d mid) (2 * mid.val + 1) (by omega) U V hUV
      rw [show oddPt mid = ((2 * mid.val + 1 : ℕ) : ZMod (N 0)) from rfl, hm_eq]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkv : k.val < q := (Finset.mem_filter.mp hk).2
      exact hf_supp (d (-k - 1)) (2 * k.val + 1) (by omega) U V hUV
    have hbij : ∀ (g : ZMod n → ℝ), ∏ k ∈ A, g (-k - 1) = ∏ u ∈ B, g u := fun g ↦ by
      refine Finset.prod_bij (fun k _ ↦ -k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        have hkv : k.val < q := (Finset.mem_filter.mp hk).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [zmod_neg_sub_one_val]; omega
      · intro a _ b _ hab; linear_combination -hab
      · intro u hu
        have huv : q < u.val := (Finset.mem_filter.mp hu).2
        have hlt : u.val < n := ZMod.val_lt u
        refine ⟨-u - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
        rw [zmod_neg_sub_one_val]; omega
      · intro _ _; rfl
    have hcs := site_refl_schwarz hN0 hn hs hs_conj hs_inv β hFR_cont hFL_cont hFR_supp hFL_supp
    have hsq : ∀ U, Real.sqrt (f (d mid) U (oddPt mid)) * Real.sqrt (f (d mid) U (oddPt mid)) =
        f (d mid) U (oddPt mid) := fun U ↦ Real.mul_self_sqrt (hf_pos _ U _).le
    have hRL : ∀ U, FR (reflLinkConfig0 U) * FL U = ∏ k : ZMod n, f (d k) U (oddPt k) :=
      fun U ↦ by
        dsimp only [FR, FL]
        simp_rw [hf_refl, hmid_odd_neg, hodd_neg]
        rw [hbij fun u ↦ f (d u) U (oddPt u)]
        rw [← huniv, Finset.prod_union hdM, Finset.prod_union hdAB, Finset.prod_singleton]
        linear_combination ((∏ u ∈ B, f (d u) U (oddPt u)) *
          (∏ k ∈ A, f (d k) U (oddPt k))) * hsq U
    have hLL : ∀ U, FL (reflLinkConfig0 U) * FL U =
        ∏ k : ZMod n, f (leftHalfOdd q d k) U (oddPt k) := fun U ↦ by
      dsimp only [FL]
      simp_rw [hf_refl, hmid_odd_neg, hodd_neg]
      have hrew : ∀ k ∈ A, f (d k) U (oddPt (-k - 1)) =
          f (d (-(-k - 1) - 1)) U (oddPt (-k - 1)) := fun k _ ↦ by
        have hi : -(-k - 1) - 1 = k := by ring
        rw [hi]
      rw [Finset.prod_congr rfl hrew, hbij fun u ↦ f (d (-u - 1)) U (oddPt u)]
      rw [← huniv, Finset.prod_union hdM, Finset.prod_union hdAB, Finset.prod_singleton]
      have hA : ∏ k ∈ A, f (leftHalfOdd q d k) U (oddPt k) = ∏ k ∈ A, f (d k) U (oddPt k) :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hkv : k.val < q := (Finset.mem_filter.mp hk).2
          simp [leftHalfOdd, show k.val ≤ q by omega]
      have hB : ∏ k ∈ B, f (leftHalfOdd q d k) U (oddPt k) =
          ∏ k ∈ B, f (d (-k - 1)) U (oddPt k) :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hkv : q < k.val := (Finset.mem_filter.mp hk).2
          simp [leftHalfOdd, show ¬ k.val ≤ q by omega]
      have hM : leftHalfOdd q d mid = d mid := by simp [leftHalfOdd, hmid_val]
      rw [hA, hB, hM]
      linear_combination ((∏ u ∈ B, f (d (-u - 1)) U (oddPt u)) *
        (∏ k ∈ A, f (d k) U (oddPt k))) * hsq U
    have hRR : ∀ U, FR (reflLinkConfig0 U) * FR U =
        ∏ k : ZMod n, f (rightHalfOdd q d k) U (oddPt k) := fun U ↦ by
      dsimp only [FR]
      simp_rw [hf_refl, hmid_odd_neg, hodd_neg]
      rw [hbij fun u ↦ f (d u) U (oddPt u)]
      rw [← huniv, Finset.prod_union hdM, Finset.prod_union hdAB, Finset.prod_singleton]
      have hA : ∏ k ∈ A, f (rightHalfOdd q d k) U (oddPt k) =
          ∏ k ∈ A, f (d (-k - 1)) U (oddPt k) :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hkv : k.val < q := (Finset.mem_filter.mp hk).2
          simp [rightHalfOdd, hkv]
      have hB : ∏ k ∈ B, f (rightHalfOdd q d k) U (oddPt k) = ∏ k ∈ B, f (d k) U (oddPt k) :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hkv : q < k.val := (Finset.mem_filter.mp hk).2
          simp [rightHalfOdd, show ¬ k.val < q by omega]
      have hM : rightHalfOdd q d mid = d mid := by simp [rightHalfOdd, hmid_val]
      rw [hA, hB, hM]
      linear_combination ((∏ u ∈ B, f (d u) U (oddPt u)) *
        (∏ k ∈ A, f (d (-k - 1)) U (oddPt k))) * hsq U
    have e1 : (fun U ↦ FR (reflLinkConfig0 U) * FL U) =
        fun U ↦ ∏ k : ZMod n, f (d k) U (oddPt k) := funext hRL
    have e2 : (fun U ↦ FL (reflLinkConfig0 U) * FL U) =
        fun U ↦ ∏ k : ZMod n, f (leftHalfOdd q d k) U (oddPt k) := funext hLL
    have e3 : (fun U ↦ FR (reflLinkConfig0 U) * FR U) =
        fun U ↦ ∏ k : ZMod n, f (rightHalfOdd q d k) U (oddPt k) := funext hRR
    rw [e1, e2, e3, mul_comm] at hcs
    exact hcs

end AxisMultiChessboard

section MultiPlaqEvenBox

/-- The `6` oriented plaquette planes `{(a, b) : Fin 4 × Fin 4 // a < b}`. -/
abbrev PlaqPlane4D : Type := { ab : Fin 4 × Fin 4 // ab.1 < ab.2 }

/-- The `24` transverse-parity-orientation plaquette classes (`6` planes × `4` transverse parities):
    every subset `J` within a single class transports by one axis permutation and one lattice shift
    into the standard reflection orbit of `EvenBoxPlaquetteChessboard4D`. -/
abbrev PlaqClass24 : Type := PlaqPlane4D × (Fin 2 × Fin 2)

private def planePerm (pl : PlaqPlane4D) : Equiv.Perm (Fin 4) :=
  Equiv.swap pl.1.2 0 * Equiv.swap (Equiv.swap pl.1.2 0 pl.1.1) 1

private lemma planePerm_one (pl : PlaqPlane4D) : planePerm pl 1 = pl.1.1 := by
  unfold planePerm
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_self]

private lemma planePerm_zero (pl : PlaqPlane4D) : planePerm pl 0 = pl.1.2 := by
  unfold planePerm
  have hne : pl.1.1 ≠ pl.1.2 := ne_of_lt pl.2
  have hc : Equiv.swap pl.1.2 0 pl.1.1 ≠ 0 := by
    intro h
    have h2 := congrArg (Equiv.swap pl.1.2 0) h
    rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h2
    exact hne h2
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (b := 1) hc.symm (by decide),
    Equiv.swap_apply_right]

/-- The `PlaqClass24` class of a plaquette `p`: its plane together with the parities of its two
    transverse coordinates `(σ 2, σ 3)` under the canonical plane permutation `σ`. -/
def plaqTransverseClass {N : Fin 4 → ℕ} (p : Plaquette4D N) : PlaqClass24 :=
  let σ : Equiv.Perm (Fin 4) :=
    Equiv.swap p.2.1.2 0 * Equiv.swap (Equiv.swap p.2.1.2 0 p.2.1.1) 1
  (p.2,
    (⟨(p.1 (σ 2)).val % 2, Nat.mod_lt _ two_pos⟩,
     ⟨(p.1 (σ 3)).val % 2, Nat.mod_lt _ two_pos⟩))

private abbrev OrbitIdx (N n : Fin 4 → ℕ) : Type :=
  ZMod (N 0) × ZMod (N 1) × ZMod (n 2) × ZMod (n 3)

private def orbitSite {N n : Fin 4 → ℕ} (idx : OrbitIdx N n) : Site4D N :=
  mkSite4D (N := N) idx.1 idx.2.1 ((2 * idx.2.2.1.val + 1 : ℕ) : ZMod (N 2))
    ((2 * idx.2.2.2.val + 1 : ℕ) : ZMod (N 3))

private lemma card_plaqClass24 : Fintype.card PlaqClass24 = 24 := by decide

section OrbitMultiBound

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma evenOrbitProd_eq_zmod {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) (h : ℝ → ℝ) (s : G → ℝ)
    (U : Link4D N → G) :
    have _ : NeZero (n 2) := ⟨(half_side_pos hN 2).ne'⟩
    have _ : NeZero (n 3) := ⟨(half_side_pos hN 3).ne'⟩
    ∏ k₃ : ZMod (n 3), ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
        h (plaqVal s 0 1 lt01 U (orbitSite (N := N) (n := n) (t₀, t₁, k₂, k₃))) =
      evenOrbitProd h s n U := by
  have _ : NeZero (n 2) := ⟨(half_side_pos hN 2).ne'⟩
  have _ : NeZero (n 3) := ⟨(half_side_pos hN 3).ne'⟩
  unfold evenOrbitProd orbitSite
  refine Finset.prod_bij (fun k₃ _ ↦ k₃.val)
    (fun k₃ _ ↦ Finset.mem_range.mpr (ZMod.val_lt k₃))
    (fun a _ b _ hab ↦ ZMod.val_injective (n 3) hab)
    (fun j₃ hj₃ ↦ ⟨(j₃ : ZMod (n 3)), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₃)⟩)
    fun k₃ _ ↦ ?_
  refine Finset.prod_bij (fun k₂ _ ↦ k₂.val)
    (fun k₂ _ ↦ Finset.mem_range.mpr (ZMod.val_lt k₂))
    (fun a _ b _ hab ↦ ZMod.val_injective (n 2) hab)
    (fun j₂ hj₂ ↦ ⟨(j₂ : ZMod (n 2)), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₂)⟩)
    fun _ _ ↦ rfl

private lemma ymExpect4D_orbitSubset_chessboard {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh_pos : ∀ r, 0 < h r)
    (S : Finset (OrbitIdx N n)) :
    (ymExpect4D G s β N (fun U ↦
        ∏ idx ∈ S, h (plaqVal s 0 1 lt01 U (orbitSite (N := N) (n := n) idx)))) ^
        (2 * n 0 * (2 * n 1) * n 2 * n 3) ≤
      (ymExpect4D G s β N (fun U ↦ evenOrbitProd h s n U)) ^ S.card := by
  classical
  have hn0 : 0 < n 0 := half_side_pos hN 0
  have hn1 : 0 < n 1 := half_side_pos hN 1
  have hn2 : 0 < n 2 := half_side_pos hN 2
  have hn3 : 0 < n 3 := half_side_pos hN 3
  have _ : NeZero (n 2) := ⟨hn2.ne'⟩
  have _ : NeZero (n 3) := ⟨hn3.ne'⟩
  let fac : OrbitIdx N n → (Link4D N → G) → OrbitIdx N n → ℝ :=
    fun p U q ↦ if p ∈ S then h (plaqVal s 0 1 lt01 U (orbitSite (N := N) (n := n) q)) else 1
  have hfac_cont : ∀ p q, Continuous fun U ↦ fac p U q := fun p q ↦ by
    dsimp only [fac]; split_ifs
    · exact hh.comp (continuous_plaqVal hs 0 1 lt01 _)
    · exact continuous_const
  have hfac_pos : ∀ p U q, 0 < fac p U q := fun p U q ↦ by
    dsimp only [fac]; split_ifs
    · exact hh_pos _
    · exact zero_lt_one
  have hlhs_eq : (fun U ↦ ∏ idx ∈ S, h (plaqVal s 0 1 lt01 U (orbitSite (N := N) (n := n) idx))) =
      fun U ↦ ∏ t₀ : ZMod (N 0), ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
        fac (t₀, t₁, k₂, k₃) U (t₀, t₁, k₂, k₃) := by
    funext U
    have hprod_all : (∏ idx : OrbitIdx N n, fac idx U idx) =
        ∏ idx ∈ S, h (plaqVal s 0 1 lt01 U (orbitSite (N := N) (n := n) idx)) := by
      dsimp only [fac]
      rw [← Finset.prod_filter]
      congr 1; ext idx; simp
    rw [← hprod_all]
    simp only [Fintype.prod_prod_type]
  rw [hlhs_eq]
  -- Step 0: axis 0 slabs
  let f0 : ZMod (N 0) → (Link4D N → G) → ZMod (N 0) → ℝ :=
    fun i₀ U t₀ ↦ ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
      fac (i₀, t₁, k₂, k₃) U (t₀, t₁, k₂, k₃)
  have hstep0 : (ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), f0 t₀ U t₀)) ^ (2 * n 0) ≤
      ∏ i₀ : ZMod (N 0), ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), f0 i₀ U t₀) :=
    ymExpect4D_even_slab_multi_axis0 (hN 0) hn0 hs hs_conj hs_inv β f0
      (fun i₀ t₀ ↦ continuous_finsetProd _ fun t₁ _ ↦ continuous_finsetProd _ fun k₂ _ ↦
        continuous_finsetProd _ fun k₃ _ ↦ hfac_cont _ _)
      (fun i₀ U t₀ ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦
        Finset.prod_pos fun _ _ ↦ hfac_pos _ _ _)
      (fun i₀ t ht U V hUV ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
        Finset.prod_congr rfl fun k₃ _ ↦ by
          dsimp only [fac]; split_ifs
          · have hv : ((orbitSite (N := N) (n := n)
                ((t : ZMod (N 0)), t₁, k₂, k₃)) 0).val < n 0 := by
              change ((t : ZMod (N 0))).val < n 0
              rw [ZMod.val_natCast_of_lt (by have := hN 0; omega)]; exact ht
            rw [plaqVal_supp_time (hN 0) s 1 lt01 hv hUV]
          · rfl)
      (fun i₀ U t₀ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
        Finset.prod_congr rfl fun k₃ _ ↦ by
          dsimp only [fac]; split_ifs
          · rw [plaqVal_refl_time hs_conj hs_inv]
            have h0 : orbitSite (N := N) (n := n) (t₀, t₁, k₂, k₃) 0 = t₀ := rfl
            have hu : Function.update (orbitSite (N := N) (n := n) (t₀, t₁, k₂, k₃)) 0 (-t₀ - 1) =
                orbitSite (N := N) (n := n) (-t₀ - 1, t₁, k₂, k₃) := by
              ext ν; fin_cases ν <;> simp [orbitSite, mkSite4D]
            rw [h0, hu]
          · rfl)
      (fun i₀ U j t₀ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
        Finset.prod_congr rfl fun k₃ _ ↦ by
          dsimp only [fac]; split_ifs
          · rw [plaqVal_shift0]
            have hu : shift0Site j (orbitSite (N := N) (n := n) (t₀, t₁, k₂, k₃)) =
                orbitSite (N := N) (n := n) (t₀ + (j : ZMod (N 0)), t₁, k₂, k₃) := by
              ext ν; fin_cases ν <;> simp [orbitSite, shift0Site, mkSite4D]
            rw [hu]
          · rfl)
      id
  -- Step 1: axis 1 slabs via swap 0 1
  have hstep1 : ∀ i₀ : ZMod (N 0),
      (ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), f0 i₀ U t₀)) ^ (2 * n 1) ≤
        ∏ i₁ : ZMod (N 1), ymExpect4D G s β N (fun U ↦
          ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
            fac (i₀, i₁, k₂, k₃) U (t₀, t₁, k₂, k₃)) := fun i₀ ↦ by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
    have hpull : ∀ (U : Link4D (N ∘ σ) → G) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1))
        (k₂ : ZMod (n 2)) (k₃ : ZMod (n 3)),
        plaqVal s 0 1 lt01 (permLinkConfig G σ U) (orbitSite (N := N) (n := n) (t₀, t₁, k₂, k₃)) =
          plaqVal s 0 1 lt01 U
            (mkSite4D (N := N ∘ σ) t₁ t₀ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
              ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) := fun U t₀ t₁ k₂ k₃ ↦ by
      rw [plaqVal_perm_rev hs_inv σ U _ lt01 lt01 (by decide) (by decide)]
      have hx : permSitePull σ (orbitSite (N := N) (n := n) (t₀, t₁, k₂, k₃)) =
          mkSite4D (N := N ∘ σ) t₁ t₀ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
            ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
        ext ν; fin_cases ν <;> rfl
      rw [hx]
    rw [← ymExpect4D_perm_axes G hs_inv β N σ]
    have hswap_prod : ∀ U : Link4D (N ∘ σ) → G,
        (∏ t₀ : ZMod (N 0), f0 i₀ (permLinkConfig G σ U) t₀) =
          ∏ t₁ : ZMod ((N ∘ σ) 0), ∏ t₀ : ZMod ((N ∘ σ) 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
            if (i₀, t₁, k₂, k₃) ∈ S then
              h (plaqVal s 0 1 lt01 U
                (mkSite4D (N := N ∘ σ) t₁ t₀ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
                  ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))))
            else 1 := fun U ↦ by
      dsimp only [f0, fac]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦
        Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun k₃ _ ↦ ?_
      split
      · rename_i h1; split
        · exact congrArg h (hpull U t₀ t₁ k₂ k₃)
        · rename_i h2; exact absurd h1 h2
      · rename_i h1; split
        · rename_i h2; exact absurd h2 h1
        · rfl
    simp_rw [hswap_prod]
    let f1 : ZMod ((N ∘ σ) 0) → (Link4D (N ∘ σ) → G) → ZMod ((N ∘ σ) 0) → ℝ :=
      fun i₁ U t₁ ↦ ∏ t₀ : ZMod ((N ∘ σ) 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
        if (i₀, i₁, k₂, k₃) ∈ S then
          h (plaqVal s 0 1 lt01 U
            (mkSite4D (N := N ∘ σ) t₁ t₀ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
              ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))))
        else 1
    have hN1_even : (N ∘ σ) 0 = 2 * n 1 := by change N 1 = _; exact hN 1
    have hm1 := ymExpect4D_even_slab_multi_axis0 (N := N ∘ σ) hN1_even hn1 hs hs_conj hs_inv β f1
      (fun i₁ t₁ ↦ continuous_finsetProd _ fun t₀ _ ↦ continuous_finsetProd _ fun k₂ _ ↦
        continuous_finsetProd _ fun k₃ _ ↦ by
          split_ifs
          · exact hh.comp (continuous_plaqVal hs 0 1 lt01 _)
          · exact continuous_const)
      (fun i₁ U t₁ ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦
        Finset.prod_pos fun _ _ ↦ by split_ifs <;> [exact hh_pos _; exact zero_lt_one])
      (fun i₁ t ht U V hUV ↦ Finset.prod_congr rfl fun t₀ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
        Finset.prod_congr rfl fun k₃ _ ↦ by
          split_ifs
          · have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₀
                ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
                ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) 0).val < n 1 := by
              change ((t : ZMod ((N ∘ σ) 0))).val < n 1
              rw [ZMod.val_natCast_of_lt (by omega)]; exact ht
            rw [plaqVal_supp_time hN1_even s 1 lt01 hv hUV]
          · rfl)
      (fun i₁ U t₁ ↦ Finset.prod_congr rfl fun t₀ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
        Finset.prod_congr rfl fun k₃ _ ↦ by
          split_ifs
          · rw [plaqVal_refl_time hs_conj hs_inv]
            have h0 : mkSite4D (N := N ∘ σ) t₁ t₀ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
                ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) 0 = t₁ := rfl
            have hu : Function.update (mkSite4D (N := N ∘ σ) t₁ t₀
                ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
                ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) 0 (-t₁ - 1) =
                mkSite4D (N := N ∘ σ) (-t₁ - 1) t₀ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
                  ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
              ext ν; fin_cases ν <;> simp [mkSite4D]
            rw [h0, hu]
          · rfl)
      (fun i₁ U j t₁ ↦ Finset.prod_congr rfl fun t₀ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
        Finset.prod_congr rfl fun k₃ _ ↦ by
          split_ifs
          · rw [plaqVal_shift0]
            have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₁ t₀
                ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
                ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) =
                mkSite4D (N := N ∘ σ) (t₁ + (j : ZMod ((N ∘ σ) 0))) t₀
                  ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
                  ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
              ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
            rw [hu]
          · rfl)
      id
    refine hm1.trans_eq (Finset.prod_congr rfl fun i₁ _ ↦ ?_)
    rw [← ymExpect4D_perm_axes G hs_inv β N σ]
    congr 1; funext U
    dsimp only [f1, fac]
    refine Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦
      Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun k₃ _ ↦ ?_
    simp only [id_eq]
    split
    · rename_i h1; split
      · exact (congrArg h (hpull U t₀ t₁ k₂ k₃)).symm
      · rename_i h2; exact absurd h1 h2
    · rename_i h1; split
      · rename_i h2; exact absurd h2 h1
      · rfl
  -- Step 2: axis 2 odd slices via swap 0 2
  have hstep2 : ∀ (i₀ : ZMod (N 0)) (i₁ : ZMod (N 1)),
      (ymExpect4D G s β N (fun U ↦
          ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
            fac (i₀, i₁, k₂, k₃) U (t₀, t₁, k₂, k₃))) ^ (n 2) ≤
        ∏ i₂ : ZMod (n 2), ymExpect4D G s β N (fun U ↦
          ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₃ : ZMod (n 3),
            fac (i₀, i₁, i₂, k₃) U (t₀, t₁, k₂, k₃)) := fun i₀ i₁ ↦ by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
    have hpull : ∀ (U : Link4D (N ∘ σ) → G) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1))
        (t₂ : ZMod (N 2)) (k₃ : ZMod (n 3)),
        plaqVal s 0 1 lt01 (permLinkConfig G σ U)
            (mkSite4D (N := N) t₀ t₁ t₂ ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))) =
          plaqVal s 1 2 lt12 U
            (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) := by
      intro U t₀ t₁ t₂ k₃
      rw [plaqVal_perm_rev hs_inv σ U _ lt01 lt12 (by decide) (by decide)]
      have hx : permSitePull σ (mkSite4D (N := N) t₀ t₁ t₂ ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))) =
          mkSite4D (N := N ∘ σ) t₂ t₁ t₀ ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
        ext ν; fin_cases ν <;> rfl
      rw [hx]
    let f2 : ZMod (n 2) → (Link4D (N ∘ σ) → G) → ZMod ((N ∘ σ) 0) → ℝ :=
      fun i₂ U t₂ ↦ ∏ t₁ : ZMod ((N ∘ σ) 1), ∏ t₀ : ZMod ((N ∘ σ) 2), ∏ k₃ : ZMod (n 3),
        if (i₀, i₁, i₂, k₃) ∈ S then
          h (plaqVal s 1 2 lt12 U
            (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))))
        else 1
    have hN2_even : (N ∘ σ) 0 = 2 * n 2 := by change N 2 = _; exact hN 2
    have hm2 := ymExpect4D_even_odd_slice_multi_axis0 (N := N ∘ σ) (n := n 2) hN2_even hn2
      hs hs_conj hs_inv β f2
      (fun i₂ t₂ ↦ continuous_finsetProd _ fun t₁ _ ↦ continuous_finsetProd _ fun t₀ _ ↦
        continuous_finsetProd _ fun k₃ _ ↦ by
          split_ifs
          · exact hh.comp (continuous_plaqVal hs 1 2 lt12 _)
          · exact continuous_const)
      (fun i₂ U t₂ ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦
        Finset.prod_pos fun _ _ ↦ by split_ifs <;> [exact hh_pos _; exact zero_lt_one])
      (fun i₂ t ht U V hUV ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦
        Finset.prod_congr rfl fun k₃ _ ↦ by
          split_ifs
          · have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₁ t₀
                ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) 0).val ≤ n 2 := by
              change ((t : ZMod ((N ∘ σ) 0))).val ≤ n 2
              rw [ZMod.val_natCast_of_lt (by omega)]; exact ht
            rw [plaqVal_supp_space s 1 2 lt12 (by decide) hv hUV]
          · rfl)
      (fun i₂ U t₂ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦
        Finset.prod_congr rfl fun k₃ _ ↦ by
          split_ifs
          · rw [plaqVal_refl_space hs_conj hs_inv 1 2 lt12 (by decide)]
            have h0 : mkSite4D (N := N ∘ σ) t₂ t₁ t₀
                ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) 0 = t₂ := rfl
            have hu : Function.update (mkSite4D (N := N ∘ σ) t₂ t₁ t₀
                ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) 0 (-t₂) =
                mkSite4D (N := N ∘ σ) (-t₂) t₁ t₀
                  ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
              ext ν; fin_cases ν <;> simp [mkSite4D]
            rw [h0, hu]
          · rfl)
      (fun i₂ U j t₂ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦
        Finset.prod_congr rfl fun k₃ _ ↦ by
          split_ifs
          · rw [plaqVal_shift0]
            have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₂ t₁ t₀
                ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) =
                mkSite4D (N := N ∘ σ) (t₂ + (j : ZMod ((N ∘ σ) 0))) t₁ t₀
                  ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
              ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
            rw [hu]
          · rfl)
      id
    have hlhs2 : ymExpect4D G s β N (fun U ↦
          ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
            fac (i₀, i₁, k₂, k₃) U (t₀, t₁, k₂, k₃)) =
        ymExpect4D G s β (N ∘ σ) (fun U ↦
          ∏ k₂ : ZMod (n 2), f2 k₂ U ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 0))) := by
      rw [← ymExpect4D_perm_axes G hs_inv β N σ]
      congr 1; funext U
      dsimp only [f2, fac, orbitSite]
      have hcomm : (∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
            if (i₀, i₁, k₂, k₃) ∈ S then
              h (plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁
                ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))))
            else 1) =
          ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₃ : ZMod (n 3),
            if (i₀, i₁, k₂, k₃) ∈ S then
              h (plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁
                ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))))
            else 1 := by
        simp_rw [Finset.prod_comm (s := (Finset.univ : Finset (ZMod (N 0))))]
        exact Finset.prod_comm
      rw [hcomm]
      refine Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
        Finset.prod_congr rfl fun t₀ _ ↦ Finset.prod_congr rfl fun k₃ _ ↦ ?_
      by_cases hmem : (i₀, i₁, k₂, k₃) ∈ S
      · simp only [hmem, ↓reduceIte]; exact congrArg h (hpull U t₀ t₁ _ k₃)
      · simp only [hmem, ↓reduceIte]
    rw [hlhs2]
    refine hm2.trans_eq (Finset.prod_congr rfl fun i₂ _ ↦ ?_)
    rw [← ymExpect4D_perm_axes G hs_inv β N σ]
    congr 1; funext U
    dsimp only [f2, fac, orbitSite]
    refine Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ Finset.prod_congr rfl fun k₃ _ ↦ ?_
    by_cases hmem : (i₀, i₁, i₂, k₃) ∈ S
    · simp only [id_eq, hmem, ↓reduceIte]; exact (congrArg h (hpull U t₀ t₁ _ k₃)).symm
    · simp only [id_eq, hmem, ↓reduceIte]
  -- Step 3: axis 3 odd slices via swap 0 3
  have hstep3 : ∀ (i₀ : ZMod (N 0)) (i₁ : ZMod (N 1)) (i₂ : ZMod (n 2)),
      (ymExpect4D G s β N (fun U ↦
          ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₃ : ZMod (n 3),
            fac (i₀, i₁, i₂, k₃) U (t₀, t₁, k₂, k₃))) ^ (n 3) ≤
        ∏ i₃ : ZMod (n 3), ymExpect4D G s β N (fun U ↦
          if (i₀, i₁, i₂, i₃) ∈ S then evenOrbitProd h s n U else 1) := fun i₀ i₁ i₂ ↦ by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
    let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
    have hpull : ∀ (U : Link4D (N ∘ σ) → G) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1))
        (k₂ : ZMod (n 2)) (t₃ : ZMod (N 3)),
        plaqVal s 0 1 lt01 (permLinkConfig G σ U)
            (mkSite4D (N := N) t₀ t₁ ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) t₃) =
          plaqVal s 1 3 lt13 U
            (mkSite4D (N := N ∘ σ) t₃ t₁ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) := by
      intro U t₀ t₁ k₂ t₃
      rw [plaqVal_perm_rev hs_inv σ U _ lt01 lt13 (by decide) (by decide)]
      have hx : permSitePull σ (mkSite4D (N := N) t₀ t₁
            ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) t₃) =
          mkSite4D (N := N ∘ σ) t₃ t₁ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ := by
        ext ν; fin_cases ν <;> rfl
      rw [hx]
    let f3 : ZMod (n 3) → (Link4D (N ∘ σ) → G) → ZMod ((N ∘ σ) 0) → ℝ :=
      fun i₃ U t₃ ↦ ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod ((N ∘ σ) 1), ∏ t₀ : ZMod ((N ∘ σ) 3),
        if (i₀, i₁, i₂, i₃) ∈ S then
          h (plaqVal s 1 3 lt13 U
            (mkSite4D (N := N ∘ σ) t₃ t₁ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀))
        else 1
    have hN3_even : (N ∘ σ) 0 = 2 * n 3 := by change N 3 = _; exact hN 3
    have hm3 := ymExpect4D_even_odd_slice_multi_axis0 (N := N ∘ σ) (n := n 3) hN3_even hn3
      hs hs_conj hs_inv β f3
      (fun i₃ t₃ ↦ continuous_finsetProd _ fun k₂ _ ↦ continuous_finsetProd _ fun t₁ _ ↦
        continuous_finsetProd _ fun t₀ _ ↦ by
          split_ifs
          · exact hh.comp (continuous_plaqVal hs 1 3 lt13 _)
          · exact continuous_const)
      (fun i₃ U t₃ ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦
        Finset.prod_pos fun _ _ ↦ by split_ifs <;> [exact hh_pos _; exact zero_lt_one])
      (fun i₃ t ht U V hUV ↦ Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
        Finset.prod_congr rfl fun t₀ _ ↦ by
          split_ifs
          · have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₁
                ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) 0).val ≤ n 3 := by
              change ((t : ZMod ((N ∘ σ) 0))).val ≤ n 3
              rw [ZMod.val_natCast_of_lt (by omega)]; exact ht
            rw [plaqVal_supp_space s 1 3 lt13 (by decide) hv hUV]
          · rfl)
      (fun i₃ U t₃ ↦ Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
        Finset.prod_congr rfl fun t₀ _ ↦ by
          split_ifs
          · rw [plaqVal_refl_space hs_conj hs_inv 1 3 lt13 (by decide)]
            have h0 : mkSite4D (N := N ∘ σ) t₃ t₁
                ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ 0 = t₃ := rfl
            have hu : Function.update (mkSite4D (N := N ∘ σ) t₃ t₁
                ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) 0 (-t₃) =
                mkSite4D (N := N ∘ σ) (-t₃) t₁
                  ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ := by
              ext ν; fin_cases ν <;> simp [mkSite4D]
            rw [h0, hu]
          · rfl)
      (fun i₃ U j t₃ ↦ Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
        Finset.prod_congr rfl fun t₀ _ ↦ by
          split_ifs
          · rw [plaqVal_shift0]
            have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₃ t₁
                ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) =
                mkSite4D (N := N ∘ σ) (t₃ + (j : ZMod ((N ∘ σ) 0))) t₁
                  ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ := by
              ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
            rw [hu]
          · rfl)
      id
    have hlhs3 : ymExpect4D G s β N (fun U ↦
          ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₃ : ZMod (n 3),
            fac (i₀, i₁, i₂, k₃) U (t₀, t₁, k₂, k₃)) =
        ymExpect4D G s β (N ∘ σ) (fun U ↦
          ∏ k₃ : ZMod (n 3), f3 k₃ U ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 0))) := by
      rw [← ymExpect4D_perm_axes G hs_inv β N σ]
      congr 1; funext U
      dsimp only [f3, fac, orbitSite]
      have hcomm : (∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₃ : ZMod (n 3),
            if (i₀, i₁, i₂, k₃) ∈ S then
              h (plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁
                ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))))
            else 1) =
          ∏ k₃ : ZMod (n 3), ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
            if (i₀, i₁, i₂, k₃) ∈ S then
              h (plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁
                ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))))
            else 1 := by
        simp_rw [Finset.prod_comm (s := (Finset.univ : Finset (ZMod (N 0))))]
        simp_rw [Finset.prod_comm (s := (Finset.univ : Finset (ZMod (N 1))))]
        exact Finset.prod_comm
      rw [hcomm]
      refine Finset.prod_congr rfl fun k₃ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
        Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦ ?_
      by_cases hmem : (i₀, i₁, i₂, k₃) ∈ S
      · simp only [hmem, ↓reduceIte]; exact congrArg h (hpull U t₀ t₁ k₂ _)
      · simp only [hmem, ↓reduceIte]
    rw [hlhs3]
    refine hm3.trans_eq (Finset.prod_congr rfl fun i₃ _ ↦ ?_)
    rw [← ymExpect4D_perm_axes G hs_inv β N σ]
    congr 1; funext U
    dsimp only [f3]
    by_cases hmem : (i₀, i₁, i₂, i₃) ∈ S
    · simp only [id_eq, hmem, ↓reduceIte]
      rw [← evenOrbitProd_eq_zmod n hN h s (permLinkConfig G σ U)]
      refine Finset.prod_congr rfl fun k₃ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
        Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦ ?_
      exact (congrArg h (hpull U t₀ t₁ k₂ _)).symm
    · simp only [id_eq, hmem, ↓reduceIte, Finset.prod_const_one]
  -- Combine all 4 steps
  have hE0_nn : 0 ≤ ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), f0 t₀ U t₀) :=
    ymExpect4D_nonneg G hs β N fun U ↦ Finset.prod_nonneg fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ (hfac_pos _ _ _).le
  have hE1_nn : ∀ i₀, 0 ≤ ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), f0 i₀ U t₀) :=
    fun i₀ ↦ ymExpect4D_nonneg G hs β N fun U ↦ Finset.prod_nonneg fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ (hfac_pos _ _ _).le
  have hE2_nn : ∀ i₀ i₁, 0 ≤ ymExpect4D G s β N (fun U ↦
      ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
        fac (i₀, i₁, k₂, k₃) U (t₀, t₁, k₂, k₃)) := fun i₀ i₁ ↦
    ymExpect4D_nonneg G hs β N fun U ↦ Finset.prod_nonneg fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ (hfac_pos _ _ _).le
  have hE3_nn : ∀ i₀ i₁ i₂, 0 ≤ ymExpect4D G s β N (fun U ↦
      ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₃ : ZMod (n 3),
        fac (i₀, i₁, i₂, k₃) U (t₀, t₁, k₂, k₃)) := fun i₀ i₁ i₂ ↦
    ymExpect4D_nonneg G hs β N fun U ↦ Finset.prod_nonneg fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ (hfac_pos _ _ _).le
  have ha1 : (ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), f0 t₀ U t₀)) ^
        (2 * n 0 * (2 * n 1)) ≤
      ∏ i₀ : ZMod (N 0), ∏ i₁ : ZMod (N 1), ymExpect4D G s β N (fun U ↦
        ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
          fac (i₀, i₁, k₂, k₃) U (t₀, t₁, k₂, k₃)) := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg hE0_nn _) hstep0 (2 * n 1)).trans ?_
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun i₀ _ ↦ pow_nonneg (hE1_nn i₀) _) fun i₀ _ ↦ hstep1 i₀
  have ha2 : (ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), f0 t₀ U t₀)) ^
        (2 * n 0 * (2 * n 1) * n 2) ≤
      ∏ i₀ : ZMod (N 0), ∏ i₁ : ZMod (N 1), ∏ i₂ : ZMod (n 2), ymExpect4D G s β N (fun U ↦
        ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₃ : ZMod (n 3),
          fac (i₀, i₁, i₂, k₃) U (t₀, t₁, k₂, k₃)) := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg hE0_nn _) ha1 (n 2)).trans ?_
    simp_rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hE2_nn _ _) _)
      fun i₀ _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (hE2_nn _ _) _) fun i₁ _ ↦ hstep2 i₀ i₁
  have ha3 : (ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), f0 t₀ U t₀)) ^
        (2 * n 0 * (2 * n 1) * n 2 * n 3) ≤
      ∏ i₀ : ZMod (N 0), ∏ i₁ : ZMod (N 1), ∏ i₂ : ZMod (n 2), ∏ i₃ : ZMod (n 3),
        ymExpect4D G s β N (fun U ↦
          if (i₀, i₁, i₂, i₃) ∈ S then evenOrbitProd h s n U else 1) := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg hE0_nn _) ha2 (n 3)).trans ?_
    simp_rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        pow_nonneg (hE3_nn _ _ _) _)
      fun i₀ _ ↦ Finset.prod_le_prod₀
        (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hE3_nn _ _ _) _)
        fun i₁ _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (hE3_nn _ _ _) _)
          fun i₂ _ ↦ hstep3 i₀ i₁ i₂
  refine ha3.trans_eq ?_
  have hflat : (∏ i₀ : ZMod (N 0), ∏ i₁ : ZMod (N 1), ∏ i₂ : ZMod (n 2), ∏ i₃ : ZMod (n 3),
        ymExpect4D G s β N (fun U ↦
          if (i₀, i₁, i₂, i₃) ∈ S then evenOrbitProd h s n U else 1)) =
      ∏ idx : OrbitIdx N n,
        if idx ∈ S then ymExpect4D G s β N (fun U ↦ evenOrbitProd h s n U) else 1 := by
    simp only [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i₀ _ ↦ Finset.prod_congr rfl fun i₁ _ ↦
      Finset.prod_congr rfl fun i₂ _ ↦ Finset.prod_congr rfl fun i₃ _ ↦ ?_
    by_cases hmem : (i₀, i₁, i₂, i₃) ∈ S
    · simp only [hmem, ↓reduceIte]
    · simp only [hmem, ↓reduceIte]; exact ymExpect4D_const G hs β N 1
  rw [hflat, ← Finset.prod_filter, Finset.prod_const]
  congr 2; ext idx; simp

private lemma ymExpect4D_evenBox_singleClass_exp_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W)
    (h1W : (1 : G) ∈ W) {m : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, m ≤ s (a * b * c⁻¹ * d⁻¹))
    {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β)
    (cls : PlaqClass24) (J : Finset (Plaquette4D N))
    (hJ : ∀ p ∈ J, plaqTransverseClass p = cls) :
    ymExpect4D G s β N (fun U ↦
        ∏ p ∈ J, Real.exp (θ * (s 1 - s (plaquetteHolonomy4D U p)))) ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - m))) ^ J.card := by
  classical
  rcases cls with ⟨pl, ⟨p2, p3⟩⟩
  let σ : Equiv.Perm (Fin 4) := planePerm pl
  let N' : Fin 4 → ℕ := N ∘ σ
  let n' : Fin 4 → ℕ := n ∘ σ
  let _ : ∀ ν, NeZero (N' ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
  have hN' : ∀ ν, N' ν = 2 * n' ν := fun ν ↦ hN (σ ν)
  have _ : NeZero (n' 2) := ⟨(half_side_pos hN' 2).ne'⟩
  have _ : NeZero (n' 3) := ⟨(half_side_pos hN' 3).ne'⟩
  let s2 : ZMod (N' 2) := if p2.1 = 0 then 1 else 0
  let s3 : ZMod (N' 3) := if p3.1 = 0 then 1 else 0
  let v : Site4D N' := mkSite4D (N := N') 0 0 s2 s3
  have hodd_shift_coord : ∀ {M k : ℕ} [NeZero M] [NeZero k] (hM : M = 2 * k)
      (z : ZMod M) (par : Fin 2), z.val % 2 = par.1 →
      let sh : ZMod M := if par.1 = 0 then 1 else 0
      ∃ j : ZMod k, z + sh = ((2 * j.val + 1 : ℕ) : ZMod M) := by
    intro M k _ _ hM z par hpar sh
    have hz : z.val < M := ZMod.val_lt z
    have hpar_lt : par.1 < 2 := par.2
    have hval_odd : (z + sh).val % 2 = 1 := by
      dsimp only [sh]
      by_cases hp0 : par.1 = 0
      · simp only [hp0, ↓reduceIte]
        have hlt : z.val + 1 < M := by omega
        rw [zmod_add_one_val_of_lt hlt]; omega
      · simp only [hp0, ↓reduceIte, add_zero]; omega
    have hval_lt : (z + sh).val < M := ZMod.val_lt (z + sh)
    set q : ℕ := (z + sh).val / 2
    have hq_lt : q < k := by omega
    refine ⟨(q : ZMod k), ?_⟩
    rw [ZMod.val_natCast_of_lt hq_lt]
    have h2q : 2 * q + 1 = (z + sh).val := by omega
    rw [h2q, ZMod.natCast_zmod_val]
  have hmap_ex : ∀ p ∈ J, ∃ idx : OrbitIdx N' n',
      orbitSite (N := N') (n := n') idx = permSitePull σ p.1 + v := fun p hp ↦ by
    have hcls := hJ p hp
    have hpl : p.2 = pl := congrArg Prod.fst hcls
    have h2p : (p.1 (σ 2)).val % 2 = p2.1 := by
      have h2 := congrArg (fun c : PlaqClass24 ↦ c.2.1.1) hcls
      dsimp only [plaqTransverseClass] at h2
      rw [hpl] at h2
      exact h2
    have h3p : (p.1 (σ 3)).val % 2 = p3.1 := by
      have h3 := congrArg (fun c : PlaqClass24 ↦ c.2.2.1) hcls
      dsimp only [plaqTransverseClass] at h3
      rw [hpl] at h3
      exact h3
    obtain ⟨j2, hj2⟩ := hodd_shift_coord (hN' 2) (permSitePull σ p.1 2) p2 h2p
    obtain ⟨j3, hj3⟩ := hodd_shift_coord (hN' 3) (permSitePull σ p.1 3) p3 h3p
    refine ⟨(permSitePull σ p.1 0, permSitePull σ p.1 1, j2, j3), ?_⟩
    ext ν
    fin_cases ν
    · simp [orbitSite, mkSite4D, v]
    · simp [orbitSite, mkSite4D, v]
    · change ((2 * j2.val + 1 : ℕ) : ZMod (N' 2)) = permSitePull σ p.1 2 + s2
      exact hj2.symm
    · change ((2 * j3.val + 1 : ℕ) : ZMod (N' 3)) = permSitePull σ p.1 3 + s3
      exact hj3.symm
  let toOrb : Plaquette4D N → OrbitIdx N' n' := fun p ↦
    if hp : p ∈ J then Classical.choose (hmap_ex p hp) else (0, 0, 0, 0)
  have htoOrb_eq : ∀ p (hp : p ∈ J),
      orbitSite (N := N') (n := n') (toOrb p) = permSitePull σ p.1 + v := fun p hp ↦ by
    simp only [toOrb, hp, ↓reduceDIte]
    exact Classical.choose_spec (hmap_ex p hp)
  have htoOrb_inj : Set.InjOn toOrb J := fun p hp q hq hpq ↦ by
    have hsite : permSitePull σ p.1 + v = permSitePull σ q.1 + v := by
      rw [← htoOrb_eq p hp, ← htoOrb_eq q hq, hpq]
    have hpull : permSitePull σ p.1 = permSitePull σ q.1 := add_right_cancel hsite
    have hx : p.1 = q.1 := (Equiv.piCongrLeft (fun μ ↦ ZMod (N μ)) σ).symm.injective hpull
    have hpl_p : p.2 = pl := congrArg Prod.fst (hJ p hp)
    have hpl_q : q.2 = pl := congrArg Prod.fst (hJ q hq)
    exact Prod.ext hx (hpl_p.trans hpl_q.symm)
  set S : Finset (OrbitIdx N' n') := J.image toOrb
  have hS_card : S.card = J.card := Finset.card_image_of_injOn htoOrb_inj
  have htrans : ymExpect4D G s β N (fun U ↦
        ∏ p ∈ J, Real.exp (θ * (s 1 - s (plaquetteHolonomy4D U p)))) =
      ymExpect4D G s β N' (fun U ↦
        ∏ idx ∈ S, Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U
          (orbitSite (N := N') (n := n') idx)))) := by
    rw [← ymExpect4D_perm_axes G hs_inv β N σ, ← ymExpect4D_shiftConfig s β (-v)]
    congr 1; funext U
    rw [Finset.prod_image htoOrb_inj]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpl_p : p.2 = pl := congrArg Prod.fst (hJ p hp)
    have hval1 : s (plaquetteHolonomy4D (permLinkConfig G σ (shiftConfig (-v) U)) p) =
        plaqVal s 0 1 lt01 (shiftConfig (-v) U) (permSitePull σ p.1) := by
      have hp_eq : p = (p.1, pl) := Prod.ext rfl hpl_p
      rw [hp_eq]
      exact plaqVal_perm_rev hs_inv σ (shiftConfig (-v) U) p.1 pl.2 lt01
        (planePerm_one pl) (planePerm_zero pl)
    have hval2 : plaqVal s 0 1 lt01 (shiftConfig (-v) U) (permSitePull σ p.1) =
        plaqVal s 0 1 lt01 U (permSitePull σ p.1 + v) := by
      have hadd : permSitePull σ p.1 = (permSitePull σ p.1 + v) + (-v) := by abel
      conv_lhs => rw [hadd]
      exact plaqVal_shiftConfig s 0 1 lt01 (-v) U (permSitePull σ p.1 + v)
    rw [hval1, hval2, ← htoOrb_eq p hp]
  rw [htrans, ← hS_card]
  have hβ : 0 ≤ β := hθ0.trans hθβ
  have hv : 0 < ((probHaar G) W).toReal :=
    ENNReal.toReal_pos (hW.measure_pos (probHaar G) ⟨1, h1W⟩).ne' (measure_ne_top _ _)
  set V : ℕ := 2 * n' 0 * (2 * n' 1) * n' 2 * n' 3
  have hVpos : 0 < V :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Nat.two_pos (half_side_pos hN' 0))
      (Nat.mul_pos Nat.two_pos (half_side_pos hN' 1))) (half_side_pos hN' 2)) (half_side_pos hN' 3)
  have hVne : V ≠ 0 := hVpos.ne'
  have hcardL : Fintype.card (Link4D N') = 16 * V := by
    rw [card_link4D, Fin.prod_univ_four, hN' 0, hN' 1, hN' 2, hN' 3]; dsimp only [V]; ring
  have hcardP : (Fintype.card (Plaquette4D N') : ℝ) = 24 * (V : ℝ) := by
    have hnat : Fintype.card (Plaquette4D N') = 24 * V := by
      rw [card_plaquette4D, Fin.prod_univ_four, hN' 0, hN' 1, hN' 2, hN' 3]; dsimp only [V]; ring
    rw [hnat]; norm_num
  set K : ℝ := (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - m))
  have hK_nn : 0 ≤ K := mul_nonneg (pow_nonneg (inv_nonneg.mpr hv.le) 16) (Real.exp_pos _).le
  set Y : ℝ := ymExpect4D G s β N'
    (fun U ↦ evenOrbitProd (fun r ↦ Real.exp (θ * (s 1 - r))) s n' U)
  have hY_nn : 0 ≤ Y := ymExpect4D_nonneg G hs β N' fun U ↦ by
    unfold evenOrbitProd
    exact Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hA := ymExpect4D_evenOrbitProd_exp_mul_partition_le n' hN' hs hmax hθ0 hθβ
  rw [hcardP] at hA
  have hlow := wilsonPartition4D_ge_smallBall hs hW hm hβ N'
  rw [hcardL, hcardP] at hlow
  have hY_le_KV : Y ≤ K ^ V := by
    set c_low : ℝ := ((probHaar G) W).toReal ^ (16 * V) *
      Real.exp (β * (m * (24 * (V : ℝ))))
    have hc_pos : 0 < c_low := mul_pos (pow_pos hv _) (Real.exp_pos _)
    have h1 : Y * c_low ≤ Real.exp (β * (s 1 * (24 * (V : ℝ)))) :=
      (mul_le_mul_of_nonneg_left hlow hY_nn).trans hA
    have hvv : (((probHaar G) W).toReal⁻¹ ^ 16) ^ V * ((probHaar G) W).toReal ^ (16 * V) = 1 := by
      rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hv.ne', one_pow]
    have hee : Real.exp (24 * β * (s 1 - m)) ^ V * Real.exp (β * (m * (24 * (V : ℝ)))) =
        Real.exp (β * (s 1 * (24 * (V : ℝ)))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hid : K ^ V * c_low = Real.exp (β * (s 1 * (24 * (V : ℝ)))) := by
      dsimp only [K, c_low]
      calc ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - m))) ^ V *
            (((probHaar G) W).toReal ^ (16 * V) * Real.exp (β * (m * (24 * (V : ℝ)))))
          = ((((probHaar G) W).toReal⁻¹ ^ 16) ^ V * ((probHaar G) W).toReal ^ (16 * V)) *
              (Real.exp (24 * β * (s 1 - m)) ^ V * Real.exp (β * (m * (24 * (V : ℝ))))) := by
            rw [mul_pow]; ring
        _ = Real.exp (β * (s 1 * (24 * (V : ℝ)))) := by rw [hvv, hee, one_mul]
    rw [← hid] at h1
    exact le_of_mul_le_mul_right h1 hc_pos
  have hch : (ymExpect4D G s β N' (fun U ↦
        ∏ idx ∈ S, Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U
          (orbitSite (N := N') (n := n') idx))))) ^ V ≤ Y ^ S.card :=
    ymExpect4D_orbitSubset_chessboard n' hN' hs hs_conj hs_inv β
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      (fun _ ↦ Real.exp_pos _) S
  have hpow_le : (ymExpect4D G s β N' (fun U ↦
        ∏ idx ∈ S, Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U
          (orbitSite (N := N') (n := n') idx))))) ^ V ≤ (K ^ S.card) ^ V := by
    calc _ ≤ Y ^ S.card := hch
      _ ≤ (K ^ V) ^ S.card := pow_le_pow_left₀ hY_nn hY_le_KV S.card
      _ = (K ^ S.card) ^ V := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact le_of_pow_le_pow_left₀ hVne (pow_nonneg hK_nn S.card) hpow_le

private abbrev schfFaithfulRange {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    Subgroup (Matrix.unitaryGroup (Fin d) ℂ) :=
  (repToUnitaryHom F.rep).range

private instance instCompactSpaceSchfFaithfulRange {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    CompactSpace (schfFaithfulRange F) :=
  isCompact_iff_compactSpace.mp (isCompact_range (continuous_repToUnitaryHom F.rep))

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma isClosed_schfFaithfulRange {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    IsClosed (schfFaithfulRange F : Set (Matrix.unitaryGroup (Fin d) ℂ)) :=
  (isCompact_range (continuous_repToUnitaryHom F.rep)).isClosed

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma lieAlg_eq_lieTangent_schfFaithfulRange {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    F.lieAlg = lieTangent (schfFaithfulRange F) (isClosed_schfFaithfulRange F) := by
  ext X
  constructor
  · intro hX
    refine ⟨F.hLie_skew X hX, fun t ↦ ?_⟩
    obtain ⟨g, hg⟩ := F.hLie_exp X hX t
    exact ⟨g, Subtype.ext hg⟩
  · rintro ⟨hsk, hexp⟩
    refine F.hLie_maximal X hsk fun t ↦ ?_
    obtain ⟨g, hg⟩ := hexp t
    exact ⟨g, congrArg Subtype.val hg⟩

/-- **SCHF1c (`faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox`):**
    Volume-free 4D multi-plaquette exponential moment bound on **every** box of four even sides
    `N μ = 2 * n μ` (`n μ ≥ 1`) for **every** `FaithfulGaugeCarrier G d`, **every** single
    `PlaqClass24` class `cls`, and **every** finite subset `J ⊆ Plaquette4D N` in class `cls`:
    1. Sharp intrinsic Lie-algebra exponent `8 * finrank ℝ F.lieAlg` (`C_rate > 0` independent of
       `N, n, β, θ, cls, J`);
    2. Explicit closed-form representation-grid bound with
       `carrierRateConst d * β ^ (d * d * 16)`. -/
theorem faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β θ : ℝ}, 1 ≤ β → 0 ≤ θ → θ ≤ β →
      ∀ (cls : PlaqClass24) (J : Finset (Plaquette4D N)),
        (∀ p ∈ J, plaqTransverseClass p = cls) →
        ymExpect4D G F.wilsonPlaq β N (fun U ↦
            ∏ p ∈ J, Real.exp (θ * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
          (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg)) ^ J.card) ∧
    (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β θ : ℝ}, 1 ≤ β → 0 ≤ θ → θ ≤ β →
      ∀ (cls : PlaqClass24) (J : Finset (Plaquette4D N)),
        (∀ p ∈ J, plaqTransverseClass p = cls) →
        ymExpect4D G F.wilsonPlaq β N (fun U ↦
            ∏ p ∈ J, Real.exp (θ * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
          (carrierRateConst d * β ^ (d * d * 16)) ^ J.card) := by
  have hone_dim : charPlaq G F.rep 1 = (d : ℝ) := CarrierSmallBallRate4D.charPlaq_one_dim F.rep
  have hmax : ∀ g : G, charPlaq G F.rep g ≤ charPlaq G F.rep 1 := fun g ↦ by
    rw [hone_dim]; exact (le_abs_self _).trans (abs_charPlaq_le_dim G F.rep g)
  have hball_step : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ),
      (∀ μ, N μ = 2 * n μ) → ∀ {β θ ε : ℝ}, 0 < ε → 0 ≤ θ → θ ≤ β →
      ∀ (cls : PlaqClass24) (J : Finset (Plaquette4D N)),
        (∀ p ∈ J, plaqTransverseClass p = cls) →
        ymExpect4D G F.wilsonPlaq β N (fun U ↦
            ∏ p ∈ J, Real.exp (θ * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
          ((((probHaar G) {g : G | (d : ℝ) - charPlaq G F.rep g < ε}).toReal)⁻¹ ^ 16 *
            Real.exp (24 * β * ((d : ℝ) - ((d : ℝ) - 16 * ε)))) ^ J.card := by
    intro N _ n hN β θ ε hε hθ0 hθβ cls J hJ
    have hW : IsOpen {g : G | (d : ℝ) - charPlaq G F.rep g < ε} :=
      isOpen_lt (continuous_const.sub (continuous_charPlaq G F.rep)) continuous_const
    have h1W : (1 : G) ∈ {g : G | (d : ℝ) - charPlaq G F.rep g < ε} := by
      change (d : ℝ) - charPlaq G F.rep 1 < ε
      rw [hone_dim, sub_self]; exact hε
    have hsc := ymExpect4D_evenBox_singleClass_exp_le n hN
      (continuous_charPlaq G F.rep) (charPlaq_conj G F.rep) (charPlaq_inv G F.rep)
      hmax hW h1W (m := (d : ℝ) - 16 * ε)
      (fun a ha b hb c hc e he ↦ CarrierSmallBallRate4D.carrier_plaquette_floor F.rep ha hb hc he)
      hθ0 hθβ cls J hJ
    rw [hone_dim] at hsc
    exact hsc
  constructor
  · set d_𝔤 := Module.finrank ℝ F.lieAlg
    have hdim_eq : Module.finrank ℝ (lieTangent (schfFaithfulRange F)
        (isClosed_schfFaithfulRange F)) = d_𝔤 := by
      rw [← lieAlg_eq_lieTangent_schfFaithfulRange F]
    let ontoF : G →* schfFaithfulRange F := (repToUnitaryHom F.rep).rangeRestrict
    have honto_cont : Continuous ontoF := (continuous_repToUnitaryHom F.rep).subtype_mk _
    have honto_meas : Measurable ontoF := honto_cont.measurable
    have hmap_haar : Measure.map ontoF (probHaar G) = probHaar (schfFaithfulRange F) := by
      set μM : Measure (schfFaithfulRange F) := Measure.map ontoF (probHaar G)
      have hprob : IsProbabilityMeasure μM :=
        ⟨by rw [Measure.map_apply honto_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hleft : Measure.IsMulLeftInvariant μM := ⟨fun a ↦ by
        obtain ⟨ga, rfl⟩ := (repToUnitaryHom F.rep).rangeRestrict_surjective a
        dsimp only [μM]
        rw [Measure.map_map (measurable_const_mul (ontoF ga)) honto_meas]
        have hcomp : (fun x : schfFaithfulRange F ↦ ontoF ga * x) ∘ ontoF =
            ontoF ∘ (fun g : G ↦ ga * g) := funext fun g ↦ (ontoF.map_mul ga g).symm
        rw [hcomp, ← Measure.map_map honto_meas (measurable_const_mul ga), probHaar_mul_left G ga]⟩
      exact @eq_probHaar_of_isMulLeftInvariant_prob (schfFaithfulRange F) _ _ _ _ _ _ μM hleft hprob
    obtain ⟨C_lo, hClo_pos, hlo⟩ :=
      haarBall_lower_regular (schfFaithfulRange F) (isClosed_schfFaithfulRange F)
    rw [hdim_eq] at hlo
    set C_ball : ℝ := C_lo / (2 : ℝ) ^ d_𝔤
    have hCb_pos : 0 < C_ball := div_pos hClo_pos (by positivity)
    have hball : ∀ r : ℝ, 0 < r → r ≤ 1 →
        C_ball * r ^ d_𝔤 ≤
          ((probHaar G) {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2}).toReal := fun r hr0 hr1 ↦ by
      have hb := hlo (r / 2) (by linarith) (by linarith)
      have hsub : ontoF ⁻¹' haarBall (schfFaithfulRange F) (r / 2) ⊆
          {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2} := fun g hg ↦ by
        change (d : ℝ) - charPlaq G F.rep g < r ^ 2
        change frobNorm (((ontoF g).1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤ r / 2 at hg
        have hnn := frobNorm_nonneg (((ontoF g).1 : Matrix (Fin d) (Fin d) ℂ) - 1)
        have hsq : frobNorm (((ontoF g).1 : Matrix (Fin d) (Fin d) ℂ) - 1) ^ 2 ≤ (r / 2) ^ 2 :=
          pow_le_pow_left₀ hnn hg 2
        have hdef : 2 * ((d : ℝ) - charPlaq G F.rep g) =
            frobNorm (((ontoF g).1 : Matrix (Fin d) (Fin d) ℂ) - 1) ^ 2 := by
          have h2 := CarrierSmallBallRate4D.two_deficit_eq F.rep (1 : G) g
          rw [inv_one, one_mul] at h2
          rw [h2, ← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hv : ((ontoF g).1 : Matrix (Fin d) (Fin d) ℂ) i j = F.rep.ρ g i j := rfl
          have h1 : F.rep.ρ (1 : G) i j = (1 : Matrix (Fin d) (Fin d) ℂ) i j := by rw [F.rep.ρ_one]
          rw [Complex.normSq_apply, Matrix.sub_apply, hv, h1, Complex.sub_re, Complex.sub_im]
        have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
        nlinarith
      have hmap_eq : (probHaar (schfFaithfulRange F)).real
            (haarBall (schfFaithfulRange F) (r / 2)) =
          ((probHaar G) (ontoF ⁻¹' haarBall (schfFaithfulRange F) (r / 2))).toReal := by
        rw [MeasureTheory.measureReal_def, ← hmap_haar,
          Measure.map_apply honto_meas (measurableSet_haarBall (schfFaithfulRange F) (r / 2))]
      have hmono : ((probHaar G) (ontoF ⁻¹' haarBall (schfFaithfulRange F) (r / 2))).toReal ≤
          ((probHaar G) {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2}).toReal :=
        ENNReal.toReal_mono (measure_ne_top (probHaar G) _) (measure_mono hsub)
      have halg : C_ball * r ^ d_𝔤 = C_lo * (r / 2) ^ d_𝔤 := by
        dsimp [C_ball]; rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
      rw [halg]; exact (hb.trans_eq hmap_eq).trans hmono
    set C_rate : ℝ := C_ball⁻¹ ^ 16 * Real.exp 384
    refine ⟨C_rate, by positivity, fun {N} _ n hN {β θ} hβ hθ0 hθβ cls J hJ ↦ ?_⟩
    have hβ0 : 0 < β := by linarith
    have hsqrt : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
    set r : ℝ := 1 / Real.sqrt β
    have hr0 : 0 < r := div_pos zero_lt_one hsqrt
    have hr1 : r ≤ 1 := (div_le_one hsqrt).mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ)
    have hr2 : r ^ 2 = 1 / β := by dsimp [r]; rw [div_pow, one_pow, Real.sq_sqrt hβ0.le]
    have hPC := hball_step n hN (sq_pos_of_pos hr0) hθ0 hθβ cls J hJ
    have hexp : 24 * β * ((d : ℝ) - ((d : ℝ) - 16 * r ^ 2)) = 384 := by
      have h1 : 24 * β * ((d : ℝ) - ((d : ℝ) - 16 * r ^ 2)) = 384 * (β * r ^ 2) := by ring
      rw [h1, hr2, mul_one_div, div_self hβ0.ne', mul_one]
    rw [hexp] at hPC
    have hv := hball r hr0 hr1
    have hinv : (((probHaar G) {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2}).toReal)⁻¹ ^ 16 ≤
        ((C_ball * r ^ d_𝔤)⁻¹) ^ 16 :=
      pow_le_pow_left₀ (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (inv_anti₀ (mul_pos hCb_pos (pow_pos hr0 _)) hv) 16
    have hr_pow : ((r ^ d_𝔤)⁻¹) ^ 16 = β ^ (8 * d_𝔤) := by
      have hmul : d_𝔤 * 16 = 2 * (8 * d_𝔤) := by ring
      rw [← inv_pow, ← pow_mul, hmul, pow_mul, inv_pow, hr2, one_div, inv_inv]
    have halg : ((C_ball * r ^ d_𝔤)⁻¹) ^ 16 * Real.exp 384 = C_rate * β ^ (8 * d_𝔤) := by
      dsimp [C_rate]; rw [mul_inv, mul_pow, hr_pow]; ring
    have hbase_le : (((probHaar G) {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2}).toReal)⁻¹ ^ 16 *
          Real.exp 384 ≤ C_rate * β ^ (8 * d_𝔤) :=
      (mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le).trans_eq halg
    exact hPC.trans (pow_le_pow_left₀
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) 16) (Real.exp_pos _).le)
      hbase_le J.card)
  · intro N _ n hN β θ hβ hθ0 hθβ cls J hJ
    have hd1 : 1 ≤ d := le_trans (by norm_num) F.two_le_dim
    rcases Nat.eq_zero_or_pos J.card with hJ0 | hJpos
    · rw [hJ0, pow_zero]
      have hJe : J = ∅ := Finset.card_eq_zero.mp hJ0
      subst hJe
      simp only [Finset.prod_empty]
      exact (ymExpect4D_const G (continuous_charPlaq G F.rep) β N 1).le
    · have hX_nn : 0 ≤ ymExpect4D G F.wilsonPlaq β N (fun U ↦
          ∏ p ∈ J, Real.exp (θ * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) :=
        ymExpect4D_nonneg G (continuous_charPlaq G F.rep) β N fun U ↦
          Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
      have hbase_bound : ∀ ε : ℝ, 0 < ε →
          (ymExpect4D G F.wilsonPlaq β N (fun U ↦
              ∏ p ∈ J, Real.exp (θ * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))))) ^
              ((J.card : ℝ)⁻¹) ≤
            (((probHaar G) {g : G | (d : ℝ) - charPlaq G F.rep g < ε}).toReal)⁻¹ ^ 16 *
              Real.exp (24 * β * ((d : ℝ) - ((d : ℝ) - 16 * ε))) := fun ε hε ↦ by
        have hpc := hball_step n hN hε hθ0 hθβ cls J hJ
        set B : ℝ := (((probHaar G) {g : G | (d : ℝ) - charPlaq G F.rep g < ε}).toReal)⁻¹ ^ 16 *
          Real.exp (24 * β * ((d : ℝ) - ((d : ℝ) - 16 * ε)))
        have hB_nn : 0 ≤ B :=
          mul_nonneg (pow_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) 16) (Real.exp_pos _).le
        have hJc_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJpos
        have hrpow := Real.rpow_le_rpow hX_nn hpc (inv_nonneg.mpr hJc_pos.le)
        rw [← Real.rpow_natCast B J.card, ← Real.rpow_mul hB_nn,
          mul_inv_cancel₀ hJc_pos.ne', Real.rpow_one] at hrpow
        exact hrpow
      have hrate := CarrierSmallBallRate4D.carrier_rate_of_ballMoment F.rep hd1 hβ hbase_bound
      have hJc_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJpos
      have hrpow_back := Real.rpow_le_rpow (Real.rpow_nonneg hX_nn _) hrate hJc_pos.le
      rw [← Real.rpow_mul hX_nn, inv_mul_cancel₀ hJc_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hrpow_back
      exact hrpow_back

end OrbitMultiBound

end MultiPlaqEvenBox

/-! ## Section 2 (`SCHF2`): Open, Gauge-Invariant Spanning-Cut-Set Event `G_span`
    and Exact 100%-Small-Field Separating Shell Cut-Set Duality -/

section MetricAndCutSetDuality

private lemma torusCoordDist_self (M : ℕ) (u : ZMod M) : torusCoordDist M u u = 0 := by
  unfold torusCoordDist; simp

private lemma torusCoordDist_symm (M : ℕ) (u v : ZMod M) :
    torusCoordDist M u v = torusCoordDist M v u :=
  min_comm _ _

private lemma torusCoordDist_triangle {M : ℕ} [NeZero M] (a b c : ZMod M) :
    torusCoordDist M a c ≤ torusCoordDist M a b + torusCoordDist M b c := by
  have hadd_le : ∀ x y : ZMod M, (x + y).val ≤ x.val + y.val := fun x y ↦ by
    rw [ZMod.val_add]; exact Nat.mod_le _ _
  have hsub_le : ∀ x y : ZMod M, min (x - y).val (y - x).val ≤ x.val + y.val := fun x y ↦ by
    have hx : x.val < M := ZMod.val_lt x
    have hy : y.val < M := ZMod.val_lt y
    rcases le_total y.val x.val with hle | hle
    · refine (min_le_left _ _).trans ?_
      have hcast : x - y = ((x.val - y.val : ℕ) : ZMod M) := by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]; omega
    · refine (min_le_right _ _).trans ?_
      have hcast : y - x = ((y.val - x.val : ℕ) : ZMod M) := by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]; omega
  unfold torusCoordDist
  rcases min_cases (a - b).val (b - a).val with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases min_cases (b - c).val (c - b).val with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rw [h1, h2]
  · refine (min_le_left _ _).trans ?_
    have heq : a - c = (a - b) + (b - c) := by ring
    rw [heq]; exact hadd_le _ _
  · have heq1 : a - c = (a - b) - (c - b) := by ring
    have heq2 : c - a = (c - b) - (a - b) := by ring
    rw [heq1, heq2]; exact hsub_le (a - b) (c - b)
  · have heq1 : a - c = (b - c) - (b - a) := by ring
    have heq2 : c - a = (b - a) - (b - c) := by ring
    rw [heq1, heq2, min_comm]; exact hsub_le (b - a) (b - c)
  · refine (min_le_right _ _).trans ?_
    have heq : c - a = (c - b) + (b - a) := by ring
    rw [heq, add_comm]; exact hadd_le _ _

private lemma torusInfDist_self (M : ℕ) (x : Site4D (cube4 M)) : torusInfDist M x x = 0 := by
  unfold torusInfDist
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun μ _ ↦ le_of_eq (torusCoordDist_self M (x μ)))

private lemma torusInfDist_symm (M : ℕ) (x y : Site4D (cube4 M)) :
    torusInfDist M x y = torusInfDist M y x := by
  unfold torusInfDist
  exact Finset.sup_congr rfl fun μ _ ↦ torusCoordDist_symm M (x μ) (y μ)

private lemma torusInfDist_triangle {M : ℕ} [NeZero M] (x y z : Site4D (cube4 M)) :
    torusInfDist M x z ≤ torusInfDist M x y + torusInfDist M y z := by
  unfold torusInfDist
  refine Finset.sup_le fun μ _ ↦ ?_
  have ht := torusCoordDist_triangle (M := M) (x μ) (y μ) (z μ)
  have h1 : torusCoordDist M (x μ) (y μ) ≤
      Finset.univ.sup fun ν : Fin 4 ↦ torusCoordDist M (x ν) (y ν) :=
    Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (x ν) (y ν)) (Finset.mem_univ μ)
  have h2 : torusCoordDist M (y μ) (z μ) ≤
      Finset.univ.sup fun ν : Fin 4 ↦ torusCoordDist M (y ν) (z ν) :=
    Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (y ν) (z ν)) (Finset.mem_univ μ)
  omega

/-- Rough-site predicate on `cube4 M`: at least one of the `6` positive plaquettes based at `x`
    has character deficit `≥ ε₀`. -/
def isRoughSite4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) {M : ℕ}
    (U : Link4D (cube4 M) → G) (x : Site4D (cube4 M)) : Prop :=
  ∃ pl : PlaqPlane4D, ε₀ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (x, pl))

/-- Small-field-site predicate on `cube4 M`: every positive plaquette based at `x` has character
    deficit strictly below `ε₀`. -/
def isSmallFieldSite4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) {M : ℕ}
    (U : Link4D (cube4 M) → G) (x : Site4D (cube4 M)) : Prop :=
  ¬ isRoughSite4D F ε₀ U x

/-- `ℓ∞`-nearest-neighbor lattice path on `cube4 M`
    (every consecutive step has `torusInfDist ≤ 1`). -/
def IsLInfPath4D (M : ℕ) (γ : List (Site4D (cube4 M))) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < γ.length),
    torusInfDist M (γ[i]'(Nat.lt_of_succ_lt hi)) (γ[i + 1]'hi) ≤ 1

/-- A spanning rough-site `ℓ∞`-path across the closed annulus `{R ≤ torusInfDist M 0 x ≤ 2 * R}`
    from `torusInfDist M 0 = R` to `torusInfDist M 0 = 2 * R`. -/
def IsSpanningRoughPath4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) (M R : ℕ)
    (U : Link4D (cube4 M) → G) (γ : List (Site4D (cube4 M))) : Prop :=
  ∃ hne : γ ≠ [],
    IsLInfPath4D M γ ∧
    (∀ x ∈ γ, isRoughSite4D F ε₀ U x ∧ R ≤ torusInfDist M 0 x ∧ torusInfDist M 0 x ≤ 2 * R) ∧
    torusInfDist M 0 (γ.head hne) = R ∧
    torusInfDist M 0 (γ.getLast hne) = 2 * R

/-- **The Spanning-Cut-Set Good Event (`G_span`):** configurations on `cube4 M` admitting NO
    spanning rough-site `ℓ∞`-path across the annulus `[R, 2 * R]`. -/
def spanningCutSetGoodEvent4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) (M R : ℕ) :
    Set (Link4D (cube4 M) → G) :=
  {U | ¬ ∃ γ : List (Site4D (cube4 M)), IsSpanningRoughPath4D F ε₀ M R U γ}

private lemma isLInfPath4D_append_singleton {M : ℕ} {γ : List (Site4D (cube4 M))}
    (hne : γ ≠ []) (hpath : IsLInfPath4D M γ) {y : Site4D (cube4 M)}
    (hstep : torusInfDist M (γ.getLast hne) y ≤ 1) :
    IsLInfPath4D M (γ ++ [y]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i + 1 < γ.length
  · have h1 : (γ ++ [y])[i]'(by rw [List.length_append, List.length_singleton]; omega) =
        γ[i]'(Nat.lt_of_succ_lt hlt) := List.getElem_append_left (Nat.lt_of_succ_lt hlt)
    have h2 : (γ ++ [y])[i + 1]'(by rw [List.length_append, List.length_singleton]; omega) =
        γ[i + 1]'hlt := List.getElem_append_left hlt
    rw [h1, h2]
    exact hpath i hlt
  · have hi_eq : i + 1 = γ.length := by omega
    have hpos : 0 < γ.length := List.length_pos_iff.mpr hne
    have h1 : (γ ++ [y])[i]'(by rw [List.length_append, List.length_singleton]; omega) =
        γ.getLast hne := by
      rw [List.getElem_append_left (by omega : i < γ.length), List.getLast_eq_getElem]
      congr 1; omega
    have h2 : (γ ++ [y])[i + 1]'(by rw [List.length_append, List.length_singleton]; omega) = y := by
      rw [List.getElem_append_right (by omega : γ.length ≤ i + 1)]
      have h0 : i + 1 - γ.length = 0 := by omega
      simp [h0]
    rw [h1, h2]
    exact hstep

private lemma exists_nodup_spanningRoughPath_of_spanning {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) {M R : ℕ}
    {U : Link4D (cube4 M) → G} {γ₀ : List (Site4D (cube4 M))}
    (hγ₀ : IsSpanningRoughPath4D F ε₀ M R U γ₀) :
    ∃ γ : List (Site4D (cube4 M)), γ.Nodup ∧ IsSpanningRoughPath4D F ε₀ M R U γ := by
  classical
  have haux : ∀ k : ℕ, ∀ γ : List (Site4D (cube4 M)), γ.length ≤ k →
      IsSpanningRoughPath4D F ε₀ M R U γ →
      ∃ γ' : List (Site4D (cube4 M)), γ'.Nodup ∧ IsSpanningRoughPath4D F ε₀ M R U γ' := by
    intro k
    induction k with
    | zero =>
      intro γ hlen ⟨hne, _⟩
      exfalso
      exact hne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))
    | succ k ih =>
      intro γ hlen hspan
      by_cases hnd : γ.Nodup
      · exact ⟨γ, hnd, hspan⟩
      · obtain ⟨hne, hpath, hmem, hhd, hlast⟩ := hspan
        rw [List.Nodup, List.pairwise_iff_getElem] at hnd
        push Not at hnd
        obtain ⟨i, j, hi, hj, hlt, hij_eq⟩ := hnd
        set γ₁ : List (Site4D (cube4 M)) := γ.take (i + 1) ++ γ.drop (j + 1)
        have hlen₁ : γ₁.length = (i + 1) + (γ.length - (j + 1)) := by
          dsimp only [γ₁]
          rw [List.length_append, List.length_take, List.length_drop,
            Nat.min_eq_left (by omega : i + 1 ≤ γ.length)]
        have hlen_lt : γ₁.length < γ.length := by omega
        have hne₁ : γ₁ ≠ [] := by
          intro hemp
          have h0 : γ₁.length = 0 := by rw [hemp]; rfl
          omega
        have hmem₁ : ∀ x ∈ γ₁,
            isRoughSite4D F ε₀ U x ∧ R ≤ torusInfDist M 0 x ∧ torusInfDist M 0 x ≤ 2 * R := by
          intro x hx
          dsimp only [γ₁] at hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hmem x (List.mem_of_mem_take h1)
          · exact hmem x (List.mem_of_mem_drop h2)
        have hhd₁ : torusInfDist M 0 (γ₁.head hne₁) = R := by
          have h0 : γ₁.head hne₁ = γ.head hne := by
            rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
            dsimp only [γ₁]
            rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
          rw [h0]; exact hhd
        have hlast₁ : torusInfDist M 0 (γ₁.getLast hne₁) = 2 * R := by
          have hL : γ₁.getLast hne₁ = γ.getLast hne := by
            by_cases hjL : j + 1 = γ.length
            · have hdrop_nil : γ.drop (j + 1) = [] := by
                rw [List.drop_eq_nil_iff]; omega
              have hγ1_eq : γ₁ = γ.take (i + 1) := by dsimp [γ₁]; rw [hdrop_nil, List.append_nil]
              rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
              have he1 : γ₁[γ₁.length - 1]'(by omega) = γ[i]'hi := by
                simp only [hγ1_eq, List.getElem_take]
                congr 1; rw [List.length_take, Nat.min_eq_left (by omega)]; omega
              rw [he1, hij_eq]
              congr 1; omega
            · rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
              have hlen_t : (γ.take (i + 1)).length = i + 1 := by
                rw [List.length_take]; omega
              have hge_t : (γ.take (i + 1)).length ≤ γ₁.length - 1 := by omega
              dsimp only [γ₁]
              rw [List.getElem_append_right (by dsimp only [γ₁] at hge_t; exact hge_t),
                List.getElem_drop]
              congr 1
              rw [List.length_append, List.length_take, List.length_drop,
                Nat.min_eq_left (by omega : i + 1 ≤ γ.length)]
              omega
          rw [hL]; exact hlast
        have hpath₁ : IsLInfPath4D M γ₁ := by
          intro t ht
          have hlen_t : (γ.take (i + 1)).length = i + 1 := by
            rw [List.length_take]; omega
          by_cases ht1 : t + 1 < i + 1
          · have e1 : γ₁[t]'(Nat.lt_of_succ_lt ht) = γ[t]'(by omega) := by
              dsimp only [γ₁]
              rw [List.getElem_append_left (by omega), List.getElem_take]
            have e2 : γ₁[t + 1]'ht = γ[t + 1]'(by omega) := by
              dsimp only [γ₁]
              rw [List.getElem_append_left (by omega), List.getElem_take]
            rw [e1, e2]
            exact hpath t (by omega)
          · by_cases ht2 : t = i
            · have e1 : γ₁[t]'(Nat.lt_of_succ_lt ht) = γ[i]'hi := by
                dsimp only [γ₁]
                rw [List.getElem_append_left (by omega), List.getElem_take]
                congr 1
              have e2 : γ₁[t + 1]'ht = γ[j + 1]'(by omega) := by
                dsimp only [γ₁]
                rw [List.getElem_append_right (by omega), List.getElem_drop]
                congr 1; omega
              rw [e1, e2, hij_eq]
              exact hpath j (by omega)
            · have e1 : γ₁[t]'(Nat.lt_of_succ_lt ht) = γ[(j + 1) + (t - (i + 1))]'(by omega) := by
                dsimp only [γ₁]
                rw [List.getElem_append_right (by omega), List.getElem_drop]
                congr 1; omega
              have e2 : γ₁[t + 1]'ht = γ[(j + 1) + (t - (i + 1)) + 1]'(by omega) := by
                dsimp only [γ₁]
                rw [List.getElem_append_right (by omega), List.getElem_drop]
                congr 1; omega
              rw [e1, e2]
              exact hpath ((j + 1) + (t - (i + 1))) (by omega)
        exact ih γ₁ (by omega) ⟨hne₁, hpath₁, hmem₁, hhd₁, hlast₁⟩
  exact haux γ₀.length γ₀ le_rfl hγ₀

/-- **SCHF2 (`spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell`):**
    On any 4D torus `cube4 M` (`[NeZero M]`), for every `FaithfulGaugeCarrier G d` and `ε₀ : ℝ`:
    1. `spanningCutSetGoodEvent4D F ε₀ M R` is **open** (hence Borel `MeasurableSet`);
    2. `spanningCutSetGoodEvent4D F ε₀ M R` is **exact `G`-gauge invariant** under every
       `gaugeTransform4D g`;
    3. **Exact Separating Small-Field Shell Cut-Set Duality (`1 ≤ R`):**
       `U ∈ spanningCutSetGoodEvent4D F ε₀ M R` **iff** there exists a finite 100%-small-field
       separating shell `Σ : Finset (Site4D (cube4 M))` inside `{R ≤ torusInfDist M 0 x ≤ 2 * R}`
       blocking EVERY `ℓ∞`-nearest-neighbor path `π` from `torusInfDist M 0 ≤ R` to
       `2 * R ≤ torusInfDist M 0`. -/
theorem spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ)
    {M R : ℕ} [NeZero M] :
    IsOpen (spanningCutSetGoodEvent4D F ε₀ M R) ∧
    MeasurableSet (spanningCutSetGoodEvent4D F ε₀ M R) ∧
    (∀ (g : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      gaugeTransform4D g U ∈ spanningCutSetGoodEvent4D F ε₀ M R ↔
        U ∈ spanningCutSetGoodEvent4D F ε₀ M R) ∧
    (1 ≤ R → ∀ U : Link4D (cube4 M) → G,
      U ∈ spanningCutSetGoodEvent4D F ε₀ M R ↔
        ∃ S_cut : Finset (Site4D (cube4 M)),
          (∀ x ∈ S_cut, isSmallFieldSite4D F ε₀ U x ∧
            R ≤ torusInfDist M 0 x ∧ torusInfDist M 0 x ≤ 2 * R) ∧
          (∀ (π : List (Site4D (cube4 M))) (hne : π ≠ []),
            IsLInfPath4D M π →
            torusInfDist M 0 (π.head hne) ≤ R →
            2 * R ≤ torusInfDist M 0 (π.getLast hne) →
            ∃ x ∈ π, x ∈ S_cut)) := by
  classical
  have hrough_closed : ∀ x : Site4D (cube4 M),
      IsClosed {U : Link4D (cube4 M) → G | isRoughSite4D F ε₀ U x} := fun x ↦ by
    have heq : {U : Link4D (cube4 M) → G | isRoughSite4D F ε₀ U x} =
        ⋃ pl : PlaqPlane4D, {U | ε₀ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (x, pl))} := by
      ext U; simp [isRoughSite4D]
    rw [heq]
    refine isClosed_iUnion_of_finite fun pl ↦ ?_
    exact isClosed_le continuous_const
      (continuous_const.sub ((continuous_charPlaq G F.rep).comp
        (continuous_plaquetteHolonomy4D G (x, pl))))
  have hopen : IsOpen (spanningCutSetGoodEvent4D F ε₀ M R) := by
    rw [← isClosed_compl_iff]
    set S_site := Site4D (cube4 M)
    set K_max : ℕ := Fintype.card S_site
    let validList : List S_site → Prop := fun γ ↦
      ∃ hne : γ ≠ [], γ.Nodup ∧ IsLInfPath4D M γ ∧
        (∀ x ∈ γ, R ≤ torusInfDist M 0 x ∧ torusInfDist M 0 x ≤ 2 * R) ∧
        torusInfDist M 0 (γ.head hne) = R ∧ torusInfDist M 0 (γ.getLast hne) = 2 * R
    have hfin_valid : {γ : List S_site | validList γ}.Finite := by
      let decode : (Σ k : Fin (K_max + 1), Fin k.1 → S_site) → List S_site :=
        fun p ↦ List.ofFn p.2
      refine (Set.finite_range decode).subset fun γ hγ ↦ ?_
      obtain ⟨_, hnd, _⟩ := hγ
      have hlen_le : γ.length ≤ K_max := by
        calc γ.length = γ.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
          _ ≤ Fintype.card S_site := Finset.card_le_univ _
      refine ⟨⟨⟨γ.length, Nat.lt_succ_of_le hlen_le⟩, fun i ↦ γ[i.1]'i.2⟩, ?_⟩
      dsimp only [decode]
      exact List.ofFn_getElem (xs := γ)
    have hcompl_eq : (spanningCutSetGoodEvent4D F ε₀ M R)ᶜ =
        ⋃ γ ∈ {γ : List S_site | validList γ},
          ⋂ x ∈ γ, {U : Link4D (cube4 M) → G | isRoughSite4D F ε₀ U x} := by
      ext U
      simp only [Set.mem_compl_iff, spanningCutSetGoodEvent4D, Set.mem_ofPred_eq, not_not,
        Set.mem_iUnion, Set.mem_iInter, exists_prop]
      constructor
      · intro ⟨γ₀, hγ₀⟩
        obtain ⟨γ, hnd, hne, hpath, hmem, hhd, hlast⟩ :=
          exists_nodup_spanningRoughPath_of_spanning F ε₀ hγ₀
        exact ⟨γ, ⟨hne, hnd, hpath, fun x hx ↦ (hmem x hx).2, hhd, hlast⟩,
          fun x hx ↦ (hmem x hx).1⟩
      · rintro ⟨γ, ⟨hne, _, hpath, hring, hhd, hlast⟩, hrough⟩
        exact ⟨γ, hne, hpath, fun x hx ↦ ⟨hrough x hx, hring x hx⟩, hhd, hlast⟩
    rw [hcompl_eq]
    refine hfin_valid.isClosed_biUnion fun γ _ ↦ ?_
    exact isClosed_biInter fun x _ ↦ hrough_closed x
  have hgauge : ∀ (g : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      gaugeTransform4D g U ∈ spanningCutSetGoodEvent4D F ε₀ M R ↔
        U ∈ spanningCutSetGoodEvent4D F ε₀ M R := by
    intro g U
    have hrough_gt : ∀ x : Site4D (cube4 M),
        isRoughSite4D F ε₀ (gaugeTransform4D g U) x ↔ isRoughSite4D F ε₀ U x := fun x ↦ by
      unfold isRoughSite4D
      refine exists_congr fun pl ↦ ?_
      rw [plaquetteHolonomy4D_gaugeTransform]
      change ε₀ ≤ (d : ℝ) - charPlaq G F.rep _ ↔ ε₀ ≤ (d : ℝ) - charPlaq G F.rep _
      rw [charPlaq_conj]
    simp only [spanningCutSetGoodEvent4D, Set.mem_ofPred_eq, IsSpanningRoughPath4D, hrough_gt]
  refine ⟨hopen, hopen.measurableSet, hgauge, fun hR1 U ↦ ?_⟩
  constructor
  · intro hgood
    let inAnn : Site4D (cube4 M) → Prop :=
      fun x ↦ R ≤ torusInfDist M 0 x ∧ torusInfDist M 0 x ≤ 2 * R
    let Reach : Site4D (cube4 M) → Prop := fun x ↦
      ∃ (γ : List (Site4D (cube4 M))) (hne : γ ≠ []),
        IsLInfPath4D M γ ∧
        (∀ y ∈ γ, isRoughSite4D F ε₀ U y ∧ inAnn y) ∧
        torusInfDist M 0 (γ.head hne) = R ∧ γ.getLast hne = x
    let S_cut : Finset (Site4D (cube4 M)) := Finset.univ.filter fun x ↦
      isSmallFieldSite4D F ε₀ U x ∧ inAnn x ∧
        (torusInfDist M 0 x = R ∨ ∃ y : Site4D (cube4 M), Reach y ∧ torusInfDist M y x ≤ 1)
    refine ⟨S_cut, fun x hx ↦ ?_, fun π hne hpath hhd hlast ↦ ?_⟩
    · have hfx := (Finset.mem_filter.mp hx).2
      exact ⟨hfx.1, hfx.2.1⟩
    · -- Discrete IVT: last index `i₀` with `dist ≤ R` has `dist = R`;
      -- first index `i₁ > i₀` with `2 * R ≤ dist` has `dist = 2 * R`.
      have hlen_pos : 0 < π.length := List.length_pos_iff.mpr hne
      set idxLeR : Finset (Fin π.length) :=
        Finset.univ.filter fun i ↦ torusInfDist M 0 (π[i.1]'i.2) ≤ R
      have h0_mem : (⟨0, hlen_pos⟩ : Fin π.length) ∈ idxLeR := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rwa [← List.head_eq_getElem_zero hne]
      obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image idxLeR (fun i : Fin π.length ↦ i.1)
        ⟨⟨0, hlen_pos⟩, h0_mem⟩
      have hi₀_leR : torusInfDist M 0 (π[i₀.1]'i₀.2) ≤ R := (Finset.mem_filter.mp hi₀_mem).2
      have hi₀_lt : i₀.1 + 1 < π.length := by
        by_contra hge
        have heq_last : i₀.1 = π.length - 1 := by omega
        have hlast_eq : π[i₀.1]'i₀.2 = π.getLast hne := by
          rw [List.getLast_eq_getElem]; congr 1
        rw [hlast_eq] at hi₀_leR
        omega
      have hi₀_eqR : torusInfDist M 0 (π[i₀.1]'i₀.2) = R := by
        by_contra hneR
        have hltR : torusInfDist M 0 (π[i₀.1]'i₀.2) < R := lt_of_le_of_ne hi₀_leR hneR
        have hstep := hpath i₀.1 hi₀_lt
        have htri := torusInfDist_triangle (M := M) 0 (π[i₀.1]'i₀.2) (π[i₀.1 + 1]'hi₀_lt)
        have hnext_mem : (⟨i₀.1 + 1, hi₀_lt⟩ : Fin π.length) ∈ idxLeR :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        have hle := hi₀_max ⟨i₀.1 + 1, hi₀_lt⟩ hnext_mem
        dsimp only at hle; omega
      set idxGe2R : Finset (Fin π.length) := Finset.univ.filter fun i ↦
        i₀.1 < i.1 ∧ 2 * R ≤ torusInfDist M 0 (π[i.1]'i.2)
      have hlast_mem : (⟨π.length - 1, by omega⟩ : Fin π.length) ∈ idxGe2R := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
        dsimp only
        rwa [← List.getLast_eq_getElem hne]
      obtain ⟨i₁, hi₁_mem, hi₁_min⟩ := Finset.exists_min_image idxGe2R (fun i : Fin π.length ↦ i.1)
        ⟨⟨π.length - 1, by omega⟩, hlast_mem⟩
      obtain ⟨hi₀_lt_i₁, hi₁_ge2R⟩ := (Finset.mem_filter.mp hi₁_mem).2
      have hmid_inAnn : ∀ (k : ℕ) (hk : k < π.length), i₀.1 ≤ k → k ≤ i₁.1 →
          inAnn (π[k]'hk) := fun k hk hlo hhi ↦ by
        refine ⟨?_, ?_⟩
        · by_cases hkeq : k = i₀.1
          · subst hkeq; omega
          · by_contra hltR
            push Not at hltR
            have hmem_k : (⟨k, hk⟩ : Fin π.length) ∈ idxLeR :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
            have := hi₀_max ⟨k, hk⟩ hmem_k
            dsimp only at this; omega
        · by_cases hkeq : k = i₁.1
          · subst hkeq
            have hprev_lt : i₁.1 - 1 < π.length := by omega
            have hprev_lt2R : torusInfDist M 0 (π[i₁.1 - 1]'hprev_lt) < 2 * R := by
              by_cases hp0 : i₁.1 - 1 = i₀.1
              · have heq : π[i₁.1 - 1]'hprev_lt = π[i₀.1]'i₀.2 := by congr 1
                rw [heq]; omega
              · by_contra hge
                push Not at hge
                have hmem_p : (⟨i₁.1 - 1, hprev_lt⟩ : Fin π.length) ∈ idxGe2R :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hge⟩
                have := hi₁_min ⟨i₁.1 - 1, hprev_lt⟩ hmem_p
                dsimp only at this; omega
            have hstep := hpath (i₁.1 - 1) (by omega)
            have htri := torusInfDist_triangle (M := M) 0 (π[i₁.1 - 1]'hprev_lt)
              (π[i₁.1 - 1 + 1]'(by omega))
            have heq1 : π[i₁.1 - 1 + 1]'(by omega) = π[i₁.1]'i₁.2 := by congr 1; omega
            rw [heq1] at htri hstep; omega
          · by_contra hgt2R
            push Not at hgt2R
            have hk_ne_i0 : k ≠ i₀.1 := by
              intro hki0
              have heq : π[k]'hk = π[i₀.1]'i₀.2 := by congr 1
              rw [heq] at hgt2R
              omega
            have hmem_k : (⟨k, hk⟩ : Fin π.length) ∈ idxGe2R :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
            have := hi₁_min ⟨k, hk⟩ hmem_k
            dsimp only at this; omega
      have hi₁_eq2R : torusInfDist M 0 (π[i₁.1]'i₁.2) = 2 * R :=
        le_antisymm (hmid_inAnn i₁.1 i₁.2 (by omega) le_rfl).2 hi₁_ge2R
      by_cases hstart_sf : isSmallFieldSite4D F ε₀ U (π[i₀.1]'i₀.2)
      · refine ⟨π[i₀.1]'i₀.2, List.getElem_mem i₀.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact ⟨hstart_sf, hmid_inAnn i₀.1 i₀.2 le_rfl (by omega), Or.inl hi₀_eqR⟩
      · have hstart_rough : isRoughSite4D F ε₀ U (π[i₀.1]'i₀.2) := by
          unfold isSmallFieldSite4D at hstart_sf; exact not_not.mp hstart_sf
        have hi₀_reach : Reach (π[i₀.1]'i₀.2) := by
          refine ⟨[π[i₀.1]'i₀.2], List.cons_ne_nil _ _, ?_, ?_, ?_, rfl⟩
          · intro j hj; simp at hj
          · intro y hy; rw [List.mem_singleton.mp hy]
            exact ⟨hstart_rough, hmid_inAnn i₀.1 i₀.2 le_rfl (by omega)⟩
          · exact hi₀_eqR
        have hi₁_not_reach : ¬ Reach (π[i₁.1]'i₁.2) := by
          rintro ⟨γ, hneγ, hpathγ, hmemγ, hhdγ, hlastγ⟩
          apply hgood
          exact ⟨γ, hneγ, hpathγ, hmemγ, hhdγ, hlastγ.symm ▸ hi₁_eq2R⟩
        set idxUnreach : Finset (Fin π.length) := Finset.univ.filter fun k ↦
          i₀.1 ≤ k.1 ∧ k.1 ≤ i₁.1 ∧ ¬ Reach (π[k.1]'k.2)
        have hi₁_un : i₁ ∈ idxUnreach :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, le_rfl, hi₁_not_reach⟩
        obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image idxUnreach
          (fun k : Fin π.length ↦ k.1) ⟨i₁, hi₁_un⟩
        obtain ⟨hk₀_lo, hk₀_hi, hk₀_nr⟩ := (Finset.mem_filter.mp hk₀_mem).2
        have hk₀_gt : i₀.1 < k₀.1 := by
          by_contra hle
          have heq : k₀.1 = i₀.1 := by omega
          have hget : π[k₀.1]'k₀.2 = π[i₀.1]'i₀.2 := by congr 1
          exact hk₀_nr (hget.symm ▸ hi₀_reach)
        have hprev_lt : k₀.1 - 1 < π.length := by omega
        have hprev_reach : Reach (π[k₀.1 - 1]'hprev_lt) := by
          by_contra hnr
          have hmem_p : (⟨k₀.1 - 1, hprev_lt⟩ : Fin π.length) ∈ idxUnreach :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
              by dsimp only; omega, hnr⟩
          have := hk₀_min ⟨k₀.1 - 1, hprev_lt⟩ hmem_p
          dsimp only at this; omega
        have hstep_prev : torusInfDist M (π[k₀.1 - 1]'hprev_lt) (π[k₀.1]'k₀.2) ≤ 1 := by
          have hs := hpath (k₀.1 - 1) (by omega)
          have heq : π[k₀.1 - 1 + 1]'(by omega) = π[k₀.1]'k₀.2 := by congr 1; omega
          rwa [heq] at hs
        have hk₀_sf : isSmallFieldSite4D F ε₀ U (π[k₀.1]'k₀.2) := by
          intro hrough
          obtain ⟨γ, hneγ, hpathγ, hmemγ, hhdγ, hlastγ⟩ := hprev_reach
          apply hk₀_nr
          refine ⟨γ ++ [π[k₀.1]'k₀.2], List.append_ne_nil_of_left_ne_nil hneγ _,
            isLInfPath4D_append_singleton hneγ hpathγ (hlastγ.symm ▸ hstep_prev), ?_, ?_, ?_⟩
          · intro y hy
            rcases List.mem_append.mp hy with h1 | h2
            · exact hmemγ y h1
            · rw [List.mem_singleton.mp h2]
              exact ⟨hrough, hmid_inAnn k₀.1 k₀.2 hk₀_lo hk₀_hi⟩
          · rw [List.head_append_of_ne_nil hneγ]; exact hhdγ
          · exact List.getLast_append_singleton γ
        refine ⟨π[k₀.1]'k₀.2, List.getElem_mem k₀.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact ⟨hk₀_sf, hmid_inAnn k₀.1 k₀.2 hk₀_lo hk₀_hi,
          Or.inr ⟨π[k₀.1 - 1]'hprev_lt, hprev_reach, hstep_prev⟩⟩
  · rintro ⟨S_cut, hS_sf, hS_cut⟩ ⟨γ, hne, hpath, hmem, hhd, hlast⟩
    obtain ⟨x, hxγ, hxS⟩ := hS_cut γ hne hpath hhd.le hlast.ge
    exact (hS_sf x hxS).1 (hmem x hxγ).1

end MetricAndCutSetDuality



open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.PlaquetteChessboard4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.PerturbativeUVDriftCone4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.LorentzForwardTube4D (pow_mul_exp_neg_le)
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.AllTwentySimpleFamiliesComplete4D

/-! ## Section 3 (`SCHF3`): Unconditional All-Family `hlf` Discharge (`0` `(UNB)` Premise) &
    Direct `hlf`-Free Scalar (`USAA3b`) + Multi-Channel (`CLLC2`) `hann_uv` / `hoffB` Reductions -/

section WalkCountAndHlfDischarge

private abbrev WalkCode (R : ℕ) : Type :=
  (Fin 4 → Fin (2 * R + 1)) × (Fin R → (Fin 4 → Fin 3))

private abbrev BadTuple (R : ℕ) : Type :=
  WalkCode R × PlaqClass24 × (Fin (R + 1) → Bool)

private def decodeWalkNat (M R : ℕ) (w : WalkCode R) : ℕ → Site4D (cube4 M)
  | 0 => fun μ ↦ (((w.1 μ : ℕ) : ℤ) - (R : ℤ) : ZMod M)
  | k + 1 =>
    if hk : k < R then
      fun μ ↦ decodeWalkNat M R w k μ +
        ((((w.2 ⟨k, hk⟩ μ : ℕ) : ℤ) - 1 : ℤ) : ZMod (cube4 M μ))
    else
      decodeWalkNat M R w k

private def decodeWalk (M R : ℕ) (w : WalkCode R) (i : Fin (R + 1)) : Site4D (cube4 M) :=
  decodeWalkNat M R w i.1

private def badPlaqs (M R : ℕ) [NeZero M] (t : BadTuple R) : Finset (Plaquette4D (cube4 M)) :=
  (Finset.univ.filter fun i : Fin (R + 1) ↦
    t.2.2 i = true ∧ plaqTransverseClass (decodeWalk M R t.1 i, t.2.1.1) = t.2.1).image
    fun i ↦ (decodeWalk M R t.1 i, t.2.1.1)

private def validBadTuples (M R : ℕ) [NeZero M] : Finset (BadTuple R) :=
  Finset.univ.filter fun t : BadTuple R ↦ R / 24 + 1 ≤ (badPlaqs M R t).card

private lemma card_badTuple (R : ℕ) :
    Fintype.card (BadTuple R) = (2 * R + 1) ^ 4 * 81 ^ R * 24 * 2 ^ (R + 1) := by
  have hwalk : Fintype.card (WalkCode R) = (2 * R + 1) ^ 4 * 81 ^ R := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have h81 : (3 : ℕ) ^ 4 = 81 := by decide
    rw [h81]
  rw [Fintype.card_prod, hwalk, Fintype.card_prod, card_plaqClass24, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  ring

private lemma exists_ballCode_of_torusCoordDist_le {M R : ℕ} [NeZero M] {u : ZMod M}
    (hu : torusCoordDist M 0 u ≤ R) :
    ∃ c : Fin (2 * R + 1), (((c : ℕ) : ℤ) - (R : ℤ) : ZMod M) = u := by
  unfold torusCoordDist at hu
  rw [zero_sub, sub_zero] at hu
  rcases min_le_iff.mp hu with hneg | hpos
  · refine ⟨⟨R - (-u).val, by omega⟩, ?_⟩
    have hsub : (((R - (-u).val : ℕ) : ℤ) - (R : ℤ)) = -(((-u).val : ℕ) : ℤ) := by omega
    dsimp only
    rw [← Int.cast_sub, hsub, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_neg]
  · refine ⟨⟨R + u.val, by omega⟩, ?_⟩
    have hadd : (((R + u.val : ℕ) : ℤ) - (R : ℤ)) = ((u.val : ℕ) : ℤ) := by omega
    dsimp only
    rw [← Int.cast_sub, hadd, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma exists_stepCode_of_torusCoordDist_le_one {M : ℕ} [NeZero M] {u v : ZMod M}
    (huv : torusCoordDist M u v ≤ 1) :
    ∃ δ : Fin 3, u + ((((δ : ℕ) : ℤ) - 1 : ℤ) : ZMod M) = v := by
  unfold torusCoordDist at huv
  rcases min_le_iff.mp huv with h1 | h2
  · refine ⟨⟨1 - (u - v).val, by omega⟩, ?_⟩
    have hsub : (((1 - (u - v).val : ℕ) : ℤ) - 1) = -(((u - v).val : ℕ) : ℤ) := by omega
    rw [hsub, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
  · refine ⟨⟨1 + (v - u).val, by omega⟩, ?_⟩
    have hadd : (((1 + (v - u).val : ℕ) : ℤ) - 1) = (((v - u).val : ℕ) : ℤ) := by omega
    rw [hadd, Int.cast_natCast, ZMod.natCast_zmod_val]; ring

private lemma exists_walkCode_of_prefix {M R : ℕ} [NeZero M]
    (p : List (Site4D (cube4 M))) (hlen : p.length = R + 1)
    (hpath : IsLInfPath4D M p)
    (hhd : torusInfDist M 0 (p[0]'(by omega)) ≤ R) :
    ∃ w : WalkCode R, ∀ i : Fin (R + 1), decodeWalk M R w i = p[i.1]'(by omega) := by
  have hcoord0 : ∀ μ : Fin 4, ∃ c : Fin (2 * R + 1),
      (((c : ℕ) : ℤ) - (R : ℤ) : ZMod M) = (p[0]'(by omega)) μ := fun μ ↦ by
    refine exists_ballCode_of_torusCoordDist_le ?_
    exact (Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (0 : ZMod M)
      ((p[0]'(by omega)) ν)) (Finset.mem_univ μ)).trans hhd
  choose c0 hc0 using hcoord0
  have hstep : ∀ (k : Fin R) (μ : Fin 4), ∃ δ : Fin 3,
      (p[k.1]'(by omega)) μ + ((((δ : ℕ) : ℤ) - 1 : ℤ) : ZMod (cube4 M μ)) =
        (p[k.1 + 1]'(by omega)) μ := by
    intro k μ
    refine exists_stepCode_of_torusCoordDist_le_one ?_
    have hp := hpath k.1 (by omega)
    exact (Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M
      ((p[k.1]'(by omega)) ν) ((p[k.1 + 1]'(by omega)) ν)) (Finset.mem_univ μ)).trans hp
  choose step hstep_eq using hstep
  refine ⟨(c0, step), fun i ↦ ?_⟩
  have hind : ∀ (k : ℕ) (hk : k < R + 1), decodeWalkNat M R (c0, step) k = p[k]'(by omega) := by
    intro k
    induction k with
    | zero =>
      intro _
      ext μ; exact hc0 μ
    | succ k ih =>
      intro hk
      have hkR : k < R := by omega
      simp only [decodeWalkNat, hkR, ↓reduceDIte]
      ext μ
      rw [ih (by omega)]
      exact hstep_eq ⟨k, hkR⟩ μ
  exact hind i.1 i.2

private lemma length_ge_of_spanningRoughPath {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} {F : FaithfulGaugeCarrier G d} {ε₀ : ℝ} {M R : ℕ} [NeZero M]
    {U : Link4D (cube4 M) → G} {γ : List (Site4D (cube4 M))}
    (hspan : IsSpanningRoughPath4D F ε₀ M R U γ) :
    R + 1 ≤ γ.length := by
  obtain ⟨hne, hpath, _, hhd, hlast⟩ := hspan
  have hlen_pos : 0 < γ.length := List.length_pos_iff.mpr hne
  have hdist : ∀ (k : ℕ) (hk : k < γ.length),
      torusInfDist M 0 (γ[k]'hk) ≤ torusInfDist M 0 (γ[0]'hlen_pos) + k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have htri := torusInfDist_triangle (M := M) 0 (γ[k]'(by omega)) (γ[k + 1]'hk)
      have hst := hpath k hk
      have hprev := ih (by omega)
      omega
  have hL := hdist (γ.length - 1) (by omega)
  have h0 : γ[0]'hlen_pos = γ.head hne := (List.head_eq_getElem_zero hne).symm
  have h1 : γ[γ.length - 1]'(by omega) = γ.getLast hne := (List.getLast_eq_getElem hne).symm
  rw [h0, h1, hhd, hlast] at hL
  omega

private lemma exists_badTuple_of_not_mem_spanningCutSet
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) {M R : ℕ} [NeZero M]
    {U : Link4D (cube4 M) → G} (hU : U ∈ (spanningCutSetGoodEvent4D F ε₀ M R)ᶜ) :
    ∃ t ∈ validBadTuples M R,
      ∀ q ∈ badPlaqs M R t,
        ε₀ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q) := by
  classical
  rw [Set.mem_compl_iff, spanningCutSetGoodEvent4D, Set.mem_ofPred_eq, not_not] at hU
  obtain ⟨γ₀, hγ₀⟩ := hU
  obtain ⟨γ, hnd, hspan⟩ := exists_nodup_spanningRoughPath_of_spanning F ε₀ hγ₀
  have hlen_ge : R + 1 ≤ γ.length := length_ge_of_spanningRoughPath hspan
  obtain ⟨hne, hpath, hmem, hhd, _⟩ := hspan
  set p : List (Site4D (cube4 M)) := γ.take (R + 1)
  have hp_len : p.length = R + 1 := by
    dsimp only [p]; rw [List.length_take, Nat.min_eq_left hlen_ge]
  have hp_nd : p.Nodup := hnd.take
  have hp_path : IsLInfPath4D M p := fun i hi ↦ by
    have hi_lt : i + 1 < γ.length := by omega
    have e1 : p[i]'(Nat.lt_of_succ_lt hi) = γ[i]'(by omega) := List.getElem_take
    have e2 : p[i + 1]'hi = γ[i + 1]'hi_lt := List.getElem_take
    rw [e1, e2]
    exact hpath i hi_lt
  have hp_hd : torusInfDist M 0 (p[0]'(by omega)) ≤ R := by
    have e0 : p[0]'(by omega) = γ.head hne := by
      rw [List.head_eq_getElem_zero]; exact List.getElem_take
    rw [e0, hhd]
  obtain ⟨w, hw⟩ := exists_walkCode_of_prefix p hp_len hp_path hp_hd
  have hrough_i : ∀ i : Fin (R + 1), ∃ pl : PlaqPlane4D,
      ε₀ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (decodeWalk M R w i, pl)) := fun i ↦ by
    have hmem_p : decodeWalk M R w i ∈ γ := by
      rw [hw i]
      exact List.mem_of_mem_take (List.getElem_mem (by omega : i.1 < p.length))
    exact (hmem _ hmem_p).1
  choose pl_of hpl_of using hrough_i
  let cls_of : Fin (R + 1) → PlaqClass24 :=
    fun i ↦ plaqTransverseClass (decodeWalk M R w i, pl_of i)
  -- Pigeonhole over the `24` classes of `PlaqClass24`
  have hex_cls : ∃ c₀ : PlaqClass24,
      R / 24 + 1 ≤ (Finset.univ.filter fun i : Fin (R + 1) ↦ cls_of i = c₀).card := by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ c : PlaqClass24,
        (Finset.univ.filter fun i : Fin (R + 1) ↦ cls_of i = c).card = R + 1 := by
      have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin (R + 1))))
        (t := (Finset.univ : Finset PlaqClass24)) (g := cls_of)
      simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hsum_le : ∑ c : PlaqClass24,
        (Finset.univ.filter fun i : Fin (R + 1) ↦ cls_of i = c).card ≤
        ∑ _c : PlaqClass24, (R / 24) :=
      Finset.sum_le_sum fun c _ ↦ Nat.le_of_lt_succ (hall c)
    rw [hsum_eq, Finset.sum_const, Finset.card_univ, card_plaqClass24, smul_eq_mul] at hsum_le
    omega
  obtain ⟨c₀, hc₀⟩ := hex_cls
  let S_i : Finset (Fin (R + 1)) := Finset.univ.filter fun i : Fin (R + 1) ↦ cls_of i = c₀
  let mask : Fin (R + 1) → Bool := fun i ↦ decide (i ∈ S_i)
  let t : BadTuple R := (w, c₀, mask)
  have hpl_eq : ∀ i ∈ S_i, pl_of i = c₀.1 := fun i hi ↦ by
    have hcls : cls_of i = c₀ := (Finset.mem_filter.mp hi).2
    exact congrArg Prod.fst hcls
  have hsub_idx : S_i ⊆ Finset.univ.filter fun i : Fin (R + 1) ↦
      t.2.2 i = true ∧ plaqTransverseClass (decodeWalk M R t.1 i, t.2.1.1) = t.2.1 := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp [t, mask, hi]
    · have hcls : cls_of i = c₀ := (Finset.mem_filter.mp hi).2
      have hp1 : pl_of i = c₀.1 := hpl_eq i hi
      dsimp only [t, cls_of] at hcls ⊢
      rwa [← hp1]
  have hinj_decode :
      Set.InjOn (fun i : Fin (R + 1) ↦ (decodeWalk M R w i, c₀.1)) (S_i : Set _) := by
    intro a _ b _ hab
    have hsite : decodeWalk M R w a = decodeWalk M R w b := congrArg Prod.fst hab
    rw [hw a, hw b] at hsite
    have hpw := List.pairwise_iff_getElem.mp hp_nd
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact absurd hsite (hpw a.1 b.1 (by omega) (by omega) hlt)
    · exact Fin.ext heq
    · exact absurd hsite.symm (hpw b.1 a.1 (by omega) (by omega) hgt)
  have hcard_ge : R / 24 + 1 ≤ (badPlaqs M R t).card := by
    have himg_sub : S_i.image (fun i : Fin (R + 1) ↦ (decodeWalk M R w i, c₀.1)) ⊆
        badPlaqs M R t := Finset.image_subset_image hsub_idx
    calc R / 24 + 1 ≤ S_i.card := hc₀
      _ = (S_i.image (fun i : Fin (R + 1) ↦ (decodeWalk M R w i, c₀.1))).card :=
          (Finset.card_image_of_injOn hinj_decode).symm
      _ ≤ (badPlaqs M R t).card := Finset.card_le_card himg_sub
  refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_ge⟩, fun q hq ↦ ?_⟩
  obtain ⟨i, hi_filt, rfl⟩ := Finset.mem_image.mp hq
  have hi_mask : mask i = true := (Finset.mem_filter.mp hi_filt).2.1
  have hi_mem : i ∈ S_i := by simpa [mask] using hi_mask
  rw [← hpl_eq i hi_mem]
  exact hpl_of i

/-- **SCHF3a (`spanningCutSet_badEvent_expect_le_evenBox`):**
    Volume-free exponential tail bound for `(spanningCutSetGoodEvent4D F ε₀ M R)ᶜ` on **every**
    even cube `cube4 M` (`M = 2 * n`, `n ≥ 1`), **every** `R ≥ 1`, and **every**
    `FaithfulGaugeCarrier G d` (`0` `(UNB)` premise):
    whenever `1 ≤ β` satisfies
    `C_rate * β ^ (8 * finrank ℝ F.lieAlg) * exp(-(β * ε₀)) ≤ (200 * exp kappaBanachUV)⁻¹ ^ 24`,
    `ymExpect4D ... ((spanningCutSetGoodEvent4D F ε₀ M R)ᶜ.indicator 1) ≤
      (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) * exp(-(kappaBanachUV * R))`. -/
theorem spanningCutSet_badEvent_expect_le_evenBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {M n R : ℕ} [NeZero M], M = 2 * n → 1 ≤ R →
      ∀ {β ε₀ : ℝ}, 1 ≤ β →
        C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * ε₀)) ≤
          ((200 * Real.exp kappaBanachUV)⁻¹) ^ 24 →
        ymExpect4D G F.wilsonPlaq β (cube4 M)
            ((spanningCutSetGoodEvent4D F ε₀ M R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
            Real.exp (-(kappaBanachUV * (R : ℝ))) := by
  obtain ⟨C_rate, hC_pos, hmulti⟩ :=
    (faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox F).1
  refine ⟨C_rate, hC_pos, fun {M n R} _ hM hR1 {β ε₀} hβ hthresh ↦ ?_⟩
  have hβ_pos : 0 < β := by linarith
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hmeas_good : MeasurableSet (spanningCutSetGoodEvent4D F ε₀ M R) :=
    (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F ε₀).2.1
  have hmeas_bad : MeasurableSet (spanningCutSetGoodEvent4D F ε₀ M R)ᶜ := hmeas_good.compl
  let major : (Link4D (cube4 M) → G) → ℝ := fun U ↦
    ∑ t ∈ validBadTuples M R,
      Real.exp (-(β * ε₀ * ((badPlaqs M R t).card : ℝ))) *
        ∏ q ∈ badPlaqs M R t,
          Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)))
  have hmaj_cont : Continuous major :=
    continuous_finsetSum _ fun t _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun q _ ↦ Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub
          (hs_cont.comp (continuous_plaquetteHolonomy4D G q)))))
  have hpt : ∀ U : Link4D (cube4 M) → G,
      (spanningCutSetGoodEvent4D F ε₀ M R)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U ≤ major U := fun U ↦ by
    by_cases hU : U ∈ (spanningCutSetGoodEvent4D F ε₀ M R)ᶜ
    · rw [Set.indicator_of_mem hU]
      obtain ⟨t, ht_mem, ht_rough⟩ := exists_badTuple_of_not_mem_spanningCutSet F ε₀ hU
      have hterm_ge1 : (1 : ℝ) ≤
          Real.exp (-(β * ε₀ * ((badPlaqs M R t).card : ℝ))) *
            ∏ q ∈ badPlaqs M R t,
              Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q))) := by
        rw [← Real.exp_sum, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have hsum_ge : β * ε₀ * ((badPlaqs M R t).card : ℝ) ≤
            ∑ q ∈ badPlaqs M R t,
              β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)) := by
          calc β * ε₀ * ((badPlaqs M R t).card : ℝ)
              = ∑ _q ∈ badPlaqs M R t, (β * ε₀) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ q ∈ badPlaqs M R t,
                  β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)) :=
                Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (ht_rough q hq) hβ_pos.le
        linarith
      dsimp only [major]
      exact hterm_ge1.trans (Finset.single_le_sum
        (f := fun t' : BadTuple R ↦
          Real.exp (-(β * ε₀ * ((badPlaqs M R t').card : ℝ))) *
            ∏ q ∈ badPlaqs M R t',
              Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q))))
        (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
        ht_mem)
    · rw [Set.indicator_of_notMem hU]
      exact Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs_cont β
  have hZ_pos := wilsonPartition4D_pos G hs_cont β (cube4 M)
  have hint_lhs : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D F.wilsonPlaq β U *
        (spanningCutSetGoodEvent4D F ε₀ M R)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U)
      (linkHaar4D G (cube4 M)) := by
    have h1 : Integrable (fun U : Link4D (cube4 M) → G ↦
        wilsonBoltzmann4D F.wilsonPlaq β U) (linkHaar4D G (cube4 M)) :=
      hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine h1.mono'
      (hB_cont.aestronglyMeasurable.mul
        (measurable_const.indicator hmeas_bad).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos _ β U)]
    by_cases hU : U ∈ (spanningCutSetGoodEvent4D F ε₀ M R)ᶜ
    · rw [Set.indicator_of_mem hU, abs_one, mul_one]
    · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]; exact (wilsonBoltzmann4D_pos _ β U).le
  have hint_rhs : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D F.wilsonPlaq β U * major U) (linkHaar4D G (cube4 M)) :=
    (hB_cont.mul hmaj_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp_le : ymExpect4D G F.wilsonPlaq β (cube4 M)
        ((spanningCutSetGoodEvent4D F ε₀ M R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      ymExpect4D G F.wilsonPlaq β (cube4 M) major := by
    unfold ymExpect4D
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    exact integral_mono hint_lhs hint_rhs fun U ↦
      mul_le_mul_of_nonneg_left (hpt U) (wilsonBoltzmann4D_pos _ β U).le
  have hmaj_sum : ymExpect4D G F.wilsonPlaq β (cube4 M) major =
      ∑ t ∈ validBadTuples M R,
        Real.exp (-(β * ε₀ * ((badPlaqs M R t).card : ℝ))) *
          ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦
            ∏ q ∈ badPlaqs M R t,
              Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)))) := by
    unfold ymExpect4D
    dsimp only [major]
    have hterm_int : ∀ t ∈ validBadTuples M R, Integrable (fun U : Link4D (cube4 M) → G ↦
        wilsonBoltzmann4D F.wilsonPlaq β U *
          (Real.exp (-(β * ε₀ * ((badPlaqs M R t).card : ℝ))) *
            ∏ q ∈ badPlaqs M R t,
              Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)))))
        (linkHaar4D G (cube4 M)) := fun t _ ↦
      (hB_cont.mul (continuous_const.mul (continuous_finsetProd _ fun q _ ↦
        Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
          (hs_cont.comp (continuous_plaquetteHolonomy4D G q))))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum (validBadTuples M R) hterm_int, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hassoc : (fun U : Link4D (cube4 M) → G ↦
          wilsonBoltzmann4D F.wilsonPlaq β U *
            (Real.exp (-(β * ε₀ * ((badPlaqs M R t).card : ℝ))) *
              ∏ q ∈ badPlaqs M R t,
                Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q))))) =
        fun U ↦ Real.exp (-(β * ε₀ * ((badPlaqs M R t).card : ℝ))) *
          (wilsonBoltzmann4D F.wilsonPlaq β U *
            ∏ q ∈ badPlaqs M R t,
              Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)))) := by
      funext U; ring
    rw [hassoc, integral_const_mul, mul_div_assoc]
  set q_rate : ℝ := C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * ε₀))
  have hq_nn : 0 ≤ q_rate := by dsimp only [q_rate]; positivity
  set u : ℝ := (200 * Real.exp kappaBanachUV)⁻¹
  have hκ_pos : 0 < kappaBanachUV := by
    unfold kappaBanachUV kappaInf
    have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith)
    linarith
  have hu_pos : 0 < u := inv_pos.mpr (mul_pos (by norm_num) (Real.exp_pos _))
  have hu_le1 : u ≤ 1 := by
    dsimp only [u]
    have h1 : (1 : ℝ) ≤ 200 * Real.exp kappaBanachUV := by
      have he : 1 ≤ Real.exp kappaBanachUV := Real.one_le_exp hκ_pos.le
      linarith
    exact inv_le_one_of_one_le₀ h1
  have hterm_le : ∀ t ∈ validBadTuples M R,
      Real.exp (-(β * ε₀ * ((badPlaqs M R t).card : ℝ))) *
        ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦
          ∏ q ∈ badPlaqs M R t,
            Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)))) ≤ u ^ R := by
    intro t ht
    have hcard_ge : R / 24 + 1 ≤ (badPlaqs M R t).card := (Finset.mem_filter.mp ht).2
    have hcls_t : ∀ q ∈ badPlaqs M R t, plaqTransverseClass q = t.2.1 := fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hi).2.2
    have hmom := hmulti (fun _ ↦ n) (fun _ ↦ hM) hβ hβ_pos.le le_rfl t.2.1 (badPlaqs M R t) hcls_t
    have hexp_pow : Real.exp (-(β * ε₀ * ((badPlaqs M R t).card : ℝ))) =
        Real.exp (-(β * ε₀)) ^ (badPlaqs M R t).card := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hmul_le : Real.exp (-(β * ε₀ * ((badPlaqs M R t).card : ℝ))) *
        ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦
          ∏ q ∈ badPlaqs M R t,
            Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)))) ≤
        q_rate ^ (badPlaqs M R t).card := by
      calc _ ≤ Real.exp (-(β * ε₀ * ((badPlaqs M R t).card : ℝ))) *
              (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg)) ^ (badPlaqs M R t).card :=
            mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
        _ = (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * ε₀))) ^
              (badPlaqs M R t).card := by rw [hexp_pow, ← mul_pow, mul_comm]
    have hq_le1 : q_rate ≤ 1 := hthresh.trans (pow_le_one₀ hu_pos.le hu_le1)
    have hpow_step : q_rate ^ (badPlaqs M R t).card ≤ u ^ R := by
      calc q_rate ^ (badPlaqs M R t).card
          ≤ q_rate ^ (R / 24 + 1) := pow_le_pow_of_le_one hq_nn hq_le1 hcard_ge
        _ ≤ (u ^ 24) ^ (R / 24 + 1) := pow_le_pow_left₀ hq_nn hthresh _
        _ = u ^ (24 * (R / 24 + 1)) := by rw [← pow_mul]
        _ ≤ u ^ R := pow_le_pow_of_le_one hu_pos.le hu_le1 (by omega)
    exact hmul_le.trans hpow_step
  have hsum_bound : ymExpect4D G F.wilsonPlaq β (cube4 M) major ≤
      ((validBadTuples M R).card : ℝ) * u ^ R := by
    rw [hmaj_sum]
    calc _ ≤ ∑ _t ∈ validBadTuples M R, u ^ R := Finset.sum_le_sum hterm_le
      _ = ((validBadTuples M R).card : ℝ) * u ^ R := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((validBadTuples M R).card : ℝ) ≤
      48 * ((2 * (R : ℝ) + 1) ^ 4) * (162 : ℝ) ^ R := by
    have hnat : (validBadTuples M R).card ≤ (2 * R + 1) ^ 4 * 81 ^ R * 24 * 2 ^ (R + 1) :=
      (Finset.card_le_univ _).trans_eq (card_badTuple R)
    have hcast : ((validBadTuples M R).card : ℝ) ≤
        (((2 * R + 1) ^ 4 * 81 ^ R * 24 * 2 ^ (R + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    refine hcast.trans_eq ?_
    push_cast
    rw [pow_succ]
    have h162 : (81 : ℝ) ^ R * (2 : ℝ) ^ R = (162 : ℝ) ^ R := by rw [← mul_pow]; norm_num
    calc ((2 * (R : ℝ) + 1) ^ 4 * 81 ^ R * 24 * (2 ^ R * 2))
        = 48 * (2 * (R : ℝ) + 1) ^ 4 * (81 ^ R * 2 ^ R) := by ring
      _ = 48 * (2 * (R : ℝ) + 1) ^ 4 * 162 ^ R := by rw [h162]
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR1
  have hpoly_le : (2 * (R : ℝ) + 1) ^ 4 ≤ 81 * (R : ℝ) ^ 4 := by
    have h1 : 2 * (R : ℝ) + 1 ≤ 3 * (R : ℝ) := by linarith
    have h2 : (2 * (R : ℝ) + 1) ^ 4 ≤ (3 * (R : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
    exact h2.trans_eq (by ring)
  have hgeo_eq : (162 : ℝ) ^ R * u ^ R =
      Real.exp (-(Real.log (100 / 81) * (R : ℝ))) * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
    dsimp only [u]
    rw [mul_inv, mul_pow, ← mul_assoc, ← mul_pow, ← Real.exp_neg, ← Real.exp_nat_mul]
    have hratio : (162 : ℝ) * (200 : ℝ)⁻¹ = (81 / 100 : ℝ) := by norm_num
    rw [hratio]
    have h81_eq : (81 / 100 : ℝ) = Real.exp (-Real.log (100 / 81)) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 100 / 81)]; norm_num
    rw [h81_eq, ← Real.exp_nat_mul]
    congr 1 <;> [congr 1; congr 1] <;> ring
  have hlog_pos : 0 < Real.log (100 / 81) := Real.log_pos (by norm_num)
  have hR4_exp : (R : ℝ) ^ 4 * Real.exp (-(Real.log (100 / 81) * (R : ℝ))) ≤
      (4 / Real.log (100 / 81)) ^ 4 := by
    have h := pow_mul_exp_neg_le hlog_pos (Nat.cast_nonneg R) 4
    simpa only [neg_mul, Nat.cast_ofNat] using h
  calc ymExpect4D G F.wilsonPlaq β (cube4 M)
          ((spanningCutSetGoodEvent4D F ε₀ M R)ᶜ.indicator fun _ ↦ (1 : ℝ))
      ≤ ymExpect4D G F.wilsonPlaq β (cube4 M) major := hexp_le
    _ ≤ ((validBadTuples M R).card : ℝ) * u ^ R := hsum_bound
    _ ≤ (48 * ((2 * (R : ℝ) + 1) ^ 4) * (162 : ℝ) ^ R) * u ^ R :=
        mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hu_pos.le R)
    _ = 48 * (2 * (R : ℝ) + 1) ^ 4 * ((162 : ℝ) ^ R * u ^ R) := by ring
    _ ≤ 48 * (81 * (R : ℝ) ^ 4) * ((162 : ℝ) ^ R * u ^ R) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpoly_le (by norm_num))
          (mul_nonneg (pow_nonneg (by norm_num) R) (pow_nonneg hu_pos.le R))
    _ = 48 * 81 * ((R : ℝ) ^ 4 * Real.exp (-(Real.log (100 / 81) * (R : ℝ)))) *
          Real.exp (-(kappaBanachUV * (R : ℝ))) := by rw [hgeo_eq]; ring
    _ ≤ 48 * 81 * (4 / Real.log (100 / 81)) ^ 4 * Real.exp (-(kappaBanachUV * (R : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hR4_exp (by norm_num))
          (Real.exp_pos _).le

/-- **SCHF3b (`spanningCutSet_hlf_discharge_of_tendsto_atTop`):**
    **Unconditional All-Family `hlf` Discharge (`0` `(UNB)` Premise!):**
    For EVERY `FaithfulGaugeCarrier G d`, EVERY threshold `0 < ε₀`, and EVERY weak-coupling
    schedule `β_sc : ℕ → ℝ` with `Tendsto β_sc atTop atTop`, there is a universal constant
    `C_lf_univ := 48 * 81 * (4 / Real.log (100 / 81)) ^ 4` such that eventually for ALL even
    tori `cube4 (2 * n)` (`n ≥ 1`) and ALL `R ≥ 1`,
    `ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (2 * n))
      ((spanningCutSetGoodEvent4D F ε₀ (2 * n) R)ᶜ.indicator 1) ≤
      C_lf_univ * exp(-(kappaBanachUV * R))`. -/
theorem spanningCutSet_hlf_discharge_of_tendsto_atTop
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ (M n R : ℕ) [NeZero M], M = 2 * n → 1 ≤ R →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M)
          ((spanningCutSetGoodEvent4D F ε₀ M R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
          Real.exp (-(kappaBanachUV * (R : ℝ))) := by
  obtain ⟨C_rate, hC_pos, hbound⟩ := spanningCutSet_badEvent_expect_le_evenBox F
  set p : ℕ := 8 * Module.finrank ℝ F.lieAlg
  set τ : ℝ := ((200 * Real.exp kappaBanachUV)⁻¹) ^ 24
  have hτ_pos : 0 < τ := pow_pos (inv_pos.mpr (mul_pos (by norm_num) (Real.exp_pos _))) 24
  have hhalf_pos : 0 < ε₀ / 2 := half_pos hε₀
  have hzero : Tendsto (fun m : ℕ ↦
      C_rate * (β_sc m) ^ p * Real.exp (-(β_sc m * ε₀))) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(ε₀ / 2) * β_sc m)) atTop (𝓝 0) := by
      have hbot : Tendsto (fun m : ℕ ↦ -(ε₀ / 2) * β_sc m) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hhalf_pos) hβ_top
      exact Real.tendsto_exp_atBot.comp hbot
    set K_p : ℝ := C_rate * ((p : ℝ) / (ε₀ / 2)) ^ p
    have hmul0 : Tendsto (fun m : ℕ ↦ K_p * Real.exp (-(ε₀ / 2) * β_sc m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp0.const_mul K_p
    refine squeeze_zero' ?_ ?_ hmul0
    · filter_upwards [hβ_top.eventually_ge_atTop (0 : ℝ)] with m hm
      exact mul_nonneg (mul_nonneg hC_pos.le (pow_nonneg hm p)) (Real.exp_pos _).le
    · filter_upwards [hβ_top.eventually_ge_atTop (0 : ℝ)] with m hm
      have hsplit : Real.exp (-(β_sc m * ε₀)) =
          Real.exp (-(ε₀ / 2) * β_sc m) * Real.exp (-(ε₀ / 2) * β_sc m) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpow := pow_mul_exp_neg_le hhalf_pos hm p
      rw [hsplit]
      calc C_rate * (β_sc m) ^ p * (Real.exp (-(ε₀ / 2) * β_sc m) * Real.exp (-(ε₀ / 2) * β_sc m))
          = C_rate * ((β_sc m) ^ p * Real.exp (-(ε₀ / 2) * β_sc m)) *
              Real.exp (-(ε₀ / 2) * β_sc m) := by ring
        _ ≤ C_rate * ((p : ℝ) / (ε₀ / 2)) ^ p * Real.exp (-(ε₀ / 2) * β_sc m) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow hC_pos.le) (Real.exp_pos _).le
  filter_upwards [hβ_top.eventually_ge_atTop (1 : ℝ),
    hzero.eventually (Iic_mem_nhds hτ_pos)] with m hm1 hm_le M n R _ hM hR1
  exact hbound hM hR1 hm1 hm_le

/-- **SCHF3c (`faithful_hann_uv_and_hoffB_hlfFree_of_spanningCutSet_subexp_mgf`):**
    **Direct Wall-I Open-Binder Elimination (Scalar `USAA3b` `hann_uv` + linear-`k!` & `(k!)²`
    `hoffB`):**
    Completely eliminates ALL FOUR large-field binders `(G_good, hG_meas, C_lf, hlf)` for EVERY
    `FaithfulGaugeCarrier G_sc d_sc`, EVERY `0 < ε₀`, and EVERY `Tendsto β_sc atTop atTop` (`0`
    `(UNB)` premise), taking ONLY the mathematically sound sub-exponential MGF premise `hmgf` on
    `spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R` (never the false uniform
    sup-norm `hosc_good`). -/
theorem faithful_hann_uv_and_hoffB_hlfFree_of_spanningCutSet_subexp_mgf
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ : ℝ}
    (hℓ : 0 < ℓ_conf) (hC₀ : 1 ≤ C_ann₀) (hM_mgf : 1 ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hmgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf) :
    let C_ann := M_mgf * C_ann₀
    let C_lin := 2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))
    1 ≤ C_ann ∧ 1 ≤ C_lin ∧
    (∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hs1_pos : 0 < F_sc.wilsonPlaq 1 := by
    change 0 < charPlaq G_sc F_sc.rep 1
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim)
  have habs : ∀ u : G_sc, |F_sc.wilsonPlaq u| ≤ F_sc.wilsonPlaq 1 := fun u ↦ by
    change |charPlaq G_sc F_sc.rep u| ≤ charPlaq G_sc F_sc.rep 1
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    exact abs_charPlaq_le_dim G_sc F_sc.rep u
  let G_span : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) :=
    fun m R ↦ spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
  have hG_meas : ∀ (m R : ℕ), MeasurableSet (G_span m R) := fun m R ↦
    (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1
  have hlf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (G_span m R)ᶜ fun _ ↦ (1 : ℝ)) ≤
        (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
    filter_upwards [spanningCutSet_hlf_discharge_of_tendsto_atTop F_sc hε₀ hβ_top] with m hm R hR1 _
    exact hm (twoLoopTorusSide M₁ K m) (2 ^ K m * dyadicConfBase M₁ m) R rfl hR1
  have hann := hann_uv_of_subexp_mgf_and_largeField_event G_sc hs_cont habs hs1_pos
    (twoLoopTorusSide M₁ K) F_sc.hc_R_pos hC₀ hM_mgf (twoLoopSpacing ℓ_conf M₁) β_sc
    G_span hG_meas hmgf hlf
  have hoff := faithful_hoffB_of_subexp_annulus_and_largeField F_sc hℓ hC₀ hM_mgf
    huv_pos huv_le1 hK_top β_sc G_span hG_meas hmgf hlf
  exact ⟨hann.1, hoff.1, hann.2, hoff.2.1, hoff.2.2⟩

/-- **SCHF3d (`mcSpanningCutSet_hann_and_shell_hlfFree_of_subexp_mgf`):**
    **Direct Wall-I Open-Binder Elimination (Multi-Channel `274`-Tag `CLLC2` / `MCLU2a`):**
    Completely eliminates `(γ_lf, C_lf, G_good, hG_meas, hlf)` from
    `CrossLayerLogRateAndCenteredSynthesisWeld4D.mcGoodEvent_hann_and_shell_of_subexp_mgf`
    across ALL `FullChannelIdx4D` for EVERY `FaithfulGaugeCarrier G_sc d_sc`, EVERY `0 < ε₀`, and
    EVERY `Tendsto β_sc atTop atTop`, taking ONLY the sound sub-exponential MGF premise `hmgf` on
    `spanningCutSetGoodEvent4D`. -/
theorem mcSpanningCutSet_hann_and_shell_hlfFree_of_subexp_mgf
    {G_sc : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf M_mgf ε₀ : ℝ} (hℓ : 0 < ℓ_conf) (hM_mgf : 1 ≤ M_mgf) (hε₀ : 0 < ε₀)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) (r_max : ℕ → ℕ)
    (hr_zero : Tendsto (fun m : ℕ ↦ (r_max m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    (c_amp c_mgf B_raw : FullChannelIdx4D → ℝ)
    (hc_mgf : ∀ α : FullChannelIdx4D, 1 ≤ c_mgf α)
    (hB_nn : ∀ α : FullChannelIdx4D, 0 ≤ B_raw α)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m 0 U| ≤ B_raw α)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (hmgf : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ M_m R_m) (fun U ↦
            Real.exp (((c_mgf α)⁻¹ * (R_m : ℝ) ^ (fullChanDim4D α)) *
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                (ψ_sc α m) 0 U|))) ≤ M_mgf) :
    let c_loc : FullChannelIdx4D → ℝ := fun α ↦ M_mgf * c_mgf α
    let A_chan : FullChannelIdx4D → ℝ := fun α ↦
      max 1 (|c_amp α| * c_loc α * (24 : ℝ) ^ (fullChanDim4D α))
    let C_chan : FullChannelIdx4D → ℝ := fun α ↦ 3 * A_chan α
    let M_shell_sc : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n αs δ ↦
      (∏ i : Fin n, A_chan (αs i)) * (Nat.factorial n : ℝ) *
        δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ))) + 1
    (∀ α : FullChannelIdx4D, 1 ≤ C_chan α) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp (αs i) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (fullChanDim4D (αs i)))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y| ≤
          M_shell_sc n αs δ) ∧
    (∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      (∀ (αs : Fin 0 → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule 0), S_mix 0 αs F = F.1 0) →
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S_mix n αs F‖ ≤ max 0 (max 0 (M_shell_sc n αs δ) + 1) * ∫ x : SpacetimeN n, ‖F.1 x‖) →
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S_mix n αs F‖ ≤
            (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
              (1 + δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ)))) *
              ∫ x : SpacetimeN n, ‖F.1 x‖) := by
  have hκ_pos : 0 < kappaBanachUV := by
    unfold kappaBanachUV kappaInf
    have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith)
    linarith
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_props := twoLoopSpacing_properties hℓ hM₁_pos
  set C_univ : ℝ := 48 * 81 * (4 / Real.log (100 / 81)) ^ 4
  have hC_univ_nn : 0 ≤ C_univ := by
    dsimp only [C_univ]
    have hlog_pos : 0 < Real.log (100 / 81) := Real.log_pos (by norm_num)
    positivity
  refine mcGoodEvent_hann_and_shell_of_subexp_mgf F_sc hℓ hκ_pos hM_mgf K hK_top β_sc r_max
    hr_zero c_amp c_mgf B_raw (fun _ ↦ C_univ) hc_mgf hB_nn (fun _ ↦ hC_univ_nn)
    ψ_sc hψ_cont hψ_shift hψ_bdd hψ_loc
    (fun _ m R ↦ spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
    (fun _ m R ↦ (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1)
    hmgf fun _ {δ} hδ ↦ ?_
  have hev_Rm : ∀ᶠ m : ℕ in atTop, 1 ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) := by
    have hpos : 0 < δ / 16 := by linarith
    have h1 : Tendsto (fun m : ℕ ↦ (δ / 16) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹) atTop atTop :=
      Tendsto.const_mul_atTop hpos
        (tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ha_props.2.2.2 (Eventually.of_forall fun m ↦ ha_props.1 m)))
    have h2 : Tendsto (fun m : ℕ ↦ δ / (16 * twoLoopSpacing ℓ_conf M₁ m)) atTop atTop :=
      h1.congr fun m ↦ by rw [← div_eq_mul_inv, div_div]
    filter_upwards [h2.eventually (eventually_ge_atTop ((1 : ℕ) : ℝ))] with m hm
    exact Nat.le_floor hm
  filter_upwards [hev_Rm, spanningCutSet_hlf_discharge_of_tendsto_atTop F_sc hε₀ hβ_top] with
    m hRm1 hm_lf
  exact hm_lf (twoLoopTorusSide M₁ K m) (2 ^ K m * dyadicConfBase M₁ m)
    (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) rfl hRm1

end WalkCountAndHlfDischarge

/-! ## Section 4 (`SCHF4`): All-20-Family `twoLoopBetaSchedule` `hlf`-Free Synthesis
    & Sharp `ε₀ = 0` + Constant Small Magnetic Field (`#395` Counterexample 1) Foils -/

section All20SynthesisAndFoils

/-- **SCHF4a (`all20_spanningCutSet_hlfFree_hoffB_and_twoLoop_synthesis`):**
    Uniformly across **all `20` constructors** `F : CompactSimpleGaugeFamily`, realizes
    `(G_F, L_F, FC_F)` and its `[SimplyConnectedSpace]` universal cover `π : G_sc →* G_F` with:
    1. Exact 4D `linkHaar4D`, `wilsonPartition4D`, and `ymExpect4D` pullback onto `G_sc`;
    2. Volume-free multi-plaquette exponential moment bound (`SCHF1`) on every even box;
    3. Automatic unconditional `hlf` discharge along `twoLoopBetaSchedule G_F L_F β_cross δβ`
       (zero `hβ_top` binder needed!) for every `0 < ε₀`;
    4. Direct `hlf`-free scalar `hann_uv` + linear-`k!` & `(k!)²` `hoffB` reduction on
       `(G_F, FC_F)` along `twoLoopBetaSchedule` taking ONLY the sound sub-exponential MGF premise
       `hmgf` on `spanningCutSetGoodEvent4D`. -/
theorem all20_spanningCutSet_hlfFree_hoffB_and_twoLoop_synthesis (F : CompactSimpleGaugeFamily) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F)
      (FC_F : FaithfulGaugeCarrier G_F F.faithfulRepDim)
      (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
      (_ : IsTopologicalGroup G_sc) (_ : CompactSpace G_sc) (_ : T2Space G_sc)
      (_ : SecondCountableTopology G_sc) (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
      (_ : SimplyConnectedSpace G_sc)
      (π : G_sc →* G_F),
      L_F.quotientDatum = F.toCentralQuotientDatum ∧
      Continuous π ∧ Function.Surjective π ∧
      (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ),
        Measure.map (fun (U : Link4D N → G_sc) (e : Link4D N) ↦ π (U e))
            (linkHaar4D G_sc N) = linkHaar4D G_F N ∧
        wilsonPartition4D G_sc (FC_F.wilsonPlaq ∘ π) β N =
          wilsonPartition4D G_F FC_F.wilsonPlaq β N ∧
        ∀ (Obs : (Link4D N → G_F) → ℝ), Continuous Obs →
          ymExpect4D G_sc (FC_F.wilsonPlaq ∘ π) β N (fun U ↦ Obs (fun e ↦ π (U e))) =
            ymExpect4D G_F FC_F.wilsonPlaq β N Obs) ∧
      (∃ C_rate : ℝ, 0 < C_rate ∧
        ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
        ∀ {β θ : ℝ}, 1 ≤ β → 0 ≤ θ → θ ≤ β →
        ∀ (cls : PlaqClass24) (J : Finset (Plaquette4D N)),
          (∀ p ∈ J, plaqTransverseClass p = cls) →
          ymExpect4D G_F FC_F.wilsonPlaq β N (fun U ↦
              ∏ p ∈ J, Real.exp (θ * ((F.faithfulRepDim : ℝ) -
                FC_F.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
            (C_rate * β ^ (8 * Module.finrank ℝ FC_F.lieAlg)) ^ J.card) ∧
      (∀ {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_F L_F ≤ β_cross →
        ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_F L_F ≤ δβ m) →
        ∀ {ε₀ : ℝ}, 0 < ε₀ →
          let β_lat := twoLoopBetaSchedule G_F L_F β_cross δβ
          (∀ᶠ m : ℕ in atTop, ∀ (M n R : ℕ) [NeZero M], M = 2 * n → 1 ≤ R →
            ymExpect4D G_F FC_F.wilsonPlaq (β_lat m) (cube4 M)
                ((spanningCutSetGoodEvent4D FC_F ε₀ M R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
                Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
          (∀ {ℓ_conf C_ann₀ M_mgf δ_uv : ℝ},
            0 < ℓ_conf → 1 ≤ C_ann₀ → 1 ≤ M_mgf → 0 < δ_uv → δ_uv ≤ 1 →
            ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, Tendsto K atTop atTop →
            (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
              1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
              ymExpect4D G_F FC_F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₁ K m))
                (Set.indicator (spanningCutSetGoodEvent4D FC_F ε₀ (twoLoopTorusSide M₁ K m) R)
                  (fun U ↦ Real.exp (((FC_F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                    |annulusCondCentred G_F FC_F.wilsonPlaq (β_lat m) (twoLoopTorusSide M₁ K m) R
                      (plaqCubeCellField FC_F.wilsonPlaq) 0 U|))) ≤ M_mgf) →
            let C_lin := 2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))
            1 ≤ C_lin ∧
            (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                |siteCorr FC_F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField FC_F
                    (canonicalCubeScale FC_F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                    (β_lat m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                  C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))))) := by
  obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC_F,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, π,
    hq, hcont, hsurj, _, _, hpull⟩ := all20_ymExpect4D_faithful_closedLoop_gauge_inv F
  let _ := iG1; let _ := iG2; let _ := iG3; let _ := iG4
  let _ := iG5; let _ := iG6; let _ := iG7; let _ := iG8
  let _ := iS1; let _ := iS2; let _ := iS3; let _ := iS4
  let _ := iS5; let _ := iS6; let _ := iS7; let _ := iS8; let _ := iS9
  refine ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC_F,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, π,
    hq, hcont, hsurj, hpull,
    (faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox FC_F).1, ?_⟩
  intro β_cross hβc δβ hδ_lo ε₀ hε₀
  have hβ_top : Tendsto (twoLoopBetaSchedule G_F L_F β_cross δβ) atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G_F L_F hβc hδ_lo).2.2
  refine ⟨spanningCutSet_hlf_discharge_of_tendsto_atTop FC_F hε₀ hβ_top, ?_⟩
  intro ℓ_conf C_ann₀ M_mgf δ_uv hℓ hC₀ hM_mgf huv_pos huv_le1 M₁ _ K hK_top hmgf
  have hres := faithful_hann_uv_and_hoffB_hlfFree_of_spanningCutSet_subexp_mgf
    FC_F hℓ hC₀ hM_mgf huv_pos huv_le1 hε₀ hK_top hβ_top hmgf
  exact ⟨hres.2.1, hres.2.2.2.1⟩

private def su2DiagExp (θ : ℝ) : SU2Group :=
  su2OfPair (Complex.exp ((θ : ℂ) * Complex.I)) 0 (by
    rw [Complex.normSq_zero, add_zero, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow])

private lemma su2DiagExp_mul (θ₁ θ₂ : ℝ) :
    su2DiagExp θ₁ * su2DiagExp θ₂ = su2DiagExp (θ₁ + θ₂) := by
  rw [su2_ext_iff]
  change (!![Complex.exp ((θ₁ : ℂ) * Complex.I), -star (0 : ℂ);
      0, star (Complex.exp ((θ₁ : ℂ) * Complex.I))] : Matrix (Fin 2) (Fin 2) ℂ) *
    !![Complex.exp ((θ₂ : ℂ) * Complex.I), -star (0 : ℂ);
      0, star (Complex.exp ((θ₂ : ℂ) * Complex.I))] =
    !![Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I), -star (0 : ℂ);
      0, star (Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I))]
  rw [matrix_mul_fin2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_zero, neg_zero, mul_zero, zero_mul, add_zero,
      zero_add, ← Complex.exp_add, ← star_mul']
  · congr 1; push_cast; ring
  · congr 1; congr 1; push_cast; ring

private lemma su2DiagExp_zero : su2DiagExp 0 = 1 := by
  rw [su2_ext_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2DiagExp, su2OfPair]

private lemma su2DiagExp_inv (θ : ℝ) : (su2DiagExp θ)⁻¹ = su2DiagExp (-θ) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [su2DiagExp_mul, add_neg_cancel, su2DiagExp_zero]

private lemma su2DiagExp_two_pi : su2DiagExp (2 * Real.pi) = 1 := by
  rw [su2_ext_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2DiagExp, su2OfPair]

private lemma su2DiagExp_nat_mul_two_pi (q : ℕ) :
    su2DiagExp ((q : ℝ) * (2 * Real.pi)) = 1 := by
  induction q with
  | zero => simp [su2DiagExp_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← su2DiagExp_mul, ih, su2DiagExp_two_pi, one_mul]

private lemma charPlaq_su2DiagExp (θ : ℝ) :
    charPlaq SU2Group su2FundRep (su2DiagExp θ) = 2 * Real.cos θ := by
  unfold charPlaq ContUnitaryRep.char su2FundRep
  change ((!![Complex.exp ((θ : ℂ) * Complex.I), -star (0 : ℂ);
    0, star (Complex.exp ((θ : ℂ) * Complex.I))] : Matrix (Fin 2) (Fin 2) ℂ).trace).re =
      2 * Real.cos θ
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
    Complex.star_def, Complex.conj_re, Complex.exp_ofReal_mul_I_re]
  ring

/-- **SCHF4b (`spanningCutSet_zeroThreshold_and_constField_foils_4d`):**
    Two sharp mathematical controls certifying BOTH `0 < ε₀` AND `@coordinator`'s `#395`/`#406`
    Counterexample 1:
    1. **Sharp `ε₀ = 0` Threshold Foil:** For EVERY `FaithfulGaugeCarrier G d` and EVERY `β : ℝ`,
       `spanningCutSetGoodEvent4D F 0 4 1 = ∅` and
       `ymExpect4D G F.wilsonPlaq β (cube4 4)
         ((spanningCutSetGoodEvent4D F 0 4 1)ᶜ.indicator 1) = 1`
       (refuting exponential decay at every coupling `β` when `ε₀ = 0`!).
    2. **Sharp `q_M`-Scaled Constant Small Magnetic Field Foil (`#395` + `#406` Item 2.3):**
       On `SU2Group`, for EVERY `0 < ε₀`, there exist `M_min ≥ 3` and a strictly positive
       `M, R`-independent lower floor `0 < c₀ < ε₀` such that for **EVERY** torus side `M ≥ M_min`
       (including along `twoLoopTorusSide M₁ K m`!) and **EVERY** `1 ≤ R`, scaling the flux quantum
       to `q = ⌊θ₀ * M / (2 * π)⌋ ≥ 1` yields a periodic constant-magnetic-field configuration
       `U_const` on `cube4 M` that has **ZERO rough sites anywhere on the torus** (hence
       `U_const ∈ spanningCutSetGoodEvent4D F_su2 ε₀ M R`), YET has uniform `(0, 1)` plaquette
       deficit `2 - 2 * cos (q * (2 * π / M)) ∈ [c₀, ε₀)` AND uniform `M, R`-independent
       `plaqCubeCellField` shift `c₀ / 48 ≤ plaqCubeCellField ... x 1 - plaqCubeCellField ... x
       U_const` at EVERY site `x` (beating every `C_osc * R⁻⁴` for large `R`, certifying why
       `hmgf` — NOT uniform sup-norm `hosc_good` — is the true premise on `G_span`). -/
theorem spanningCutSet_zeroThreshold_and_constField_foils_4d :
    (∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d : ℕ} (F : FaithfulGaugeCarrier G d) (β : ℝ),
      spanningCutSetGoodEvent4D F 0 4 1 = ∅ ∧
      ymExpect4D G F.wilsonPlaq β (cube4 4)
        ((spanningCutSetGoodEvent4D F 0 4 1)ᶜ.indicator fun _ ↦ (1 : ℝ)) = 1) ∧
    (let F_su2 : FaithfulGaugeCarrier SU2Group 2 :=
        FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          (fun _ _ h ↦ su2_ext_iff.mpr h)
     ∀ {ε₀ : ℝ}, 0 < ε₀ →
      ∃ (M_min : ℕ) (c₀ : ℝ), 3 ≤ M_min ∧ 0 < c₀ ∧ c₀ < ε₀ ∧
      ∀ (M : ℕ) [NeZero M], M_min ≤ M → ∀ {R : ℕ}, 1 ≤ R →
      ∃ (q : ℕ) (U_const : Link4D (cube4 M) → SU2Group),
        1 ≤ q ∧
        U_const ∈ spanningCutSetGoodEvent4D F_su2 ε₀ M R ∧
        (∀ x : Site4D (cube4 M), isSmallFieldSite4D F_su2 ε₀ U_const x) ∧
        (∀ x : Site4D (cube4 M),
          c₀ ≤ (2 : ℝ) - F_su2.wilsonPlaq (plaquetteHolonomy4D U_const (x, ⟨(0, 1), lt01⟩)) ∧
          (2 : ℝ) - F_su2.wilsonPlaq (plaquetteHolonomy4D U_const (x, ⟨(0, 1), lt01⟩)) =
            2 - 2 * Real.cos ((q : ℝ) * (2 * Real.pi / (M : ℝ))) ∧
          (2 : ℝ) - F_su2.wilsonPlaq (plaquetteHolonomy4D U_const (x, ⟨(0, 1), lt01⟩)) < ε₀) ∧
        (∀ x : Site4D (cube4 M),
          c₀ / 48 ≤ plaqCubeCellField F_su2.wilsonPlaq x (fun _ ↦ 1) -
            plaqCubeCellField F_su2.wilsonPlaq x U_const)) := by
  constructor
  · intro G _ _ _ _ _ _ _ _ d F β
    have hempty : spanningCutSetGoodEvent4D F 0 4 1 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro U hU
      apply hU
      let x₁ : Site4D (cube4 4) := fun μ ↦ if μ = 0 then 1 else 0
      let x₂ : Site4D (cube4 4) := fun μ ↦ if μ = 0 then 2 else 0
      have hd1 : torusInfDist 4 0 x₁ = 1 := by decide
      have hd2 : torusInfDist 4 0 x₂ = 2 := by decide
      have hd12 : torusInfDist 4 x₁ x₂ ≤ 1 := by decide
      refine ⟨[x₁, x₂], List.cons_ne_nil _ _, ?_, ?_, hd1, hd2⟩
      · intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        exact hd12
      · intro x hx
        have hrough : isRoughSite4D F 0 U x := by
          refine ⟨⟨(0, 1), lt01⟩, ?_⟩
          have hle := (le_abs_self _).trans (abs_charPlaq_le_dim G F.rep
            (plaquetteHolonomy4D U (x, ⟨(0, 1), lt01⟩)))
          change 0 ≤ (d : ℝ) - charPlaq G F.rep _
          linarith
        rcases List.mem_cons.mp hx with rfl | hx2
        · exact ⟨hrough, by omega, by omega⟩
        · rcases List.mem_singleton.mp hx2 with rfl
          exact ⟨hrough, by omega, by omega⟩
    refine ⟨hempty, ?_⟩
    rw [hempty, Set.compl_empty, Set.indicator_univ]
    exact Aperanton.Peristrophe.ymExpect4D_const (G := G) (N := cube4 4)
      (continuous_charPlaq G F.rep) β 1
  · intro F_su2 ε₀ hε₀
    set θ₀ : ℝ := min (Real.pi / 2) (Real.sqrt (ε₀ / 2))
    have hθ₀_pos : 0 < θ₀ := lt_min (half_pos Real.pi_pos) (Real.sqrt_pos.mpr (half_pos hε₀))
    have hθ₀_le_half_pi : θ₀ ≤ Real.pi / 2 := min_le_left _ _
    have hθ₀_sq_le : θ₀ ^ 2 ≤ ε₀ / 2 := by
      have hsq := pow_le_pow_left₀ hθ₀_pos.le (min_le_right (Real.pi / 2) (Real.sqrt (ε₀ / 2))) 2
      rwa [Real.sq_sqrt (half_pos hε₀).le] at hsq
    have hdef_le_sq : ∀ t : ℝ, 0 ≤ t → 2 - 2 * Real.cos t ≤ t ^ 2 := fun t ht ↦ by
      have hcos_id : 2 - 2 * Real.cos t = 4 * Real.sin (t / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (t / 2)
        have hhalf : 2 * (t / 2) = t := by ring
        rw [hhalf] at h2
        have hsc := Real.sin_sq_add_cos_sq (t / 2)
        nlinarith
      have hsin_le : |Real.sin (t / 2)| ≤ t / 2 := by
        have habs := Real.abs_sin_le_abs (x := t / 2)
        rwa [abs_of_nonneg (div_nonneg ht zero_le_two)] at habs
      have hsin_sq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      rw [hcos_id]; linarith
    set M_min : ℕ := max 3 (Nat.ceil (4 * Real.pi / θ₀))
    set c₀ : ℝ := 2 - 2 * Real.cos (θ₀ / 2)
    have hMmin3 : 3 ≤ M_min := le_max_left 3 _
    have hc₀_pos : 0 < c₀ := by
      have hcos_lt : Real.cos (θ₀ / 2) < 1 := by
        have h1 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
          ⟨(half_pos hθ₀_pos).le, by linarith [Real.pi_pos]⟩ (half_pos hθ₀_pos)
        rwa [Real.cos_zero] at h1
      dsimp only [c₀]; linarith
    have hc₀_lt : c₀ < ε₀ := by
      have hle := hdef_le_sq (θ₀ / 2) (half_pos hθ₀_pos).le
      dsimp only [c₀]; nlinarith
    refine ⟨M_min, c₀, hMmin3, hc₀_pos, hc₀_lt, ?_⟩
    intro M hNeM hM_ge R _
    have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
    have h4pi_le : 4 * Real.pi / θ₀ ≤ (M : ℝ) := by
      have hc_le : 4 * Real.pi / θ₀ ≤ (Nat.ceil (4 * Real.pi / θ₀) : ℝ) := Nat.le_ceil _
      have hm_le : (Nat.ceil (4 * Real.pi / θ₀) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_trans (le_max_right 3 _) hM_ge
      exact hc_le.trans hm_le
    have hratio_ge2 : (2 : ℝ) ≤ θ₀ * (M : ℝ) / (2 * Real.pi) := by
      rw [le_div_iff₀ h2pi_pos]
      have hm := (div_le_iff₀ hθ₀_pos).mp h4pi_le
      linarith
    set q : ℕ := Nat.floor (θ₀ * (M : ℝ) / (2 * Real.pi))
    have hq_ge2 : 2 ≤ q := Nat.le_floor hratio_ge2
    have hq_ge1 : 1 ≤ q := by omega
    set θ_M : ℝ := (q : ℝ) * (2 * Real.pi / (M : ℝ))
    have hθ_ge : θ₀ / 2 ≤ θ_M := by
      have hlt_q1 : θ₀ * (M : ℝ) / (2 * Real.pi) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      have hq1_le : (q : ℝ) + 1 ≤ 2 * (q : ℝ) := by
        have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
        linarith
      have hlt_2q : θ₀ * (M : ℝ) / (2 * Real.pi) ≤ 2 * (q : ℝ) := le_trans hlt_q1.le hq1_le
      have hmul := mul_le_mul_of_nonneg_right hlt_2q (div_pos h2pi_pos hMr).le
      have hlhs : θ₀ * (M : ℝ) / (2 * Real.pi) * (2 * Real.pi / (M : ℝ)) = θ₀ := by
        field_simp [h2pi_pos.ne', hMr.ne']
      rw [hlhs] at hmul
      dsimp only [θ_M]; linarith
    have hθ_le : θ_M ≤ θ₀ := by
      have hq_le : (q : ℝ) ≤ θ₀ * (M : ℝ) / (2 * Real.pi) :=
        Nat.floor_le (le_trans (by norm_num) hratio_ge2)
      have hmul := mul_le_mul_of_nonneg_right hq_le (div_pos h2pi_pos hMr).le
      have hrhs : θ₀ * (M : ℝ) / (2 * Real.pi) * (2 * Real.pi / (M : ℝ)) = θ₀ := by
        field_simp [h2pi_pos.ne', hMr.ne']
      rwa [hrhs] at hmul
    have hdef_ge_c₀ : c₀ ≤ 2 - 2 * Real.cos θ_M := by
      have hcos_le : Real.cos θ_M ≤ Real.cos (θ₀ / 2) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨(half_pos hθ₀_pos).le, by linarith [Real.pi_pos]⟩
          ⟨le_trans (half_pos hθ₀_pos).le hθ_ge, by linarith [Real.pi_pos]⟩ hθ_ge
      dsimp only [c₀]; linarith
    have hdef_lt : 2 - 2 * Real.cos θ_M < ε₀ := by
      have h1 := hdef_le_sq θ_M (le_trans (half_pos hθ₀_pos).le hθ_ge)
      have h2 : θ_M ^ 2 ≤ θ₀ ^ 2 :=
        pow_le_pow_left₀ (le_trans (half_pos hθ₀_pos).le hθ_ge) hθ_le 2
      linarith
    -- `q`-flux constant magnetic field in `(0, 1)` plane: `U(x, 1) = su2DiagExp (x₀ * θ_M)`
    let U_const : Link4D (cube4 M) → SU2Group := fun e ↦
      if e.2 = 1 then su2DiagExp (((e.1 0).val : ℝ) * θ_M) else 1
    have hstep0_mul : ∀ t : ZMod M,
        su2DiagExp (((t + 1).val : ℝ) * θ_M) * (su2DiagExp ((t.val : ℝ) * θ_M))⁻¹ =
          su2DiagExp θ_M := fun t ↦ by
      rw [su2DiagExp_inv, su2DiagExp_mul]
      have ht : t.val < M := ZMod.val_lt t
      by_cases hlt : t.val + 1 < M
      · have hv : (t + 1).val = t.val + 1 := by
          have heq : t + 1 = ((t.val + 1 : ℕ) : ZMod M) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [heq, ZMod.val_natCast_of_lt hlt]
        rw [hv]; congr 1; push_cast; ring
      · have ht_last : t.val + 1 = M := by omega
        have hv : (t + 1).val = 0 := by
          have heq : t + 1 = ((M : ℕ) : ZMod M) := by
            have hcast : ((t.val + 1 : ℕ) : ZMod M) = ((M : ℕ) : ZMod M) :=
              congrArg Nat.cast ht_last
            rw [← hcast]; push_cast; rw [ZMod.natCast_zmod_val]
          rw [heq, ZMod.natCast_self, ZMod.val_zero]
        rw [hv, Nat.cast_zero, zero_mul, zero_add]
        have hneg : -((t.val : ℝ) * θ_M) = θ_M + -((q : ℝ) * (2 * Real.pi)) := by
          dsimp only [θ_M]
          have hMt : (t.val : ℝ) = (M : ℝ) - 1 := by
            have : (t.val : ℝ) + 1 = (M : ℝ) := by exact_mod_cast ht_last
            linarith
          rw [hMt]; field_simp [hMr.ne']; ring
        rw [hneg, ← su2DiagExp_mul, ← su2DiagExp_inv, su2DiagExp_nat_mul_two_pi q, inv_one, mul_one]
    have hhol_01 : ∀ x : Site4D (cube4 M),
        plaquetteHolonomy4D U_const (x, ⟨(0, 1), lt01⟩) = su2DiagExp θ_M := fun x ↦ by
      unfold plaquetteHolonomy4D
      dsimp only [U_const]
      simp only [show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte, one_mul, inv_one, mul_one]
      have hx0 : shiftSite4D x 0 0 = x 0 + 1 := by simp [shiftSite4D]
      rw [hx0]
      exact hstep0_mul (x 0)
    have hhol_other : ∀ (x : Site4D (cube4 M)) (pl : PlaqPlane4D),
        pl ≠ ⟨(0, 1), lt01⟩ → plaquetteHolonomy4D U_const (x, pl) = 1 := fun x pl hne ↦ by
      rcases pl with ⟨⟨a, b⟩, hab⟩
      have hne_pair : ¬ (a = 0 ∧ b = 1) := fun ⟨ha, hb⟩ ↦ hne (Subtype.ext (Prod.ext ha hb))
      unfold plaquetteHolonomy4D
      dsimp only [U_const]
      fin_cases a <;> fin_cases b
      all_goals try exact absurd hab (by decide)
      all_goals try exact absurd ⟨rfl, rfl⟩ hne_pair
      all_goals simp [shiftSite4D]
    have hval_01 : ∀ x : Site4D (cube4 M),
        F_su2.wilsonPlaq (plaquetteHolonomy4D U_const (x, ⟨(0, 1), lt01⟩)) = 2 * Real.cos θ_M :=
      fun x ↦ by rw [hhol_01 x]; exact charPlaq_su2DiagExp θ_M
    have hsf : ∀ x : Site4D (cube4 M), isSmallFieldSite4D F_su2 ε₀ U_const x := fun x hrough ↦ by
      obtain ⟨pl, hpl⟩ := hrough
      by_cases h01 : pl = ⟨(0, 1), lt01⟩
      · subst h01; rw [hval_01 x] at hpl; norm_num at hpl; linarith
      · rw [hhol_other x pl h01] at hpl
        have h1 : F_su2.wilsonPlaq 1 = 2 := by
          change charPlaq SU2Group su2FundRep 1 = 2
          rw [CarrierSmallBallRate4D.charPlaq_one_dim]; norm_num
        rw [h1] at hpl; norm_num at hpl; linarith
    have hgood : U_const ∈ spanningCutSetGoodEvent4D F_su2 ε₀ M R := by
      rintro ⟨γ, hne, _, hmem, _, _⟩
      exact hsf (γ.head hne) (hmem _ (List.head_mem hne)).1
    have hcell_gap : ∀ x : Site4D (cube4 M),
        c₀ / 48 ≤ plaqCubeCellField F_su2.wilsonPlaq x (fun _ ↦ 1) -
          plaqCubeCellField F_su2.wilsonPlaq x U_const := fun x ↦ by
      have h1 : F_su2.wilsonPlaq 1 = 2 := by
        change charPlaq SU2Group su2FundRep 1 = 2
        rw [CarrierSmallBallRate4D.charPlaq_one_dim]; norm_num
      have hhol_vac : ∀ (y : Site4D (cube4 M)) (pl : PlaqPlane4D),
          plaquetteHolonomy4D (fun _ : Link4D (cube4 M) ↦ (1 : SU2Group)) (y, pl) = 1 :=
        fun _ _ ↦ by simp [plaquetteHolonomy4D]
      have hdiff_nn : ∀ f : CubeFace4D,
          0 ≤ F_su2.wilsonPlaq (plaquetteHolonomy4D (fun _ ↦ (1 : SU2Group))
              (cubeShiftSite x f.1.1, f.1.2)) -
            F_su2.wilsonPlaq (plaquetteHolonomy4D U_const (cubeShiftSite x f.1.1, f.1.2)) := by
        intro f
        rw [hhol_vac, h1]
        have hle := (le_abs_self _).trans (abs_charPlaq_le_dim SU2Group su2FundRep
          (plaquetteHolonomy4D U_const (cubeShiftSite x f.1.1, f.1.2)))
        change 0 ≤ (2 : ℝ) - charPlaq SU2Group su2FundRep _
        norm_num at hle; linarith
      let f₀ : CubeFace4D := ⟨(fun _ ↦ false, ⟨(0, 1), lt01⟩), ⟨rfl, rfl⟩⟩
      have hsum_ge :
          c₀ ≤ ∑ f : CubeFace4D,
            (F_su2.wilsonPlaq (plaquetteHolonomy4D (fun _ ↦ (1 : SU2Group))
                (cubeShiftSite x f.1.1, f.1.2)) -
              F_su2.wilsonPlaq (plaquetteHolonomy4D U_const (cubeShiftSite x f.1.1, f.1.2))) := by
        have hsingle := Finset.single_le_sum (fun f _ ↦ hdiff_nn f) (Finset.mem_univ f₀)
        have hf0 : F_su2.wilsonPlaq (plaquetteHolonomy4D (fun _ ↦ (1 : SU2Group))
              (cubeShiftSite x f₀.1.1, f₀.1.2)) -
            F_su2.wilsonPlaq (plaquetteHolonomy4D U_const (cubeShiftSite x f₀.1.1, f₀.1.2)) =
              2 - 2 * Real.cos θ_M := by
          change F_su2.wilsonPlaq (plaquetteHolonomy4D (fun _ ↦ (1 : SU2Group))
              (cubeShiftSite x (fun _ ↦ false), ⟨(0, 1), lt01⟩)) -
            F_su2.wilsonPlaq (plaquetteHolonomy4D U_const
              (cubeShiftSite x (fun _ ↦ false), ⟨(0, 1), lt01⟩)) = _
          rw [hhol_vac, h1, hval_01]
        linarith
      unfold plaqCubeCellField
      rw [← sub_div, ← Finset.sum_sub_distrib, h1]
      have h48 : (24 : ℝ) * 2 = 48 := by norm_num
      rw [h48]
      exact div_le_div_of_nonneg_right hsum_ge (by norm_num)
    refine ⟨q, U_const, hq_ge1, hgood, hsf, fun x ↦ ?_, hcell_gap⟩
    rw [hval_01 x]
    exact ⟨hdef_ge_c₀, rfl, hdef_lt⟩

end All20SynthesisAndFoils

end

end Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
