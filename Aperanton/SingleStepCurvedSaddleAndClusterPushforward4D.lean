/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
import Aperanton.IteratedSchurClusterAndCutoffComparison4D

/-!
# General-Background Doubled-Cover `log det` Cancellation, Condition-Free Truncated Gaussian
Determinant Evaluation, `stapledBlockKer` Indicator Smoothing, and `β_eff`-Indexed First Crossing
(`SSCP1`–`SSCP4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 44
(staked at `a3d3cd95ca` before any file of this module existed in `LEAN/`).

## What this file proves

1. **`SSCP1` (`deckShiftSiteFull`, `torusPairDist4D_deckShiftSiteFull_self_eq_side`,
   `deckShiftFiber`, `deck_general_fiber_log_det_eq_and_combesThomas_le`):**
   Proves that the temporal antipodal deck involution `deckShiftSiteFull L_c` on
   `Site4D (boxFull4D L_c)` (`[NeZero L_c]`) has exact cyclic `ℓ^∞` distance
   `torusPairDist4D (deckShiftSiteFull L_c x) x = L_c` for every `x : Site4D (boxFull4D L_c)`.
   Generalizes `FCSI1b` from scalar intra-cell `CellNonTreeIdx` to an arbitrary finite fiber
   `[Fintype α]` (`α = CellNonTreeIdx × Fin (lieDimSubgroup H hCl)` for general curved coarse
   backgrounds `V`), proving both the exact antipodal resolvent trace integral and the
   Combes–Thomas exponential cancellation
   `|2 * Real.log H_half.det - Real.log H_full.det| ≤
   |Site4D (boxFull4D L_c)| * (|α|^2 * C_res * A_diff * S_ct) * exp(-(κ / 2) * L_c)`
   plus the two-sided Gaussian normalizer ratio sandwich (`0` flat-vacuum `W_bg = 1` assumption).
2. **`SSCP2` (`euclFlattenEquiv`, `truncated_euclBall_gaussian_det_sandwich`,
   `faithful_curved_saddle_closedForm_det_sandwich`):**
   Constructs the Lebesgue measure-preserving flattening `(I → EuclideanSpace ℝ (Fin m)) ≃ᵐ
   (I × Fin m → ℝ)` (`[Fintype I] [DecidableEq I]`) and proves via the `(1 / 2) * Q =
   (1 / 4) * Q + (1 / 4) * Q` rescaled-determinant complement trick (`det((1 / 2) • Q) =
   (1 / 2)^(|I| * m) * det Q`, **zero condition-number or `c_max` dependence**) that for any
   Hermitian `Q : Matrix (I × Fin m) (I × Fin m) ℝ` with coercivity `c_min > 0`,
   `(1 - (√2)^(|I| * m) * exp(-(c_min / 4) * r^2)) * ((√(2 * π))^(|I| * m) / √(det Q)) ≤
   ∫ ξ in {∀ i, ‖ξ i‖ < r}, exp(-(1 / 2) * quadFormMat Q (euclFlattenEquiv I m ξ)) ∂volume ≤
   (√(2 * π))^(|I| * m) / √(det Q)`, and welds this closed-form `1 / √(det Q)` evaluation directly
   onto `CTLD2b-2` (`evenParity_saddle_to_gaussian_quadratic_sandwich`).
3. **`SSCP3` (`continuous_stapledBlockKer_smoothed_integral`,
   `cellCustom_mayer_smoothed_step_and_gradedBudget`):**
   Proves that smoothing **any** bounded `AEStronglyMeasurable` fine-lattice observable `φ(U)`
   (`|φ U| ≤ M`, including discontinuous small/large-field indicators `cellCustomSmallFieldInd` and
   mandatory covers) against `stapledBlockKer G s a U V` over `linkHaar4D G Nf` produces a
   **globally `Continuous` function of the coarse field `V : Link4D Nc → G`**, and welds `ISCC1a`
   (`faithful_cellCustom_mayer_partition_and_peierls_le`) + `CTLD3b`
   (`stapledBlock_gradedBudgetExit_step`) so `ΔE` is purely the continuous non-empty large-field
   cell Mayer sum `∑ Λ ∈ Finset.univ.erase ∅, cellCustomPolymerWeight ... Λ`.
4. **`SSCP4` (`backward_crossing_invSq_and_exp_sum_le`,
   `dyadicGradedTower_betaIndexed_firstCrossing_into_exitTube`,
   `faithful_betaIndexed_gradedTower_unboundedCold`):**
   Upgrades `CTLD4` from step-index `δ_step k` (`c_hi / c_lo` sensitive) to coupling-indexed
   `δ_fn (W.β_eff)` (`0` `c_hi / c_lo` drift penalty): along **any** downward sequence crossing
   `β_target` at step `m` with decrement `≥ c_lo`, proves `β_k > β_target + (m - 1 - k) * c_lo`
   for all `k < m`, proves uniform `β_bare`-independent bounds on both `∑ 1 / β_k ^ 2` and
   `∑ exp(-α_0 * β_k)`, and closes `UnboundedCold` across `[SimplyConnectedSpace G_sc]` +
   `F_sc : FaithfulGaugeCarrier G_sc d_sc` (`Spin(4k)` Dirac included, contrasted with
   `¬ SimplyConnectedSpace (SONGroup 3)`).

## Classical tools (`W = 0`)

Combes–Thomas off-diagonal resolvent bounds, Gaussian determinant integration, compact-kernel
dominated continuity, and telescoping / geometric series summation carry `W = 0`.

## From which hypotheses

Each statement takes the hypotheses it names.  In `SSCP3` and `SSCP4` the small-field (`Λ = ∅`)
Kotecký–Preiss reblocking match into `(β'_eff, c'_rect, Φ'_loc, R'_wrap)` and the Poincaré lower
bound `γ₀ > 0` of `dressedCutMidBoltzmann4D` on the crossover `[β_floor, β_target]` are
hypotheses.

## Origin

A text of the working directory of 2026-11-26, the bottom of a chain of seventeen texts:
folder `STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`,
file `SingleStepCurvedSaddleAndClusterPushforward4D.lean`.  As found it did not compile (69
errors).  The repairs of 2026-12-14 are in proof bodies alone and change no statement: a sum that
mixed the types `ZMod (boxFull4D L_c 0)` and `ZMod (2 * L_c)`; local names made by `let`, which
`simp` does not unfold, replaced by their values; and ten single steps (the scripts
`chain_fix1.cjs` to `chain_fix5.cjs` beside the compile records, folder
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`).
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.AllTwentySimpleFamiliesComplete4D

noncomputable section

/-! ## Section 1 (`SSCP1`): General-Fiber Doubled-Cover `log det` Combes–Thomas Cancellation -/

section SSCP1

local instance instNeZeroBoxFull_sscp1 (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

/-- Temporal antipodal deck involution on `Site4D (boxFull4D L_c)`, shifting coordinate `0` by
    `L_c` in `ZMod (2 * L_c)` and fixing spatial coordinates `1, 2, 3`. -/
def deckShiftSiteFull (L_c : ℕ) (x : Site4D (boxFull4D L_c)) : Site4D (boxFull4D L_c) :=
  Function.update x 0 (x 0 + (L_c : ZMod (boxFull4D L_c 0)))

/-- General-fiber antipodal deck involution on `Site4D (boxFull4D L_c) × α`. -/
def deckShiftFiber (L_c : ℕ) {α : Type*} (u : Site4D (boxFull4D L_c) × α) :
    Site4D (boxFull4D L_c) × α :=
  (deckShiftSiteFull L_c u.1, u.2)

/-- **`SSCP1a` (`torusPairDist4D_deckShiftSiteFull_self_eq_side`):**
    On `boxFull4D L_c` (`[NeZero L_c]`), every site `x : Site4D (boxFull4D L_c)` has exact cyclic
    `ℓ^∞` distance `torusPairDist4D (deckShiftSiteFull L_c x) x = L_c` to its antipodal temporal
    deck partner. -/
theorem torusPairDist4D_deckShiftSiteFull_self_eq_side
    {L_c : ℕ} [NeZero L_c] (x : Site4D (boxFull4D L_c)) :
    torusPairDist4D (deckShiftSiteFull L_c x) x = L_c := by
  have hLc_pos : 0 < L_c := Nat.pos_of_ne_zero (NeZero.ne L_c)
  have hbf0 : boxFull4D L_c 0 = 2 * L_c := rfl
  have ht0 : torusTimeDist (boxFull4D L_c 0) (deckShiftSiteFull L_c x 0).val (x 0).val = L_c := by
    let t : ℕ := (x 0).val
    have ht_lt : t < 2 * L_c := (x 0).val_lt
    let a : ZMod (2 * L_c) := x 0
    have hx0_cast : ((t : ℕ) : ZMod (2 * L_c)) = a := ZMod.natCast_zmod_val (x 0)
    have hupd0 : deckShiftSiteFull L_c x 0 = x 0 + (L_c : ZMod (boxFull4D L_c 0)) := by
      simp only [deckShiftSiteFull, Function.update_self]
    rw [hupd0]
    change torusTimeDist (2 * L_c) (a + (L_c : ZMod (2 * L_c))).val t = L_c
    by_cases hlt : t < L_c
    · have hval : (a + (L_c : ZMod (2 * L_c))).val = t + L_c := by
        rw [← hx0_cast, ← Nat.cast_add]
        exact ZMod.val_natCast_of_lt (by omega)
      rw [hval]
      unfold torusTimeDist Nat.dist
      omega
    · have hval : (a + (L_c : ZMod (2 * L_c))).val = t - L_c := by
        have heq_z : a + (L_c : ZMod (2 * L_c)) = ((t - L_c : ℕ) : ZMod (2 * L_c)) := by
          rw [← hx0_cast, ← Nat.cast_add]
          have hsplit : t + L_c = (t - L_c) + 2 * L_c := by omega
          rw [hsplit, Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [heq_z]
        exact ZMod.val_natCast_of_lt (by omega)
      rw [hval]
      unfold torusTimeDist Nat.dist
      omega
  unfold torusPairDist4D
  apply le_antisymm
  · refine Finset.sup_le fun μ _ ↦ ?_
    by_cases hμ : μ = 0
    · subst hμ; exact ht0.le
    · have hupd : deckShiftSiteFull L_c x μ = x μ := by
        unfold deckShiftSiteFull; exact Function.update_of_ne hμ _ _
      rw [hupd]
      have h0 : torusTimeDist (boxFull4D L_c μ) (x μ).val (x μ).val = 0 := by
        unfold torusTimeDist Nat.dist; omega
      rw [h0]; exact Nat.zero_le L_c
  · have hle := Finset.le_sup
      (f := fun μ : Fin 4 ↦
        torusTimeDist (boxFull4D L_c μ) (deckShiftSiteFull L_c x μ).val (x μ).val)
      (Finset.mem_univ (0 : Fin 4))
    omega

private lemma torusPairDist4D_triangle_sscp {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (x y z : Site4D N) :
    torusPairDist4D x z ≤ torusPairDist4D x y + torusPairDist4D y z := by
  unfold torusPairDist4D
  refine Finset.sup_le fun μ _ ↦ ?_
  calc torusTimeDist (N μ) (x μ).val (z μ).val
      ≤ torusTimeDist (N μ) (x μ).val (y μ).val + torusTimeDist (N μ) (y μ).val (z μ).val :=
        torusTimeDist_triangle (x μ).val_lt (y μ).val_lt (z μ).val_lt
    _ ≤ (Finset.univ.sup fun ρ : Fin 4 ↦ torusTimeDist (N ρ) (x ρ).val (y ρ).val) +
          (Finset.univ.sup fun ρ : Fin 4 ↦ torusTimeDist (N ρ) (y ρ).val (z ρ).val) :=
        Nat.add_le_add
          (Finset.le_sup (f := fun ρ : Fin 4 ↦ torusTimeDist (N ρ) (x ρ).val (y ρ).val)
            (Finset.mem_univ μ))
          (Finset.le_sup (f := fun ρ : Fin 4 ↦ torusTimeDist (N ρ) (y ρ).val (z ρ).val)
            (Finset.mem_univ μ))

private def sheetFiberEquiv_sscp (L_c : ℕ) [NeZero L_c] (α : Type*) :
    (Bool × (Site4D (boxHalf4D L_c) × α)) ≃ (Site4D (boxFull4D L_c) × α) :=
  ((Equiv.prodAssoc Bool (Site4D (boxHalf4D L_c)) α).symm).trans
    (Equiv.prodCongrLeft fun _ ↦ sheetSiteEquiv L_c)

private lemma deckShiftFiber_involutive_sscp (L_c : ℕ) {α : Type*} :
    Function.Involutive (deckShiftFiber L_c (α := α)) := fun ⟨x, a⟩ ↦ by
  apply Prod.ext
  · funext μ
    by_cases hμ : μ = 0
    · subst hμ
      simp only [deckShiftFiber, deckShiftSiteFull, Function.update_self]
      have hsum0 : (L_c : ZMod (boxFull4D L_c 0)) + (L_c : ZMod (boxFull4D L_c 0)) = 0 := by
        change (L_c : ZMod (2 * L_c)) + (L_c : ZMod (2 * L_c)) = 0
        rw [← Nat.cast_add, show L_c + L_c = 2 * L_c by ring, ZMod.natCast_self]
      rw [add_assoc, hsum0, add_zero]
    · unfold deckShiftFiber deckShiftSiteFull
      dsimp only
      rw [Function.update_of_ne hμ, Function.update_of_ne hμ]
  · rfl

private lemma deckShiftFiber_sheetFiberEquiv_sscp (L_c : ℕ) [NeZero L_c] {α : Type*}
    (b : Bool) (p : Site4D (boxHalf4D L_c) × α) :
    deckShiftFiber L_c (sheetFiberEquiv_sscp L_c α (b, p)) =
      sheetFiberEquiv_sscp L_c α (!b, p) := by
  rcases p with ⟨y, a⟩
  cases b
  · apply Prod.ext
    · funext μ
      fin_cases μ
      · change ((y 0).val : ZMod (2 * L_c)) + (L_c : ZMod (2 * L_c)) =
          (((y 0).val + L_c : ℕ) : ZMod (2 * L_c))
        rw [Nat.cast_add]
      · rfl
      · rfl
      · rfl
    · rfl
  · apply Prod.ext
    · funext μ
      fin_cases μ
      · change (((y 0).val + L_c : ℕ) : ZMod (2 * L_c)) + (L_c : ZMod (2 * L_c)) =
          ((y 0).val : ZMod (2 * L_c))
        rw [Nat.cast_add, add_assoc, ← Nat.cast_add, show L_c + L_c = 2 * L_c by ring,
          ZMod.natCast_self, add_zero]
      · rfl
      · rfl
      · rfl
    · rfl

private def haarWalshDeckMat (L_c : ℕ) [NeZero L_c] (α : Type*) [DecidableEq α] :
    Matrix (Site4D (boxFull4D L_c) × α)
      ((Site4D (boxHalf4D L_c) × α) ⊕ (Site4D (boxHalf4D L_c) × α)) ℝ :=
  let eS := sheetFiberEquiv_sscp L_c α
  let s2 : ℝ := (Real.sqrt 2)⁻¹
  Matrix.of fun u idx ↦
    match idx with
    | Sum.inl p => if (eS.symm u).2 = p then s2 else 0
    | Sum.inr p => if (eS.symm u).2 = p then (if (eS.symm u).1 then -s2 else s2) else 0

private def deckFoldOddMat {L_c : ℕ} [NeZero L_c] {α : Type*}
    (H_full : Matrix (Site4D (boxFull4D L_c) × α) (Site4D (boxFull4D L_c) × α) ℝ) :
    Matrix (Site4D (boxHalf4D L_c) × α) (Site4D (boxHalf4D L_c) × α) ℝ :=
  let eS := sheetFiberEquiv_sscp L_c α
  Matrix.of fun p q ↦
    H_full (eS (false, p)) (eS (false, q)) - H_full (eS (false, p)) (eS (true, q))

private lemma haarWalshDeckMat_orth_sscp (L_c : ℕ) [NeZero L_c] (α : Type*)
    [Fintype α] [DecidableEq α] :
    (haarWalshDeckMat L_c α)ᵀ * haarWalshDeckMat L_c α = 1 ∧
    haarWalshDeckMat L_c α * (haarWalshDeckMat L_c α)ᵀ = 1 := by
  have hs2_sq : ((Real.sqrt 2)⁻¹) * ((Real.sqrt 2)⁻¹) = 1 / 2 := by
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt zero_le_two, one_div]
  refine ⟨?_, ?_⟩
  · ext idx₁ idx₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp (sheetFiberEquiv_sscp L_c α), Fintype.sum_prod_type]
    cases idx₁ with
    | inl p₁ =>
      cases idx₂ with
      | inl p₂ =>
        simp only [haarWalshDeckMat, Matrix.transpose_apply, Matrix.of_apply,
          Equiv.symm_apply_apply, Fintype.sum_bool, ← Finset.sum_add_distrib]
        by_cases hp : p₁ = p₂
        · subst hp
          rw [Matrix.one_apply_eq, Finset.sum_eq_single p₁ (fun x _ hx ↦ by simp [hx])
            (fun hm ↦ absurd (Finset.mem_univ p₁) hm)]
          simp only [↓reduceIte, hs2_sq]; norm_num
        · rw [Matrix.one_apply_ne (fun h ↦ hp (Sum.inl.inj h))]
          exact Finset.sum_eq_zero fun x _ ↦ by
            by_cases hx1 : x = p₁
            · subst hx1; simp [hp]
            · simp [hx1]
      | inr p₂ =>
        simp only [haarWalshDeckMat, Matrix.transpose_apply, Matrix.of_apply,
          Equiv.symm_apply_apply, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
          ← Finset.sum_add_distrib]
        rw [Matrix.one_apply_ne Sum.inl_ne_inr]
        exact Finset.sum_eq_zero fun x _ ↦ by
          by_cases hx1 : x = p₁
          · subst hx1
            split_ifs <;> ring
          · simp only [hx1, ↓reduceIte, zero_mul, add_zero]
    | inr p₁ =>
      cases idx₂ with
      | inl p₂ =>
        simp only [haarWalshDeckMat, Matrix.transpose_apply, Matrix.of_apply,
          Equiv.symm_apply_apply, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
          ← Finset.sum_add_distrib]
        rw [Matrix.one_apply_ne Sum.inr_ne_inl]
        exact Finset.sum_eq_zero fun x _ ↦ by
          by_cases hx1 : x = p₁
          · subst hx1
            split_ifs <;> ring
          · simp only [hx1, ↓reduceIte, zero_mul, add_zero]
      | inr p₂ =>
        simp only [haarWalshDeckMat, Matrix.transpose_apply, Matrix.of_apply,
          Equiv.symm_apply_apply, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
          ← Finset.sum_add_distrib]
        by_cases hp : p₁ = p₂
        · subst hp
          rw [Matrix.one_apply_eq, Finset.sum_eq_single p₁ (fun x _ hx ↦ by simp [hx])
            (fun hm ↦ absurd (Finset.mem_univ p₁) hm)]
          simp only [↓reduceIte, neg_mul_neg, hs2_sq]; norm_num
        · rw [Matrix.one_apply_ne (fun h ↦ hp (Sum.inr.inj h))]
          exact Finset.sum_eq_zero fun x _ ↦ by
            by_cases hx1 : x = p₁
            · subst hx1; simp [hp]
            · simp [hx1]
  · ext u₁ u₂
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    obtain ⟨⟨b₁, p₁⟩, rfl⟩ := (sheetFiberEquiv_sscp L_c α).surjective u₁
    obtain ⟨⟨b₂, p₂⟩, rfl⟩ := (sheetFiberEquiv_sscp L_c α).surjective u₂
    simp only [haarWalshDeckMat, Matrix.transpose_apply, Matrix.of_apply, Equiv.symm_apply_apply]
    by_cases hp : p₁ = p₂
    · subst hp
      rw [Finset.sum_eq_single p₁ (fun q _ hq ↦ by simp [hq.symm])
          (fun hm ↦ absurd (Finset.mem_univ p₁) hm),
        Finset.sum_eq_single p₁ (fun q _ hq ↦ by simp [hq.symm])
          (fun hm ↦ absurd (Finset.mem_univ p₁) hm)]
      cases b₁ <;> cases b₂
      · rw [Matrix.one_apply_eq]
        simp only [↓reduceIte, Bool.false_eq_true, hs2_sq]
        ring
      · rw [Matrix.one_apply_ne (fun h ↦ Bool.noConfusion (Prod.ext_iff.mp ((sheetFiberEquiv_sscp L_c α).injective h)).1)]
        simp [hs2_sq]
      · rw [Matrix.one_apply_ne (fun h ↦ Bool.noConfusion (Prod.ext_iff.mp ((sheetFiberEquiv_sscp L_c α).injective h)).1)]
        simp [hs2_sq]
      · rw [Matrix.one_apply_eq]
        simp only [↓reduceIte, neg_mul_neg, hs2_sq]
        ring
    · rw [Matrix.one_apply_ne (fun h ↦ hp (Prod.ext_iff.mp ((sheetFiberEquiv_sscp L_c α).injective h)).2)]
      have h0a : (∑ x : Site4D (boxHalf4D L_c) × α,
          (if p₁ = x then ((Real.sqrt 2)⁻¹) else 0) * (if p₂ = x then ((Real.sqrt 2)⁻¹) else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          by_cases hx : p₁ = x
          · subst hx; simp [Ne.symm hp]
          · simp [hx]
      have h0b : (∑ x : Site4D (boxHalf4D L_c) × α,
          (if p₁ = x then if b₁ then -((Real.sqrt 2)⁻¹) else ((Real.sqrt 2)⁻¹) else 0) *
            (if p₂ = x then if b₂ then -((Real.sqrt 2)⁻¹) else ((Real.sqrt 2)⁻¹) else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          by_cases hx : p₁ = x
          · subst hx; simp [Ne.symm hp]
          · simp [hx]
      rw [h0a, h0b, add_zero]

private lemma haarWalshDeckMat_blk_diag_sscp {L_c : ℕ} [NeZero L_c] {α : Type*}
    [Fintype α] [DecidableEq α]
    (M : Matrix (Site4D (boxFull4D L_c) × α) (Site4D (boxFull4D L_c) × α) ℝ)
    (hMd : ∀ u w, M (deckShiftFiber L_c u) (deckShiftFiber L_c w) = M u w) :
    let eS := sheetFiberEquiv_sscp L_c α
    (haarWalshDeckMat L_c α)ᵀ * M * haarWalshDeckMat L_c α = Matrix.fromBlocks
      (Matrix.of fun p q ↦ M (eS (false, p)) (eS (false, q)) + M (eS (false, p)) (eS (true, q)))
      0 0 (deckFoldOddMat M) := by
  intro eS
  have h_eS_ : eS = sheetFiberEquiv_sscp L_c α := rfl; clear_value eS; subst h_eS_
  have hs2_sq : ((Real.sqrt 2)⁻¹) * ((Real.sqrt 2)⁻¹) = 1 / 2 := by
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt zero_le_two, one_div]
  have h10 : ∀ p q : Site4D (boxHalf4D L_c) × α,
      M ((sheetFiberEquiv_sscp L_c α) (true, p)) ((sheetFiberEquiv_sscp L_c α) (false, q)) = M ((sheetFiberEquiv_sscp L_c α) (false, p)) ((sheetFiberEquiv_sscp L_c α) (true, q)) := fun p q ↦ by
    have h := hMd ((sheetFiberEquiv_sscp L_c α) (true, p)) ((sheetFiberEquiv_sscp L_c α) (false, q))
    rw [deckShiftFiber_sheetFiberEquiv_sscp, deckShiftFiber_sheetFiberEquiv_sscp] at h
    exact h.symm
  have h11 : ∀ p q : Site4D (boxHalf4D L_c) × α,
      M ((sheetFiberEquiv_sscp L_c α) (true, p)) ((sheetFiberEquiv_sscp L_c α) (true, q)) = M ((sheetFiberEquiv_sscp L_c α) (false, p)) ((sheetFiberEquiv_sscp L_c α) (false, q)) := fun p q ↦ by
    have h := hMd ((sheetFiberEquiv_sscp L_c α) (true, p)) ((sheetFiberEquiv_sscp L_c α) (true, q))
    rw [deckShiftFiber_sheetFiberEquiv_sscp, deckShiftFiber_sheetFiberEquiv_sscp] at h
    exact h.symm
  ext idx₁ idx₂
  rw [Matrix.mul_apply, ← Equiv.sum_comp (sheetFiberEquiv_sscp L_c α), Fintype.sum_prod_type]
  have hinner : ∀ (b : Bool) (q : Site4D (boxHalf4D L_c) × α),
      ((haarWalshDeckMat L_c α)ᵀ * M) idx₁ ((sheetFiberEquiv_sscp L_c α) (b, q)) =
        (haarWalshDeckMat L_c α) ((sheetFiberEquiv_sscp L_c α) (false, idx₁.elim id id)) idx₁ * M ((sheetFiberEquiv_sscp L_c α) (false, idx₁.elim id id)) ((sheetFiberEquiv_sscp L_c α) (b, q)) +
          (haarWalshDeckMat L_c α) ((sheetFiberEquiv_sscp L_c α) (true, idx₁.elim id id)) idx₁ *
            M ((sheetFiberEquiv_sscp L_c α) (true, idx₁.elim id id)) ((sheetFiberEquiv_sscp L_c α) (b, q)) := by
    intro b q
    rw [Matrix.mul_apply, ← Equiv.sum_comp (sheetFiberEquiv_sscp L_c α), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    cases idx₁ with
    | inl p =>
      simp only [Sum.elim_inl, id_eq]
      rw [Finset.sum_eq_single p
            (fun r _ hr ↦ by simp [haarWalshDeckMat, Matrix.transpose_apply, hr])
            (fun hm ↦ absurd (Finset.mem_univ p) hm),
          Finset.sum_eq_single p
            (fun r _ hr ↦ by simp [haarWalshDeckMat, Matrix.transpose_apply, hr])
            (fun hm ↦ absurd (Finset.mem_univ p) hm)]
      simp only [Matrix.transpose_apply]
      exact add_comm _ _
    | inr p =>
      simp only [Sum.elim_inr, id_eq]
      rw [Finset.sum_eq_single p
            (fun r _ hr ↦ by simp [haarWalshDeckMat, Matrix.transpose_apply, hr])
            (fun hm ↦ absurd (Finset.mem_univ p) hm),
          Finset.sum_eq_single p
            (fun r _ hr ↦ by simp [haarWalshDeckMat, Matrix.transpose_apply, hr])
            (fun hm ↦ absurd (Finset.mem_univ p) hm)]
      simp only [Matrix.transpose_apply]
      exact add_comm _ _
  cases idx₁ with
  | inl p =>
    cases idx₂ with
    | inl q =>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Fintype.sum_bool]
      rw [Finset.sum_eq_single q (fun r _ hr ↦ by simp [haarWalshDeckMat, hr])
          (fun hm ↦ absurd (Finset.mem_univ q) hm),
        Finset.sum_eq_single q (fun r _ hr ↦ by simp [haarWalshDeckMat, hr])
          (fun hm ↦ absurd (Finset.mem_univ q) hm),
        hinner false q, hinner true q]
      simp only [Sum.elim_inl, id_eq, haarWalshDeckMat, Matrix.of_apply,
        Equiv.symm_apply_apply, ↓reduceIte, h10 p q, h11 p q]
      linear_combination (M ((sheetFiberEquiv_sscp L_c α) (false, p)) ((sheetFiberEquiv_sscp L_c α) (false, q)) +
        M ((sheetFiberEquiv_sscp L_c α) (false, p)) ((sheetFiberEquiv_sscp L_c α) (true, q))) * (2 * hs2_sq)
    | inr q =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Fintype.sum_bool]
      rw [Finset.sum_eq_single q (fun r _ hr ↦ by simp [haarWalshDeckMat, hr])
          (fun hm ↦ absurd (Finset.mem_univ q) hm),
        Finset.sum_eq_single q (fun r _ hr ↦ by simp [haarWalshDeckMat, hr])
          (fun hm ↦ absurd (Finset.mem_univ q) hm),
        hinner false q, hinner true q]
      simp only [Sum.elim_inl, id_eq, haarWalshDeckMat, Matrix.of_apply,
        Equiv.symm_apply_apply, ↓reduceIte, Bool.false_eq_true, h10 p q, h11 p q]
      ring
  | inr p =>
    cases idx₂ with
    | inl q =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Fintype.sum_bool]
      rw [Finset.sum_eq_single q (fun r _ hr ↦ by simp [haarWalshDeckMat, hr])
          (fun hm ↦ absurd (Finset.mem_univ q) hm),
        Finset.sum_eq_single q (fun r _ hr ↦ by simp [haarWalshDeckMat, hr])
          (fun hm ↦ absurd (Finset.mem_univ q) hm),
        hinner false q, hinner true q]
      simp only [Sum.elim_inr, id_eq, haarWalshDeckMat, Matrix.of_apply,
        Equiv.symm_apply_apply, ↓reduceIte, Bool.false_eq_true, h10 p q, h11 p q]
      ring
    | inr q =>
      simp only [Matrix.fromBlocks_apply₂₂, deckFoldOddMat, Matrix.of_apply, Fintype.sum_bool]
      rw [Finset.sum_eq_single q (fun r _ hr ↦ by simp [haarWalshDeckMat, hr])
          (fun hm ↦ absurd (Finset.mem_univ q) hm),
        Finset.sum_eq_single q (fun r _ hr ↦ by simp [haarWalshDeckMat, hr])
          (fun hm ↦ absurd (Finset.mem_univ q) hm),
        hinner false q, hinner true q]
      simp only [Sum.elim_inr, id_eq, haarWalshDeckMat, Matrix.of_apply,
        Equiv.symm_apply_apply, ↓reduceIte, Bool.false_eq_true, h10 p q, h11 p q]
      linear_combination (M ((sheetFiberEquiv_sscp L_c α) (false, p)) ((sheetFiberEquiv_sscp L_c α) (false, q)) -
        M ((sheetFiberEquiv_sscp L_c α) (false, p)) ((sheetFiberEquiv_sscp L_c α) (true, q))) * (2 * hs2_sq)

private lemma haarWalshDeckMat_diag_sub_sscp {L_c : ℕ} [NeZero L_c] {α : Type*}
    [Fintype α] [DecidableEq α]
    (R : Matrix (Site4D (boxFull4D L_c) × α) (Site4D (boxFull4D L_c) × α) ℝ)
    (p : Site4D (boxHalf4D L_c) × α) :
    let eS := sheetFiberEquiv_sscp L_c α
    let U_hw := haarWalshDeckMat L_c α
    (U_hwᵀ * R * U_hw) (Sum.inl p) (Sum.inl p) - (U_hwᵀ * R * U_hw) (Sum.inr p) (Sum.inr p) =
      R (deckShiftFiber L_c (eS (false, p))) (eS (false, p)) +
        R (deckShiftFiber L_c (eS (true, p))) (eS (true, p)) := by
  intro eS U_hw
  have h_eS_ : eS = sheetFiberEquiv_sscp L_c α := rfl; clear_value eS; subst h_eS_
  have h_U_hw_ : U_hw = haarWalshDeckMat L_c α := rfl; clear_value U_hw; subst h_U_hw_
  have hs2_sq : ((Real.sqrt 2)⁻¹) * ((Real.sqrt 2)⁻¹) = 1 / 2 := by
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt zero_le_two, one_div]
  have hexp_inl : ((haarWalshDeckMat L_c α)ᵀ * R * (haarWalshDeckMat L_c α)) (Sum.inl p) (Sum.inl p) =
      ((Real.sqrt 2)⁻¹) * ((Real.sqrt 2)⁻¹) * (R ((sheetFiberEquiv_sscp L_c α) (false, p)) ((sheetFiberEquiv_sscp L_c α) (false, p)) + R ((sheetFiberEquiv_sscp L_c α) (false, p)) ((sheetFiberEquiv_sscp L_c α) (true, p)) +
        R ((sheetFiberEquiv_sscp L_c α) (true, p)) ((sheetFiberEquiv_sscp L_c α) (false, p)) + R ((sheetFiberEquiv_sscp L_c α) (true, p)) ((sheetFiberEquiv_sscp L_c α) (true, p))) := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (sheetFiberEquiv_sscp L_c α), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [Finset.sum_eq_single p (fun r _ hr ↦ by simp [haarWalshDeckMat, hr])
        (fun hm ↦ absurd (Finset.mem_univ p) hm),
      Finset.sum_eq_single p (fun r _ hr ↦ by simp [haarWalshDeckMat, hr])
        (fun hm ↦ absurd (Finset.mem_univ p) hm)]
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (sheetFiberEquiv_sscp L_c α), ← Equiv.sum_comp (sheetFiberEquiv_sscp L_c α),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [Finset.sum_eq_single p
          (fun r _ hr ↦ by simp [haarWalshDeckMat, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm),
        Finset.sum_eq_single p
          (fun r _ hr ↦ by simp [haarWalshDeckMat, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm),
        Finset.sum_eq_single p
          (fun r _ hr ↦ by simp [haarWalshDeckMat, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm),
        Finset.sum_eq_single p
          (fun r _ hr ↦ by simp [haarWalshDeckMat, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm)]
    simp only [haarWalshDeckMat, Matrix.transpose_apply, Matrix.of_apply,
      Equiv.symm_apply_apply, ↓reduceIte]
    ring
  have hexp_inr : ((haarWalshDeckMat L_c α)ᵀ * R * (haarWalshDeckMat L_c α)) (Sum.inr p) (Sum.inr p) =
      ((Real.sqrt 2)⁻¹) * ((Real.sqrt 2)⁻¹) * (R ((sheetFiberEquiv_sscp L_c α) (false, p)) ((sheetFiberEquiv_sscp L_c α) (false, p)) - R ((sheetFiberEquiv_sscp L_c α) (false, p)) ((sheetFiberEquiv_sscp L_c α) (true, p)) -
        R ((sheetFiberEquiv_sscp L_c α) (true, p)) ((sheetFiberEquiv_sscp L_c α) (false, p)) + R ((sheetFiberEquiv_sscp L_c α) (true, p)) ((sheetFiberEquiv_sscp L_c α) (true, p))) := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (sheetFiberEquiv_sscp L_c α), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [Finset.sum_eq_single p (fun r _ hr ↦ by simp [haarWalshDeckMat, hr])
        (fun hm ↦ absurd (Finset.mem_univ p) hm),
      Finset.sum_eq_single p (fun r _ hr ↦ by simp [haarWalshDeckMat, hr])
        (fun hm ↦ absurd (Finset.mem_univ p) hm)]
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (sheetFiberEquiv_sscp L_c α), ← Equiv.sum_comp (sheetFiberEquiv_sscp L_c α),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [Finset.sum_eq_single p
          (fun r _ hr ↦ by simp [haarWalshDeckMat, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm),
        Finset.sum_eq_single p
          (fun r _ hr ↦ by simp [haarWalshDeckMat, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm),
        Finset.sum_eq_single p
          (fun r _ hr ↦ by simp [haarWalshDeckMat, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm),
        Finset.sum_eq_single p
          (fun r _ hr ↦ by simp [haarWalshDeckMat, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm)]
    simp only [haarWalshDeckMat, Matrix.transpose_apply, Matrix.of_apply,
      Equiv.symm_apply_apply, ↓reduceIte, Bool.false_eq_true]
    ring
  rw [hexp_inl, hexp_inr, hs2_sq,
    deckShiftFiber_sheetFiberEquiv_sscp, deckShiftFiber_sheetFiberEquiv_sscp]
  simp only [Bool.not_false, Bool.not_true]
  ring

private lemma intervalIntegrable_resolvent_trace_sscp {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℝ) (c_hi : ℝ)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (t • A + (1 - t) • (c_hi • (1 : Matrix J J ℝ))).det) :
    IntervalIntegrable
      (fun t : ℝ ↦
        Matrix.trace ((t • A + (1 - t) • (c_hi • (1 : Matrix J J ℝ)))⁻¹ * (A - c_hi • 1)))
      volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  let At : ℝ → Matrix J J ℝ := fun t ↦ t • A + (1 - t) • (c_hi • 1)
  have hAt_cont : Continuous At :=
    (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hdet_cont : Continuous (fun t ↦ (At t).det) := hAt_cont.matrix_det
  have hadj_cont : Continuous (fun t ↦ (At t).adjugate) := hAt_cont.matrix_adjugate
  have hinv_cont : ContinuousOn (fun t ↦ (At t)⁻¹) (Set.Icc 0 1) := by
    have hinv_eq : (fun t ↦ (At t)⁻¹) = fun t ↦ ((At t).det)⁻¹ • (At t).adjugate :=
      funext fun t ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv_eq]
    exact (hdet_cont.continuousOn.inv₀
      fun t ht ↦ isUnit_iff_ne_zero.mp (hA t ht)).smul hadj_cont.continuousOn
  have hmul_cont : ContinuousOn (fun t ↦ (At t)⁻¹ * (A - c_hi • 1)) (Set.Icc 0 1) :=
    hinv_cont.mul continuousOn_const
  unfold Matrix.trace Matrix.diag
  exact continuousOn_finsetSum Finset.univ fun j _ ↦
    (continuous_apply j).comp_continuousOn ((continuous_apply j).comp_continuousOn hmul_cont)

/-- **`SSCP1b` (`deck_general_fiber_log_det_eq_and_combesThomas_le`):**
    General-fiber (`[Fintype α] [DecidableEq α]`, e.g. `α = CellNonTreeIdx × Fin d_lie` on curved
    background-dependent Hessians) antipodal Haar–Walsh `log det` cancellation:
    1. Exact resolvent integral: `2 * Real.log H_half.det - Real.log H_full.det =
       ∫ t in 0..1, ∑ u, ∑ w, (H_full_t t)⁻¹ (deckShiftFiber L_c u) w * (H_full - c_hi • 1) w u`;
    2. Under Combes–Thomas off-diagonal bounds (`|((t • H_full + (1 - t) • (c_hi • 1))⁻¹) v w| ≤
       C_res * exp(-κ * torusPairDist4D v.1 w.1)` for `t ∈ [0, 1]` and `|(H_full - c_hi • 1) w u| ≤
       A_diff * exp(-κ * torusPairDist4D w.1 u.1)`), proves the exponential cancellation
       `|2 * Real.log H_half.det - Real.log H_full.det| ≤ E_deck` where
       `E_deck := |Site4D (boxFull4D L_c)| * (|α|^2 * C_res * A_diff * S_ct) * exp(-(κ / 2) * L_c)`,
       plus the two-sided Gaussian normalizer ratio sandwich
       `exp(-(1 / 2) * E_deck) ≤ (1 / √(det H_full)) / ((1 / √(det H_half))^2) ≤
       exp((1 / 2) * E_deck)`. -/
theorem deck_general_fiber_log_det_eq_and_combesThomas_le
    {L_c : ℕ} [NeZero L_c] {α : Type*} [Fintype α] [DecidableEq α]
    (H_half : Matrix (Site4D (boxHalf4D L_c) × α) (Site4D (boxHalf4D L_c) × α) ℝ)
    (H_full : Matrix (Site4D (boxFull4D L_c) × α) (Site4D (boxFull4D L_c) × α) ℝ)
    (hHf : H_full.IsHermitian)
    {c_lo c_hi κ C_res A_diff : ℝ}
    (hc_lo : 0 < c_lo) (hle : c_lo ≤ c_hi) (hκ : 0 < κ)
    (hCres : 0 ≤ C_res) (hAdiff : 0 ≤ A_diff)
    (hco_f : ∀ v, c_lo * (∑ u, (v u) ^ 2) ≤ quadFormMat H_full v)
    (hub_f : ∀ v, quadFormMat H_full v ≤ c_hi * (∑ u, (v u) ^ 2))
    (hdeck : ∀ u w, H_full (deckShiftFiber L_c u) (deckShiftFiber L_c w) = H_full u w)
    (hfold : ∀ p q : Site4D (boxHalf4D L_c) × α,
      H_half p q =
        H_full (liftSheet0 p.1, p.2) (liftSheet0 q.1, q.2) +
          H_full (liftSheet0 p.1, p.2) (liftSheet1 q.1, q.2))
    (hres_ct : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v w : Site4D (boxFull4D L_c) × α,
      |((t • H_full + (1 - t) • (c_hi • 1))⁻¹) v w| ≤
        C_res * Real.exp (-κ * (torusPairDist4D v.1 w.1 : ℝ)))
    (hdiff_ct : ∀ w u : Site4D (boxFull4D L_c) × α,
      |(H_full - c_hi • 1) w u| ≤
        A_diff * Real.exp (-κ * (torusPairDist4D w.1 u.1 : ℝ))) :
    let S_ct : ℝ := (2 / (1 - Real.exp (-(κ / 8)))) ^ 4
    let E_deck : ℝ := (Fintype.card (Site4D (boxFull4D L_c)) : ℝ) *
      ((Fintype.card α : ℝ) ^ 2 * C_res * A_diff * S_ct) * Real.exp (-(κ / 2) * (L_c : ℝ))
    0 < H_half.det ∧
    0 < H_full.det ∧
    (2 * Real.log H_half.det - Real.log H_full.det =
      ∫ t in (0 : ℝ)..1,
        ∑ u : Site4D (boxFull4D L_c) × α,
          ∑ w : Site4D (boxFull4D L_c) × α,
            ((t • H_full + (1 - t) • (c_hi • 1))⁻¹) (deckShiftFiber L_c u) w *
              (H_full - c_hi • 1) w u) ∧
    |2 * Real.log H_half.det - Real.log H_full.det| ≤ E_deck ∧
    Real.exp (-(1 / 2 : ℝ) * E_deck) ≤
      (1 / Real.sqrt H_full.det) / ((1 / Real.sqrt H_half.det) ^ 2) ∧
    (1 / Real.sqrt H_full.det) / ((1 / Real.sqrt H_half.det) ^ 2) ≤
      Real.exp ((1 / 2 : ℝ) * E_deck) := by
  intro S_ct E_deck
  -- Step 1: General-fiber Haar-Walsh sheet diagonalization (lifting `FCSI1b` to arbitrary `α`).
  have hf0 : ∀ p : Site4D (boxHalf4D L_c) × α,
      (sheetFiberEquiv_sscp L_c α) (false, p) = (liftSheet0 p.1, p.2) := fun _ ↦ rfl
  have hf1 : ∀ p : Site4D (boxHalf4D L_c) × α,
      (sheetFiberEquiv_sscp L_c α) (true, p) = (liftSheet1 p.1, p.2) := fun _ ↦ rfl
  obtain ⟨hUtU, hUUt⟩ := haarWalshDeckMat_orth_sscp L_c α
  let H_odd := deckFoldOddMat H_full
  have hHeven_eq : (Matrix.of fun p q : Site4D (boxHalf4D L_c) × α ↦
      H_full ((sheetFiberEquiv_sscp L_c α) (false, p)) ((sheetFiberEquiv_sscp L_c α) (false, q)) + H_full ((sheetFiberEquiv_sscp L_c α) (false, p)) ((sheetFiberEquiv_sscp L_c α) (true, q))) = H_half := by
    ext p q; rw [Matrix.of_apply, hf0, hf0, hf1, ← hfold p q]
  have hH_blk : (haarWalshDeckMat L_c α)ᵀ * H_full * (haarWalshDeckMat L_c α) = Matrix.fromBlocks H_half 0 0 H_odd := by
    have h := haarWalshDeckMat_blk_diag_sscp H_full hdeck
    dsimp only at h
    rw [h, hHeven_eq]
  have hHf_sym : ∀ u w : Site4D (boxFull4D L_c) × α, H_full w u = H_full u w := fun u w ↦ by
    have h := congrArg (fun M ↦ M u w) hHf.eq
    simpa using h
  have hHh_herm : H_half.IsHermitian := by
    refine Matrix.IsHermitian.ext fun p q ↦ ?_
    change H_half q p = H_half p q
    rw [hfold q p, hfold p q, hHf_sym (liftSheet0 p.1, p.2) (liftSheet0 q.1, q.2)]
    have hcross : H_full (liftSheet0 q.1, q.2) (liftSheet1 p.1, p.2) =
        H_full (liftSheet0 p.1, p.2) (liftSheet1 q.1, q.2) := by
      rw [hHf_sym]
      have hd := hdeck ((sheetFiberEquiv_sscp L_c α) (false, p)) ((sheetFiberEquiv_sscp L_c α) (true, q))
      rw [deckShiftFiber_sheetFiberEquiv_sscp, deckShiftFiber_sheetFiberEquiv_sscp] at hd
      exact hd
    rw [hcross]
  have hHo_herm : H_odd.IsHermitian := by
    refine Matrix.IsHermitian.ext fun p q ↦ ?_
    change H_odd q p = H_odd p q
    simp only [H_odd, deckFoldOddMat, Matrix.of_apply, hHf_sym ((sheetFiberEquiv_sscp L_c α) (false, q)) ((sheetFiberEquiv_sscp L_c α) (false, p))]
    have hcross : H_full ((sheetFiberEquiv_sscp L_c α) (false, q)) ((sheetFiberEquiv_sscp L_c α) (true, p)) =
        H_full ((sheetFiberEquiv_sscp L_c α) (false, p)) ((sheetFiberEquiv_sscp L_c α) (true, q)) := by
      rw [hHf_sym]
      have hd := hdeck ((sheetFiberEquiv_sscp L_c α) (false, p)) ((sheetFiberEquiv_sscp L_c α) (true, q))
      rw [deckShiftFiber_sheetFiberEquiv_sscp, deckShiftFiber_sheetFiberEquiv_sscp] at hd
      exact hd
    rw [hcross]
  have hquad_sub : ∀ w : (Site4D (boxHalf4D L_c) × α) ⊕ (Site4D (boxHalf4D L_c) × α) → ℝ,
      quadFormMat ((haarWalshDeckMat L_c α)ᵀ * H_full * (haarWalshDeckMat L_c α)) w = quadFormMat H_full ((haarWalshDeckMat L_c α).mulVec w) ∧
      (∑ u : Site4D (boxFull4D L_c) × α, ((haarWalshDeckMat L_c α).mulVec w u) ^ 2) =
        ∑ idx, (w idx) ^ 2 := by
    intro w
    have hqb : quadFormMat ((haarWalshDeckMat L_c α)ᵀ * H_full * (haarWalshDeckMat L_c α)) w =
        dotProduct w (((haarWalshDeckMat L_c α)ᵀ * H_full * (haarWalshDeckMat L_c α)).mulVec w) := by
      unfold quadFormMat dotProduct
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    have hqf : quadFormMat H_full ((haarWalshDeckMat L_c α).mulVec w) =
        dotProduct ((haarWalshDeckMat L_c α).mulVec w) (H_full.mulVec ((haarWalshDeckMat L_c α).mulVec w)) := by
      unfold quadFormMat dotProduct
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
    have hdp_eq : dotProduct w (((haarWalshDeckMat L_c α)ᵀ * H_full * (haarWalshDeckMat L_c α)).mulVec w) =
        dotProduct ((haarWalshDeckMat L_c α).mulVec w) (H_full.mulVec ((haarWalshDeckMat L_c α).mulVec w)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have hn_eq : (∑ u : Site4D (boxFull4D L_c) × α, ((haarWalshDeckMat L_c α).mulVec w u) ^ 2) =
        ∑ idx : (Site4D (boxHalf4D L_c) × α) ⊕ (Site4D (boxHalf4D L_c) × α), (w idx) ^ 2 := by
      have h1 : (∑ u : Site4D (boxFull4D L_c) × α, ((haarWalshDeckMat L_c α).mulVec w u) ^ 2) =
          dotProduct ((haarWalshDeckMat L_c α).mulVec w) ((haarWalshDeckMat L_c α).mulVec w) := by
        unfold dotProduct; exact Finset.sum_congr rfl fun _ _ ↦ sq _
      have h2 : dotProduct ((haarWalshDeckMat L_c α).mulVec w) ((haarWalshDeckMat L_c α).mulVec w) = dotProduct w w := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
          Matrix.one_mulVec]
      rw [h1, h2]
      unfold dotProduct
      exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    exact ⟨by rw [hqb, hqf, hdp_eq], hn_eq⟩
  have hHh_bds : (∀ v : Site4D (boxHalf4D L_c) × α → ℝ,
        c_lo * (∑ p, (v p) ^ 2) ≤ quadFormMat H_half v) ∧
      (∀ v : Site4D (boxHalf4D L_c) × α → ℝ,
        quadFormMat H_half v ≤ c_hi * (∑ p, (v p) ^ 2)) := by
    have hq_inl : ∀ v : Site4D (boxHalf4D L_c) × α → ℝ,
        quadFormMat (Matrix.fromBlocks H_half 0 0 H_odd) (Sum.elim v 0) = quadFormMat H_half v ∧
        (∑ idx : (Site4D (boxHalf4D L_c) × α) ⊕ (Site4D (boxHalf4D L_c) × α),
          (Sum.elim v (0 : Site4D (boxHalf4D L_c) × α → ℝ) idx) ^ 2) =
          ∑ p : Site4D (boxHalf4D L_c) × α, (v p) ^ 2 := by
      intro v
      refine ⟨?_, by simp [Fintype.sum_sum_type]⟩
      unfold quadFormMat
      simp [Fintype.sum_sum_type]
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨hq1, hn1⟩ := hquad_sub (Sum.elim v 0)
      obtain ⟨hq2, hn2⟩ := hq_inl v
      have hlo := hco_f ((haarWalshDeckMat L_c α).mulVec (Sum.elim v 0))
      rw [hH_blk, hq2] at hq1
      rw [hn1, hn2, ← hq1] at hlo
      exact hlo
    · obtain ⟨hq1, hn1⟩ := hquad_sub (Sum.elim v 0)
      obtain ⟨hq2, hn2⟩ := hq_inl v
      have hhi := hub_f ((haarWalshDeckMat L_c α).mulVec (Sum.elim v 0))
      rw [hH_blk, hq2] at hq1
      rw [hn1, hn2, ← hq1] at hhi
      exact hhi
  have hHo_bds : (∀ v : Site4D (boxHalf4D L_c) × α → ℝ,
        c_lo * (∑ p, (v p) ^ 2) ≤ quadFormMat H_odd v) ∧
      (∀ v : Site4D (boxHalf4D L_c) × α → ℝ,
        quadFormMat H_odd v ≤ c_hi * (∑ p, (v p) ^ 2)) := by
    have hq_inr : ∀ v : Site4D (boxHalf4D L_c) × α → ℝ,
        quadFormMat (Matrix.fromBlocks H_half 0 0 H_odd) (Sum.elim 0 v) = quadFormMat H_odd v ∧
        (∑ idx : (Site4D (boxHalf4D L_c) × α) ⊕ (Site4D (boxHalf4D L_c) × α),
          (Sum.elim (0 : Site4D (boxHalf4D L_c) × α → ℝ) v idx) ^ 2) =
          ∑ p : Site4D (boxHalf4D L_c) × α, (v p) ^ 2 := by
      intro v
      refine ⟨?_, by simp [Fintype.sum_sum_type]⟩
      unfold quadFormMat
      simp [Fintype.sum_sum_type]
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨hq1, hn1⟩ := hquad_sub (Sum.elim 0 v)
      obtain ⟨hq2, hn2⟩ := hq_inr v
      have hlo := hco_f ((haarWalshDeckMat L_c α).mulVec (Sum.elim 0 v))
      rw [hH_blk, hq2] at hq1
      rw [hn1, hn2, ← hq1] at hlo
      exact hlo
    · obtain ⟨hq1, hn1⟩ := hquad_sub (Sum.elim 0 v)
      obtain ⟨hq2, hn2⟩ := hq_inr v
      have hhi := hub_f ((haarWalshDeckMat L_c α).mulVec (Sum.elim 0 v))
      rw [hH_blk, hq2] at hq1
      rw [hn1, hn2, ← hq1] at hhi
      exact hhi
  obtain ⟨hd_h, hunit_h, hint_h⟩ :=
    hermitian_log_det_sub_eq_resolvent_integral H_half hHh_herm hc_lo hle hHh_bds.1 hHh_bds.2
  obtain ⟨hd_o, hunit_o, hint_o⟩ :=
    hermitian_log_det_sub_eq_resolvent_integral H_odd hHo_herm hc_lo hle hHo_bds.1 hHo_bds.2
  obtain ⟨hd_f, hunit_f, _⟩ :=
    hermitian_log_det_sub_eq_resolvent_integral H_full hHf hc_lo hle hco_f hub_f
  let eqvF : (Site4D (boxFull4D L_c) × α) ≃
      ((Site4D (boxHalf4D L_c) × α) ⊕ (Site4D (boxHalf4D L_c) × α)) := (sheetFiberEquiv_sscp L_c α).symm.trans
    { toFun := fun p ↦ if p.1 then Sum.inr p.2 else Sum.inl p.2
      invFun := fun s ↦ match s with | Sum.inl y => (false, y) | Sum.inr y => (true, y)
      left_inv := fun ⟨b, _⟩ ↦ by cases b <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }
  let U_sq : Matrix ((Site4D (boxHalf4D L_c) × α) ⊕ (Site4D (boxHalf4D L_c) × α))
      ((Site4D (boxHalf4D L_c) × α) ⊕ (Site4D (boxHalf4D L_c) × α)) ℝ :=
    Matrix.reindex eqvF (Equiv.refl _) (haarWalshDeckMat L_c α)
  have hUsq_orth : U_sqᵀ * U_sq = 1 := by
    ext a b
    have h := congrFun (congrFun hUtU a) b
    rw [Matrix.mul_apply, ← Equiv.sum_comp eqvF.symm] at h
    simpa [U_sq, Matrix.mul_apply] using h
  have hdet_prod : H_full.det = H_half.det * H_odd.det := by
    have h1 := congrArg Matrix.det hH_blk
    have hfb : (Matrix.fromBlocks H_half 0 0 H_odd).det = H_half.det * H_odd.det :=
      Matrix.det_fromBlocks_zero₂₁ H_half 0 H_odd
    rw [hfb] at h1
    have hre : (haarWalshDeckMat L_c α)ᵀ * H_full * (haarWalshDeckMat L_c α) =
        U_sqᵀ * (Matrix.reindex eqvF eqvF H_full) * U_sq := by
      ext a b
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp eqvF.symm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp eqvF.symm]
      simp [U_sq, Matrix.transpose_apply]
    rw [hre, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_reindex_self eqvF H_full] at h1
    have hU2 : U_sq.det * U_sq.det = 1 := by
      have hu := congrArg Matrix.det hUsq_orth
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hu
    calc H_full.det = (U_sq.det * U_sq.det) * H_full.det := by rw [hU2, one_mul]
      _ = U_sq.det * H_full.det * U_sq.det := by ring
      _ = H_half.det * H_odd.det := h1
  have hcard_eq : Fintype.card (Site4D (boxHalf4D L_c) × α) =
      Fintype.card (Site4D (boxHalf4D L_c) × α) := rfl
  have hlog_diff : 2 * Real.log H_half.det - Real.log H_full.det =
      (Real.log H_half.det - (Fintype.card (Site4D (boxHalf4D L_c) × α) : ℝ) * Real.log c_hi) -
        (Real.log H_odd.det -
          (Fintype.card (Site4D (boxHalf4D L_c) × α) : ℝ) * Real.log c_hi) := by
    rw [hdet_prod, Real.log_mul hd_h.ne' hd_o.ne']
    ring
  have hexact_int : 2 * Real.log H_half.det - Real.log H_full.det =
      ∫ t in (0 : ℝ)..1,
        ∑ u : Site4D (boxFull4D L_c) × α,
          ∑ w : Site4D (boxFull4D L_c) × α,
            ((t • H_full + (1 - t) • (c_hi • 1))⁻¹) (deckShiftFiber L_c u) w *
              (H_full - c_hi • 1) w u := by
    rw [hlog_diff, hint_h, hint_o]
    refine (intervalIntegral.integral_sub
      (intervalIntegrable_resolvent_trace_sscp H_half c_hi hunit_h)
      (intervalIntegrable_resolvent_trace_sscp H_odd c_hi hunit_o)).symm.trans ?_
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    let Hf_t := t • H_full +
      (1 - t) • (c_hi • (1 : Matrix (Site4D (boxFull4D L_c) × α) (Site4D (boxFull4D L_c) × α) ℝ))
    let Hh_t := t • H_half +
      (1 - t) • (c_hi • (1 : Matrix (Site4D (boxHalf4D L_c) × α) (Site4D (boxHalf4D L_c) × α) ℝ))
    let Ho_t := t • H_odd +
      (1 - t) • (c_hi • (1 : Matrix (Site4D (boxHalf4D L_c) × α) (Site4D (boxHalf4D L_c) × α) ℝ))
    have h1_deck : ∀ u w : Site4D (boxFull4D L_c) × α,
        (1 : Matrix (Site4D (boxFull4D L_c) × α) (Site4D (boxFull4D L_c) × α) ℝ)
            (deckShiftFiber L_c u) (deckShiftFiber L_c w) =
          (1 : Matrix (Site4D (boxFull4D L_c) × α) (Site4D (boxFull4D L_c) × α) ℝ) u w :=
      fun u w ↦ by
        by_cases huw : u = w
        · subst huw; simp
        · have hne : deckShiftFiber L_c u ≠ deckShiftFiber L_c w :=
            fun h ↦ huw ((deckShiftFiber_involutive_sscp L_c).injective h)
          rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne huw]
    have hHft_deck : ∀ u w, Hf_t (deckShiftFiber L_c u) (deckShiftFiber L_c w) = Hf_t u w :=
      fun u w ↦ by
        simp only [Hf_t, Matrix.add_apply, Matrix.smul_apply, hdeck u w, h1_deck u w]
    have hDiff_deck : ∀ u w,
        (H_full - c_hi •
          (1 : Matrix (Site4D (boxFull4D L_c) × α) (Site4D (boxFull4D L_c) × α) ℝ))
            (deckShiftFiber L_c u) (deckShiftFiber L_c w) =
          (H_full - c_hi • 1) u w := fun u w ↦ by
      simp only [Matrix.sub_apply, Matrix.smul_apply, hdeck u w, h1_deck u w]
    have hf0_ne_f1 : ∀ p q : Site4D (boxHalf4D L_c) × α, (sheetFiberEquiv_sscp L_c α) (false, p) ≠ (sheetFiberEquiv_sscp L_c α) (true, q) :=
      fun p q h ↦ Bool.noConfusion (Prod.ext_iff.mp ((sheetFiberEquiv_sscp L_c α).injective h)).1
    have hf0_inj : ∀ p q : Site4D (boxHalf4D L_c) × α, (sheetFiberEquiv_sscp L_c α) (false, p) = (sheetFiberEquiv_sscp L_c α) (false, q) ↔ p = q :=
      fun p q ↦ ⟨fun h ↦ (Prod.ext_iff.mp ((sheetFiberEquiv_sscp L_c α).injective h)).2, fun h ↦ h ▸ rfl⟩
    have hHft_blk : (haarWalshDeckMat L_c α)ᵀ * Hf_t * (haarWalshDeckMat L_c α) = Matrix.fromBlocks Hh_t 0 0 Ho_t := by
      have h := haarWalshDeckMat_blk_diag_sscp Hf_t hHft_deck
      dsimp only at h
      rw [h]
      congr 1
      · ext p q
        simp only [Matrix.of_apply, Hf_t, Hh_t, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply_ne (hf0_ne_f1 p q), mul_zero, add_zero]
        rw [hf0, hf0, hf1, hfold p q]
        by_cases hpq : p = q
        · subst hpq; simp only [Matrix.one_apply_eq, mul_one]; ring
        · have hne0 : (liftSheet0 p.1, p.2) ≠ (liftSheet0 q.1, q.2) :=
            fun h ↦ hpq ((hf0_inj p q).mp h)
          rw [Matrix.one_apply_ne hne0, Matrix.one_apply_ne hpq]; ring
      · ext p q
        simp only [deckFoldOddMat, Matrix.of_apply, Hf_t, Ho_t, H_odd, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne (hf0_ne_f1 p q), mul_zero, add_zero]
        by_cases hpq : p = q
        · subst hpq; simp only [Matrix.one_apply_eq, mul_one]; ring
        · have hne0 : (sheetFiberEquiv_sscp L_c α) (false, p) ≠ (sheetFiberEquiv_sscp L_c α) (false, q) := fun h ↦ hpq ((hf0_inj p q).mp h)
          rw [Matrix.one_apply_ne hne0, Matrix.one_apply_ne hpq]; ring
    have hDiff_blk : (haarWalshDeckMat L_c α)ᵀ * (H_full - c_hi •
        (1 : Matrix (Site4D (boxFull4D L_c) × α) (Site4D (boxFull4D L_c) × α) ℝ)) *
        (haarWalshDeckMat L_c α) = Matrix.fromBlocks (H_half - c_hi • 1) 0 0 (H_odd - c_hi • 1) := by
      have h := haarWalshDeckMat_blk_diag_sscp _ hDiff_deck
      dsimp only at h
      rw [h]
      congr 1
      · ext p q
        simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply_ne (hf0_ne_f1 p q), mul_zero, sub_zero]
        rw [hf0, hf0, hf1, hfold p q]
        by_cases hpq : p = q
        · subst hpq; simp only [Matrix.one_apply_eq, mul_one]; ring
        · have hne0 : (liftSheet0 p.1, p.2) ≠ (liftSheet0 q.1, q.2) :=
            fun h ↦ hpq ((hf0_inj p q).mp h)
          rw [Matrix.one_apply_ne hne0, Matrix.one_apply_ne hpq]; ring
      · ext p q
        simp only [deckFoldOddMat, Matrix.of_apply, H_odd, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.one_apply_ne (hf0_ne_f1 p q), mul_zero, sub_zero]
        by_cases hpq : p = q
        · subst hpq; simp only [Matrix.one_apply_eq, mul_one]; ring
        · have hne0 : (sheetFiberEquiv_sscp L_c α) (false, p) ≠ (sheetFiberEquiv_sscp L_c α) (false, q) := fun h ↦ hpq ((hf0_inj p q).mp h)
          rw [Matrix.one_apply_ne hne0, Matrix.one_apply_ne hpq]; ring
    let B_inv := Matrix.fromBlocks Hh_t⁻¹ 0 0 Ho_t⁻¹
    have hB_mul : Matrix.fromBlocks Hh_t 0 0 Ho_t * B_inv = 1 := by
      dsimp [B_inv]
      rw [Matrix.fromBlocks_multiply]
      simp [Matrix.mul_nonsing_inv Hh_t (hunit_h t ht),
        Matrix.mul_nonsing_inv Ho_t (hunit_o t ht), Matrix.fromBlocks_one]
    have hHft_inv : Hf_t⁻¹ = (haarWalshDeckMat L_c α) * B_inv * (haarWalshDeckMat L_c α)ᵀ := by
      have hmul1 : Hf_t * ((haarWalshDeckMat L_c α) * B_inv * (haarWalshDeckMat L_c α)ᵀ) = 1 := by
        have hHf_rew : Hf_t = (haarWalshDeckMat L_c α) * Matrix.fromBlocks Hh_t 0 0 Ho_t * (haarWalshDeckMat L_c α)ᵀ := by
          rw [← hHft_blk]
          calc Hf_t = ((haarWalshDeckMat L_c α) * (haarWalshDeckMat L_c α)ᵀ) * Hf_t * ((haarWalshDeckMat L_c α) * (haarWalshDeckMat L_c α)ᵀ) := by
                rw [hUUt, Matrix.one_mul, Matrix.mul_one]
            _ = (haarWalshDeckMat L_c α) * ((haarWalshDeckMat L_c α)ᵀ * Hf_t * (haarWalshDeckMat L_c α)) * (haarWalshDeckMat L_c α)ᵀ := by simp only [Matrix.mul_assoc]
        rw [hHf_rew]
        calc ((haarWalshDeckMat L_c α) * Matrix.fromBlocks Hh_t 0 0 Ho_t * (haarWalshDeckMat L_c α)ᵀ) * ((haarWalshDeckMat L_c α) * B_inv * (haarWalshDeckMat L_c α)ᵀ)
            = (haarWalshDeckMat L_c α) * Matrix.fromBlocks Hh_t 0 0 Ho_t * ((haarWalshDeckMat L_c α)ᵀ * (haarWalshDeckMat L_c α)) * B_inv * (haarWalshDeckMat L_c α)ᵀ := by
              simp only [Matrix.mul_assoc]
          _ = (haarWalshDeckMat L_c α) * (Matrix.fromBlocks Hh_t 0 0 Ho_t * B_inv) * (haarWalshDeckMat L_c α)ᵀ := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hB_mul, Matrix.mul_one, hUUt]
      calc Hf_t⁻¹ = Hf_t⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = Hf_t⁻¹ * (Hf_t * ((haarWalshDeckMat L_c α) * B_inv * (haarWalshDeckMat L_c α)ᵀ)) := by rw [hmul1]
        _ = (Hf_t⁻¹ * Hf_t) * ((haarWalshDeckMat L_c α) * B_inv * (haarWalshDeckMat L_c α)ᵀ) := (Matrix.mul_assoc _ _ _).symm
        _ = (haarWalshDeckMat L_c α) * B_inv * (haarWalshDeckMat L_c α)ᵀ := by
            rw [Matrix.nonsing_inv_mul Hf_t (hunit_f t ht), Matrix.one_mul]
    let R := Hf_t⁻¹ * (H_full - c_hi • 1)
    have hR_blk : (haarWalshDeckMat L_c α)ᵀ * R * (haarWalshDeckMat L_c α) = Matrix.fromBlocks
        (Hh_t⁻¹ * (H_half - c_hi • 1)) 0 0 (Ho_t⁻¹ * (H_odd - c_hi • 1)) := by
      dsimp [R]
      rw [hHft_inv]
      calc (haarWalshDeckMat L_c α)ᵀ * (((haarWalshDeckMat L_c α) * B_inv * (haarWalshDeckMat L_c α)ᵀ) * (H_full - c_hi • 1)) * (haarWalshDeckMat L_c α)
          = ((haarWalshDeckMat L_c α)ᵀ * (haarWalshDeckMat L_c α)) * B_inv * ((haarWalshDeckMat L_c α)ᵀ * (H_full - c_hi • 1) * (haarWalshDeckMat L_c α)) := by
            simp only [Matrix.mul_assoc]
        _ = B_inv * Matrix.fromBlocks (H_half - c_hi • 1) 0 0 (H_odd - c_hi • 1) := by
            rw [hUtU, Matrix.one_mul, hDiff_blk]
        _ = Matrix.fromBlocks (Hh_t⁻¹ * (H_half - c_hi • 1)) 0 0
              (Ho_t⁻¹ * (H_odd - c_hi • 1)) := by
            dsimp [B_inv]
            rw [Matrix.fromBlocks_multiply]
            simp
    have hdiag_diff : ∀ p : Site4D (boxHalf4D L_c) × α,
        (Hh_t⁻¹ * (H_half - c_hi • 1)) p p - (Ho_t⁻¹ * (H_odd - c_hi • 1)) p p =
          R (deckShiftFiber L_c ((sheetFiberEquiv_sscp L_c α) (false, p))) ((sheetFiberEquiv_sscp L_c α) (false, p)) +
            R (deckShiftFiber L_c ((sheetFiberEquiv_sscp L_c α) (true, p))) ((sheetFiberEquiv_sscp L_c α) (true, p)) := by
      intro p
      have he_p : (Hh_t⁻¹ * (H_half - c_hi • 1)) p p =
          ((haarWalshDeckMat L_c α)ᵀ * R * (haarWalshDeckMat L_c α)) (Sum.inl p) (Sum.inl p) := by
        rw [hR_blk]; rfl
      have ho_p : (Ho_t⁻¹ * (H_odd - c_hi • 1)) p p =
          ((haarWalshDeckMat L_c α)ᵀ * R * (haarWalshDeckMat L_c α)) (Sum.inr p) (Sum.inr p) := by
        rw [hR_blk]; rfl
      rw [he_p, ho_p]
      exact haarWalshDeckMat_diag_sub_sscp R p
    change (∑ p : Site4D (boxHalf4D L_c) × α, (Hh_t⁻¹ * (H_half - c_hi • 1)) p p) -
        (∑ p : Site4D (boxHalf4D L_c) × α, (Ho_t⁻¹ * (H_odd - c_hi • 1)) p p) = _
    have hbool_sum :
        (∑ x, R (deckShiftFiber L_c ((sheetFiberEquiv_sscp L_c α) (false, x))) ((sheetFiberEquiv_sscp L_c α) (false, x))) +
          (∑ x, R (deckShiftFiber L_c ((sheetFiberEquiv_sscp L_c α) (true, x))) ((sheetFiberEquiv_sscp L_c α) (true, x))) =
        ∑ u, R (deckShiftFiber L_c u) u := by
      symm
      rw [← (sheetFiberEquiv_sscp L_c α).sum_comp (fun u ↦ R (deckShiftFiber L_c u) u), Fintype.sum_prod_type,
        Fintype.sum_bool, add_comm]
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun p _ ↦ hdiag_diff p,
      Finset.sum_add_distrib, hbool_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Matrix.mul_apply
  -- Step 2: Combes-Thomas exponential cancellation of the antipodal resolvent sum.
  have hintegrand_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∑ u : Site4D (boxFull4D L_c) × α,
          ∑ w : Site4D (boxFull4D L_c) × α,
            ((t • H_full + (1 - t) • (c_hi • 1))⁻¹) (deckShiftFiber L_c u) w *
              (H_full - c_hi • 1) w u| ≤ E_deck := by
    intro t ht
    have hu_bd : ∀ u : Site4D (boxFull4D L_c) × α,
        |∑ w : Site4D (boxFull4D L_c) × α,
            ((t • H_full + (1 - t) • (c_hi • 1))⁻¹) (deckShiftFiber L_c u) w *
              (H_full - c_hi • 1) w u| ≤
          ((Fintype.card α : ℝ) * C_res * A_diff * S_ct) *
            Real.exp (-(κ / 2) * (L_c : ℝ)) := by
      intro u
      have hw_bd : ∀ w : Site4D (boxFull4D L_c) × α,
          |((t • H_full + (1 - t) • (c_hi • 1))⁻¹) (deckShiftFiber L_c u) w *
              (H_full - c_hi • 1) w u| ≤
            (C_res * A_diff * Real.exp (-(κ / 2) * (L_c : ℝ))) *
              Real.exp (-(κ / 2) * (torusPairDist4D w.1 u.1 : ℝ)) := by
        intro w
        rw [abs_mul]
        have h1 := hres_ct t ht (deckShiftFiber L_c u) w
        have h2 := hdiff_ct w u
        have htri_nat : L_c ≤ torusPairDist4D (deckShiftSiteFull L_c u.1) w.1 +
            torusPairDist4D w.1 u.1 := by
          exact le_of_eq_of_le (torusPairDist4D_deckShiftSiteFull_self_eq_side u.1).symm
            (torusPairDist4D_triangle_sscp (deckShiftSiteFull L_c u.1) w.1 u.1)
        have htri_r : (L_c : ℝ) ≤
            (torusPairDist4D (deckShiftSiteFull L_c u.1) w.1 : ℝ) +
              (torusPairDist4D w.1 u.1 : ℝ) := by exact_mod_cast htri_nat
        have hd_nn : (0 : ℝ) ≤ (torusPairDist4D (deckShiftSiteFull L_c u.1) w.1 : ℝ) :=
          Nat.cast_nonneg _
        have hexp_le :
            Real.exp (-κ * (torusPairDist4D (deckShiftSiteFull L_c u.1) w.1 : ℝ)) *
              Real.exp (-κ * (torusPairDist4D w.1 u.1 : ℝ)) ≤
            Real.exp (-(κ / 2) * (L_c : ℝ)) *
              Real.exp (-(κ / 2) * (torusPairDist4D w.1 u.1 : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
        calc |((t • H_full + (1 - t) • (c_hi • 1))⁻¹) (deckShiftFiber L_c u) w| *
                |(H_full - c_hi • 1) w u|
            ≤ (C_res * Real.exp (-κ * (torusPairDist4D (deckShiftSiteFull L_c u.1) w.1 : ℝ))) *
                (A_diff * Real.exp (-κ * (torusPairDist4D w.1 u.1 : ℝ))) :=
              mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hCres (Real.exp_pos _).le)
          _ = (C_res * A_diff) *
                (Real.exp (-κ * (torusPairDist4D (deckShiftSiteFull L_c u.1) w.1 : ℝ)) *
                  Real.exp (-κ * (torusPairDist4D w.1 u.1 : ℝ))) := by ring
          _ ≤ (C_res * A_diff) *
                (Real.exp (-(κ / 2) * (L_c : ℝ)) *
                  Real.exp (-(κ / 2) * (torusPairDist4D w.1 u.1 : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hCres hAdiff)
          _ = (C_res * A_diff * Real.exp (-(κ / 2) * (L_c : ℝ))) *
                Real.exp (-(κ / 2) * (torusPairDist4D w.1 u.1 : ℝ)) := by ring
      have hcomm : ∀ y : Site4D (boxFull4D L_c),
          torusPairDist4D y u.1 = torusPairDist4D u.1 y := fun y ↦ by
        unfold torusPairDist4D torusTimeDist Nat.dist
        refine congrArg (Finset.univ.sup) (funext fun μ ↦ ?_)
        omega
      calc |∑ w : Site4D (boxFull4D L_c) × α,
              ((t • H_full + (1 - t) • (c_hi • 1))⁻¹) (deckShiftFiber L_c u) w *
                (H_full - c_hi • 1) w u|
          ≤ ∑ w : Site4D (boxFull4D L_c) × α,
              (C_res * A_diff * Real.exp (-(κ / 2) * (L_c : ℝ))) *
                Real.exp (-(κ / 2) * (torusPairDist4D w.1 u.1 : ℝ)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ hw_bd w)
        _ = (C_res * A_diff * Real.exp (-(κ / 2) * (L_c : ℝ))) *
              ∑ w : Site4D (boxFull4D L_c) × α,
                Real.exp (-(κ / 2) * (torusPairDist4D w.1 u.1 : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ = (C_res * A_diff * Real.exp (-(κ / 2) * (L_c : ℝ))) *
              ((Fintype.card α : ℝ) *
                ∑ y : Site4D (boxFull4D L_c),
                  Real.exp (-(κ / 2) * (torusPairDist4D u.1 y : ℝ))) := by
            congr 1
            rw [Fintype.sum_prod_type]
            simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hcomm]
        _ ≤ (C_res * A_diff * Real.exp (-(κ / 2) * (L_c : ℝ))) *
              ((Fintype.card α : ℝ) * S_ct) := by
            have hlat := sum_site4D_exp_torusPairDist4D_le u.1 (half_pos hκ)
            have hk8 : (κ / 2) / 4 = κ / 8 := by ring
            rw [hk8] at hlat
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlat (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg hCres hAdiff) (Real.exp_pos _).le)
        _ = ((Fintype.card α : ℝ) * C_res * A_diff * S_ct) *
              Real.exp (-(κ / 2) * (L_c : ℝ)) := by ring
    calc |∑ u : Site4D (boxFull4D L_c) × α,
            ∑ w : Site4D (boxFull4D L_c) × α,
              ((t • H_full + (1 - t) • (c_hi • 1))⁻¹) (deckShiftFiber L_c u) w *
                (H_full - c_hi • 1) w u|
        ≤ ∑ _u : Site4D (boxFull4D L_c) × α,
            (((Fintype.card α : ℝ) * C_res * A_diff * S_ct) *
              Real.exp (-(κ / 2) * (L_c : ℝ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ hu_bd u)
      _ = E_deck := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
          dsimp [E_deck]; ring
  have hF_cont : ContinuousOn
      (fun t : ℝ ↦ ∑ u : Site4D (boxFull4D L_c) × α, ∑ w : Site4D (boxFull4D L_c) × α,
        ((t • H_full + (1 - t) • (c_hi • 1))⁻¹) (deckShiftFiber L_c u) w *
          (H_full - c_hi • 1) w u)
      (Set.Icc 0 1) := by
    let At : ℝ → Matrix (Site4D (boxFull4D L_c) × α) (Site4D (boxFull4D L_c) × α) ℝ :=
      fun t ↦ t • H_full + (1 - t) • (c_hi • 1)
    have hAt_cont : Continuous At :=
      (continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)
    have hinv_cont : ContinuousOn (fun t ↦ (At t)⁻¹) (Set.Icc 0 1) := by
      have hinv_eq : (fun t ↦ (At t)⁻¹) = fun t ↦ ((At t).det)⁻¹ • (At t).adjugate :=
        funext fun t ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [hinv_eq]
      exact (hAt_cont.matrix_det.continuousOn.inv₀
        fun t ht ↦ isUnit_iff_ne_zero.mp (hunit_f t ht)).smul
          hAt_cont.matrix_adjugate.continuousOn
    refine continuousOn_finsetSum Finset.univ fun u _ ↦
      continuousOn_finsetSum Finset.univ fun w _ ↦ ?_
    exact (((continuous_apply w).comp_continuousOn
      ((continuous_apply (deckShiftFiber L_c u)).comp_continuousOn hinv_cont)).mul
        continuousOn_const)
  have hF_int : IntervalIntegrable
      (fun t : ℝ ↦ ∑ u : Site4D (boxFull4D L_c) × α, ∑ w : Site4D (boxFull4D L_c) × α,
        ((t • H_full + (1 - t) • (c_hi • 1))⁻¹) (deckShiftFiber L_c u) w *
          (H_full - c_hi • 1) w u)
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le zero_le_one]
  have habs_le : |2 * Real.log H_half.det - Real.log H_full.det| ≤ E_deck := by
    rw [hexact_int, ← Real.norm_eq_abs]
    calc ‖∫ t in (0 : ℝ)..1,
            ∑ u : Site4D (boxFull4D L_c) × α, ∑ w : Site4D (boxFull4D L_c) × α,
              ((t • H_full + (1 - t) • (c_hi • 1))⁻¹) (deckShiftFiber L_c u) w *
                (H_full - c_hi • 1) w u‖
        ≤ ∫ t in (0 : ℝ)..1,
            ‖∑ u : Site4D (boxFull4D L_c) × α, ∑ w : Site4D (boxFull4D L_c) × α,
              ((t • H_full + (1 - t) • (c_hi • 1))⁻¹) (deckShiftFiber L_c u) w *
                (H_full - c_hi • 1) w u‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _t in (0 : ℝ)..1, E_deck := by
          refine intervalIntegral.integral_mono_on zero_le_one hF_int.norm
            intervalIntegrable_const fun t ht ↦ ?_
          rw [Real.norm_eq_abs]
          exact hintegrand_bd t ht
      _ = E_deck := by simp
  -- Step 3: Gaussian normalizer ratio `(1 / √(det H_full)) / ((1 / √(det H_half))^2)`.
  have hrat_eq : (1 / Real.sqrt H_full.det) / ((1 / Real.sqrt H_half.det) ^ 2) =
      Real.exp ((1 / 2 : ℝ) * (2 * Real.log H_half.det - Real.log H_full.det)) := by
    have hsh_pos : 0 < Real.sqrt H_half.det := Real.sqrt_pos.mpr hd_h
    have hsf_pos : 0 < Real.sqrt H_full.det := Real.sqrt_pos.mpr hd_f
    have hsq_h : (1 / Real.sqrt H_half.det) ^ 2 = 1 / H_half.det := by
      rw [div_pow, one_pow, Real.sq_sqrt hd_h.le]
    have hsf_exp : Real.sqrt H_full.det = Real.exp ((1 / 2 : ℝ) * Real.log H_full.det) := by
      have heq_sq : H_full.det = (Real.exp ((1 / 2 : ℝ) * Real.log H_full.det)) ^ 2 := by
        rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) * Real.log H_full.det +
          (1 / 2 : ℝ) * Real.log H_full.det = Real.log H_full.det by ring, Real.exp_log hd_f]
      nth_rewrite 1 [heq_sq]
      exact Real.sqrt_sq (Real.exp_pos _).le
    have hexp : Real.exp ((1 / 2 : ℝ) * (2 * Real.log H_half.det - Real.log H_full.det)) =
        H_half.det / Real.exp ((1 / 2 : ℝ) * Real.log H_full.det) := by
      have h1 : (1 / 2 : ℝ) * (2 * Real.log H_half.det - Real.log H_full.det) =
          Real.log H_half.det - (1 / 2 : ℝ) * Real.log H_full.det := by ring
      rw [h1, Real.exp_sub, Real.exp_log hd_h]
    have hHne : H_half.det ≠ 0 := hd_h.ne'
    rw [hsq_h, hsf_exp, hexp]
    field_simp
  obtain ⟨hlo_d, hhi_d⟩ := abs_le.mp habs_le
  refine ⟨hd_h, hd_f, hexact_int, habs_le, ?_, ?_⟩
  · rw [hrat_eq]; exact Real.exp_le_exp.mpr (by linarith)
  · rw [hrat_eq]; exact Real.exp_le_exp.mpr (by linarith)

end SSCP1


/-! ## Section 2 (`SSCP2`): Condition-Free Truncated Gaussian Determinant Evaluation -/

section SSCP2

private def finUncurryMeasEquiv_sscp (n m : ℕ) :
    (Fin n → Fin m → ℝ) ≃ᵐ (Fin n × Fin m → ℝ) where
  toFun f p := f p.1 p.2
  invFun g i c := g (i, c)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  measurable_invFun :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun c ↦ measurable_pi_apply (i, c)

private lemma measurePreserving_finUncurry_sscp :
    ∀ (n m : ℕ), MeasurePreserving (finUncurryMeasEquiv_sscp n m) volume volume
  | 0, m => by
      let e1 : (Fin 0 → Fin m → ℝ) ≃ᵐ Unit :=
        MeasurableEquiv.ofUniqueOfUnique (Fin 0 → Fin m → ℝ) Unit
      let e2 : (Fin 0 × Fin m → ℝ) ≃ᵐ Unit :=
        MeasurableEquiv.ofUniqueOfUnique (Fin 0 × Fin m → ℝ) Unit
      have hm1 : MeasurePreserving e1 volume (Measure.dirac ()) :=
        MeasureTheory.volume_preserving_pi_empty (fun _ : Fin 0 ↦ Fin m → ℝ)
      have hm2 : MeasurePreserving e2 volume (Measure.dirac ()) :=
        MeasureTheory.volume_preserving_pi_empty (fun _ : Fin 0 × Fin m ↦ ℝ)
      have hcomp : finUncurryMeasEquiv_sscp 0 m = e1.trans e2.symm := by
        ext f ⟨i, _⟩; exact Fin.elim0 i
      rw [hcomp]
      exact hm2.symm.comp hm1
  | n + 1, m => by
      let s1 : (Fin (n + 1) → Fin m → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin n → Fin m → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin m → ℝ) 0
      have hms1 : MeasurePreserving s1 volume volume :=
        MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (n + 1) ↦ (volume : Measure (Fin m → ℝ))) 0
      let s2 : (Fin m → ℝ) × (Fin n → Fin m → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin n × Fin m → ℝ) :=
        (MeasurableEquiv.refl (Fin m → ℝ)).prodCongr (finUncurryMeasEquiv_sscp n m)
      have hms2 : MeasurePreserving s2 volume volume :=
        (MeasurePreserving.id volume).prod (measurePreserving_finUncurry_sscp n m)
      let s3 : (Fin m → ℝ) × (Fin n × Fin m → ℝ) ≃ᵐ (Fin m ⊕ (Fin n × Fin m) → ℝ) :=
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ (Fin n × Fin m) ↦ ℝ)).symm
      have hms3 : MeasurePreserving s3 volume volume :=
        MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm
          (fun _ : Fin m ⊕ (Fin n × Fin m) ↦ ℝ)
      let eqvIdx : (Fin m ⊕ (Fin n × Fin m)) ≃ (Fin (n + 1) × Fin m) :=
        { toFun := fun s ↦ match s with
            | Sum.inl c => (0, c)
            | Sum.inr (i, c) => (i.succ, c)
          invFun := fun p ↦ Fin.cases (Sum.inl p.2) (fun i ↦ Sum.inr (i, p.2)) p.1
          left_inv := fun s ↦ by
            cases s with
            | inl c => rfl
            | inr ic => rcases ic with ⟨i, c⟩; simp
          right_inv := fun ⟨j, c⟩ ↦ by
            refine Fin.cases ?_ (fun i ↦ ?_) j <;> rfl }
      let s4 : (Fin m ⊕ (Fin n × Fin m) → ℝ) ≃ᵐ (Fin (n + 1) × Fin m → ℝ) :=
        MeasurableEquiv.arrowCongr' eqvIdx (MeasurableEquiv.refl ℝ)
      have hms4 : MeasurePreserving s4 volume volume :=
        MeasureTheory.volume_preserving_arrowCongr' eqvIdx (MeasurableEquiv.refl ℝ)
          (MeasurePreserving.id volume)
      have hfn :
          (finUncurryMeasEquiv_sscp (n + 1) m :
            (Fin (n + 1) → Fin m → ℝ) → (Fin (n + 1) × Fin m → ℝ)) =
          s4 ∘ s3 ∘ s2 ∘ s1 := by
        funext f ⟨j, c⟩
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · rfl
        · rfl
      change MeasurePreserving
        (finUncurryMeasEquiv_sscp (n + 1) m :
          (Fin (n + 1) → Fin m → ℝ) → (Fin (n + 1) × Fin m → ℝ))
        volume volume
      rw [hfn]
      exact hms4.comp (hms3.comp (hms2.comp hms1))

/-- Canonical coordinate flattening `(I → EuclideanSpace ℝ (Fin m)) ≃ᵐ (I × Fin m → ℝ)` sending
    `ξ` to `fun (i, c) ↦ (ξ i).ofLp c`. -/
def euclFlattenEquiv (I : Type*) [Fintype I] (m : ℕ) :
    (I → EuclideanSpace ℝ (Fin m)) ≃ᵐ (I × Fin m → ℝ) :=
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let me_eucl : EuclideanSpace ℝ (Fin m) ≃ᵐ (Fin m → ℝ) :=
    (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.toMeasurableEquiv
  let step1 : (I → EuclideanSpace ℝ (Fin m)) ≃ᵐ (Fin (Fintype.card I) → Fin m → ℝ) :=
    MeasurableEquiv.arrowCongr' eI me_eucl
  let step2 : (Fin (Fintype.card I) × Fin m → ℝ) ≃ᵐ (I × Fin m → ℝ) :=
    MeasurableEquiv.arrowCongr' (Equiv.prodCongrLeft fun _ ↦ eI.symm) (MeasurableEquiv.refl ℝ)
  (step1.trans (finUncurryMeasEquiv_sscp (Fintype.card I) m)).trans step2

private lemma euclFlattenEquiv_apply {I : Type*} [Fintype I] {m : ℕ}
    (ξ : I → EuclideanSpace ℝ (Fin m)) (p : I × Fin m) :
    euclFlattenEquiv I m ξ p = (ξ p.1).ofLp p.2 := by
  unfold euclFlattenEquiv
  change (ξ ((Fintype.equivFin I).symm ((Fintype.equivFin I) p.1))).ofLp p.2 = (ξ p.1).ofLp p.2
  rw [Equiv.symm_apply_apply]

private lemma measurePreserving_euclFlattenEquiv (I : Type*) [Fintype I] (m : ℕ) :
    MeasurePreserving (euclFlattenEquiv I m) volume volume := by
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let me_eucl : EuclideanSpace ℝ (Fin m) ≃ᵐ (Fin m → ℝ) :=
    (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.toMeasurableEquiv
  have hmp1 : MeasurePreserving (MeasurableEquiv.arrowCongr' eI me_eucl) volume volume :=
    MeasureTheory.volume_preserving_arrowCongr' eI me_eucl (PiLp.volume_preserving_ofLp (Fin m))
  have hmp2 : MeasurePreserving (finUncurryMeasEquiv_sscp (Fintype.card I) m) volume volume :=
    measurePreserving_finUncurry_sscp (Fintype.card I) m
  have hmp3 : MeasurePreserving
      (MeasurableEquiv.arrowCongr' (Equiv.prodCongrLeft fun _ : Fin m ↦ eI.symm)
        (MeasurableEquiv.refl ℝ)) volume volume :=
    MeasureTheory.volume_preserving_arrowCongr' (Equiv.prodCongrLeft fun _ : Fin m ↦ eI.symm)
      (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  exact hmp3.comp (hmp2.comp hmp1)

/-- **`SSCP2a` (`truncated_euclBall_gaussian_det_sandwich`):**
    Condition-number-free (`0` `c_max` eigenvalue bound!) closed-form determinant evaluation of the
    truncated Euclidean ball Gaussian integral on `I → EuclideanSpace ℝ (Fin m)`:
    splitting `-(1 / 2) * Q = -(1 / 4) * Q - (1 / 4) * Q` on `{∀ i, ‖ξ i‖ < r}ᶜ` (`∃ i, r ≤ ‖ξ i‖`,
    hence `r^2 ≤ ∑ p, (v p)^2`) and evaluating `det ((1 / 2) • Q) = (1 / 2)^(|I| * m) * det Q`
    proves:
    `(1 - (√2)^(|I| * m) * exp(-(c_min / 4) * r^2)) * ((√(2 * π))^(|I| * m) / √(det Q)) ≤
     ∫ ξ in {∀ i, ‖ξ i‖ < r}, exp(-(1 / 2) * quadFormMat Q (euclFlattenEquiv I m ξ)) ∂volume ≤
     (√(2 * π))^(|I| * m) / √(det Q)`. -/
theorem truncated_euclBall_gaussian_det_sandwich
    {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (Q : Matrix (I × Fin m) (I × Fin m) ℝ) (hQ : Q.IsHermitian)
    {c_min r : ℝ} (hc : 0 < c_min) (hr : 0 < r)
    (hcoerc : ∀ v : I × Fin m → ℝ, c_min * (∑ p : I × Fin m, (v p) ^ 2) ≤ quadFormMat Q v) :
    let N_dim : ℕ := Fintype.card I * m
    let Z_full : ℝ := (Real.sqrt (2 * Real.pi)) ^ N_dim / Real.sqrt Q.det
    let B_fluct : Set (I → EuclideanSpace ℝ (Fin m)) := { ξ | ∀ i : I, ‖ξ i‖ < r }
    0 < Q.det ∧
    (1 - (Real.sqrt 2) ^ N_dim * Real.exp (-(c_min / 4) * r ^ 2)) * Z_full ≤
      (∫ ξ in B_fluct,
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (euclFlattenEquiv I m ξ)) ∂volume) ∧
    (∫ ξ in B_fluct,
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (euclFlattenEquiv I m ξ)) ∂volume) ≤
      Z_full := by
  intro N_dim Z_full B_fluct
  have hcard_prod : Fintype.card (I × Fin m) = N_dim := by
    rw [Fintype.card_prod, Fintype.card_fin]
  obtain ⟨hdet_pos, hint_Q, hZ_Q⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  rw [hcard_prod] at hZ_Q
  -- Also evaluate `(1 / 2 : ℝ) • Q` for the exterior tail.
  let Q_half : Matrix (I × Fin m) (I × Fin m) ℝ := (1 / 2 : ℝ) • Q
  have hQh_herm : Q_half.IsHermitian := by
    refine Matrix.IsHermitian.ext fun p q ↦ ?_
    have h := congrArg (fun M ↦ M p q) hQ.eq
    simpa [Q_half] using h
  have hcoerc_half : ∀ v : I × Fin m → ℝ,
      (c_min / 2) * (∑ p : I × Fin m, (v p) ^ 2) ≤ quadFormMat Q_half v := fun v ↦ by
    have hqf : quadFormMat Q_half v = (1 / 2 : ℝ) * quadFormMat Q v := by
      unfold quadFormMat Q_half
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hqf]
    linarith [hcoerc v]
  obtain ⟨_, hint_Qh, hZ_Qh⟩ := gaussian_multidim_integral_eq_det Q_half hQh_herm
    (half_pos hc) hcoerc_half
  rw [hcard_prod] at hZ_Qh
  have hZ_Qh_eq : multidimGaussZ Q_half = (Real.sqrt 2) ^ N_dim * Z_full := by
    rw [hZ_Qh]
    have hdet_h : Q_half.det = ((1 / 2 : ℝ) ^ N_dim) * Q.det := by
      dsimp [Q_half]
      rw [Matrix.det_smul, hcard_prod]
    have hsqrt_h : Real.sqrt Q_half.det = ((1 / Real.sqrt 2) ^ N_dim) * Real.sqrt Q.det := by
      have h1 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
      have hpow_sq : (1 / 2 : ℝ) ^ N_dim = ((1 / Real.sqrt 2) ^ N_dim) ^ 2 := by
        rw [← h1, ← pow_mul, mul_comm 2 N_dim, pow_mul]
      rw [hdet_h, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N_dim),
        hpow_sq, Real.sqrt_sq (by positivity)]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hsQ_pos : 0 < Real.sqrt Q.det := Real.sqrt_pos.mpr hdet_pos
    have hprod_one : (1 / Real.sqrt 2) ^ N_dim * (Real.sqrt 2) ^ N_dim = 1 := by
      rw [← mul_pow, one_div_mul_cancel hs2_pos.ne', one_pow]
    rw [hsqrt_h]
    dsimp [Z_full]
    have hden_ne : (1 / Real.sqrt 2) ^ N_dim * Real.sqrt Q.det ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (div_ne_zero one_ne_zero hs2_pos.ne')) hsQ_pos.ne'
    rw [div_eq_iff hden_ne]
    calc (Real.sqrt (2 * Real.pi)) ^ N_dim
        = ((Real.sqrt (2 * Real.pi)) ^ N_dim / Real.sqrt Q.det) * Real.sqrt Q.det := by
            rw [div_mul_cancel₀ _ hsQ_pos.ne']
      _ = ((Real.sqrt (2 * Real.pi)) ^ N_dim / Real.sqrt Q.det) *
            ((1 / Real.sqrt 2) ^ N_dim * (Real.sqrt 2) ^ N_dim) * Real.sqrt Q.det := by
            rw [hprod_one, mul_one]
      _ = (Real.sqrt 2) ^ N_dim * ((Real.sqrt (2 * Real.pi)) ^ N_dim / Real.sqrt Q.det) *
            ((1 / Real.sqrt 2) ^ N_dim * Real.sqrt Q.det) := by ring
  -- Pull back to `I → EuclideanSpace ℝ (Fin m)` via `euclFlattenEquiv I m`.
  let me := euclFlattenEquiv I m
  have hmp : MeasurePreserving me volume volume := measurePreserving_euclFlattenEquiv I m
  let g_full : (I → EuclideanSpace ℝ (Fin m)) → ℝ := fun ξ ↦
    Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (me ξ))
  let g_half : (I → EuclideanSpace ℝ (Fin m)) → ℝ := fun ξ ↦
    Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_half (me ξ))
  have hint_gf : Integrable g_full volume :=
    (hmp.integrable_comp_emb me.measurableEmbedding).mpr hint_Q
  have hint_gh : Integrable g_half volume :=
    (hmp.integrable_comp_emb me.measurableEmbedding).mpr hint_Qh
  have hIfull_eq : (∫ ξ, g_full ξ ∂volume) = Z_full := by
    have h1 := hmp.integral_comp me.measurableEmbedding
      (fun v : I × Fin m → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))
    calc (∫ ξ, g_full ξ ∂volume)
        = ∫ v, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) ∂volume := h1
      _ = multidimGaussZ Q := rfl
      _ = Z_full := hZ_Q
  have hIhalf_eq : (∫ ξ, g_half ξ ∂volume) = (Real.sqrt 2) ^ N_dim * Z_full := by
    have h1 := hmp.integral_comp me.measurableEmbedding
      (fun v : I × Fin m → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_half v))
    calc (∫ ξ, g_half ξ ∂volume)
        = ∫ v, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_half v) ∂volume := h1
      _ = multidimGaussZ Q_half := rfl
      _ = (Real.sqrt 2) ^ N_dim * Z_full := hZ_Qh_eq
  have hBf_meas : MeasurableSet B_fluct := by
    have heq : B_fluct =
        Set.univ.pi (fun _ : I ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) := by
      ext ξ; simp only [B_fluct, Set.mem_ofPred_eq, Set.mem_univ_pi, Metric.mem_ball,
        dist_zero_right]
    rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  have hsplit : (∫ ξ in B_fluct, g_full ξ ∂volume) + (∫ ξ in B_fluctᶜ, g_full ξ ∂volume) =
      Z_full := by
    rw [integral_add_compl hBf_meas hint_gf, hIfull_eq]
  have hub : (∫ ξ in B_fluct, g_full ξ ∂volume) ≤ Z_full := by
    have hcompl_nn : 0 ≤ ∫ ξ in B_fluctᶜ, g_full ξ ∂volume :=
      setIntegral_nonneg hBf_meas.compl fun _ _ ↦ (Real.exp_pos _).le
    linarith
  have hext_le : (∫ ξ in B_fluctᶜ, g_full ξ ∂volume) ≤
      (Real.sqrt 2) ^ N_dim * Real.exp (-(c_min / 4) * r ^ 2) * Z_full := by
    have hpt : ∀ ξ ∈ B_fluctᶜ,
        g_full ξ ≤ Real.exp (-(c_min / 4) * r ^ 2) * g_half ξ := by
      intro ξ hξ_not
      have hex_ge : ∃ i₀ : I, r ≤ ‖ξ i₀‖ := by
        by_contra hall
        push Not at hall
        exact hξ_not hall
      obtain ⟨i₀, hi₀⟩ := hex_ge
      have hnorm_sum : r ^ 2 ≤ ∑ p : I × Fin m, (me ξ p) ^ 2 := by
        have h1 : r ^ 2 ≤ ‖ξ i₀‖ ^ 2 := pow_le_pow_left₀ hr.le hi₀ 2
        have h2 : ‖ξ i₀‖ ^ 2 ≤ ∑ i : I, ‖ξ i‖ ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖ξ i‖) (Finset.mem_univ i₀)
        have h3 : (∑ i : I, ‖ξ i‖ ^ 2) = ∑ p : I × Fin m, (me ξ p) ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.sum_congr rfl fun c _ ↦ by
            dsimp [me]; rw [euclFlattenEquiv_apply]
        linarith
      have hqf_h : quadFormMat Q_half (me ξ) = (1 / 2 : ℝ) * quadFormMat Q (me ξ) := by
        unfold quadFormMat Q_half
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      have hq_ge : c_min * r ^ 2 ≤ quadFormMat Q (me ξ) :=
        (mul_le_mul_of_nonneg_left hnorm_sum hc.le).trans (hcoerc (me ξ))
      dsimp [g_full, g_half]
      rw [← Real.exp_add, hqf_h]
      exact Real.exp_le_exp.mpr (by linarith)
    have hm := setIntegral_mono_on hint_gf.integrableOn
      (hint_gh.const_mul (Real.exp (-(c_min / 4) * r ^ 2))).integrableOn hBf_meas.compl hpt
    have htot : (∫ ξ in B_fluctᶜ, Real.exp (-(c_min / 4) * r ^ 2) * g_half ξ ∂volume) ≤
        ∫ ξ, Real.exp (-(c_min / 4) * r ^ 2) * g_half ξ ∂volume := by
      have hpos : 0 ≤ ∫ ξ in B_fluct, Real.exp (-(c_min / 4) * r ^ 2) * g_half ξ ∂volume :=
        setIntegral_nonneg hBf_meas fun _ _ ↦ by dsimp [g_half]; positivity
      have had := integral_add_compl hBf_meas (hint_gh.const_mul (Real.exp (-(c_min / 4) * r ^ 2)))
      linarith
    calc (∫ ξ in B_fluctᶜ, g_full ξ ∂volume)
        ≤ ∫ ξ, Real.exp (-(c_min / 4) * r ^ 2) * g_half ξ ∂volume := hm.trans htot
      _ = Real.exp (-(c_min / 4) * r ^ 2) * ∫ ξ, g_half ξ ∂volume :=
          MeasureTheory.integral_const_mul _ _
      _ = (Real.sqrt 2) ^ N_dim * Real.exp (-(c_min / 4) * r ^ 2) * Z_full := by
          rw [hIhalf_eq]; ring
  refine ⟨hdet_pos, ?_, hub⟩
  linarith [hsplit, hext_le]

/-- **`SSCP2b` (`faithful_curved_saddle_closedForm_det_sandwich`):**
    Welds `CTLD2b-2` (`evenParity_saddle_to_gaussian_quadratic_sandwich`) + `SSCP2a`
    (`truncated_euclBall_gaussian_det_sandwich`): whenever the shifted 4th-order saddle + curvature
    form `2 * β * Q_quart ξ + (F_sc.c_R / 12) * ∑ i, ‖ξ i‖ ^ 2` equals
    `quadFormMat Q_tot (euclFlattenEquiv I d_lie ξ)` for a Hermitian matrix `Q_tot` with coercivity
    `c_min > 0`, evaluates the curved `nonTreeHaar4D G_sc Nc Nf` saddle integral around `W_bg`
    directly in closed form via `(√(2 * π))^(49 * |Nc| * d_lie) / √(det Q_tot)`! -/
theorem faithful_curved_saddle_closedForm_det_sandwich
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W_bg : NonTreeLink4D Nc Nf → G_sc)
    {β r_bg r_fluct r_J C_J B_odd c_min : ℝ}
    (hβ : 0 < β) (hr_bg0 : 0 ≤ r_bg) (hr_bg : r_bg ≤ 1 / 20)
    (hrf_pos : 0 < r_fluct) (hrf_20 : r_fluct ≤ 1 / 20)
    (hrf_chart : r_fluct ≤ haarChartRadius (faithfulRange F_sc) (isClosed_faithfulRange F_sc))
    (hrf_J : r_fluct ≤ r_J) (hrJ_10 : r_J ≤ 1 / 10) (hCJ : 0 ≤ C_J)
    (hlog_J : ∀ X : lieTangent (faithfulRange F_sc) (isClosed_faithfulRange F_sc),
      frobNorm X.1 ≤ r_J →
      |Real.log (haarExpJacobian X) + (F_sc.c_R / 24) * frobNorm X.1 ^ 2| ≤
        C_J * frobNorm X.1 ^ 4)
    (hbg : ∀ e : Link4D Nf, frobNorm (F_sc.rep.ρ (extendTreeOne W_bg e) - 1) ≤ r_bg)
    (hB_odd0 : 0 ≤ B_odd)
    (hodd_bd : ∀ ξ : (Site4D Nc × CellNonTreeIdx) →
        EuclideanSpace ℝ
          (Fin (lieDimSubgroup (faithfulRange F_sc) (isClosed_faithfulRange F_sc))),
      (∀ i, ‖ξ i‖ < r_fluct) →
      let Y := treeZeroLieEmbed F_sc hNf (fun i ↦ chartToFaithfulLie F_sc (ξ i))
      let U_bg := extendTreeOne W_bg
      let U_pos : Link4D Nf → G_sc := fun e ↦ U_bg e * expElemFaithful F_sc (Y e).1 (Y e).2
      let U_neg : Link4D Nf → G_sc := fun e ↦ U_bg e * expElemFaithful F_sc (-(Y e)).1 (-(Y e)).2
      |(1 / 2 : ℝ) *
        ((∑ p : Plaquette4D Nf,
            ((d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U_pos p))) -
          (∑ p : Plaquette4D Nf,
            ((d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U_neg p))))| ≤
        B_odd)
    (Q_tot : Matrix ((Site4D Nc × CellNonTreeIdx) ×
        Fin (lieDimSubgroup (faithfulRange F_sc) (isClosed_faithfulRange F_sc)))
      ((Site4D Nc × CellNonTreeIdx) ×
        Fin (lieDimSubgroup (faithfulRange F_sc) (isClosed_faithfulRange F_sc))) ℝ)
    (hQtot_herm : Q_tot.IsHermitian) (hc_min : 0 < c_min)
    (hcoerc : ∀ v, c_min * (∑ p, (v p) ^ 2) ≤ quadFormMat Q_tot v)
    (hQtot_eq : ∀ ξ : (Site4D Nc × CellNonTreeIdx) →
        EuclideanSpace ℝ
          (Fin (lieDimSubgroup (faithfulRange F_sc) (isClosed_faithfulRange F_sc))),
      let Y := treeZeroLieEmbed F_sc hNf (fun i ↦ chartToFaithfulLie F_sc (ξ i))
      let U_bg := extendTreeOne W_bg
      let Q_quart := ∑ p : Plaquette4D Nf,
        (plaqQuarticOrbitalQuad (F_sc.rep.ρ (plaquetteHolonomy4D U_bg p))
            (fun k ↦ (plaqParallelTransportFluct F_sc U_bg Y p k).1) +
          plaqParamagneticSpinQuad (F_sc.rep.ρ (plaquetteHolonomy4D U_bg p))
            (fun k ↦ (plaqParallelTransportFluct F_sc U_bg Y p k).1));
      -(1 / 2 : ℝ) * quadFormMat Q_tot
          (euclFlattenEquiv (Site4D Nc × CellNonTreeIdx)
            (lieDimSubgroup (faithfulRange F_sc) (isClosed_faithfulRange F_sc)) ξ) =
        -β * Q_quart - (F_sc.c_R / 24) * ∑ i, ‖ξ i‖ ^ 2) :
    let H := faithfulRange F_sc
    let hCl := isClosed_faithfulRange F_sc
    let d_lie : ℕ := lieDimSubgroup H hCl
    let I := Site4D Nc × CellNonTreeIdx
    let N_dim : ℕ := Fintype.card I * d_lie
    let U_bg : Link4D Nf → G_sc := extendTreeOne W_bg
    let S_bg : ℝ :=
      ∑ p : Plaquette4D Nf, ((d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U_bg p))
    let C_quart : ℝ := β * 640 * (Fintype.card (Plaquette4D Nf) : ℝ) *
      (r_bg * r_fluct ^ 3 + r_fluct ^ 4)
    let E_jac4 : ℝ := C_J * (Fintype.card I : ℝ) * r_fluct ^ 4
    let Z_det : ℝ := (Real.sqrt (2 * Real.pi)) ^ N_dim / Real.sqrt Q_tot.det
    let S_ball : Set (NonTreeLink4D Nc Nf → G_sc) :=
      { W | ∀ w : NonTreeLink4D Nc Nf,
          faithfulOnto F_sc ((W_bg w)⁻¹ * W w) ∈ expBall H hCl r_fluct }
    0 < Q_tot.det ∧
    (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
        Real.exp (-β * S_bg - C_quart - E_jac4) *
        ((1 - (Real.sqrt 2) ^ N_dim * Real.exp (-(c_min / 4) * r_fluct ^ 2)) * Z_det) ≤
      (∫ W in S_ball,
        Real.exp (-β * ∑ p : Plaquette4D Nf,
          ((d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G_sc Nc Nf)) ∧
    (∫ W in S_ball,
        Real.exp (-β * ∑ p : Plaquette4D Nf,
          ((d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G_sc Nc Nf)) ≤
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
        Real.exp (-β * S_bg + C_quart + E_jac4 + (β * B_odd) ^ 2 / 2) * Z_det := by
  intro H hCl d_lie I N_dim U_bg S_bg C_quart E_jac4 Z_det S_ball
  obtain ⟨hdet_pos, hgauss_lo, hgauss_hi⟩ := truncated_euclBall_gaussian_det_sandwich
    (I := I) (m := d_lie) Q_tot hQtot_herm hc_min hrf_pos hcoerc
  obtain ⟨hsad_lo, hsad_hi⟩ := evenParity_saddle_to_gaussian_quadratic_sandwich F_sc hNf W_bg
    hβ hr_bg0 hr_bg hrf_pos hrf_20 hrf_chart hrf_J hrJ_10 hCJ hlog_J hbg hB_odd0 hodd_bd
  have hI_eq :
      (∫ ξ in {ξ : I → EuclideanSpace ℝ (Fin d_lie) | ∀ i : I, ‖ξ i‖ < r_fluct},
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q_tot (euclFlattenEquiv I d_lie ξ)) ∂volume) =
      ∫ ξ in {ξ : I → EuclideanSpace ℝ (Fin d_lie) | ∀ i : I, ‖ξ i‖ < r_fluct},
        Real.exp (-β *
          (∑ p : Plaquette4D Nf,
            (plaqQuarticOrbitalQuad (F_sc.rep.ρ (plaquetteHolonomy4D U_bg p))
                (fun k ↦ (plaqParallelTransportFluct F_sc U_bg
                  (treeZeroLieEmbed F_sc hNf (fun i ↦ chartToFaithfulLie F_sc (ξ i))) p k).1) +
              plaqParamagneticSpinQuad (F_sc.rep.ρ (plaquetteHolonomy4D U_bg p))
                (fun k ↦ (plaqParallelTransportFluct F_sc U_bg
                  (treeZeroLieEmbed F_sc hNf (fun i ↦ chartToFaithfulLie F_sc (ξ i))) p k).1))) -
          (F_sc.c_R / 24) * ∑ i : I, ‖ξ i‖ ^ 2) ∂volume := by
    congr 1; funext ξ; rw [hQtot_eq ξ]
  rw [hI_eq] at hgauss_lo hgauss_hi
  have hc_nn : 0 ≤ (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) :=
    pow_nonneg (haarChartConst_pos H hCl).le _
  refine ⟨hdet_pos, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hgauss_lo
      (mul_nonneg hc_nn (Real.exp_pos _).le)).trans hsad_lo
  · exact hsad_hi.trans (mul_le_mul_of_nonneg_left hgauss_hi
      (mul_nonneg hc_nn (Real.exp_pos _).le))

end SSCP2
/-! ## Section 3 (`SSCP3`): `stapledBlockKer` Smoothing & Pure-Mayer `GradedBudget` Step -/

section SSCP3

/-- **`SSCP3a` (`continuous_stapledBlockKer_smoothed_integral`):**
    Smoothing **any** bounded `AEStronglyMeasurable` fine-lattice function `φ : (Link4D Nf → G) → ℝ`
    (`∀ U, |φ U| ≤ M`, including discontinuous small-field/mandatory-cover indicators) against
    `stapledBlockKer G s a U V` over `linkHaar4D G Nf` produces a **globally `Continuous`** function
    of the coarse field `V : Link4D Nc → G`. -/
theorem continuous_stapledBlockKer_smoothed_integral
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {φ : (Link4D Nf → G) → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hφ_meas : AEStronglyMeasurable φ (linkHaar4D G Nf))
    (hφ_bd : ∀ U : Link4D Nf → G, |φ U| ≤ M) :
    Continuous (fun V : Link4D Nc → G ↦
      ∫ U : Link4D Nf → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * φ U ∂(linkHaar4D G Nf)) := by
  have : Nonempty G := ⟨1⟩
  have hK_cont : Continuous
      (Function.uncurry (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a)) :=
    continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a
  obtain ⟨K_max, hK_max⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  let K_pos : ℝ := max 0 K_max
  have hK_pos_nn : 0 ≤ K_pos := le_max_left 0 K_max
  have hK_le : ∀ (U : Link4D Nf → G) (V : Link4D Nc → G),
      |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V| ≤ K_pos := fun U V ↦ by
    have h1 := hK_max (U, V) (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_right 0 K_max)
  refine MeasureTheory.continuous_of_dominated
    (bound := fun _ : Link4D Nf → G ↦ K_pos * M)
    (fun V ↦
      (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).aestronglyMeasurable.mul
        hφ_meas)
    (fun V ↦ Eventually.of_forall fun U ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hK_le U V) (hφ_bd U) (abs_nonneg _) hK_pos_nn)
    (integrable_const (K_pos * M))
    (Eventually.of_forall fun U ↦
      (hK_cont.comp (continuous_const.prodMk continuous_id)).mul continuous_const)

private lemma measurable_cellCustomSmallFieldInd
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (δ : ℝ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) :
    Measurable (cellCustomSmallFieldInd s δ hNf x : (Link4D Nf → G) → ℝ) := by
  classical
  have : ∀ μ, NeZero (Nf μ) := fun μ ↦
    ⟨by rw [hNf μ]; exact mul_ne_zero two_ne_zero (NeZero.ne (Nc μ))⟩
  unfold cellCustomSmallFieldInd
  have hopen : IsOpen
      {U : Link4D Nf → G | ∀ p ∈ cellPlaqFinset (Nf := Nf) x,
        s 1 - s (plaquetteHolonomy4D U p) < δ} := by
    have heq :
        {U : Link4D Nf → G | ∀ p ∈ cellPlaqFinset (Nf := Nf) x,
          s 1 - s (plaquetteHolonomy4D U p) < δ} =
        ⋂ p ∈ cellPlaqFinset (Nf := Nf) x, {U | s 1 - s (plaquetteHolonomy4D U p) < δ} := by
      ext U; simp
    rw [heq]
    exact isOpen_biInter_finset fun p _ ↦
      isOpen_lt (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p)))
        continuous_const
  exact measurable_const.indicator hopen.measurableSet

private lemma abs_cellCustomSmallFieldInd_le_one {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (δ : ℝ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) (U : Link4D Nf → G) :
    |cellCustomSmallFieldInd s δ hNf x U| ≤ 1 ∧
    |1 - cellCustomSmallFieldInd s δ hNf x U| ≤ 1 := by
  classical
  unfold cellCustomSmallFieldInd
  rw [Set.indicator_apply]
  split_ifs <;> norm_num

/-- **`SSCP3b` (`continuous_cellCustomPolymerWeight`):**
    For every continuous fine-lattice weight `w : (Link4D Nf → G) → ℝ` and every subset
    `Λ : Finset (Site4D Nc)` of excited cells, `V ↦ cellCustomPolymerWeight G s δ a hNf w Λ V` is
    **globally `Continuous`** on `Link4D Nc → G` (despite the discontinuity of
    `cellCustomSmallFieldInd` in `U`). -/
theorem continuous_cellCustomPolymerWeight
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (δ a : ℝ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {w : (Link4D Nf → G) → ℝ} (hw : Continuous w) (Λ : Finset (Site4D Nc)) :
    Continuous (fun V : Link4D Nc → G ↦
      cellCustomPolymerWeight G s δ a hNf w Λ V) := by
  have : Nonempty G := ⟨1⟩
  obtain ⟨W_max, hW_max⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  let M_w : ℝ := max 0 W_max
  have hMw_nn : 0 ≤ M_w := le_max_left 0 W_max
  let indProd : (Link4D Nf → G) → ℝ := fun U ↦
    (∏ x ∈ Λᶜ, cellCustomSmallFieldInd s δ hNf x U) *
      (∏ x ∈ Λ, (1 - cellCustomSmallFieldInd s δ hNf x U))
  have hind_meas : Measurable indProd :=
    (Finset.measurable_prod Λᶜ fun x _ ↦
      measurable_cellCustomSmallFieldInd G hs δ hNf x).mul
    (Finset.measurable_prod Λ fun x _ ↦
      measurable_const.sub (measurable_cellCustomSmallFieldInd G hs δ hNf x))
  have hind_bd : ∀ U : Link4D Nf → G, |indProd U| ≤ 1 := fun U ↦ by
    have hprod01 : ∀ (S : Finset (Site4D Nc)) (f : Site4D Nc → ℝ),
        (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → (∏ x ∈ S, f x) ≤ 1 := by
      intro S f hf0 hf1
      classical
      refine Finset.induction_on S (by simp) fun a t hat ih ↦ ?_
      rw [Finset.prod_insert hat]
      nlinarith [hf0 a, hf1 a, Finset.prod_nonneg (s := t) fun x _ ↦ hf0 x]
    dsimp [indProd]
    rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
    have h1 : (∏ x ∈ Λᶜ, |cellCustomSmallFieldInd s δ hNf x U|) ≤ 1 :=
      hprod01 Λᶜ _ (fun _ ↦ abs_nonneg _)
        (fun x ↦ (abs_cellCustomSmallFieldInd_le_one s δ hNf x U).1)
    have h2 : (∏ x ∈ Λ, |1 - cellCustomSmallFieldInd s δ hNf x U|) ≤ 1 :=
      hprod01 Λ _ (fun _ ↦ abs_nonneg _)
        (fun x ↦ (abs_cellCustomSmallFieldInd_le_one s δ hNf x U).2)
    nlinarith [
      Finset.prod_nonneg (s := Λᶜ)
        (fun x _ ↦ abs_nonneg (cellCustomSmallFieldInd s δ hNf x U)),
      Finset.prod_nonneg (s := Λ)
        (fun x _ ↦ abs_nonneg (1 - cellCustomSmallFieldInd s δ hNf x U))]
  let φ : (Link4D Nf → G) → ℝ := fun U ↦ indProd U * w U
  have hφ_meas : AEStronglyMeasurable φ (linkHaar4D G Nf) :=
    (hind_meas.mul hw.measurable).aestronglyMeasurable
  have hφ_bd : ∀ U : Link4D Nf → G, |φ U| ≤ M_w := fun U ↦ by
    dsimp [φ]
    rw [abs_mul]
    have hw_le : |w U| ≤ M_w := by
      have h1 := hW_max U (Set.mem_univ U)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_right 0 W_max)
    calc |indProd U| * |w U| ≤ 1 * M_w :=
          mul_le_mul (hind_bd U) hw_le (abs_nonneg _) zero_le_one
      _ = M_w := one_mul M_w
  have heq : (fun V : Link4D Nc → G ↦ cellCustomPolymerWeight G s δ a hNf w Λ V) =
      fun V : Link4D Nc → G ↦
        ∫ U : Link4D Nf → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * φ U ∂(linkHaar4D G Nf) := by
    funext V
    unfold cellCustomPolymerWeight
    congr 1; funext U; dsimp [φ, indProd]; ring
  rw [heq]
  exact continuous_stapledBlockKer_smoothed_integral G hs a hMw_nn hφ_meas hφ_bd

local instance instNeZeroTwoMul_sscp3 (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxHalf_sscp3 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxFull_sscp3 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- **`SSCP3c` (`cellCustom_mayer_smoothed_step_and_gradedBudget`):**
    Welds `ISCC1a` (`faithful_cellCustom_mayer_partition_and_peierls_le`) + `SSCP3b`
    (`continuous_cellCustomPolymerWeight`) + `CTLD3b` (`stapledBlock_gradedBudgetExit_step`):
    whenever the pure small-field (`Λ = ∅`) integral `cellCustomPolymerWeight ... ∅` matches the
    coarse local + wrapping Boltzmann weight (`z_cell ^ |Site4D Nc| * dressedBoltzmann4D ...`), the
    residual `ΔE` is **identically** the non-empty large-field cell Mayer sum
    `∑ Λ ∈ Finset.univ.erase ∅, cellCustomPolymerWeight ... Λ`, is **automatically `Continuous`**
    (zero continuity hypothesis on `ΔE`!), and steps `GradedBudgetExitTube` from `2 * L` to `L`. -/
theorem cellCustom_mayer_smoothed_step_and_gradedBudget
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ L : ℕ) [NeZero L]
    {δ a₀ B_Φ β_lo β_hi C_rect η_wrap η_l1 : ℝ}
    (ha₀ : 0 < a₀)
    (T_fine : GeneralRangeCoupledExitTheory G d F r₀ B_Φ (2 * L))
    (htube_f : GradedBudgetExitTube G F r₀ B_Φ β_lo β_hi C_rect η_wrap η_l1 T_fine)
    {z_cell β'_eff c'_rect η'_wrap δ_l1 : ℝ}
    (hz_cell : 0 < z_cell) (hη'_w_nn : 0 ≤ η'_wrap) (hδ_l1_nn : 0 ≤ δ_l1)
    (hβ'_lo : β_lo ≤ β'_eff) (hβ'_hi : β'_eff ≤ β_hi) (hc'_bd : |c'_rect| ≤ C_rect)
    (Φ'_loc : (PatchLinkIdx r₀ → G) → ℝ)
    (hΦ'_cont : Continuous Φ'_loc) (hΦ'_gi : IsPatchGaugeInvariant Φ'_loc)
    (hΦ'_bd : ∀ p : PatchLinkIdx r₀ → G, |Φ'_loc p| ≤ B_Φ)
    (R'_wrap_h : (Link4D (boxHalf4D L) → G) → ℝ)
    (R'_wrap_f : (Link4D (boxFull4D L) → G) → ℝ)
    (hR'_h_cont : Continuous R'_wrap_h) (hR'_f_cont : Continuous R'_wrap_f)
    (hR'_h_bd : ∀ U : Link4D (boxHalf4D L) → G, |R'_wrap_h U| ≤ η'_wrap)
    (hR'_f_bd : ∀ V : Link4D (boxFull4D L) → G, |R'_wrap_f V| ≤ 2 * η'_wrap)
    (hNf_h : ∀ μ : Fin 4, boxHalf4D (2 * L) μ = 2 * boxHalf4D L μ)
    (hNf_f : ∀ μ : Fin 4, boxFull4D (2 * L) μ = 2 * boxFull4D L μ)
    (hsmall_h : ∀ U : Link4D (boxHalf4D L) → G,
      cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNf_h
        (dressedBoltzmann4D F.wilsonPlaq T_fine.β_eff T_fine.c_rect
          (fun Uf' ↦ localPatchAction4D T_fine.Φ_loc Uf' + T_fine.R_wrap_h Uf'))
        ∅ U =
      z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
        dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
          (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_wrap_h U') U)
    (hsmall_f : ∀ V : Link4D (boxFull4D L) → G,
      cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNf_f
        (dressedBoltzmann4D F.wilsonPlaq T_fine.β_eff T_fine.c_rect
          (fun Vf' ↦ localPatchAction4D T_fine.Φ_loc Vf' + T_fine.R_wrap_f Vf'))
        ∅ V =
      z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
        dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
          (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_wrap_f V') V)
    (hmayer_h_l1 :
      ∫ U, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxHalf4D L)))).erase ∅,
          cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNf_h
            (dressedBoltzmann4D F.wilsonPlaq T_fine.β_eff T_fine.c_rect
              (fun Uf' ↦ localPatchAction4D T_fine.Φ_loc Uf' + T_fine.R_wrap_h Uf'))
            Λ U| ∂(linkHaar4D G (boxHalf4D L)) ≤
      δ_l1 * (z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
        dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxHalf4D L)
          (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_wrap_h U')))
    (hmayer_f_l1 :
      ∫ V, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxFull4D L)))).erase ∅,
          cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNf_f
            (dressedBoltzmann4D F.wilsonPlaq T_fine.β_eff T_fine.c_rect
              (fun Vf' ↦ localPatchAction4D T_fine.Φ_loc Vf' + T_fine.R_wrap_f Vf'))
            Λ V| ∂(linkHaar4D G (boxFull4D L)) ≤
      (2 * δ_l1) * (z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
        dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxFull4D L)
          (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_wrap_f V'))) :
    let η'_l1 : ℝ := η_l1 + δ_l1 + 2 * η_l1 * δ_l1
    ∃ T_coarse : GeneralRangeCoupledExitTheory G d F r₀ B_Φ L,
      T_coarse.sideTheory =
        GradedBridgeReduction4D.blockTheory G F.continuous_wilsonPlaq a₀ T_fine.sideTheory ∧
      T_coarse.β_bare = T_fine.β_bare ∧
      T_coarse.sharpnesses = T_fine.sharpnesses ++ [a₀] ∧
      T_coarse.β_eff = β'_eff ∧
      T_coarse.c_rect = c'_rect ∧
      T_coarse.Φ_loc = Φ'_loc ∧
      GradedBudgetExitTube G F r₀ B_Φ β_lo β_hi C_rect η'_wrap η'_l1 T_coarse := by
  intro η'_l1
  let hs := F.continuous_wilsonPlaq
  let B_fh := dressedBoltzmann4D F.wilsonPlaq T_fine.β_eff T_fine.c_rect
    (fun Uf' ↦ localPatchAction4D T_fine.Φ_loc Uf' + T_fine.R_wrap_h Uf')
  let B_ff := dressedBoltzmann4D F.wilsonPlaq T_fine.β_eff T_fine.c_rect
    (fun Vf' ↦ localPatchAction4D T_fine.Φ_loc Vf' + T_fine.R_wrap_f Vf')
  have hBfh_cont : Continuous B_fh :=
    (continuous_wilsonBoltzmann4D G hs T_fine.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
          ((continuous_localPatchAction4D T_fine.hΦ_cont).add T_fine.hR_h_cont)))
  have hBff_cont : Continuous B_ff :=
    (continuous_wilsonBoltzmann4D G hs T_fine.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
          ((continuous_localPatchAction4D T_fine.hΦ_cont).add T_fine.hR_f_cont)))
  obtain ⟨_, _, hmayer_eq, _, _⟩ := faithful_cellCustom_mayer_partition_and_peierls_le G F
  let ΔE_h : (Link4D (boxHalf4D L) → G) → ℝ := fun U ↦
    ∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxHalf4D L)))).erase ∅,
      cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNf_h B_fh Λ U
  let ΔE_f : (Link4D (boxFull4D L) → G) → ℝ := fun V ↦
    ∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxFull4D L)))).erase ∅,
      cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNf_f B_ff Λ V
  have hΔE_h_cont : Continuous ΔE_h :=
    continuous_finsetSum _ fun Λ _ ↦
      continuous_cellCustomPolymerWeight G hs δ a₀ hNf_h hBfh_cont Λ
  have hΔE_f_cont : Continuous ΔE_f :=
    continuous_finsetSum _ fun Λ _ ↦
      continuous_cellCustomPolymerWeight G hs δ a₀ hNf_f hBff_cont Λ
  have hpush_h : ∀ U : Link4D (boxHalf4D L) → G,
      (∫ Uf : Link4D (boxHalf4D (2 * L)) → G,
          stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) F.wilsonPlaq a₀ Uf U *
            B_fh Uf ∂(linkHaar4D G (boxHalf4D (2 * L)))) =
        z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
          dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
            (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_wrap_h U') U + ΔE_h U := fun U ↦ by
    have hm := hmayer_eq hNf_h δ a₀ hBfh_cont U
    unfold stepStapledWeight at hm
    rw [← hm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅), hsmall_h U]
  have hpush_f : ∀ V : Link4D (boxFull4D L) → G,
      (∫ Vf : Link4D (boxFull4D (2 * L)) → G,
          stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) F.wilsonPlaq a₀ Vf V *
            B_ff Vf ∂(linkHaar4D G (boxFull4D (2 * L)))) =
        z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
          dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
            (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_wrap_f V') V + ΔE_f V := fun V ↦ by
    have hm := hmayer_eq hNf_f δ a₀ hBff_cont V
    unfold stepStapledWeight at hm
    rw [← hm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅), hsmall_f V]
  exact (stapledBlock_gradedBudgetExit_step G F r₀ L ha₀ T_fine htube_f hz_cell hη'_w_nn
    hδ_l1_nn hβ'_lo hβ'_hi hc'_bd Φ'_loc hΦ'_cont hΦ'_gi hΦ'_bd R'_wrap_h R'_wrap_f ΔE_h ΔE_f
    hR'_h_cont hR'_f_cont hΔE_h_cont hΔE_f_cont hR'_h_bd hR'_f_bd hpush_h hpush_f
    hmayer_h_l1 hmayer_f_l1).2

end SSCP3

/-! ## Section 4 (`SSCP4`): Coupling-Indexed (`W.β_eff`) First Crossing (`0` `c_hi / c_lo` Drift) -/

section SSCP4

private lemma sum_inv_sq_arith_prog_le_sscp {β_t c_lo : ℝ} (hβ_pos : 0 < β_t) (hc_lo : 0 < c_lo) :
    ∀ m : ℕ,
      (∑ j ∈ Finset.range m, 1 / (β_t + (j : ℝ) * c_lo) ^ 2) ≤
        1 / β_t ^ 2 + 1 / (c_lo * β_t)
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | 1 => by
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, add_zero]
      have hnn : 0 ≤ 1 / (c_lo * β_t) := by positivity
      linarith
  | n + 2 => by
      have htel : ∀ k : ℕ,
          (∑ i ∈ Finset.range k,
              1 / ((β_t + (i : ℝ) * c_lo) * (β_t + ((i + 1 : ℕ) : ℝ) * c_lo))) =
            (1 / c_lo) * (1 / β_t - 1 / (β_t + (k : ℝ) * c_lo)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            have ha_pos : 0 < β_t + (k : ℝ) * c_lo := by positivity
            have hb_pos : 0 < β_t + ((k + 1 : ℕ) : ℝ) * c_lo := by positivity
            have hstep : 1 / ((β_t + (k : ℝ) * c_lo) * (β_t + ((k + 1 : ℕ) : ℝ) * c_lo)) =
                (1 / c_lo) * (1 / (β_t + (k : ℝ) * c_lo) -
                  1 / (β_t + ((k + 1 : ℕ) : ℝ) * c_lo)) := by
              field_simp [hc_lo.ne', ha_pos.ne', hb_pos.ne']
              push_cast; ring
            rw [hstep]
            ring
      -- Split `j = 0` from `j = i + 1` (`i ∈ range (n + 1)`).
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hdom : ∀ i : ℕ,
          1 / (β_t + ((i + 1 : ℕ) : ℝ) * c_lo) ^ 2 ≤
            1 / ((β_t + (i : ℝ) * c_lo) * (β_t + ((i + 1 : ℕ) : ℝ) * c_lo)) := fun i ↦ by
        have ha_pos : 0 < β_t + (i : ℝ) * c_lo := by positivity
        have hb_pos : 0 < β_t + ((i + 1 : ℕ) : ℝ) * c_lo := by positivity
        have hle : (β_t + (i : ℝ) * c_lo) * (β_t + ((i + 1 : ℕ) : ℝ) * c_lo) ≤
            (β_t + ((i + 1 : ℕ) : ℝ) * c_lo) ^ 2 := by
          rw [sq]
          refine mul_le_mul_of_nonneg_right ?_ hb_pos.le
          push_cast; linarith
        exact one_div_le_one_div_of_le (mul_pos ha_pos hb_pos) hle
      have hsum_le : (∑ i ∈ Finset.range (n + 1), 1 / (β_t + ((i + 1 : ℕ) : ℝ) * c_lo) ^ 2) ≤
          1 / (c_lo * β_t) := by
        calc (∑ i ∈ Finset.range (n + 1), 1 / (β_t + ((i + 1 : ℕ) : ℝ) * c_lo) ^ 2)
            ≤ ∑ i ∈ Finset.range (n + 1),
                1 / ((β_t + (i : ℝ) * c_lo) * (β_t + ((i + 1 : ℕ) : ℝ) * c_lo)) :=
              Finset.sum_le_sum fun i _ ↦ hdom i
          _ = (1 / c_lo) * (1 / β_t - 1 / (β_t + ((n + 1 : ℕ) : ℝ) * c_lo)) := htel (n + 1)
          _ ≤ (1 / c_lo) * (1 / β_t) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hpos_end : 0 ≤ 1 / (β_t + ((n + 1 : ℕ) : ℝ) * c_lo) := by positivity
              linarith
          _ = 1 / (c_lo * β_t) := by field_simp [hc_lo.ne', hβ_pos.ne']
      linarith

private lemma sum_exp_arith_prog_le_sscp {β_t c_lo α_0 : ℝ}
    (hc_lo : 0 < c_lo) (hα : 0 < α_0) (m : ℕ) :
    (∑ j ∈ Finset.range m, Real.exp (-α_0 * (β_t + (j : ℝ) * c_lo))) ≤
      Real.exp (-α_0 * β_t) / (1 - Real.exp (-(α_0 * c_lo))) := by
  let r : ℝ := Real.exp (-(α_0 * c_lo))
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hrew : ∀ j : ℕ,
      Real.exp (-α_0 * (β_t + (j : ℝ) * c_lo)) = Real.exp (-α_0 * β_t) * r ^ j := fun j ↦ by
    dsimp [r]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  simp_rw [hrew, ← Finset.mul_sum]
  have hgeom : (∑ j ∈ Finset.range m, r ^ j) ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr_lt1.ne]
    have hgs : (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
      have hrm1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt1.ne
      field_simp [hrm1, h1r_pos.ne']
      ring
    rw [hgs]
    have hrm_nn : 0 ≤ r ^ m := pow_nonneg hr_nn m
    exact div_le_div_of_nonneg_right (by linarith) h1r_pos.le
  calc Real.exp (-α_0 * β_t) * (∑ j ∈ Finset.range m, r ^ j)
      ≤ Real.exp (-α_0 * β_t) * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
    _ = Real.exp (-α_0 * β_t) / (1 - r) := by ring

/-- **`SSCP4a` (`backward_crossing_invSq_and_exp_sum_le`):**
    Along **any** finite sequence `β_seq : ℕ → ℝ` of length `m` that stays strictly above
    `β_target > 0` (`∀ k < m, β_target < β_seq k`) and steps downward by at least `c_lo > 0`
    (`∀ k, k + 1 < m → c_lo ≤ β_seq k - β_seq (k + 1)`), regardless of `c_hi / c_lo` or `m`:
    1. Backward spacing floor: `∀ k < m, β_target + ((m - 1 - k : ℕ) : ℝ) * c_lo < β_seq k`;
    2. Uniform `β_bare`-independent bound for `O(1 / β^2)` + `O(exp(-α_0 * β))` step errors:
       whenever `δ_fn β ≤ A_2 / β ^ 2 + A_0 * exp(-α_0 * β)` for all `β > β_target`,
       `∑ k ∈ Finset.range m, δ_fn (β_seq k) ≤ A_2 * (1 / β_target ^ 2 + 1 / (c_lo * β_target)) +
       A_0 * Real.exp (-α_0 * β_target) / (1 - Real.exp (-(α_0 * c_lo)))`. -/
theorem backward_crossing_invSq_and_exp_sum_le
    {β_target c_lo α_0 A_2 A_0 : ℝ}
    (hβ_pos : 0 < β_target) (hc_lo : 0 < c_lo) (hα : 0 < α_0)
    (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0)
    (m : ℕ) (β_seq : ℕ → ℝ)
    (hhot_k : ∀ k : ℕ, k < m → β_target < β_seq k)
    (hdec_k : ∀ k : ℕ, k + 1 < m → c_lo ≤ β_seq k - β_seq (k + 1))
    (δ_fn : ℝ → ℝ)
    (hδ_bd : ∀ β : ℝ, β_target < β →
      δ_fn β ≤ A_2 / β ^ 2 + A_0 * Real.exp (-α_0 * β)) :
    (∀ k : ℕ, k < m → β_target + ((m - 1 - k : ℕ) : ℝ) * c_lo < β_seq k) ∧
    (∑ k ∈ Finset.range m, δ_fn (β_seq k)) ≤
      A_2 * (1 / β_target ^ 2 + 1 / (c_lo * β_target)) +
        A_0 * Real.exp (-α_0 * β_target) / (1 - Real.exp (-(α_0 * c_lo))) := by
  have hback : ∀ j : ℕ, j < m →
      β_target + (j : ℝ) * c_lo < β_seq (m - 1 - j) := by
    intro j
    induction j with
    | zero =>
        intro hj0
        have hm1_lt : m - 1 < m := by omega
        simpa using hhot_k (m - 1) hm1_lt
    | succ j ih =>
        intro hjs
        have hj_lt : j < m := by omega
        have hprev := ih hj_lt
        have hidx_succ : m - 1 - (j + 1) + 1 = m - 1 - j := by omega
        have hstep := hdec_k (m - 1 - (j + 1)) (by omega)
        rw [hidx_succ] at hstep
        push_cast
        linarith
  have hfloor : ∀ k : ℕ, k < m → β_target + ((m - 1 - k : ℕ) : ℝ) * c_lo < β_seq k := by
    intro k hk
    have h1 := hback (m - 1 - k) (by omega)
    have hsub : m - 1 - (m - 1 - k) = k := by omega
    rwa [hsub] at h1
  refine ⟨hfloor, ?_⟩
  have hterm : ∀ k ∈ Finset.range m,
      δ_fn (β_seq k) ≤
        A_2 * (1 / (β_target + ((m - 1 - k : ℕ) : ℝ) * c_lo) ^ 2) +
          A_0 * Real.exp (-α_0 * (β_target + ((m - 1 - k : ℕ) : ℝ) * c_lo)) := by
    intro k hk
    have hlt_m : k < m := Finset.mem_range.mp hk
    have hgt := hfloor k hlt_m
    have hlo_pos : 0 < β_target + ((m - 1 - k : ℕ) : ℝ) * c_lo := by positivity
    have hd1 := hδ_bd (β_seq k) (hhot_k k hlt_m)
    have hinv_le : 1 / (β_seq k) ^ 2 ≤ 1 / (β_target + ((m - 1 - k : ℕ) : ℝ) * c_lo) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hlo_pos)
        (pow_le_pow_left₀ hlo_pos.le hgt.le 2)
    have hexp_le : Real.exp (-α_0 * β_seq k) ≤
        Real.exp (-α_0 * (β_target + ((m - 1 - k : ℕ) : ℝ) * c_lo)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hm2 := mul_le_mul_of_nonneg_left hinv_le hA2
    have hm0 := mul_le_mul_of_nonneg_left hexp_le hA0
    have heq_div : A_2 / (β_seq k) ^ 2 = A_2 * (1 / (β_seq k) ^ 2) := by ring
    linarith
  -- Re-index `k ↦ m - 1 - k` on `Finset.range m` via `Finset.sum_bij`.
  let g_rhs : ℕ → ℝ := fun j ↦
    A_2 * (1 / (β_target + (j : ℝ) * c_lo) ^ 2) +
      A_0 * Real.exp (-α_0 * (β_target + (j : ℝ) * c_lo))
  have hbij : (∑ k ∈ Finset.range m, g_rhs (m - 1 - k)) = ∑ j ∈ Finset.range m, g_rhs j := by
    refine Finset.sum_bij (fun k _ ↦ m - 1 - k)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have h1 := Finset.mem_range.mp hk₁
        have h2 := Finset.mem_range.mp hk₂
        omega)
      (fun j hj ↦ ⟨m - 1 - j,
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ ↦ rfl)
  calc (∑ k ∈ Finset.range m, δ_fn (β_seq k))
      ≤ ∑ k ∈ Finset.range m, g_rhs (m - 1 - k) := Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.range m, g_rhs j := hbij
    _ = A_2 * (∑ j ∈ Finset.range m, 1 / (β_target + (j : ℝ) * c_lo) ^ 2) +
          A_0 * (∑ j ∈ Finset.range m, Real.exp (-α_0 * (β_target + (j : ℝ) * c_lo))) := by
        dsimp [g_rhs]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ A_2 * (1 / β_target ^ 2 + 1 / (c_lo * β_target)) +
          A_0 * (Real.exp (-α_0 * β_target) / (1 - Real.exp (-(α_0 * c_lo)))) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (sum_inv_sq_arith_prog_le_sscp hβ_pos hc_lo m) hA2)
          (mul_le_mul_of_nonneg_left (sum_exp_arith_prog_le_sscp hc_lo hα m) hA0)
    _ = A_2 * (1 / β_target ^ 2 + 1 / (c_lo * β_target)) +
          A_0 * Real.exp (-α_0 * β_target) / (1 - Real.exp (-(α_0 * c_lo))) := by ring

local instance instNeZeroTwoPowMul_sscp4 (j M₀ : ℕ) [NeZero M₀] : NeZero (2 ^ j * M₀) :=
  ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos j)) (NeZero.ne M₀)⟩

private lemma mul_l1_prod_bound_sscp {η δ : ℝ} (hη : 0 ≤ η) (_hδ : 0 ≤ δ) :
    1 + 2 * (η + δ + 2 * η * δ) ≤ Real.exp (2 * δ) * (1 + 2 * η) := by
  have h1 : 1 + 2 * (η + δ + 2 * η * δ) = (1 + 2 * δ) * (1 + 2 * η) := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * δ)]) (by positivity)

private lemma exp_sub_one_le_two_mul_sscp {u : ℝ} (_hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < 1 - u := by linarith
  have hmul : Real.exp u * (1 - u) ≤ 1 := by
    calc Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hdiv : Real.exp u ≤ 1 / (1 - u) := (le_div_iff₀ hpos).mpr hmul
  have hfrac : 1 / (1 - u) - 1 ≤ 2 * u := by
    have heq : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp [hpos.ne']; ring
    rw [heq, div_le_iff₀ hpos]
    nlinarith
  linarith

/-- **`SSCP4b` (`dyadicGradedTower_betaIndexed_firstCrossing_into_exitTube`):**
    Coupling-indexed (`W.β_eff`) First-Crossing theorem (`0` `c_hi / c_lo` index drift!):
    whenever a hot `DyadicGradedTower` (`β_target < W.β_eff`) steps downward with decrement in
    `[c_lo, c_hi]` (`0 < c_lo ≤ c_hi ≤ β_target - β_floor`), wrapping ceiling `η'_w ≤ 1 / 2560`,
    and coupling-dependent `L¹` increment `δ_fn (W.β_eff) ≤ A_2 / W.β_eff ^ 2 + A_0 * exp(-α_0 *
    W.β_eff)` whose `β_target`-anchored sum bound satisfies
    `A_2 * (1 / β_target ^ 2 + 1 / (c_lo * β_target)) +
     A_0 * exp(-α_0 * β_target) / (1 - exp(-(α_0 * c_lo))) ≤ 1 / 20480`,
    evaluating `j = 0` at the stopping step `m ≤ ⌊(β_bare - β_target) / c_lo⌋ + 1` lands in
    `InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect` for **every**
    `β_bare > β_target`! -/
theorem dyadicGradedTower_betaIndexed_firstCrossing_into_exitTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ M₀ : ℕ) [NeZero M₀] (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target β_bare c_lo c_hi α_0 A_2 A_0 : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect) (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hα : 0 < α_0) (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0)
    (hhot : β_target < β_bare)
    (δ_fn : ℝ → ℝ)
    (hδ_nn : ∀ β : ℝ, β_target < β → 0 ≤ δ_fn β)
    (hδ_bd : ∀ β : ℝ, β_target < β →
      δ_fn β ≤ A_2 / β ^ 2 + A_0 * Real.exp (-α_0 * β))
    (htail_le :
      A_2 * (1 / β_target ^ 2 + 1 / (c_lo * β_target)) +
        A_0 * Real.exp (-α_0 * β_target) / (1 - Real.exp (-(α_0 * c_lo))) ≤ 1 / 20480)
    (hstep_tower : ∀ {η_w η_l1 : ℝ},
      η_w ≤ 1 / 2560 →
      (W : DyadicGradedTower G d F r₀ B_Φ β_floor β_bare C_rect η_w η_l1 M₀) →
      W.β_bare = β_bare →
      β_target < W.β_eff →
      ∃ (η'_w : ℝ) (W' : DyadicGradedTower G d F r₀ B_Φ β_floor β_bare C_rect
          η'_w (η_l1 + δ_fn W.β_eff + 2 * η_l1 * δ_fn W.β_eff) M₀),
        η'_w ≤ 1 / 2560 ∧
        W'.β_bare = β_bare ∧
        W'.sharpnesses.length = W.sharpnesses.length + 1 ∧
        c_lo ≤ W.β_eff - W'.β_eff ∧
        W.β_eff - W'.β_eff ≤ c_hi) :
    ∃ (m : ℕ) (T_m : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀),
      m ≤ Nat.floor ((β_bare - β_target) / c_lo) + 1 ∧
      T_m.β_bare = β_bare ∧
      T_m.sharpnesses.length = m ∧
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T_m := by
  have hβt_pos : 0 < β_target := by linarith
  have hβ_nn : 0 ≤ β_bare := by linarith
  have hfl_le_bare : β_floor ≤ β_bare := by linarith
  have hbase_all := fun j : ℕ ↦ (bareWilson_and_gradedBudget_to_exitTube G F r₀ hr₀).1
    (2 ^ j * M₀) hBΦ hC_rect hβ_nn hfl_le_bare le_rfl
  let W₀ : DyadicGradedTower G d F r₀ B_Φ β_floor β_bare C_rect 0 0 M₀ :=
    { β_bare := β_bare
      β_eff := β_bare
      c_rect := 0
      Φ_loc := fun _ ↦ 0
      sharpnesses := []
      level := fun j ↦ (hbase_all j).choose
      hbare_eq := fun j ↦ (hbase_all j).choose_spec.2.1
      hsharp_eq := fun j ↦ (hbase_all j).choose_spec.2.2.1
      heff_eq := fun j ↦ (hbase_all j).choose_spec.2.2.2.1
      hrect_eq := fun j ↦ (hbase_all j).choose_spec.2.2.2.2.1
      hΦ_eq := fun j ↦ (hbase_all j).choose_spec.2.2.2.2.2.1
      htube := fun j ↦ (hbase_all j).choose_spec.2.2.2.2.2.2 }
  -- Track the visited coupling history `β_seq : ℕ → ℝ` alongside `W`.
  let P : ℕ → ℝ → Prop := fun k β ↦
    ∃ (β_seq : ℕ → ℝ) (η_w η_l1 : ℝ)
      (W : DyadicGradedTower G d F r₀ B_Φ β_floor β_bare C_rect η_w η_l1 M₀),
      (∀ s < k, β_target < β_seq s) ∧
      (∀ s, s + 1 < k → c_lo ≤ β_seq s - β_seq (s + 1)) ∧
      (0 < k → c_lo ≤ β_seq (k - 1) - β) ∧
      η_w ≤ 1 / 2560 ∧
      1 + 2 * η_l1 ≤ Real.exp (2 * ∑ s ∈ Finset.range k, δ_fn (β_seq s)) ∧
      W.β_bare = β_bare ∧
      W.sharpnesses.length = k ∧
      W.β_eff = β
  have hP0 : P 0 β_bare :=
    ⟨fun _ ↦ β_bare, 0, 0, W₀,
      fun _ hs ↦ absurd hs (Nat.not_lt_zero _),
      fun _ hs ↦ absurd hs (Nat.not_lt_zero _),
      fun hs ↦ absurd hs (lt_irrefl 0),
      by norm_num, by simp, rfl, rfl, rfl⟩
  have hP_step : ∀ (k : ℕ) (β : ℝ), P k β → β_target < β →
      ∃ β' : ℝ, P (k + 1) β' ∧ c_lo ≤ β - β' ∧ β - β' ≤ c_hi := by
    rintro k β ⟨β_seq, η_w, η_l1, W, hhot_s, hdec_s, hlast_s, hηw_le, hηl1_exp, hWb, hWlen, rfl⟩
      hgt
    obtain ⟨η'_w, W', hη'w_le, hW'b, hW'len, hlo, hhi⟩ := hstep_tower hηw_le W hWb hgt
    let β_seq' : ℕ → ℝ := fun s ↦ if s = k then W.β_eff else β_seq s
    have hsum_old : (∑ s ∈ Finset.range k, δ_fn (β_seq' s)) =
        ∑ s ∈ Finset.range k, δ_fn (β_seq s) :=
      Finset.sum_congr rfl fun s hs ↦ by
        have hne : s ≠ k := (Finset.mem_range.mp hs).ne
        simp [β_seq', hne]
    have hη_nn : 0 ≤ η_l1 := (W.htube 0).hηl1_nn
    have hnew_exp :
        1 + 2 * (η_l1 + δ_fn W.β_eff + 2 * η_l1 * δ_fn W.β_eff) ≤
          Real.exp (2 * ∑ s ∈ Finset.range (k + 1), δ_fn (β_seq' s)) := by
      calc 1 + 2 * (η_l1 + δ_fn W.β_eff + 2 * η_l1 * δ_fn W.β_eff)
          ≤ Real.exp (2 * δ_fn W.β_eff) * (1 + 2 * η_l1) :=
            mul_l1_prod_bound_sscp hη_nn (hδ_nn W.β_eff hgt)
        _ ≤ Real.exp (2 * δ_fn W.β_eff) *
              Real.exp (2 * ∑ s ∈ Finset.range k, δ_fn (β_seq s)) :=
            mul_le_mul_of_nonneg_left hηl1_exp (Real.exp_pos _).le
        _ = Real.exp (2 * ∑ s ∈ Finset.range (k + 1), δ_fn (β_seq' s)) := by
            rw [← Real.exp_add, Finset.sum_range_succ, hsum_old]
            simp only [β_seq', ↓reduceIte]
            congr 1; ring
    refine ⟨W'.β_eff, ⟨β_seq', η'_w, η_l1 + δ_fn W.β_eff + 2 * η_l1 * δ_fn W.β_eff, W',
      fun s hs ↦ ?_, fun s hs ↦ ?_, fun _ ↦ ?_, hη'w_le, hnew_exp, hW'b,
      by rw [hW'len, hWlen], rfl⟩, hlo, hhi⟩
    · by_cases hsk : s = k
      · subst hsk; simp [β_seq', hgt]
      · simp [β_seq', hsk, hhot_s s (by omega)]
    · by_cases hsk1 : s + 1 = k
      · have hsk_ne : s ≠ k := by omega
        have hk_pos : 0 < k := by omega
        have hs_eq : s = k - 1 := by omega
        simp only [β_seq', hsk1, ↓reduceIte, hsk_ne]
        rw [hs_eq]
        exact hlast_s hk_pos
      · have hlt_k : s + 1 < k := by omega
        have hs_ne : s ≠ k := by omega
        simp only [β_seq', hsk1, hs_ne, ↓reduceIte]
        exact hdec_s s hlt_k
    · simp [β_seq', hlo]
  obtain ⟨m, hm_le, β_m,
      ⟨β_seq, η_w, η_l1, W_m, hhot_s, hdec_s, _, hηw_le, hηl1_exp, hWmb, hWmlen, hWmeff⟩,
      hge_fl, hle_t⟩ :=
    (first_crossing_from_top_into_window P hc_lo hcle hwin hhot hP0 hP_step).1
  have hsum_m_le : (∑ s ∈ Finset.range m, δ_fn (β_seq s)) ≤ 1 / 20480 :=
    (backward_crossing_invSq_and_exp_sum_le hβt_pos hc_lo hα hA2 hA0 m β_seq hhot_s hdec_s
      δ_fn hδ_bd).2.trans htail_le
  have hsum_m_nn : 0 ≤ ∑ s ∈ Finset.range m, δ_fn (β_seq s) :=
    Finset.sum_nonneg fun s hs ↦ hδ_nn (β_seq s) (hhot_s s (Finset.mem_range.mp hs))
  have hηl1_le : η_l1 ≤ 1 / 5120 := by
    have h1 : Real.exp (2 * ∑ s ∈ Finset.range m, δ_fn (β_seq s)) - 1 ≤
        2 * (2 * ∑ s ∈ Finset.range m, δ_fn (β_seq s)) :=
      exp_sub_one_le_two_mul_sscp (by positivity) (by linarith)
    linarith [hηl1_exp, h1, hsum_m_le]
  let T₀ : GeneralRangeCoupledExitTheory G d F r₀ B_Φ (2 ^ 0 * M₀) := W_m.level 0
  have hT₀_gr : GradedBudgetExitTube G F r₀ B_Φ β_floor β_target C_rect η_w η_l1 T₀ :=
    { hr₀ := (W_m.htube 0).hr₀
      hBΦ_nn := (W_m.htube 0).hBΦ_nn
      hηw_nn := (W_m.htube 0).hηw_nn
      hηl1_nn := (W_m.htube 0).hηl1_nn
      hβ_lo := (W_m.heff_eq 0).symm ▸ (hWmeff ▸ hge_fl)
      hβ_hi := (W_m.heff_eq 0).symm ▸ (hWmeff ▸ hle_t)
      hrect_bd := (W_m.htube 0).hrect_bd
      hΦ_bd := (W_m.htube 0).hΦ_bd
      hRw_h_bd := (W_m.htube 0).hRw_h_bd
      hRw_f_bd := (W_m.htube 0).hRw_f_bd
      hElf_h_l1 := (W_m.htube 0).hElf_h_l1
      hElf_f_l1 := (W_m.htube 0).hElf_f_l1 }
  have hT₀_exit : InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T₀ :=
    (bareWilson_and_gradedBudget_to_exitTube G F r₀ hr₀).2 (2 ^ 0 * M₀) T₀ hT₀_gr hηw_le hηl1_le
  have hpow0 : 2 ^ 0 * M₀ = M₀ := one_mul M₀
  have hcast_witness : ∀ {L : ℕ} [NeZero L] (hL : L = M₀)
      (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ L),
      T.β_bare = β_bare →
      T.sharpnesses.length = m →
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T →
      ∃ T_m : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
        T_m.β_bare = β_bare ∧
        T_m.sharpnesses.length = m ∧
        InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T_m := by
    intro L _ hL T hb hlen hex
    subst hL
    exact ⟨T, hb, hlen, hex⟩
  obtain ⟨T_m, hTmb, hTmlen, hTm_exit⟩ := hcast_witness hpow0 T₀
    ((W_m.hbare_eq 0).trans hWmb)
    (by rw [W_m.hsharp_eq 0, hWmlen])
    hT₀_exit
  exact ⟨m, T_m, hm_le, hTmb, hTmlen, hTm_exit⟩

/-- **`SSCP4c` (`faithful_betaIndexed_gradedTower_unboundedCold`):**
    Full `[SimplyConnectedSpace G_sc]` + `F_sc : FaithfulGaugeCarrier G_sc d_sc` (`Spin(4k)` Dirac
    included, contrasted with `¬ SimplyConnectedSpace (SONGroup 3)`) Layer-1 synthesis welding
    `SSCP4b` (`dyadicGradedTower_betaIndexed_firstCrossing_into_exitTube`) + `EPFC4a` +
    `CubicColdBoxEquivalence4D` (`0` `c_hi / c_lo` drift penalty, `0` fixed-cap `m`-step
    bottleneck, `0` schedule, `0` IVT continuity hypothesis). -/
theorem faithful_betaIndexed_gradedTower_unboundedCold
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target c_lo c_hi α_0 A_2 A_0 γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect) (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hα : 0 < α_0) (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0) (hγ₀ : 0 < γ₀)
    (δ_fn : ℝ → ℝ)
    (hδ_nn : ∀ β : ℝ, β_target < β → 0 ≤ δ_fn β)
    (hδ_bd : ∀ β : ℝ, β_target < β →
      δ_fn β ≤ A_2 / β ^ 2 + A_0 * Real.exp (-α_0 * β))
    (htail_le :
      A_2 * (1 / β_target ^ 2 + 1 / (c_lo * β_target)) +
        A_0 * Real.exp (-α_0 * β_target) / (1 - Real.exp (-(α_0 * c_lo))) ≤ 1 / 20480)
    (hstep_hot : ∀ (M₀ : ℕ) [NeZero M₀], 3 * r₀ + 1 ≤ M₀ →
      ∀ {β_bare η_w η_l1 : ℝ}, β_target < β_bare → η_w ≤ 1 / 2560 →
      ∀ (W : DyadicGradedTower G_sc d_sc F_sc r₀ B_Φ β_floor β_bare C_rect η_w η_l1 M₀),
        W.β_bare = β_bare →
        β_target < W.β_eff →
        ∃ (η'_w : ℝ) (W' : DyadicGradedTower G_sc d_sc F_sc r₀ B_Φ β_floor β_bare C_rect
            η'_w (η_l1 + δ_fn W.β_eff + 2 * η_l1 * δ_fn W.β_eff) M₀),
          η'_w ≤ 1 / 2560 ∧
          W'.β_bare = β_bare ∧
          W'.sharpnesses.length = W.sharpnesses.length + 1 ∧
          c_lo ≤ W.β_eff - W'.β_eff ∧
          W.β_eff - W'.β_eff ≤ c_hi)
    (hwin_poinc : ∀ (M₀ : ℕ) [NeZero M₀], 8 * r₀ ≤ M₀ →
      ∀ {β_eff c_rect : ℝ}, β_floor ≤ β_eff → β_eff ≤ β_target → |c_rect| ≤ C_rect →
      ∀ {Φ : (PatchLinkIdx r₀ → G_sc) → ℝ},
        Continuous Φ → IsPatchGaugeInvariant Φ → (∀ p, |Φ p| ≤ B_Φ) →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f)) :
    (∀ γ : Path (1 : G_sc) 1, Path.Homotopic γ (Path.refl 1)) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    (∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 ∧
        cubicDefect G_sc F_sc.rep β_bare (8 * N) ≤ 1 / 120) ∧
    UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G_sc F_sc.rep) := by
  have hsc_loop : ∀ γ : Path (1 : G_sc) 1, Path.Homotopic γ (Path.refl 1) :=
    fun γ ↦ SimplyConnectedSpace.paths_homotopic γ (Path.refl 1)
  have hnot_so3 : ¬ SimplyConnectedSpace (SONGroup 3) :=
    so3_not_simplyConnectedSpace_and_guard_refusal.1
  have htarget_nn : 0 ≤ β_target := by linarith
  obtain ⟨M_min, h8r_min, h3r_min, hscale_min⟩ :=
    exists_exitSide_for_generalRange_heatBath_gap d_sc r₀ hr₀ hBΦ htarget_nn hC_rect hγ₀
  have hcold_above : ∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 ∧
        cubicDefect G_sc F_sc.rep β_bare (8 * N) ≤ 1 / 120 := by
    intro β_bare hhot N_min
    let M₀ : ℕ := max M_min (N_min + 1)
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (Nat.succ_pos N_min) (le_max_right _ _)
    have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
    have hM_ge_min : M_min ≤ M₀ := le_max_left _ _
    have h3r_M₀ : 3 * r₀ + 1 ≤ M₀ := h3r_min.trans hM_ge_min
    have h8r_M₀ : 8 * r₀ ≤ M₀ := h8r_min.trans hM_ge_min
    obtain ⟨m, T_m, _, hTmb, hTmlen, hTm_exit⟩ :=
      dyadicGradedTower_betaIndexed_firstCrossing_into_exitTube G_sc F_sc r₀ M₀ hr₀
        hBΦ hC_rect hfloor_nn hc_lo hcle hwin hα hA2 hA0 hhot δ_fn hδ_nn hδ_bd htail_le
        (fun hηw W hWb hWgt ↦ hstep_hot M₀ h3r_M₀ hhot hηw W hWb hWgt)
    have hβeff_abs : |T_m.β_eff| ≤ β_target :=
      abs_le.mpr ⟨by linarith [hTm_exit.hβ_lo], hTm_exit.hβ_hi⟩
    obtain ⟨hlen_m, hgap_m⟩ := hscale_min hM_ge_min hβeff_abs hTm_exit.hrect_bd
    obtain ⟨hpoinc_h, hpoinc_f⟩ := hwin_poinc M₀ h8r_M₀ hTm_exit.hβ_lo hTm_exit.hβ_hi
      hTm_exit.hrect_bd T_m.hΦ_cont T_m.hΦ_gi hTm_exit.hΦ_bd
    have htd_cold := generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
      G_sc F_sc r₀ M₀ T_m hTm_exit hγ₀.le hlen_m hgap_m hpoinc_h hpoinc_f
    let N : ℕ := 2 ^ m * M₀
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 zero_lt_two
    have hN_ge_M₀ : M₀ ≤ N := by
      dsimp [N]
      calc M₀ = 1 * M₀ := (one_mul M₀).symm
        _ ≤ 2 ^ m * M₀ := Nat.mul_le_mul_right M₀ h2m_pos
    have hN_ge : N_min ≤ N :=
      (Nat.le_succ N_min).trans ((le_max_right M_min (N_min + 1)).trans hN_ge_M₀)
    have hN_pos : 0 < N := lt_of_lt_of_le hM₀_pos hN_ge_M₀
    have hβ_nn : 0 ≤ β_bare := by linarith
    have : NeZero (2 ^ T_m.sharpnesses.length * M₀) :=
      ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) (NeZero.ne M₀)⟩
    have htd_eq : GradedBridgeReduction4D.theoryDefect G_sc T_m.sideTheory M₀ =
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N := by
      rw [T_m.hpush,
        GradedBridgeReduction4D.theoryDefect_blockAlong G_sc F_sc.continuous_wilsonPlaq
          T_m.sharpnesses _ M₀,
        GradedBridgeReduction4D.theoryDefect_wilsonTheory G_sc F_sc.continuous_wilsonPlaq
          T_m.hβ_bare (2 ^ T_m.sharpnesses.length * M₀),
        hTmb, hTmlen]
    have hbridge : swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 := htd_eq ▸ htd_cold
    have hcub := (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G_sc F_sc.rep
      hβ_nn hN_pos hbridge).1
    exact ⟨N, hN_ge, hN_pos, hbridge, hcub⟩
  have hunb_swap : UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    intro β_min
    let β_bare : ℝ := max β_min (β_target + 1)
    have hhot : β_target < β_bare := lt_of_lt_of_le (lt_add_one β_target) (le_max_right _ _)
    obtain ⟨N, _, hN_pos, hsw, _⟩ := hcold_above hhot 1
    exact ⟨β_bare, le_max_left _ _, N, hN_pos, hsw⟩
  have hunb_cub : UnboundedCold (cubicDefect G_sc F_sc.rep) :=
    (unboundedCold_cubicDefect_iff_swapDefect4D G_sc F_sc.rep).mpr hunb_swap
  exact ⟨hsc_loop, hnot_so3, hcold_above, hunb_swap, hunb_cub⟩

end SSCP4

end

end Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D
