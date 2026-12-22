/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DecayOfTheKernelOfTheDeterminantSplitForABandedCoercivePair4D
import Aperanton.CovariantGradientOfTheCoarseCurvatureFromThePlaquetteDeficitsAndTheBlockIntegralBounds4D
import Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D

/-!
# The block Hessian taken apart: its range in the coarse cells, the upper bound of its form,
# and its determinant split with no hypothesis on the kernel

`curvedQuadHessMat F hNf U β a` is the Hessian of the block integral at a fine background `U`:
the matrix of `β Σ_p ‖covPlaqCurl‖² + a Σ_ℓ ‖covStapledMeanCurl‖² + (c_R / 12) Σ ‖ξ‖²` in the
coordinates of the non-tree links of the coarse cells. This module reads its entries.

* `blockHessianIndex`: the enumeration of its coordinates by the coarse sites and the fibre
  `CellNonTreeIdx × Fin m` of a cell.
* `curvedQuadHessMat_form_le`: at every background, `β ≥ 0`, `a ≥ 0`,
  `xᵀ H x ≤ (24 β + 800 a + c_R / 12) |x|²`.
* `curvedQuadHessMat_apply_eq_zero_of_far`: at every background, the entry at two coordinates
  whose coarse sites are at distance above one is zero.
* `curvedQuadHessMat_twoBg_polymer_split`: for two backgrounds within `ε` on every link, the
  second with a Hessian coercive at `c₀`, the statements of
  `posDef_logDet_polymer_split_of_range` hold with `R = 1`, `η = 3 η₀`,
  `c_hi = 24 β + 800 a + c_R / 12`: the determinant of the block Hessian is the reference
  determinant times the exponentials of the first two traces, of a sum over sets of coarse
  sites and of a remainder, with the decay of the kernel proved and the bounds free of the
  volume.

The steps. A plaquette reads the fluctuation at its four links, whose sites lie in cells at
distance at most one; a stapled path of a coarse link reads the fluctuation at ten links of the
two cells of that coarse link. The unitary matrices of the carrier leave the Frobenius norm.
-/

set_option autoImplicit false

namespace Aperanton.BlockHessianRange

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix.Norms.Frobenius BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.SmoothQuarterAngleBackgroundAndSaddleRelaxation4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CovariantQuarterSaddleActionAndNonlinearRelaxation4D
open Aperanton.CurvedQuarterSaddleFluctuationExpansion4D
open Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.CurvedGaussianDetEvaluationAndOddTaylorFlow4D
open Aperanton.UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D
open Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D
open Aperanton.BlockIntegralRankMTailAndLinearTransport4D
open Aperanton.CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.DeterminantSplit Aperanton.DeterminantSplitDecay

noncomputable section

/-! ## The coordinates -/

private noncomputable def coordIdxEquiv_rbh (I : Type*) [Fintype I] (m : ℕ) :
    I × Fin m ≃ Fin (Fintype.card I * m) :=
  ((Fintype.equivFin I).prodCongr (Equiv.refl (Fin m))).trans finProdFinEquiv

private noncomputable def coordToFluct_rbh (I : Type*) [Fintype I] (m : ℕ)
    (x : Fin (Fintype.card I * m) → ℝ) : I → EuclideanSpace ℝ (Fin m) :=
  fun i ↦ WithLp.toLp 2 (fun c ↦ x (coordIdxEquiv_rbh I m (i, c)))

private noncomputable def basisFluct_rbh (I : Type*) [Fintype I] (m : ℕ)
    (k : Fin (Fintype.card I * m)) : I → EuclideanSpace ℝ (Fin m) :=
  coordToFluct_rbh I m (Pi.single k (1 : ℝ))

private lemma basisFluct_rbh_eq_zero {I : Type*} [Fintype I] (m : ℕ)
    (k : Fin (Fintype.card I * m)) (i : I)
    (hi : i ≠ ((coordIdxEquiv_rbh I m).symm k).1) : basisFluct_rbh I m k i = 0 := by
  apply PiLp.ext
  intro c
  have hne : coordIdxEquiv_rbh I m (i, c) ≠ k := fun h ↦
    hi (by rw [← h, Equiv.symm_apply_apply])
  rw [PiLp.zero_apply]
  change (Pi.single k (1 : ℝ) : Fin (Fintype.card I * m) → ℝ)
    (coordIdxEquiv_rbh I m (i, c)) = 0
  exact Pi.single_eq_of_ne hne 1

/-- **The enumeration of the coordinates of the block Hessian.** The coordinates are the pairs of
    a coarse site and an element of the fibre `CellNonTreeIdx × Fin m` of a cell. -/
def blockHessianIndex (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (m : ℕ) :
    Site4D Nc × (CellNonTreeIdx × Fin m) ≃
      Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) * m) :=
  (Equiv.prodAssoc (Site4D Nc) CellNonTreeIdx (Fin m)).symm.trans
    (coordIdxEquiv_rbh (Site4D Nc × CellNonTreeIdx) m)

private noncomputable def cellOf_rbh (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (m : ℕ)
    (k : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) * m)) : Site4D Nc :=
  ((coordIdxEquiv_rbh (Site4D Nc × CellNonTreeIdx) m).symm k).1.1

/-! ## Transported lists -/

private lemma rep_conjTranspose_eq_inv_rbh {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : (F.rep.ρ g)ᴴ = F.rep.ρ g⁻¹ := by
  calc (F.rep.ρ g)ᴴ = (F.rep.ρ g)ᴴ * (F.rep.ρ g * F.rep.ρ g⁻¹) := by
        rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one, Matrix.mul_one]
    _ = ((F.rep.ρ g)ᴴ * F.rep.ρ g) * F.rep.ρ g⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = F.rep.ρ g⁻¹ := by rw [F.rep.ρ_conjTranspose_mul, Matrix.one_mul]

private lemma frobNorm_adjointConj_rbh {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (Y : F.lieAlg) :
    frobNorm (faithfulAdjointConj F g Y).1 = frobNorm Y.1 := by
  change frobNorm (F.rep.ρ g * Y.1 * (F.rep.ρ g)ᴴ) = _
  rw [rep_conjTranspose_eq_inv_rbh]
  exact Aperanton.CoarseCurvatureFromDeficit.frobNorm_rep_conj F g Y.1

private lemma frobNorm_signedStepsTransportList_sum_le_rbh
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) :
    ∀ (steps : List (G × F.lieAlg × Bool)) (W : G),
      frobNorm (signedStepsTransportList F W steps).sum.1 ≤
        (steps.map fun t ↦ frobNorm t.2.1.1).sum
  | [], _ => by simp [signedStepsTransportList, frobNorm_zero]
  | (g, X, true) :: rest, W => by
      have ih := frobNorm_signedStepsTransportList_sum_le_rbh F rest (W * g)
      simp only [signedStepsTransportList, List.sum_cons, List.map_cons, Submodule.coe_add]
      refine (frobNorm_add_le _ _).trans ?_
      rw [frobNorm_adjointConj_rbh]
      linarith
  | (g, X, false) :: rest, W => by
      have ih := frobNorm_signedStepsTransportList_sum_le_rbh F rest (W * g⁻¹)
      simp only [signedStepsTransportList, List.sum_cons, List.map_cons, Submodule.coe_add]
      refine (frobNorm_add_le _ _).trans ?_
      rw [frobNorm_adjointConj_rbh, Submodule.coe_neg, frobNorm_neg]
      linarith

/-! ## The cells of the fine sites -/

private lemma shiftSite4D_blockSite4D_false_rbh {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) ν =
      blockSite4D (Nf := Nf) x (Function.update ξ ν true) := by
  funext μ
  by_cases h : μ = ν
  · subst h
    simp [shiftSite4D, blockSite4D, dblSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, dblSite4D, fineOffset, h]

private lemma condStepSite_block_rbh {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4) (b : Bool) (hξ : ξ α = false) :
    condStepSite (blockSite4D (Nf := Nf) x ξ) α b =
      blockSite4D (Nf := Nf) x (if b then Function.update ξ α true else ξ) := by
  cases b
  · simp [condStepSite]
  · simp [condStepSite, shiftSite4D_blockSite4D_false_rbh x hξ]

private noncomputable def cellSite_rbh {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : Site4D Nf) : Site4D Nc :=
  ((blockSiteEquiv hNf).symm s).1

private lemma cellSite_blockSite4D_rbh {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (ζ : Fin 4 → Bool) :
    cellSite_rbh hNf (blockSite4D (Nf := Nf) x ζ) = x := by
  have h := (blockSiteEquiv hNf).symm_apply_apply (x, ζ)
  change ((blockSiteEquiv hNf).symm ((blockSiteEquiv hNf) (x, ζ))).1 = x
  rw [h]

private lemma exists_blockSite4D_rbh {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : Site4D Nf) :
    ∃ (z : Site4D Nc) (ζ : Fin 4 → Bool), s = blockSite4D (Nf := Nf) z ζ := by
  obtain ⟨⟨z, ζ⟩, h⟩ := (blockSiteEquiv hNf).surjective s
  exact ⟨z, ζ, h.symm⟩

private def nearSite_rbh {Nc : Fin 4 → ℕ} (c x : Site4D Nc) : Prop :=
  ∀ ρ : Fin 4, x ρ = c ρ ∨ x ρ = c ρ + 1

private lemma nearSite_self_rbh {Nc : Fin 4 → ℕ} (c : Site4D Nc) : nearSite_rbh c c :=
  fun _ ↦ Or.inl rfl

private lemma nearSite_shift_rbh {Nc : Fin 4 → ℕ} (c : Site4D Nc) (μ : Fin 4) :
    nearSite_rbh c (shiftSite4D c μ) := fun ρ ↦ by
  by_cases h : ρ = μ
  · subst h
    right
    simp [shiftSite4D]
  · left
    simp [shiftSite4D, h]

private lemma cellSite_shift_near_rbh {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : Site4D Nf) (ν : Fin 4) :
    nearSite_rbh (cellSite_rbh hNf s) (cellSite_rbh hNf (shiftSite4D s ν)) := by
  obtain ⟨z, ζ, rfl⟩ := exists_blockSite4D_rbh hNf s
  rw [cellSite_blockSite4D_rbh]
  cases hζ : ζ ν
  · rw [shiftSite4D_blockSite4D_false_rbh z hζ, cellSite_blockSite4D_rbh]
    exact nearSite_self_rbh z
  · rw [Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D.shiftSite4D_blockSite4D_true_orp
      hNf z hζ, cellSite_blockSite4D_rbh]
    exact nearSite_shift_rbh z ν

private lemma torusTimeDist_succ_le_one_rbh {n : ℕ} [NeZero n] (a : ZMod n) :
    torusTimeDist n a.val (a + 1).val ≤ 1 := by
  have ha := ZMod.val_lt a
  have h1 : (a + 1).val = (a.val + 1) % n := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  rw [h1]
  unfold torusTimeDist Nat.dist
  rcases Nat.lt_or_ge (a.val + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have h2 : a.val + 1 = n := by omega
    rw [h2, Nat.mod_self]
    omega

private lemma torusTimeDist_self_le_rbh (n a : ℕ) : torusTimeDist n a a ≤ 1 := by
  unfold torusTimeDist
  rw [Nat.dist_self]
  omega

private lemma torusTimeDist_comm_rbh (n a b : ℕ) : torusTimeDist n a b = torusTimeDist n b a := by
  unfold torusTimeDist
  rw [Nat.dist_comm]

private lemma torusPairDist4D_le_one_of_near_rbh {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {c x x' : Site4D Nc} (hx : nearSite_rbh c x) (hx' : nearSite_rbh c x') :
    torusPairDist4D x x' ≤ 1 := by
  unfold torusPairDist4D
  refine Finset.sup_le fun ρ _ ↦ ?_
  change torusTimeDist (Nc ρ) (x ρ).val (x' ρ).val ≤ 1
  rcases hx ρ with h | h <;> rcases hx' ρ with h' | h'
  · rw [h, h']
    exact torusTimeDist_self_le_rbh _ _
  · rw [h, h']
    exact torusTimeDist_succ_le_one_rbh (c ρ)
  · rw [h, h', torusTimeDist_comm_rbh]
    exact torusTimeDist_succ_le_one_rbh (c ρ)
  · rw [h, h']
    exact torusTimeDist_self_le_rbh _ _

/-! ## The plaquettes -/

private lemma covPlaqCurl_frobNorm_sq_le_rbh
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf : Fin 4 → ℕ}
    (U : Link4D Nf → G)
    (X_e : Link4D Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (p : Plaquette4D Nf) :
    frobNorm (covPlaqCurl F U X_e p) ^ 2 ≤
      4 * (‖X_e (p.1, p.2.1.1)‖ ^ 2 + ‖X_e (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
        ‖X_e (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 + ‖X_e (p.1, p.2.1.2)‖ ^ 2) := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  set y := p.1
  set μ := p.2.1.1
  set ν := p.2.1.2
  set u₁ := U (y, μ)
  set u₂ := U (shiftSite4D y μ, ν)
  set u₃ := U (shiftSite4D y ν, μ)
  set u₄ := U (y, ν)
  set A : Link4D Nf → Matrix (Fin d) (Fin d) ℂ := fun e ↦ (chartToLie H hCl (X_e e)).1
  have hA_n : ∀ e, frobNorm (A e) = ‖X_e e‖ := fun e ↦ frobNorm_chartToLie H hCl (X_e e)
  set T₁ := F.rep.ρ u₁ * A (y, μ) * F.rep.ρ u₁⁻¹
  set T₂ := F.rep.ρ (u₁ * u₂) * A (shiftSite4D y μ, ν) * F.rep.ρ (u₁ * u₂)⁻¹
  set T₃ := F.rep.ρ (u₄ * u₃) * A (shiftSite4D y ν, μ) * F.rep.ρ (u₄ * u₃)⁻¹
  set T₄ := F.rep.ρ u₄ * A (y, ν) * F.rep.ρ u₄⁻¹
  have heq : covPlaqCurl F U X_e p = T₁ + T₂ - T₃ - T₄ := by
    unfold covPlaqCurl
    rfl
  rw [heq]
  have ht1 := frobNorm_sub_le (T₁ + T₂ - T₃) T₄
  have ht2 := frobNorm_sub_le (T₁ + T₂) T₃
  have ht3 := frobNorm_add_le T₁ T₂
  have hb1 : frobNorm T₁ = ‖X_e (y, μ)‖ := by
    rw [← hA_n]
    exact Aperanton.CoarseCurvatureFromDeficit.frobNorm_rep_conj F u₁ _
  have hb2 : frobNorm T₂ = ‖X_e (shiftSite4D y μ, ν)‖ := by
    rw [← hA_n]
    exact Aperanton.CoarseCurvatureFromDeficit.frobNorm_rep_conj F (u₁ * u₂) _
  have hb3 : frobNorm T₃ = ‖X_e (shiftSite4D y ν, μ)‖ := by
    rw [← hA_n]
    exact Aperanton.CoarseCurvatureFromDeficit.frobNorm_rep_conj F (u₄ * u₃) _
  have hb4 : frobNorm T₄ = ‖X_e (y, ν)‖ := by
    rw [← hA_n]
    exact Aperanton.CoarseCurvatureFromDeficit.frobNorm_rep_conj F u₄ _
  have hlin : frobNorm (T₁ + T₂ - T₃ - T₄) ≤ ‖X_e (y, μ)‖ + ‖X_e (shiftSite4D y μ, ν)‖ +
      ‖X_e (shiftSite4D y ν, μ)‖ + ‖X_e (y, ν)‖ := by linarith
  have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) hlin 2
  have hcs : ∀ a₁ a₂ a₃ a₄ : ℝ,
      (a₁ + a₂ + a₃ + a₄) ^ 2 ≤ 4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) :=
    fun a₁ a₂ a₃ a₄ ↦ by
      nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄),
        sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - a₄), sq_nonneg (a₃ - a₄)]
  exact hsq.trans (hcs _ _ _ _)

private lemma sum_covPlaqCurl_sq_le_rbh
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (U : Link4D Nf → G)
    (X_e : Link4D Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))) :
    (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U X_e p) ^ 2) ≤
      24 * ∑ e : Link4D Nf, ‖X_e e‖ ^ 2 := by
  have hshift_sum : ∀ (α β' : Fin 4),
      (∑ y : Site4D Nf, ‖X_e (shiftSite4D y α, β')‖ ^ 2) =
        ∑ y : Site4D Nf, ‖X_e (y, β')‖ ^ 2 := fun α β' ↦ by
    let e_sh : Site4D Nf ≃ Site4D Nf :=
      { toFun := fun y ↦ shiftSite4D y α
        invFun := fun y ↦ Function.update y α (y α - 1)
        left_inv := fun y ↦ by funext γ; by_cases h : γ = α <;> simp [shiftSite4D, h]
        right_inv := fun y ↦ by funext γ; by_cases h : γ = α <;> simp [shiftSite4D, h] }
    exact Equiv.sum_comp e_sh (fun y ↦ ‖X_e (y, β')‖ ^ 2)
  have hsum_all : (∑ p : Plaquette4D Nf,
      (‖X_e (p.1, p.2.1.1)‖ ^ 2 + ‖X_e (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
       ‖X_e (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 + ‖X_e (p.1, p.2.1.2)‖ ^ 2)) =
      6 * ∑ e : Link4D Nf, ‖X_e e‖ ^ 2 := by
    let Sdir : Fin 4 → ℝ := fun α ↦ ∑ y : Site4D Nf, ‖X_e (y, α)‖ ^ 2
    have hLHS : (∑ p : Plaquette4D Nf,
        (‖X_e (p.1, p.2.1.1)‖ ^ 2 + ‖X_e (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
         ‖X_e (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 + ‖X_e (p.1, p.2.1.2)‖ ^ 2)) =
        ∑ pl : { q : Fin 4 × Fin 4 // q.1 < q.2 }, (2 * Sdir pl.1.1 + 2 * Sdir pl.1.2) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun pl _ ↦ ?_
      simp only [Finset.sum_add_distrib, hshift_sum]
      dsimp only [Sdir]
      ring
    have hdir_sum : (∑ e : Link4D Nf, ‖X_e e‖ ^ 2) = ∑ α : Fin 4, Sdir α := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hLHS, hdir_sum]
    have hplanes : (∑ pl : { q : Fin 4 × Fin 4 // q.1 < q.2 },
        (2 * Sdir pl.1.1 + 2 * Sdir pl.1.2)) =
        6 * (Sdir 0 + Sdir 1 + Sdir 2 + Sdir 3) := by
      have huniv : (Finset.univ : Finset { q : Fin 4 × Fin 4 // q.1 < q.2 }) =
          { ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
            ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩ } := by decide
      rw [huniv]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        Prod.mk.injEq, Fin.reduceEq, and_self, or_self, not_false_eq_true, Finset.sum_singleton,
        and_false, false_and]
      ring
    rw [hplanes, Fin.sum_univ_four]
  calc (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U X_e p) ^ 2)
      ≤ ∑ p : Plaquette4D Nf, 4 *
          (‖X_e (p.1, p.2.1.1)‖ ^ 2 + ‖X_e (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
           ‖X_e (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 + ‖X_e (p.1, p.2.1.2)‖ ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ covPlaqCurl_frobNorm_sq_le_rbh F U X_e p
    _ = 4 * (6 * ∑ e : Link4D Nf, ‖X_e e‖ ^ 2) := by
        rw [← Finset.mul_sum, hsum_all]
    _ = 24 * ∑ e : Link4D Nf, ‖X_e e‖ ^ 2 := by ring

/-! ## The stapled paths -/

private noncomputable def cellSq_rbh {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ}
    (X_l : Link4D Nf → F.lieAlg) (z : Site4D Nc) : ℝ :=
  ∑ ζ : Fin 4 → Bool, ∑ α : Fin 4, frobNorm (X_l (blockSite4D (Nf := Nf) z ζ, α)).1 ^ 2

private lemma cellSq_nonneg_rbh {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ}
    (X_l : Link4D Nf → F.lieAlg) (z : Site4D Nc) : 0 ≤ cellSq_rbh F X_l z :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma covStapledMeanCurl_frobNorm_le_rbh
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (U : Link4D Nf → G) (X_l : Link4D Nf → F.lieAlg) (ℓ : Link4D Nc) :
    frobNorm (covStapledMeanCurl F U X_l ℓ).1 ≤
      6 * Real.sqrt (cellSq_rbh F X_l ℓ.1) +
        4 * Real.sqrt (cellSq_rbh F X_l (shiftSite4D ℓ.1 ℓ.2)) := by
  have hcell_le : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4),
      frobNorm (X_l (blockSite4D (Nf := Nf) z ζ, α)).1 ≤ Real.sqrt (cellSq_rbh F X_l z) :=
    fun z ζ α ↦ by
      have h1 : frobNorm (X_l (blockSite4D (Nf := Nf) z ζ, α)).1 ^ 2 ≤
          ∑ α' : Fin 4, frobNorm (X_l (blockSite4D (Nf := Nf) z ζ, α')).1 ^ 2 :=
        Finset.single_le_sum
          (f := fun α' : Fin 4 ↦ frobNorm (X_l (blockSite4D (Nf := Nf) z ζ, α')).1 ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)
      have h2 : (∑ α' : Fin 4, frobNorm (X_l (blockSite4D (Nf := Nf) z ζ, α')).1 ^ 2) ≤
          cellSq_rbh F X_l z :=
        Finset.single_le_sum
          (f := fun ζ' : Fin 4 → Bool ↦
            ∑ α' : Fin 4, frobNorm (X_l (blockSite4D (Nf := Nf) z ζ', α')).1 ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ζ)
      exact Real.le_sqrt_of_sq_le (h1.trans h2)
  have hpath_le : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      η ∈ faceOffsets4D ℓ.2 →
      frobNorm (covStapledPathCurl F U X_l ℓ η σ).1 ≤
        6 * Real.sqrt (cellSq_rbh F X_l ℓ.1) +
          4 * Real.sqrt (cellSq_rbh F X_l (shiftSite4D ℓ.1 ℓ.2)) := by
    intro η σ hη
    have hbd := frobNorm_signedStepsTransportList_sum_le_rbh F
      (stapledPathSteps F U X_l ℓ η σ) 1
    change frobNorm (covStapledPathCurl F U X_l ℓ η σ).1 ≤ _ at hbd
    have hfwd4 : ∀ (z : Site4D Nc),
        let s0 := dblSite4D (Nf := Nf) z
        let s1 := condStepSite s0 (σ 0) (η (σ 0))
        let s2 := condStepSite s1 (σ 1) (η (σ 1))
        let s3 := condStepSite s2 (σ 2) (η (σ 2))
        (∃ ζ0, s0 = blockSite4D (Nf := Nf) z ζ0) ∧
        (∃ ζ1, s1 = blockSite4D (Nf := Nf) z ζ1) ∧
        (∃ ζ2, s2 = blockSite4D (Nf := Nf) z ζ2) ∧
        (∃ ζ3, s3 = blockSite4D (Nf := Nf) z ζ3) := fun z ↦ by
      have h0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) := by
        funext γ
        simp [blockSite4D]
      have hσ01 : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      have hσ02 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      have hσ12 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      let ζ1 : Fin 4 → Bool :=
        if η (σ 0) then Function.update (fun _ ↦ false) (σ 0) true else fun _ ↦ false
      have h1 : condStepSite (dblSite4D (Nf := Nf) z) (σ 0) (η (σ 0)) =
          blockSite4D (Nf := Nf) z ζ1 := by
        rw [h0]
        exact condStepSite_block_rbh z _ (σ 0) (η (σ 0)) rfl
      have hζ1_1 : ζ1 (σ 1) = false := by
        dsimp only [ζ1]
        split_ifs <;> simp [hσ01]
      let ζ2 : Fin 4 → Bool := if η (σ 1) then Function.update ζ1 (σ 1) true else ζ1
      have h2 : condStepSite (condStepSite (dblSite4D (Nf := Nf) z) (σ 0) (η (σ 0)))
          (σ 1) (η (σ 1)) = blockSite4D (Nf := Nf) z ζ2 := by
        rw [h1]
        exact condStepSite_block_rbh z ζ1 (σ 1) (η (σ 1)) hζ1_1
      have hζ2_2 : ζ2 (σ 2) = false := by
        dsimp only [ζ2, ζ1]
        split_ifs <;> simp [hσ02, hσ12]
      let ζ3 : Fin 4 → Bool := if η (σ 2) then Function.update ζ2 (σ 2) true else ζ2
      have h3 : condStepSite (condStepSite (condStepSite (dblSite4D (Nf := Nf) z) (σ 0)
          (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2)) = blockSite4D (Nf := Nf) z ζ3 := by
        rw [h2]
        exact condStepSite_block_rbh z ζ2 (σ 2) (η (σ 2)) hζ2_2
      exact ⟨⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩
    obtain ⟨⟨ζy0, hy0⟩, ⟨ζy1, hy1⟩, ⟨ζy2, hy2⟩, ⟨ζy3, hy3⟩⟩ := hfwd4 ℓ.1
    obtain ⟨⟨ζz0, hz0⟩, ⟨ζz1, hz1⟩, ⟨ζz2, hz2⟩, ⟨ζz3, hz3⟩⟩ := hfwd4 (shiftSite4D ℓ.1 ℓ.2)
    have hη_false : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
    have hb1 : shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 =
        blockSite4D (Nf := Nf) ℓ.1 (Function.update η ℓ.2 true) :=
      shiftSite4D_blockSite4D_false_rbh ℓ.1 hη_false
    have hcond_le : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4) (b : Bool),
        frobNorm ((if b then (U (blockSite4D (Nf := Nf) z ζ, α),
          X_l (blockSite4D (Nf := Nf) z ζ, α), true) else (1, 0, true)).2.1).1 ≤
          Real.sqrt (cellSq_rbh F X_l z) := fun z ζ α b ↦ by
      cases b
      · simp [frobNorm_zero, Real.sqrt_nonneg]
      · simpa using hcell_le z ζ α
    have hcond_b_le : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4) (b : Bool),
        frobNorm ((if b then (U (blockSite4D (Nf := Nf) z ζ, α),
          X_l (blockSite4D (Nf := Nf) z ζ, α), false) else (1, 0, false)).2.1).1 ≤
          Real.sqrt (cellSq_rbh F X_l z) := fun z ζ α b ↦ by
      cases b
      · simp [frobNorm_zero, Real.sqrt_nonneg]
      · simpa using hcell_le z ζ α
    have hsum10 : ((stapledPathSteps F U X_l ℓ η σ).map fun t ↦ frobNorm t.2.1.1).sum ≤
        6 * Real.sqrt (cellSq_rbh F X_l ℓ.1) +
          4 * Real.sqrt (cellSq_rbh F X_l (shiftSite4D ℓ.1 ℓ.2)) := by
      unfold stapledPathSteps
      dsimp only
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h0 := hcond_le ℓ.1 ζy0 (σ 0) (η (σ 0))
      rw [← hy0] at h0
      have h1 := hcond_le ℓ.1 ζy1 (σ 1) (η (σ 1))
      rw [← hy1] at h1
      have h2 := hcond_le ℓ.1 ζy2 (σ 2) (η (σ 2))
      rw [← hy2] at h2
      have h3 := hcond_le ℓ.1 ζy3 (σ 3) (η (σ 3))
      rw [← hy3] at h3
      have h4 := hcell_le ℓ.1 η ℓ.2
      have h5 := hcell_le ℓ.1 (Function.update η ℓ.2 true) ℓ.2
      rw [← hb1] at h5
      have h6 := hcond_b_le (shiftSite4D ℓ.1 ℓ.2) ζz3 (σ 3) (η (σ 3))
      rw [← hz3] at h6
      have h7 := hcond_b_le (shiftSite4D ℓ.1 ℓ.2) ζz2 (σ 2) (η (σ 2))
      rw [← hz2] at h7
      have h8 := hcond_b_le (shiftSite4D ℓ.1 ℓ.2) ζz1 (σ 1) (η (σ 1))
      rw [← hz1] at h8
      have h9 := hcond_b_le (shiftSite4D ℓ.1 ℓ.2) ζz0 (σ 0) (η (σ 0))
      rw [← hz0] at h9
      linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    exact hbd.trans hsum10
  have hcard_f : (faceOffsets4D ℓ.2).card = 8 := card_faceOffsets4D ℓ.2
  have hcard_p : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by decide
  have hmean_eq : (covStapledMeanCurl F U X_l ℓ).1 =
      (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (covStapledPathCurl F U X_l ℓ η σ).1 := by
    unfold covStapledMeanCurl
    simp only [Submodule.coe_smul, Submodule.coe_sum]
  rw [hmean_eq, frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
  have hsum_le : frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (covStapledPathCurl F U X_l ℓ η σ).1) ≤
      192 * (6 * Real.sqrt (cellSq_rbh F X_l ℓ.1) +
        4 * Real.sqrt (cellSq_rbh F X_l (shiftSite4D ℓ.1 ℓ.2))) := by
    have h1 := frobNorm_sum_le (faceOffsets4D ℓ.2) (fun η ↦ ∑ σ : Equiv.Perm (Fin 4),
      (covStapledPathCurl F U X_l ℓ η σ).1)
    have h2 : (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (∑ σ : Equiv.Perm (Fin 4),
        (covStapledPathCurl F U X_l ℓ η σ).1)) ≤
        ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          (6 * Real.sqrt (cellSq_rbh F X_l ℓ.1) +
            4 * Real.sqrt (cellSq_rbh F X_l (shiftSite4D ℓ.1 ℓ.2))) :=
      Finset.sum_le_sum fun η hη ↦
        (frobNorm_sum_le Finset.univ _).trans
          (Finset.sum_le_sum fun σ _ ↦ hpath_le η σ hη)
    simp only [Finset.sum_const, hcard_p, hcard_f, nsmul_eq_mul, Nat.cast_ofNat] at h2
    calc frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            (covStapledPathCurl F U X_l ℓ η σ).1)
        ≤ 8 * (24 * (6 * Real.sqrt (cellSq_rbh F X_l ℓ.1) +
            4 * Real.sqrt (cellSq_rbh F X_l (shiftSite4D ℓ.1 ℓ.2)))) := h1.trans h2
      _ = 192 * (6 * Real.sqrt (cellSq_rbh F X_l ℓ.1) +
            4 * Real.sqrt (cellSq_rbh F X_l (shiftSite4D ℓ.1 ℓ.2))) := by ring
  linarith only [hsum_le]

private lemma sum_covStapledMeanCurl_sq_le_rbh
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Link4D Nf → G) (X_l : Link4D Nf → F.lieAlg) :
    (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U X_l ℓ).1 ^ 2) ≤
      800 * ∑ e : Link4D Nf, frobNorm (X_l e).1 ^ 2 := by
  have hB_sum : (∑ z : Site4D Nc, cellSq_rbh F (Nf := Nf) X_l z) =
      ∑ e : Link4D Nf, frobNorm (X_l e).1 ^ 2 := by
    have h1 : (∑ e : Link4D Nf, frobNorm (X_l e).1 ^ 2) =
        ∑ y : Site4D Nf, ∑ α : Fin 4, frobNorm (X_l (y, α)).1 ^ 2 := Fintype.sum_prod_type _
    rw [h1, ← Equiv.sum_comp (blockSiteEquiv hNf)
      (fun y : Site4D Nf ↦ ∑ α : Fin 4, frobNorm (X_l (y, α)).1 ^ 2), Fintype.sum_prod_type]
    rfl
  have hmean_sq : ∀ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U X_l ℓ).1 ^ 2 ≤
      100 * (cellSq_rbh F X_l ℓ.1 + cellSq_rbh F X_l (shiftSite4D ℓ.1 ℓ.2)) := fun ℓ ↦ by
    have hlin := covStapledMeanCurl_frobNorm_le_rbh F U X_l ℓ
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) hlin 2
    have hB1 := cellSq_nonneg_rbh F X_l ℓ.1
    have hB2 := cellSq_nonneg_rbh F X_l (shiftSite4D ℓ.1 ℓ.2)
    have h1 : (6 * Real.sqrt (cellSq_rbh F X_l ℓ.1) +
        4 * Real.sqrt (cellSq_rbh F X_l (shiftSite4D ℓ.1 ℓ.2))) ^ 2 ≤
        (36 + 16) * (Real.sqrt (cellSq_rbh F X_l ℓ.1) ^ 2 +
          Real.sqrt (cellSq_rbh F X_l (shiftSite4D ℓ.1 ℓ.2)) ^ 2) := by
      nlinarith [sq_nonneg (4 * Real.sqrt (cellSq_rbh F X_l ℓ.1) -
        6 * Real.sqrt (cellSq_rbh F X_l (shiftSite4D ℓ.1 ℓ.2)))]
    rw [Real.sq_sqrt hB1, Real.sq_sqrt hB2] at h1
    linarith
  have hshift_B : ∀ α : Fin 4,
      (∑ z : Site4D Nc, cellSq_rbh F (Nf := Nf) X_l (shiftSite4D z α)) =
        ∑ z : Site4D Nc, cellSq_rbh F (Nf := Nf) X_l z := fun α ↦ by
    let e_sh : Site4D Nc ≃ Site4D Nc :=
      { toFun := fun z ↦ shiftSite4D z α
        invFun := fun z ↦ Function.update z α (z α - 1)
        left_inv := fun z ↦ by funext γ; by_cases h : γ = α <;> simp [shiftSite4D, h]
        right_inv := fun z ↦ by funext γ; by_cases h : γ = α <;> simp [shiftSite4D, h] }
    exact Equiv.sum_comp e_sh (fun z ↦ cellSq_rbh F (Nf := Nf) X_l z)
  calc (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U X_l ℓ).1 ^ 2)
      ≤ ∑ ℓ : Link4D Nc,
          100 * (cellSq_rbh F X_l ℓ.1 + cellSq_rbh F X_l (shiftSite4D ℓ.1 ℓ.2)) :=
        Finset.sum_le_sum fun ℓ _ ↦ hmean_sq ℓ
    _ = 100 * (∑ ℓ : Link4D Nc,
          (cellSq_rbh F (Nf := Nf) X_l ℓ.1 + cellSq_rbh F X_l (shiftSite4D ℓ.1 ℓ.2))) := by
        rw [Finset.mul_sum]
    _ = 100 * (8 * ∑ z : Site4D Nc, cellSq_rbh F (Nf := Nf) X_l z) := by
        congr 1
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Finset.sum_add_distrib, hshift_B]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = 800 * ∑ e : Link4D Nf, frobNorm (X_l e).1 ^ 2 := by
        rw [hB_sum]
        ring

/-! ## The upper bound of the form -/

/-- **The upper bound of the form of the block Hessian.** At every fine background `U`, for
    `β ≥ 0`, `a ≥ 0` and every coordinate vector `x`,
    `xᵀ H x ≤ (24 β + 800 a + c_R / 12) Σ_k x_k²`. -/
theorem curvedQuadHessMat_form_le
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Link4D Nf → G) {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (x : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) → ℝ) :
    dotProduct x ((curvedQuadHessMat F hNf U β a).mulVec x) ≤
      (24 * β + 800 * a + F.c_R / 12) * ∑ k, x k ^ 2 := by
  obtain ⟨ξ, hξ, hq⟩ := curvedQuadHessMat_quadForm_exists F hNf U hβ ha x
  rw [hq]
  have hsum_Xe : (∑ e : Link4D Nf,
      ‖extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w)) e‖ ^ 2) = ∑ k, x k ^ 2 := by
    rw [sum_norm_sq_extendTreeZero,
      Equiv.sum_comp (nonTreeCellEquiv hNf).symm (fun i ↦ ‖ξ i‖ ^ 2), hξ]
  have hsum_Xl : (∑ e : Link4D Nf,
      frobNorm (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i)) e).1 ^ 2) =
      ∑ k, x k ^ 2 := by
    have hpt : ∀ e : Link4D Nf,
        frobNorm (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i)) e).1 =
          ‖extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w)) e‖ := fun e ↦ by
      unfold treeZeroLieEmbed
      by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [extendTreeZero_mem_tree _ he, extendTreeZero_mem_tree _ he]
        simp [frobNorm_zero]
      · have h1 : extendTreeZero ((fun i ↦ chartToFaithfulLie F (ξ i)) ∘
            (nonTreeCellEquiv hNf).symm) e =
            chartToFaithfulLie F (ξ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩)) :=
          extendTreeZero_nonTree _ ⟨e, he⟩
        have h2 : extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w)) e =
            ξ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩) := extendTreeZero_nonTree _ ⟨e, he⟩
        rw [h1, h2]
        exact frobNorm_chartToLie _ _ _
    simp_rw [hpt]
    exact hsum_Xe
  have hP := sum_covPlaqCurl_sq_le_rbh F U
    (extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w)))
  have hS := sum_covStapledMeanCurl_sq_le_rbh F hNf U
    (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i)))
  rw [hsum_Xe] at hP
  rw [hsum_Xl] at hS
  have h1 := mul_le_mul_of_nonneg_left hP hβ
  have h2 := mul_le_mul_of_nonneg_left hS ha
  rw [hξ]
  linarith

/-! ## The range -/

private noncomputable def eBasis_rbh
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (k : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) :
    Link4D Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) :=
  extendTreeZero (fun w ↦ basisFluct_rbh (Site4D Nc × CellNonTreeIdx)
    (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k
    ((nonTreeCellEquiv hNf).symm w))

private noncomputable def lBasis_rbh
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (k : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) :
    Link4D Nf → F.lieAlg :=
  treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F
    (basisFluct_rbh (Site4D Nc × CellNonTreeIdx)
      (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k i))

private lemma curvedQuadHessMat_apply_rbh
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Link4D Nf → G) (β a : ℝ)
    (k₁ k₂ : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) :
    curvedQuadHessMat F hNf U β a k₁ k₂ =
      β * (∑ p : Plaquette4D Nf,
        frobInner (covPlaqCurl F U (eBasis_rbh F hNf k₁) p)
          (covPlaqCurl F U (eBasis_rbh F hNf k₂) p)) +
      a * (∑ ℓ : Link4D Nc,
        frobInner (covStapledMeanCurl F U (lBasis_rbh F hNf k₁) ℓ).1
          (covStapledMeanCurl F U (lBasis_rbh F hNf k₂) ℓ).1) +
      if k₁ = k₂ then F.c_R / 12 else 0 := rfl

private lemma eBasis_rbh_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (k : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))
    (s : Site4D Nf) (α : Fin 4)
    (hs : cellSite_rbh hNf s ≠
      cellOf_rbh Nc (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k) :
    eBasis_rbh F hNf k (s, α) = 0 := by
  by_cases he : (s, α) ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · exact extendTreeZero_mem_tree _ he
  · have h : eBasis_rbh F hNf k (s, α) =
        basisFluct_rbh (Site4D Nc × CellNonTreeIdx)
          (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k
          ((nonTreeCellEquiv hNf).symm ⟨(s, α), he⟩) := extendTreeZero_nonTree _ ⟨(s, α), he⟩
    rw [h]
    refine basisFluct_rbh_eq_zero _ k _ (fun hh ↦ hs ?_)
    unfold cellOf_rbh
    rw [← hh]
    rfl

private lemma frobNorm_lBasis_rbh
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (k : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))
    (e : Link4D Nf) :
    frobNorm (lBasis_rbh F hNf k e).1 = ‖eBasis_rbh F hNf k e‖ := by
  unfold lBasis_rbh eBasis_rbh treeZeroLieEmbed
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · rw [extendTreeZero_mem_tree _ he, extendTreeZero_mem_tree _ he]
    simp [frobNorm_zero]
  · have h1 : extendTreeZero ((fun i ↦ chartToFaithfulLie F
          (basisFluct_rbh (Site4D Nc × CellNonTreeIdx)
            (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k i)) ∘
          (nonTreeCellEquiv hNf).symm) e =
        chartToFaithfulLie F (basisFluct_rbh (Site4D Nc × CellNonTreeIdx)
          (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k
          ((nonTreeCellEquiv hNf).symm ⟨e, he⟩)) := extendTreeZero_nonTree _ ⟨e, he⟩
    have h2 : extendTreeZero (fun w ↦ basisFluct_rbh (Site4D Nc × CellNonTreeIdx)
          (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k
          ((nonTreeCellEquiv hNf).symm w)) e =
        basisFluct_rbh (Site4D Nc × CellNonTreeIdx)
          (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k
          ((nonTreeCellEquiv hNf).symm ⟨e, he⟩) := extendTreeZero_nonTree _ ⟨e, he⟩
    rw [h1, h2]
    exact frobNorm_chartToLie _ _ _

private lemma cellSq_lBasis_rbh_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (k : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))
    (z : Site4D Nc)
    (hz : z ≠ cellOf_rbh Nc (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k) :
    cellSq_rbh F (lBasis_rbh F hNf k) z = 0 := by
  unfold cellSq_rbh
  refine Finset.sum_eq_zero fun ζ _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
  rw [frobNorm_lBasis_rbh, eBasis_rbh_eq_zero F hNf k _ α
    (by rw [cellSite_blockSite4D_rbh]; exact hz), norm_zero]
  norm_num

private lemma plaqCurl_basis_zero_or_near_rbh
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    (k : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))
    (p : Plaquette4D Nf) :
    covPlaqCurl F U (eBasis_rbh F hNf k) p = 0 ∨
      nearSite_rbh (cellSite_rbh hNf p.1)
        (cellOf_rbh Nc (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k) := by
  by_cases h1 : cellSite_rbh hNf p.1 =
      cellOf_rbh Nc (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k
  · right
    rw [← h1]
    exact nearSite_self_rbh _
  by_cases h2 : cellSite_rbh hNf (shiftSite4D p.1 p.2.1.1) =
      cellOf_rbh Nc (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k
  · right
    rw [← h2]
    exact cellSite_shift_near_rbh hNf p.1 p.2.1.1
  by_cases h3 : cellSite_rbh hNf (shiftSite4D p.1 p.2.1.2) =
      cellOf_rbh Nc (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k
  · right
    rw [← h3]
    exact cellSite_shift_near_rbh hNf p.1 p.2.1.2
  left
  have hb := covPlaqCurl_frobNorm_sq_le_rbh F U (eBasis_rbh F hNf k) p
  rw [eBasis_rbh_eq_zero F hNf k p.1 p.2.1.1 h1,
    eBasis_rbh_eq_zero F hNf k (shiftSite4D p.1 p.2.1.1) p.2.1.2 h2,
    eBasis_rbh_eq_zero F hNf k (shiftSite4D p.1 p.2.1.2) p.2.1.1 h3,
    eBasis_rbh_eq_zero F hNf k p.1 p.2.1.2 h1] at hb
  have hn := frobNorm_nonneg (covPlaqCurl F U (eBasis_rbh F hNf k) p)
  have h0 : frobNorm (covPlaqCurl F U (eBasis_rbh F hNf k) p) = 0 := by
    simp only [norm_zero] at hb
    nlinarith
  exact frobNorm_eq_zero.mp h0

private lemma stapledMean_basis_zero_or_near_rbh
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    (k : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))
    (ℓ : Link4D Nc) :
    (covStapledMeanCurl F U (lBasis_rbh F hNf k) ℓ).1 = 0 ∨
      nearSite_rbh ℓ.1
        (cellOf_rbh Nc (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k) := by
  by_cases h1 : ℓ.1 =
      cellOf_rbh Nc (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k
  · right
    rw [← h1]
    exact nearSite_self_rbh _
  by_cases h2 : shiftSite4D ℓ.1 ℓ.2 =
      cellOf_rbh Nc (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k
  · right
    rw [← h2]
    exact nearSite_shift_rbh _ _
  left
  have hb := covStapledMeanCurl_frobNorm_le_rbh F U (lBasis_rbh F hNf k) ℓ
  rw [cellSq_lBasis_rbh_eq_zero F hNf k _ h1, cellSq_lBasis_rbh_eq_zero F hNf k _ h2] at hb
  simp only [Real.sqrt_zero, mul_zero, add_zero] at hb
  exact frobNorm_eq_zero.mp (le_antisymm hb (frobNorm_nonneg _))

/-- **The range of the block Hessian.** At every fine background, the entry of the block Hessian
    at two coordinates whose coarse sites are at distance above one is zero. -/
theorem curvedQuadHessMat_apply_eq_zero_of_far
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Link4D Nf → G) (β a : ℝ)
    (k₁ k₂ : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))
    (hfar : 1 < torusPairDist4D
      ((blockHessianIndex Nc
        (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))).symm k₁).1
      ((blockHessianIndex Nc
        (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))).symm k₂).1) :
    curvedQuadHessMat F hNf U β a k₁ k₂ = 0 := by
  have hfar' : 1 < torusPairDist4D
      (cellOf_rbh Nc (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k₁)
      (cellOf_rbh Nc (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k₂) := hfar
  have hnot : ∀ c : Site4D Nc,
      nearSite_rbh c
        (cellOf_rbh Nc (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k₁) →
      nearSite_rbh c
        (cellOf_rbh Nc (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) k₂) →
      False := fun c h1 h2 ↦ by
    have h := torusPairDist4D_le_one_of_near_rbh h1 h2
    omega
  have hne : k₁ ≠ k₂ := fun h ↦ by
    rw [h] at hnot
    exact hnot _ (nearSite_self_rbh _) (nearSite_self_rbh _)
  have hP : ∀ p : Plaquette4D Nf,
      frobInner (covPlaqCurl F U (eBasis_rbh F hNf k₁) p)
        (covPlaqCurl F U (eBasis_rbh F hNf k₂) p) = 0 := fun p ↦ by
    rcases plaqCurl_basis_zero_or_near_rbh F hNf U k₁ p with h | h
    · rw [h, frobInner_zero_left]
    · rcases plaqCurl_basis_zero_or_near_rbh F hNf U k₂ p with h' | h'
      · rw [h', frobInner_zero_right]
      · exact absurd h' (fun h'' ↦ hnot _ h h'')
  have hS : ∀ ℓ : Link4D Nc,
      frobInner (covStapledMeanCurl F U (lBasis_rbh F hNf k₁) ℓ).1
        (covStapledMeanCurl F U (lBasis_rbh F hNf k₂) ℓ).1 = 0 := fun ℓ ↦ by
    rcases stapledMean_basis_zero_or_near_rbh F hNf U k₁ ℓ with h | h
    · rw [h, frobInner_zero_left]
    · rcases stapledMean_basis_zero_or_near_rbh F hNf U k₂ ℓ with h' | h'
      · rw [h', frobInner_zero_right]
      · exact absurd h' (fun h'' ↦ hnot _ h h'')
  rw [curvedQuadHessMat_apply_rbh, ite_eq_right hne]
  simp only [hP, hS, Finset.sum_const_zero, mul_zero, add_zero]

/-! ## The determinant split of the block Hessian -/

/-- **The determinant split of the block Hessian with the decay of the kernel proved.** For
    `β > 0`, `a > 0` and two fine backgrounds within `ε` on every link, the Hessian at the second
    coercive at `c₀`, put `η₀ = √((384 β + 320000 a) ε² / c₀)`,
    `c_hi = 24 β + 800 a + c_R / 12`, `|α| = |CellNonTreeIdx × Fin m|` and
    `N_r = |α| e (2 / (1 - e^(-1/4)))⁴`. If `3 η₀ < 1`, `γ > 0` with
    `(exp γ - 1) N_r c_hi ≤ c₀ / 2`, and `|α| η_ct (2 / (1 - exp(-γ/8)))⁴ < 1` for
    `η_ct = (2 / c₀) N_r (3 η₀) c_hi exp γ`, then the kernel `K` of the pair in the enumeration
    `blockHessianIndex` decays as `|K (x, a) (y, b)| ≤ η_ct exp(-γ dist(x, y))` and the
    statements of `posDef_logDet_polymer_split` hold at `κ = γ`, `η = 3 η₀`. -/
theorem curvedQuadHessMat_twoBg_polymer_split
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U U₀ : Link4D Nf → G)
    {β a ε c₀ γ : ℝ} (hβ : 0 < β) (ha : 0 < a) (hε : 0 ≤ ε) (hc₀ : 0 < c₀) (hγ : 0 < γ)
    (hUU₀ : ∀ e : Link4D Nf, frobNorm (F.rep.ρ (U e) - F.rep.ρ (U₀ e)) ≤ ε)
    (hco₀ : ∀ x, c₀ * (∑ k, x k ^ 2) ≤
      dotProduct x ((curvedQuadHessMat F hNf U₀ β a).mulVec x))
    (h3 : 3 * Real.sqrt (((384 * β + 320000 * a) * ε ^ 2) / c₀) < 1)
    (hγ_small : (Real.exp γ - 1) *
      ((Fintype.card (CellNonTreeIdx ×
          Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) : ℝ) *
        (Real.exp 1 * (2 / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ 4) *
        (24 * β + 800 * a + F.c_R / 12)) ≤ c₀ / 2)
    (hq : (Fintype.card (CellNonTreeIdx ×
          Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) : ℝ) *
      ((2 / c₀) * ((Fintype.card (CellNonTreeIdx ×
          Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) : ℝ) *
        (Real.exp 1 * (2 / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ 4) *
        (3 * Real.sqrt (((384 * β + 320000 * a) * ε ^ 2) / c₀) *
          (24 * β + 800 * a + F.c_R / 12))) * Real.exp γ) *
      ((2 / (1 - Real.exp (-(γ / 8)))) ^ 4) < 1)
    (N_ord : ℕ) :
    let H₀ := curvedQuadHessMat F hNf U₀ β a
    let H := curvedQuadHessMat F hNf U β a
    let m : ℕ := lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)
    let n : ℕ := Fintype.card (Site4D Nc × CellNonTreeIdx) * m
    let η₀ : ℝ := Real.sqrt (((384 * β + 320000 * a) * ε ^ 2) / c₀)
    let K : Matrix (Site4D Nc × (CellNonTreeIdx × Fin m)) (Site4D Nc × (CellNonTreeIdx × Fin m))
      ℝ := (H₀⁻¹ * (H - H₀)).submatrix (blockHessianIndex Nc m) (blockHessianIndex Nc m)
    let η_ct : ℝ := (2 / c₀) *
      ((Fintype.card (CellNonTreeIdx × Fin m) : ℝ) *
        (Real.exp 1 * (2 / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ 4) *
        (3 * η₀ * (24 * β + 800 * a + F.c_R / 12))) * Real.exp γ
    let S_ct : ℝ := (2 / (1 - Real.exp (-(γ / 8)))) ^ 4
    let q : ℝ := (Fintype.card (CellNonTreeIdx × Fin m) : ℝ) * η_ct * S_ct
    let B_rem3 : ℝ := ((Fintype.card (CellNonTreeIdx × Fin m) : ℝ) * η_ct) ^ 3 * S_ct ^ 2 /
      (1 - q)
    (∀ (x y : Site4D Nc) (i j : CellNonTreeIdx × Fin m),
      |K (x, i) (y, j)| ≤ η_ct * Real.exp (-γ * (torusPairDist4D x y : ℝ))) ∧
    (∃ Rm : ℝ, |Rm| ≤ (n : ℝ) * ((3 * η₀) ^ (N_ord + 3) / (1 - 3 * η₀)) ∧
      Real.log H.det - Real.log H₀.det =
        K.trace - (1 / 2 : ℝ) * (K ^ 2).trace +
          (∑ X : Finset (Site4D Nc), detRem3Polymer K N_ord X) + Rm ∧
      (Real.sqrt H.det)⁻¹ = (Real.sqrt H₀.det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * K.trace) *
        Real.exp ((1 / 4 : ℝ) * (K ^ 2).trace) *
        Real.exp (-(1 / 2 : ℝ) * ∑ X : Finset (Site4D Nc), detRem3Polymer K N_ord X) *
        Real.exp (-(1 / 2 : ℝ) * Rm)) ∧
    polymerBanachNorm (γ / 2) (torusSpan4D Nc)
        (fun X ↦ if (0 : Site4D Nc) ∈ X then detRem3Polymer K N_ord X else 0) ≤ B_rem3 ∧
    (∀ L_wrap : ℕ,
      |∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc X),
          detRem3Polymer K N_ord X| ≤
        (Fintype.card (Site4D Nc) : ℝ) * B_rem3 * Real.exp (-(γ / 2) * (L_wrap : ℝ))) := by
  intro H₀ H m n η₀ K η_ct S_ct q B_rem3
  have hsand := curvedQuadHessMat_twoBg_spectral_sandwich F hNf U U₀ hβ ha hε hc₀ hUU₀ hco₀
  dsimp only at hsand
  obtain ⟨_, hup, hlow⟩ := hsand
  have hη₀_nn : 0 ≤ η₀ := Real.sqrt_nonneg _
  have hη₀_lt : 3 * η₀ < 1 := h3
  have hη₀_le1 : η₀ ≤ 1 := by linarith
  obtain ⟨hH₀_symm, _, _⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U₀ hβ.le ha.le
  obtain ⟨hH_symm, _, _⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U hβ.le ha.le
  have hcR := F.hc_R_pos
  have hq0_nn : ∀ x, 0 ≤ dotProduct x (H₀.mulVec x) := fun x ↦
    (mul_nonneg hc₀.le (Finset.sum_nonneg fun k _ ↦ sq_nonneg (x k))).trans (hco₀ x)
  have hlo : ∀ x, (1 - 3 * η₀) * dotProduct x (H₀.mulVec x) ≤ dotProduct x (H.mulVec x) :=
    fun x ↦ by
      have h1 := hlow hη₀_le1 x
      have h2 : 1 - 3 * η₀ ≤ (1 - η₀) ^ 2 := by nlinarith [hη₀_nn, sq_nonneg η₀]
      exact (mul_le_mul_of_nonneg_right h2 (hq0_nn x)).trans h1
  have hhi : ∀ x, dotProduct x (H.mulVec x) ≤ (1 + 3 * η₀) * dotProduct x (H₀.mulVec x) :=
    fun x ↦ by
      have h1 := hup x
      have h2 : (1 + η₀) ^ 2 ≤ 1 + 3 * η₀ := by
        nlinarith [mul_nonneg hη₀_nn (sub_nonneg.mpr hη₀_le1)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (hq0_nn x))
  have hrange₀ : ∀ k l : Fin n,
      (1 : ℝ) < ((torusPairDist4D ((blockHessianIndex Nc m).symm k).1
        ((blockHessianIndex Nc m).symm l).1 : ℕ) : ℝ) → H₀ k l = 0 := fun k l hkl ↦
    curvedQuadHessMat_apply_eq_zero_of_far F hNf U₀ β a k l (by exact_mod_cast hkl)
  have hrange : ∀ k l : Fin n,
      (1 : ℝ) < ((torusPairDist4D ((blockHessianIndex Nc m).symm k).1
        ((blockHessianIndex Nc m).symm l).1 : ℕ) : ℝ) → H k l = 0 := fun k l hkl ↦
    curvedQuadHessMat_apply_eq_zero_of_far F hNf U β a k l (by exact_mod_cast hkl)
  have hγs : (Real.exp (γ * 1) - 1) *
      ((Fintype.card (CellNonTreeIdx × Fin m) : ℝ) *
        (Real.exp 1 * (2 / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ 4) *
        (24 * β + 800 * a + F.c_R / 12)) ≤ c₀ / 2 := by
    rw [mul_one]
    exact hγ_small
  have hq' : (Fintype.card (CellNonTreeIdx × Fin m) : ℝ) *
      ((2 / c₀) * ((Fintype.card (CellNonTreeIdx × Fin m) : ℝ) *
        (Real.exp 1 * (2 / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ 4) *
        (3 * η₀ * (24 * β + 800 * a + F.c_R / 12))) * Real.exp (γ * 1)) *
      ((2 / (1 - Real.exp (-(γ / 8)))) ^ 4) < 1 := by
    rw [mul_one]
    exact hq
  have hmain := posDef_logDet_polymer_split_of_range H₀ H hH₀_symm hH_symm
    (blockHessianIndex Nc m) hc₀ (by positivity : (0 : ℝ) ≤ 24 * β + 800 * a + F.c_R / 12)
    (by positivity : (0 : ℝ) ≤ 3 * η₀) hη₀_lt zero_le_one hγ hco₀
    (fun v ↦ curvedQuadHessMat_form_le F hNf U₀ hβ.le ha.le v) hlo hhi hrange₀ hrange hγs hq'
    N_ord
  simp only [mul_one] at hmain
  exact hmain

end

end Aperanton.BlockHessianRange
