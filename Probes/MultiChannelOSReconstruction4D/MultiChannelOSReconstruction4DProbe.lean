/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelOSReconstruction4D

/-!
# Known-Answer Verification Suite (`K1`–`K3`) for `Aperanton.MultiChannelOSReconstruction4D`

1. `K1` (`k1_vac_mcGNS_unit_and_separable`):
   Verifies `MCBorchersPosDef`, `‖mcGNSVacuum‖ = 1`, and `SeparableSpace` for the trivial vacuum
   multi-channel Wightman family `vacW` (`F ↦ F 0` at order `0`, zero at every order `n + 1`).
2. `K2` (`k2_wickConjMat_lorentz_exact`):
   Verifies `wickConjMat` on embedded Lorentz transformations reproduces `Λ.mat` entrywise, and
   reads the entries `cosh χ`, `sinh χ`, `1` off the boost `boost01 χ`.
3. `K3` (`k3_poincareTubeOp_trivial_id`):
   Verifies `poincareTubeOp` and `poincareTubeOp_laws_and_cp10` on the identity Poincaré action
   `idPoincare` on the one-dimensional vacuum sector `ℂ` (vacuum vector `1`, mass gap `1`).
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelOSReconstruction4DProbe

open MeasureTheory
open scoped InnerProductSpace NNReal
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OSWightmanBoundaryAndLocality4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.MultiChannelOSReconstruction4D

noncomputable section

/-! ## K1: the trivial vacuum family -/

/-- The vacuum functional of order `n`: the evaluation `F ↦ F 0` at `n = 0` (Mathlib's Dirac
    delta at the origin of `SpacetimeN 0`) and the zero distribution at every order `n + 1`. -/
def vacFunctional : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ
  | 0 => TemperedDistribution.delta 0
  | _ + 1 => 0

/-- The trivial vacuum multi-channel Wightman family on the channel type `Bool`: `F ↦ F 0` for
    `n = 0` and `0` for `n ≥ 1`, whatever the channel tuple. -/
def vacW : ∀ n : ℕ, (Fin n → Bool) → TemperedDistribution (SpacetimeN n) ℂ :=
  fun n _ ↦ vacFunctional n

lemma vacFunctional_of_eq_zero {n : ℕ} (hn : n = 0) (F : SchwartzMap (SpacetimeN n) ℂ) :
    vacFunctional n F = F 0 := by
  subst hn
  rfl

lemma vacFunctional_of_ne_zero {n : ℕ} (hn : n ≠ 0) (F : SchwartzMap (SpacetimeN n) ℂ) :
    vacFunctional n F = 0 := by
  cases n with
  | zero => exact absurd rfl hn
  | succ _ => rfl

/-- The vacuum functional is a rank-one state: it factorizes over the star-reversed product. -/
lemma vacFunctional_starRevProd (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ)
    (G : SchwartzMap (SpacetimeN s) ℂ) :
    vacFunctional (r + s) (schwartzStarRevProd r s F G) =
      star (vacFunctional r F) * vacFunctional s G := by
  by_cases hr : r = 0
  · by_cases hs : s = 0
    · have hrs : r + s = 0 := by omega
      rw [vacFunctional_of_eq_zero hrs, vacFunctional_of_eq_zero hr, vacFunctional_of_eq_zero hs,
        schwartzStarRevProd_apply, map_zero (leftRevCLM r s), map_zero (rightPartCLM r s)]
    · have hrs : r + s ≠ 0 := by omega
      rw [vacFunctional_of_ne_zero hrs, vacFunctional_of_ne_zero hs, mul_zero]
  · have hrs : r + s ≠ 0 := by omega
    rw [vacFunctional_of_ne_zero hrs, vacFunctional_of_ne_zero hr, star_zero, zero_mul]

lemma vacW_starRevProd (r s : ℕ) (γs : Fin (r + s) → Bool) (F : SchwartzMap (SpacetimeN r) ℂ)
    (G : SchwartzMap (SpacetimeN s) ℂ) :
    vacW (r + s) γs (schwartzStarRevProd r s F G) =
      star (vacFunctional r F) * vacFunctional s G :=
  vacFunctional_starRevProd r s F G

lemma re_star_mul_self_nonneg (z : ℂ) : 0 ≤ (star z * z).re := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  positivity

/-- Both clauses of `MCBorchersPosDef` (Hermitian symmetry and positive semidefiniteness) hold
    for the trivial vacuum family. -/
theorem vacW_posDef : MCBorchersPosDef vacW := by
  refine ⟨?_, ?_⟩
  · intro r s αs βs F G
    rw [vacW_starRevProd, vacW_starRevProd, star_mul, star_star]
  · intro φ
    unfold mcBorchersForm
    simp only [DFinsupp.sum, vacW_starRevProd]
    rw [← Finset.sum_mul_sum, ← star_sum]
    exact re_star_mul_self_nonneg _

/-- **K1:** The trivial vacuum multi-channel Wightman family `vacW` (`0` for `n ≥ 1`, `F ↦ F 0`
    for `n = 0`) satisfies `MCBorchersPosDef`, has unit GNS vacuum norm `‖mcGNSVacuum‖ = 1` and a
    separable Hilbert completion. -/
theorem k1_vac_mcGNS_unit_and_separable :
    ∃ hpos : MCBorchersPosDef vacW,
      ‖mcGNSVacuum vacW hpos‖ = 1 ∧
      TopologicalSpace.SeparableSpace (mcGNSHilbert vacW hpos) :=
  ⟨vacW_posDef, mcGNSVacuum_norm vacW vacW_posDef (fun _ _ ↦ rfl),
    separableSpace_mcGNSHilbert vacW vacW_posDef⟩

/-! ## K2: the Wick-conjugated Lorentz matrix -/

/-- **K2:** `wickConjMat` on embedded Lorentz transformations reproduces `Λ.mat` entrywise; on the
    boost `boost01 χ` the entries `(0, 0)`, `(0, 1)`, `(2, 2)` are `cosh χ`, `sinh χ`, `1`. -/
theorem k2_wickConjMat_lorentz_exact (Λ : ProperOrthochronousLorentz4) (μ ν : Fin 4) (χ : ℝ) :
    wickConjMat (embedLorentzWick Λ) μ ν = (Λ.mat μ ν : ℂ) ∧
    wickConjMat (embedLorentzWick (boost01 χ)) 0 0 = (Real.cosh χ : ℂ) ∧
    wickConjMat (embedLorentzWick (boost01 χ)) 0 1 = (Real.sinh χ : ℂ) ∧
    wickConjMat (embedLorentzWick (boost01 χ)) 2 2 = 1 := by
  refine ⟨wickConjMat_embedLorentzWick Λ μ ν, ?_, ?_, ?_⟩
  · rw [wickConjMat_embedLorentzWick]
    simp [boost01, boost01Mat]
  · rw [wickConjMat_embedLorentzWick]
    simp [boost01, boost01Mat]
  · rw [wickConjMat_embedLorentzWick]
    simp [boost01, boost01Mat]

/-! ## K3: the identity Poincaré action on the vacuum sector -/

/-- The identity action of the proper Poincaré group on the one-dimensional vacuum sector `ℂ`. -/
def idPoincare : PoincareProper4D → (ℂ →L[ℂ] ℂ) :=
  fun _ ↦ ContinuousLinearMap.id ℂ ℂ

lemma idPoincare_apply (g : PoincareProper4D) (v : ℂ) : idPoincare g v = v := rfl

lemma idPoincare_one : idPoincare 1 = ContinuousLinearMap.id ℂ ℂ := rfl

lemma idPoincare_mul (g₁ g₂ : PoincareProper4D) :
    idPoincare (g₁ * g₂) = (idPoincare g₁).comp (idPoincare g₂) := by
  unfold idPoincare
  exact (ContinuousLinearMap.id_comp _).symm

lemma idPoincare_unit (g : PoincareProper4D) (φ ψ : ℂ) :
    ⟪idPoincare g φ, idPoincare g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := rfl

lemma idPoincare_cont (ψ : ℂ) : Continuous (fun a : Spacetime4 ↦ idPoincare ⟨a, 1⟩ ψ) :=
  (continuous_const : Continuous fun _ : Spacetime4 ↦ ψ)

/-- For a representation acting trivially, the Poisson tube operator is the identity at every
    `(x, y)`: `(1 / π) ∫ (1 + s ^ 2)⁻¹ ds = 1`. -/
lemma poincareTubeOp_of_trivial {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (hU_triv : ∀ (g : PoincareProper4D) (v : K), U g v = v) (x y : Spacetime4) (v : K) :
    poincareTubeOp U hU_unit hU_cont x y v = v := by
  rw [poincareTubeOp_apply]
  have e : (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ v) =
      fun s : ℝ ↦ (1 + s ^ 2)⁻¹ • v := by
    funext s
    rw [hU_triv, one_div]
  rw [e, integral_smul_const, integral_univ_inv_one_add_sq, smul_smul,
    one_div_mul_cancel Real.pi_pos.ne', one_smul]

/-- For a representation acting trivially, the Bochner four-momentum measure of `w` is the point
    mass `‖w‖₊ ^ 2 • δ₀` at zero momentum. -/
lemma bochnerMomMeasure_of_trivial {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_one : U 1 = ContinuousLinearMap.id ℂ K)
    (hU_mul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (hU_triv : ∀ (g : PoincareProper4D) (v : K), U g v = v) (w : K) :
    bochnerMomMeasure U hU_one hU_mul hU_unit hU_cont w =
      ‖w‖₊ ^ 2 • Measure.dirac (0 : Spacetime4) := by
  refine bochnerMomMeasure_ext fun q ↦ ?_
  have hm0 : minkowskiInner4 0 q = 0 := by
    unfold minkowskiInner4
    simp
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at h
  rw [(bochnerMomMeasure_spec U hU_one hU_mul hU_unit hU_cont w).1 q,
    integral_smul_nnreal_measure, integral_dirac, hm0, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, NNReal.smul_def, Complex.real_smul, mul_one, NNReal.coe_pow, coe_nnnorm,
    hU_triv, h]

/-- For a representation acting trivially, the Bochner four-momentum measure gives no mass to a
    set that does not contain the zero momentum. -/
lemma bochnerMomMeasure_apply_of_trivial {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_one : U 1 = ContinuousLinearMap.id ℂ K)
    (hU_mul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (hU_triv : ∀ (g : PoincareProper4D) (v : K), U g v = v) (w : K)
    {s : Set Spacetime4} (hs : (0 : Spacetime4) ∉ s) :
    bochnerMomMeasure U hU_one hU_mul hU_unit hU_cont w s = 0 := by
  rw [bochnerMomMeasure_of_trivial U hU_one hU_mul hU_unit hU_cont hU_triv w, Measure.smul_apply,
    Measure.dirac_apply, Set.indicator_of_notMem hs, smul_zero]

/-- The Bochner four-momentum measure of the zero vector is the zero measure. -/
lemma bochnerMomMeasure_apply_of_eq_zero {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_one : U 1 = ContinuousLinearMap.id ℂ K)
    (hU_mul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    {w : K} (hw : w = 0) (s : Set Spacetime4) :
    bochnerMomMeasure U hU_one hU_mul hU_unit hU_cont w s = 0 := by
  subst hw
  have hz : bochnerMomMeasure U hU_one hU_mul hU_unit hU_cont 0 = 0 := by
    refine bochnerMomMeasure_ext fun q ↦ ?_
    rw [(bochnerMomMeasure_spec U hU_one hU_mul hU_unit hU_cont 0).1 q, integral_zero_measure,
      inner_zero_left]
  simp [hz]

/-- **K3:** `poincareTubeOp` on the trivial identity Poincaré action `idPoincare` acts as the
    identity at all `(x, y)`, and `poincareTubeOp_laws_and_cp10` (vacuum vector `1`, mass gap
    `1`, both spectral-support hypotheses discharged on the point mass `‖w‖₊ ^ 2 • δ₀`) returns
    the identity at the real boundary `y = 0`. -/
theorem k3_poincareTubeOp_trivial_id (x y : Spacetime4) (v : ℂ) :
    poincareTubeOp idPoincare idPoincare_unit idPoincare_cont x y v = v ∧
    poincareTubeOp idPoincare idPoincare_unit idPoincare_cont x 0 =
      ContinuousLinearMap.id ℂ ℂ := by
  have h0 : (0 : Spacetime4) ∈ ClosedForwardCone4D := by
    refine ⟨le_rfl, ?_⟩
    unfold minkowskiSq4
    simp
  have hcone : ∀ w : ℂ, bochnerMomMeasure idPoincare idPoincare_one idPoincare_mul
      idPoincare_unit idPoincare_cont w (ClosedForwardCone4D)ᶜ = 0 := fun w ↦
    bochnerMomMeasure_apply_of_trivial idPoincare idPoincare_one idPoincare_mul idPoincare_unit
      idPoincare_cont idPoincare_apply w (Set.notMem_compl_iff.mpr h0)
  have hshell : ∀ w : ℂ, ⟪(1 : ℂ), w⟫_ℂ = 0 → bochnerMomMeasure idPoincare idPoincare_one
      idPoincare_mul idPoincare_unit idPoincare_cont w (PositiveMassShell4D 1)ᶜ = 0 := by
    intro w hw
    have h1 : ⟪(1 : ℂ), w⟫_ℂ = w * (starRingEnd ℂ) 1 := RCLike.inner_apply 1 w
    rw [h1, map_one, mul_one] at hw
    exact bochnerMomMeasure_apply_of_eq_zero idPoincare idPoincare_one idPoincare_mul
      idPoincare_unit idPoincare_cont hw _
  have hlaws := poincareTubeOp_laws_and_cp10 (1 : ℂ) idPoincare idPoincare_one idPoincare_mul
    idPoincare_unit idPoincare_cont (Δ := 1) one_pos hcone hshell
  exact ⟨poincareTubeOp_of_trivial idPoincare idPoincare_unit idPoincare_cont idPoincare_apply
    x y v, hlaws.1 x⟩

end

end Aperanton.MultiChannelOSReconstruction4DProbe
