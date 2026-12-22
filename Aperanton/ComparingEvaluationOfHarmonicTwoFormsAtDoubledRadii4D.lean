/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MovingTheBoundaryOfTheLatticeHarmonicProjection4D
import Aperanton.OscillationOfTheTwoDyadicLatticeAverages4D
import Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D

/-!
# Evaluation of harmonic two-forms at doubled radii

Represent evaluation on a central face by a harmonic stencil. Projection
onto the coarse harmonic space preserves that stencil's action exactly.
For a fine form with vanishing interior divergence, compare its dyadic
average with the dual average, then move the boundary out to the full
coarse radius. This gives one comparison for every central face, with
the same contraction of the fine form.
-/

namespace Aperanton.ComparingEvaluationOfHarmonicTwoFormsAtDoubledRadii4D

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.TheExteriorOfAFourDimensionalLinkBox (coord by_coord)
open Aperanton.InteriorEvaluationOfALatticeHarmonicTwoForm4D
open Aperanton.DyadicAveragesPreservingClosedAndCoclosedLatticeForms4D
open Aperanton.OscillationOfTheTwoDyadicLatticeAverages4D
open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D (norm_add)
open Aperanton.MovingTheBoundaryOfTheLatticeHarmonicProjection4D (penalty)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
  (stencilWeight stencilWeight_dot stencilWeight_sq)
open Aperanton.ExactContactOfTwoDiscreteHarmonicAverages4D (normSq_bounds)
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (smear lap_translate)
open Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells
  (representation weights_sum weights_nonneg weights)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4
local notation "I" => Fin 4

variable {s t d D r : ℕ} {x : Z} {F : Forms}

theorem stencil_norm (hr : 1 ≤ r) (x : Z) (l : Plane) :
    ‖stencilWeight r l x‖ ≤ 8 / (r : ℝ) ^ 2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [stencilWeight_sq,div_pow,← pow_mul]
  exact (normSq_bounds hr).2.trans_eq (by norm_num)

theorem stencil_support (r : ℕ) (hx : infNormZ4 x ≤ 1) (l : Plane) :
    InBox (2 * r + 1) (stencilWeight r l x) := by
  intro p hp
  rw [← basis_dot,stencilWeight,inner_sum]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have h : (x + y,l) ≠ p := by
    rintro rfl
    have hn := norm_add x y
    have hh := (mem_boxZ4_iff _ _).mp hy
    change 2 * r + 1 < infNormZ4 (x + y) at hp
    omega
  rw [real_inner_smul_right,basis_dot,basis_apply,ite_eq_right (Ne.symm h),mul_zero]

theorem stencil_eval (hr : 1 ≤ r) (ht : 2 * r + 1 < t)
    (hx : infNormZ4 x ≤ 1) (l : Plane) (hf : IsHarmonic t F) :
    ⟪stencilWeight r l x,F⟫ = ⟪basis (x,l),F⟫ := by
  let f (y : Z) := val F l.1.1 l.1.2 (x + y)
  have h (y) (hy : y ∈ boxZ4 (2 * r)) : lapZ4 f y = 0 := by
    have hn := norm_add x y
    have hh := (mem_boxZ4_iff _ _).mp hy
    unfold f
    rw [lap_translate]
    exact harmonic_lap hf _ _ (by omega)
  have he := representation hr f
  rw [Finset.sum_eq_zero (fun y hy ↦ mul_eq_zero_of_right _ (h y hy)),sub_zero] at he
  rw [basis_dot,stencilWeight_dot]
  simpa only [f,val_plane,add_zero,smear] using he.symm

theorem stencil_projection (hr : 1 ≤ r) (ht : 2 * r + 1 < t)
    (hx : infNormZ4 x ≤ 1) (l : Plane) (Y : Forms) :
    ⟪harmonic t (stencilWeight r l x),Y⟫ = ⟪harmonic t (basis (x,l)),Y⟫ := by
  rw [harmonic_symm,harmonic_symm t (basis _)]
  exact stencil_eval hr ht hx l (harmonic_mem t Y)

def sampling (r D : ℕ) := 4 * (1632 * (4 * (r : ℝ) + 6) / (D : ℝ) ^ 3)

theorem evaluation_average (hr : 1 ≤ r) (hD : 1 ≤ D) (ht : 4 * r + 8 * D + 6 ≤ 2 * t)
    (hx : infNormZ4 x ≤ 1) (l : Plane) (hf : IsHarmonic (2 * t) F) :
    |⟪stencilWeight r l x,restrict F⟫ - 4 * F (x,l)| ≤ sampling r D * ‖F‖ := by
  have h (y) (hy : y ∈ boxZ4 (2 * r)) :
      |restrict F (x + y,l) - 4 * F (x,l)| ≤ sampling r D * ‖F‖ := by
    have hv := (mem_boxZ4_iff _ _).mp hy
    have hn := norm_add x y
    rw [sampling,mul_assoc]
    apply primal_error
    intro u v
    have h₁ := subface_size (show infNormZ4 (x + y) ≤ 2 * r + 1 by omega) u v l.1.1 l.1.2
    have h₂ (i : I) : (subface (x + y) u v l.1.1 l.1.2 i - x i).natAbs ≤ 4 * r + 6 := by
      have ha := coord h₁ i
      have hb := coord hx i
      omega
    have h₃ : 2 * (2 * r + 1) + 2 + 8 * D + 1 < 2 * t := by omega
    have e := displaced hD hf h₃ h₁ (hx.trans (by omega)) h₂ l
    push_cast at e
    exact e
  have e : ⟪stencilWeight r l x,restrict F⟫ - 4 * F (x,l) =
      ∑ y ∈ boxZ4 (2 * r), weights r y * (restrict F (x + y,l) - 4 * F (x,l)) := by
    simp only [stencilWeight_dot,smear,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
      weights_sum hr,one_mul]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum ?_)
    (le_of_eq (show (∑ y ∈ boxZ4 (2 * r), weights r y * (sampling r D * ‖F‖)) = _
      by rw [← Finset.sum_mul,weights_sum hr,one_mul])))
  intro y hy
  rw [abs_mul,abs_of_nonneg (weights_nonneg hr y)]
  exact mul_le_mul_of_nonneg_left (h y hy) (weights_nonneg hr y)

def boundaryError (s t r d : ℕ) := 8 / (r : ℝ) ^ 2 *
  (penalty s t + Real.sqrt ((faces (s + 1)).card : ℝ) * (26112 / (d : ℝ) ^ 3))

theorem projected_average (hr : 1 ≤ r) (hd : 1 ≤ d) (hs : 8 ≤ s)
    (hm : 2 * (2 * r + 1) + 2 ≤ s) (ht : s + 4 * d + 3 ≤ t)
    (hx : infNormZ4 x ≤ 1) (l : Plane) (hf : IsHarmonic (2 * t) F) :
    |⟪stencilWeight r l x,restrict F⟫ - ⟪harmonic t (basis (x,l)),restrict F⟫| ≤
      boundaryError s t r d * ‖F‖ := by
  have hh := MovingTheBoundaryOfTheLatticeHarmonicProjection4D.compare hs (show s ≤ t by omega)
    (stencil_support r hx l) hm (restrict_closed hf.1) (cropped_orthogonal hf.2 (by omega))
    (show 0 ≤ 26112 / (d : ℝ) ^ 3 * ‖F‖ by positivity) (local_comparison hd hf ht)
  rw [stencil_projection hr (by omega) hx] at hh
  have hp : 0 ≤ penalty s t := Real.sqrt_nonneg _
  refine hh.trans ((mul_le_mul (stencil_norm hr x l)
    (add_le_add (mul_le_mul_of_nonneg_left (restrict_norm F) hp) le_rfl)
    (by positivity) (by positivity)).trans_eq ?_)
  unfold boundaryError
  ring

theorem compare_evaluation (hr : 1 ≤ r) (hd : 1 ≤ d) (hD : 1 ≤ D) (hs : 8 ≤ s)
    (hm : 2 * (2 * r + 1) + 2 ≤ s) (ht : s + 4 * d + 3 ≤ t)
    (hw : 4 * r + 8 * D + 6 ≤ 2 * t) (p : Face) (hp : infNormZ4 p.1 ≤ 1)
    (hf : IsHarmonic (2 * t) F) :
    |4 * F p - ⟪harmonic t (basis p),restrict F⟫| ≤
      (sampling r D + boundaryError s t r d) * ‖F‖ := by
  rcases p with ⟨x,l⟩
  rw [add_mul]
  refine (abs_sub_le _ ⟪stencilWeight r l x,restrict F⟫ _).trans (add_le_add ?_
    (projected_average hr hd hs hm ht hp l hf))
  rw [abs_sub_comm]
  exact evaluation_average hr hD hw hp l hf

end
end Aperanton.ComparingEvaluationOfHarmonicTwoFormsAtDoubledRadii4D
