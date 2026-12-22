/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FirstAndSecondWilsonVerticesAsPhaseFunctionsOfSixVariables4D

/-!
# The vertex estimates on the polydisk

At the trivial phase tuple the entire linear vertex cancels.
The error of doubling that vertex is quadratic. The change
of each second vertex has a first-order bound.
-/
namespace Aperanton.UniformFirstAndSecondDispersionEstimatesForTheWilsonVertices4D

open Finset Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.QuadraticDoublingRemainderForWilsonPhaseProducts4D
open Aperanton.AConjugationStableRingOfWilsonPhaseFunctionsWithQuadraticError4D
open Aperanton.TheWilsonStencilBetweenTwoIndependentPhasesOverAnyCoefficientRing4D
open Aperanton.FirstAndSecondWilsonVerticesAsPhaseFunctionsOfSixVariables4D

set_option autoImplicit false
noncomputable section

def identityPhases : Phases ℂ where
  e _ := 1
  ii := Complex.I
  cj := starRingEnd ℂ

theorem at_identity (c s : Bool) (μ ν : Fin 4) (a b : ℂ) :
    value c s μ ν a b 1 =
      symK identityPhases (vecTerms identityPhases c s 1 1 1 a b)
        0 (unitPol μ) 0 (unitPol ν) := by
  rw [← physical_symbol]
  rfl

set_option maxHeartbeats 1200000 in
-- The four spin and colour choices each expand the full vector stencil at the unit tuple.
theorem first_zero (c s : Bool) (μ ν : Fin 4) :
    atPoint 1 (firstVertex c s μ ν) = 0 := by
  have h := (vecTerms_isQuad identityPhases c s 1 1 1 0 (unitPol μ) 0 (unitPol ν)).h1
    1 1 (map_one _) (map_one _)
  simp only [one_mul] at h
  rw [eval_first, Pi.one_apply, one_mul, at_identity, at_identity, ← h]
  cases c <;> cases s <;>
    simp [symK, symJ, vecTerms, vecTermsCore, spinTerms, pairs4, stF12, stU1, stU2,
      stU3, stU4, stF1, stF2, stF34, stG, jexp, dbl, ph, identityPhases]

theorem enlarge {ρ A B : ℝ} {a x y : ℂ} (h : Control ρ A a x y)
    (hρ : 0 ≤ ρ) (hab : A ≤ B) : Control ρ B a x y :=
  ⟨h.nonneg.trans hab, h.base.trans hab, h.point.trans hab, h.squared.trans hab,
    h.first.trans (mul_le_mul_of_nonneg_right hab hρ),
    h.double.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hab (by norm_num)) hρ),
    h.error.trans (mul_le_mul_of_nonneg_right hab (sq_nonneg _))⟩

theorem finite_controls {κ : Type*} [Finite κ] (F : κ → Coefficient) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : κ) (x : Point) (ρ : ℝ), ClosedAt x ρ →
      Control ρ C (atPoint 1 (F k)) (atPoint x (F k)) (atPoint (fun i ↦ x i ^ 2) (F k)) := by
  classical
  let := Fintype.ofFinite κ
  choose A hA ha using fun k ↦ evaluation_bounds (F k)
  exact ⟨∑ k, A k, sum_nonneg fun k _ ↦ hA k, fun k x ρ hx ↦
    enlarge (ha k x ρ hx) hx.1 (single_le_sum (fun j _ ↦ hA j) (mem_univ k))⟩

def vOne (c s : Bool) (μ ν : Fin 4) (x : Point) := atPoint x (firstVertex c s μ ν)
def vTwo (c s : Bool) (μ ν : Fin 4) (m : Bool) (x : Point) :=
  atPoint x (secondVertex c s μ ν m)

theorem first_estimates :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c s : Bool) (μ ν : Fin 4) (x : Point) (ρ : ℝ), ClosedAt x ρ →
      ‖vOne c s μ ν x‖ ≤ C * ρ ∧
      ‖vOne c s μ ν (fun i ↦ x i ^ 2) - 2 * vOne c s μ ν x‖ ≤ C * ρ ^ 2 := by
  obtain ⟨C, hC, h⟩ := finite_controls (fun k : Bool × Bool × Fin 4 × Fin 4 ↦
    firstVertex k.1 k.2.1 k.2.2.1 k.2.2.2)
  refine ⟨C, hC, fun c s μ ν x ρ hx ↦ ?_⟩
  have he := h (c, s, μ, ν) x ρ hx
  simp only [first_zero] at he
  exact ⟨by simpa only [vOne, sub_zero] using he.first,
    by simpa only [vOne, add_zero] using he.error⟩

theorem second_estimates :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c s m : Bool) (μ ν : Fin 4) (x : Point) (ρ : ℝ), ClosedAt x ρ →
      ‖vTwo c s μ ν m x‖ ≤ C ∧
      ‖vTwo c s μ ν m (fun i ↦ x i ^ 2) - vTwo c s μ ν m x‖ ≤ 3 * C * ρ := by
  obtain ⟨C, hC, h⟩ := finite_controls (fun k : Bool × Bool × Bool × Fin 4 × Fin 4 ↦
    secondVertex k.1 k.2.1 k.2.2.2.1 k.2.2.2.2 k.2.2.1)
  refine ⟨C, hC, fun c s m μ ν x ρ hx ↦ ?_⟩
  have he := h (c, s, m, μ, ν) x ρ hx
  refine ⟨he.point, ?_⟩
  rw [← sub_sub_sub_cancel_right (vTwo c s μ ν m _) (vTwo c s μ ν m x) (vTwo c s μ ν m 1)]
  exact (norm_sub_le _ _).trans ((add_le_add he.double he.first).trans_eq (by ring))

end
end Aperanton.UniformFirstAndSecondDispersionEstimatesForTheWilsonVertices4D
