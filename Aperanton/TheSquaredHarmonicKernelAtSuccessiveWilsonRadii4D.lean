/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D
import Aperanton.SummableDyadicErrorForCentralHarmonicEvaluations4D
import Aperanton.ComparingSquaredGramSumsOfLatticeForms

/-!
# Dyadic comparison for the lattice kernel of the Wilson cube

Apply the same dyadic averaging to the harmonic extension of every
linear combination of the twenty-four incidences of the cube. The
Gram comparison bounds the difference of the squared kernel sums
with exactly the factor 256. The scaled sum is bounded below by the
diagonal contribution of any one incidence. These statements hold
on the integer lattice independently of the Wilson coupling.
-/

namespace Aperanton.TheSquaredHarmonicKernelAtSuccessiveWilsonRadii4D

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D (offset_bound)
open Aperanton.ContinuumO4Restoration4D (CubeFace4D card_cubeFace4D)
open Aperanton.RemovingInteriorCurlsFromTheConditionalWilsonPair4D (index)
open Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D (kernel kernelEnergy)
open Aperanton.InteriorEvaluationOfALatticeHarmonicTwoForm4D (diagonal_floor)
open Aperanton.DyadicAveragesPreservingClosedAndCoclosedLatticeForms4D (restrict restrict_norm)
open Aperanton.SummableDyadicErrorForCentralHarmonicEvaluations4D
open Aperanton.ComparingSquaredGramSumsOfLatticeForms
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {t n : ℕ}

def coarse (t : ℕ) (p : CubeFace4D) := harmonic t (basis (index p))
def fine (t : ℕ) (p : CubeFace4D) := (4 : ℝ) • coarse (2 * t) p

theorem central (p : CubeFace4D) : infNormZ4 (index p).1 ≤ 1 :=
  offset_bound p

theorem inside (t : ℕ) (c : CubeFace4D → ℝ) : IsHarmonic (2 * t) (linear (fine t) c) := by
  constructor
  · exact closedForms.sum_mem fun i _ ↦ closedForms.smul_mem _
      (closedForms.smul_mem _ (harmonic_mem (2 * t) (basis (index i))).1)
  exact (insideSpace (2 * t))ᗮ.sum_mem fun i _ ↦ (insideSpace (2 * t))ᗮ.smul_mem _
    ((insideSpace (2 * t))ᗮ.smul_mem _ (harmonic_mem (2 * t) (basis (index i))).2)

theorem approx (h : shells n t) :
    Approx (fine t) (coarse t) (evaluationConstant / (n : ℝ) ^ 65) := by
  intro c
  refine ⟨restrict (linear (fine t) c),restrict_norm _,?_⟩
  intro i
  have hF := inside t c
  rw [fine,real_inner_smul_left,coarse,harmonic_eq hF,basis_dot]
  exact normalized h (central i) hF

theorem coarse_dot (t : ℕ) (p q : CubeFace4D) :
    ⟪coarse t q,coarse t p⟫ = kernel t (index p) (index q) := by
  unfold coarse kernel
  rw [harmonic_eq (harmonic_mem t _),basis_dot]

theorem mixed_coarse (t : ℕ) : mixed (coarse t) (coarse t) = 1536 * kernelEnergy t := by
  simp only [mixed,coarse_dot,← sq,kernelEnergy]
  ring

theorem mixed_fine (t : ℕ) : mixed (fine t) (fine t) = 256 * (1536 * kernelEnergy (2 * t)) := by
  rw [← mixed_coarse]
  unfold mixed
  simp only [fine,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
  ring

def coeff := 4 * (24 : ℝ) ^ 2 * evaluationConstant * 32 ^ 3 / 1536

theorem coeff_nonneg : 0 ≤ coeff := by
  have h := evaluationConstant_pos
  unfold coeff
  positivity

theorem kernel_increment (h : shells n t) :
    256 * kernelEnergy (2 * t) - kernelEnergy t ≤ coeff / (n : ℝ) ^ 257 := by
  have hn := h.1
  have hu (i) : ‖fine t i‖ ≤ 32 / (n : ℝ) ^ 64 := by
    rw [fine,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact (mul_le_mul_of_nonneg_left (doubled h (central i)) (by norm_num :
      (0 : ℝ) ≤ 4)).trans_eq (by ring)
  have hv (i) : ‖coarse t i‖ ≤ 32 / (n : ℝ) ^ 64 :=
    (central_norm h (central i)).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hk := square_bound (div_nonneg evaluationConstant_pos.le (by positivity))
    (by positivity) hu hv (approx h)
  rw [mixed_fine,mixed_coarse,card_cubeFace4D] at hk
  have he : 4 * ((24 : ℕ) : ℝ) ^ 2 * (evaluationConstant / (n : ℝ) ^ 65) *
      (32 / (n : ℝ) ^ 64) ^ 3 = 1536 * (coeff / (n : ℝ) ^ 257) := by
    unfold coeff
    push_cast
    field_simp
  rw [he] at hk
  linarith only [hk]

def scaled (t : ℕ) := (t : ℝ) ^ 8 * kernelEnergy t
def floorValue := (1536 * (1125 : ℝ) ^ 4)⁻¹
def growth := cap ^ 8 * coeff

theorem floorValue_pos : 0 < floorValue := by unfold floorValue; positivity

theorem growth_nonneg : 0 ≤ growth := mul_nonneg (pow_nonneg cap_pos.le _) coeff_nonneg

theorem scaled_floor (ht : 1 ≤ t) : floorValue ≤ scaled t := by
  obtain ⟨p⟩ : Nonempty CubeFace4D := Fintype.card_pos_iff.mp (by rw [card_cubeFace4D]; decide)
  have hh : 1 ≤ (1125 * (t : ℝ) ^ 2) ^ 2 * kernel t (index p) (index p) :=
    diagonal_floor ht ((central p).trans (by omega : 1 ≤ t + 1)) (index p).2
  have h₁ := pow_le_pow_left₀ zero_le_one hh 2
  rw [one_pow,mul_pow] at h₁
  have h₂ : kernel t (index p) (index p) ^ 2 ≤
      ∑ q : CubeFace4D, ∑ u : CubeFace4D, kernel t (index u) (index q) ^ 2 := by
    have hp : kernel t (index p) (index p) ^ 2 ≤
        ∑ u : CubeFace4D, kernel t (index u) (index p) ^ 2 :=
      Finset.single_le_sum (f := fun u ↦ kernel t (index u) (index p) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
    exact hp.trans (Finset.single_le_sum (f := fun q ↦ ∑ u : CubeFace4D,
      kernel t (index u) (index q) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p))
  have hu := h₁.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
  unfold floorValue scaled kernelEnergy
  linarith only [hu]

theorem scaled_increment (h : shells n t) :
    scaled (2 * t) - scaled t ≤ growth / n := by
  have hn := h.1
  have hp := div_nonneg coeff_nonneg (pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ _) 257)
  have h₁ := mul_le_mul_of_nonneg_left (kernel_increment h)
    (pow_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ _) 8)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h.2.2 8) hp
  have he : (cap * (n : ℝ) ^ 32) ^ 8 * (coeff / (n : ℝ) ^ 257) = growth / n := by
    unfold growth
    field_simp
  rw [he] at h₂
  unfold scaled
  push_cast
  linarith only [h₁,h₂]

theorem dyadic_increment (k : ℕ) (hk : 5 ≤ k) :
    scaled (2 ^ (k + 1)) - scaled (2 ^ k) ≤ growth / base k := by
  rw [pow_succ']
  exact scaled_increment (dyadic k hk)


end
end Aperanton.TheSquaredHarmonicKernelAtSuccessiveWilsonRadii4D
