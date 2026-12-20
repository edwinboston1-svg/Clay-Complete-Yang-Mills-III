/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SU2StapledNormalizer4D
import Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

/-!
# Variable sharpness in the stapled one-loop determinant

The radius jet is the square root at one of the product of the two mean
phases. Its quadratic coefficient is minus half the variance of the 192
first phase coefficients. This term enters the determinant of the coarse
penalty and is subtracted once in the Schur identity.
-/
open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D
open Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

namespace Aperanton.VariableSharpnessOfTheStapledJet4D
set_option autoImplicit false
noncomputable section

section Schur

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {F : Type*} [Field F] [CharZero F]

/-- Two Schur complements of the same quadratic form over the jet ring.
The penalty D may have a linear term and need not be diagonal. -/
theorem telescope_variable_sharpness (H : Matrix n n (Jet2 F)) (P : Matrix m n (Jet2 F))
    (Pd : Matrix n m (Jet2 F)) (D : Matrix m m (Jet2 F))
    (hH : det (H.map Jet2.c0) ≠ 0) (hD : det (D.map Jet2.c0) ≠ 0)
    (hR : det ((H + Pd * D * P).map Jet2.c0) ≠ 0) :
    let R := H + Pd * D * P
    logDetJet2 H = logDetJet2 R + logDetJet2 (D - D * P * R⁻¹ * (Pd * D))
      - logDetJet2 D := by
  intro R
  have he : R - Pd * D * D⁻¹ * (D * P) = H := by
    rw [Matrix.mul_assoc Pd D D⁻¹, Matrix.mul_nonsing_inv D (isUnit_det_of_c0 D hD),
      Matrix.mul_one, ← Matrix.mul_assoc]
    exact add_sub_cancel_right _ _
  have hdet := det_fromBlocks_jet₂₂ R (Pd * D) (D * P) D hD
  rw [he] at hdet
  have hM : det ((Matrix.fromBlocks R (Pd * D) (D * P) D).map Jet2.c0) ≠ 0 := by
    rw [← det_c0, hdet, Jet2.mul_c0, det_c0, det_c0]
    exact mul_ne_zero hD hH
  have h := logDetJet2_fromBlocks₂₂ R (Pd * D) (D * P) D hD hM
  rw [he, logDetJet2_fromBlocks R (Pd * D) (D * P) D hR hM] at h
  rw [h, add_sub_cancel_left]

/-- At zero amplitude the coercivity test only sees the value of D.
Both Schur blocks remain invertible for the next step. -/
theorem positive_step (H : Matrix n n (Jet2 ℂ)) (P : Matrix m n (Jet2 ℂ))
    (D : Matrix m m (Jet2 ℂ)) {a : ℝ} (ha : 0 < a)
    (hD : D.map Jet2.c0 = (a : ℂ) • (1 : Matrix m m ℂ))
    (hH : PosRe (H.map Jet2.c0)) :
    let R := H + jetAdjoint P * D * P
    let S := D - D * P * R⁻¹ * (jetAdjoint P * D)
    PosRe (R.map Jet2.c0) ∧ PosRe (S.map Jet2.c0) ∧
      logDetJet2 H = logDetJet2 R + logDetJet2 S - logDetJet2 D := by
  intro R S
  have hr : R.map Jet2.c0 = rungOp (H.map Jet2.c0) (P.map Jet2.c0) a := by
    unfold R rungOp
    rw [map_c0_add, map_c0_mul, map_c0_mul, map_c0_jetAdjoint, hD, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul]
  have hp : PosRe (R.map Jet2.c0) := by
    rw [hr]
    exact posRe_add_smul _ _ ha.le hH
  have hd : det (D.map Jet2.c0) ≠ 0 := by
    rw [hD, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne')
  have hs : S.map Jet2.c0 = coarseOp (H.map Jet2.c0) (P.map Jet2.c0) a := by
    unfold S coarseOp
    simp only [map_c0_sub, map_c0_mul, map_c0_inv R (det_ne_zero_of_posRe hp), hD, hr,
      map_c0_jetAdjoint, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, pow_two]
  exact ⟨hp, by rw [hs]; exact posRe_coarseOp _ _ ha hH,
    telescope_variable_sharpness H P (jetAdjoint P) D (det_ne_zero_of_posRe hH) hd
      (det_ne_zero_of_posRe hp)⟩

end Schur

section Phase

private lemma factor_pure {N : ℕ} (b : Bool) (ν : Fin 4) (x : Fin N) :
    (hlfFac b ν x).c1.re = 0 := by
  have hc : (cos2 (complexPhases N) x.val).im = 0 := by
    simp [cos2, complexPhases]
  unfold hlfFac
  split_ifs
  · cases b <;> simp [jexp_false_c1, jexp_true_c1, hc]
  · simp

private lemma walk_pure {N : ℕ} (l : List (Fin 4 × Bool)) (x : Fin N)
    (w : Jet2 ℂ) (hw : w.c0 = 1) (hw' : w.c1.re = 0) :
    (walkEnd inx ipv (hlfFac true) (hlfFac false) l x w).2.c1.re = 0 := by
  induction l generalizing x w with
  | nil => exact hw'
  | cons s t ih =>
    simp only [walkEnd]
    split_ifs <;> apply ih <;> simp [hw, hw', hlfFac_c0, factor_pure]

variable (M : ℕ) (μ : Fin 4) (X : Fin M)

private lemma phase_conj (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    (pathHalfM M μ X η σ).c1 = starRingEnd ℂ (pathHalfP M μ X η σ).c1 := by
  have h := congrArg Jet2.c1 (pathHalfP_mul_pathHalfM M μ X η σ)
  simp only [Jet2.mul_c1, pathHalfP_c0, pathHalfM_c0, one_mul, mul_one, Jet2.one_c1] at h
  have hr : (pathHalfP M μ X η σ).c1.re = 0 :=
    walk_pure _ (dblPos X) 1 rfl rfl
  rw [eq_neg_of_add_eq_zero_left h]
  apply Complex.ext <;> simp [hr]

private lemma mean_conj :
    (halfMeanM M μ X).c1 = starRingEnd ℂ (halfMeanP M μ X).c1 := by
  simp [halfMeanP, halfMeanM, avg, Jet2.sum_c1, phase_conj, map_ofNat]

/-- Empirical variance in the two-dimensional carrier, with the original
eight wires and all orders of the four coordinate directions. -/
def phaseVariance : ℝ :=
  1 / 192 * ∑ η ∈ wires μ, ∑ σ : Equiv.Perm (Fin 4),
    Complex.normSq ((pathHalfP M μ X η σ).c1 - (halfMeanP M μ X).c1)

theorem phaseVariance_nonneg : 0 ≤ phaseVariance M μ X :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)

private lemma phase_covariance :
    avg μ (fun η σ ↦ (pathHalfP M μ X η σ - halfMeanP M μ X) *
      (pathHalfM M μ X η σ - halfMeanM M μ X)) =
        1 - halfMeanP M μ X * halfMeanM M μ X := by
  let A := halfMeanP M μ X
  let B := halfMeanM M μ X
  have he : avg μ (fun η σ ↦ (pathHalfP M μ X η σ - A) * (pathHalfM M μ X η σ - B)) =
      avg μ (fun η σ ↦ 1 * (1 + A * B) + (-1) *
        (B * pathHalfP M μ X η σ + A * pathHalfM M μ X η σ)) := by
    refine avg_congr μ fun η _ σ ↦ ?_
    linear_combination pathHalfP_mul_pathHalfM M μ X η σ
  rw [he, avg_add_mul, avg_const, avg_add_mul]
  change 1 * (1 + A * B) + -1 * (B * A + A * B) = 1 - A * B
  ring

/-- The modulus jet normalized to one at zero amplitude. -/
def radiusJet : Jet2 ℂ := ⟨1, 0, -(phaseVariance M μ X : ℂ) / 2⟩

/-- The coefficient of the modulus is obtained by multiplying the actual
phase means, using the reciprocal identity separately on each path. -/
theorem radiusJet_sq :
    radiusJet M μ X * radiusJet M μ X = halfMeanP M μ X * halfMeanM M μ X := by
  let f := fun η σ ↦ (pathHalfP M μ X η σ - halfMeanP M μ X) *
    (pathHalfM M μ X η σ - halfMeanM M μ X)
  have hf : avg μ f = 1 - halfMeanP M μ X * halfMeanM M μ X := phase_covariance M μ X
  have hc (η σ) : (f η σ).c0 = 0 ∧ (f η σ).c1 = 0 ∧
      (f η σ).c2 = (Complex.normSq ((pathHalfP M μ X η σ).c1 -
        (halfMeanP M μ X).c1) : ℂ) := by
    simp only [f, Jet2.mul_c0, Jet2.mul_c1, Jet2.mul_c2, Jet2.sub_c0, Jet2.sub_c1,
      pathHalfP_c0, pathHalfM_c0, halfMeanP_c0, halfMeanM_c0, sub_self, zero_mul,
      mul_zero, zero_add, add_zero, phase_conj, mean_conj, ← map_sub, Complex.mul_conj]
    exact ⟨trivial, trivial, trivial⟩
  have h0 (η σ) := (hc η σ).1
  have h1 (η σ) := (hc η σ).2.1
  have h2 (η σ) := (hc η σ).2.2
  rw [← sub_sub_cancel 1 (halfMeanP M μ X * halfMeanM M μ X), ← hf]
  apply Jet2.ext <;> simp [radiusJet, phaseVariance, avg, Jet2.sum_c0, Jet2.sum_c1,
    Jet2.sum_c2, h0, h1, h2]

end Phase

section Staple

variable (M : ℕ)

/-- The three jet coefficients of the diagonal radius matrix. -/
def radii : Matrix (Idx M) (Idx M) (Jet2 ℂ) :=
  Matrix.diagonal (fun i ↦ radiusJet M i.1 i.2)

def penalty (a : ℝ) : Matrix (Idx M) (Idx M) (Jet2 ℂ) :=
  constHom (a : ℂ) • radii M

theorem radii_c0 : (radii M).map Jet2.c0 = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [radii, radiusJet]
  · simp [radii, h]

theorem penalty_c0 (a : ℝ) :
    (penalty M a).map Jet2.c0 = (a : ℂ) • (1 : Matrix (Idx M) (Idx M) ℂ) := by
  rw [penalty, map_c0_constHom_smul, radii_c0]

def correction : ℝ := (∑ i : Idx M, phaseVariance M i.1 i.2) / 2

theorem correction_nonneg : 0 ≤ correction M :=
  div_nonneg (sum_nonneg fun i _ ↦ phaseVariance_nonneg M i.1 i.2) (by norm_num)

/-- The term carried by D has the opposite sign from the correction to
the sum of the two Schur coefficients. -/
theorem penalty_logDet {a : ℝ} (ha : 0 < a) :
    logDetJet2 (penalty M a) = -(correction M : ℂ) := by
  have hd : det ((radii M).map Jet2.c0) ≠ 0 := by rw [radii_c0, det_one]; exact one_ne_zero
  have h1 : (radii M).map Jet2.c1 = 0 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [radii, radiusJet]
    · simp [radii, h]
  rw [penalty, logDetJet2_constHom_smul (Complex.ofReal_ne_zero.mpr ha.ne') _ hd]
  unfold logDetJet2
  rw [radii_c0, h1]
  simp [Matrix.trace, radii, radiusJet, correction, Finset.sum_div, neg_div, Finset.sum_neg_distrib]

/-- On the actual eight aliases of the vector operator the coarse
form stays positive at zero amplitude. Its log determinant and the
rung's log determinant together require the variance correction. -/
theorem stapled_vector_step (hM : 2 ≤ M) (c s : Bool) (n2 n3 n4 : ℕ)
    {a : ℝ} (ha : 0 < a) :
    let T := aliasTriple M n2 n3 n4
    let B := fun k ↦ vecOp (complexPhases (2 * M)) (2 * M) c s (T k).1 (T k).2.1 (T k).2.2
    let P := stapledP M c n2 n3 n4
    let D := penalty M a
    let R := Matrix.blockDiagonal B + jetAdjoint P * D * P
    let S := D - D * P * R⁻¹ * (jetAdjoint P * D)
    PosRe (R.map Jet2.c0) ∧ PosRe (S.map Jet2.c0) ∧
      ∑ k : Fin 8, logDetJet2 (B k) = logDetJet2 R + logDetJet2 S + (correction M : ℂ) := by
  intro T B P D R S
  have hN : 3 ≤ 2 * M := by omega
  have hH : PosRe ((Matrix.blockDiagonal B).map Jet2.c0) :=
    posRe_blockDiagonal_vecOp_c0 (2 * M) hN c s T
  obtain ⟨hr, hs, he⟩ := positive_step _ P D ha (penalty_c0 M a) hH
  refine ⟨hr, hs, ?_⟩
  rw [← logDetJet2_blockDiagonal B fun k ↦ vecOp_det_c0_ne_zero (2 * M) hN c s
    (T k).1 (T k).2.1 (T k).2.2, he, show logDetJet2 D = _ from penalty_logDet M ha,
    sub_neg_eq_add]

end Staple

open Aperanton.SU2StapledNormalizer4D

/-- Evaluate the radial jet in the squared amplitude u. -/
def radialHeight (M : ℕ) (a u : ℝ) : ℝ :=
  ∑ i : Idx M, peak (a * (1 - u * (phaseVariance M i.1 i.2 / 2)))

/-- For the three real color directions the leading Haar response is
exactly 3/2 times the penalty coefficient. After this subtraction the
first inverse-sharpness term and its remainder both scale with the
computed phase variance. -/
theorem radial_cancellation (M : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    ∃ k : ℝ, HasDerivAt (radialHeight M a)
        (3 / 2 * (logDetJet2 (penalty M a)).re + k) 0 ∧
      |k - 3 / (16 * a) * correction M| ≤ 5 / (16 * a ^ 2) * correction M := by
  obtain ⟨c, hc, hb⟩ := radial_response ha
  have hd : HasDerivAt (fun r : ℝ ↦ peak (a * r)) (c + 3 / 2) 1 := by
    have h := hc.fun_add ((Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).const_mul (3 / 2))
    simpa only [sub_add_cancel, inv_one, mul_one] using h
  let v := fun i : Idx M ↦ phaseVariance M i.1 i.2 / 2
  have hi (i : Idx M) : HasDerivAt (fun u : ℝ ↦ peak (a * (1 - u * v i)))
      ((c + 3 / 2) * -(v i)) 0 := by
    have h : HasDerivAt (fun u : ℝ ↦ 1 - u * v i) (-(v i)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_sub 1
    have h' : HasDerivAt (fun r : ℝ ↦ peak (a * r)) (c + 3 / 2) (1 - 0 * v i) := by
      simpa using hd
    exact h'.comp 0 h
  refine ⟨-c * correction M, ?_, ?_⟩
  · have hsum : ∑ i, v i = correction M := by simp only [v, correction, Finset.sum_div]
    rw [penalty_logDet M (zero_lt_one.trans_le ha), Complex.neg_re, Complex.ofReal_re]
    refine (HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) ↦ hi i)).congr_deriv ?_
    rw [← Finset.mul_sum, Finset.sum_neg_distrib, hsum]
    ring
  · rw [← sub_mul, show -c - 3 / (16 * a) = -(c + 3 / (16 * a)) by ring, abs_mul, abs_neg,
      abs_of_nonneg (correction_nonneg M)]
    exact mul_le_mul_of_nonneg_right hb (correction_nonneg M)

section Strict

private lemma first_cos_ne (M : ℕ) (hM : 2 ≤ M) :
    cos2 (complexPhases (2 * M)) 0 ≠ cos2 (complexPhases (2 * M)) 1 := by
  let D := complexPhases (2 * M)
  have L : D.Law (2 * M) := complexPhases_law _ (by omega)
  intro he
  change cos2 D 0 = cos2 D 1 at he
  unfold cos2 at he
  rw [Nat.mul_zero, L.e_zero, map_one] at he
  have hz : (D.e (2 * 1) - 1) ^ 2 = 0 := by
    linear_combination -(D.e (2 * 1)) * he - L.e_cj (2 * 1)
  have h := L.prim 1 (sub_eq_zero.mp (sq_eq_zero_iff.mp hz))
  have := Nat.le_of_dvd (by decide : 0 < 1) h
  omega

private def straight (_ : Fin 4) := false
private def shifted (ν : Fin 4) := decide (ν = 0)

private lemma different_wires (M : ℕ) (hM : 2 ≤ M) :
    let X : Fin M := ⟨0, by omega⟩
    (pathHalfP M 1 X straight 1).c1 ≠ (pathHalfP M 1 X shifted 1).c1 := by
  intro X
  have hw : stapledWalk 1 straight 1 = [(1, false), (1, false)] := by decide
  have ht : stapledWalk 1 shifted 1 = [(0, false), (1, false), (1, false), (0, true)] :=
    by decide
  have hx : (dblPos X).val = 0 := rfl
  have hy : (nxt0 (dblPos X)).val = 1 := by
    change ((dblPos X).val + 1) % (2 * M) = 1
    rw [hx, Nat.mod_eq_of_lt (by omega)]
  intro he
  simp [pathHalfP, hw, ht, walkEnd, inx, hlfFac, jexp_c0, jexp_true_c1, hx, hy] at he
  apply first_cos_ne M hM
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination -he / 4

/-- Two explicitly chosen wires give distinct first coefficients at
the first site. Thus the variance term is strictly present. -/
theorem correction_pos (M : ℕ) (hM : 2 ≤ M) : 0 < correction M := by
  let X : Fin M := ⟨0, by omega⟩
  have hw : ∃ η ∈ wires 1, (pathHalfP M 1 X η 1).c1 ≠ (halfMeanP M 1 X).c1 := by
    by_cases h : (pathHalfP M 1 X straight 1).c1 = (halfMeanP M 1 X).c1
    · exact ⟨shifted, by decide, fun he ↦ different_wires M hM (h.trans he.symm)⟩
    · exact ⟨straight, by decide, h⟩
  obtain ⟨η,hη,hn⟩ := hw
  have hp : 0 < phaseVariance M 1 X := by
    unfold phaseVariance
    refine mul_pos (by norm_num) (sum_pos'
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) ⟨η, hη, ?_⟩)
    exact sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
      ⟨1, mem_univ _, Complex.normSq_pos.mpr (sub_ne_zero.mpr hn)⟩
  exact div_pos (sum_pos' (fun i _ ↦ phaseVariance_nonneg M i.1 i.2)
    ⟨(1, X), mem_univ _, hp⟩) (by norm_num)

end Strict

/-- Above sharpness 5/3 the signed remainder after Gaussian subtraction
is strictly positive at every size of the one-loop calculation. -/
theorem radial_residual_pos (M : ℕ) (hM : 2 ≤ M) {a : ℝ} (ha : 5 / 3 < a) :
    3 / 2 * (logDetJet2 (penalty M a)).re < deriv (radialHeight M a) 0 := by
  obtain ⟨k, hk, hb⟩ := radial_cancellation M (a := a) (by linarith)
  have he : 5 / (16 * a ^ 2) < 3 / (16 * a) := by
    have hp : 0 < a := by linarith
    field_simp
    linarith
  rw [hk.deriv]
  linarith [(abs_le.mp hb).1, mul_lt_mul_of_pos_right he (correction_pos M hM)]

end
end Aperanton.VariableSharpnessOfTheStapledJet4D
