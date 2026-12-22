/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SplitOfTheDeterminantOfTheBlockHessianIntoTracesASumOverSetsOfSitesAndARemainder4D
import Aperanton.ToronRigidityAndGraphCombesThomas4D

/-!
# The decay of the kernel of the determinant split for a pair of banded coercive matrices

`posDef_logDet_polymer_split` writes the determinant of a pair `H₀`, `H` as traces, a sum over
sets of sites and a remainder, and asks the decay

    |Y (x, a) (y, b)| ≤ η_ct · exp(-κ · dist(x, y)),        Y = H₀⁻¹ (H - H₀),

of the kernel. This module proves that decay from the range of the two matrices.

* `abs_entry_le_of_abs_form_le`: a symmetric matrix whose form is at most `c |v|²` in absolute
  value has every entry at most `c` in absolute value.
* `inv_mul_sub_entry_decay`: for symmetric `H₀`, `H` on an index set with a pseudometric, with
  `δ |v|² ≤ vᵀH₀v ≤ c_hi |v|²`, the forms within a factor `1 ± η`, both matrices zero at distance
  above `R`, at most `N_r` indices within `R` of an index, and a rate `γ ≥ 0` with
  `(exp(γ R) - 1) N_r c_hi ≤ δ / 2`:
  `|Y k l| ≤ (2 / δ) N_r η c_hi exp(γ R) exp(-γ dist(k, l))`.
* `card_index_near_le`: with the index set enumerated by the sites of a torus and a finite fibre
  `α`, at most `|α| e^R (2 / (1 - e^(-1/4)))⁴` indices lie within `R` of an index, a number with
  no factor of the volume.
* `posDef_logDet_polymer_split_of_range`: the statements of `posDef_logDet_polymer_split` with
  the decay of the kernel drawn from the range `R` of the two matrices in the distance of the
  torus.
-/

set_option autoImplicit false

namespace Aperanton.DeterminantSplitDecay

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.ToronRigidityAndGraphCombesThomas4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.DeterminantSplit

noncomputable section

/-! ## The cyclic distance of the torus -/

private lemma torusTimeDist_self_dsk (n a : ℕ) : torusTimeDist n a a = 0 := by
  unfold torusTimeDist; rw [Nat.dist_self]; omega

private lemma torusTimeDist_comm_dsk (n a b : ℕ) :
    torusTimeDist n b a = torusTimeDist n a b := by
  unfold torusTimeDist; rw [Nat.dist_comm]

private lemma torusTimeDist_triangle_dsk {n a b c : ℕ}
    (ha : a < n) (hb : b < n) (hc : c < n) :
    torusTimeDist n a c ≤ torusTimeDist n a b + torusTimeDist n b c := by
  unfold torusTimeDist Nat.dist
  omega

private lemma torusPairDist4D_self_dsk {Nc : Fin 4 → ℕ} (x : Site4D Nc) :
    torusPairDist4D x x = 0 := by
  unfold torusPairDist4D
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun μ _ ↦ by
    rw [torusTimeDist_self_dsk])

private lemma torusPairDist4D_comm_dsk {Nc : Fin 4 → ℕ} (x y : Site4D Nc) :
    torusPairDist4D y x = torusPairDist4D x y := by
  unfold torusPairDist4D
  refine Finset.sup_congr rfl fun μ _ ↦ torusTimeDist_comm_dsk _ _ _

private lemma torusPairDist4D_triangle_dsk {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x y z : Site4D Nc) :
    torusPairDist4D x z ≤ torusPairDist4D x y + torusPairDist4D y z := by
  unfold torusPairDist4D
  refine Finset.sup_le fun μ _ ↦ ?_
  calc torusTimeDist (Nc μ) (x μ).val (z μ).val
      ≤ torusTimeDist (Nc μ) (x μ).val (y μ).val +
          torusTimeDist (Nc μ) (y μ).val (z μ).val :=
        torusTimeDist_triangle_dsk (ZMod.val_lt (x μ)) (ZMod.val_lt (y μ)) (ZMod.val_lt (z μ))
    _ ≤ torusPairDist4D x y + torusPairDist4D y z :=
        Nat.add_le_add
          (Finset.le_sup (f := fun ρ : Fin 4 ↦ torusTimeDist (Nc ρ) (x ρ).val (y ρ).val)
            (Finset.mem_univ μ))
          (Finset.le_sup (f := fun ρ : Fin 4 ↦ torusTimeDist (Nc ρ) (y ρ).val (z ρ).val)
            (Finset.mem_univ μ))

/-! ## Entries from forms -/

private lemma quadFormMat_eq_dot {J : Type*} [Fintype J] (A : Matrix J J ℝ) (v : J → ℝ) :
    quadFormMat A v = dotProduct v (A.mulVec v) := by
  unfold quadFormMat
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

private lemma single_form {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℝ)
    (p q : J) :
    dotProduct (Pi.single p (1 : ℝ)) (A.mulVec (Pi.single q 1)) = A p q := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- **Entries from the form.** A symmetric matrix `A` with `|vᵀ A v| ≤ c |v|²` for every `v` has
    `|A k l| ≤ c` at every pair of indices. -/
theorem abs_entry_le_of_abs_form_le {J : Type*} [Fintype J]
    (A : Matrix J J ℝ) (hA : A.IsSymm) {c : ℝ}
    (hform : ∀ v : J → ℝ, |dotProduct v (A.mulVec v)| ≤ c * (∑ i, v i ^ 2)) (k l : J) :
    |A k l| ≤ c := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : J → ℝ, v = Pi.single k 1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : J → ℝ, w = Pi.single l 1 := ⟨_, rfl⟩
  have hvv : dotProduct v (A.mulVec v) = A k k := by rw [hv]; exact single_form A k k
  have hvw : dotProduct v (A.mulVec w) = A k l := by rw [hv, hw]; exact single_form A k l
  have hwv : dotProduct w (A.mulVec v) = A k l := by
    rw [hv, hw, single_form A l k]
    exact hA.apply k l
  have hww : dotProduct w (A.mulVec w) = A l l := by rw [hw]; exact single_form A l l
  have hplus : dotProduct (v + w) (A.mulVec (v + w)) = A k k + 2 * A k l + A l l := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hvv, hvw, hwv, hww]
    ring
  have hminus : dotProduct (v - w) (A.mulVec (v - w)) = A k k - 2 * A k l + A l l := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hvv, hvw, hwv, hww]
    ring
  have h1 : ∑ i, v i ^ 2 = 1 := by simp [hv, Pi.single_apply]
  have h2 : ∑ i, w i ^ 2 = 1 := by simp [hw, Pi.single_apply]
  have hnorm : (∑ i, (v + w) i ^ 2) + (∑ i, (v - w) i ^ 2) = 4 := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i, (v + w) i ^ 2 + (v - w) i ^ 2 = 2 * v i ^ 2 + 2 * w i ^ 2 := fun i ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
    norm_num
  have h4 : 4 * A k l =
      dotProduct (v + w) (A.mulVec (v + w)) - dotProduct (v - w) (A.mulVec (v - w)) := by
    rw [hplus, hminus]
    ring
  have hb1 := hform (v + w)
  have hb2 := hform (v - w)
  have habs : |4 * A k l| ≤ 4 * c := by
    rw [h4, sub_eq_add_neg]
    calc |dotProduct (v + w) (A.mulVec (v + w)) + -dotProduct (v - w) (A.mulVec (v - w))|
        ≤ |dotProduct (v + w) (A.mulVec (v + w))| +
            |-dotProduct (v - w) (A.mulVec (v - w))| := abs_add_le _ _
      _ = |dotProduct (v + w) (A.mulVec (v + w))| +
            |dotProduct (v - w) (A.mulVec (v - w))| := by rw [abs_neg]
      _ ≤ c * (∑ i, (v + w) i ^ 2) + c * (∑ i, (v - w) i ^ 2) := add_le_add hb1 hb2
      _ = 4 * c := by
          rw [← mul_add, hnorm]
          ring
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at habs
  linarith

/-! ## The decay of the kernel -/

/-- **The decay of `H₀⁻¹ (H - H₀)` for a banded coercive pair.** Let `H₀`, `H` be symmetric
    matrices on an index set with a pseudometric `distFn`, with `δ |v|² ≤ vᵀH₀v ≤ c_hi |v|²`,
    `(1 - η) vᵀH₀v ≤ vᵀHv ≤ (1 + η) vᵀH₀v`, both matrices zero at distance above `R`, at most
    `N_r` indices within `R` of every index, and `γ ≥ 0` with
    `(exp(γ R) - 1) N_r c_hi ≤ δ / 2`. Then `H₀` is invertible and
    `|(H₀⁻¹ (H - H₀)) k l| ≤ (2 / δ) N_r η c_hi exp(γ R) exp(-γ distFn k l)`. -/
theorem inv_mul_sub_entry_decay {J : Type*} [Fintype J] [DecidableEq J]
    (distFn : J → J → ℝ) (hd_self : ∀ i : J, distFn i i = 0)
    (hd_symm : ∀ i j : J, distFn i j = distFn j i)
    (hd_tri : ∀ i j k : J, distFn i k ≤ distFn i j + distFn j k)
    (H₀ H : Matrix J J ℝ) (hH₀_symm : H₀.IsSymm) (hH_symm : H.IsSymm)
    {δ c_hi η R γ N_r : ℝ}
    (hδ : 0 < δ) (hchi : 0 ≤ c_hi) (hη : 0 ≤ η) (hR : 0 ≤ R) (hγ : 0 ≤ γ)
    (hlo₀ : ∀ v : J → ℝ, δ * (∑ i, v i ^ 2) ≤ dotProduct v (H₀.mulVec v))
    (hhi₀ : ∀ v : J → ℝ, dotProduct v (H₀.mulVec v) ≤ c_hi * (∑ i, v i ^ 2))
    (hform_lo : ∀ v : J → ℝ,
      (1 - η) * dotProduct v (H₀.mulVec v) ≤ dotProduct v (H.mulVec v))
    (hform_hi : ∀ v : J → ℝ,
      dotProduct v (H.mulVec v) ≤ (1 + η) * dotProduct v (H₀.mulVec v))
    (hrange₀ : ∀ i j : J, R < distFn i j → H₀ i j = 0)
    (hrange : ∀ i j : J, R < distFn i j → H i j = 0)
    (hcount : ∀ j : J, ((Finset.univ.filter fun i : J ↦ distFn i j ≤ R).card : ℝ) ≤ N_r)
    (hγ_small : (Real.exp (γ * R) - 1) * (N_r * c_hi) ≤ δ / 2) :
    IsUnit H₀.det ∧
    ∀ k l : J, |(H₀⁻¹ * (H - H₀)) k l| ≤
      (2 / δ) * (N_r * (η * c_hi)) * Real.exp (γ * R) * Real.exp (-γ * distFn k l) := by
  have hq0_nn : ∀ v : J → ℝ, 0 ≤ dotProduct v (H₀.mulVec v) := fun v ↦
    (mul_nonneg hδ.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))).trans (hlo₀ v)
  have hentry₀ : ∀ i j : J, |H₀ i j| ≤ c_hi := fun i j ↦
    abs_entry_le_of_abs_form_le H₀ hH₀_symm (fun v ↦ by
      rw [abs_of_nonneg (hq0_nn v)]
      exact hhi₀ v) i j
  have hsumind : ∀ (p : J → Prop) [DecidablePred p] (c : ℝ),
      (∑ j : J, if p j then c else 0) = ((Finset.univ.filter p).card : ℝ) * c := by
    intro p _ c
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcol : ∀ j : J, (∑ i : J, if i = j then (0 : ℝ) else |H₀ i j|) ≤ N_r * c_hi := by
    intro j
    have hpt : ∀ i : J, (if i = j then (0 : ℝ) else |H₀ i j|) ≤
        if distFn i j ≤ R then c_hi else 0 := by
      intro i
      by_cases hij : i = j
      · rw [ite_eq_left hij]
        split_ifs
        · exact hchi
        · exact le_rfl
      · rw [ite_eq_right hij]
        by_cases hd : distFn i j ≤ R
        · rw [ite_eq_left hd]
          exact hentry₀ i j
        · rw [ite_eq_right hd, hrange₀ i j (not_le.mp hd), abs_zero]
    calc (∑ i : J, if i = j then (0 : ℝ) else |H₀ i j|)
        ≤ ∑ i : J, if distFn i j ≤ R then c_hi else 0 := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = ((Finset.univ.filter fun i : J ↦ distFn i j ≤ R).card : ℝ) * c_hi := hsumind _ c_hi
      _ ≤ N_r * c_hi := mul_le_mul_of_nonneg_right (hcount j) hchi
  have hrow : ∀ i : J, (∑ j : J, if i = j then (0 : ℝ) else |H₀ i j|) ≤ N_r * c_hi := by
    intro i
    have hpt : ∀ j : J, (if i = j then (0 : ℝ) else |H₀ i j|) ≤
        if distFn j i ≤ R then c_hi else 0 := by
      intro j
      by_cases hij : i = j
      · rw [ite_eq_left hij]
        split_ifs
        · exact hchi
        · exact le_rfl
      · rw [ite_eq_right hij]
        by_cases hd : distFn j i ≤ R
        · rw [ite_eq_left hd]
          exact hentry₀ i j
        · rw [ite_eq_right hd, hrange₀ i j (by rw [hd_symm i j]; exact not_le.mp hd), abs_zero]
    calc (∑ j : J, if i = j then (0 : ℝ) else |H₀ i j|)
        ≤ ∑ j : J, if distFn j i ≤ R then c_hi else 0 := Finset.sum_le_sum fun j _ ↦ hpt j
      _ = ((Finset.univ.filter fun j : J ↦ distFn j i ≤ R).card : ℝ) * c_hi := hsumind _ c_hi
      _ ≤ N_r * c_hi := mul_le_mul_of_nonneg_right (hcount i) hchi
  obtain ⟨hunit, hinv⟩ := matrix_inv_exp_decay_of_coercive_banded distFn hd_self hd_symm hd_tri
    H₀ hδ hR hγ (fun v ↦ by rw [quadFormMat_eq_dot]; exact hlo₀ v) hrange₀ hrow hcol hγ_small
  refine ⟨hunit, fun k l ↦ ?_⟩
  have hΔ_symm : (H - H₀).IsSymm := hH_symm.sub hH₀_symm
  have hentryΔ : ∀ i j : J, |(H - H₀) i j| ≤ η * c_hi := fun i j ↦
    abs_entry_le_of_abs_form_le (H - H₀) hΔ_symm (fun v ↦ by
      rw [Matrix.sub_mulVec, dotProduct_sub]
      have h1 := hform_lo v
      have h2 := hform_hi v
      have h3 := hhi₀ v
      have h4 := hq0_nn v
      have h5 : η * dotProduct v (H₀.mulVec v) ≤ η * (c_hi * (∑ i, v i ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 hη
      rw [abs_le]
      constructor <;> nlinarith) i j
  have hT_nn : 0 ≤ (2 / δ) * Real.exp (γ * R) * Real.exp (-γ * distFn k l) * (η * c_hi) := by
    have h1 : 0 ≤ 2 / δ := by positivity
    have h2 := (Real.exp_pos (γ * R)).le
    have h3 := (Real.exp_pos (-γ * distFn k l)).le
    have h4 : 0 ≤ η * c_hi := mul_nonneg hη hchi
    positivity
  have hterm : ∀ j : J, |H₀⁻¹ k j * (H - H₀) j l| ≤
      if distFn j l ≤ R then
        (2 / δ) * Real.exp (γ * R) * Real.exp (-γ * distFn k l) * (η * c_hi) else 0 := by
    intro j
    by_cases hd : distFn j l ≤ R
    · rw [ite_eq_left hd, abs_mul]
      have hk := hinv k j
      have hexp : Real.exp (-γ * distFn k j) ≤
          Real.exp (γ * R) * Real.exp (-γ * distFn k l) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have htri := hd_tri k j l
        nlinarith
      have hk' : |H₀⁻¹ k j| ≤ (2 / δ) * (Real.exp (γ * R) * Real.exp (-γ * distFn k l)) :=
        hk.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      calc |H₀⁻¹ k j| * |(H - H₀) j l|
          ≤ ((2 / δ) * (Real.exp (γ * R) * Real.exp (-γ * distFn k l))) * (η * c_hi) :=
            mul_le_mul hk' (hentryΔ j l) (abs_nonneg _)
              (by
                have h2 := (Real.exp_pos (γ * R)).le
                have h3 := (Real.exp_pos (-γ * distFn k l)).le
                positivity)
        _ = (2 / δ) * Real.exp (γ * R) * Real.exp (-γ * distFn k l) * (η * c_hi) := by ring
    · rw [ite_eq_right hd]
      have hz : (H - H₀) j l = 0 := by
        rw [Matrix.sub_apply, hrange j l (not_le.mp hd), hrange₀ j l (not_le.mp hd), sub_zero]
      rw [hz, mul_zero, abs_zero]
  rw [Matrix.mul_apply]
  calc |∑ j : J, H₀⁻¹ k j * (H - H₀) j l|
      ≤ ∑ j : J, |H₀⁻¹ k j * (H - H₀) j l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : J, if distFn j l ≤ R then
          (2 / δ) * Real.exp (γ * R) * Real.exp (-γ * distFn k l) * (η * c_hi) else 0 :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ((Finset.univ.filter fun j : J ↦ distFn j l ≤ R).card : ℝ) *
          ((2 / δ) * Real.exp (γ * R) * Real.exp (-γ * distFn k l) * (η * c_hi)) :=
        hsumind _ _
    _ ≤ N_r * ((2 / δ) * Real.exp (γ * R) * Real.exp (-γ * distFn k l) * (η * c_hi)) :=
        mul_le_mul_of_nonneg_right (hcount l) hT_nn
    _ = (2 / δ) * (N_r * (η * c_hi)) * Real.exp (γ * R) * Real.exp (-γ * distFn k l) := by
        ring

/-! ## The number of indices near an index -/

/-- **The number of indices within `R` of an index.** With the index set enumerated by the
    sites of a torus and a finite fibre `α`, the indices within `R` of an index in the distance
    of the torus are at most `|α| e^R (2 / (1 - e^(-1/4)))⁴`. -/
theorem card_index_near_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {α : Type*} [Fintype α]
    {n : ℕ} (e : Site4D Nc × α ≃ Fin n) (R : ℝ) (l : Fin n) :
    ((Finset.univ.filter fun k : Fin n ↦
        ((torusPairDist4D (e.symm k).1 (e.symm l).1 : ℕ) : ℝ) ≤ R).card : ℝ) ≤
      (Fintype.card α : ℝ) * (Real.exp R * (2 / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ 4) := by
  have hS := sum_site4D_exp_torusPairDist4D_le (e.symm l).1 (by norm_num : (0 : ℝ) < 1)
  have hcard : ((Finset.univ.filter fun k : Fin n ↦
        ((torusPairDist4D (e.symm k).1 (e.symm l).1 : ℕ) : ℝ) ≤ R).card : ℝ) =
      ∑ k : Fin n,
        if ((torusPairDist4D (e.symm k).1 (e.symm l).1 : ℕ) : ℝ) ≤ R then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [hcard]
  calc (∑ k : Fin n,
        if ((torusPairDist4D (e.symm k).1 (e.symm l).1 : ℕ) : ℝ) ≤ R then (1 : ℝ) else 0)
      ≤ ∑ k : Fin n,
          Real.exp (R - ((torusPairDist4D (e.symm k).1 (e.symm l).1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ by
          split_ifs with h
          · exact Real.one_le_exp (by linarith)
          · exact (Real.exp_pos _).le
    _ = ∑ p : Site4D Nc × α,
          Real.exp (R - ((torusPairDist4D p.1 (e.symm l).1 : ℕ) : ℝ)) := by
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Equiv.symm_apply_apply]
    _ = (Fintype.card α : ℝ) * ∑ x : Site4D Nc,
          Real.exp (R - ((torusPairDist4D x (e.symm l).1 : ℕ) : ℝ)) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card α : ℝ) * (Real.exp R * ∑ x : Site4D Nc,
          Real.exp (-1 * ((torusPairDist4D (e.symm l).1 x : ℕ) : ℝ))) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Real.exp_add, torusPairDist4D_comm_dsk]
        congr 1
        ring
    _ ≤ (Fintype.card α : ℝ) * (Real.exp R * (2 / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ 4) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hS (Real.exp_pos R).le) (Nat.cast_nonneg _)

/-! ## The split of the determinant from the range of the pair -/

/-- **The split of the determinant from the range of the two matrices.** Let `H₀`, `H` be
    symmetric matrices whose index set is enumerated by the sites of a torus and a finite fibre
    `α`, with `δ |v|² ≤ vᵀH₀v ≤ c_hi |v|²`, `(1 - η) vᵀH₀v ≤ vᵀHv ≤ (1 + η) vᵀH₀v`, `0 ≤ η < 1`,
    and both matrices zero at pairs of indices whose sites are at distance above `R`. Put
    `N_r = |α| e^R (2 / (1 - e^(-1/4)))⁴`, let `γ > 0` satisfy
    `(exp(γ R) - 1) N_r c_hi ≤ δ / 2`, and put `η_ct = (2 / δ) N_r η c_hi exp(γ R)`. If
    `|α| η_ct (2 / (1 - exp(-γ/8)))⁴ < 1`, the statements of `posDef_logDet_polymer_split` hold
    with `κ = γ`: the identity with its remainder, the product form of `(√(det H))⁻¹`, the
    bound of the pinned norm of the activities and the bound of the sets of large span. -/
theorem posDef_logDet_polymer_split_of_range
    {n : ℕ} (H₀ H : Matrix (Fin n) (Fin n) ℝ)
    (hH₀_symm : H₀.IsSymm) (hH_symm : H.IsSymm)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {α : Type*} [Fintype α] [DecidableEq α]
    (e : Site4D Nc × α ≃ Fin n)
    {δ c_hi η R γ : ℝ} (hδ : 0 < δ) (hchi : 0 ≤ c_hi) (hη : 0 ≤ η) (hη1 : η < 1)
    (hR : 0 ≤ R) (hγ : 0 < γ)
    (hlo₀ : ∀ v : Fin n → ℝ, δ * (∑ i, v i ^ 2) ≤ dotProduct v (H₀.mulVec v))
    (hhi₀ : ∀ v : Fin n → ℝ, dotProduct v (H₀.mulVec v) ≤ c_hi * (∑ i, v i ^ 2))
    (hform_lo : ∀ v : Fin n → ℝ,
      (1 - η) * dotProduct v (H₀.mulVec v) ≤ dotProduct v (H.mulVec v))
    (hform_hi : ∀ v : Fin n → ℝ,
      dotProduct v (H.mulVec v) ≤ (1 + η) * dotProduct v (H₀.mulVec v))
    (hrange₀ : ∀ k l : Fin n,
      R < ((torusPairDist4D (e.symm k).1 (e.symm l).1 : ℕ) : ℝ) → H₀ k l = 0)
    (hrange : ∀ k l : Fin n,
      R < ((torusPairDist4D (e.symm k).1 (e.symm l).1 : ℕ) : ℝ) → H k l = 0)
    (hγ_small : (Real.exp (γ * R) - 1) *
      ((Fintype.card α : ℝ) * (Real.exp R * (2 / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ 4) * c_hi) ≤
        δ / 2)
    (hq : (Fintype.card α : ℝ) *
      ((2 / δ) * ((Fintype.card α : ℝ) * (Real.exp R * (2 / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ 4) *
        (η * c_hi)) * Real.exp (γ * R)) *
      ((2 / (1 - Real.exp (-(γ / 8)))) ^ 4) < 1)
    (N_ord : ℕ) :
    let K : Matrix (Site4D Nc × α) (Site4D Nc × α) ℝ := (H₀⁻¹ * (H - H₀)).submatrix e e
    let η_ct : ℝ := (2 / δ) *
      ((Fintype.card α : ℝ) * (Real.exp R * (2 / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ 4) *
        (η * c_hi)) * Real.exp (γ * R)
    let S_ct : ℝ := (2 / (1 - Real.exp (-(γ / 8)))) ^ 4
    let q : ℝ := (Fintype.card α : ℝ) * η_ct * S_ct
    let B_rem3 : ℝ := ((Fintype.card α : ℝ) * η_ct) ^ 3 * S_ct ^ 2 / (1 - q)
    (∀ (x y : Site4D Nc) (a b : α),
      |K (x, a) (y, b)| ≤ η_ct * Real.exp (-γ * (torusPairDist4D x y : ℝ))) ∧
    (∃ Rm : ℝ, |Rm| ≤ (n : ℝ) * (η ^ (N_ord + 3) / (1 - η)) ∧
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
  intro K η_ct S_ct q B_rem3
  obtain ⟨N_r, hNr_def⟩ : ∃ N_r : ℝ, N_r =
      (Fintype.card α : ℝ) * (Real.exp R * (2 / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ 4) := ⟨_, rfl⟩
  let distFn : Fin n → Fin n → ℝ := fun k l ↦
    ((torusPairDist4D (e.symm k).1 (e.symm l).1 : ℕ) : ℝ)
  have hd_self : ∀ i : Fin n, distFn i i = 0 := fun i ↦ by
    change ((torusPairDist4D (e.symm i).1 (e.symm i).1 : ℕ) : ℝ) = 0
    rw [torusPairDist4D_self_dsk, Nat.cast_zero]
  have hd_symm : ∀ i j : Fin n, distFn i j = distFn j i := fun i j ↦ by
    change ((torusPairDist4D (e.symm i).1 (e.symm j).1 : ℕ) : ℝ) =
      ((torusPairDist4D (e.symm j).1 (e.symm i).1 : ℕ) : ℝ)
    rw [torusPairDist4D_comm_dsk]
  have hd_tri : ∀ i j k : Fin n, distFn i k ≤ distFn i j + distFn j k := fun i j k ↦ by
    change ((torusPairDist4D (e.symm i).1 (e.symm k).1 : ℕ) : ℝ) ≤
      ((torusPairDist4D (e.symm i).1 (e.symm j).1 : ℕ) : ℝ) +
        ((torusPairDist4D (e.symm j).1 (e.symm k).1 : ℕ) : ℝ)
    exact_mod_cast torusPairDist4D_triangle_dsk (e.symm i).1 (e.symm j).1 (e.symm k).1
  have hcount : ∀ j : Fin n,
      ((Finset.univ.filter fun i : Fin n ↦ distFn i j ≤ R).card : ℝ) ≤ N_r := fun j ↦ by
    rw [hNr_def]
    exact card_index_near_le e R j
  have hγs : (Real.exp (γ * R) - 1) * (N_r * c_hi) ≤ δ / 2 := by
    rw [hNr_def]
    exact hγ_small
  obtain ⟨_, hdecay⟩ := inv_mul_sub_entry_decay distFn hd_self hd_symm hd_tri H₀ H hH₀_symm
    hH_symm hδ hchi hη hR hγ.le hlo₀ hhi₀ hform_lo hform_hi hrange₀ hrange hcount hγs
  have hK : ∀ (x y : Site4D Nc) (a b : α),
      |((H₀⁻¹ * (H - H₀)).submatrix e e) (x, a) (y, b)| ≤
        η_ct * Real.exp (-γ * (torusPairDist4D x y : ℝ)) := by
    intro x y a b
    have h := hdecay (e (x, a)) (e (y, b))
    have hdist : distFn (e (x, a)) (e (y, b)) = ((torusPairDist4D x y : ℕ) : ℝ) := by
      change ((torusPairDist4D (e.symm (e (x, a))).1 (e.symm (e (y, b))).1 : ℕ) : ℝ) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [hdist, hNr_def] at h
    exact h
  have hc₁ : 0 < (1 - η) * δ := mul_pos (by linarith) hδ
  have hH_co : ∀ x : Fin n → ℝ,
      ((1 - η) * δ) * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H.mulVec x) := fun x ↦ by
    have h1 := hlo₀ x
    have h2 := hform_lo x
    have h3 : (1 - η) * (δ * (∑ i : Fin n, x i ^ 2)) ≤
        (1 - η) * dotProduct x (H₀.mulVec x) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have hmain := posDef_logDet_polymer_split H₀ H hH₀_symm hH_symm hδ hc₁ hlo₀ hH_co hη1
    hform_lo hform_hi e hγ
    (by
      have h1 := (Real.exp_pos R).le
      have h2 := (Real.exp_pos (γ * R)).le
      have h3 : 0 ≤ η * c_hi := mul_nonneg hη hchi
      positivity)
    hK hq N_ord
  exact ⟨hK, hmain⟩

end

end Aperanton.DeterminantSplitDecay
