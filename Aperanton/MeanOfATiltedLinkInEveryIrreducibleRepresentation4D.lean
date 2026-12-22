/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeterWeylCompletenessSU2

/-!
# The mean of a tilted link in every irreducible representation

## What it binds
`probHaar`, `ContUnitaryRep`, `ContUnitaryRep.char` and `ContUnitaryRep.IsSchurIrreducible` of
`Aperanton.CompactHaarPeterWeyl`; `su2SpinRep`, `su2SpinRep_isSubspaceIrreducible` and
`isSubspaceIrreducible_iff_isSchurIrreducible` of `Aperanton.PeterWeylSU2`.

## The statement it supplies
Lemma V of the first rung (`hand_20261210b/d2_1221/PROOF.md`, section 1): a link `x` whose
density is a class function of `x S` has, in an irreducible representation `R` of dimension
`d`, the mean `u R(S⁻¹)` with `u = ∫ w χ_R / (d ∫ w)`. The statement is given between two
matrices `A` and `B`, the form in which the mean of a product of independent links is taken one
link at a time. The line works toward the hypothesis `hlt` of
`su2_first_rung_of_three_totals` (root 1970).

## What it proves
* `repMean`, `mul_repMean_apply`, `sandwich_repMean_apply`, `repMean_trace`: the matrix of the
  Haar integrals of `f g * ρ(g)`, its products with fixed matrices and its trace.
* `repMean_comm`: for a continuous class function `f`, `repMean R f` commutes with every
  `ρ(h)`.
* `repMean_eq_smul_one`: for `R` with the scalar commutant, `repMean R f` is
  `(∫ f χ_R / d) • 1`.
* `integral_translate_sandwich`: `∫ f (x S) (A ρ(x) B) = (∫ f χ_R / d) (A ρ(S⁻¹) B)`.
* `tiltLevel`, `tilted_link_mean`: for a real continuous class weight `w` with `∫ w ≠ 0`, the
  mean of `A ρ(x) B` under the density `w (x S)` is `tiltLevel R w` times `A ρ(S⁻¹) B`.
* `su2SpinRep_isSchurIrreducible`, `su2_tilted_link_mean`: the same in every spin of SU(2).

## From which hypotheses
`f` and `w` are continuous and constant on conjugacy classes; the representation has the
scalar commutant and positive dimension; in the normalised form `∫ w ≠ 0`.

## The domain of the theorems
Every compact topological group with its normalised Haar measure, and every representation
with the scalar commutant; every spin of SU(2).
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.MeanOfATiltedLink4D

open Aperanton Aperanton.PeterWeylSU2

noncomputable section

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The mean of a function of the group in a representation -/

/-- The mean of a function of the group in a representation: the matrix of the Haar integrals
of `f g * ρ(g)`. -/
def repMean {d : ℕ} (R : ContUnitaryRep G d) (f : G → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦ ∫ g, f g * R.ρ g i j ∂(probHaar G)

/-- A fixed matrix on the left goes under the integral. -/
theorem mul_repMean_apply {d : ℕ} (R : ContUnitaryRep G d) {f : G → ℂ} (hf : Continuous f)
    (A : Matrix (Fin d) (Fin d) ℂ) (i l : Fin d) :
    (A * repMean R f) i l = ∫ g, f g * (A * R.ρ g) i l ∂(probHaar G) := by
  have hint : ∀ j : Fin d, Integrable (fun g : G ↦ A i j * (f g * R.ρ g j l)) (probHaar G) :=
    fun j ↦ (continuous_integrable_probHaar (hf.mul (R.ρ_cont j l))).const_mul _
  calc (A * repMean R f) i l = ∑ j, A i j * ∫ g, f g * R.ρ g j l ∂(probHaar G) := by
        rw [Matrix.mul_apply]
        rfl
    _ = ∑ j, ∫ g, A i j * (f g * R.ρ g j l) ∂(probHaar G) :=
        Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
    _ = ∫ g, ∑ j, A i j * (f g * R.ρ g j l) ∂(probHaar G) :=
        (integral_finsetSum _ fun j _ ↦ hint j).symm
    _ = ∫ g, f g * (A * R.ρ g) i l ∂(probHaar G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
        change ∑ j, A i j * (f g * R.ρ g j l) = f g * (A * R.ρ g) i l
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Fixed matrices on the two sides go under the integral. -/
theorem sandwich_repMean_apply {d : ℕ} (R : ContUnitaryRep G d) {f : G → ℂ}
    (hf : Continuous f) (A B : Matrix (Fin d) (Fin d) ℂ) (i l : Fin d) :
    (A * repMean R f * B) i l = ∫ g, f g * (A * R.ρ g * B) i l ∂(probHaar G) := by
  have hcont : ∀ k : Fin d, Continuous fun g : G ↦ f g * (A * R.ρ g) i k := fun k ↦ by
    refine hf.mul ?_
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (R.ρ_cont j k)
  calc (A * repMean R f * B) i l = ∑ k, (A * repMean R f) i k * B k l := by
        rw [Matrix.mul_apply]
    _ = ∑ k, (∫ g, f g * (A * R.ρ g) i k ∂(probHaar G)) * B k l :=
        Finset.sum_congr rfl fun k _ ↦ by rw [mul_repMean_apply R hf]
    _ = ∑ k, ∫ g, f g * (A * R.ρ g) i k * B k l ∂(probHaar G) :=
        Finset.sum_congr rfl fun k _ ↦ (integral_mul_const _ _).symm
    _ = ∫ g, ∑ k, f g * (A * R.ρ g) i k * B k l ∂(probHaar G) :=
        (integral_finsetSum _ fun k _ ↦
          (continuous_integrable_probHaar (hcont k)).mul_const _).symm
    _ = ∫ g, f g * (A * R.ρ g * B) i l ∂(probHaar G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
        change ∑ k, f g * (A * R.ρ g) i k * B k l = f g * (A * R.ρ g * B) i l
        rw [Matrix.mul_apply (M := A * R.ρ g) (N := B), Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The trace of the mean is the integral against the character. -/
theorem repMean_trace {d : ℕ} (R : ContUnitaryRep G d) {f : G → ℂ} (hf : Continuous f) :
    (repMean R f).trace = ∫ g, f g * R.char g ∂(probHaar G) := by
  calc (repMean R f).trace = ∑ i, ∫ g, f g * R.ρ g i i ∂(probHaar G) := rfl
    _ = ∫ g, ∑ i, f g * R.ρ g i i ∂(probHaar G) :=
        (integral_finsetSum _ fun i _ ↦
          continuous_integrable_probHaar (hf.mul (R.ρ_cont i i))).symm
    _ = ∫ g, f g * R.char g ∂(probHaar G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
        change ∑ i, f g * R.ρ g i i = f g * (R.ρ g).trace
        rw [Matrix.trace, Finset.mul_sum]
        rfl

/-! ## Section 2. A class function has a mean that commutes with the representation -/

/-- **The mean of a class function commutes with every `ρ(h)`.** -/
theorem repMean_comm {d : ℕ} (R : ContUnitaryRep G d) {f : G → ℂ} (hf : Continuous f)
    (hclass : ∀ h u : G, f (h * u * h⁻¹) = f u) (h : G) :
    R.ρ h * repMean R f = repMean R f * R.ρ h := by
  ext i l
  have hL := sandwich_repMean_apply R hf (R.ρ h) 1 i l
  have hR := sandwich_repMean_apply R hf 1 (R.ρ h) i l
  simp only [Matrix.mul_one, Matrix.one_mul] at hL hR
  rw [hL, hR]
  have h1 : ∫ g, f g * (R.ρ h * R.ρ g) i l ∂(probHaar G) =
      ∫ g, f (h⁻¹ * g) * R.ρ g i l ∂(probHaar G) := by
    have e := integral_mul_left_eq_self (μ := probHaar G)
      (fun g : G ↦ f (h⁻¹ * g) * R.ρ g i l) h
    simp only [inv_mul_cancel_left, R.ρ_mul] at e
    exact e
  have h2 : ∫ g, f g * (R.ρ g * R.ρ h) i l ∂(probHaar G) =
      ∫ g, f (g * h⁻¹) * R.ρ g i l ∂(probHaar G) := by
    have e := integral_mul_right_eq_self (μ := probHaar G)
      (fun g : G ↦ f (g * h⁻¹) * R.ρ g i l) h
    simp only [mul_inv_cancel_right, R.ρ_mul] at e
    exact e
  rw [h1, h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  have hc : f (h⁻¹ * g) = f (g * h⁻¹) := by
    have := hclass h⁻¹ (g * h⁻¹)
    simpa [mul_assoc] using this
  change f (h⁻¹ * g) * R.ρ g i l = f (g * h⁻¹) * R.ρ g i l
  rw [hc]

/-- **The mean of a class function in a representation with the scalar commutant** is the
integral against the character over the dimension, times the identity. -/
theorem repMean_eq_smul_one {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) {f : G → ℂ} (hf : Continuous f)
    (hclass : ∀ h u : G, f (h * u * h⁻¹) = f u) :
    repMean R f =
      ((∫ g, f g * R.char g ∂(probHaar G)) / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨c, hc⟩ := hirr (repMean R f) (repMean_comm R hf hclass)
  have htr : (repMean R f).trace = c * (d : ℂ) := by
    rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [repMean_trace R hf] at htr
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [hc, htr, mul_div_assoc, div_self hd', mul_one]

/-! ## Section 3. The tilted link -/

/-- **Lemma V between two matrices.** For a continuous class function `f` and a representation
with the scalar commutant: `∫ f (x S) (A ρ(x) B) = (∫ f χ_R / d) (A ρ(S⁻¹) B)`. -/
theorem integral_translate_sandwich {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) {f : G → ℂ} (hf : Continuous f)
    (hclass : ∀ h u : G, f (h * u * h⁻¹) = f u) (S : G)
    (A B : Matrix (Fin d) (Fin d) ℂ) (i l : Fin d) :
    ∫ x, f (x * S) * (A * R.ρ x * B) i l ∂(probHaar G) =
      (∫ g, f g * R.char g ∂(probHaar G)) / (d : ℂ) * (A * R.ρ S⁻¹ * B) i l := by
  have e := integral_mul_right_eq_self (μ := probHaar G)
    (fun y : G ↦ f y * (A * R.ρ (y * S⁻¹) * B) i l) S
  simp only [mul_inv_cancel_right] at e
  rw [e]
  have h2 : ∀ y : G, A * R.ρ (y * S⁻¹) * B = A * R.ρ y * (R.ρ S⁻¹ * B) := fun y ↦ by
    simp only [R.ρ_mul, Matrix.mul_assoc]
  simp only [h2]
  rw [← sandwich_repMean_apply R hf, repMean_eq_smul_one hd R hirr hf hclass]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_assoc]

/-- The level of a class weight in a representation: `∫ w χ_R / (d ∫ w)`. -/
def tiltLevel {d : ℕ} (R : ContUnitaryRep G d) (w : G → ℝ) : ℂ :=
  (∫ g, ((w g : ℝ) : ℂ) * R.char g ∂(probHaar G)) /
    ((d : ℂ) * ((∫ g, w g ∂(probHaar G) : ℝ) : ℂ))

/-- **Lemma V.** A link with the density `w (x S)` over its total, `w` a continuous class
function with `∫ w ≠ 0`, has in a representation with the scalar commutant the mean
`tiltLevel R w` times `ρ(S⁻¹)`, between any two fixed matrices. -/
theorem tilted_link_mean {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) {w : G → ℝ} (hw : Continuous w)
    (hclass : ∀ h u : G, w (h * u * h⁻¹) = w u) (hne : ∫ g, w g ∂(probHaar G) ≠ 0) (S : G)
    (A B : Matrix (Fin d) (Fin d) ℂ) (i l : Fin d) :
    (∫ x, ((w (x * S) : ℝ) : ℂ) * (A * R.ρ x * B) i l ∂(probHaar G)) /
        ((∫ x, w (x * S) ∂(probHaar G) : ℝ) : ℂ) =
      tiltLevel R w * (A * R.ρ S⁻¹ * B) i l := by
  have hS : ∫ x, w (x * S) ∂(probHaar G) = ∫ g, w g ∂(probHaar G) :=
    integral_mul_right_eq_self (μ := probHaar G) w S
  have hf : Continuous fun g : G ↦ ((w g : ℝ) : ℂ) := Complex.continuous_ofReal.comp hw
  have hcl : ∀ h u : G, ((w (h * u * h⁻¹) : ℝ) : ℂ) = ((w u : ℝ) : ℂ) := fun h u ↦ by
    rw [hclass h u]
  have key := integral_translate_sandwich hd R hirr hf hcl S A B i l
  beta_reduce at key
  rw [hS, key]
  unfold tiltLevel
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hZ : ((∫ g, w g ∂(probHaar G) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  field_simp

end General

/-! ## Section 4. Every spin of SU(2) -/

section SU2

/-- The spin representations of SU(2) have the scalar commutant. -/
theorem su2SpinRep_isSchurIrreducible (m : ℕ) : (su2SpinRep m).IsSchurIrreducible :=
  ((isSubspaceIrreducible_iff_isSchurIrreducible (su2SpinRep m)).mp
    (su2SpinRep_isSubspaceIrreducible m)).2

/-- **Lemma V in the spin `m / 2` of SU(2).** -/
theorem su2_tilted_link_mean (m : ℕ) {w : SU2Group → ℝ} (hw : Continuous w)
    (hclass : ∀ h u : SU2Group, w (h * u * h⁻¹) = w u)
    (hne : ∫ g, w g ∂(probHaar SU2Group) ≠ 0) (S : SU2Group)
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (i l : Fin (m + 1)) :
    (∫ x, ((w (x * S) : ℝ) : ℂ) * (A * (su2SpinRep m).ρ x * B) i l ∂(probHaar SU2Group)) /
        ((∫ x, w (x * S) ∂(probHaar SU2Group) : ℝ) : ℂ) =
      tiltLevel (su2SpinRep m) w * (A * (su2SpinRep m).ρ S⁻¹ * B) i l :=
  tilted_link_mean (Nat.succ_pos m) (su2SpinRep m) (su2SpinRep_isSchurIrreducible m) hw hclass
    hne S A B i l

end SU2

end

end Aperanton.MeanOfATiltedLink4D
