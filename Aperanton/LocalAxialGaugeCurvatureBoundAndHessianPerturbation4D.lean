/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SimpleLieMatrixReduction4D
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.LatticeGaugeModel4D
import Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D

/-!
# The axial gauge of a box and the three channels of the Wilson Hessian near the flat field

On a torus with periods `N` and a box `B_R = {x | ∀ μ, (x μ).val < R}`, `R ≤ N μ` for every `μ`:

* `LAGH1`. `axialGaugeSite4D U` is the product of the links along the path of four straight legs
  from the origin to a site. `axialGauge_tree_links_eq_one`: after the gauge change by it, every
  link of the tree of those paths inside the box is `1`. `axialGauge_preserves_plaq_frobNorm`:
  a gauge change keeps `‖P_p - 1‖` of every plaquette.
* `LAGH2`. `axialGauge_link_dev_le_coordSum_mul_Fbg`: with the tree links equal to `1` and
  `‖P_p - 1‖ ≤ F_bg` on the plaquettes of the box, a link in the direction `0` is `1`, and a link
  in the direction `1`, `2`, `3` at the site `x` is within `(x 0).val F_bg`,
  `((x 0).val + (x 1).val) F_bg`, `((x 0).val + (x 1).val + (x 2).val) F_bg` of `1`.
  `axialGauge_box_link_dev_le_three_R_Fbg`: after the axial gauge change every interior link of
  the box is within `3 (R - 1) F_bg` of `1`, whatever the periods of the torus.
  `axialGauge_unitCell_link_dev_le_three_Fbg`: the case `R = 2`.
* `LAGH3`. `plaqTransporter_sub_one_le`, `plaqBaseTransportedLinks_sub_flat_le`,
  `axialGauge_box_plaq_threeChannel_perturbation_le`: at a plaquette whose four links are within
  `M` of `1` and whose holonomy is within `F_bg` of `1`, with `E_p` the sum of the squared norms
  of the direction on its four links, `|q_curl(U) - q_curl(1)| ≤ (48 M + 144 M ^ 2) E_p`,
  `|q_cos(U)| ≤ 2 F_bg ^ 2 E_p` and `|q_para(U)| ≤ 3 F_bg E_p`.
* `LAGH4`. `axialGauge_localBox_totalHessian_perturbation_le`: over any finite set of plaquettes
  of the box, the sum of the three channels after the axial gauge change differs from the sum of
  the flat curl channel by at most `(48 M_R + 144 M_R ^ 2 + 2 F_bg ^ 2 + 3 F_bg) ∑ₚ E_p`,
  `M_R = 3 (R - 1) F_bg`. `axialGauge_faithfulCarrier_localBox_hessian_envelope`: the same for the
  fields of every group with a faithful carrier.
-/

set_option autoImplicit false

namespace Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D

open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.Frobenius
open Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
open MeasureTheory

noncomputable section

/-! ### Section 1 (`LAGH1`): Constructive 4D Box Axial Gauge Transformation -/

/-- Finite hypercube `B_R = {x : Site4D N | ∀ μ, (x μ).val < R}` inside torus `N`. -/
def inBox4D {N : Fin 4 → ℕ} (R : ℕ) (x : Site4D N) : Prop :=
  ∀ μ : Fin 4, (x μ).val < R

/-- Construct a `Site4D N` from four natural-number coordinates. -/
def siteOfNat4D {N : Fin 4 → ℕ} (k₀ k₁ k₂ k₃ : ℕ) : Site4D N :=
  fun μ ↦ match μ with
    | ⟨0, _⟩ => (k₀ : ZMod (N 0))
    | ⟨1, _⟩ => (k₁ : ZMod (N 1))
    | ⟨2, _⟩ => (k₂ : ZMod (N 2))
    | ⟨3, _⟩ => (k₃ : ZMod (N 3))

lemma siteOfNat4D_val_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Site4D N) :
    siteOfNat4D (x 0).val (x 1).val (x 2).val (x 3).val = x := by
  funext μ
  fin_cases μ <;> simp [siteOfNat4D]

lemma shiftSite4D_siteOfNat4D_0 {N : Fin 4 → ℕ} (k₀ k₁ k₂ k₃ : ℕ) :
    shiftSite4D (siteOfNat4D (N := N) k₀ k₁ k₂ k₃) 0 = siteOfNat4D (k₀ + 1) k₁ k₂ k₃ := by
  funext μ
  fin_cases μ <;> simp [shiftSite4D, siteOfNat4D]

lemma shiftSite4D_siteOfNat4D_1 {N : Fin 4 → ℕ} (k₀ k₁ k₂ k₃ : ℕ) :
    shiftSite4D (siteOfNat4D (N := N) k₀ k₁ k₂ k₃) 1 = siteOfNat4D k₀ (k₁ + 1) k₂ k₃ := by
  funext μ
  fin_cases μ <;> simp [shiftSite4D, siteOfNat4D]

lemma shiftSite4D_siteOfNat4D_2 {N : Fin 4 → ℕ} (k₀ k₁ k₂ k₃ : ℕ) :
    shiftSite4D (siteOfNat4D (N := N) k₀ k₁ k₂ k₃) 2 = siteOfNat4D k₀ k₁ (k₂ + 1) k₃ := by
  funext μ
  fin_cases μ <;> simp [shiftSite4D, siteOfNat4D]

lemma shiftSite4D_siteOfNat4D_3 {N : Fin 4 → ℕ} (k₀ k₁ k₂ k₃ : ℕ) :
    shiftSite4D (siteOfNat4D (N := N) k₀ k₁ k₂ k₃) 3 = siteOfNat4D k₀ k₁ k₂ (k₃ + 1) := by
  funext μ
  fin_cases μ <;> simp [shiftSite4D, siteOfNat4D]

lemma shiftSite4D_coord_val_of_lt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (x : Site4D N) (μ : Fin 4) (hlt : (x μ).val + 1 < N μ) :
    (shiftSite4D x μ μ).val = (x μ).val + 1 := by
  simp only [shiftSite4D, Function.update_self]
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, Nat.mod_eq_of_lt hlt]

lemma shiftSite4D_coord_val_of_ne {N : Fin 4 → ℕ} (x : Site4D N) {μ ν : Fin 4} (hne : ν ≠ μ) :
    (shiftSite4D x μ ν).val = (x ν).val := by
  simp [shiftSite4D, Function.update_of_ne hne]

/-- General 1D axial parallel-transport leg product of `k` links starting at `x₀` along `μ`. -/
def axialLegProd4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x₀ : Site4D N) (μ : Fin 4) : ℕ → G
  | 0 => 1
  | k + 1 => axialLegProd4D U x₀ μ k * U (Function.update x₀ μ (x₀ μ + (k : ZMod (N μ))), μ)

lemma axialLegProd4D_zero {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x₀ : Site4D N) (μ : Fin 4) : axialLegProd4D U x₀ μ 0 = 1 := rfl

lemma axialLegProd4D_succ {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x₀ : Site4D N) (μ : Fin 4) (k : ℕ) :
    axialLegProd4D U x₀ μ (k + 1) =
      axialLegProd4D U x₀ μ k * U (Function.update x₀ μ (x₀ μ + (k : ZMod (N μ))), μ) := rfl

lemma axialLegProd4D_succ_siteOfNat {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (k₀ k₁ k₂ k₃ : ℕ) :
    (axialLegProd4D U (siteOfNat4D 0 k₁ k₂ k₃) 0 (k₀ + 1) =
      axialLegProd4D U (siteOfNat4D 0 k₁ k₂ k₃) 0 k₀ * U (siteOfNat4D k₀ k₁ k₂ k₃, 0)) ∧
    (axialLegProd4D U (siteOfNat4D 0 0 k₂ k₃) 1 (k₁ + 1) =
      axialLegProd4D U (siteOfNat4D 0 0 k₂ k₃) 1 k₁ * U (siteOfNat4D 0 k₁ k₂ k₃, 1)) ∧
    (axialLegProd4D U (siteOfNat4D 0 0 0 k₃) 2 (k₂ + 1) =
      axialLegProd4D U (siteOfNat4D 0 0 0 k₃) 2 k₂ * U (siteOfNat4D 0 0 k₂ k₃, 2)) ∧
    (axialLegProd4D U (siteOfNat4D 0 0 0 0) 3 (k₃ + 1) =
      axialLegProd4D U (siteOfNat4D 0 0 0 0) 3 k₃ * U (siteOfNat4D 0 0 0 k₃, 3)) := by
  have e0 : Function.update (siteOfNat4D (N := N) 0 k₁ k₂ k₃) 0
      (siteOfNat4D (N := N) 0 k₁ k₂ k₃ 0 + (k₀ : ZMod (N 0))) = siteOfNat4D k₀ k₁ k₂ k₃ := by
    funext μ
    fin_cases μ <;> simp [siteOfNat4D]
  have e1 : Function.update (siteOfNat4D (N := N) 0 0 k₂ k₃) 1
      (siteOfNat4D (N := N) 0 0 k₂ k₃ 1 + (k₁ : ZMod (N 1))) = siteOfNat4D 0 k₁ k₂ k₃ := by
    funext μ
    fin_cases μ <;> simp [siteOfNat4D]
  have e2 : Function.update (siteOfNat4D (N := N) 0 0 0 k₃) 2
      (siteOfNat4D (N := N) 0 0 0 k₃ 2 + (k₂ : ZMod (N 2))) = siteOfNat4D 0 0 k₂ k₃ := by
    funext μ
    fin_cases μ <;> simp [siteOfNat4D]
  have e3 : Function.update (siteOfNat4D (N := N) 0 0 0 0) 3
      (siteOfNat4D (N := N) 0 0 0 0 3 + (k₃ : ZMod (N 3))) = siteOfNat4D 0 0 0 k₃ := by
    funext μ
    fin_cases μ <;> simp [siteOfNat4D]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [axialLegProd4D_succ, e0]
  · rw [axialLegProd4D_succ, e1]
  · rw [axialLegProd4D_succ, e2]
  · rw [axialLegProd4D_succ, e3]

/-- Explicit 4-leg L-shaped parallel-transport gauge transformation
    `0 → (0,0,0,x₃) → (0,0,x₂,x₃) → (0,x₁,x₂,x₃) → x` fixing axial tree links in `B_R` to `1`. -/
def axialGaugeSite4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) : G :=
  axialLegProd4D U (siteOfNat4D 0 0 0 0) 3 (x 3).val *
  axialLegProd4D U (siteOfNat4D 0 0 0 (x 3).val) 2 (x 2).val *
  axialLegProd4D U (siteOfNat4D 0 0 (x 2).val (x 3).val) 1 (x 1).val *
  axialLegProd4D U (siteOfNat4D 0 (x 1).val (x 2).val (x 3).val) 0 (x 0).val

/-- **`LAGH1a` (`axialGauge_tree_links_eq_one`):**
    Under `U' := gaugeTransform4D (axialGaugeSite4D U) U`, EVERY axial spanning-tree link inside
    `B_R` (`∀ μ, R ≤ N μ`) equals `1` identically. -/
theorem axialGauge_tree_links_eq_one {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (R : ℕ) (hR_le : ∀ μ : Fin 4, R ≤ N μ) (U : Link4D N → G) :
    let U' := gaugeTransform4D (axialGaugeSite4D U) U
    (∀ x : Site4D N, (x 0).val + 1 < R → U' (x, 0) = 1) ∧
    (∀ x : Site4D N, (x 0).val = 0 → (x 1).val + 1 < R → U' (x, 1) = 1) ∧
    (∀ x : Site4D N, (x 0).val = 0 → (x 1).val = 0 → (x 2).val + 1 < R → U' (x, 2) = 1) ∧
    (∀ x : Site4D N, (x 0).val = 0 → (x 1).val = 0 → (x 2).val = 0 →
      (x 3).val + 1 < R → U' (x, 3) = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx0
    have hlt0 : (x 0).val + 1 < N 0 := lt_of_lt_of_le hx0 (hR_le 0)
    have hs0 := shiftSite4D_coord_val_of_lt x 0 hlt0
    have hs1 := shiftSite4D_coord_val_of_ne x (by decide : (1 : Fin 4) ≠ 0)
    have hs2 := shiftSite4D_coord_val_of_ne x (by decide : (2 : Fin 4) ≠ 0)
    have hs3 := shiftSite4D_coord_val_of_ne x (by decide : (3 : Fin 4) ≠ 0)
    have hg : axialGaugeSite4D U (shiftSite4D x 0) = axialGaugeSite4D U x * U (x, 0) := by
      unfold axialGaugeSite4D
      rw [hs0, hs1, hs2, hs3, (axialLegProd4D_succ_siteOfNat U _ _ _ _).1, siteOfNat4D_val_eq]
      group
    simp [gaugeTransform4D, hg]
  · intro x hx0 hx1
    have hlt1 : (x 1).val + 1 < N 1 := lt_of_lt_of_le hx1 (hR_le 1)
    have hs0 := shiftSite4D_coord_val_of_ne x (by decide : (0 : Fin 4) ≠ 1)
    have hs1 := shiftSite4D_coord_val_of_lt x 1 hlt1
    have hs2 := shiftSite4D_coord_val_of_ne x (by decide : (2 : Fin 4) ≠ 1)
    have hs3 := shiftSite4D_coord_val_of_ne x (by decide : (3 : Fin 4) ≠ 1)
    have hx_eq : siteOfNat4D 0 (x 1).val (x 2).val (x 3).val = x := by
      have h := siteOfNat4D_val_eq x
      rwa [hx0] at h
    have hg : axialGaugeSite4D U (shiftSite4D x 1) = axialGaugeSite4D U x * U (x, 1) := by
      unfold axialGaugeSite4D
      rw [hs0, hs1, hs2, hs3, hx0]
      simp only [axialLegProd4D_zero, mul_one]
      rw [(axialLegProd4D_succ_siteOfNat U 0 (x 1).val (x 2).val (x 3).val).2.1, hx_eq]
      group
    simp [gaugeTransform4D, hg]
  · intro x hx0 hx1 hx2
    have hlt2 : (x 2).val + 1 < N 2 := lt_of_lt_of_le hx2 (hR_le 2)
    have hs0 := shiftSite4D_coord_val_of_ne x (by decide : (0 : Fin 4) ≠ 2)
    have hs1 := shiftSite4D_coord_val_of_ne x (by decide : (1 : Fin 4) ≠ 2)
    have hs2 := shiftSite4D_coord_val_of_lt x 2 hlt2
    have hs3 := shiftSite4D_coord_val_of_ne x (by decide : (3 : Fin 4) ≠ 2)
    have hx_eq : siteOfNat4D 0 0 (x 2).val (x 3).val = x := by
      have h := siteOfNat4D_val_eq x
      rwa [hx0, hx1] at h
    have hg : axialGaugeSite4D U (shiftSite4D x 2) = axialGaugeSite4D U x * U (x, 2) := by
      unfold axialGaugeSite4D
      rw [hs0, hs1, hs2, hs3, hx0, hx1]
      simp only [axialLegProd4D_zero, mul_one]
      rw [(axialLegProd4D_succ_siteOfNat U 0 0 (x 2).val (x 3).val).2.2.1, hx_eq]
      group
    simp [gaugeTransform4D, hg]
  · intro x hx0 hx1 hx2 hx3
    have hlt3 : (x 3).val + 1 < N 3 := lt_of_lt_of_le hx3 (hR_le 3)
    have hs0 := shiftSite4D_coord_val_of_ne x (by decide : (0 : Fin 4) ≠ 3)
    have hs1 := shiftSite4D_coord_val_of_ne x (by decide : (1 : Fin 4) ≠ 3)
    have hs2 := shiftSite4D_coord_val_of_ne x (by decide : (2 : Fin 4) ≠ 3)
    have hs3 := shiftSite4D_coord_val_of_lt x 3 hlt3
    have hx_eq : siteOfNat4D 0 0 0 (x 3).val = x := by
      have h := siteOfNat4D_val_eq x
      rwa [hx0, hx1, hx2] at h
    have hg : axialGaugeSite4D U (shiftSite4D x 3) = axialGaugeSite4D U x * U (x, 3) := by
      unfold axialGaugeSite4D
      rw [hs0, hs1, hs2, hs3, hx0, hx1, hx2]
      simp only [axialLegProd4D_zero, mul_one]
      rw [(axialLegProd4D_succ_siteOfNat U 0 0 0 (x 3).val).2.2.2, hx_eq]
    simp [gaugeTransform4D, hg]

/-- **`LAGH1b` (`axialGauge_preserves_plaq_frobNorm`):**
    Every local gauge transformation preserves `frobNorm ((plaquetteHolonomy4D U p).1 - 1)`. -/
theorem axialGauge_preserves_plaq_frobNorm {N : Fin 4 → ℕ} {d : ℕ}
    (g : Site4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (p : Plaquette4D N) :
    frobNorm ((plaquetteHolonomy4D (gaugeTransform4D g U) p).1 - 1) =
      frobNorm ((plaquetteHolonomy4D U p).1 - 1) := by
  rw [plaquetteHolonomy4D_gaugeTransform]
  have h1 : (g p.1).1 * (1 : Matrix (Fin d) (Fin d) ℂ) * (g p.1).1ᴴ = 1 := by
    rw [Matrix.mul_one, unitary_mul_conjTranspose_self]
  change frobNorm ((g p.1).1 * (plaquetteHolonomy4D U p).1 * (g p.1).1ᴴ - 1) = _
  have hrew : (g p.1).1 * (plaquetteHolonomy4D U p).1 * (g p.1).1ᴴ - 1 =
      (g p.1).1 * ((plaquetteHolonomy4D U p).1 - 1) * (g p.1).1ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h1]
  rw [hrew]
  exact frobNorm_conj_unitary_left (g p.1) _

/-! ### Section 2 (`LAGH2`): Exact Local Linear-in-`F_bg` Axial-Gauge Link Bound -/

lemma unitary_mul_sub_one_frobNorm_le_ecwh {d : ℕ}
    (u v : Matrix.unitaryGroup (Fin d) ℂ) :
    frobNorm ((u * v).1 - 1) ≤ frobNorm (u.1 - 1) + frobNorm (v.1 - 1) := by
  have hsplit : (u * v).1 - 1 = (u.1 - 1) * v.1 + (v.1 - 1) := by
    change u.1 * v.1 - 1 = _
    rw [Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel]
  rw [hsplit]
  have h1 := frobNorm_add_le ((u.1 - 1) * v.1) (v.1 - 1)
  rwa [frobNorm_unitary_mul_right] at h1

private lemma axial_plaq_step_dev_le {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (x : Site4D N) {μ ν : Fin 4} (hlt : μ < ν)
    (hu1 : U (x, μ) = 1) (hu2 : U (shiftSite4D x ν, μ) = 1) :
    frobNorm ((U (shiftSite4D x μ, ν)).1 - 1) ≤
      frobNorm ((plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1 - 1) +
        frobNorm ((U (x, ν)).1 - 1) := by
  have hP : plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ =
      U (shiftSite4D x μ, ν) * (U (x, ν))⁻¹ := by
    simp [plaquetteHolonomy4D, hu1, hu2]
  have hU_eq : U (shiftSite4D x μ, ν) =
      plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ * U (x, ν) := by
    rw [hP, mul_assoc, inv_mul_cancel, mul_one]
  rw [hU_eq]
  exact unitary_mul_sub_one_frobNorm_le_ecwh _ _

/-- Interior plaquette predicate inside `B_R`: basepoint `x` has `(x μ).val + 1 < R` and
    `(x ν).val + 1 < R`, and all 4 coordinates lie in `[0, R)`. -/
def plaqInBox4D {N : Fin 4 → ℕ} (R : ℕ) (p : Plaquette4D N) : Prop :=
  inBox4D R p.1 ∧ (p.1 p.2.1.1).val + 1 < R ∧ (p.1 p.2.1.2).val + 1 < R

private lemma siteOfNat4D_coord_val {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (k₀ k₁ k₂ k₃ : ℕ) (h0 : k₀ < N 0) (h1 : k₁ < N 1) (h2 : k₂ < N 2) (h3 : k₃ < N 3) :
    (siteOfNat4D (N := N) k₀ k₁ k₂ k₃ 0).val = k₀ ∧
    (siteOfNat4D (N := N) k₀ k₁ k₂ k₃ 1).val = k₁ ∧
    (siteOfNat4D (N := N) k₀ k₁ k₂ k₃ 2).val = k₂ ∧
    (siteOfNat4D (N := N) k₀ k₁ k₂ k₃ 3).val = k₃ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [siteOfNat4D, ZMod.val_natCast, Nat.mod_eq_of_lt h0]
  · simp [siteOfNat4D, ZMod.val_natCast, Nat.mod_eq_of_lt h1]
  · simp [siteOfNat4D, ZMod.val_natCast, Nat.mod_eq_of_lt h2]
  · simp [siteOfNat4D, ZMod.val_natCast, Nat.mod_eq_of_lt h3]

/-- **`LAGH2a` (`axialGauge_link_dev_le_coordSum_mul_Fbg`):**
    Exact 4-stage coordinate induction in 4D axial gauge on `B_R` (`∀ μ, R ≤ N μ`):
    every interior link `(x, μ)` (`inBox4D R x` and `(x μ).val + 1 < R`) satisfies
    `‖U(x, 0) - 1‖_F = 0`, `‖U(x, 1) - 1‖_F ≤ (x 0).val * F_bg`,
    `‖U(x, 2) - 1‖_F ≤ ((x 0).val + (x 1).val) * F_bg`, and
    `‖U(x, 3) - 1‖_F ≤ ((x 0).val + (x 1).val + (x 2).val) * F_bg`. -/
theorem axialGauge_link_dev_le_coordSum_mul_Fbg
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (R : ℕ) (hR_le : ∀ μ : Fin 4, R ≤ N μ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (hax0 : ∀ x : Site4D N, (x 0).val + 1 < R → U (x, 0) = 1)
    (hax1 : ∀ x : Site4D N, (x 0).val = 0 → (x 1).val + 1 < R → U (x, 1) = 1)
    (hax2 : ∀ x : Site4D N, (x 0).val = 0 → (x 1).val = 0 → (x 2).val + 1 < R → U (x, 2) = 1)
    (hax3 : ∀ x : Site4D N, (x 0).val = 0 → (x 1).val = 0 → (x 2).val = 0 →
      (x 3).val + 1 < R → U (x, 3) = 1)
    {F_bg : ℝ} (_hF_nn : 0 ≤ F_bg)
    (hF_plaq : ∀ p : Plaquette4D N, plaqInBox4D R p →
      frobNorm ((plaquetteHolonomy4D U p).1 - 1) ≤ F_bg) :
    (∀ x : Site4D N, inBox4D R x → (x 0).val + 1 < R →
      frobNorm ((U (x, 0)).1 - 1) = 0) ∧
    (∀ x : Site4D N, inBox4D R x → (x 1).val + 1 < R →
      frobNorm ((U (x, 1)).1 - 1) ≤ ((x 0).val : ℝ) * F_bg) ∧
    (∀ x : Site4D N, inBox4D R x → (x 2).val + 1 < R →
      frobNorm ((U (x, 2)).1 - 1) ≤ (((x 0).val + (x 1).val : ℕ) : ℝ) * F_bg) ∧
    (∀ x : Site4D N, inBox4D R x → (x 3).val + 1 < R →
      frobNorm ((U (x, 3)).1 - 1) ≤ (((x 0).val + (x 1).val + (x 2).val : ℕ) : ℝ) * F_bg) := by
  have hbox_nat : ∀ k₀ k₁ k₂ k₃ : ℕ, k₀ < R → k₁ < R → k₂ < R → k₃ < R →
      inBox4D R (siteOfNat4D (N := N) k₀ k₁ k₂ k₃) := fun k₀ k₁ k₂ k₃ h0 h1 h2 h3 μ ↦ by
    have hv := siteOfNat4D_coord_val (N := N) k₀ k₁ k₂ k₃ (lt_of_lt_of_le h0 (hR_le 0))
      (lt_of_lt_of_le h1 (hR_le 1)) (lt_of_lt_of_le h2 (hR_le 2)) (lt_of_lt_of_le h3 (hR_le 3))
    fin_cases μ <;> simp [hv, h0, h1, h2, h3]
  have hmu0 : ∀ x : Site4D N, inBox4D R x → (x 0).val + 1 < R →
      frobNorm ((U (x, 0)).1 - 1) = 0 := fun x _ hx0 ↦ by
    rw [hax0 x hx0]; simp
  have hmu1_nat : ∀ k₀ k₁ k₂ k₃ : ℕ, k₀ < R → k₁ + 1 < R → k₂ < R → k₃ < R →
      frobNorm ((U (siteOfNat4D k₀ k₁ k₂ k₃, 1)).1 - 1) ≤ (k₀ : ℝ) * F_bg := by
    intro k₀
    induction k₀ with
    | zero =>
      intro k₁ k₂ k₃ h0 h1 h2 h3
      have hv := siteOfNat4D_coord_val (N := N) 0 k₁ k₂ k₃ (lt_of_lt_of_le h0 (hR_le 0))
        (lt_of_lt_of_le (by omega) (hR_le 1)) (lt_of_lt_of_le h2 (hR_le 2))
        (lt_of_lt_of_le h3 (hR_le 3))
      rw [hax1 _ hv.1 (by rw [hv.2.1]; exact h1)]
      simp
    | succ k₀ ih =>
      intro k₁ k₂ k₃ h0 h1 h2 h3
      have hv := siteOfNat4D_coord_val (N := N) k₀ k₁ k₂ k₃ (lt_of_lt_of_le (by omega) (hR_le 0))
        (lt_of_lt_of_le (by omega) (hR_le 1)) (lt_of_lt_of_le h2 (hR_le 2))
        (lt_of_lt_of_le h3 (hR_le 3))
      have hv' := siteOfNat4D_coord_val (N := N) k₀ (k₁ + 1) k₂ k₃
        (lt_of_lt_of_le (by omega) (hR_le 0)) (lt_of_lt_of_le h1 (hR_le 1))
        (lt_of_lt_of_le h2 (hR_le 2)) (lt_of_lt_of_le h3 (hR_le 3))
      have hstep := axial_plaq_step_dev_le U (siteOfNat4D k₀ k₁ k₂ k₃) (by decide : (0 : Fin 4) < 1)
        (hax0 _ (by rw [hv.1]; exact h0))
        (by rw [shiftSite4D_siteOfNat4D_1]; exact hax0 _ (by rw [hv'.1]; exact h0))
      rw [shiftSite4D_siteOfNat4D_0] at hstep
      have hP : frobNorm ((plaquetteHolonomy4D U
          ⟨siteOfNat4D k₀ k₁ k₂ k₃, ⟨⟨0, 1⟩, by decide⟩⟩).1 - 1) ≤ F_bg :=
        hF_plaq _ ⟨hbox_nat k₀ k₁ k₂ k₃ (by omega) (by omega) h2 h3,
          by dsimp only; rw [hv.1]; exact h0, by dsimp only; rw [hv.2.1]; exact h1⟩
      have hprev := ih k₁ k₂ k₃ (by omega) h1 h2 h3
      push_cast
      linarith
  have hmu2_0 : ∀ k₁ k₂ k₃ : ℕ, 0 < R → k₁ < R → k₂ + 1 < R → k₃ < R →
      frobNorm ((U (siteOfNat4D 0 k₁ k₂ k₃, 2)).1 - 1) ≤ (k₁ : ℝ) * F_bg := by
    intro k₁
    induction k₁ with
    | zero =>
      intro k₂ k₃ h0 h1 h2 h3
      have hv := siteOfNat4D_coord_val (N := N) 0 0 k₂ k₃ (lt_of_lt_of_le h0 (hR_le 0))
        (lt_of_lt_of_le h1 (hR_le 1)) (lt_of_lt_of_le (by omega) (hR_le 2))
        (lt_of_lt_of_le h3 (hR_le 3))
      rw [hax2 _ hv.1 hv.2.1 (by rw [hv.2.2.1]; exact h2)]
      simp
    | succ k₁ ih =>
      intro k₂ k₃ h0 h1 h2 h3
      have hv := siteOfNat4D_coord_val (N := N) 0 k₁ k₂ k₃ (lt_of_lt_of_le h0 (hR_le 0))
        (lt_of_lt_of_le (by omega) (hR_le 1)) (lt_of_lt_of_le (by omega) (hR_le 2))
        (lt_of_lt_of_le h3 (hR_le 3))
      have hv' := siteOfNat4D_coord_val (N := N) 0 k₁ (k₂ + 1) k₃ (lt_of_lt_of_le h0 (hR_le 0))
        (lt_of_lt_of_le (by omega) (hR_le 1)) (lt_of_lt_of_le h2 (hR_le 2))
        (lt_of_lt_of_le h3 (hR_le 3))
      have hstep := axial_plaq_step_dev_le U (siteOfNat4D 0 k₁ k₂ k₃) (by decide : (1 : Fin 4) < 2)
        (hax1 _ hv.1 (by rw [hv.2.1]; exact h1))
        (by rw [shiftSite4D_siteOfNat4D_2]; exact hax1 _ hv'.1 (by rw [hv'.2.1]; exact h1))
      rw [shiftSite4D_siteOfNat4D_1] at hstep
      have hP : frobNorm ((plaquetteHolonomy4D U
          ⟨siteOfNat4D 0 k₁ k₂ k₃, ⟨⟨1, 2⟩, by decide⟩⟩).1 - 1) ≤ F_bg :=
        hF_plaq _ ⟨hbox_nat 0 k₁ k₂ k₃ h0 (by omega) (by omega) h3,
          by dsimp only; rw [hv.2.1]; exact h1, by dsimp only; rw [hv.2.2.1]; exact h2⟩
      have hprev := ih k₂ k₃ h0 (by omega) h2 h3
      push_cast
      linarith
  have hmu2_nat : ∀ k₀ k₁ k₂ k₃ : ℕ, k₀ < R → k₁ < R → k₂ + 1 < R → k₃ < R →
      frobNorm ((U (siteOfNat4D k₀ k₁ k₂ k₃, 2)).1 - 1) ≤ ((k₀ + k₁ : ℕ) : ℝ) * F_bg := by
    intro k₀
    induction k₀ with
    | zero =>
      intro k₁ k₂ k₃ h0 h1 h2 h3
      simpa using hmu2_0 k₁ k₂ k₃ h0 h1 h2 h3
    | succ k₀ ih =>
      intro k₁ k₂ k₃ h0 h1 h2 h3
      have hv := siteOfNat4D_coord_val (N := N) k₀ k₁ k₂ k₃ (lt_of_lt_of_le (by omega) (hR_le 0))
        (lt_of_lt_of_le h1 (hR_le 1)) (lt_of_lt_of_le (by omega) (hR_le 2))
        (lt_of_lt_of_le h3 (hR_le 3))
      have hv' := siteOfNat4D_coord_val (N := N) k₀ k₁ (k₂ + 1) k₃
        (lt_of_lt_of_le (by omega) (hR_le 0)) (lt_of_lt_of_le h1 (hR_le 1))
        (lt_of_lt_of_le h2 (hR_le 2)) (lt_of_lt_of_le h3 (hR_le 3))
      have hstep := axial_plaq_step_dev_le U (siteOfNat4D k₀ k₁ k₂ k₃) (by decide : (0 : Fin 4) < 2)
        (hax0 _ (by rw [hv.1]; exact h0))
        (by rw [shiftSite4D_siteOfNat4D_2]; exact hax0 _ (by rw [hv'.1]; exact h0))
      rw [shiftSite4D_siteOfNat4D_0] at hstep
      have hP : frobNorm ((plaquetteHolonomy4D U
          ⟨siteOfNat4D k₀ k₁ k₂ k₃, ⟨⟨0, 2⟩, by decide⟩⟩).1 - 1) ≤ F_bg :=
        hF_plaq _ ⟨hbox_nat k₀ k₁ k₂ k₃ (by omega) h1 (by omega) h3,
          by dsimp only; rw [hv.1]; exact h0, by dsimp only; rw [hv.2.2.1]; exact h2⟩
      have hprev := ih k₁ k₂ k₃ (by omega) h1 h2 h3
      push_cast at hprev ⊢
      linarith
  have hmu3_00 : ∀ k₂ k₃ : ℕ, 0 < R → k₂ < R → k₃ + 1 < R →
      frobNorm ((U (siteOfNat4D 0 0 k₂ k₃, 3)).1 - 1) ≤ (k₂ : ℝ) * F_bg := by
    intro k₂
    induction k₂ with
    | zero =>
      intro k₃ h0 h2 h3
      have hv := siteOfNat4D_coord_val (N := N) 0 0 0 k₃ (lt_of_lt_of_le h0 (hR_le 0))
        (lt_of_lt_of_le h0 (hR_le 1)) (lt_of_lt_of_le h2 (hR_le 2))
        (lt_of_lt_of_le (by omega) (hR_le 3))
      rw [hax3 _ hv.1 hv.2.1 hv.2.2.1 (by rw [hv.2.2.2]; exact h3)]
      simp
    | succ k₂ ih =>
      intro k₃ h0 h2 h3
      have hv := siteOfNat4D_coord_val (N := N) 0 0 k₂ k₃ (lt_of_lt_of_le h0 (hR_le 0))
        (lt_of_lt_of_le h0 (hR_le 1)) (lt_of_lt_of_le (by omega) (hR_le 2))
        (lt_of_lt_of_le (by omega) (hR_le 3))
      have hv' := siteOfNat4D_coord_val (N := N) 0 0 k₂ (k₃ + 1) (lt_of_lt_of_le h0 (hR_le 0))
        (lt_of_lt_of_le h0 (hR_le 1)) (lt_of_lt_of_le (by omega) (hR_le 2))
        (lt_of_lt_of_le h3 (hR_le 3))
      have hstep := axial_plaq_step_dev_le U (siteOfNat4D 0 0 k₂ k₃) (by decide : (2 : Fin 4) < 3)
        (hax2 _ hv.1 hv.2.1 (by rw [hv.2.2.1]; exact h2))
        (by
          rw [shiftSite4D_siteOfNat4D_3]
          exact hax2 _ hv'.1 hv'.2.1 (by rw [hv'.2.2.1]; exact h2))
      rw [shiftSite4D_siteOfNat4D_2] at hstep
      have hP : frobNorm ((plaquetteHolonomy4D U
          ⟨siteOfNat4D 0 0 k₂ k₃, ⟨⟨2, 3⟩, by decide⟩⟩).1 - 1) ≤ F_bg :=
        hF_plaq _ ⟨hbox_nat 0 0 k₂ k₃ h0 h0 (by omega) (by omega),
          by dsimp only; rw [hv.2.2.1]; exact h2, by dsimp only; rw [hv.2.2.2]; exact h3⟩
      have hprev := ih k₃ h0 (by omega) h3
      push_cast
      linarith
  have hmu3_0 : ∀ k₁ k₂ k₃ : ℕ, 0 < R → k₁ < R → k₂ < R → k₃ + 1 < R →
      frobNorm ((U (siteOfNat4D 0 k₁ k₂ k₃, 3)).1 - 1) ≤ ((k₁ + k₂ : ℕ) : ℝ) * F_bg := by
    intro k₁
    induction k₁ with
    | zero =>
      intro k₂ k₃ h0 _ h2 h3
      simpa using hmu3_00 k₂ k₃ h0 h2 h3
    | succ k₁ ih =>
      intro k₂ k₃ h0 h1 h2 h3
      have hv := siteOfNat4D_coord_val (N := N) 0 k₁ k₂ k₃ (lt_of_lt_of_le h0 (hR_le 0))
        (lt_of_lt_of_le (by omega) (hR_le 1)) (lt_of_lt_of_le h2 (hR_le 2))
        (lt_of_lt_of_le (by omega) (hR_le 3))
      have hv' := siteOfNat4D_coord_val (N := N) 0 k₁ k₂ (k₃ + 1) (lt_of_lt_of_le h0 (hR_le 0))
        (lt_of_lt_of_le (by omega) (hR_le 1)) (lt_of_lt_of_le h2 (hR_le 2))
        (lt_of_lt_of_le h3 (hR_le 3))
      have hstep := axial_plaq_step_dev_le U (siteOfNat4D 0 k₁ k₂ k₃) (by decide : (1 : Fin 4) < 3)
        (hax1 _ hv.1 (by rw [hv.2.1]; exact h1))
        (by rw [shiftSite4D_siteOfNat4D_3]; exact hax1 _ hv'.1 (by rw [hv'.2.1]; exact h1))
      rw [shiftSite4D_siteOfNat4D_1] at hstep
      have hP : frobNorm ((plaquetteHolonomy4D U
          ⟨siteOfNat4D 0 k₁ k₂ k₃, ⟨⟨1, 3⟩, by decide⟩⟩).1 - 1) ≤ F_bg :=
        hF_plaq _ ⟨hbox_nat 0 k₁ k₂ k₃ h0 (by omega) h2 (by omega),
          by dsimp only; rw [hv.2.1]; exact h1, by dsimp only; rw [hv.2.2.2]; exact h3⟩
      have hprev := ih k₂ k₃ h0 (by omega) h2 h3
      push_cast at hprev ⊢
      linarith
  have hmu3_nat : ∀ k₀ k₁ k₂ k₃ : ℕ, k₀ < R → k₁ < R → k₂ < R → k₃ + 1 < R →
      frobNorm ((U (siteOfNat4D k₀ k₁ k₂ k₃, 3)).1 - 1) ≤ ((k₀ + k₁ + k₂ : ℕ) : ℝ) * F_bg := by
    intro k₀
    induction k₀ with
    | zero =>
      intro k₁ k₂ k₃ h0 h1 h2 h3
      simpa using hmu3_0 k₁ k₂ k₃ h0 h1 h2 h3
    | succ k₀ ih =>
      intro k₁ k₂ k₃ h0 h1 h2 h3
      have hv := siteOfNat4D_coord_val (N := N) k₀ k₁ k₂ k₃ (lt_of_lt_of_le (by omega) (hR_le 0))
        (lt_of_lt_of_le h1 (hR_le 1)) (lt_of_lt_of_le h2 (hR_le 2))
        (lt_of_lt_of_le (by omega) (hR_le 3))
      have hv' := siteOfNat4D_coord_val (N := N) k₀ k₁ k₂ (k₃ + 1)
        (lt_of_lt_of_le (by omega) (hR_le 0)) (lt_of_lt_of_le h1 (hR_le 1))
        (lt_of_lt_of_le h2 (hR_le 2)) (lt_of_lt_of_le h3 (hR_le 3))
      have hstep := axial_plaq_step_dev_le U (siteOfNat4D k₀ k₁ k₂ k₃) (by decide : (0 : Fin 4) < 3)
        (hax0 _ (by rw [hv.1]; exact h0))
        (by rw [shiftSite4D_siteOfNat4D_3]; exact hax0 _ (by rw [hv'.1]; exact h0))
      rw [shiftSite4D_siteOfNat4D_0] at hstep
      have hP : frobNorm ((plaquetteHolonomy4D U
          ⟨siteOfNat4D k₀ k₁ k₂ k₃, ⟨⟨0, 3⟩, by decide⟩⟩).1 - 1) ≤ F_bg :=
        hF_plaq _ ⟨hbox_nat k₀ k₁ k₂ k₃ (by omega) h1 h2 (by omega),
          by dsimp only; rw [hv.1]; exact h0, by dsimp only; rw [hv.2.2.2]; exact h3⟩
      have hprev := ih k₁ k₂ k₃ (by omega) h1 h2 h3
      push_cast at hprev ⊢
      linarith
  refine ⟨hmu0, ?_, ?_, ?_⟩
  · intro x hx hx1
    have h := hmu1_nat (x 0).val (x 1).val (x 2).val (x 3).val (hx 0) hx1 (hx 2) (hx 3)
    rwa [siteOfNat4D_val_eq] at h
  · intro x hx hx2
    have h := hmu2_nat (x 0).val (x 1).val (x 2).val (x 3).val (hx 0) (hx 1) hx2 (hx 3)
    rwa [siteOfNat4D_val_eq] at h
  · intro x hx hx3
    have h := hmu3_nat (x 0).val (x 1).val (x 2).val (x 3).val (hx 0) (hx 1) (hx 2) hx3
    rwa [siteOfNat4D_val_eq] at h

/-- **`LAGH2b` (`axialGauge_box_link_dev_le_three_R_Fbg`):**
    Uniform volume-independent radial axial-gauge bound: after `axialGaugeSite4D U`, every
    interior link `(x, μ)` of `B_R` satisfies `‖U'(x, μ) - 1‖_F ≤ 3 * (R - 1 : ℝ) * F_bg`
    independently of torus volume `∏ N μ` (curing global-Landau `1/q` IR divergence). -/
theorem axialGauge_box_link_dev_le_three_R_Fbg
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (R : ℕ) (hR1 : 1 ≤ R) (hR_le : ∀ μ : Fin 4, R ≤ N μ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    {F_bg : ℝ} (hF_nn : 0 ≤ F_bg)
    (hF_plaq : ∀ p : Plaquette4D N, plaqInBox4D R p →
      frobNorm ((plaquetteHolonomy4D U p).1 - 1) ≤ F_bg) :
    let U' := gaugeTransform4D (axialGaugeSite4D U) U
    ∀ (x : Site4D N) (μ : Fin 4), inBox4D R x → (x μ).val + 1 < R →
      frobNorm ((U' (x, μ)).1 - 1) ≤ 3 * ((R - 1 : ℕ) : ℝ) * F_bg := by
  dsimp only
  set U' := gaugeTransform4D (axialGaugeSite4D U) U
  have htree := axialGauge_tree_links_eq_one R hR_le U
  have hF' : ∀ p : Plaquette4D N, plaqInBox4D R p →
      frobNorm ((plaquetteHolonomy4D U' p).1 - 1) ≤ F_bg := fun p hp ↦ by
    rw [axialGauge_preserves_plaq_frobNorm]
    exact hF_plaq p hp
  have hcoord := axialGauge_link_dev_le_coordSum_mul_Fbg R hR_le U' htree.1 htree.2.1
    htree.2.2.1 htree.2.2.2 hF_nn hF'
  intro x μ hx hμ
  have h0 : (x 0).val ≤ R - 1 := by have := hx 0; omega
  have h1 : (x 1).val ≤ R - 1 := by have := hx 1; omega
  have h2 : (x 2).val ≤ R - 1 := by have := hx 2; omega
  have _ : 0 < R := hR1
  fin_cases μ
  · have h := hcoord.1 x hx hμ
    exact h.le.trans (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hF_nn)
  · have hle := hcoord.2.1 x hx hμ
    have hc : ((x 0).val : ℝ) ≤ 3 * ((R - 1 : ℕ) : ℝ) := by
      have : ((x 0).val : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h0
      linarith
    exact hle.trans (mul_le_mul_of_nonneg_right hc hF_nn)
  · have hle := hcoord.2.2.1 x hx hμ
    have hc : (((x 0).val + (x 1).val : ℕ) : ℝ) ≤ 3 * ((R - 1 : ℕ) : ℝ) := by
      have : (x 0).val + (x 1).val ≤ 3 * (R - 1) := by omega
      exact_mod_cast this
    exact hle.trans (mul_le_mul_of_nonneg_right hc hF_nn)
  · have hle := hcoord.2.2.2 x hx hμ
    have hc : (((x 0).val + (x 1).val + (x 2).val : ℕ) : ℝ) ≤ 3 * ((R - 1 : ℕ) : ℝ) := by
      have : (x 0).val + (x 1).val + (x 2).val ≤ 3 * (R - 1) := by omega
      exact_mod_cast this
    exact hle.trans (mul_le_mul_of_nonneg_right hc hF_nn)

/-- **`LAGH2c` (`axialGauge_unitCell_link_dev_le_three_Fbg`):**
    Exact `R = 2` (`2 × 2 × 2 × 2` single-block) specialization: `‖U'(x, μ) - 1‖_F ≤ 3 * F_bg`. -/
theorem axialGauge_unitCell_link_dev_le_three_Fbg
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (hN2 : ∀ μ : Fin 4, 2 ≤ N μ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    {F_bg : ℝ} (hF_nn : 0 ≤ F_bg)
    (hF_plaq : ∀ p : Plaquette4D N, plaqInBox4D 2 p →
      frobNorm ((plaquetteHolonomy4D U p).1 - 1) ≤ F_bg) :
    let U' := gaugeTransform4D (axialGaugeSite4D U) U
    ∀ (x : Site4D N) (μ : Fin 4), inBox4D 2 x → (x μ).val + 1 < 2 →
      frobNorm ((U' (x, μ)).1 - 1) ≤ 3 * F_bg := by
  dsimp only
  intro x μ hx hμ
  have h := axialGauge_box_link_dev_le_three_R_Fbg 2 (by omega) hN2 U hF_nn hF_plaq x μ hx hμ
  simpa using h


/-! ### Section 3 (`LAGH3`): Pointwise Local Three-Channel Wilson Hessian Perturbation Bounds -/

/-- The four links `(e₀, e₁, e₂, e₃)` bounding plaquette `p = (x, μ, ν)`. -/
def plaqFourLinks4D {N : Fin 4 → ℕ} (p : Plaquette4D N) : Fin 4 → Link4D N
  | ⟨0, _⟩ => (p.1, p.2.1.1)
  | ⟨1, _⟩ => (shiftSite4D p.1 p.2.1.1, p.2.1.2)
  | ⟨2, _⟩ => (shiftSite4D p.1 p.2.1.2, p.2.1.1)
  | ⟨3, _⟩ => (p.1, p.2.1.2)

/-- Local 4-link fluctuation energy `E_p(X) = ∑_{k : Fin 4} ‖X(e_k(p))‖_F²` at plaquette `p`. -/
def plaqFluctEnergy4D {N : Fin 4 → ℕ} {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) : ℝ :=
  ∑ k : Fin 4, frobNorm (X (plaqFourLinks4D p k)) ^ 2

/-- **`LAGH3a` (`plaqTransporter_sub_one_le`):**
    If every link `e_k` of plaquette `p` satisfies `‖U(e_k) - 1‖_F ≤ M`, then all three parallel
    transporters `W₁ = U₁`, `W₂ = U₁ U₂`, `W₄ = U₁ U₂ U₃⁻¹` satisfy `‖W_j - 1‖_F ≤ 3 * M`. -/
theorem plaqTransporter_sub_one_le {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (p : Plaquette4D N)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hU_le : ∀ k : Fin 4, frobNorm ((U (plaqFourLinks4D p k)).1 - 1) ≤ M) :
    let U₁ := U (plaqFourLinks4D p 0)
    let U₂ := U (plaqFourLinks4D p 1)
    let U₃ := U (plaqFourLinks4D p 2)
    frobNorm (U₁.1 - 1) ≤ 3 * M ∧
    frobNorm ((U₁ * U₂).1 - 1) ≤ 3 * M ∧
    frobNorm ((U₁ * U₂ * U₃⁻¹).1 - 1) ≤ 3 * M := by
  dsimp only
  have h1 := hU_le 0
  have h2 := hU_le 1
  have h3 := hU_le 2
  have h3inv : frobNorm (((U (plaqFourLinks4D p 2))⁻¹).1 - 1) ≤ M := by
    have heq : ((U (plaqFourLinks4D p 2))⁻¹).1 - 1 = ((U (plaqFourLinks4D p 2)).1 - 1)ᴴ := by
      change (U (plaqFourLinks4D p 2)).1ᴴ - 1 = _
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    rw [heq, frobNorm_conjTranspose]
    exact h3
  have h12 : frobNorm ((U (plaqFourLinks4D p 0) * U (plaqFourLinks4D p 1)).1 - 1) ≤ 2 * M := by
    have h := unitary_mul_sub_one_frobNorm_le_ecwh (U (plaqFourLinks4D p 0))
      (U (plaqFourLinks4D p 1))
    linarith
  have h123 : frobNorm ((U (plaqFourLinks4D p 0) * U (plaqFourLinks4D p 1) *
      (U (plaqFourLinks4D p 2))⁻¹).1 - 1) ≤ 3 * M := by
    have h := unitary_mul_sub_one_frobNorm_le_ecwh
      (U (plaqFourLinks4D p 0) * U (plaqFourLinks4D p 1)) (U (plaqFourLinks4D p 2))⁻¹
    linarith
  exact ⟨by linarith, by linarith, h123⟩

private lemma unitary_conj_sub_self_frobNorm_le {d : ℕ}
    (W : Matrix.unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (W.1 * A * W.1ᴴ - A) ≤ 2 * frobNorm (W.1 - 1) * frobNorm A := by
  have hsplit : W.1 * A * W.1ᴴ - A = (W.1 - 1) * A * W.1ᴴ + A * (W.1 - 1)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [hsplit]
  have h1 := frobNorm_add_le ((W.1 - 1) * A * W.1ᴴ) (A * (W.1 - 1)ᴴ)
  have h2 : frobNorm ((W.1 - 1) * A * W.1ᴴ) ≤ frobNorm (W.1 - 1) * frobNorm A := by
    have hu : frobNorm ((W.1 - 1) * A * W.1ᴴ) = frobNorm ((W.1 - 1) * A) :=
      frobNorm_unitary_mul_right ((W.1 - 1) * A) W⁻¹
    rw [hu]
    exact frobNorm_mul_le (W.1 - 1) A
  have h3 : frobNorm (A * (W.1 - 1)ᴴ) ≤ frobNorm (W.1 - 1) * frobNorm A := by
    calc frobNorm (A * (W.1 - 1)ᴴ)
        ≤ frobNorm A * frobNorm (W.1 - 1)ᴴ := frobNorm_mul_le A (W.1 - 1)ᴴ
      _ = frobNorm (W.1 - 1) * frobNorm A := by rw [frobNorm_conjTranspose, mul_comm]
  linarith

/-- **`LAGH3b` (`plaqBaseTransportedLinks_sub_flat_le`):**
    Under `‖U(e_k) - 1‖_F ≤ M`, every transported link generator satisfies
    `‖Y_k(U, X) - Y_k(1, X)‖_F ≤ 6 * M * ‖X(e_k)‖_F` and `‖Y_k(U, X)‖_F = ‖X(e_k)‖_F`. -/
theorem plaqBaseTransportedLinks_sub_flat_le {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hU_le : ∀ k : Fin 4, frobNorm ((U (plaqFourLinks4D p k)).1 - 1) ≤ M) (k : Fin 4) :
    frobNorm (plaqBaseTransportedLinks U X p k) = frobNorm (X (plaqFourLinks4D p k)) ∧
    frobNorm (plaqBaseTransportedLinks U X p k -
      plaqBaseTransportedLinks (fun _ ↦ 1) X p k) ≤
      6 * M * frobNorm (X (plaqFourLinks4D p k)) := by
  have ht := plaqTransporter_sub_one_le U p hM_nn hU_le
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
  have ht1 : frobNorm ((U (x, μ)).1 - 1) ≤ 3 * M := ht.1
  have ht2 : frobNorm ((U (x, μ) * U (shiftSite4D x μ, ν)).1 - 1) ≤ 3 * M := ht.2.1
  have ht3 : frobNorm ((U (x, μ) * U (shiftSite4D x μ, ν) *
      (U (shiftSite4D x ν, μ))⁻¹).1 - 1) ≤ 3 * M := ht.2.2
  fin_cases k
  · refine ⟨?_, ?_⟩
    · simp only [plaqBaseTransportedLinks, plaqFourLinks4D]
      exact frobNorm_conj_unitary_left (U (x, μ)) (X (x, μ))
    · simp only [plaqBaseTransportedLinks, plaqFourLinks4D, OneMemClass.coe_one,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      have h := unitary_conj_sub_self_frobNorm_le (U (x, μ)) (X (x, μ))
      have h1 : 2 * frobNorm ((U (x, μ)).1 - 1) ≤ 6 * M := by linarith [ht1]
      exact h.trans (mul_le_mul_of_nonneg_right h1 (frobNorm_nonneg _))
  · refine ⟨?_, ?_⟩
    · simp only [plaqBaseTransportedLinks, plaqFourLinks4D]
      exact frobNorm_conj_unitary_left (U (x, μ) * U (shiftSite4D x μ, ν)) (X (shiftSite4D x μ, ν))
    · simp only [plaqBaseTransportedLinks, plaqFourLinks4D, OneMemClass.coe_one,
        Matrix.conjTranspose_one, Matrix.one_mul, mul_one]
      have h := unitary_conj_sub_self_frobNorm_le (U (x, μ) * U (shiftSite4D x μ, ν))
        (X (shiftSite4D x μ, ν))
      have h2 : 2 * frobNorm ((U (x, μ) * U (shiftSite4D x μ, ν)).1 - 1) ≤ 6 * M := by
        linarith [ht2]
      exact h.trans (mul_le_mul_of_nonneg_right h2 (frobNorm_nonneg _))
  · refine ⟨?_, ?_⟩
    · simp only [plaqBaseTransportedLinks, plaqFourLinks4D, frobNorm_neg]
      exact frobNorm_conj_unitary_left (U (x, μ) * U (shiftSite4D x μ, ν)) (X (shiftSite4D x ν, μ))
    · simp only [plaqBaseTransportedLinks, plaqFourLinks4D, OneMemClass.coe_one,
        Matrix.conjTranspose_one, Matrix.one_mul, mul_one]
      have hneg' : -((U (x, μ) * U (shiftSite4D x μ, ν)).1 * X (shiftSite4D x ν, μ) *
            (U (x, μ) * U (shiftSite4D x μ, ν)).1ᴴ) - -X (shiftSite4D x ν, μ) =
          -((U (x, μ) * U (shiftSite4D x μ, ν)).1 * X (shiftSite4D x ν, μ) *
            (U (x, μ) * U (shiftSite4D x μ, ν)).1ᴴ - X (shiftSite4D x ν, μ)) := by abel
      rw [hneg', frobNorm_neg]
      have h := unitary_conj_sub_self_frobNorm_le (U (x, μ) * U (shiftSite4D x μ, ν))
        (X (shiftSite4D x ν, μ))
      have h2 : 2 * frobNorm ((U (x, μ) * U (shiftSite4D x μ, ν)).1 - 1) ≤ 6 * M := by
        linarith [ht2]
      exact h.trans (mul_le_mul_of_nonneg_right h2 (frobNorm_nonneg _))
  · refine ⟨?_, ?_⟩
    · simp only [plaqBaseTransportedLinks, plaqFourLinks4D, frobNorm_neg]
      exact frobNorm_conj_unitary_left
        (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹) (X (x, ν))
    · simp only [plaqBaseTransportedLinks, plaqFourLinks4D, OneMemClass.coe_one,
        Matrix.conjTranspose_one, Matrix.one_mul, mul_one, inv_one]
      have hneg' : -((U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹).1 *
            X (x, ν) * (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹).1ᴴ) -
            -X (x, ν) =
          -((U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹).1 * X (x, ν) *
            (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹).1ᴴ - X (x, ν)) := by
        abel
      rw [hneg', frobNorm_neg]
      have h := unitary_conj_sub_self_frobNorm_le
        (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹) (X (x, ν))
      have h3 : 2 * frobNorm ((U (x, μ) * U (shiftSite4D x μ, ν) *
          (U (shiftSite4D x ν, μ))⁻¹).1 - 1) ≤ 6 * M := by linarith [ht3]
      exact h.trans (mul_le_mul_of_nonneg_right h3 (frobNorm_nonneg _))

private lemma abs_frobInner_le_mul_lagh {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  by_cases hB : frobNorm B = 0
  · have hB0 : B = 0 := frobNorm_eq_zero.mp hB
    rw [hB0, frobInner_zero_right, abs_zero]
    exact mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
  · have hBpos : 0 < frobNorm B := lt_of_le_of_ne (frobNorm_nonneg B) (Ne.symm hB)
    have hq : ∀ t : ℝ, 0 ≤ frobNorm A ^ 2 + 2 * t * frobInner A B + t ^ 2 * frobNorm B ^ 2 := by
      intro t
      have h0 : 0 ≤ frobNorm (A + t • B) ^ 2 := sq_nonneg _
      rw [← frobInner_self_eq_frobNorm_sq, frobInner_add_left, frobInner_add_right,
        frobInner_add_right, frobInner_smul_left, frobInner_smul_right, frobInner_smul_left,
        frobInner_smul_right, frobInner_symm B A, frobInner_self_eq_frobNorm_sq,
        frobInner_self_eq_frobNorm_sq] at h0
      linarith
    have hquad := hq (-(frobInner A B / frobNorm B ^ 2))
    have hB2pos : 0 < frobNorm B ^ 2 := sq_pos_of_pos hBpos
    have hB2ne : frobNorm B ^ 2 ≠ 0 := ne_of_gt hB2pos
    have hsq : frobInner A B ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
      have h1 : 0 ≤ frobNorm A ^ 2 * frobNorm B ^ 2 - frobInner A B ^ 2 := by
        have h2 := mul_nonneg hquad hB2pos.le
        have h3 : (frobNorm A ^ 2 + 2 * -(frobInner A B / frobNorm B ^ 2) * frobInner A B +
            (-(frobInner A B / frobNorm B ^ 2)) ^ 2 * frobNorm B ^ 2) * frobNorm B ^ 2 =
            frobNorm A ^ 2 * frobNorm B ^ 2 - frobInner A B ^ 2 := by
          field_simp [hB2ne]; ring
        linarith
      nlinarith
    exact (sq_le_sq.mp hsq).trans_eq
      (abs_of_nonneg (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)))

private lemma frobNorm_unitarySinPart_le {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (unitarySinPart P) ≤ frobNorm (P - 1) := by
  have heq : unitarySinPart P = (1 / 2 : ℝ) • ((P - 1) - (P - 1)ᴴ) := by
    unfold unitarySinPart
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  rw [heq, frobNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsub := frobNorm_sub_le (P - 1) (P - 1)ᴴ
  rw [frobNorm_conjTranspose] at hsub
  linarith

/-- **`LAGH3c` (`axialGauge_box_plaq_threeChannel_perturbation_le`):**
    Exact pointwise local three-channel Wilson Hessian perturbation bounds at any plaquette `p`
    with `‖U(e_k) - 1‖_F ≤ M` and `‖P_p(U) - 1‖_F ≤ F_bg` (`0 ≤ M`, `0 ≤ F_bg`):
    1. `|q_curl(U, X, p) - q_curl(1, X, p)| ≤ (48 * M + 144 * M²) * E_p(X)`;
    2. `|q_cos(U, X, p)| ≤ 2 * F_bg² * E_p(X)` (exact `O(F_bg²)`, zero `R`-growth);
    3. `|q_para(U, X, p)| ≤ 3 * F_bg * E_p(X)` (exact `O(F_bg)`, zero `R`-growth). -/
theorem axialGauge_box_plaq_threeChannel_perturbation_le {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N)
    {M F_bg : ℝ} (hM_nn : 0 ≤ M) (_hF_nn : 0 ≤ F_bg)
    (hU_le : ∀ k : Fin 4, frobNorm ((U (plaqFourLinks4D p k)).1 - 1) ≤ M)
    (hP_le : frobNorm ((plaquetteHolonomy4D U p).1 - 1) ≤ F_bg) :
    |wilsonPlaqQuadCurl U X p - wilsonPlaqQuadCurl (fun _ ↦ 1) X p| ≤
      (48 * M + 144 * M ^ 2) * plaqFluctEnergy4D X p ∧
    |wilsonPlaqQuadCos U X p| ≤ 2 * F_bg ^ 2 * plaqFluctEnergy4D X p ∧
    |wilsonPlaqQuadPara U X p| ≤ 3 * F_bg * plaqFluctEnergy4D X p := by
  let a : Fin 4 → ℝ := fun k ↦ frobNorm (X (plaqFourLinks4D p k))
  let S : ℝ := ∑ k : Fin 4, a k
  let E : ℝ := plaqFluctEnergy4D X p
  have ha_nn : ∀ k : Fin 4, 0 ≤ a k := fun k ↦ frobNorm_nonneg _
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ ha_nn k
  have hS_sq : S ^ 2 ≤ 4 * E := by
    dsimp [S, E, plaqFluctEnergy4D, a]
    simp only [Fin.sum_univ_four]
    nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 0 - a 3),
      sq_nonneg (a 1 - a 2), sq_nonneg (a 1 - a 3), sq_nonneg (a 2 - a 3)]
  have hYk : ∀ k : Fin 4,
      frobNorm (plaqBaseTransportedLinks U X p k) = a k ∧
      frobNorm (plaqBaseTransportedLinks U X p k -
        plaqBaseTransportedLinks (fun _ ↦ 1) X p k) ≤ 6 * M * a k :=
    fun k ↦ plaqBaseTransportedLinks_sub_flat_le U X p hM_nn hU_le k
  have hY0_norm : ∀ k : Fin 4,
      frobNorm (plaqBaseTransportedLinks (fun _ ↦ 1) X p k) = a k := fun k ↦ by
    have h0 : ∀ j : Fin 4, frobNorm (((fun _ : Link4D N ↦ (1 : Matrix.unitaryGroup (Fin d) ℂ))
        (plaqFourLinks4D p j)).1 - 1) ≤ 0 := fun j ↦ by simp
    exact (plaqBaseTransportedLinks_sub_flat_le (fun _ ↦ 1) X p le_rfl h0 k).1
  have hC_le : frobNorm (plaqCovCurlExact U X p) ≤ S := by
    unfold plaqCovCurlExact
    have h1 := frobNorm_add_le
      (plaqBaseTransportedLinks U X p 0 + plaqBaseTransportedLinks U X p 1 +
        plaqBaseTransportedLinks U X p 2) (plaqBaseTransportedLinks U X p 3)
    have h2 := frobNorm_add_le
      (plaqBaseTransportedLinks U X p 0 + plaqBaseTransportedLinks U X p 1)
      (plaqBaseTransportedLinks U X p 2)
    have h3 := frobNorm_add_le (plaqBaseTransportedLinks U X p 0)
      (plaqBaseTransportedLinks U X p 1)
    rw [(hYk 3).1] at h1
    rw [(hYk 2).1] at h2
    rw [(hYk 0).1, (hYk 1).1] at h3
    dsimp [S]; simp only [Fin.sum_univ_four]; linarith
  have hC0_le : frobNorm (plaqCovCurlExact (fun _ ↦ 1) X p) ≤ S := by
    unfold plaqCovCurlExact
    have h1 := frobNorm_add_le
      (plaqBaseTransportedLinks (fun _ ↦ 1) X p 0 + plaqBaseTransportedLinks (fun _ ↦ 1) X p 1 +
        plaqBaseTransportedLinks (fun _ ↦ 1) X p 2)
      (plaqBaseTransportedLinks (fun _ ↦ 1) X p 3)
    have h2 := frobNorm_add_le
      (plaqBaseTransportedLinks (fun _ ↦ 1) X p 0 + plaqBaseTransportedLinks (fun _ ↦ 1) X p 1)
      (plaqBaseTransportedLinks (fun _ ↦ 1) X p 2)
    have h3 := frobNorm_add_le (plaqBaseTransportedLinks (fun _ ↦ 1) X p 0)
      (plaqBaseTransportedLinks (fun _ ↦ 1) X p 1)
    rw [hY0_norm 3] at h1
    rw [hY0_norm 2] at h2
    rw [hY0_norm 0, hY0_norm 1] at h3
    dsimp [S]; simp only [Fin.sum_univ_four]; linarith
  have hCd_le : frobNorm (plaqCovCurlExact U X p - plaqCovCurlExact (fun _ ↦ 1) X p) ≤
      6 * M * S := by
    have hsplit : plaqCovCurlExact U X p - plaqCovCurlExact (fun _ ↦ 1) X p =
        (plaqBaseTransportedLinks U X p 0 - plaqBaseTransportedLinks (fun _ ↦ 1) X p 0) +
        (plaqBaseTransportedLinks U X p 1 - plaqBaseTransportedLinks (fun _ ↦ 1) X p 1) +
        (plaqBaseTransportedLinks U X p 2 - plaqBaseTransportedLinks (fun _ ↦ 1) X p 2) +
        (plaqBaseTransportedLinks U X p 3 - plaqBaseTransportedLinks (fun _ ↦ 1) X p 3) := by
      unfold plaqCovCurlExact; abel
    rw [hsplit]
    have h1 := frobNorm_add_le
      ((plaqBaseTransportedLinks U X p 0 - plaqBaseTransportedLinks (fun _ ↦ 1) X p 0) +
        (plaqBaseTransportedLinks U X p 1 - plaqBaseTransportedLinks (fun _ ↦ 1) X p 1) +
        (plaqBaseTransportedLinks U X p 2 - plaqBaseTransportedLinks (fun _ ↦ 1) X p 2))
      (plaqBaseTransportedLinks U X p 3 - plaqBaseTransportedLinks (fun _ ↦ 1) X p 3)
    have h2 := frobNorm_add_le
      ((plaqBaseTransportedLinks U X p 0 - plaqBaseTransportedLinks (fun _ ↦ 1) X p 0) +
        (plaqBaseTransportedLinks U X p 1 - plaqBaseTransportedLinks (fun _ ↦ 1) X p 1))
      (plaqBaseTransportedLinks U X p 2 - plaqBaseTransportedLinks (fun _ ↦ 1) X p 2)
    have h3 := frobNorm_add_le
      (plaqBaseTransportedLinks U X p 0 - plaqBaseTransportedLinks (fun _ ↦ 1) X p 0)
      (plaqBaseTransportedLinks U X p 1 - plaqBaseTransportedLinks (fun _ ↦ 1) X p 1)
    dsimp [S]; simp only [Fin.sum_univ_four]
    linarith [(hYk 0).2, (hYk 1).2, (hYk 2).2, (hYk 3).2]
  have hcurl_bd : |wilsonPlaqQuadCurl U X p - wilsonPlaqQuadCurl (fun _ ↦ 1) X p| ≤
      (48 * M + 144 * M ^ 2) * E := by
    unfold wilsonPlaqQuadCurl
    set nC := frobNorm (plaqCovCurlExact U X p)
    set nC0 := frobNorm (plaqCovCurlExact (fun _ ↦ 1) X p)
    have hdiff_abs : |nC - nC0| ≤ 6 * M * S := by
      rw [abs_le]
      constructor
      · have htri := frobNorm_add_le (plaqCovCurlExact U X p)
          (plaqCovCurlExact (fun _ ↦ 1) X p - plaqCovCurlExact U X p)
        rw [add_sub_cancel, frobNorm_sub_rev] at htri
        linarith
      · have htri := frobNorm_add_le (plaqCovCurlExact (fun _ ↦ 1) X p)
          (plaqCovCurlExact U X p - plaqCovCurlExact (fun _ ↦ 1) X p)
        rw [add_sub_cancel] at htri
        linarith
    have hsum_le : nC + nC0 ≤ (2 + 6 * M) * S := by
      have htri := frobNorm_add_le (plaqCovCurlExact (fun _ ↦ 1) X p)
        (plaqCovCurlExact U X p - plaqCovCurlExact (fun _ ↦ 1) X p)
      rw [add_sub_cancel] at htri
      linarith
    have hprod : |nC ^ 2 - nC0 ^ 2| = |nC - nC0| * (nC + nC0) := by
      have hf : nC ^ 2 - nC0 ^ 2 = (nC - nC0) * (nC + nC0) := by ring
      rw [hf, abs_mul, abs_of_nonneg (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))]
    rw [hprod]
    have hstep1 : |nC - nC0| * (nC + nC0) ≤ (6 * M * S) * ((2 + 6 * M) * S) :=
      mul_le_mul hdiff_abs hsum_le (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) hM_nn) hS_nn)
    have hstep2 : (6 * M * S) * ((2 + 6 * M) * S) = (12 * M + 36 * M ^ 2) * S ^ 2 := by ring
    have hcoeff_nn : 0 ≤ 12 * M + 36 * M ^ 2 := by nlinarith
    calc |nC - nC0| * (nC + nC0)
        ≤ (12 * M + 36 * M ^ 2) * S ^ 2 := by linarith
      _ ≤ (12 * M + 36 * M ^ 2) * (4 * E) := mul_le_mul_of_nonneg_left hS_sq hcoeff_nn
      _ = (48 * M + 144 * M ^ 2) * E := by ring
  have hcos_bd : |wilsonPlaqQuadCos U X p| ≤ 2 * F_bg ^ 2 * E := by
    unfold wilsonPlaqQuadCos
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg _)]
    have hmul := frobNorm_mul_le (plaqCovCurlExact U X p) ((plaquetteHolonomy4D U p).1 - 1)ᴴ
    rw [frobNorm_conjTranspose] at hmul
    have hprod_le : frobNorm (plaqCovCurlExact U X p * ((plaquetteHolonomy4D U p).1 - 1)ᴴ) ≤
        S * F_bg :=
      hmul.trans (mul_le_mul hC_le hP_le (frobNorm_nonneg _) hS_nn)
    have hsq : frobNorm (plaqCovCurlExact U X p * ((plaquetteHolonomy4D U p).1 - 1)ᴴ) ^ 2 ≤
        S ^ 2 * F_bg ^ 2 := by
      have h := pow_le_pow_left₀ (frobNorm_nonneg _) hprod_le 2
      rw [mul_pow] at h
      exact h
    have h1 : (1 / 2 : ℝ) * (S ^ 2 * F_bg ^ 2) ≤ (1 / 2 : ℝ) * ((4 * E) * F_bg ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS_sq (sq_nonneg F_bg)) (by norm_num)
    linarith
  have hpara_bd : |wilsonPlaqQuadPara U X p| ≤ 3 * F_bg * E := by
    unfold wilsonPlaqQuadPara
    have hcs := abs_frobInner_le_mul_lagh (plaqCommutatorSumExact U X p)
      (unitarySinPart (plaquetteHolonomy4D U p).1)
    have hsin : frobNorm (unitarySinPart (plaquetteHolonomy4D U p).1) ≤ F_bg :=
      (frobNorm_unitarySinPart_le _).trans hP_le
    have hpair : ∀ i j : Fin 4,
        frobNorm (plaqBaseTransportedLinks U X p i * plaqBaseTransportedLinks U X p j -
          plaqBaseTransportedLinks U X p j * plaqBaseTransportedLinks U X p i) ≤
          a i ^ 2 + a j ^ 2 := fun i j ↦ by
      have hsub := frobNorm_sub_le
        (plaqBaseTransportedLinks U X p i * plaqBaseTransportedLinks U X p j)
        (plaqBaseTransportedLinks U X p j * plaqBaseTransportedLinks U X p i)
      have hm1 := frobNorm_mul_le (plaqBaseTransportedLinks U X p i)
        (plaqBaseTransportedLinks U X p j)
      have hm2 := frobNorm_mul_le (plaqBaseTransportedLinks U X p j)
        (plaqBaseTransportedLinks U X p i)
      rw [(hYk i).1, (hYk j).1] at hm1 hm2
      nlinarith [sq_nonneg (a i - a j)]
    have hM_le : frobNorm (plaqCommutatorSumExact U X p) ≤ 3 * E := by
      unfold plaqCommutatorSumExact plaqCommutatorBilin
      dsimp only
      have h1 := frobNorm_add_le
        ((plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 1 -
          plaqBaseTransportedLinks U X p 1 * plaqBaseTransportedLinks U X p 0) +
         (plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 2 -
          plaqBaseTransportedLinks U X p 2 * plaqBaseTransportedLinks U X p 0) +
         (plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 3 -
          plaqBaseTransportedLinks U X p 3 * plaqBaseTransportedLinks U X p 0) +
         (plaqBaseTransportedLinks U X p 1 * plaqBaseTransportedLinks U X p 2 -
          plaqBaseTransportedLinks U X p 2 * plaqBaseTransportedLinks U X p 1) +
         (plaqBaseTransportedLinks U X p 1 * plaqBaseTransportedLinks U X p 3 -
          plaqBaseTransportedLinks U X p 3 * plaqBaseTransportedLinks U X p 1))
        (plaqBaseTransportedLinks U X p 2 * plaqBaseTransportedLinks U X p 3 -
          plaqBaseTransportedLinks U X p 3 * plaqBaseTransportedLinks U X p 2)
      have h2 := frobNorm_add_le
        ((plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 1 -
          plaqBaseTransportedLinks U X p 1 * plaqBaseTransportedLinks U X p 0) +
         (plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 2 -
          plaqBaseTransportedLinks U X p 2 * plaqBaseTransportedLinks U X p 0) +
         (plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 3 -
          plaqBaseTransportedLinks U X p 3 * plaqBaseTransportedLinks U X p 0) +
         (plaqBaseTransportedLinks U X p 1 * plaqBaseTransportedLinks U X p 2 -
          plaqBaseTransportedLinks U X p 2 * plaqBaseTransportedLinks U X p 1))
        (plaqBaseTransportedLinks U X p 1 * plaqBaseTransportedLinks U X p 3 -
          plaqBaseTransportedLinks U X p 3 * plaqBaseTransportedLinks U X p 1)
      have h3 := frobNorm_add_le
        ((plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 1 -
          plaqBaseTransportedLinks U X p 1 * plaqBaseTransportedLinks U X p 0) +
         (plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 2 -
          plaqBaseTransportedLinks U X p 2 * plaqBaseTransportedLinks U X p 0) +
         (plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 3 -
          plaqBaseTransportedLinks U X p 3 * plaqBaseTransportedLinks U X p 0))
        (plaqBaseTransportedLinks U X p 1 * plaqBaseTransportedLinks U X p 2 -
          plaqBaseTransportedLinks U X p 2 * plaqBaseTransportedLinks U X p 1)
      have h4 := frobNorm_add_le
        ((plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 1 -
          plaqBaseTransportedLinks U X p 1 * plaqBaseTransportedLinks U X p 0) +
         (plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 2 -
          plaqBaseTransportedLinks U X p 2 * plaqBaseTransportedLinks U X p 0))
        (plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 3 -
          plaqBaseTransportedLinks U X p 3 * plaqBaseTransportedLinks U X p 0)
      have h5 := frobNorm_add_le
        (plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 1 -
          plaqBaseTransportedLinks U X p 1 * plaqBaseTransportedLinks U X p 0)
        (plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 2 -
          plaqBaseTransportedLinks U X p 2 * plaqBaseTransportedLinks U X p 0)
      dsimp [E, plaqFluctEnergy4D, a]
      simp only [Fin.sum_univ_four]
      linarith [hpair 0 1, hpair 0 2, hpair 0 3, hpair 1 2, hpair 1 3, hpair 2 3]
    have hE_nn : 0 ≤ E := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    calc |frobInner (plaqCommutatorSumExact U X p) (unitarySinPart (plaquetteHolonomy4D U p).1)|
        ≤ frobNorm (plaqCommutatorSumExact U X p) *
            frobNorm (unitarySinPart (plaquetteHolonomy4D U p).1) := hcs
      _ ≤ (3 * E) * F_bg :=
            mul_le_mul hM_le hsin (frobNorm_nonneg _) (by linarith)
      _ = 3 * F_bg * E := by ring
  exact ⟨hcurl_bd, hcos_bd, hpara_bd⟩

/-! ### Section 4 (`LAGH4`): Local-Box Total Wilson Hessian Envelope & `linkHaar4D` Weld -/

private lemma plaqInBox4D_links_inBox {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {R : ℕ} (hR_le : ∀ μ : Fin 4, R ≤ N μ) {p : Plaquette4D N}
    (hp : plaqInBox4D R p) (k : Fin 4) :
    inBox4D R (plaqFourLinks4D p k).1 ∧
      ((plaqFourLinks4D p k).1 (plaqFourLinks4D p k).2).val + 1 < R := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
  rcases hp with ⟨hx, hμ, hν⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  have hμN : (x μ).val + 1 < N μ := lt_of_lt_of_le hμ (hR_le μ)
  have hνN : (x ν).val + 1 < N ν := lt_of_lt_of_le hν (hR_le ν)
  have hbox1 : inBox4D R (shiftSite4D x μ) := fun ρ ↦ by
    by_cases hρ : ρ = μ
    · rw [hρ, shiftSite4D_coord_val_of_lt x μ hμN]
      exact hμ
    · rw [shiftSite4D_coord_val_of_ne x hρ]
      exact hx ρ
  have hdir1 : (shiftSite4D x μ ν).val + 1 < R := by
    rw [shiftSite4D_coord_val_of_ne x hne.symm]
    exact hν
  have hbox2 : inBox4D R (shiftSite4D x ν) := fun ρ ↦ by
    by_cases hρ : ρ = ν
    · rw [hρ, shiftSite4D_coord_val_of_lt x ν hνN]
      exact hν
    · rw [shiftSite4D_coord_val_of_ne x hρ]
      exact hx ρ
  have hdir2 : (shiftSite4D x ν μ).val + 1 < R := by
    rw [shiftSite4D_coord_val_of_ne x hne]
    exact hμ
  fin_cases k
  · exact ⟨hx, hμ⟩
  · exact ⟨hbox1, hdir1⟩
  · exact ⟨hbox2, hdir2⟩
  · exact ⟨hx, hν⟩

/-- **`LAGH4a` (`axialGauge_localBox_totalHessian_perturbation_le`):**
    Complete volume-independent local-box perturbation bound for the full 3-channel Wilson Hessian
    after `axialGaugeSite4D U`, across any finite set `S` of interior plaquettes in `B_R`. -/
theorem axialGauge_localBox_totalHessian_perturbation_le
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (R : ℕ) (hR1 : 1 ≤ R) (hR_le : ∀ μ : Fin 4, R ≤ N μ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    {F_bg : ℝ} (hF_nn : 0 ≤ F_bg)
    (hF_plaq : ∀ p : Plaquette4D N, plaqInBox4D R p →
      frobNorm ((plaquetteHolonomy4D U p).1 - 1) ≤ F_bg)
    (S : Finset (Plaquette4D N)) (hS : ∀ p ∈ S, plaqInBox4D R p)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    let U' := gaugeTransform4D (axialGaugeSite4D U) U
    let M_R : ℝ := 3 * ((R - 1 : ℕ) : ℝ) * F_bg
    |∑ p ∈ S, ((wilsonPlaqQuadCurl U' X p + wilsonPlaqQuadCos U' X p +
        wilsonPlaqQuadPara U' X p) - wilsonPlaqQuadCurl (fun _ ↦ 1) X p)| ≤
      (48 * M_R + 144 * M_R ^ 2 + 2 * F_bg ^ 2 + 3 * F_bg) *
        ∑ p ∈ S, plaqFluctEnergy4D X p := by
  dsimp only
  set U' := gaugeTransform4D (axialGaugeSite4D U) U
  set M_R : ℝ := 3 * ((R - 1 : ℕ) : ℝ) * F_bg
  have hM_nn : 0 ≤ M_R := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hF_nn
  have hbox := axialGauge_box_link_dev_le_three_R_Fbg R hR1 hR_le U hF_nn hF_plaq
  have hpt : ∀ p ∈ S,
      |(wilsonPlaqQuadCurl U' X p + wilsonPlaqQuadCos U' X p + wilsonPlaqQuadPara U' X p) -
        wilsonPlaqQuadCurl (fun _ ↦ 1) X p| ≤
      (48 * M_R + 144 * M_R ^ 2 + 2 * F_bg ^ 2 + 3 * F_bg) * plaqFluctEnergy4D X p := by
    intro p hp
    have hpin := hS p hp
    have hU_le : ∀ k : Fin 4, frobNorm ((U' (plaqFourLinks4D p k)).1 - 1) ≤ M_R := fun k ↦ by
      have hlk := plaqInBox4D_links_inBox hR_le hpin k
      exact hbox (plaqFourLinks4D p k).1 (plaqFourLinks4D p k).2 hlk.1 hlk.2
    have hP_le : frobNorm ((plaquetteHolonomy4D U' p).1 - 1) ≤ F_bg := by
      rw [axialGauge_preserves_plaq_frobNorm]
      exact hF_plaq p hpin
    have h3 := axialGauge_box_plaq_threeChannel_perturbation_le U' X p hM_nn hF_nn hU_le hP_le
    have htri : |(wilsonPlaqQuadCurl U' X p + wilsonPlaqQuadCos U' X p +
        wilsonPlaqQuadPara U' X p) - wilsonPlaqQuadCurl (fun _ ↦ 1) X p| ≤
        |wilsonPlaqQuadCurl U' X p - wilsonPlaqQuadCurl (fun _ ↦ 1) X p| +
          |wilsonPlaqQuadCos U' X p| + |wilsonPlaqQuadPara U' X p| := by
      have heq : (wilsonPlaqQuadCurl U' X p + wilsonPlaqQuadCos U' X p +
          wilsonPlaqQuadPara U' X p) - wilsonPlaqQuadCurl (fun _ ↦ 1) X p =
          ((wilsonPlaqQuadCurl U' X p - wilsonPlaqQuadCurl (fun _ ↦ 1) X p) +
            wilsonPlaqQuadCos U' X p) + wilsonPlaqQuadPara U' X p := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith [h3.1, h3.2.1, h3.2.2]
  calc |∑ p ∈ S, ((wilsonPlaqQuadCurl U' X p + wilsonPlaqQuadCos U' X p +
          wilsonPlaqQuadPara U' X p) - wilsonPlaqQuadCurl (fun _ ↦ 1) X p)|
      ≤ ∑ p ∈ S, |(wilsonPlaqQuadCurl U' X p + wilsonPlaqQuadCos U' X p +
          wilsonPlaqQuadPara U' X p) - wilsonPlaqQuadCurl (fun _ ↦ 1) X p| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (48 * M_R + 144 * M_R ^ 2 + 2 * F_bg ^ 2 + 3 * F_bg) *
          plaqFluctEnergy4D X p := Finset.sum_le_sum hpt
    _ = (48 * M_R + 144 * M_R ^ 2 + 2 * F_bg ^ 2 + 3 * F_bg) *
          ∑ p ∈ S, plaqFluctEnergy4D X p := by rw [← Finset.mul_sum]

/-- **`LAGH4b` (`axialGauge_faithfulCarrier_localBox_hessian_envelope`):**
    Complete lattice-measure (`linkHaar4D G`) instantiation across every `FaithfulGaugeCarrier G d`
    (instantiated on `4D SU(2)` and `#P1 4D SU(3)`): for `linkHaar4D G`-almost-every `U`, whenever
    the interior plaquettes of `B_R` satisfy `‖P_p(U) - 1‖_F ≤ F_bg`, `axialGaugeSite4D` preserves
    all plaquette curvature norms and yields the volume-independent `O(R · F_bg)` local Wilson
    Hessian perturbation bound with zero `1/q` IR divergence. -/
theorem axialGauge_faithfulCarrier_localBox_hessian_envelope
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (R : ℕ) (hR1 : 1 ≤ R) (hR_le : ∀ μ : Fin 4, R ≤ N μ)
    {F_bg : ℝ} (hF_nn : 0 ≤ F_bg)
    (S : Finset (Plaquette4D N)) (hS : ∀ p ∈ S, plaqInBox4D R p) :
    linkHaar4D G N (Set.univ : Set (Link4D N → G)) = 1 ∧
    ∀ᵐ U : Link4D N → G ∂(linkHaar4D G N),
      let U_mat := carrierLinkUnitary F U
      (∀ p : Plaquette4D N, plaqInBox4D R p →
        frobNorm ((plaquetteHolonomy4D U_mat p).1 - 1) ≤ F_bg) →
      let U' := gaugeTransform4D (axialGaugeSite4D U_mat) U_mat
      let M_R : ℝ := 3 * ((R - 1 : ℕ) : ℝ) * F_bg
      (∀ p : Plaquette4D N,
        frobNorm ((plaquetteHolonomy4D U' p).1 - 1) =
          frobNorm ((plaquetteHolonomy4D U_mat p).1 - 1)) ∧
      (∀ X : Link4D N → Matrix (Fin d) (Fin d) ℂ,
        |∑ p ∈ S, ((wilsonPlaqQuadCurl U' X p + wilsonPlaqQuadCos U' X p +
            wilsonPlaqQuadPara U' X p) - wilsonPlaqQuadCurl (fun _ ↦ 1) X p)| ≤
          (48 * M_R + 144 * M_R ^ 2 + 2 * F_bg ^ 2 + 3 * F_bg) *
            ∑ p ∈ S, plaqFluctEnergy4D X p) := by
  refine ⟨measure_univ, Filter.Eventually.of_forall fun U hF_plaq ↦ ?_⟩
  dsimp only
  set U_mat := carrierLinkUnitary F U
  exact ⟨fun p ↦ axialGauge_preserves_plaq_frobNorm (axialGaugeSite4D U_mat) U_mat p,
    fun X ↦ axialGauge_localBox_totalHessian_perturbation_le R hR1 hR_le U_mat hF_nn hF_plaq
      S hS X⟩

end

end Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
