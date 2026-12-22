/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
import Aperanton.HaarMomentsOfProductsOfLinearFormsOnSU2UpToTheSixthOrder4D

/-!
# The characters of closed walks are orthonormal, and the layer less their terms is of positive type

Namespace
`Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D`.

* `integral_charPlaq_walk_mul_eq_zero`, `integral_charPlaq_walk_sq`: UNDER THE HAAR MEASURE OF
  THE SLICE. For a walk `g` of SU(2) with different links and a link `e` of it: the integral of
  the character of the walk times a continuous function that does not depend on the link `e` is
  zero, and the integral of the square of the character is one.
* `layerOf_wilsonP_comm`: the layer of Wilson's weight is symmetric in its two slices.
* `posForm_sub_rankOne`, `posForm_sub_sum`: KERNELS. On a compact space with a finite measure,
  for a continuous kernel `k` whose form `∫∫ f(x) k(x, y) f(y)` is not negative at every
  continuous `f`, and continuous functions `φ i` that are orthonormal and satisfy
  `∫ k(x, y) φ i (y) = lam i · φ i (x)` and `∫ φ i (x) k(x, y) = lam i · φ i (y)`: the form of
  `k(x, y) − Σ_i lam i · φ i (x) φ i (y)` is not negative at every continuous `f`.
* `layer_sub_cycles_posForm`: THE LAYER LESS THE TERMS OF A FAMILY OF CLOSED WALKS. For
  `β ≥ 0`, a finite family of closed walks `g i` with different links, not empty, and such
  that of every two of them one holds a link that the other does not: the form of
  `layerOf V W − vacLevel (1 + Σ_i t^(length (g i)) χ(g i, V) χ(g i, W))`, `t = spinLevel 1 β`,
  is not negative at every continuous function of the slice.

The proofs: a link of a walk is integrated first, and the Haar integral of the character of
`A y B` over `y` is zero while that of its square is one (the moments of the orders one and
two of the linear forms); a kernel less the term of one orthonormal eigenfunction is the form
at `f − (∫ f φ) φ`, and the remaining functions stay eigenfunctions with their values.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.BondMoveDecimation4D (Plane4 tempPlane tempW spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (integral_slice_resample)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.SU2HotWitness (charPlaq_eq)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
open Aperanton.HaarMomentsOfProductsOfLinearFormsOnSU2UpToTheSixthOrder4D
  (charPlaq_mul_eq_lin integral_lin_one integral_charPlaq_mul_two)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. A walk at one of its links -/

section Split

variable {G : Type*} [Group G] {M : Fin 3 → ℕ}

theorem walkVal_append (g₁ g₂ : List (Link3D M × Bool)) (V : Link3D M → G) :
    walkVal (g₁ ++ g₂) V = walkVal g₁ V * walkVal g₂ V := by
  unfold walkVal
  rw [List.map_append, List.prod_append]

theorem walkVal_update_of_not_mem (g : List (Link3D M × Bool)) {e : Link3D M}
    (he : e ∉ g.map Prod.fst) (U : Link3D M → G) (y : G) :
    walkVal g (Function.update U e y) = walkVal g U := by
  induction g with
  | nil => rfl
  | cons x g ih =>
      have hx : x.1 ≠ e := fun h ↦ he (List.mem_cons.mpr (Or.inl h.symm))
      have hg : e ∉ g.map Prod.fst := fun h ↦ he (List.mem_cons.mpr (Or.inr h))
      rw [walkVal_cons, walkVal_cons, ih hg, Function.update_of_ne hx]

/-- A walk with different links, with one of its links replaced: the member along the walk is
a member before the link, the new value in the direction of the link, and a member after it. -/
theorem exists_walkVal_update (g : List (Link3D M × Bool)) {e : Link3D M}
    (hnd : (g.map Prod.fst).Nodup) (he : e ∈ g.map Prod.fst) :
    ∃ (b : Bool) (g₁ g₂ : List (Link3D M × Bool)), ∀ (U : Link3D M → G) (y : G),
      walkVal g (Function.update U e y) = walkVal g₁ U * dirVal b y * walkVal g₂ U := by
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp he
  obtain ⟨g₁, g₂, rfl⟩ := List.append_of_mem hx
  have hmap : (g₁ ++ x :: g₂).map Prod.fst = g₁.map Prod.fst ++ e :: g₂.map Prod.fst := by
    rw [List.map_append, List.map_cons, hxe]
  rw [hmap] at hnd
  have h2 := List.nodup_cons.mp (List.nodup_middle.mp hnd)
  have h1 : e ∉ g₁.map Prod.fst := fun h ↦ h2.1 (List.mem_append.mpr (Or.inl h))
  have h3 : e ∉ g₂.map Prod.fst := fun h ↦ h2.1 (List.mem_append.mpr (Or.inr h))
  refine ⟨x.2, g₁, g₂, fun U y ↦ ?_⟩
  rw [walkVal_append, walkVal_cons, walkVal_update_of_not_mem g₁ h1,
    walkVal_update_of_not_mem g₂ h3, hxe, Function.update_self, mul_assoc]

end Split

/-! ## Section 2. One link under the Haar measure -/

section OneLink

theorem integral_dirVal (b : Bool) (F : SU2Group → ℝ) :
    ∫ y, F (dirVal b y) ∂(probHaar SU2Group) = ∫ y, F y ∂(probHaar SU2Group) := by
  cases b
  · rfl
  · exact integral_inv_eq_self F (probHaar SU2Group)

theorem charPlaq_one : χ (1 : SU2Group) = 2 := by
  rw [charPlaq_eq]
  simp

theorem charPlaq_sandwich (A B z : SU2Group) : χ (A * z * B) = χ (z * (B * A)) := by
  have h : A * z * B = A * (z * (B * A)) * A⁻¹ := by group
  rw [h, charPlaq_conj SU2Group su2FundRep]

/-- The Haar integral of the character of a member with one factor integrated is zero. -/
theorem integral_charPlaq_sandwich (b : Bool) (A B : SU2Group) :
    ∫ y, χ (A * dirVal b y * B) ∂(probHaar SU2Group) = 0 := by
  rw [integral_dirVal b fun z ↦ χ (A * z * B)]
  simp only [charPlaq_sandwich]
  simp only [charPlaq_mul_eq_lin]
  exact integral_lin_one _

/-- The Haar integral of the square of the character of a member with one factor integrated
is one. -/
theorem integral_charPlaq_sandwich_sq (b : Bool) (A B : SU2Group) :
    ∫ y, χ (A * dirVal b y * B) * χ (A * dirVal b y * B) ∂(probHaar SU2Group) = 1 := by
  rw [integral_dirVal b fun z ↦ χ (A * z * B) * χ (A * z * B)]
  simp only [charPlaq_sandwich]
  rw [integral_charPlaq_mul_two, inv_mul_cancel, charPlaq_one]
  norm_num

end OneLink

/-! ## Section 3. Walks under the Haar measure of the slice -/

section Slice

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "μS" => sliceHaar3D SU2Group M

/-- One link of the slice is integrated first, for a real function. -/
theorem integral_slice_resample_real (e : Link3D M) {F : (Link3D M → SU2Group) → ℝ}
    (hF : Continuous F) :
    ∫ V, F V ∂μS = ∫ V, ∫ x, F (Function.update V e x) ∂(probHaar SU2Group) ∂μS := by
  have hF' : Continuous fun V : Link3D M → SU2Group ↦ ((F V : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hF
  have h := integral_slice_resample SU2Group e hF'
  simp only [integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

/-- **A walk against a function that does not hold one of its links.** -/
theorem integral_charPlaq_walk_mul_eq_zero {g : List (Link3D M × Bool)} {e : Link3D M}
    (hnd : (g.map Prod.fst).Nodup) (he : e ∈ g.map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ (U : Link3D M → SU2Group) (y : SU2Group), Φ (Function.update U e y) = Φ U) :
    ∫ U, χ (walkVal g U) * Φ U ∂μS = 0 := by
  obtain ⟨b, g₁, g₂, hval⟩ := exists_walkVal_update (G := SU2Group) g hnd he
  have hF : Continuous fun U : Link3D M → SU2Group ↦ χ (walkVal g U) * Φ U :=
    ((continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)).mul hΦc
  rw [integral_slice_resample_real e hF]
  have h : ∀ U : Link3D M → SU2Group,
      ∫ y, χ (walkVal g (Function.update U e y)) * Φ (Function.update U e y)
        ∂(probHaar SU2Group) = 0 := by
    intro U
    simp only [hval, hΦ]
    rw [integral_mul_const, integral_charPlaq_sandwich, zero_mul]
  simp only [h, integral_zero]

/-- **The square of the character of a walk with different links has the Haar mean one.** -/
theorem integral_charPlaq_walk_sq {g : List (Link3D M × Bool)} {e : Link3D M}
    (hnd : (g.map Prod.fst).Nodup) (he : e ∈ g.map Prod.fst) :
    ∫ U, χ (walkVal g U) * χ (walkVal g U) ∂μS = 1 := by
  obtain ⟨b, g₁, g₂, hval⟩ := exists_walkVal_update (G := SU2Group) g hnd he
  have hF : Continuous fun U : Link3D M → SU2Group ↦ χ (walkVal g U) * χ (walkVal g U) :=
    ((continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)).mul
      ((continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g))
  rw [integral_slice_resample_real e hF]
  simp only [hval, integral_charPlaq_sandwich_sq]
  rw [integral_const, probReal_univ, one_smul]

/-- The time-like squares of one layer with the two slices exchanged and the gauge members
inverted. -/
theorem tempW_inv_swap (β : ℝ) (τ : Site3D M → SU2Group) (V W : Link3D M → SU2Group) :
    tempW SU2Group (wilsonP χ β) τ⁻¹ W V = tempW SU2Group (wilsonP χ β) τ V W := by
  unfold tempW
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have h : τ⁻¹ e.1 * V e * (τ⁻¹ (shiftSite3D e.1 e.2))⁻¹ * (W e)⁻¹ =
      (τ e.1)⁻¹ * (τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹)⁻¹ *
        ((τ e.1)⁻¹)⁻¹ := by
    simp only [Pi.inv_apply]
    group
  change Real.exp (β * χ (τ⁻¹ e.1 * V e * (τ⁻¹ (shiftSite3D e.1 e.2))⁻¹ * (W e)⁻¹)) =
    Real.exp (β * χ (τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹))
  rw [h, charPlaq_conj SU2Group su2FundRep, charPlaq_inv SU2Group su2FundRep]

/-- **The layer of Wilson's weight is symmetric in its two slices.** -/
theorem layerOf_wilsonP_comm (β : ℝ) (V W : Link3D M → SU2Group) :
    layerOf SU2Group M (wilsonP χ β) V W = layerOf SU2Group M (wilsonP χ β) W V := by
  let _inst : Measure.IsInvInvariant (siteHaar3D SU2Group M) := by
    unfold siteHaar3D; infer_instance
  unfold layerOf
  rw [← integral_inv_eq_self (fun τ : Site3D M → SU2Group ↦
    tempW SU2Group (wilsonP χ β) τ W V) (siteHaar3D SU2Group M)]
  simp only [tempW_inv_swap]

end Slice

/-! ## Section 4. A kernel of positive type less the terms of orthonormal eigenfunctions -/

section Kernels

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

omit [SecondCountableTopology X] in
private lemma cInt {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **A kernel of positive type less the term of one eigenfunction of norm one.** -/
theorem posForm_sub_rankOne (k : X → X → ℝ) (hk : Continuous fun p : X × X ↦ k p.1 p.2)
    (hpos : ∀ f : X → ℝ, Continuous f → 0 ≤ ∫ x, f x * ∫ y, k x y * f y ∂μ ∂μ)
    {φ : X → ℝ} (hφ : Continuous φ) (hφ1 : ∫ x, φ x * φ x ∂μ = 1) (lam : ℝ)
    (hr : ∀ x, ∫ y, k x y * φ y ∂μ = lam * φ x)
    (hl : ∀ y, ∫ x, φ x * k x y ∂μ = lam * φ y)
    {f : X → ℝ} (hf : Continuous f) :
    0 ≤ ∫ x, f x * ∫ y, (k x y - lam * (φ x * φ y)) * f y ∂μ ∂μ := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∫ x, f x * φ x ∂μ := ⟨_, rfl⟩
  have hky : ∀ x, Continuous fun y ↦ k x y := fun x ↦
    hk.comp (continuous_const.prodMk continuous_id)
  have hKf : Continuous fun x ↦ ∫ y, k x y * f y ∂μ :=
    continuous_integral_compact μ (fun x y ↦ k x y * f y) (hk.mul (hf.comp continuous_snd))
  have hin : ∀ x, ∫ y, k x y * (f y - a * φ y) ∂μ =
      (∫ y, k x y * f y ∂μ) - a * (lam * φ x) := by
    intro x
    have h1 : ∀ y, k x y * (f y - a * φ y) = k x y * f y - a * (k x y * φ y) := fun y ↦ by
      ring
    have i1 : Integrable (fun y ↦ k x y * f y) μ := cInt μ ((hky x).mul hf)
    have i2 : Integrable (fun y ↦ a * (k x y * φ y)) μ :=
      cInt μ (continuous_const.mul ((hky x).mul hφ))
    simp only [h1]
    rw [integral_sub i1 i2, integral_const_mul, hr x]
  have hin2 : ∀ x, ∫ y, (k x y - lam * (φ x * φ y)) * f y ∂μ =
      (∫ y, k x y * f y ∂μ) - lam * φ x * a := by
    intro x
    have h1 : ∀ y, (k x y - lam * (φ x * φ y)) * f y =
        k x y * f y - lam * φ x * (f y * φ y) := fun y ↦ by ring
    have i1 : Integrable (fun y ↦ k x y * f y) μ := cInt μ ((hky x).mul hf)
    have i2 : Integrable (fun y ↦ lam * φ x * (f y * φ y)) μ :=
      cInt μ (continuous_const.mul (hf.mul hφ))
    simp only [h1]
    rw [integral_sub i1 i2, integral_const_mul, ← ha]
  have hsw : ∫ x, φ x * ∫ y, k x y * f y ∂μ ∂μ = lam * a := by
    have h1 : ∀ x, φ x * ∫ y, k x y * f y ∂μ = ∫ y, φ x * (k x y * f y) ∂μ := fun x ↦ by
      rw [integral_const_mul]
    have hc : Continuous fun p : X × X ↦ φ p.1 * (k p.1 p.2 * f p.2) :=
      (hφ.comp continuous_fst).mul (hk.mul (hf.comp continuous_snd))
    simp only [h1]
    rw [integral_integral_swap (f := fun x y ↦ φ x * (k x y * f y))
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have h2 : ∀ y, ∫ x, φ x * (k x y * f y) ∂μ = lam * (f y * φ y) := fun y ↦ by
      have h3 : ∀ x, φ x * (k x y * f y) = f y * (φ x * k x y) := fun x ↦ by ring
      simp only [h3]
      rw [integral_const_mul, hl y]
      ring
    simp only [h2]
    rw [integral_const_mul, ← ha]
  have hg : Continuous fun x ↦ f x - a * φ x := hf.sub (continuous_const.mul hφ)
  have hP := hpos _ hg
  simp only [hin] at hP
  have i1 : Integrable (fun x ↦ f x * ∫ y, k x y * f y ∂μ) μ := cInt μ (hf.mul hKf)
  have i2 : Integrable (fun x ↦ a * lam * (f x * φ x)) μ :=
    cInt μ (continuous_const.mul (hf.mul hφ))
  have i3 : Integrable (fun x ↦ a * (φ x * ∫ y, k x y * f y ∂μ)) μ :=
    cInt μ (continuous_const.mul (hφ.mul hKf))
  have i4 : Integrable (fun x ↦ a * a * lam * (φ x * φ x)) μ :=
    cInt μ (continuous_const.mul (hφ.mul hφ))
  have i12 : Integrable (fun x ↦ f x * (∫ y, k x y * f y ∂μ) - a * lam * (f x * φ x)) μ :=
    i1.sub i2
  have i123 : Integrable (fun x ↦ f x * (∫ y, k x y * f y ∂μ) - a * lam * (f x * φ x) -
      a * (φ x * ∫ y, k x y * f y ∂μ)) μ := i12.sub i3
  have hexp : ∫ x, (f x - a * φ x) * ((∫ y, k x y * f y ∂μ) - a * (lam * φ x)) ∂μ =
      (∫ x, f x * ∫ y, k x y * f y ∂μ ∂μ) - lam * a * a := by
    have h1 : ∀ x, (f x - a * φ x) * ((∫ y, k x y * f y ∂μ) - a * (lam * φ x)) =
        f x * (∫ y, k x y * f y ∂μ) - a * lam * (f x * φ x) -
          a * (φ x * ∫ y, k x y * f y ∂μ) + a * a * lam * (φ x * φ x) := fun x ↦ by ring
    simp only [h1]
    rw [integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2, integral_const_mul,
      integral_const_mul, integral_const_mul, hsw, hφ1, ← ha]
    ring
  rw [hexp] at hP
  have i5 : Integrable (fun x ↦ lam * a * (f x * φ x)) μ :=
    cInt μ (continuous_const.mul (hf.mul hφ))
  have htar : ∫ x, f x * ((∫ y, k x y * f y ∂μ) - lam * φ x * a) ∂μ =
      (∫ x, f x * ∫ y, k x y * f y ∂μ ∂μ) - lam * a * a := by
    have h1 : ∀ x, f x * ((∫ y, k x y * f y ∂μ) - lam * φ x * a) =
        f x * (∫ y, k x y * f y ∂μ) - lam * a * (f x * φ x) := fun x ↦ by ring
    simp only [h1]
    rw [integral_sub i1 i5, integral_const_mul, ← ha]
  simp only [hin2]
  rw [htar]
  exact hP

/-- **A kernel of positive type less the terms of a finite orthonormal family of
eigenfunctions.** -/
theorem posForm_sub_sum {κ : Type*} [DecidableEq κ] (k : X → X → ℝ)
    (hk : Continuous fun p : X × X ↦ k p.1 p.2)
    (hpos : ∀ f : X → ℝ, Continuous f → 0 ≤ ∫ x, f x * ∫ y, k x y * f y ∂μ ∂μ)
    (φ : κ → X → ℝ) (lam : κ → ℝ) (T : Finset κ) (hφ : ∀ i ∈ T, Continuous (φ i))
    (hon : ∀ i ∈ T, ∀ j ∈ T, ∫ x, φ i x * φ j x ∂μ = if i = j then 1 else 0)
    (hr : ∀ i ∈ T, ∀ x, ∫ y, k x y * φ i y ∂μ = lam i * φ i x)
    (hl : ∀ i ∈ T, ∀ y, ∫ x, φ i x * k x y ∂μ = lam i * φ i y) :
    ∀ f : X → ℝ, Continuous f →
      0 ≤ ∫ x, f x * ∫ y, (k x y - ∑ i ∈ T, lam i * (φ i x * φ i y)) * f y ∂μ ∂μ := by
  have key : ∀ S : Finset κ, S ⊆ T → ∀ f : X → ℝ, Continuous f →
      0 ≤ ∫ x, f x * ∫ y, (k x y - ∑ i ∈ S, lam i * (φ i x * φ i y)) * f y ∂μ ∂μ := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro _ f hf
      simp only [Finset.sum_empty, sub_zero]
      exact hpos f hf
    · intro j S hj ih hST f hf
      have hjT : j ∈ T := hST (Finset.mem_insert_self j S)
      have hS : S ⊆ T := fun i hi ↦ hST (Finset.mem_insert_of_mem hi)
      have hkS : Continuous fun p : X × X ↦
          k p.1 p.2 - ∑ i ∈ S, lam i * (φ i p.1 * φ i p.2) :=
        hk.sub (continuous_finsetSum _ fun i hi ↦ continuous_const.mul
          (((hφ i (hS hi)).comp continuous_fst).mul ((hφ i (hS hi)).comp continuous_snd)))
      have hky : ∀ x, Continuous fun y ↦ k x y := fun x ↦
        hk.comp (continuous_const.prodMk continuous_id)
      have hkx : ∀ y, Continuous fun x ↦ k x y := fun y ↦
        hk.comp (continuous_id.prodMk continuous_const)
      have hrS : ∀ x, ∫ y, (k x y - ∑ i ∈ S, lam i * (φ i x * φ i y)) * φ j y ∂μ =
          lam j * φ j x := by
        intro x
        have h1 : ∀ y, (k x y - ∑ i ∈ S, lam i * (φ i x * φ i y)) * φ j y =
            k x y * φ j y - ∑ i ∈ S, lam i * φ i x * (φ i y * φ j y) := fun y ↦ by
          rw [sub_mul, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        have i1 : Integrable (fun y ↦ k x y * φ j y) μ := cInt μ ((hky x).mul (hφ j hjT))
        have i2 : ∀ i ∈ S, Integrable (fun y ↦ lam i * φ i x * (φ i y * φ j y)) μ :=
          fun i hi ↦ cInt μ (continuous_const.mul ((hφ i (hS hi)).mul (hφ j hjT)))
        simp only [h1]
        rw [integral_sub i1 (integrable_finsetSum _ i2), integral_finsetSum _ i2, hr j hjT x]
        have h2 : ∀ i ∈ S, ∫ y, lam i * φ i x * (φ i y * φ j y) ∂μ = 0 := fun i hi ↦ by
          rw [integral_const_mul, hon i (hS hi) j hjT,
            ite_eq_right (fun h ↦ hj (h ▸ hi) : ¬ i = j), mul_zero]
        rw [Finset.sum_eq_zero h2, sub_zero]
      have hlS : ∀ y, ∫ x, φ j x * (k x y - ∑ i ∈ S, lam i * (φ i x * φ i y)) ∂μ =
          lam j * φ j y := by
        intro y
        have h1 : ∀ x, φ j x * (k x y - ∑ i ∈ S, lam i * (φ i x * φ i y)) =
            φ j x * k x y - ∑ i ∈ S, lam i * φ i y * (φ j x * φ i x) := fun x ↦ by
          rw [mul_sub, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        have i1 : Integrable (fun x ↦ φ j x * k x y) μ := cInt μ ((hφ j hjT).mul (hkx y))
        have i2 : ∀ i ∈ S, Integrable (fun x ↦ lam i * φ i y * (φ j x * φ i x)) μ :=
          fun i hi ↦ cInt μ (continuous_const.mul ((hφ j hjT).mul (hφ i (hS hi))))
        simp only [h1]
        rw [integral_sub i1 (integrable_finsetSum _ i2), integral_finsetSum _ i2, hl j hjT y]
        have h2 : ∀ i ∈ S, ∫ x, lam i * φ i y * (φ j x * φ i x) ∂μ = 0 := fun i hi ↦ by
          rw [integral_const_mul, hon j hjT i (hS hi),
            ite_eq_right (fun h ↦ hj (h.symm ▸ hi) : ¬ j = i), mul_zero]
        rw [Finset.sum_eq_zero h2, sub_zero]
      have hφ1 : ∫ x, φ j x * φ j x ∂μ = 1 := by
        rw [hon j hjT j hjT, ite_eq_left rfl]
      have hmain := posForm_sub_rankOne μ
        (fun x y ↦ k x y - ∑ i ∈ S, lam i * (φ i x * φ i y)) hkS (ih hS) (hφ j hjT) hφ1
        (lam j) hrS hlS hf
      have hker : ∀ x y, k x y - ∑ i ∈ insert j S, lam i * (φ i x * φ i y) =
          k x y - ∑ i ∈ S, lam i * (φ i x * φ i y) - lam j * (φ j x * φ j y) := fun x y ↦ by
        rw [Finset.sum_insert hj]
        ring
      simp only [hker]
      exact hmain
  exact key T (Finset.Subset.refl T)

end Kernels

/-! ## Section 5. The layer less the terms of a family of closed walks -/

section Layer

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "μS" => sliceHaar3D SU2Group M

theorem continuous_halfOf_wilsonP (β : ℝ) :
    Continuous fun V : Link3D M → SU2Group ↦ halfOf SU2Group (wilsonP χ β) V := by
  unfold halfOf
  exact Real.continuous_sqrt.comp
    (continuous_spatW SU2Group fun _ ↦ continuous_weight β)

/-- **The form of the layer of Wilson's weight under the Haar measure of the slice is not
negative**, for `β ≥ 0`. -/
theorem layer_posForm {β : ℝ} (hβ : 0 ≤ β) {f : (Link3D M → SU2Group) → ℝ}
    (hf : Continuous f) :
    0 ≤ ∫ V, f V * ∫ W, layerOf SU2Group M (wilsonP χ β) V W * f W ∂μS ∂μS := by
  have hpos : ∀ V : Link3D M → SU2Group, 0 < halfOf SU2Group (wilsonP χ β) V := fun V ↦
    halfOf_pos (fun _ _ ↦ Real.exp_pos _) V
  have hF : Continuous fun V : Link3D M → SU2Group ↦
      f V / halfOf SU2Group (wilsonP χ β) V :=
    hf.div (continuous_halfOf_wilsonP β) fun V ↦ (hpos V).ne'
  have h := kernelForm_wilsonP_nonneg SU2Group su2FundRep hβ M hF
  unfold kernelForm kernelOf at h
  have h1 : ∀ V W : Link3D M → SU2Group,
      halfOf SU2Group (wilsonP χ β) V * halfOf SU2Group (wilsonP χ β) W *
          layerOf SU2Group M (wilsonP χ β) V W * (f W / halfOf SU2Group (wilsonP χ β) W) =
        halfOf SU2Group (wilsonP χ β) V * (layerOf SU2Group M (wilsonP χ β) V W * f W) :=
    fun V W ↦ by
      rw [show halfOf SU2Group (wilsonP χ β) V * halfOf SU2Group (wilsonP χ β) W *
            layerOf SU2Group M (wilsonP χ β) V W * (f W / halfOf SU2Group (wilsonP χ β) W) =
          halfOf SU2Group (wilsonP χ β) V * (layerOf SU2Group M (wilsonP χ β) V W * f W) *
            (halfOf SU2Group (wilsonP χ β) W / halfOf SU2Group (wilsonP χ β) W) by ring,
        div_self (hpos W).ne', mul_one]
  have h2 : ∀ V : Link3D M → SU2Group,
      f V / halfOf SU2Group (wilsonP χ β) V *
          (halfOf SU2Group (wilsonP χ β) V *
            ∫ W, layerOf SU2Group M (wilsonP χ β) V W * f W ∂μS) =
        f V * ∫ W, layerOf SU2Group M (wilsonP χ β) V W * f W ∂μS := fun V ↦ by
    rw [show f V / halfOf SU2Group (wilsonP χ β) V *
          (halfOf SU2Group (wilsonP χ β) V *
            ∫ W, layerOf SU2Group M (wilsonP χ β) V W * f W ∂μS) =
        f V * (∫ W, layerOf SU2Group M (wilsonP χ β) V W * f W ∂μS) *
          (halfOf SU2Group (wilsonP χ β) V / halfOf SU2Group (wilsonP χ β) V) by ring,
      div_self (hpos V).ne', mul_one]
  simp only [h1, integral_const_mul, h2] at h
  exact h

/-- **The layer less the terms of a family of closed walks is of positive type.** -/
theorem layer_sub_cycles_posForm {β : ℝ} (hβ : 0 ≤ β) {ι : Type*}
    (S : Finset ι) (g : ι → List (Link3D M × Bool)) (a : ι → Site3D M)
    (hch : ∀ i ∈ S, Chained (a i) (g i) (a i))
    (hnd : ∀ i ∈ S, ((g i).map Prod.fst).Nodup) (hne : ∀ i ∈ S, g i ≠ [])
    (hdiff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∃ e, (e ∈ (g i).map Prod.fst ∧ e ∉ (g j).map Prod.fst) ∨
        (e ∈ (g j).map Prod.fst ∧ e ∉ (g i).map Prod.fst))
    {f : (Link3D M → SU2Group) → ℝ} (hf : Continuous f) :
    0 ≤ ∫ V, f V * ∫ W, (layerOf SU2Group M (wilsonP χ β) V W -
        vacLevel SU2Group M (wilsonP χ β) *
          (1 + ∑ i ∈ S, spinLevel 1 β ^ (g i).length *
            (χ (walkVal (g i) V) * χ (walkVal (g i) W)))) * f W ∂μS ∂μS := by
  classical
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun _ ↦ continuous_weight β
  have hcχ : ∀ i, Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal (g i) V) := fun i ↦
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal (g i))
  -- the family: the constant one and the characters of the walks
  let φ : Option ι → (Link3D M → SU2Group) → ℝ := fun o ↦
    match o with
    | none => fun _ ↦ 1
    | some i => fun V ↦ χ (walkVal (g i) V)
  let lam : Option ι → ℝ := fun o ↦
    match o with
    | none => vacLevel SU2Group M (wilsonP χ β)
    | some i => vacLevel SU2Group M (wilsonP χ β) * spinLevel 1 β ^ (g i).length
  have hmem : ∀ i, some i ∈ Finset.insertNone S → i ∈ S := fun i hi ↦
    Finset.some_mem_insertNone.mp hi
  have hlink : ∀ i ∈ S, ∃ e, e ∈ (g i).map Prod.fst := fun i hi ↦ by
    cases hgi : g i with
    | nil => exact absurd hgi (hne i hi)
    | cons x t => exact ⟨x.1, List.mem_cons.mpr (Or.inl rfl)⟩
  have hzero : ∀ i ∈ S, ∫ V, χ (walkVal (g i) V) ∂μS = 0 := fun i hi ↦ by
    obtain ⟨e, he⟩ := hlink i hi
    have h := integral_charPlaq_walk_mul_eq_zero (hnd i hi) he
      (Φ := fun _ : Link3D M → SU2Group ↦ (1 : ℝ)) continuous_const (fun _ _ ↦ rfl)
    simpa only [mul_one] using h
  have hφc : ∀ o ∈ Finset.insertNone S, Continuous (φ o) := fun o _ ↦ by
    cases o with
    | none => exact continuous_const
    | some i => exact hcχ i
  have hon : ∀ o ∈ Finset.insertNone S, ∀ o' ∈ Finset.insertNone S,
      ∫ V, φ o V * φ o' V ∂μS = if o = o' then 1 else 0 := by
    intro o ho o' ho'
    cases o with
    | none =>
        cases o' with
        | none =>
            change ∫ _ : Link3D M → SU2Group, (1 : ℝ) * 1 ∂μS = if (none : Option ι) = none
              then 1 else 0
            rw [ite_eq_left rfl, mul_one, integral_const, probReal_univ, one_smul]
        | some j =>
            change ∫ V, (1 : ℝ) * χ (walkVal (g j) V) ∂μS = if (none : Option ι) = some j
              then 1 else 0
            rw [ite_eq_right (by simp : ¬ (none : Option ι) = some j)]
            simp only [one_mul]
            exact hzero j (hmem j ho')
    | some i =>
        cases o' with
        | none =>
            change ∫ V, χ (walkVal (g i) V) * (1 : ℝ) ∂μS = if some i = (none : Option ι)
              then 1 else 0
            rw [ite_eq_right (by simp : ¬ some i = (none : Option ι))]
            simp only [mul_one]
            exact hzero i (hmem i ho)
        | some j =>
            change ∫ V, χ (walkVal (g i) V) * χ (walkVal (g j) V) ∂μS =
              if some i = some j then 1 else 0
            by_cases hij : i = j
            · subst hij
              rw [ite_eq_left rfl]
              obtain ⟨e, he⟩ := hlink i (hmem i ho)
              exact integral_charPlaq_walk_sq (hnd i (hmem i ho)) he
            · rw [ite_eq_right (fun h ↦ hij (Option.some.inj h) : ¬ some i = some j)]
              obtain ⟨e, he | he⟩ := hdiff i (hmem i ho) j (hmem j ho') hij
              · exact integral_charPlaq_walk_mul_eq_zero (hnd i (hmem i ho)) he.1 (hcχ j)
                  fun U y ↦ by rw [walkVal_update_of_not_mem (g j) he.2]
              · have h := integral_charPlaq_walk_mul_eq_zero (hnd j (hmem j ho')) he.1
                  (hcχ i) fun U y ↦ by rw [walkVal_update_of_not_mem (g i) he.2]
                have hc' : ∀ V : Link3D M → SU2Group,
                    χ (walkVal (g i) V) * χ (walkVal (g j) V) =
                      χ (walkVal (g j) V) * χ (walkVal (g i) V) := fun V ↦ mul_comm _ _
                simp only [hc']
                exact h
  have hr : ∀ o ∈ Finset.insertNone S, ∀ V,
      ∫ W, layerOf SU2Group M (wilsonP χ β) V W * φ o W ∂μS = lam o * φ o V := by
    intro o ho V
    cases o with
    | none =>
        change ∫ W, layerOf SU2Group M (wilsonP χ β) V W * (1 : ℝ) ∂μS =
          vacLevel SU2Group M (wilsonP χ β) * 1
        simp only [mul_one]
        exact integral_layerOf_right SU2Group hw V
    | some i =>
        change ∫ W, layerOf SU2Group M (wilsonP χ β) V W * χ (walkVal (g i) W) ∂μS =
          vacLevel SU2Group M (wilsonP χ β) * spinLevel 1 β ^ (g i).length *
            χ (walkVal (g i) V)
        exact integral_layerOf_mul_charPlaq_walk_right β (hch i (hmem i ho))
          (hnd i (hmem i ho)) V
  have hl : ∀ o ∈ Finset.insertNone S, ∀ W,
      ∫ V, φ o V * layerOf SU2Group M (wilsonP χ β) V W ∂μS = lam o * φ o W := by
    intro o ho W
    cases o with
    | none =>
        change ∫ V, (1 : ℝ) * layerOf SU2Group M (wilsonP χ β) V W ∂μS =
          vacLevel SU2Group M (wilsonP χ β) * 1
        simp only [one_mul, mul_one]
        exact integral_layerOf_left SU2Group hw W
    | some i =>
        change ∫ V, χ (walkVal (g i) V) * layerOf SU2Group M (wilsonP χ β) V W ∂μS =
          vacLevel SU2Group M (wilsonP χ β) * spinLevel 1 β ^ (g i).length *
            χ (walkVal (g i) W)
        have h := integral_layerOf_mul_charPlaq_walk_left β (hch i (hmem i ho))
          (hnd i (hmem i ho)) W
        have hc' : ∀ V : Link3D M → SU2Group,
            χ (walkVal (g i) V) * layerOf SU2Group M (wilsonP χ β) V W =
              layerOf SU2Group M (wilsonP χ β) V W * χ (walkVal (g i) V) := fun V ↦
          mul_comm _ _
        simp only [hc']
        exact h
  have hk : Continuous fun p : (Link3D M → SU2Group) × (Link3D M → SU2Group) ↦
      layerOf SU2Group M (wilsonP χ β) p.1 p.2 := continuous_layerOf SU2Group hw
  have hmain := posForm_sub_sum μS (layerOf SU2Group M (wilsonP χ β)) hk
    (fun f hf ↦ layer_posForm hβ hf) φ lam (Finset.insertNone S) hφc hon hr hl f hf
  have hsum : ∀ V W : Link3D M → SU2Group,
      ∑ o ∈ Finset.insertNone S, lam o * (φ o V * φ o W) =
        vacLevel SU2Group M (wilsonP χ β) *
          (1 + ∑ i ∈ S, spinLevel 1 β ^ (g i).length *
            (χ (walkVal (g i) V) * χ (walkVal (g i) W))) := fun V W ↦ by
    rw [Finset.sum_insertNone, mul_add, Finset.mul_sum]
    change vacLevel SU2Group M (wilsonP χ β) * ((1 : ℝ) * 1) +
        ∑ i ∈ S, vacLevel SU2Group M (wilsonP χ β) * spinLevel 1 β ^ (g i).length *
          (χ (walkVal (g i) V) * χ (walkVal (g i) W)) = _
    simp only [mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [hsum] at hmain
  exact hmain

end Layer

end

end Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
