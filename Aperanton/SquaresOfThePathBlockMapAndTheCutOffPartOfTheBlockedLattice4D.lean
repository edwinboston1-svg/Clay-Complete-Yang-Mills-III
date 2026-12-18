/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConditionalMomentOfTheSoftBlockKernelOnAClassOfSquares4D

/-!
# The squares of the path block map and the cut-off part of the blocked lattice

Namespace `Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D`.

The path block map reads, at the coarse link `(x, μ)`, the product of the two fine links of the
direction `μ` that leave the doubled site (`pathBlockConf`). The cut-off part of the blocked
lattice for the soft kernel of a block map `B` (`coarse_class_expCut_part`) takes one
hypothesis: a bound of the integral of `exp (2 θ D_Y (B U))` against Wilson's weight of the
fine lattice, `D_Y` the deficit of a class of coarse squares. This text proves that bound for
the path block map, and with it the cut-off part with no hypothesis left. The plaquette
function `s` is a class function with `s (u⁻¹) = s u`, greatest at `1`, with
`s 1 - s (x y) ≤ 2 (s 1 - s x) + 2 (s 1 - s y)`.

* `pathLoop_eq`, `deficit_pathLoop_le`: the plaquette of the path block map is a product of four
  conjugates of the four fine squares it encloses; its deficit is at most four times the sum of
  their deficits.
* `dblSite4D_shift_shift`, `val_dblSite4D`, `dblSite4D_injective`, `dblShift`,
  `deficit_plaqVal_pathBlockConf_le`, `classDeficit_pathBlockConf_le`: the squares of the path
  block map on the lattice of twice the sides; the deficit of a class of them is at most four
  times the sum of the deficits of four classes of fine squares.
* `integral_exp_classDeficit_dblShift_mul_wilson_le`: on a fine lattice whose sides are
  multiples of four, each of the four classes of fine squares lies in one parity class of the
  joint large-field bound; the exponential moment of its deficit is at most `K ^ #sites` times
  the total, `K` the one-square constant.
* `integral_exp_le_of_four`: the integral of `exp (2 θ D)` against Wilson's weight when
  `D ≤ 4 (D₀ + D₁ + D₂ + D₃)` and each `exp (32 θ D_i)` integrates to at most `Kc` times the
  total.
* `integral_exp_classDeficit_pathBlockConf_mul_wilson_le`: for `0 ≤ 32 θ ≤ β`, the integral of
  `exp (2 θ D_Y (pathBlockConf U))` against Wilson's weight of the fine lattice is at most
  `K ^ #sites` times its total.
* `pathBlock_coarse_expCut_part`: the exponential cut-off of the deficit of a class of coarse
  squares keeps the part `1 - linkMoment s ak (16 θ) ^ #links * K ^ #sites * exp (-(θ t))` of
  the total under the coarse weight of the soft kernel of the path block map. No hypothesis on
  the kernel or on the fine lattice is left.
* `pathBlock_coarse_classes_expCut_part`: the product of the cut-offs of finitely many classes
  of coarse squares keeps the part `1 - ∑_i linkMoment ^ #links * K ^ #sites_i * exp (-(θ t_i))`.
* `carrier_pathBlock_coarse_expCut_part`: the part of one class for the plaquette function of
  every unitary representation.
-/

set_option autoImplicit false

namespace Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PlaquetteChessboard4D Aperanton.PlaquetteLargeFieldRate4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.EnergyCutOffPartsOfTheComparisonStepFromTheLargeFieldBound4D
open Aperanton.CutOffPartOfTheBlockedWeightFromTheConditionalMomentOfTheKernel4D
open Aperanton.ConditionalMomentOfTheSoftBlockKernelOnAClassOfSquares4D
  (linkMoment coarse_class_expCut_part)

noncomputable section

/-! ## Section 1. The loop of side two -/

section Deficit

variable {G : Type*} [Group G]

/-- The loop of side two as a product of four conjugates of the four squares it encloses. -/
theorem pathLoop_eq (a1 a2 b1 b2 c1 c2 d1 d2 ma1 ma2 mb1 mb2 : G) :
    a1 * a2 * (b1 * b2) * (c1 * c2)⁻¹ * (d1 * d2)⁻¹ =
      a1 * (a2 * b1 * ma2⁻¹ * mb1⁻¹) * a1⁻¹ *
        (a1 * mb1 * (ma2 * b2 * c2⁻¹ * mb2⁻¹) * (a1 * mb1)⁻¹) *
        (a1 * mb1 * ma1⁻¹ * d1⁻¹) *
        (d1 * (ma1 * mb2 * c1⁻¹ * d2⁻¹) * d1⁻¹) := by
  group

variable (s : G → ℝ)

/-- The deficit of a product of four factors. -/
theorem deficit_four_le
    (hquasi : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    (c1 c2 c3 c4 : G) :
    s 1 - s (c1 * c2 * c3 * c4) ≤
      4 * ((s 1 - s c1) + (s 1 - s c2) + (s 1 - s c3) + (s 1 - s c4)) := by
  have e : c1 * c2 * c3 * c4 = c1 * c2 * (c3 * c4) := mul_assoc (c1 * c2) c3 c4
  rw [e]
  have h1 := hquasi (c1 * c2) (c3 * c4)
  have h2 := hquasi c1 c2
  have h3 := hquasi c3 c4
  linarith

/-- **The deficit of the loop of side two** is at most four times the sum of the deficits of
    the four squares it encloses. -/
theorem deficit_pathLoop_le (hconj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hquasi : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    (a1 a2 b1 b2 c1 c2 d1 d2 ma1 ma2 mb1 mb2 : G) :
    s 1 - s (a1 * a2 * (b1 * b2) * (c1 * c2)⁻¹ * (d1 * d2)⁻¹) ≤
      4 * ((s 1 - s (a1 * mb1 * ma1⁻¹ * d1⁻¹)) + (s 1 - s (a2 * b1 * ma2⁻¹ * mb1⁻¹)) +
        (s 1 - s (ma1 * mb2 * c1⁻¹ * d2⁻¹)) + (s 1 - s (ma2 * b2 * c2⁻¹ * mb2⁻¹))) := by
  rw [pathLoop_eq a1 a2 b1 b2 c1 c2 d1 d2 ma1 ma2 mb1 mb2]
  have h := deficit_four_le s hquasi (a1 * (a2 * b1 * ma2⁻¹ * mb1⁻¹) * a1⁻¹)
    (a1 * mb1 * (ma2 * b2 * c2⁻¹ * mb2⁻¹) * (a1 * mb1)⁻¹) (a1 * mb1 * ma1⁻¹ * d1⁻¹)
    (d1 * (ma1 * mb2 * c1⁻¹ * d2⁻¹) * d1⁻¹)
  rw [hconj a1 (a2 * b1 * ma2⁻¹ * mb1⁻¹), hconj (a1 * mb1) (ma2 * b2 * c2⁻¹ * mb2⁻¹),
    hconj d1 (ma1 * mb2 * c1⁻¹ * d2⁻¹)] at h
  linarith

end Deficit

/-- `exp (x + y) ≤ (exp (2 x) + exp (2 y)) / 2`. -/
theorem exp_add_le_half (x y : ℝ) :
    Real.exp (x + y) ≤ (Real.exp (2 * x) + Real.exp (2 * y)) / 2 := by
  have h1 : Real.exp (2 * x) = Real.exp x ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (2 * y) = Real.exp y ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [Real.exp_add, h1, h2]
  have h := two_mul_le_add_sq (Real.exp x) (Real.exp y)
  linarith

/-- `exp (x₁ + x₂ + x₃ + x₄) ≤ (exp (4 x₁) + exp (4 x₂) + exp (4 x₃) + exp (4 x₄)) / 4`. -/
theorem exp_add_four_le (x1 x2 x3 x4 : ℝ) :
    Real.exp (x1 + x2 + x3 + x4) ≤
      (Real.exp (4 * x1) + Real.exp (4 * x2) + Real.exp (4 * x3) + Real.exp (4 * x4)) / 4 := by
  have e : x1 + x2 + x3 + x4 = (x1 + x2) + (x3 + x4) := by ring
  have h0 := exp_add_le_half (x1 + x2) (x3 + x4)
  have h1 := exp_add_le_half (2 * x1) (2 * x2)
  have h2 := exp_add_le_half (2 * x3) (2 * x4)
  have e1 : 2 * (x1 + x2) = 2 * x1 + 2 * x2 := by ring
  have e2 : 2 * (x3 + x4) = 2 * x3 + 2 * x4 := by ring
  have e3 : ∀ x : ℝ, 2 * (2 * x) = 4 * x := fun x ↦ by ring
  rw [e3, e3] at h1 h2
  rw [e1, e2] at h0
  rw [e]
  linarith

/-! ## Section 2. The path block map on the lattice of twice the sides -/

section PathBlock

variable {G : Type} [Group G]

/-- The shift of a site along an axis is injective. -/
theorem shiftSite4D_inj {N : Fin 4 → ℕ} (μ : Fin 4) {x y : Site4D N}
    (h : shiftSite4D x μ = shiftSite4D y μ) : x = y := by
  funext ρ
  have hρ := congrFun h ρ
  unfold shiftSite4D at hρ
  by_cases hρμ : ρ = μ
  · subst hρμ
    rw [Function.update_self, Function.update_self] at hρ
    exact add_right_cancel hρ
  · rw [Function.update_of_ne hρμ, Function.update_of_ne hρμ] at hρ
    exact hρ

/-- A shift along an axis leaves the other coordinates. -/
theorem shiftSite4D_apply_of_ne {N : Fin 4 → ℕ} (x : Site4D N) {μ c : Fin 4} (h : c ≠ μ) :
    shiftSite4D x μ c = x c := by
  unfold shiftSite4D
  exact Function.update_of_ne h _ _

/-- Two shifts of the doubled site along an axis give the doubled site of the shift. -/
theorem dblSite4D_shift_shift {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) z) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D z μ) := by
  funext ρ
  by_cases h : ρ = μ
  · subst h
    simp only [shiftSite4D, dblSite4D, Function.update_self]
    set k : ℕ := (z ρ).val + 1
    have hval_add : (z ρ + 1).val = k % Nc ρ := by
      rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
      · have hz0 : (z ρ + 1).val = 0 := by
          have := ZMod.val_lt (z ρ + 1)
          omega
        rw [hz0, h1, Nat.mod_one]
      · have hpos : 0 < Nc ρ := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ))
        have : Fact (1 < Nc ρ) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : k % Nc ρ + Nc ρ * (k / Nc ρ) = k := Nat.mod_add_div k (Nc ρ)
    have hmul : 2 * (k % Nc ρ) + Nf ρ * (k / Nc ρ) = 2 * (z ρ).val + 1 + 1 := by
      rw [hNf ρ]
      have h2 : 2 * (k % Nc ρ) + 2 * Nc ρ * (k / Nc ρ) =
          2 * (k % Nc ρ + Nc ρ * (k / Nc ρ)) := by ring
      rw [h2, hdiv]
      dsimp [k]
      ring
    have hcast := congrArg (fun j : ℕ ↦ (j : ZMod (Nf ρ))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, dblSite4D, h]

/-- The value of a coordinate of the doubled site. -/
theorem val_dblSite4D {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) (μ : Fin 4) :
    (dblSite4D (Nf := Nf) z μ).val = 2 * (z μ).val := by
  have hlt : 2 * (z μ).val < Nf μ := by
    rw [hNf μ]
    have := ZMod.val_lt (z μ)
    omega
  change ((2 * ZMod.val (z μ) : ℕ) : ZMod (Nf μ)).val = 2 * (z μ).val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- The doubling of the sites is injective. -/
theorem dblSite4D_injective {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Function.Injective (dblSite4D (Nc := Nc) (Nf := Nf)) := by
  intro x y h
  funext μ
  have h1 := val_dblSite4D hNf x μ
  have h2 := val_dblSite4D hNf y μ
  rw [h] at h1
  exact ZMod.val_injective (Nc μ) (by omega)

/-- The doubled site followed by an injective map of the fine sites, as an embedding. -/
def dblShift {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (f : Site4D Nf → Site4D Nf) (hf : Function.Injective f) : Site4D Nc ↪ Site4D Nf :=
  ⟨fun y ↦ f (dblSite4D y), fun _ _ h ↦ dblSite4D_injective hNf (hf h)⟩

/-- **The deficit of a square of the path block map** is at most four times the sum of the
    deficits of the four fine squares of the same plane at the doubled site and its three
    neighbours in the plane. -/
theorem deficit_plaqVal_pathBlockConf_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ)
    (hconj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hquasi : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    (a b : Fin 4) (hab : a < b) (U : Link4D Nf → G) (x : Site4D Nc) :
    s 1 - plaqVal s a b hab (pathBlockConf G (Nf := Nf) (Nc := Nc) U) x ≤
      4 * ((s 1 - plaqVal s a b hab U (dblSite4D x)) +
        (s 1 - plaqVal s a b hab U (shiftSite4D (dblSite4D x) a)) +
        (s 1 - plaqVal s a b hab U (shiftSite4D (dblSite4D x) b)) +
        (s 1 - plaqVal s a b hab U (shiftSite4D (shiftSite4D (dblSite4D x) a) b))) := by
  have hne : a ≠ b := ne_of_lt hab
  have e1 : dblSite4D (Nf := Nf) (shiftSite4D x a) =
      shiftSite4D (shiftSite4D (dblSite4D x) a) a := (dblSite4D_shift_shift hNf x a).symm
  have e2 : dblSite4D (Nf := Nf) (shiftSite4D x b) =
      shiftSite4D (shiftSite4D (dblSite4D x) b) b := (dblSite4D_shift_shift hNf x b).symm
  have e3 : shiftSite4D (shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) x) a) b) a =
      shiftSite4D (shiftSite4D (shiftSite4D (dblSite4D x) a) a) b :=
    shiftSite4D_comm (shiftSite4D (dblSite4D x) a) hne.symm
  have e4 : shiftSite4D (shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) x) a) b) b =
      shiftSite4D (shiftSite4D (shiftSite4D (dblSite4D x) b) b) a := by
    rw [shiftSite4D_comm (dblSite4D x) hne, shiftSite4D_comm (shiftSite4D (dblSite4D x) b) hne]
  have e5 : shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) x) b) a =
      shiftSite4D (shiftSite4D (dblSite4D x) a) b := (shiftSite4D_comm (dblSite4D x) hne).symm
  have h := deficit_pathLoop_le s hconj hquasi
    (U (dblSite4D x, a)) (U (shiftSite4D (dblSite4D x) a, a))
    (U (shiftSite4D (shiftSite4D (dblSite4D x) a) a, b))
    (U (shiftSite4D (shiftSite4D (shiftSite4D (dblSite4D x) a) a) b, b))
    (U (shiftSite4D (shiftSite4D (dblSite4D x) b) b, a))
    (U (shiftSite4D (shiftSite4D (shiftSite4D (dblSite4D x) b) b) a, a))
    (U (dblSite4D x, b)) (U (shiftSite4D (dblSite4D x) b, b))
    (U (shiftSite4D (dblSite4D x) b, a))
    (U (shiftSite4D (shiftSite4D (dblSite4D x) a) b, a))
    (U (shiftSite4D (dblSite4D x) a, b))
    (U (shiftSite4D (shiftSite4D (dblSite4D x) a) b, b))
  unfold plaqVal plaquetteHolonomy4D pathBlockConf
  dsimp only
  rw [e1, e2, e5, e3, e4]
  exact h

/-- **The deficit of a class of squares of the path block map** is at most four times the sum
    of the deficits of four classes of fine squares. -/
theorem classDeficit_pathBlockConf_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ)
    (hconj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hquasi : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    (a b : Fin 4) (hab : a < b) (Y : Finset (Site4D Nc)) (U : Link4D Nf → G) :
    classDeficit s a b hab Y (pathBlockConf G (Nf := Nf) (Nc := Nc) U) ≤
      4 * (classDeficit s a b hab (Y.map (dblShift hNf id Function.injective_id)) U +
        classDeficit s a b hab
          (Y.map (dblShift hNf (fun z ↦ shiftSite4D z a) fun _ _ h ↦ shiftSite4D_inj a h)) U +
        classDeficit s a b hab
          (Y.map (dblShift hNf (fun z ↦ shiftSite4D z b) fun _ _ h ↦ shiftSite4D_inj b h)) U +
        classDeficit s a b hab
          (Y.map (dblShift hNf (fun z ↦ shiftSite4D (shiftSite4D z a) b)
            fun _ _ h ↦ shiftSite4D_inj a (shiftSite4D_inj b h))) U) := by
  unfold classDeficit
  rw [Finset.sum_map, Finset.sum_map, Finset.sum_map, Finset.sum_map,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ ↦
    deficit_plaqVal_pathBlockConf_le hNf s hconj hquasi a b hab U y

end PathBlock

/-! ## Section 3. The fine lattice and the cut-off part -/

section Part

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The exponential moment of the deficit of a class of fine squares at the doubled sites.**
    On a fine lattice whose sides are multiples of four, for an injective map `f` of the fine
    sites that leaves every coordinate outside the plane `(a, b)`, the integral of
    `exp (κ classDeficit)` over the class of the sites `f (dblSite4D y)`, `y ∈ Y`, against
    Wilson's weight is at most the one-square constant to the power of the number of sites of
    `Y`, times the total, for `0 ≤ κ ≤ β`. -/
theorem integral_exp_classDeficit_dblShift_mul_wilson_le {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (n' : Fin 4 → ℕ) (hn' : ∀ μ : Fin 4, Nc μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g : G, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {mfl : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, mfl ≤ s (a * b * c⁻¹ * d⁻¹))
    {β κ : ℝ} (hκ0 : 0 ≤ κ) (hκβ : κ ≤ β) {a b : Fin 4} (hab : a < b)
    (f : Site4D Nf → Site4D Nf) (hf : Function.Injective f)
    (hfc : ∀ (z : Site4D Nf) (c : Fin 4), c ≠ a → c ≠ b → f z c = z c)
    (Y : Finset (Site4D Nc)) :
    ∫ U : Link4D Nf → G, Real.exp (κ * classDeficit s a b hab (Y.map (dblShift hNf f hf)) U) *
        wilsonBoltzmann4D s β U ∂(linkHaar4D G Nf) ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - mfl))) ^ Y.card *
        wilsonPartition4D G s β Nf := by
  obtain ⟨σ, hσ1, hσ0⟩ := exists_perm_plane a b hab
  have h2a : σ 2 ≠ a := by
    rw [← hσ1]
    exact σ.injective.ne (by decide)
  have h2b : σ 2 ≠ b := by
    rw [← hσ0]
    exact σ.injective.ne (by decide)
  have h3a : σ 3 ≠ a := by
    rw [← hσ1]
    exact σ.injective.ne (by decide)
  have h3b : σ 3 ≠ b := by
    rw [← hσ0]
    exact σ.injective.ne (by decide)
  have hY : ∀ z ∈ Y.map (dblShift hNf f hf),
      (z (σ 2)).val % 2 = 0 ∧ (z (σ 3)).val % 2 = 0 := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hz
    change (f (dblSite4D y) (σ 2)).val % 2 = 0 ∧ (f (dblSite4D y) (σ 3)).val % 2 = 0
    rw [hfc _ _ h2a h2b, hfc _ _ h3a h3b, val_dblSite4D hNf y (σ 2),
      val_dblSite4D hNf y (σ 3)]
    exact ⟨Nat.mul_mod_right 2 _, Nat.mul_mod_right 2 _⟩
  have h := integral_exp_classDeficit_mul_wilson_le (N := Nf) Nc hNf n' hn' hs hconj hinv hmax
    hW h1W hm hκ0 hκβ hab σ hσ1 hσ0 (by norm_num : (0 : ℕ) < 2) (by norm_num : (0 : ℕ) < 2)
    (Y.map (dblShift hNf f hf)) hY
  rw [Finset.card_map] at h
  exact h

/-- The integral of `exp (2 θ D)` against Wilson's weight when `D ≤ 4 (D₀ + D₁ + D₂ + D₃)` and
    each `exp (32 θ D_i)` integrates to at most `Kc` times the total. -/
theorem integral_exp_le_of_four {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {D D0 D1 D2 D3 : (Link4D N → G) → ℝ} (hD : Continuous D)
    (h0 : Continuous D0) (h1 : Continuous D1) (h2 : Continuous D2) (h3 : Continuous D3)
    {θ Kc : ℝ} (hθ : 0 ≤ θ) (hle : ∀ U, D U ≤ 4 * (D0 U + D1 U + D2 U + D3 U))
    (I0 : ∫ U : Link4D N → G, Real.exp (32 * θ * D0 U) * wilsonBoltzmann4D s β U
      ∂(linkHaar4D G N) ≤ Kc * wilsonPartition4D G s β N)
    (I1 : ∫ U : Link4D N → G, Real.exp (32 * θ * D1 U) * wilsonBoltzmann4D s β U
      ∂(linkHaar4D G N) ≤ Kc * wilsonPartition4D G s β N)
    (I2 : ∫ U : Link4D N → G, Real.exp (32 * θ * D2 U) * wilsonBoltzmann4D s β U
      ∂(linkHaar4D G N) ≤ Kc * wilsonPartition4D G s β N)
    (I3 : ∫ U : Link4D N → G, Real.exp (32 * θ * D3 U) * wilsonBoltzmann4D s β U
      ∂(linkHaar4D G N) ≤ Kc * wilsonPartition4D G s β N) :
    ∫ U : Link4D N → G, Real.exp (2 * θ * D U) * wilsonBoltzmann4D s β U ∂(linkHaar4D G N) ≤
      Kc * wilsonPartition4D G s β N := by
  have hcW : Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs β
  have hi : ∀ {F : (Link4D N → G) → ℝ}, Continuous F → Integrable
      (fun U : Link4D N → G ↦ Real.exp (32 * θ * F U) * wilsonBoltzmann4D s β U)
      (linkHaar4D G N) :=
    fun hF ↦ ((Real.continuous_exp.comp (continuous_const.mul hF)).mul
      hcW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi01 : Integrable (fun U : Link4D N → G ↦
      Real.exp (32 * θ * D0 U) * wilsonBoltzmann4D s β U +
      Real.exp (32 * θ * D1 U) * wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    (hi h0).add (hi h1)
  have hi012 : Integrable (fun U : Link4D N → G ↦
      Real.exp (32 * θ * D0 U) * wilsonBoltzmann4D s β U +
      Real.exp (32 * θ * D1 U) * wilsonBoltzmann4D s β U +
      Real.exp (32 * θ * D2 U) * wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    hi01.add (hi h2)
  have hi0123 : Integrable (fun U : Link4D N → G ↦ 1 / 4 *
      (Real.exp (32 * θ * D0 U) * wilsonBoltzmann4D s β U +
      Real.exp (32 * θ * D1 U) * wilsonBoltzmann4D s β U +
      Real.exp (32 * θ * D2 U) * wilsonBoltzmann4D s β U +
      Real.exp (32 * θ * D3 U) * wilsonBoltzmann4D s β U)) (linkHaar4D G N) :=
    (hi012.add (hi h3)).const_mul (1 / 4)
  have hiL : Integrable (fun U : Link4D N → G ↦
      Real.exp (2 * θ * D U) * wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    ((Real.continuous_exp.comp (continuous_const.mul hD)).mul
      hcW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U : Link4D N → G, Real.exp (2 * θ * D U) * wilsonBoltzmann4D s β U ≤
      1 / 4 * (Real.exp (32 * θ * D0 U) * wilsonBoltzmann4D s β U +
      Real.exp (32 * θ * D1 U) * wilsonBoltzmann4D s β U +
      Real.exp (32 * θ * D2 U) * wilsonBoltzmann4D s β U +
      Real.exp (32 * θ * D3 U) * wilsonBoltzmann4D s β U) := by
    intro U
    have h4 := mul_le_mul_of_nonneg_left (hle U) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hθ)
    have h5 : 2 * θ * D U ≤ 8 * θ * D0 U + 8 * θ * D1 U + 8 * θ * D2 U + 8 * θ * D3 U := by
      linarith
    have h6 := exp_add_four_le (8 * θ * D0 U) (8 * θ * D1 U) (8 * θ * D2 U) (8 * θ * D3 U)
    have e : ∀ x : ℝ, 4 * (8 * θ * x) = 32 * θ * x := fun x ↦ by ring
    rw [e, e, e, e] at h6
    have h7 := mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr h5).trans h6)
      (wilsonBoltzmann4D_pos s β U).le
    calc Real.exp (2 * θ * D U) * wilsonBoltzmann4D s β U
        ≤ (Real.exp (32 * θ * D0 U) + Real.exp (32 * θ * D1 U) + Real.exp (32 * θ * D2 U) +
            Real.exp (32 * θ * D3 U)) / 4 * wilsonBoltzmann4D s β U := h7
      _ = 1 / 4 * (Real.exp (32 * θ * D0 U) * wilsonBoltzmann4D s β U +
            Real.exp (32 * θ * D1 U) * wilsonBoltzmann4D s β U +
            Real.exp (32 * θ * D2 U) * wilsonBoltzmann4D s β U +
            Real.exp (32 * θ * D3 U) * wilsonBoltzmann4D s β U) := by ring
  have hmono := integral_mono hiL hi0123 hpt
  rw [integral_const_mul, integral_add hi012 (hi h3), integral_add hi01 (hi h2),
    integral_add (hi h0) (hi h1)] at hmono
  linarith

/-- **The exponential moment of the deficit of a class of squares of the path block map.** On
    a fine lattice whose sides are multiples of four, for `0 ≤ 32 θ ≤ β`, the integral of
    `exp (2 θ D_Y (pathBlockConf U))` against Wilson's weight of the fine lattice is at most the
    one-square constant to the power of the number of sites of `Y`, times the total. -/
theorem integral_exp_classDeficit_pathBlockConf_mul_wilson_le {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (n' : Fin 4 → ℕ) (hn' : ∀ μ : Fin 4, Nc μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g : G, s g ≤ s 1)
    (hquasi : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {mfl : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, mfl ≤ s (a * b * c⁻¹ * d⁻¹))
    {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : 32 * θ ≤ β) {a b : Fin 4} (hab : a < b)
    (Y : Finset (Site4D Nc)) :
    ∫ U : Link4D Nf → G, Real.exp (2 * θ * classDeficit s a b hab Y
        (pathBlockConf G (Nf := Nf) (Nc := Nc) U)) * wilsonBoltzmann4D s β U
        ∂(linkHaar4D G Nf) ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - mfl))) ^ Y.card *
        wilsonPartition4D G s β Nf := by
  have hκ0 : 0 ≤ 32 * θ := mul_nonneg (by norm_num) hθ0
  have hf2 : ∀ (z : Site4D Nf) (c : Fin 4), c ≠ a → c ≠ b → shiftSite4D z a c = z c :=
    fun z _ hca _ ↦ shiftSite4D_apply_of_ne z hca
  have hf3 : ∀ (z : Site4D Nf) (c : Fin 4), c ≠ a → c ≠ b → shiftSite4D z b c = z c :=
    fun z _ _ hcb ↦ shiftSite4D_apply_of_ne z hcb
  have hf4 : ∀ (z : Site4D Nf) (c : Fin 4), c ≠ a → c ≠ b →
      shiftSite4D (shiftSite4D z a) b c = z c := fun z c hca hcb ↦ by
    rw [shiftSite4D_apply_of_ne _ hcb, shiftSite4D_apply_of_ne _ hca]
  have I0 := integral_exp_classDeficit_dblShift_mul_wilson_le hNf n' hn' hs hconj hinv hmax
    hW h1W hm hκ0 hθβ hab id Function.injective_id (fun _ _ _ _ ↦ rfl) Y
  have I1 := integral_exp_classDeficit_dblShift_mul_wilson_le hNf n' hn' hs hconj hinv hmax
    hW h1W hm hκ0 hθβ hab (fun z ↦ shiftSite4D z a) (fun _ _ h ↦ shiftSite4D_inj a h) hf2 Y
  have I2 := integral_exp_classDeficit_dblShift_mul_wilson_le hNf n' hn' hs hconj hinv hmax
    hW h1W hm hκ0 hθβ hab (fun z ↦ shiftSite4D z b) (fun _ _ h ↦ shiftSite4D_inj b h) hf3 Y
  have I3 := integral_exp_classDeficit_dblShift_mul_wilson_le hNf n' hn' hs hconj hinv hmax
    hW h1W hm hκ0 hθβ hab (fun z ↦ shiftSite4D (shiftSite4D z a) b)
    (fun _ _ h ↦ shiftSite4D_inj a (shiftSite4D_inj b h)) hf4 Y
  exact integral_exp_le_of_four hs β
    ((continuous_classDeficit hs a b hab Y).comp
      (continuous_pathBlockConf G (Nf := Nf) (Nc := Nc)))
    (continuous_classDeficit hs a b hab _) (continuous_classDeficit hs a b hab _)
    (continuous_classDeficit hs a b hab _) (continuous_classDeficit hs a b hab _) hθ0
    (fun U ↦ classDeficit_pathBlockConf_le hNf s hconj hquasi a b hab Y U) I0 I1 I2 I3

/-- **The part of the total that the exponential cut-off of the deficit of a class of coarse
    squares keeps under the coarse weight of the soft kernel of the path block map.** On a fine
    lattice whose sides are multiples of four, for `0 ≤ 32 θ ≤ β` and every level `t`:
    `(1 - linkMoment s ak (16 θ) ^ #links * K ^ #sites * exp (-(θ t))) * Z ≤
      ∫ max 0 (1 - exp (θ (classDeficit V - t))) * coarseBoltzmann4D V dV`,
    `K` the one-square constant of the joint large-field bound of the fine lattice and `Z` its
    total. -/
theorem pathBlock_coarse_expCut_part {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (n' : Fin 4 → ℕ)
    (hn' : ∀ μ : Fin 4, Nc μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g : G, s g ≤ s 1)
    (hquasi : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {mfl : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, mfl ≤ s (a * b * c⁻¹ * d⁻¹))
    (ak : ℝ) {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : 32 * θ ≤ β) {a b : Fin 4} (hab : a < b)
    (Y : Finset (Site4D Nc)) (t : ℝ) :
    (1 - linkMoment s ak (16 * θ) ^ Fintype.card (Link4D Nc) *
          ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - mfl))) ^ Y.card *
          Real.exp (-(θ * t))) * wilsonPartition4D G s β Nf ≤
      ∫ V : Link4D Nc → G, expCut θ t (classDeficit s a b hab Y V) *
        coarseBoltzmann4D G (softBlockKer G s ak (pathBlockConf G (Nf := Nf) (Nc := Nc))) s β V
        ∂(linkHaar4D G Nc) :=
  coarse_class_expCut_part hs hconj hinv hmax hquasi ak
    (continuous_pathBlockConf G (Nf := Nf) (Nc := Nc)) β hθ0 hab Y
    (integral_exp_classDeficit_pathBlockConf_mul_wilson_le hNf n' hn' hs hconj hinv hmax
      hquasi hW h1W hm hθ0 hθβ hab Y) t

/-- **The product of the exponential cut-offs of finitely many classes of coarse squares**
    keeps, under the coarse weight of the soft kernel of the path block map, the part
    `1 - ∑_i linkMoment s ak (16 θ) ^ #links * K ^ #sites_i * exp (-(θ t_i))` of the total of
    the fine lattice. -/
theorem pathBlock_coarse_classes_expCut_part {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (n' : Fin 4 → ℕ)
    (hn' : ∀ μ : Fin 4, Nc μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g : G, s g ≤ s 1)
    (hquasi : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {mfl : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, mfl ≤ s (a * b * c⁻¹ * d⁻¹))
    (ak : ℝ) {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : 32 * θ ≤ β) {ι : Type*} [Fintype ι]
    (a b : ι → Fin 4) (hab : ∀ i, a i < b i) (Y : ι → Finset (Site4D Nc)) (t : ι → ℝ) :
    (1 - ∑ i, linkMoment s ak (16 * θ) ^ Fintype.card (Link4D Nc) *
          ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - mfl))) ^ (Y i).card *
          Real.exp (-(θ * t i))) * wilsonPartition4D G s β Nf ≤
      ∫ V : Link4D Nc → G,
        (∏ i, expCut θ (t i) (classDeficit s (a i) (b i) (hab i) (Y i) V)) *
        coarseBoltzmann4D G (softBlockKer G s ak (pathBlockConf G (Nf := Nf) (Nc := Nc))) s β V
        ∂(linkHaar4D G Nc) := by
  have hK := continuous_softBlockKer G hs ak (continuous_pathBlockConf G (Nf := Nf) (Nc := Nc))
  have hKn := integral_softBlockKer G hs ak (pathBlockConf G (Nf := Nf) (Nc := Nc))
  have hK0 := softBlockKer_nonneg G hs ak (pathBlockConf G (Nf := Nf) (Nc := Nc))
  have hcC : Continuous (coarseBoltzmann4D G
      (softBlockKer G s ak (pathBlockConf G (Nf := Nf) (Nc := Nc))) s β) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hK hs β
  have hZ : ∫ V : Link4D Nc → G, coarseBoltzmann4D G
      (softBlockKer G s ak (pathBlockConf G (Nf := Nf) (Nc := Nc))) s β V ∂(linkHaar4D G Nc) =
      wilsonPartition4D G s β Nf := wilsonPartition4D_soft_block_eq G hK hKn hs β
  have hcχ : ∀ i, Continuous fun V : Link4D Nc → G ↦
      expCut θ (t i) (classDeficit s (a i) (b i) (hab i) (Y i) V) :=
    fun i ↦ (continuous_expCut θ (t i)).comp
      (continuous_classDeficit hs (a i) (b i) (hab i) (Y i))
  have h := one_sub_sum_mul_integral_le_integral_prod (linkHaar4D G Nc) Finset.univ
    (P := coarseBoltzmann4D G
      (softBlockKer G s ak (pathBlockConf G (Nf := Nf) (Nc := Nc))) s β)
    (χ := fun i V ↦ expCut θ (t i) (classDeficit s (a i) (b i) (hab i) (Y i) V))
    (ε := fun i ↦ linkMoment s ak (16 * θ) ^ Fintype.card (Link4D Nc) *
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - mfl))) ^ (Y i).card *
      Real.exp (-(θ * t i)))
    (fun V ↦ coarseBoltzmann4D_nonneg hK0 s β V)
    (hcC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun i _ V ↦ expCut_nonneg _ _ _) (fun i _ V ↦ expCut_le_one _ _ _)
    (fun i _ ↦ ((hcχ i).mul hcC).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((continuous_finsetProd _ fun i _ ↦ hcχ i).mul hcC).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun i _ ↦ by
      rw [hZ]
      exact pathBlock_coarse_expCut_part hNf n' hn' hs hconj hinv hmax hquasi hW h1W hm ak
        hθ0 hθβ (hab i) (Y i) (t i))
  rw [hZ] at h
  exact h

/-- **The same for the plaquette function of every unitary representation** of dimension `d`,
    with the open set of the elements of deficit below `ε` and the floor `d - 16 ε`. -/
theorem carrier_pathBlock_coarse_expCut_part {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (n' : Fin 4 → ℕ) (hn' : ∀ μ : Fin 4, Nc μ = 2 * n' μ)
    {ε : ℝ} (hε : 0 < ε) (ak : ℝ) {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : 32 * θ ≤ β) {a b : Fin 4}
    (hab : a < b) (Y : Finset (Site4D Nc)) (t : ℝ) :
    (1 - linkMoment (charPlaq G R) ak (16 * θ) ^ Fintype.card (Link4D Nc) *
          ((((probHaar G) {g : G | (d : ℝ) - charPlaq G R g < ε}).toReal)⁻¹ ^ 16 *
            Real.exp (24 * β * ((d : ℝ) - ((d : ℝ) - 16 * ε)))) ^ Y.card *
          Real.exp (-(θ * t))) * wilsonPartition4D G (charPlaq G R) β Nf ≤
      ∫ V : Link4D Nc → G, expCut θ t (classDeficit (charPlaq G R) a b hab Y V) *
        coarseBoltzmann4D G (softBlockKer G (charPlaq G R) ak
          (pathBlockConf G (Nf := Nf) (Nc := Nc))) (charPlaq G R) β V ∂(linkHaar4D G Nc) := by
  have hW : IsOpen {g : G | (d : ℝ) - charPlaq G R g < ε} :=
    isOpen_lt (continuous_const.sub (continuous_charPlaq G R)) continuous_const
  have h1W : (1 : G) ∈ {g : G | (d : ℝ) - charPlaq G R g < ε} := by
    change (d : ℝ) - charPlaq G R 1 < ε
    rw [charPlaq_one_dim, sub_self]
    exact hε
  have hmax : ∀ g : G, charPlaq G R g ≤ charPlaq G R 1 := fun g ↦ by
    rw [charPlaq_one_dim]
    exact (le_abs_self _).trans (abs_charPlaq_le_dim G R g)
  have hquasi : ∀ x y : G, charPlaq G R 1 - charPlaq G R (x * y) ≤
      2 * (charPlaq G R 1 - charPlaq G R x) + 2 * (charPlaq G R 1 - charPlaq G R y) :=
    fun x y ↦ by
      rw [charPlaq_one_dim]
      exact deficit_mul_le R x y
  have h := pathBlock_coarse_expCut_part hNf n' hn' (continuous_charPlaq G R)
    (charPlaq_conj G R) (charPlaq_inv G R) hmax hquasi hW h1W (mfl := (d : ℝ) - 16 * ε)
    (fun a ha b hb c hc e he ↦ carrier_plaquette_floor R ha hb hc he) ak hθ0 hθβ hab Y t
  rw [charPlaq_one_dim] at h
  exact h

end Part

end

end Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
