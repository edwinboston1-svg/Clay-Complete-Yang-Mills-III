/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CutOffPartOfTheBlockedWeightFromTheConditionalMomentOfTheKernel4D

/-!
# The conditional moment of the soft block kernel on a class of squares

Namespace `Aperanton.ConditionalMomentOfTheSoftBlockKernelOnAClassOfSquares4D`.

The soft block kernel of a block map `B` is the product over the coarse links `ℓ` of the link
kernel `exp (a s ((B U ℓ)⁻¹ V ℓ)) / ∫ exp (a s)`. Given the fine configuration `U`, the coarse
configuration is `V ℓ = B U ℓ * X ℓ` with fluctuations `X ℓ` that are independent over the
links, each with the density `exp (a s x) / ∫ exp (a s)`. Let `s` be a class function, even,
greatest at `1`, with `s 1 - s (x y) ≤ 2 (s 1 - s x) + 2 (s 1 - s y)`.

* `deficit_plaquette_mul_le`: the deficit of the square of four products `w_i x_i` is at most
  twice the deficit of the square of the `w_i` plus eight times the sum of the deficits of the
  `x_i`.
* `classDeficit_le_of_relDeficit`: the deficit of a class of squares of `V` is at most twice
  that of `W` plus sixteen times the sum over all links of the deficits of `(W ℓ)⁻¹ V ℓ`.
* `linkMoment`, `linkMoment_eq`, `one_le_linkMoment`: the exponential moment of the deficit of
  one fluctuation; it is `exp (c s 1) ∫ exp ((a - c) s) / ∫ exp (a s)`.
* `integral_softBlockKer_mul_exp_relDeficit`: for every weight `c ℓ` of the coarse links, the
  integral of the kernel against `exp (∑ c ℓ (s 1 - s ((B U ℓ)⁻¹ V ℓ)))` is the product over
  the links of the link moments at `c ℓ`.
* `integral_softBlockKer_mul_exp_classDeficit_le`: the conditional moment of the deficit `D_Y`
  of a class of squares. For `θ ≥ 0` and every block map `B`,
  `∫ K U V exp (θ D_Y V) dV ≤ exp (2 θ D_Y (B U)) * linkMoment (16 θ) ^ (number of links)`.
* `coarse_class_expCut_part`: for a continuous block map, if the integral of
  `exp (2 θ D_Y (B U))` against Wilson's weight of the fine lattice is at most `M` times its
  total, the exponential cut-off of `D_Y` at the level `t` keeps the part
  `1 - linkMoment (16 θ) ^ (number of links) * M * exp (-(θ t))` of the total under the coarse
  weight.
* `carrier_integral_softBlockKer_mul_exp_classDeficit_le`, `carrier_coarse_class_expCut_part`:
  the two statements for the plaquette function of a continuous unitary representation.
-/

set_option autoImplicit false

namespace Aperanton.ConditionalMomentOfTheSoftBlockKernelOnAClassOfSquares4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D Aperanton.PlaquetteChessboard4D
open Aperanton.EnergyCutOffPartsOfTheComparisonStepFromTheLargeFieldBound4D
open Aperanton.CutOffPartOfTheBlockedWeightFromTheConditionalMomentOfTheKernel4D

noncomputable section

/-! ## Section 1. The deficit of a square of products -/

section Algebra

variable {G : Type} [Group G]

/-- **The deficit of the square of four products.** For a class function `s` that is even and
    obeys `s 1 - s (x y) ≤ 2 (s 1 - s x) + 2 (s 1 - s y)`, the deficit of
    `w₁ x₁ (w₂ x₂) (w₃ x₃)⁻¹ (w₄ x₄)⁻¹` is at most twice the deficit of `w₁ w₂ w₃⁻¹ w₄⁻¹` plus
    eight times the sum of the deficits of `x₁, x₂, x₃, x₄`. -/
theorem deficit_plaquette_mul_le {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hq : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    (w₁ w₂ w₃ w₄ x₁ x₂ x₃ x₄ : G) :
    s 1 - s (w₁ * x₁ * (w₂ * x₂) * (w₃ * x₃)⁻¹ * (w₄ * x₄)⁻¹) ≤
      2 * (s 1 - s (w₁ * w₂ * w₃⁻¹ * w₄⁻¹)) +
        8 * ((s 1 - s x₁) + (s 1 - s x₂) + (s 1 - s x₃) + (s 1 - s x₄)) := by
  have hid : w₁ * x₁ * (w₂ * x₂) * (w₃ * x₃)⁻¹ * (w₄ * x₄)⁻¹ =
      w₁ * x₁ * w₁⁻¹ * (w₁ * w₂ * x₂ * (w₁ * w₂)⁻¹) *
        (w₁ * w₂ * x₃⁻¹ * (w₁ * w₂)⁻¹ *
          (w₁ * w₂ * w₃⁻¹ * x₄⁻¹ * (w₁ * w₂ * w₃⁻¹)⁻¹)) *
        (w₁ * w₂ * w₃⁻¹ * w₄⁻¹) := by group
  have e1 : s (w₁ * x₁ * w₁⁻¹) = s x₁ := hs_conj w₁ x₁
  have e2 : s (w₁ * w₂ * x₂ * (w₁ * w₂)⁻¹) = s x₂ := hs_conj (w₁ * w₂) x₂
  have e3 : s (w₁ * w₂ * x₃⁻¹ * (w₁ * w₂)⁻¹) = s x₃ := by
    rw [hs_conj (w₁ * w₂) x₃⁻¹, hs_inv]
  have e4 : s (w₁ * w₂ * w₃⁻¹ * x₄⁻¹ * (w₁ * w₂ * w₃⁻¹)⁻¹) = s x₄ := by
    rw [hs_conj (w₁ * w₂ * w₃⁻¹) x₄⁻¹, hs_inv]
  have h1 := hq (w₁ * x₁ * w₁⁻¹ * (w₁ * w₂ * x₂ * (w₁ * w₂)⁻¹) *
    (w₁ * w₂ * x₃⁻¹ * (w₁ * w₂)⁻¹ * (w₁ * w₂ * w₃⁻¹ * x₄⁻¹ * (w₁ * w₂ * w₃⁻¹)⁻¹)))
    (w₁ * w₂ * w₃⁻¹ * w₄⁻¹)
  have h2 := hq (w₁ * x₁ * w₁⁻¹ * (w₁ * w₂ * x₂ * (w₁ * w₂)⁻¹))
    (w₁ * w₂ * x₃⁻¹ * (w₁ * w₂)⁻¹ * (w₁ * w₂ * w₃⁻¹ * x₄⁻¹ * (w₁ * w₂ * w₃⁻¹)⁻¹))
  have h3 := hq (w₁ * x₁ * w₁⁻¹) (w₁ * w₂ * x₂ * (w₁ * w₂)⁻¹)
  have h4 := hq (w₁ * w₂ * x₃⁻¹ * (w₁ * w₂)⁻¹)
    (w₁ * w₂ * w₃⁻¹ * x₄⁻¹ * (w₁ * w₂ * w₃⁻¹)⁻¹)
  rw [hid]
  linarith

/-- The deficit of the link `ℓ` of `V` relative to `W`: `s 1 - s ((W ℓ)⁻¹ * V ℓ)`. -/
def relDeficit {N : Fin 4 → ℕ} (s : G → ℝ) (W V : Link4D N → G) (ℓ : Link4D N) : ℝ :=
  s 1 - s ((W ℓ)⁻¹ * V ℓ)

theorem relDeficit_nonneg {N : Fin 4 → ℕ} {s : G → ℝ} (hmax : ∀ g, s g ≤ s 1)
    (W V : Link4D N → G) (ℓ : Link4D N) : 0 ≤ relDeficit s W V ℓ :=
  sub_nonneg.mpr (hmax _)

/-- **The deficit of one square of `V` against that of `W`.** The deficit of the square of the
    plane `(p, q)` at the site `y` in `V` is at most twice its deficit in `W` plus eight times
    the sum of the relative deficits of its four links. -/
theorem plaqVal_deficit_le_of_relDeficit {N : Fin 4 → ℕ} {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hq : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    {p q : Fin 4} (hpq : p < q) (W V : Link4D N → G) (y : Site4D N) :
    s 1 - plaqVal s p q hpq V y ≤ 2 * (s 1 - plaqVal s p q hpq W y) +
      8 * (relDeficit s W V (y, p) + relDeficit s W V (shiftSite4D y p, q) +
        relDeficit s W V (shiftSite4D y q, p) + relDeficit s W V (y, q)) := by
  have h := deficit_plaquette_mul_le hs_conj hs_inv hq (W (y, p)) (W (shiftSite4D y p, q))
    (W (shiftSite4D y q, p)) (W (y, q)) ((W (y, p))⁻¹ * V (y, p))
    ((W (shiftSite4D y p, q))⁻¹ * V (shiftSite4D y p, q))
    ((W (shiftSite4D y q, p))⁻¹ * V (shiftSite4D y q, p)) ((W (y, q))⁻¹ * V (y, q))
  simp only [mul_inv_cancel_left] at h
  exact h

/-- **The four links of the squares of a class against all links.** For a function `f ≥ 0` of
    the links and two distinct directions `p, q`, the sum over the sites `y` of a set of the
    values of `f` at the four links of the square of the plane `(p, q)` at `y` is at most twice
    the sum of `f` over all links. -/
theorem sum_class_links_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {p q : Fin 4} (hpq : p ≠ q)
    (Y : Finset (Site4D N)) {f : Link4D N → ℝ} (hf : ∀ ℓ, 0 ≤ f ℓ) :
    ∑ y ∈ Y, (f (y, p) + f (shiftSite4D y p, q) + f (shiftSite4D y q, p) + f (y, q)) ≤
      2 * ∑ ℓ : Link4D N, f ℓ := by
  have h1 : ∑ y ∈ Y, f (y, p) ≤ ∑ x : Site4D N, f (x, p) :=
    Finset.sum_le_univ_sum_of_nonneg fun x ↦ hf (x, p)
  have h4 : ∑ y ∈ Y, f (y, q) ≤ ∑ x : Site4D N, f (x, q) :=
    Finset.sum_le_univ_sum_of_nonneg fun x ↦ hf (x, q)
  have h2 : ∑ y ∈ Y, f (shiftSite4D y p, q) ≤ ∑ x : Site4D N, f (x, q) :=
    calc ∑ y ∈ Y, f (shiftSite4D y p, q)
        ≤ ∑ y : Site4D N, f (shiftSite4D y p, q) :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦ hf (shiftSite4D x p, q)
      _ = ∑ x : Site4D N, f (x, q) :=
          Equiv.sum_comp (CentreFluxSwapSplit4D.shiftEquiv p) fun x : Site4D N ↦ f (x, q)
  have h3 : ∑ y ∈ Y, f (shiftSite4D y q, p) ≤ ∑ x : Site4D N, f (x, p) :=
    calc ∑ y ∈ Y, f (shiftSite4D y q, p)
        ≤ ∑ y : Site4D N, f (shiftSite4D y q, p) :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦ hf (shiftSite4D x q, p)
      _ = ∑ x : Site4D N, f (x, p) :=
          Equiv.sum_comp (CentreFluxSwapSplit4D.shiftEquiv q) fun x : Site4D N ↦ f (x, p)
  have hx : ∀ x : Site4D N, f (x, p) + f (x, q) ≤ ∑ μ : Fin 4, f (x, μ) := by
    intro x
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({p, q} : Finset (Fin 4)))
      (f := fun μ : Fin 4 ↦ f (x, μ)) fun μ _ _ ↦ hf (x, μ)
    rw [Finset.sum_pair hpq] at h
    exact h
  have hdir : ∑ x : Site4D N, f (x, p) + ∑ x : Site4D N, f (x, q) ≤ ∑ ℓ : Link4D N, f ℓ :=
    calc ∑ x : Site4D N, f (x, p) + ∑ x : Site4D N, f (x, q)
        = ∑ x : Site4D N, (f (x, p) + f (x, q)) := Finset.sum_add_distrib.symm
      _ ≤ ∑ x : Site4D N, ∑ μ : Fin 4, f (x, μ) := Finset.sum_le_sum fun x _ ↦ hx x
      _ = ∑ ℓ : Link4D N, f ℓ := (Fintype.sum_prod_type (f := f)).symm
  have hsplit : ∑ y ∈ Y,
      (f (y, p) + f (shiftSite4D y p, q) + f (shiftSite4D y q, p) + f (y, q)) =
      ∑ y ∈ Y, f (y, p) + ∑ y ∈ Y, f (shiftSite4D y p, q) +
        ∑ y ∈ Y, f (shiftSite4D y q, p) + ∑ y ∈ Y, f (y, q) := by
    simp only [Finset.sum_add_distrib]
  rw [hsplit]
  linarith

/-- The sum over all links of the deficits of `V` relative to `W`. -/
def linkDeficit {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (W V : Link4D N → G) : ℝ :=
  ∑ ℓ : Link4D N, relDeficit s W V ℓ

/-- **The deficit of a class of squares of `V` against that of `W`.** For a class function `s`
    that is even, greatest at `1`, with `s 1 - s (x y) ≤ 2 (s 1 - s x) + 2 (s 1 - s y)`: the
    deficit of the squares of the plane `(p, q)` at the sites of `Y` in `V` is at most twice
    their deficit in `W` plus sixteen times the sum over all links of the deficits of
    `(W ℓ)⁻¹ V ℓ`. -/
theorem classDeficit_le_of_relDeficit {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1)
    (hq : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    {p q : Fin 4} (hpq : p < q) (Y : Finset (Site4D N)) (W V : Link4D N → G) :
    classDeficit s p q hpq Y V ≤
      2 * classDeficit s p q hpq Y W + 16 * linkDeficit s W V := by
  have hc := sum_class_links_le (ne_of_lt hpq) Y (relDeficit_nonneg hmax W V)
  have hsum : classDeficit s p q hpq Y V ≤ ∑ y ∈ Y, (2 * (s 1 - plaqVal s p q hpq W y) +
      8 * (relDeficit s W V (y, p) + relDeficit s W V (shiftSite4D y p, q) +
        relDeficit s W V (shiftSite4D y q, p) + relDeficit s W V (y, q))) :=
    Finset.sum_le_sum fun y _ ↦ plaqVal_deficit_le_of_relDeficit hs_conj hs_inv hq hpq W V y
  have hsplit : ∑ y ∈ Y, (2 * (s 1 - plaqVal s p q hpq W y) +
      8 * (relDeficit s W V (y, p) + relDeficit s W V (shiftSite4D y p, q) +
        relDeficit s W V (shiftSite4D y q, p) + relDeficit s W V (y, q))) =
      2 * classDeficit s p q hpq Y W +
        8 * ∑ y ∈ Y, (relDeficit s W V (y, p) + relDeficit s W V (shiftSite4D y p, q) +
          relDeficit s W V (shiftSite4D y q, p) + relDeficit s W V (y, q)) := by
    unfold classDeficit
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hld : linkDeficit s W V = ∑ ℓ : Link4D N, relDeficit s W V ℓ := rfl
  linarith

end Algebra

/-! ## Section 2. The moment of one fluctuation and the product over the links -/

section LinkMoment

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The exponential moment of the deficit of one fluctuation of the link kernel:
    the integral of `exp (a s g) / ∫ exp (a s)` against `exp (c (s 1 - s g))`. -/
def linkMoment (s : G → ℝ) (a c : ℝ) : ℝ :=
  ∫ g : G, softLinkKer G s a g 1 * Real.exp (c * (s 1 - s g)) ∂(probHaar G)

/-- The integral of the link kernel about `w` against the exponential of the deficit of
    `w⁻¹ v` is the link moment, at every `w`. -/
theorem integral_softLinkKer_mul_exp_deficit (s : G → ℝ) (a c : ℝ) (w : G) :
    ∫ v : G, softLinkKer G s a v w * Real.exp (c * (s 1 - s (w⁻¹ * v))) ∂(probHaar G) =
      linkMoment s a c := by
  unfold linkMoment
  calc ∫ v : G, softLinkKer G s a v w * Real.exp (c * (s 1 - s (w⁻¹ * v))) ∂(probHaar G)
      = ∫ v : G, (fun g : G ↦ softLinkKer G s a g 1 * Real.exp (c * (s 1 - s g))) (w⁻¹ * v)
          ∂(probHaar G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
        simp only [softLinkKer, inv_one, one_mul]
    _ = ∫ g : G, softLinkKer G s a g 1 * Real.exp (c * (s 1 - s g)) ∂(probHaar G) :=
        integral_mul_left_eq_self (μ := probHaar G)
          (fun g : G ↦ softLinkKer G s a g 1 * Real.exp (c * (s 1 - s g))) w⁻¹

/-- **The link moment in closed form:** `exp (c s 1) ∫ exp ((a - c) s) / ∫ exp (a s)`. -/
theorem linkMoment_eq (s : G → ℝ) (a c : ℝ) :
    linkMoment s a c =
      Real.exp (c * s 1) * softLinkNorm G s (a - c) / softLinkNorm G s a := by
  have hpt : ∀ g : G, softLinkKer G s a g 1 * Real.exp (c * (s 1 - s g)) =
      Real.exp (c * s 1) / softLinkNorm G s a * Real.exp ((a - c) * s g) := by
    intro g
    have e1 : softLinkKer G s a g 1 = Real.exp (a * s g) / softLinkNorm G s a := by
      unfold softLinkKer
      rw [inv_one, one_mul]
    have e2 : Real.exp (a * s g) * Real.exp (c * (s 1 - s g)) =
        Real.exp (c * s 1) * Real.exp ((a - c) * s g) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc softLinkKer G s a g 1 * Real.exp (c * (s 1 - s g))
        = Real.exp (a * s g) / softLinkNorm G s a * Real.exp (c * (s 1 - s g)) := by rw [e1]
      _ = Real.exp (a * s g) * Real.exp (c * (s 1 - s g)) / softLinkNorm G s a := by ring
      _ = Real.exp (c * s 1) * Real.exp ((a - c) * s g) / softLinkNorm G s a := by rw [e2]
      _ = Real.exp (c * s 1) / softLinkNorm G s a * Real.exp ((a - c) * s g) := by ring
  have h1 : ∫ g : G, softLinkKer G s a g 1 * Real.exp (c * (s 1 - s g)) ∂(probHaar G) =
      ∫ g : G, Real.exp (c * s 1) / softLinkNorm G s a * Real.exp ((a - c) * s g)
        ∂(probHaar G) :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  unfold linkMoment
  rw [h1, integral_const_mul]
  unfold softLinkNorm
  ring

/-- For `c ≥ 0` and `s` greatest at `1` the link moment is at least `1`. -/
theorem one_le_linkMoment {s : G → ℝ} (hs : Continuous s) (hmax : ∀ g, s g ≤ s 1) (a : ℝ)
    {c : ℝ} (hc : 0 ≤ c) : 1 ≤ linkMoment s a c := by
  have hk : Continuous fun g : G ↦ softLinkKer G s a g 1 :=
    (continuous_softLinkKer G hs a).comp (continuous_id.prodMk continuous_const)
  have he : Continuous fun g : G ↦ Real.exp (c * (s 1 - s g)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub hs))
  have hpt : ∀ g : G, softLinkKer G s a g 1 ≤
      softLinkKer G s a g 1 * Real.exp (c * (s 1 - s g)) := by
    intro g
    have h2 : 1 ≤ Real.exp (c * (s 1 - s g)) :=
      Real.one_le_exp (mul_nonneg hc (sub_nonneg.mpr (hmax g)))
    have h3 := mul_le_mul_of_nonneg_left h2 (softLinkKer_pos G hs a g 1).le
    rw [mul_one] at h3
    exact h3
  calc (1 : ℝ) = ∫ g : G, softLinkKer G s a g 1 ∂(probHaar G) :=
        (integral_softLinkKer G hs a 1).symm
    _ ≤ ∫ g : G, softLinkKer G s a g 1 * Real.exp (c * (s 1 - s g)) ∂(probHaar G) :=
        integral_mono
          (hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((hk.mul he).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          hpt

/-- **The integral of the soft block kernel against the exponential of a weighted sum of the
    relative deficits of the links.** For every block map `B`, every fine configuration `U`
    and every weight `c` of the coarse links, it is the product over the links of the link
    moments at `c ℓ`. -/
theorem integral_softBlockKer_mul_exp_relDeficit {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (B : (Link4D Nf → G) → (Link4D Nc → G)) (U : Link4D Nf → G)
    (c : Link4D Nc → ℝ) :
    ∫ V : Link4D Nc → G, softBlockKer G s a B U V *
        Real.exp (∑ ℓ : Link4D Nc, c ℓ * relDeficit s (B U) V ℓ) ∂(linkHaar4D G Nc) =
      ∏ ℓ : Link4D Nc, linkMoment s a (c ℓ) := by
  have hpt : ∀ V : Link4D Nc → G, softBlockKer G s a B U V *
      Real.exp (∑ ℓ : Link4D Nc, c ℓ * relDeficit s (B U) V ℓ) =
      ∏ ℓ : Link4D Nc, softLinkKer G s a (V ℓ) (B U ℓ) *
        Real.exp (c ℓ * (s 1 - s ((B U ℓ)⁻¹ * V ℓ))) := by
    intro V
    unfold softBlockKer relDeficit
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  calc ∫ V : Link4D Nc → G, softBlockKer G s a B U V *
        Real.exp (∑ ℓ : Link4D Nc, c ℓ * relDeficit s (B U) V ℓ) ∂(linkHaar4D G Nc)
      = ∫ V : Link4D Nc → G, ∏ ℓ : Link4D Nc, softLinkKer G s a (V ℓ) (B U ℓ) *
          Real.exp (c ℓ * (s 1 - s ((B U ℓ)⁻¹ * V ℓ))) ∂(linkHaar4D G Nc) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∏ ℓ : Link4D Nc, ∫ v : G, softLinkKer G s a v (B U ℓ) *
          Real.exp (c ℓ * (s 1 - s ((B U ℓ)⁻¹ * v))) ∂(probHaar G) := by
        unfold linkHaar4D
        rw [integral_fintype_prod_eq_prod (fun (ℓ : Link4D Nc) (v : G) ↦
          softLinkKer G s a v (B U ℓ) * Real.exp (c ℓ * (s 1 - s ((B U ℓ)⁻¹ * v))))]
    _ = ∏ ℓ : Link4D Nc, linkMoment s a (c ℓ) :=
        Finset.prod_congr rfl fun ℓ _ ↦
          integral_softLinkKer_mul_exp_deficit s a (c ℓ) (B U ℓ)

end LinkMoment

/-! ## Section 3. The conditional moment of the deficit of a class of squares -/

section Block

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **The conditional moment of the soft block kernel on a class of squares.** Let `s` be
    continuous, a class function, even, greatest at `1`, with
    `s 1 - s (x y) ≤ 2 (s 1 - s x) + 2 (s 1 - s y)`. For every block map `B`, every fine
    configuration `U`, every `θ ≥ 0` and every set `Y` of sites of the coarse lattice, the
    integral of the kernel against `exp (θ D_Y V)`, `D_Y` the deficit of the squares of the
    plane `(p, q)` at the sites of `Y`, is at most `exp (2 θ D_Y (B U))` times the link moment
    at `16 θ` to the power of the number of coarse links. -/
theorem integral_softBlockKer_mul_exp_classDeficit_le {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1)
    (hq : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    (a : ℝ) (B : (Link4D Nf → G) → (Link4D Nc → G)) {θ : ℝ} (hθ : 0 ≤ θ)
    {p q : Fin 4} (hpq : p < q) (Y : Finset (Site4D Nc)) (U : Link4D Nf → G) :
    ∫ V : Link4D Nc → G, softBlockKer G s a B U V *
        Real.exp (θ * classDeficit s p q hpq Y V) ∂(linkHaar4D G Nc) ≤
      Real.exp (2 * θ * classDeficit s p q hpq Y (B U)) *
        linkMoment s a (16 * θ) ^ Fintype.card (Link4D Nc) := by
  have hcK : Continuous fun V : Link4D Nc → G ↦ softBlockKer G s a B U V := by
    unfold softBlockKer
    refine continuous_finsetProd _ fun ℓ _ ↦ ?_
    have h1 : Continuous fun V : Link4D Nc → G ↦ (V ℓ, B U ℓ) :=
      (continuous_apply ℓ).prodMk continuous_const
    exact (continuous_softLinkKer G hs a).comp h1
  have hcR : Continuous fun V : Link4D Nc → G ↦
      Real.exp (∑ ℓ : Link4D Nc, 16 * θ * relDeficit s (B U) V ℓ) := by
    unfold relDeficit
    exact Real.continuous_exp.comp (continuous_finsetSum _ fun ℓ _ ↦
      continuous_const.mul (continuous_const.sub
        (hs.comp (continuous_const.mul (continuous_apply ℓ)))))
  have hcD : Continuous fun V : Link4D Nc → G ↦
      Real.exp (θ * classDeficit s p q hpq Y V) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_classDeficit hs p q hpq Y))
  have hi1 : Integrable (fun V : Link4D Nc → G ↦ softBlockKer G s a B U V *
      Real.exp (θ * classDeficit s p q hpq Y V)) (linkHaar4D G Nc) :=
    (hcK.mul hcD).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun V : Link4D Nc → G ↦
      Real.exp (2 * θ * classDeficit s p q hpq Y (B U)) * (softBlockKer G s a B U V *
        Real.exp (∑ ℓ : Link4D Nc, 16 * θ * relDeficit s (B U) V ℓ)))
      (linkHaar4D G Nc) :=
    (continuous_const.mul (hcK.mul hcR)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ V : Link4D Nc → G, softBlockKer G s a B U V *
      Real.exp (θ * classDeficit s p q hpq Y V) ≤
      Real.exp (2 * θ * classDeficit s p q hpq Y (B U)) * (softBlockKer G s a B U V *
        Real.exp (∑ ℓ : Link4D Nc, 16 * θ * relDeficit s (B U) V ℓ)) := by
    intro V
    have h := classDeficit_le_of_relDeficit hs_conj hs_inv hmax hq hpq Y (B U) V
    have hsum : ∑ ℓ : Link4D Nc, 16 * θ * relDeficit s (B U) V ℓ =
        16 * θ * linkDeficit s (B U) V := by
      unfold linkDeficit
      rw [Finset.mul_sum]
    have hexp : θ * classDeficit s p q hpq Y V ≤
        2 * θ * classDeficit s p q hpq Y (B U) +
          ∑ ℓ : Link4D Nc, 16 * θ * relDeficit s (B U) V ℓ := by
      rw [hsum]
      have h' := mul_le_mul_of_nonneg_left h hθ
      have e : θ * (2 * classDeficit s p q hpq Y (B U) + 16 * linkDeficit s (B U) V) =
          2 * θ * classDeficit s p q hpq Y (B U) + 16 * θ * linkDeficit s (B U) V := by
        ring
      rw [e] at h'
      exact h'
    have he : Real.exp (θ * classDeficit s p q hpq Y V) ≤
        Real.exp (2 * θ * classDeficit s p q hpq Y (B U)) *
          Real.exp (∑ ℓ : Link4D Nc, 16 * θ * relDeficit s (B U) V ℓ) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hexp
    calc softBlockKer G s a B U V * Real.exp (θ * classDeficit s p q hpq Y V)
        ≤ softBlockKer G s a B U V * (Real.exp (2 * θ * classDeficit s p q hpq Y (B U)) *
            Real.exp (∑ ℓ : Link4D Nc, 16 * θ * relDeficit s (B U) V ℓ)) :=
          mul_le_mul_of_nonneg_left he (softBlockKer_nonneg G hs a B U V)
      _ = Real.exp (2 * θ * classDeficit s p q hpq Y (B U)) * (softBlockKer G s a B U V *
            Real.exp (∑ ℓ : Link4D Nc, 16 * θ * relDeficit s (B U) V ℓ)) := by ring
  calc ∫ V : Link4D Nc → G, softBlockKer G s a B U V *
        Real.exp (θ * classDeficit s p q hpq Y V) ∂(linkHaar4D G Nc)
      ≤ ∫ V : Link4D Nc → G, Real.exp (2 * θ * classDeficit s p q hpq Y (B U)) *
          (softBlockKer G s a B U V *
            Real.exp (∑ ℓ : Link4D Nc, 16 * θ * relDeficit s (B U) V ℓ))
          ∂(linkHaar4D G Nc) := integral_mono hi1 hi2 hpt
    _ = Real.exp (2 * θ * classDeficit s p q hpq Y (B U)) *
          ∏ _ℓ : Link4D Nc, linkMoment s a (16 * θ) := by
        rw [integral_const_mul,
          integral_softBlockKer_mul_exp_relDeficit s a B U (fun _ ↦ 16 * θ)]
    _ = Real.exp (2 * θ * classDeficit s p q hpq Y (B U)) *
          linkMoment s a (16 * θ) ^ Fintype.card (Link4D Nc) := by
        rw [Finset.prod_const, Finset.card_univ]

end Block

/-! ## Section 4. The part the cut-off of a class of squares keeps under the coarse weight -/

section CutOff

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The part the exponential cut-off of the deficit of a class of coarse squares keeps under
    the coarse weight of the soft block kernel.** Let `s` be continuous, a class function,
    even, greatest at `1`, with `s 1 - s (x y) ≤ 2 (s 1 - s x) + 2 (s 1 - s y)`, `B` a
    continuous block map, `θ ≥ 0`, `Y` a set of sites of the coarse lattice. If the integral of
    `exp (2 θ D_Y (B U))` against Wilson's weight of the fine lattice is at most `M` times its
    total `Z`, then
    `(1 - linkMoment (16 θ) ^ (number of coarse links) * M * exp (-(θ t))) * Z ≤
      ∫ max 0 (1 - exp (θ (D_Y V - t))) * coarseBoltzmann4D G (softBlockKer G s a B) s β V dV`. -/
theorem coarse_class_expCut_part {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1)
    (hq : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    (a : ℝ) {B : (Link4D Nf → G) → (Link4D Nc → G)} (hB : Continuous B) (β : ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) {p q : Fin 4} (hpq : p < q) (Y : Finset (Site4D Nc)) {M : ℝ}
    (hfine : ∫ U, Real.exp (2 * θ * classDeficit s p q hpq Y (B U)) *
        wilsonBoltzmann4D s β U ∂(linkHaar4D G Nf) ≤ M * wilsonPartition4D G s β Nf)
    (t : ℝ) :
    (1 - linkMoment s a (16 * θ) ^ Fintype.card (Link4D Nc) * M * Real.exp (-(θ * t))) *
        wilsonPartition4D G s β Nf ≤
      ∫ V, expCut θ t (classDeficit s p q hpq Y V) *
        coarseBoltzmann4D G (softBlockKer G s a B) s β V ∂(linkHaar4D G Nc) := by
  have hL0 : 0 ≤ linkMoment s a (16 * θ) ^ Fintype.card (Link4D Nc) :=
    pow_nonneg (zero_le_one.trans
      (one_le_linkMoment hs hmax a (mul_nonneg (by norm_num) hθ))) _
  have hcD : Continuous fun U : Link4D Nf → G ↦ classDeficit s p q hpq Y (B U) :=
    (continuous_classDeficit hs p q hpq Y).comp hB
  have hg : Continuous fun U : Link4D Nf → G ↦
      linkMoment s a (16 * θ) ^ Fintype.card (Link4D Nc) *
        Real.exp (2 * θ * classDeficit s p q hpq Y (B U)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hcD))
  have hker : ∀ U : Link4D Nf → G, ∫ V, softBlockKer G s a B U V *
      Real.exp (θ * classDeficit s p q hpq Y V) ∂(linkHaar4D G Nc) ≤
      linkMoment s a (16 * θ) ^ Fintype.card (Link4D Nc) *
        Real.exp (2 * θ * classDeficit s p q hpq Y (B U)) := fun U ↦
    (integral_softBlockKer_mul_exp_classDeficit_le hs hs_conj hs_inv hmax hq a B hθ hpq Y
      U).trans (le_of_eq (mul_comm _ _))
  have hfine' : ∫ U, linkMoment s a (16 * θ) ^ Fintype.card (Link4D Nc) *
      Real.exp (2 * θ * classDeficit s p q hpq Y (B U)) * wilsonBoltzmann4D s β U
      ∂(linkHaar4D G Nf) ≤
      linkMoment s a (16 * θ) ^ Fintype.card (Link4D Nc) * M *
        wilsonPartition4D G s β Nf := by
    have e : (fun U : Link4D Nf → G ↦ linkMoment s a (16 * θ) ^ Fintype.card (Link4D Nc) *
        Real.exp (2 * θ * classDeficit s p q hpq Y (B U)) * wilsonBoltzmann4D s β U) =
        fun U ↦ linkMoment s a (16 * θ) ^ Fintype.card (Link4D Nc) *
          (Real.exp (2 * θ * classDeficit s p q hpq Y (B U)) * wilsonBoltzmann4D s β U) := by
      funext U
      ring
    rw [e, integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hfine hL0
  exact coarse_expCut_part (continuous_softBlockKer G hs a hB) (integral_softBlockKer G hs a B)
    (softBlockKer_nonneg G hs a B) hs β (continuous_classDeficit hs p q hpq Y) hg (t := t)
    hker hfine'

end CutOff

/-! ## Section 5. The plaquette function of a unitary carrier -/

section CarrierAlgebra

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The plaquette function of a unitary carrier is greatest at `1`. -/
theorem carrier_le_one {d : ℕ} (R : ContUnitaryRep G d) (g : G) :
    charPlaq G R g ≤ charPlaq G R 1 := by
  rw [charPlaq_one_dim]
  exact (le_abs_self _).trans (abs_charPlaq_le_dim G R g)

/-- The deficit of a product in a unitary carrier, with the value at `1` for the dimension. -/
theorem carrier_deficit_mul_le {d : ℕ} (R : ContUnitaryRep G d) (x y : G) :
    charPlaq G R 1 - charPlaq G R (x * y) ≤
      2 * (charPlaq G R 1 - charPlaq G R x) + 2 * (charPlaq G R 1 - charPlaq G R y) := by
  rw [charPlaq_one_dim]
  exact deficit_mul_le R x y

end CarrierAlgebra

section CarrierBlock

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **The conditional moment for a unitary carrier.** For the plaquette function of a
    continuous unitary representation `R`, every block map `B`, every `θ ≥ 0` and every set
    `Y` of coarse sites. -/
theorem carrier_integral_softBlockKer_mul_exp_classDeficit_le {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {d : ℕ} (R : ContUnitaryRep G d) (a : ℝ)
    (B : (Link4D Nf → G) → (Link4D Nc → G)) {θ : ℝ} (hθ : 0 ≤ θ) {p q : Fin 4}
    (hpq : p < q) (Y : Finset (Site4D Nc)) (U : Link4D Nf → G) :
    ∫ V : Link4D Nc → G, softBlockKer G (charPlaq G R) a B U V *
        Real.exp (θ * classDeficit (charPlaq G R) p q hpq Y V) ∂(linkHaar4D G Nc) ≤
      Real.exp (2 * θ * classDeficit (charPlaq G R) p q hpq Y (B U)) *
        linkMoment (charPlaq G R) a (16 * θ) ^ Fintype.card (Link4D Nc) :=
  integral_softBlockKer_mul_exp_classDeficit_le (continuous_charPlaq G R) (charPlaq_conj G R)
    (charPlaq_inv G R) (carrier_le_one R) (carrier_deficit_mul_le R) a B hθ hpq Y U

end CarrierBlock

section CarrierCutOff

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The part the cut-off of a class of coarse squares keeps, for a unitary carrier.** -/
theorem carrier_coarse_class_expCut_part {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {d : ℕ} (R : ContUnitaryRep G d) (a : ℝ)
    {B : (Link4D Nf → G) → (Link4D Nc → G)} (hB : Continuous B) (β : ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) {p q : Fin 4} (hpq : p < q) (Y : Finset (Site4D Nc)) {M : ℝ}
    (hfine : ∫ U, Real.exp (2 * θ * classDeficit (charPlaq G R) p q hpq Y (B U)) *
        wilsonBoltzmann4D (charPlaq G R) β U ∂(linkHaar4D G Nf) ≤
      M * wilsonPartition4D G (charPlaq G R) β Nf) (t : ℝ) :
    (1 - linkMoment (charPlaq G R) a (16 * θ) ^ Fintype.card (Link4D Nc) * M *
        Real.exp (-(θ * t))) * wilsonPartition4D G (charPlaq G R) β Nf ≤
      ∫ V, expCut θ t (classDeficit (charPlaq G R) p q hpq Y V) *
        coarseBoltzmann4D G (softBlockKer G (charPlaq G R) a B) (charPlaq G R) β V
        ∂(linkHaar4D G Nc) :=
  coarse_class_expCut_part (continuous_charPlaq G R) (charPlaq_conj G R) (charPlaq_inv G R)
    (carrier_le_one R) (carrier_deficit_mul_le R) a hB β hθ hpq Y hfine t

end CarrierCutOff

end

end Aperanton.ConditionalMomentOfTheSoftBlockKernelOnAClassOfSquares4D
