/-
  Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
  A form on the link fields of the four-dimensional torus that is invariant under the
  translations and vanishes against the lattice gradients has no mass term on the fields of
  one direction: it is the total of its kernel times the squared norm of the profile, minus
  half the kernel-weighted squared increments of the profile, and the total of the kernel is
  at most the side of the torus times the second moment of the kernel along that direction
  over the second moment of the centred coordinate on the circle.
-/
import Aperanton.LatticeGaugeModel4D

set_option linter.style.header false

/-!
# A gauge-null form on link fields has no mass term

## What it binds

The sites `Site4D`, the links `Link4D` and the shift `shiftSite4D` of the four-dimensional
torus. A kernel `q : Link4D N → Link4D N → ℝ` stands for the second derivative, at the unit
coarse field, of a function of the real link fields: in the use this module is written for,
the integrated slice of one block step read through a one-parameter subgroup (the module
`WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D`,
`ymExpect4D_stapledBlockKer_oneParamField_sub_gradient`: that function does not change when a
lattice gradient is subtracted).

## What it proves

* `GNM0` (`dirKernel`, `dirForm`, `layerMarginal`, `centredCoord`, `centredNorm`). The kernel
  of the links of one direction read from the origin, `k z = q (0, μ) (z, μ)`; the form on
  the fields of the direction `μ` with a profile `u`; the sum of `k` over the layer `z μ = t`;
  the centred coordinate of a point of the circle and the centred `ℓ¹` norm of a site.
* `GNM1` (`kernel_eq_dirKernel_sub`, `dirForm_eq_total_mul_sq_sub_half_increments`). FROM THE
  TRANSLATIONS: `q (x, μ) (y, μ) = k (y − x)`, and
  `Q(u) = (Σ_z k z) Σ_x u(x)² − ½ Σ_z k z Σ_x (u(x + z) − u(x))²`. The second term is zero on
  a constant profile and quadratic in the increments of the profile.
* `GNM2` (`layerMarginal_add_one`, `layerMarginal_eq_zero_layer`,
  `sum_dirKernel_mul_layer_fun`, `sum_dirKernel_eq_side_mul_layerMarginal`,
  `total_mul_circleSecondMoment_eq`). FROM THE GAUGE-NULL LAW: the layer sums of `k` along its
  own direction are all equal; so `Σ_z k z h(z μ) = m Σ_t h t` for every function `h` of the
  circle, `Σ_z k z = (side) m`, and
  `(Σ_z k z) Σ_t c(t)² = (side) Σ_z k z c(z μ)²`, `c` the centred coordinate.
* `GNM3` (`abs_total_mul_circleSecondMoment_le`). THE BOUND OF THE MASS COEFFICIENT:
  `|Σ_z k z| Σ_t c(t)² ≤ (side) Σ_z |k z| c(z μ)²`. On a circle of `n` layers `Σ_t c(t)²` is
  of the order `n³ / 12`, so the coefficient of `Σ_x u(x)²` is at most of the order
  `12 M₂ / n²`, `M₂` the second moment of the kernel along its direction.
* `GNM4` (`dirForm_const_one`, `abs_dirForm_const_one_mul_circleSecondMoment_le`,
  `abs_dirForm_le_of_lipschitz`). THE CONSTANT PROFILE: `Q(1) = (Σ_z k z) #sites`, at most
  `#sites (side) M₂ / Σ_t c(t)²` in absolute value. A LIPSCHITZ PROFILE, `|u(x + z) − u(x)| ≤
  Λ ‖z‖₁` in the centred norm: `|Q(u)| ≤ |Σ_z k z| Σ_x u(x)² + ½ Λ² #sites Σ_z |k z| ‖z‖₁²`.
* `GNM5` (`massKernel`, `massKernel_translation`, `dirForm_massKernel_const_one`,
  `not_gaugeNull_massKernel`). THE OTHER SIDE: the kernel of the squared norm (the mass term)
  is invariant under the translations, its form on the constant profile is the number of the
  sites, and it is not gauge-null on a torus with a side of at least two.

## How it meets the other roots

The upper side of part (d1) of the rung tool asks the second difference of the integrated
slice along a smooth mode to be the Maxwell form up to the fourth order of the wave number,
with no term of the order of the squared size of the mode. Roots 1040 and 1041 bound that
second difference along a lift and keep, beside the coarse energy, a mean of a mixed sum of
the order of the squared sizes; the operator's test of 2026-12-10 reads such a term at the
constant mode as a mass. This module is the mechanism that removes it, in the linear algebra
of the second derivative: the gauge-null law forces the layer sums of the kernel along its
direction to be equal, and equal layer sums of a kernel with a second moment have a total of
the order `1 / n²`. On the profiles of one direction the form is then a kernel-weighted sum
of squared increments, of the second order in the wave number, FROM the second moment of the
kernel alone. The second moment of the kernel is a decay of the fibre covariance of the
kernel forces of two coarse links in their distance, the statement the second route to S2
asks (root 1042). The module does not prove that decay, does not treat two directions at
once (the cross terms carry the first moments of the kernel) and does not identify the
coefficient of the squared increments with the stiffness. The count read from root 961 stays
seven.

## Its strength

Every statement is for every kernel with the two laws named in it (the translations for
`GNM1`; the gauge-null law in the second argument for `GNM2`, `GNM3`); no decay is assumed in
the identities, and the bounds carry the moments of the kernel on their right sides.

## The domain of the theorems

Every four-dimensional torus with nonzero sides, every direction, every real kernel on the
pairs of links, every real profile.
-/

set_option autoImplicit false

namespace Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D

open Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D

noncomputable section

/-! ## Section 0 (`GNM0`). The objects -/

/-- **`GNM0` (`dirKernel`).** The kernel of the links of the direction `μ` read from the
    origin. -/
def dirKernel {N : Fin 4 → ℕ} (q : Link4D N → Link4D N → ℝ) (μ : Fin 4) (z : Site4D N) : ℝ :=
  q ((0 : Site4D N), μ) (z, μ)

/-- **`GNM0` (`dirForm`).** The form on the fields of the direction `μ` with the profile
    `u`. -/
def dirForm {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (q : Link4D N → Link4D N → ℝ) (μ : Fin 4)
    (u : Site4D N → ℝ) : ℝ :=
  ∑ x : Site4D N, ∑ y : Site4D N, q (x, μ) (y, μ) * u x * u y

/-- **`GNM0` (`layerMarginal`).** The sum of the kernel of the direction `μ` over the layer
    `z μ = t`. -/
def layerMarginal {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (q : Link4D N → Link4D N → ℝ)
    (μ : Fin 4) (t : ZMod (N μ)) : ℝ :=
  ∑ z : Site4D N, if z μ = t then dirKernel q μ z else 0

/-- **`GNM0` (`centredCoord`).** The centred coordinate of a point of the circle: its
    representative of the least absolute value. -/
def centredCoord {n : ℕ} (t : ZMod n) : ℝ := ((t.valMinAbs : ℤ) : ℝ)

/-- **`GNM0` (`centredNorm`).** The centred `ℓ¹` norm of a site of the torus. -/
def centredNorm {N : Fin 4 → ℕ} (z : Site4D N) : ℝ := ∑ α : Fin 4, |centredCoord (z α)|

/-! ## Section 1 (`GNM1`). From the translations: the form in increments -/

/-- **`GNM1` (`kernel_eq_dirKernel_sub`).** Under the translations the kernel of two links of
    one direction reads their difference. -/
theorem kernel_eq_dirKernel_sub {N : Fin 4 → ℕ} (q : Link4D N → Link4D N → ℝ)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (μ : Fin 4) (x y : Site4D N) : q (x, μ) (y, μ) = dirKernel q μ (y - x) := by
  have h := hT (-x) x y μ μ
  rw [add_neg_cancel] at h
  unfold dirKernel
  rw [sub_eq_add_neg, h]

/-- **`GNM1` (`dirForm_eq_total_mul_sq_sub_half_increments`).** THE FORM IN INCREMENTS: under
    the translations, the form on the profile `u` is the total of the kernel times the squared
    norm of `u`, minus half the kernel-weighted squared increments of `u`. -/
theorem dirForm_eq_total_mul_sq_sub_half_increments {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (μ : Fin 4) (u : Site4D N → ℝ) :
    dirForm q μ u = (∑ z : Site4D N, dirKernel q μ z) * ∑ x : Site4D N, u x ^ 2 -
      1 / 2 * ∑ z : Site4D N, dirKernel q μ z * ∑ x : Site4D N, (u (x + z) - u x) ^ 2 := by
  have hstep : ∀ z : Site4D N, ∑ x : Site4D N, u x * u (x + z) =
      ∑ x : Site4D N, u x ^ 2 - 1 / 2 * ∑ x : Site4D N, (u (x + z) - u x) ^ 2 := by
    intro z
    have hshift : ∑ x : Site4D N, u (x + z) ^ 2 = ∑ x : Site4D N, u x ^ 2 :=
      Equiv.sum_comp (Equiv.addRight z) (fun x ↦ u x ^ 2)
    have hexp : ∑ x : Site4D N, (u (x + z) - u x) ^ 2 =
        ∑ x : Site4D N, u (x + z) ^ 2 + ∑ x : Site4D N, u x ^ 2 -
          2 * ∑ x : Site4D N, u x * u (x + z) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hexp, hshift]
    ring
  have h1 : ∀ x : Site4D N, ∑ y : Site4D N, q (x, μ) (y, μ) * u x * u y =
      ∑ z : Site4D N, dirKernel q μ z * (u x * u (x + z)) := by
    intro x
    have hre := Equiv.sum_comp (Equiv.addLeft x) (fun y ↦ q (x, μ) (y, μ) * u x * u y)
    rw [← hre]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change q (x, μ) (x + z, μ) * u x * u (x + z) = _
    rw [kernel_eq_dirKernel_sub q hT μ x (x + z), add_sub_cancel_left]
    ring
  have hre : dirForm q μ u =
      ∑ z : Site4D N, dirKernel q μ z * ∑ x : Site4D N, u x * u (x + z) := by
    unfold dirForm
    rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum]
  have hsum : ∑ z : Site4D N, dirKernel q μ z * ∑ x : Site4D N, u x * u (x + z) =
      ∑ z : Site4D N, dirKernel q μ z *
        (∑ x : Site4D N, u x ^ 2 - 1 / 2 * ∑ x : Site4D N, (u (x + z) - u x) ^ 2) :=
    Finset.sum_congr rfl fun z _ ↦ by rw [hstep z]
  rw [hre, hsum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  ring

/-! ## Section 2 (`GNM2`). From the gauge-null law: equal layer sums -/

/-- **`GNM2` (`layerMarginal_add_one`).** FROM THE GAUGE-NULL LAW: the sum of the kernel over a
    layer of its own direction is the sum over the next layer. -/
theorem layerMarginal_add_one {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ : Fin 4) (t : ZMod (N μ)) : layerMarginal q μ (t + 1) = layerMarginal q μ t := by
  have key : ∑ x : Site4D N, dirKernel q μ x *
      ((if x μ + 1 = t + 1 then (1 : ℝ) else 0) - (if x μ = t + 1 then (1 : ℝ) else 0)) =
        0 := by
    refine Eq.trans ?_ (hG (fun x ↦ if x μ = t + 1 then (1 : ℝ) else 0) ((0 : Site4D N), μ))
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single μ]
    · have hsh : shiftSite4D x μ μ = x μ + 1 := by
        unfold shiftSite4D
        exact Function.update_self _ _ _
      change dirKernel q μ x * _ = q ((0 : Site4D N), μ) (x, μ) *
        ((if shiftSite4D x μ μ = t + 1 then (1 : ℝ) else 0) -
          (if x μ = t + 1 then (1 : ℝ) else 0))
      rw [hsh]
      rfl
    · intro ν _ hν
      have hsh : shiftSite4D x ν μ = x μ := by
        unfold shiftSite4D
        exact Function.update_of_ne (fun h ↦ hν h.symm) _ _
      change q ((0 : Site4D N), μ) (x, ν) *
        ((if shiftSite4D x ν μ = t + 1 then (1 : ℝ) else 0) -
          (if x μ = t + 1 then (1 : ℝ) else 0)) = 0
      rw [hsh, sub_self, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ μ) h
  have h1 : ∀ x : Site4D N, (if x μ = t then dirKernel q μ x else 0) -
      (if x μ = t + 1 then dirKernel q μ x else 0) =
      dirKernel q μ x *
        ((if x μ + 1 = t + 1 then (1 : ℝ) else 0) - (if x μ = t + 1 then (1 : ℝ) else 0)) := by
    intro x
    rw [mul_sub]
    simp only [mul_ite, mul_one, mul_zero, add_left_inj]
  have h2 : ∑ x : Site4D N, ((if x μ = t then dirKernel q μ x else 0) -
      (if x μ = t + 1 then dirKernel q μ x else 0)) = 0 :=
    (Finset.sum_congr rfl fun x _ ↦ h1 x).trans key
  rw [Finset.sum_sub_distrib] at h2
  unfold layerMarginal
  linarith

/-- **`GNM2` (`layerMarginal_eq_zero_layer`).** The layer sums of the kernel along its own
    direction are all equal. -/
theorem layerMarginal_eq_zero_layer {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ : Fin 4) (t : ZMod (N μ)) : layerMarginal q μ t = layerMarginal q μ 0 := by
  have hnat : ∀ j : ℕ, layerMarginal q μ (j : ZMod (N μ)) = layerMarginal q μ 0 := by
    intro j
    induction j with
    | zero => rw [Nat.cast_zero]
    | succ j ih => rw [Nat.cast_succ, layerMarginal_add_one q hG μ, ih]
  have h := hnat t.val
  rwa [ZMod.natCast_zmod_val] at h

/-- **`GNM2` (`sum_dirKernel_mul_layer_fun`).** The kernel against a function of the layer is
    the common layer sum times the sum of the function over the circle. -/
theorem sum_dirKernel_mul_layer_fun {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ : Fin 4) (h : ZMod (N μ) → ℝ) :
    ∑ z : Site4D N, dirKernel q μ z * h (z μ) =
      layerMarginal q μ 0 * ∑ t : ZMod (N μ), h t := by
  have hpoint : ∀ z : Site4D N, dirKernel q μ z * h (z μ) =
      ∑ t : ZMod (N μ), (if z μ = t then dirKernel q μ z else 0) * h t := by
    intro z
    rw [Finset.sum_eq_single (z μ)]
    · rw [ite_eq_left rfl]
    · intro t _ ht
      rw [ite_eq_right (Ne.symm ht), zero_mul]
    · intro hz
      exact absurd (Finset.mem_univ (z μ)) hz
  rw [Finset.sum_congr rfl fun z _ ↦ hpoint z, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_mul]
  change layerMarginal q μ t * h t = _
  rw [layerMarginal_eq_zero_layer q hG μ t]

/-- **`GNM2` (`sum_dirKernel_eq_side_mul_layerMarginal`).** The total of the kernel is the
    side of the torus in its direction times the common layer sum. -/
theorem sum_dirKernel_eq_side_mul_layerMarginal {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ : Fin 4) :
    ∑ z : Site4D N, dirKernel q μ z = (N μ : ℝ) * layerMarginal q μ 0 := by
  have h := sum_dirKernel_mul_layer_fun q hG μ (fun _ ↦ (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h
  rw [h]
  ring

/-- **`GNM2` (`total_mul_circleSecondMoment_eq`).** The total of the kernel times the second
    moment of the centred coordinate on the circle is the side times the second moment of the
    kernel along its direction. -/
theorem total_mul_circleSecondMoment_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ : Fin 4) :
    (∑ z : Site4D N, dirKernel q μ z) * ∑ t : ZMod (N μ), centredCoord t ^ 2 =
      (N μ : ℝ) * ∑ z : Site4D N, dirKernel q μ z * centredCoord (z μ) ^ 2 := by
  rw [sum_dirKernel_eq_side_mul_layerMarginal q hG μ,
    sum_dirKernel_mul_layer_fun q hG μ (fun t ↦ centredCoord t ^ 2)]
  ring

/-! ## Section 3 (`GNM3`). The bound of the mass coefficient -/

/-- **`GNM3` (`abs_total_mul_circleSecondMoment_le`).** THE BOUND OF THE MASS COEFFICIENT: the
    total of a gauge-null kernel, times the second moment of the centred coordinate on the
    circle, is at most the side times the second moment of the absolute kernel along its
    direction. -/
theorem abs_total_mul_circleSecondMoment_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ : Fin 4) :
    |∑ z : Site4D N, dirKernel q μ z| * ∑ t : ZMod (N μ), centredCoord t ^ 2 ≤
      (N μ : ℝ) * ∑ z : Site4D N, |dirKernel q μ z| * centredCoord (z μ) ^ 2 := by
  have h7 := total_mul_circleSecondMoment_eq q hG μ
  have hS : 0 ≤ ∑ t : ZMod (N μ), centredCoord t ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ sq_nonneg _
  have hN : (0 : ℝ) ≤ (N μ : ℝ) := Nat.cast_nonneg _
  have habs : |∑ z : Site4D N, dirKernel q μ z * centredCoord (z μ) ^ 2| ≤
      ∑ z : Site4D N, |dirKernel q μ z| * centredCoord (z μ) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg (centredCoord (z μ)))]
  calc |∑ z : Site4D N, dirKernel q μ z| * ∑ t : ZMod (N μ), centredCoord t ^ 2
      = |(∑ z : Site4D N, dirKernel q μ z) * ∑ t : ZMod (N μ), centredCoord t ^ 2| := by
        rw [abs_mul, abs_of_nonneg hS]
    _ = (N μ : ℝ) * |∑ z : Site4D N, dirKernel q μ z * centredCoord (z μ) ^ 2| := by
        rw [h7, abs_mul, abs_of_nonneg hN]
    _ ≤ (N μ : ℝ) * ∑ z : Site4D N, |dirKernel q μ z| * centredCoord (z μ) ^ 2 :=
        mul_le_mul_of_nonneg_left habs hN

/-! ## Section 4 (`GNM4`). The constant profile and the Lipschitz profiles -/

/-- **`GNM4` (`dirForm_const_one`).** On the constant profile the form is the total of the
    kernel times the number of the sites. -/
theorem dirForm_const_one {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (q : Link4D N → Link4D N → ℝ)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (μ : Fin 4) :
    dirForm q μ (fun _ ↦ (1 : ℝ)) =
      (∑ z : Site4D N, dirKernel q μ z) * (Fintype.card (Site4D N) : ℝ) := by
  rw [dirForm_eq_total_mul_sq_sub_half_increments q hT μ (fun _ ↦ (1 : ℝ))]
  simp

/-- **`GNM4` (`abs_dirForm_const_one_mul_circleSecondMoment_le`).** THE CONSTANT PROFILE: for
    a kernel that is invariant under the translations and gauge-null, the form on the
    constant profile, times the second moment of the centred coordinate on the circle, is at
    most the number of the sites times the side times the second moment of the absolute
    kernel along its direction. -/
theorem abs_dirForm_const_one_mul_circleSecondMoment_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ : Fin 4) :
    |dirForm q μ (fun _ ↦ (1 : ℝ))| * ∑ t : ZMod (N μ), centredCoord t ^ 2 ≤
      (Fintype.card (Site4D N) : ℝ) *
        ((N μ : ℝ) * ∑ z : Site4D N, |dirKernel q μ z| * centredCoord (z μ) ^ 2) := by
  have hc : (0 : ℝ) ≤ (Fintype.card (Site4D N) : ℝ) := Nat.cast_nonneg _
  have h3 := abs_total_mul_circleSecondMoment_le q hG μ
  rw [dirForm_const_one q hT μ, abs_mul, abs_of_nonneg hc]
  calc |∑ z : Site4D N, dirKernel q μ z| * (Fintype.card (Site4D N) : ℝ) *
        ∑ t : ZMod (N μ), centredCoord t ^ 2
      = (Fintype.card (Site4D N) : ℝ) *
          (|∑ z : Site4D N, dirKernel q μ z| * ∑ t : ZMod (N μ), centredCoord t ^ 2) := by
        ring
    _ ≤ (Fintype.card (Site4D N) : ℝ) *
          ((N μ : ℝ) * ∑ z : Site4D N, |dirKernel q μ z| * centredCoord (z μ) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 hc

/-- **`GNM4` (`abs_dirForm_le_of_lipschitz`).** A LIPSCHITZ PROFILE: for a kernel that is
    invariant under the translations and a profile with `|u(x + z) − u(x)| ≤ Λ ‖z‖₁` in the
    centred norm, the form is at most the absolute total of the kernel times the squared norm
    of the profile plus `½ Λ² #sites` times the second moment of the absolute kernel. -/
theorem abs_dirForm_le_of_lipschitz {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (μ : Fin 4) (u : Site4D N → ℝ) {Λ : ℝ}
    (hu : ∀ x z : Site4D N, |u (x + z) - u x| ≤ Λ * centredNorm z) :
    |dirForm q μ u| ≤ |∑ z : Site4D N, dirKernel q μ z| * ∑ x : Site4D N, u x ^ 2 +
      1 / 2 * (Λ ^ 2 * (Fintype.card (Site4D N) : ℝ) *
        ∑ z : Site4D N, |dirKernel q μ z| * centredNorm z ^ 2) := by
  have hS : 0 ≤ ∑ x : Site4D N, u x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have hD : ∀ z : Site4D N, ∑ x : Site4D N, (u (x + z) - u x) ^ 2 ≤
      (Fintype.card (Site4D N) : ℝ) * (Λ * centredNorm z) ^ 2 := by
    intro z
    have hterm : ∀ x ∈ (Finset.univ : Finset (Site4D N)),
        (u (x + z) - u x) ^ 2 ≤ (Λ * centredNorm z) ^ 2 := by
      intro x _
      rw [← sq_abs (u (x + z) - u x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu x z) 2
    have hle := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    exact hle
  have hD0 : ∀ z : Site4D N, 0 ≤ ∑ x : Site4D N, (u (x + z) - u x) ^ 2 :=
    fun z ↦ Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have hsecond : |∑ z : Site4D N, dirKernel q μ z * ∑ x : Site4D N, (u (x + z) - u x) ^ 2| ≤
      Λ ^ 2 * (Fintype.card (Site4D N) : ℝ) *
        ∑ z : Site4D N, |dirKernel q μ z| * centredNorm z ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (hD0 z)]
    calc |dirKernel q μ z| * ∑ x : Site4D N, (u (x + z) - u x) ^ 2
        ≤ |dirKernel q μ z| * ((Fintype.card (Site4D N) : ℝ) * (Λ * centredNorm z) ^ 2) :=
          mul_le_mul_of_nonneg_left (hD z) (abs_nonneg _)
      _ = Λ ^ 2 * (Fintype.card (Site4D N) : ℝ) * (|dirKernel q μ z| * centredNorm z ^ 2) := by
          ring
  rw [dirForm_eq_total_mul_sq_sub_half_increments q hT μ u]
  have h1 : |(∑ z : Site4D N, dirKernel q μ z) * ∑ x : Site4D N, u x ^ 2| =
      |∑ z : Site4D N, dirKernel q μ z| * ∑ x : Site4D N, u x ^ 2 := by
    rw [abs_mul, abs_of_nonneg hS]
  have h2 : |1 / 2 * ∑ z : Site4D N, dirKernel q μ z *
        ∑ x : Site4D N, (u (x + z) - u x) ^ 2| ≤
      1 / 2 * (Λ ^ 2 * (Fintype.card (Site4D N) : ℝ) *
        ∑ z : Site4D N, |dirKernel q μ z| * centredNorm z ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left hsecond (by norm_num)
  calc |(∑ z : Site4D N, dirKernel q μ z) * ∑ x : Site4D N, u x ^ 2 -
        1 / 2 * ∑ z : Site4D N, dirKernel q μ z * ∑ x : Site4D N, (u (x + z) - u x) ^ 2|
      ≤ |(∑ z : Site4D N, dirKernel q μ z) * ∑ x : Site4D N, u x ^ 2| +
          |1 / 2 * ∑ z : Site4D N, dirKernel q μ z *
            ∑ x : Site4D N, (u (x + z) - u x) ^ 2| := abs_sub _ _
    _ ≤ |∑ z : Site4D N, dirKernel q μ z| * ∑ x : Site4D N, u x ^ 2 +
          1 / 2 * (Λ ^ 2 * (Fintype.card (Site4D N) : ℝ) *
            ∑ z : Site4D N, |dirKernel q μ z| * centredNorm z ^ 2) := by
        rw [h1]
        exact add_le_add (le_refl _) h2

/-! ## Section 5 (`GNM5`). The other side: the mass kernel is not gauge-null -/

/-- **`GNM5` (`massKernel`).** The kernel of the squared norm of a link field: one on the
    pairs of equal links, zero on the others. -/
def massKernel {N : Fin 4 → ℕ} : Link4D N → Link4D N → ℝ :=
  fun e e' ↦ if e = e' then 1 else 0

/-- **`GNM5` (`massKernel_translation`).** The mass kernel is invariant under the
    translations. -/
theorem massKernel_translation {N : Fin 4 → ℕ} (z x y : Site4D N) (μ ν : Fin 4) :
    massKernel (N := N) (x + z, μ) (y + z, ν) = massKernel (x, μ) (y, ν) := by
  unfold massKernel
  have hiff : ((x + z, μ) : Link4D N) = (y + z, ν) ↔ ((x, μ) : Link4D N) = (y, ν) := by
    rw [Prod.mk.injEq, Prod.mk.injEq, add_left_inj]
  simp only [hiff]

/-- **`GNM5` (`dirForm_massKernel_const_one`).** The form of the mass kernel on the constant
    profile is the number of the sites: a mass term. -/
theorem dirForm_massKernel_const_one {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ : Fin 4) :
    dirForm (massKernel (N := N)) μ (fun _ ↦ (1 : ℝ)) = (Fintype.card (Site4D N) : ℝ) := by
  unfold dirForm massKernel
  have hrow : ∀ x : Site4D N, ∑ y : Site4D N,
      (if ((x, μ) : Link4D N) = (y, μ) then (1 : ℝ) else 0) * 1 * 1 = 1 := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      have hne : ¬ ((x, μ) : Link4D N) = (y, μ) := fun h ↦ hy (Prod.mk.inj h).1.symm
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ x) h
  rw [Finset.sum_congr rfl fun x _ ↦ hrow x]
  simp

/-- **`GNM5` (`not_gaugeNull_massKernel`).** THE OTHER SIDE: on a torus whose side in the
    direction `μ` is at least two, the mass kernel is not gauge-null. -/
theorem not_gaugeNull_massKernel {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ : Fin 4)
    (hN : 2 ≤ N μ) :
    ¬ ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, massKernel e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0 := by
  intro hG
  have h := hG (fun x ↦ if x μ = 0 then (1 : ℝ) else 0) ((0 : Site4D N), μ)
  rw [Finset.sum_eq_single ((0 : Site4D N), μ)] at h
  · have hsh : shiftSite4D (0 : Site4D N) μ μ = 1 := by
      unfold shiftSite4D
      rw [Function.update_self]
      simp
    have h10 : (1 : ZMod (N μ)) ≠ 0 := by
      have : Fact (1 < N μ) := ⟨by omega⟩
      exact one_ne_zero
    simp only [massKernel, ite_true, one_mul] at h
    rw [hsh, ite_eq_right h10] at h
    simp at h
  · intro e _ he
    simp [massKernel, Ne.symm he]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

end

end Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
