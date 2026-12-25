/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TurnsOfAFunctionOfLabelledPlacesOfThePlaneWithTwoMirrors4D

/-!
# Positive sums of a kernel summed along paths against a weight
(`Aperanton.PositiveSumsOfAKernelSummedAlongPathsAgainstAWeight4D`)

A mirror gives the positivity of the sums over pairs of POINTS. A function of two points with a
power of the distance at short distances is tamed by summing it over a direction against a
weight, and the positivity has to pass to the sums over pairs of points that are summed along
lines. Here that passage is proved for any kernel, any paths and any continuous weight of compact
support, with no sum of Riemann: the kernel is the inner product of vectors of a Hilbert space,
and the integral of the vectors along a path is a vector.

## What it proves

1. **The vectors of a kernel** (`gramVec`, `inner_gramVec`). A symmetric kernel `K` on any type
   with sums over pairs that are not negative (`PosKernel K`) is the inner product of vectors of a
   real Hilbert space: `inner ℝ (gramVec hK x) (gramVec hK y) = K x y`.
2. **The vector of a path** (`pathVec`, `inner_pathVec`). For a path `γ : ℝ → X` along which
   the kernel is continuous and a continuous weight `h` of compact support, the integral of
   `h y • gramVec hK (γ y)` is a vector, and the inner product of the vectors of two paths is
   the double integral of `h y * h y' * K (γ y) (γ' y')`.
3. **The positivity along paths** (`pos_along_paths`). For finitely many paths `γ i`, along each of
   which the kernel is continuous, and real `c i`: the sum over `i, j` of `c i * c j` times the
   double integral of `h y * h y' * K (γ i y) (γ j y')` is not negative.

## From which hypotheses

`PosKernel K`: the symmetry and the positivity of the finite sums. The continuity asked is the
continuity of `(y, y') ↦ K (γ y) (γ y')` for each path alone; no topology on the type of the
points and no continuity of the kernel between two different paths is asked. The weight is
continuous with compact support.

## The constants at the values the hypotheses force

No constant enters.

## The controls

For the kernel `K x y = f x * f y` the vector of a point is a multiple of one vector and the sum
of point 3 is the square of the sum of `c i` times the integral of `h y * f (γ i y)`. With one
path and `c = 1` point 3 is the positivity of the double integral of a continuous function of
positive type against `h y * h y'`.

## The field it works towards

The midpoint clause of the second premise at two points (the second conjunct of
`CoverAnnulusOrdersLayer2AHyp`, root 2371): the two-point function of a limit, summed along a
line of the other directions against a weight, is positive in the mirror of the time and in the
mirror of two exchanged directions when the function itself is; the sum has a rise of one power
less, which `round_of_two_mirrors` of root 2485 needs.

## The row

Root 2515 builds the datum of a kernel with a motion in the time and a point of the value one
(`Motion.datum`, `Motion.vec`); its form `kform` and the lemmas `kform_single`, `kform_apply`,
`form_ext` are read here. Here no motion and no point of the value one is asked: the datum has
one more coordinate for a vector of the length one and the shift that leaves every vector as it
is. The integral of the vectors along a path and the positivity of point 3 stand nowhere in the
library (searches of its statements, 2026-12-24: no conclusion holds an integral of multiples
of embedded vectors; no conclusion is `0 ≤` a double sum of integrals; the two statements with
`smear` in the name and a conclusion `0 ≤` are on the smeared fields of a lattice and of a
Wightman theory).

## The names it supplies

`PosKernel`, `PosKernel.kform_nonneg`, `gForm`, `gForm_apply`, `gramDatum`, `gramVec`,
`inner_gramVec`, `continuous_gramVec_comp`, `pathVec`, `integrable_path`,
`inner_integral_right`, `inner_pathVec`, `pos_along_paths`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.KernelAlongPaths4D

open Aperanton
open Aperanton.PlaneFamily4D (kform kform_single kform_apply form_ext)
open Aperanton.OSRealTime (tendsto_zero_of_sq_tendsto_zero)

noncomputable section

/-! ## The vectors of a kernel -/

section Gram

variable {X : Type*}

/-- **A KERNEL WITH POSITIVE SUMS OVER THE PAIRS**: symmetric, and the sum of
`c i * c j * K (p i) (p j)` over the pairs of finitely many points is not negative. -/
structure PosKernel (K : X → X → ℝ) : Prop where
  /-- symmetric -/
  symm : ∀ x y, K x y = K y x
  /-- the sums over the pairs are not negative -/
  pos : ∀ (n : ℕ) (p : Fin n → X) (c : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * K (p i) (p j)

theorem PosKernel.kform_nonneg {K : X → X → ℝ} (hK : PosKernel K) (u : X →₀ ℝ) :
    0 ≤ kform K u u := by
  rw [kform_apply]
  let e := u.support.equivFin
  have hpos := hK.pos u.support.card (fun p ↦ (e.symm p).1) (fun p ↦ u (e.symm p).1)
  have hin : ∀ a : X,
      ∑ q : Fin u.support.card, u a * u (e.symm q).1 * K a (e.symm q).1 =
        ∑ b ∈ u.support, u a * u b * K a b := by
    intro a
    rw [← Finset.sum_coe_sort u.support (fun b ↦ u a * u b * K a b)]
    exact Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)
  have hre : ∑ p : Fin u.support.card, ∑ q : Fin u.support.card,
      u (e.symm p).1 * u (e.symm q).1 * K (e.symm p).1 (e.symm q).1 =
        ∑ a ∈ u.support, ∑ b ∈ u.support, u a * u b * K a b := by
    rw [← Finset.sum_coe_sort u.support
      (fun a ↦ ∑ b ∈ u.support, u a * u b * K a b)]
    refine Fintype.sum_equiv e.symm _ _ (fun p ↦ ?_)
    exact hin (e.symm p).1
  rw [← hre]
  exact hpos

/-- The form of the kernel, with one more coordinate for a vector of the length one. -/
def gForm (K : X → X → ℝ) : (ℝ × (X →₀ ℝ)) →ₗ[ℝ] (ℝ × (X →₀ ℝ)) →ₗ[ℝ] ℝ :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.fst ℝ ℝ (X →₀ ℝ)) (LinearMap.fst ℝ ℝ (X →₀ ℝ)) +
    (kform K).compl₁₂ (LinearMap.snd ℝ ℝ (X →₀ ℝ)) (LinearMap.snd ℝ ℝ (X →₀ ℝ))

theorem gForm_apply (K : X → X → ℝ) (x y : ℝ × (X →₀ ℝ)) :
    gForm K x y = x.1 * y.1 + kform K x.2 y.2 := rfl

/-- **THE DATUM OF A KERNEL WITH POSITIVE SUMS OVER THE PAIRS**: the form, and the shift that
leaves every vector as it is. -/
def gramDatum {K : X → X → ℝ} (hK : PosKernel K) : OSData (ℝ × (X →₀ ℝ)) where
  S := gForm K
  S_symm := fun x y ↦ by
    have e : kform K = (kform K).flip := form_ext fun a b ↦ by
      rw [LinearMap.flip_apply, kform_single, kform_single, hK.symm a b]
    have e2 : kform K x.2 y.2 = kform K y.2 x.2 :=
      LinearMap.congr_fun (LinearMap.congr_fun e x.2) y.2
    rw [gForm_apply, gForm_apply, e2, mul_comm x.1 y.1]
  S_nonneg := fun x ↦ by
    rw [gForm_apply]
    exact add_nonneg (mul_self_nonneg _) (hK.kform_nonneg x.2)
  u0 := (1, 0)
  S_u0 := by simp [gForm_apply]
  shift := fun _ ↦ LinearMap.id
  shift_zero := fun _ ↦ rfl
  shift_add := fun _ _ _ ↦ rfl
  shift_u0 := fun _ ↦ rfl
  shift_symm := fun _ _ _ ↦ rfl
  shift_bdd := fun x ↦ ⟨gForm K x x, by
    rw [gForm_apply]
    exact add_nonneg (mul_self_nonneg _) (hK.kform_nonneg x.2), fun _ ↦ le_rfl⟩

/-- The vector of a point. -/
def gramVec {K : X → X → ℝ} (hK : PosKernel K) (x : X) : OSHilbert (gramDatum hK) :=
  osEmbed (gramDatum hK) (0, Finsupp.single x 1)

/-- **THE KERNEL IS THE INNER PRODUCT OF THE VECTORS OF ITS POINTS.** -/
theorem inner_gramVec {K : X → X → ℝ} (hK : PosKernel K) (x y : X) :
    inner ℝ (gramVec hK x) (gramVec hK y) = K x y := by
  unfold gramVec
  rw [osEmbed_inner]
  change gForm K ((0 : ℝ), Finsupp.single x (1 : ℝ)) (0, Finsupp.single y 1) = K x y
  rw [gForm_apply]
  change (0 : ℝ) * 0 + kform K (Finsupp.single x 1) (Finsupp.single y 1) = K x y
  rw [kform_single, zero_mul, zero_add, one_mul, one_mul]

end Gram

/-! ## The vector of a path, and the positivity along paths -/

section Smear

variable {X : Type*} {K : X → X → ℝ}

/-- The vectors of the points of a path are continuous when the kernel is continuous along the
path. -/
theorem continuous_gramVec_comp (hK : PosKernel K) {γ : ℝ → X}
    (hγ : Continuous fun z : ℝ × ℝ ↦ K (γ z.1) (γ z.2)) :
    Continuous fun y : ℝ ↦ gramVec hK (γ y) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  change Tendsto (fun y : ℝ ↦ gramVec hK (γ y)) (𝓝 y₀) (𝓝 (gramVec hK (γ y₀)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) ?_
  have e : ∀ y : ℝ, ‖gramVec hK (γ y) - gramVec hK (γ y₀)‖ ^ 2 =
      K (γ y) (γ y) - 2 * K (γ y) (γ y₀) + K (γ y₀) (γ y₀) := fun y ↦ by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_gramVec, inner_gramVec, inner_gramVec]
  have h1 : Tendsto (fun y : ℝ ↦ K (γ y) (γ y)) (𝓝 y₀) (𝓝 (K (γ y₀) (γ y₀))) :=
    (hγ.comp (continuous_id.prodMk continuous_id)).tendsto y₀
  have h2 : Tendsto (fun y : ℝ ↦ K (γ y) (γ y₀)) (𝓝 y₀) (𝓝 (K (γ y₀) (γ y₀))) :=
    (hγ.comp (continuous_id.prodMk continuous_const)).tendsto y₀
  have h3 : Tendsto
      (fun y : ℝ ↦ K (γ y) (γ y) - 2 * K (γ y) (γ y₀) + K (γ y₀) (γ y₀)) (𝓝 y₀)
      (𝓝 (K (γ y₀) (γ y₀) - 2 * K (γ y₀) (γ y₀) + K (γ y₀) (γ y₀))) :=
    (h1.sub (h2.const_mul 2)).add tendsto_const_nhds
  have e0 : K (γ y₀) (γ y₀) - 2 * K (γ y₀) (γ y₀) + K (γ y₀) (γ y₀) = 0 := by ring
  rw [e0] at h3
  exact h3.congr fun y ↦ (e y).symm

/-- The vector of a path, summed against a weight. -/
def pathVec (hK : PosKernel K) (h : ℝ → ℝ) (γ : ℝ → X) : OSHilbert (gramDatum hK) :=
  ∫ y : ℝ, h y • gramVec hK (γ y)

theorem integrable_path (hK : PosKernel K) {h : ℝ → ℝ} (hh : Continuous h)
    (hc : HasCompactSupport h) {γ : ℝ → X}
    (hγ : Continuous fun z : ℝ × ℝ ↦ K (γ z.1) (γ z.2)) :
    Integrable fun y : ℝ ↦ h y • gramVec hK (γ y) := by
  have hs : HasCompactSupport fun y : ℝ ↦ h y • gramVec hK (γ y) :=
    hc.smul_right (f' := fun y : ℝ ↦ gramVec hK (γ y))
  exact (hh.smul (continuous_gramVec_comp hK hγ)).integrable_of_hasCompactSupport hs

/-- The inner product with an integral is the integral of the inner products. -/
theorem inner_integral_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (c : H) {F : ℝ → H} (hF : Integrable F) :
    inner ℝ c (∫ y, F y) = ∫ y, inner ℝ c (F y) := by
  have h := (innerSL ℝ c).integral_comp_comm hF
  simp only [innerSL_apply_apply] at h
  exact h.symm

/-- **THE INNER PRODUCT OF THE VECTORS OF TWO PATHS** is the double integral of the kernel along
the two paths against the weight. -/
theorem inner_pathVec (hK : PosKernel K) {h : ℝ → ℝ} (hh : Continuous h)
    (hc : HasCompactSupport h) {γ γ' : ℝ → X}
    (hγ : Continuous fun z : ℝ × ℝ ↦ K (γ z.1) (γ z.2))
    (hγ' : Continuous fun z : ℝ × ℝ ↦ K (γ' z.1) (γ' z.2)) :
    inner ℝ (pathVec hK h γ) (pathVec hK h γ') =
      ∫ y, ∫ y', h y * h y' * K (γ y) (γ' y') := by
  have hf := integrable_path hK hh hc hγ
  have hf' := integrable_path hK hh hc hγ'
  unfold pathVec
  rw [real_inner_comm, inner_integral_right _ hf]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change inner ℝ (∫ y', h y' • gramVec hK (γ' y')) (h y • gramVec hK (γ y)) =
    ∫ y', h y * h y' * K (γ y) (γ' y')
  rw [real_inner_comm, inner_integral_right _ hf']
  refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
  change inner ℝ (h y • gramVec hK (γ y)) (h y' • gramVec hK (γ' y')) =
    h y * h y' * K (γ y) (γ' y')
  rw [real_inner_smul_left, real_inner_smul_right, inner_gramVec]
  ring

/-- **THE POSITIVITY ALONG PATHS.** For a kernel with positive sums over the pairs, finitely many
paths along each of which the kernel is continuous, a continuous weight of compact support and
real coefficients: the sum over the pairs of the double integrals is not negative. -/
theorem pos_along_paths (hK : PosKernel K) {h : ℝ → ℝ} (hh : Continuous h)
    (hc : HasCompactSupport h) {n : ℕ} (γ : Fin n → ℝ → X)
    (hγ : ∀ i, Continuous fun z : ℝ × ℝ ↦ K (γ i z.1) (γ i z.2)) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * ∫ y, ∫ y', h y * h y' * K (γ i y) (γ j y') := by
  have e : ∑ i, ∑ j, c i * c j * (∫ y, ∫ y', h y * h y' * K (γ i y) (γ j y')) =
      inner ℝ (∑ i, c i • pathVec hK h (γ i)) (∑ j, c j • pathVec hK h (γ j)) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right,
      inner_pathVec hK hh hc (hγ i) (hγ j)]
    ring
  rw [e]
  exact real_inner_self_nonneg

end Smear

end

end Aperanton.KernelAlongPaths4D
