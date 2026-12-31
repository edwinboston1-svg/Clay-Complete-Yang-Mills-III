/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LatticeStressSliceAndWard4D

/-!
# The lattice stress field with the sign of its diagonal components changed

Namespace `Aperanton.LatticeStressFieldDiagonalSignChanged4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The lattice stress field `plaqStressTensorField` and its laws (root 383); the sum of its
component `0 0` over the torus, the response of the anisotropic partition function and the
symmetric lattice differences (root 438). It imports root 438 alone, so that the target
(root 391) and the channel observable of a tower (root 473) can import it; since 2026-12-26
both do.

## Why the sign

`plaqStressTensorField` is built by two formulas: on the diagonal from the plane averages of
the plaquette character, off the diagonal from the bilinear `curvBilinear` of two oriented
corner plaquettes. To the second order in a smooth field with plaquettes `exp(i a² F)`, with
`Θ_{μν} = Σ_α F^a_{μα} F^a_{να} - (1/4) δ_{μν} Σ F^a F^a` and `s 1 = d`, the off-diagonal
components are `+ (a⁴ / 4d) Θ_{μν}` and the diagonal components are `- (a⁴ / 4d) Θ_{μμ}`: a
plaquette character falls when the field of its plane grows. This is a count on the
definitions and a reading by a program that transcribes them
(`hand_20261210b/proofplan_1219/hb/tower_1224/CLAUSES.md` section 24 and
`stress_sign_check.cjs` beside it); on the constant fields of one colour of SU(2) it is a
statement of the kernel (root 2579). Under a turn by 45
degrees in a plane the sixteen components as defined leave the law of a tensor at the second
order; with the sign of the four diagonal components changed they keep it.

## What it holds

1. `stressDiagSign μ ν`, the number `-1` at `μ = ν` and `1` otherwise: symmetric, of square
   1, of absolute value 1, unchanged by a permutation of the axes.
2. `plaqStressTensorFieldCov s μ ν x U = stressDiagSign μ ν * plaqStressTensorField s μ ν x U`:
   minus the field on the diagonal (`plaqStressTensorFieldCov_diag`), the field off it
   (`plaqStressTensorFieldCov_of_ne`); on the diagonal a quarter of the sum of all plane
   averages less the sum of those through `μ` (`plaqStressTensorFieldCov_self_eq`).
3. The laws of the field carried over: zero on the flat configuration, continuity, the shift,
   the gauge transformations, locality at radius 1, symmetry in its two indices, zero trace,
   the action of the signed permutations with the same two axis signs, zero expectation, zero
   expectation against the cell field at one site.
4. `plaqStressTensorFieldCov_mul_self`: a product of two values of ONE component is the same
   for the two fields. A statement that reads one component at a time is one statement for
   both.
5. `sum_torus_plaqStressCov00`: the sum of the component `0 0` over the torus is the
   characters of the three planes without the axis 0 less those of the three planes through
   it, over `2 s 1`; `hasDerivAt_log_anisoWilsonPartition4D_stressCov00`: the response of the
   logarithm of the anisotropic partition function is MINUS `2 s 1` times the expectation of
   that sum.
6. `latSymDiffStressCov`, `latSymDivStressCov`: the symmetric lattice differences of the
   field with the sign changed and their sum over the second index; the sum is that of the
   field as defined less twice its diagonal term (`latSymDivStressCov_eq`), and its sum over
   the torus is zero.

## What it does not hold

No statement on a limit of the lattice spacing.

## The rows typed on it

Since 2026-12-26 the target (root 391) pins its stress channel at `plaqStressTensorFieldCov`
with two positive multipliers, and the channel observable of a tower (root 473) does the same;
until that day both named `plaqStressTensorField`. The second order of the two rows on constant
fields of one colour of SU(2) is root 2580: the row on `plaqStressTensorField` turns as a tensor
for no two positive multipliers, the row on `plaqStressTensorFieldCov` with one multiplier does.

## The field it works towards

`hPin_stress2pp` of the target (root 391) and the stress row of the channel observable of a
tower (root 473): the lattice field whose sixteen components carry one sign against one
symmetric tensor to the second order, by the count above.
-/

set_option autoImplicit false

namespace Aperanton.LatticeStressFieldDiagonalSignChanged4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGroup4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.LatticeStressSliceAndWard4D
open SignedPerm4

noncomputable section

/-! ## 1. The sign of a pair of directions -/

/-- The number `-1` on the diagonal and `1` off it. -/
def stressDiagSign (μ ν : Fin 4) : ℝ := if μ = ν then -1 else 1

@[simp] lemma stressDiagSign_self (μ : Fin 4) : stressDiagSign μ μ = -1 := by
  simp [stressDiagSign]

lemma stressDiagSign_of_ne {μ ν : Fin 4} (h : μ ≠ ν) : stressDiagSign μ ν = 1 := by
  simp [stressDiagSign, h]

lemma stressDiagSign_symm (μ ν : Fin 4) : stressDiagSign μ ν = stressDiagSign ν μ := by
  by_cases h : μ = ν
  · subst h
    rfl
  · rw [stressDiagSign_of_ne h, stressDiagSign_of_ne (Ne.symm h)]

lemma stressDiagSign_mul_self (μ ν : Fin 4) : stressDiagSign μ ν * stressDiagSign μ ν = 1 := by
  by_cases h : μ = ν
  · subst h
    rw [stressDiagSign_self]
    norm_num
  · rw [stressDiagSign_of_ne h]
    norm_num

lemma abs_stressDiagSign (μ ν : Fin 4) : |stressDiagSign μ ν| = 1 := by
  by_cases h : μ = ν
  · subst h
    rw [stressDiagSign_self]
    norm_num
  · rw [stressDiagSign_of_ne h]
    norm_num

/-- The sign is unchanged by a permutation of the axes. -/
lemma stressDiagSign_perm (σ : Equiv.Perm (Fin 4)) (μ ν : Fin 4) :
    stressDiagSign (σ μ) (σ ν) = stressDiagSign μ ν := by
  by_cases h : μ = ν
  · subst h
    rw [stressDiagSign_self, stressDiagSign_self]
  · rw [stressDiagSign_of_ne h, stressDiagSign_of_ne fun h' ↦ h (σ.injective h')]

/-! ## 2. The field with the sign of its diagonal components changed -/

section Algebra

variable {G : Type*} [Group G]

/-- **THE LATTICE STRESS FIELD WITH THE SIGN OF ITS FOUR DIAGONAL COMPONENTS CHANGED.** Off the
diagonal it is `plaqStressTensorField`; on the diagonal it is minus `plaqStressTensorField`. -/
def plaqStressTensorFieldCov (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  stressDiagSign μ ν * plaqStressTensorField s μ ν x U

lemma plaqStressTensorFieldCov_diag (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D N) (U : Link4D N → G) :
    plaqStressTensorFieldCov s μ μ x U = -plaqStressTensorField s μ μ x U := by
  unfold plaqStressTensorFieldCov
  rw [stressDiagSign_self, neg_one_mul]

lemma plaqStressTensorFieldCov_of_ne (s : G → ℝ) {N : Fin 4 → ℕ} {μ ν : Fin 4} (h : μ ≠ ν)
    (x : Site4D N) (U : Link4D N → G) :
    plaqStressTensorFieldCov s μ ν x U = plaqStressTensorField s μ ν x U := by
  unfold plaqStressTensorFieldCov
  rw [stressDiagSign_of_ne h, one_mul]

/-- The diagonal components of the field as defined: the plane averages through `μ` less a
quarter of all plane averages. -/
lemma plaqStressTensorField_self_eq (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D N) (U : Link4D N → G) :
    plaqStressTensorField s μ μ x U =
      (∑ α : Fin 4, cubePlanePlaqAvg s x U μ α) -
        (1 / 4 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, cubePlanePlaqAvg s x U α β := by
  unfold plaqStressTensorField
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- The diagonal components of the field with the sign changed: a quarter of all plane
averages less the plane averages through `μ`. -/
lemma plaqStressTensorFieldCov_self_eq (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D N) (U : Link4D N → G) :
    plaqStressTensorFieldCov s μ μ x U =
      (1 / 4 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, cubePlanePlaqAvg s x U α β) -
        ∑ α : Fin 4, cubePlanePlaqAvg s x U μ α := by
  rw [plaqStressTensorFieldCov_diag, plaqStressTensorField_self_eq]
  ring

lemma abs_plaqStressTensorFieldCov (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G) :
    |plaqStressTensorFieldCov s μ ν x U| = |plaqStressTensorField s μ ν x U| := by
  unfold plaqStressTensorFieldCov
  rw [abs_mul, abs_stressDiagSign, one_mul]

/-- **A PRODUCT OF TWO VALUES OF ONE COMPONENT IS THE SAME FOR THE TWO FIELDS.** -/
lemma plaqStressTensorFieldCov_mul_self (s : G → ℝ) {N N' : Fin 4 → ℕ}
    (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G) (y : Site4D N') (V : Link4D N' → G) :
    plaqStressTensorFieldCov s μ ν x U * plaqStressTensorFieldCov s μ ν y V =
      plaqStressTensorField s μ ν x U * plaqStressTensorField s μ ν y V := by
  unfold plaqStressTensorFieldCov
  have h := stressDiagSign_mul_self μ ν
  linear_combination
    (plaqStressTensorField s μ ν x U * plaqStressTensorField s μ ν y V) * h

/-- The symmetric lattice difference of the component `(μ, ν)` of the field with the sign
changed, in the direction `ν`. -/
def latSymDiffStressCov (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  (1 / 2 : ℝ) *
    (plaqStressTensorFieldCov s μ ν (shiftSite4D x ν) U -
      plaqStressTensorFieldCov s μ ν (shiftSite4DBack x ν) U)

lemma latSymDiffStressCov_eq (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G) :
    latSymDiffStressCov s μ ν x U = stressDiagSign μ ν * latSymDiffStress s μ ν x U := by
  unfold latSymDiffStressCov latSymDiffStress plaqStressTensorFieldCov
  ring

/-- The sum over the second index of the symmetric lattice differences of the field with the
sign changed. -/
def latSymDivStressCov (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  ∑ ν : Fin 4, latSymDiffStressCov s μ ν x U

/-- The sum of the differences of the field with the sign changed is the sum of the
differences of the field as defined less twice its diagonal term. -/
lemma latSymDivStressCov_eq (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D N) (U : Link4D N → G) :
    latSymDivStressCov s μ x U =
      latSymDivStress s μ x U - 2 * latSymDiffStress s μ μ x U := by
  unfold latSymDivStressCov latSymDivStress
  have h : ∀ ν : Fin 4, latSymDiffStressCov s μ ν x U =
      latSymDiffStress s μ ν x U -
        (if μ = ν then 2 * latSymDiffStress s μ ν x U else 0) := by
    intro ν
    rw [latSymDiffStressCov_eq]
    unfold stressDiagSign
    split_ifs <;> ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp

theorem sum_latSymDivStressCov_eq_zero (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (μ : Fin 4) (U : Link4D N → G) :
    ∑ x : Site4D N, latSymDivStressCov s μ x U = 0 := by
  simp_rw [latSymDivStressCov_eq]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_latSymDivStress_eq_zero,
    sum_latSymDiffStress_eq_zero]
  ring

end Algebra

/-! ## 3. The laws of the field carried over -/

section Laws

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

@[simp] theorem plaqStressTensorFieldCov_flat (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ ν : Fin 4) (x : Site4D N) :
    plaqStressTensorFieldCov s μ ν x (fun _ : Link4D N ↦ (1 : G)) = 0 := by
  unfold plaqStressTensorFieldCov
  rw [plaqStressTensorField_flat, mul_zero]

theorem continuous_plaqStressTensorFieldCov {s : G → ℝ} (hs : Continuous s)
    {N : Fin 4 → ℕ} (μ ν : Fin 4) (x : Site4D N) :
    Continuous (fun U : Link4D N → G ↦ plaqStressTensorFieldCov s μ ν x U) := by
  unfold plaqStressTensorFieldCov
  exact continuous_const.mul (continuous_plaqStressTensorField hs μ ν x)

theorem plaqStressTensorFieldCov_shift (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ ν : Fin 4) (x v : Site4D N) (U : Link4D N → G) :
    plaqStressTensorFieldCov s μ ν (x + v) (shiftConfig v U) =
      plaqStressTensorFieldCov s μ ν x U := by
  unfold plaqStressTensorFieldCov
  rw [plaqStressTensorField_shift s μ ν x v U]

theorem plaqStressTensorFieldCov_gaugeTransform (s : G → ℝ)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    {N : Fin 4 → ℕ} (μ ν : Fin 4) (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) :
    plaqStressTensorFieldCov s μ ν x (gaugeTransform4D g U) =
      plaqStressTensorFieldCov s μ ν x U := by
  unfold plaqStressTensorFieldCov
  rw [plaqStressTensorField_gaugeTransform s hs_conj μ ν x g U]

theorem plaqStressTensorFieldCov_gauge_inv {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {N : Fin 4 → ℕ} (μ ν : Fin 4) (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) :
    plaqStressTensorFieldCov C.wilsonPlaq μ ν x
        (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
      plaqStressTensorFieldCov C.wilsonPlaq μ ν x U := by
  unfold plaqStressTensorFieldCov
  rw [plaqStressTensorField_gauge_inv C μ ν x g U]

theorem plaqStressTensorFieldCov_local (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ ν : Fin 4) (x : Site4D N) (U V : Link4D N → G)
    (h : ∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) :
    plaqStressTensorFieldCov s μ ν x U = plaqStressTensorFieldCov s μ ν x V := by
  unfold plaqStressTensorFieldCov
  rw [plaqStressTensorField_local s μ ν x U V h]

theorem plaqStressTensorFieldCov_symm (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G) :
    plaqStressTensorFieldCov s μ ν x U = plaqStressTensorFieldCov s ν μ x U := by
  unfold plaqStressTensorFieldCov
  rw [plaqStressTensorField_symm s hs_conj hs_inv μ ν x U, stressDiagSign_symm μ ν]

theorem sum_diag_plaqStressTensorFieldCov_eq_zero (s : G → ℝ)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    (∑ μ : Fin 4, plaqStressTensorFieldCov s μ μ x U) = 0 := by
  simp_rw [plaqStressTensorFieldCov_diag]
  rw [Finset.sum_neg_distrib, sum_diag_plaqStressTensorField_eq_zero, neg_zero]

/-- The action of the signed permutations: the two axis signs of the field as defined. -/
theorem plaqStressTensorFieldCov_actConf (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) (s : G → ℝ)
    (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G) :
    plaqStressTensorFieldCov s μ ν (actCell g h x) (actConf g h U) =
      axisSign g μ * axisSign g ν *
        plaqStressTensorFieldCov s (g.perm μ) (g.perm ν) x U := by
  unfold plaqStressTensorFieldCov
  rw [plaqStressTensorField_actConf g h s hs_conj hs_inv μ ν x U,
    stressDiagSign_perm g.perm μ ν]
  ring

theorem plaqStressTensorFieldCov_actConfIso {L : ℕ} (g : SignedPerm4) (s : G → ℝ)
    (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (μ ν : Fin 4) (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    plaqStressTensorFieldCov s μ ν (actCellIso g x) (actConfIso G g U) =
      axisSign g μ * axisSign g ν *
        plaqStressTensorFieldCov s (g.perm μ) (g.perm ν) x U := by
  unfold plaqStressTensorFieldCov
  rw [plaqStressTensorField_actConfIso g s hs_conj hs_inv μ ν x U,
    stressDiagSign_perm g.perm μ ν]
  ring

theorem ymExpect4D_stressCov_eq_zero {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β : ℝ) (L : ℕ) [NeZero L] (x : Site4D (cube4 L)) (μ ν : Fin 4) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqStressTensorFieldCov C.wilsonPlaq μ ν x U) = 0 := by
  have h := ymExpect4D_const_mul G C.wilsonPlaq β (cube4 L) (stressDiagSign μ ν)
    (fun U ↦ plaqStressTensorField C.wilsonPlaq μ ν x U)
  rw [ymExpect4D_stress_eq_zero C β L x μ ν, mul_zero] at h
  exact h

theorem ymExpect4D_scalar_mul_stressCov_same_site_eq_zero {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L]
    (x : Site4D (cube4 L)) (μ ν : Fin 4) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
        plaqStressTensorFieldCov C.wilsonPlaq μ ν x U) = 0 := by
  have hfun : (fun U : Link4D (cube4 L) → G ↦ plaqCubeCellField C.wilsonPlaq x U *
      plaqStressTensorFieldCov C.wilsonPlaq μ ν x U) =
      fun U ↦ stressDiagSign μ ν * (plaqCubeCellField C.wilsonPlaq x U *
        plaqStressTensorField C.wilsonPlaq μ ν x U) := by
    funext U
    unfold plaqStressTensorFieldCov
    ring
  have h := ymExpect4D_const_mul G C.wilsonPlaq β (cube4 L) (stressDiagSign μ ν)
    (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
      plaqStressTensorField C.wilsonPlaq μ ν x U)
  rw [ymExpect4D_scalar_mul_stress_same_site_eq_zero C β L x μ ν, mul_zero] at h
  rw [hfun]
  exact h

/-! ## 4. The component `0 0` over the torus and the response to an anisotropy -/

/-- **THE SUM OF THE COMPONENT `0 0` OVER THE TORUS:** the characters of the three planes
without the axis 0 less those of the three planes through it, over `2 s 1`. -/
theorem sum_torus_plaqStressCov00 (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G) :
    ∑ x : Site4D N, plaqStressTensorFieldCov s 0 0 x U =
      (magneticPlaqSum s U - electricPlaqSum s U) / (2 * s 1) := by
  simp_rw [plaqStressTensorFieldCov_diag]
  rw [Finset.sum_neg_distrib, sum_torus_plaqStress00 s hs_conj hs_inv U]
  ring

/-- **THE RESPONSE TO AN ANISOTROPY:** raising the weight of the planes through the axis 0 and
lowering that of the others moves the logarithm of the partition function by MINUS `2 s 1`
times the expectation of the sum of the component `0 0` of the field with the sign changed. -/
theorem hasDerivAt_log_anisoWilsonPartition4D_stressCov00 {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hs1 : s 1 ≠ 0) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    HasDerivAt (fun ξ : ℝ ↦ Real.log (anisoWilsonPartition4D G s (β + ξ) (β - ξ) N))
      (-(2 * s 1 * ymExpect4D G s β N
        (fun U ↦ ∑ x : Site4D N, plaqStressTensorFieldCov s 0 0 x U))) 0 := by
  have h := hasDerivAt_log_anisoWilsonPartition4D_stress00 G hs hs_conj hs_inv hs1 β N
  have hfun : (fun U : Link4D N → G ↦ ∑ x : Site4D N, plaqStressTensorFieldCov s 0 0 x U) =
      fun U ↦ -(∑ x : Site4D N, plaqStressTensorField s 0 0 x U) := by
    funext U
    simp_rw [plaqStressTensorFieldCov_diag]
    rw [Finset.sum_neg_distrib]
  have hval : -(2 * s 1 * ymExpect4D G s β N
      (fun U ↦ ∑ x : Site4D N, plaqStressTensorFieldCov s 0 0 x U)) =
      2 * s 1 * ymExpect4D G s β N
        (fun U ↦ ∑ x : Site4D N, plaqStressTensorField s 0 0 x U) := by
    rw [hfun, ymExpect4D_neg G s β N
      (fun U ↦ ∑ x : Site4D N, plaqStressTensorField s 0 0 x U)]
    ring
  rw [hval]
  exact h

end Laws

end

end Aperanton.LatticeStressFieldDiagonalSignChanged4D
