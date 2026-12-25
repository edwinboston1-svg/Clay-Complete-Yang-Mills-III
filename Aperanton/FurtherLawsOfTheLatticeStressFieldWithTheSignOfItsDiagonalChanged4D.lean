/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LatticeStressFieldWithTheSignOfItsDiagonalComponentsChanged4D

/-!
# Further laws of the lattice stress field with the sign of its diagonal changed

Namespace `Aperanton.LatticeStressFieldDiagonalSignChanged4D`, the namespace of root 2577: a
module that opens it reads the laws of both modules.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The field `plaqStressTensorFieldCov` of root 2577 (the lattice stress field of root 383 with
the sign of its four diagonal components changed) and its symmetric lattice differences; the
laws of the field of root 383 in roots 383 and 438 that a module below the target and the
tower calls by name and that root 2577 does not hold in the form for the changed field.

## Why these laws

A census of the names (`proofplan_1219/hb/repair_1225/STATE.md`): 46 modules name the field of
root 383 in their code. Of the laws of roots 383 and 438 that the modules below the two
definitions call by name, root 2577 holds the form for the changed field of every one but
these: the vanishing of the product with the pseudoscalar field at one site (called at root
715), the value at the shear witness (root 715), the response of an expectation to an
anisotropy (root 613), and the law of the sum of the symmetric differences against an
observable with its corollary for an observable that the shifts do not change (root 575).

## What it holds

1. `sum_latSymDiffStressCov_eq_zero`: the sum over the torus of one symmetric difference of
   the changed field is zero.
2. `continuous_shiftConfig_stressCov`: the shift of a configuration is continuous.
3. `ymExpect4D_pseudoscalar_mul_stressCov_same_site_eq_zero`: the expectation of the product
   of the pseudoscalar field and a component of the changed field at one site is zero.
4. `hasDerivAt_anisoWilsonExpect4D_cube4_stressCov00`: raising the weight of the planes
   through the axis 0 and lowering that of the others moves the expectation of a continuous
   observable `O` by MINUS `2 s 1` times the expectation of the sum of the component `0 0` of
   the changed field times `O`; the logarithm of the partition function has the slope `0`.
5. `ymExpect4D_latSymDiffStressCov_mul`, `ymExpect4D_latSymDivStressCov_mul`: the expectation
   of a symmetric difference of the changed field times an observable is half the expectation
   of the component times the difference of the two shifts of the observable; the sum over the
   second index.
6. `ymExpect4D_latSymDivStressCov_mul_shiftInv_eq_zero`: against an observable that the shifts
   do not change the sum of the symmetric differences has the expectation zero.
7. `plaqStressTensorFieldCov_su2ShearWitnessConfig`,
   `plaqStressTensorFieldCov_su2AnisoWitnessConfig`: at the shear witness of root 383 the
   component `(0, 1)` of the changed field is `1/2`, the value of the field of root 383; at its
   anisotropic witness the four diagonal components are `3/4`, `-1/4`, `-1/4`, `-1/4`, the
   values of the field of root 383 with the sign changed.

## The hypotheses

Statements 1 and 2: none. Statements 3 and 4: a carrier of the gauge group. Statements 5 and 6:
a continuous plaquette function and a continuous observable; in 6 the observable is unchanged
by every shift. Statement 7: a side of the torus at least 2.

## The controls

At the anisotropic witness the component `(0, 0)` of the changed field is `3/4` where that of
the field of root 383 is `-3/4`: the two fields differ, and the response of statement 4 has
the sign opposite to that of root 438. At the shear witness the two fields have one value.

## What it does not hold

No statement on a limit of the lattice spacing. It changes no pin of the target (root 391) and
no row of the channel observable of a tower (root 473).

## The field it works towards

`hPin_stress2pp` of the target (root 391) and the stress row of the channel observable of a
tower (root 473): the laws that the modules below those two definitions call for the field of
root 383, in the form for the field of root 2577.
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

/-! ## 1. The sum of one symmetric difference over the torus -/

section Sums

variable {G : Type*} [Group G]

/-- The sum over the torus of one symmetric lattice difference of the field with the sign
changed is zero. -/
theorem sum_latSymDiffStressCov_eq_zero (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (μ ν : Fin 4) (U : Link4D N → G) :
    ∑ x : Site4D N, latSymDiffStressCov s μ ν x U = 0 := by
  simp_rw [latSymDiffStressCov_eq]
  rw [← Finset.mul_sum, sum_latSymDiffStress_eq_zero, mul_zero]

end Sums

/-! ## 2. The shift of a configuration is continuous -/

section ShiftContinuity

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

/-- The shift of a configuration by a site is continuous. -/
lemma continuous_shiftConfig_stressCov {N : Fin 4 → ℕ} (v : Site4D N) :
    Continuous (shiftConfig (G := G) v) := by
  refine continuous_pi fun e ↦ ?_
  have hfun : (fun U : Link4D N → G ↦ shiftConfig (G := G) v U e) =
      fun U ↦ U (e.1 - v, e.2) := by
    funext U
    rcases e with ⟨x, μ⟩
    have hx : x = (x - v) + v := (sub_add_cancel x v).symm
    conv_lhs => rw [hx]
    exact shiftConfig_apply v U (x - v) μ
  rw [hfun]
  exact continuous_apply _

end ShiftContinuity

/-! ## 3. The product with the pseudoscalar field at one site -/

section LawsOfACarrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The expectation of the product of the pseudoscalar field and a component of the field with
the sign changed, at one site, is zero. -/
theorem ymExpect4D_pseudoscalar_mul_stressCov_same_site_eq_zero {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L]
    (x : Site4D (cube4 L)) (μ ν : Fin 4) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqDualPseudoscalarField C.wilsonPlaq x U *
        plaqStressTensorFieldCov C.wilsonPlaq μ ν x U) = 0 := by
  have hfun : (fun U : Link4D (cube4 L) → G ↦ plaqDualPseudoscalarField C.wilsonPlaq x U *
      plaqStressTensorFieldCov C.wilsonPlaq μ ν x U) =
      fun U ↦ stressDiagSign μ ν * (plaqDualPseudoscalarField C.wilsonPlaq x U *
        plaqStressTensorField C.wilsonPlaq μ ν x U) := by
    funext U
    unfold plaqStressTensorFieldCov
    ring
  have h := ymExpect4D_const_mul G C.wilsonPlaq β (cube4 L) (stressDiagSign μ ν)
    (fun U ↦ plaqDualPseudoscalarField C.wilsonPlaq x U *
      plaqStressTensorField C.wilsonPlaq μ ν x U)
  rw [ymExpect4D_pseudoscalar_mul_stress_same_site_eq_zero C β L x μ ν, mul_zero] at h
  rw [hfun]
  exact h

end LawsOfACarrier

/-! ## 4. The response of an expectation to an anisotropy, and the symmetric differences -/

section LawsWithTheGroupNamed

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE RESPONSE OF AN EXPECTATION TO AN ANISOTROPY:** raising the weight of the planes
through the axis 0 and lowering that of the others moves the expectation of `O` by MINUS
`2 s 1` times the expectation of the sum of the component `0 0` of the field with the sign
changed times `O`; the logarithm of the partition function has the slope `0`. -/
theorem hasDerivAt_anisoWilsonExpect4D_cube4_stressCov00 {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L]
    {O : (Link4D (cube4 L) → G) → ℝ} (hO : Continuous O) :
    HasDerivAt (fun ξ : ℝ ↦
        Real.log (anisoWilsonPartition4D G C.wilsonPlaq (β + ξ) (β - ξ) (cube4 L))) 0 0 ∧
    HasDerivAt (fun ξ : ℝ ↦ anisoWilsonExpect4D G C.wilsonPlaq (β + ξ) (β - ξ) (cube4 L) O)
      (-(2 * C.wilsonPlaq 1 * ymExpect4D G C.wilsonPlaq β (cube4 L)
        (fun U ↦ (∑ x : Site4D (cube4 L), plaqStressTensorFieldCov C.wilsonPlaq 0 0 x U) *
          O U))) 0 := by
  obtain ⟨h1, h2⟩ := hasDerivAt_anisoWilsonExpect4D_cube4_stress00 G C β L hO
  refine ⟨h1, ?_⟩
  have hfun : (fun U : Link4D (cube4 L) → G ↦
      (∑ x : Site4D (cube4 L), plaqStressTensorFieldCov C.wilsonPlaq 0 0 x U) * O U) =
      fun U ↦
        -((∑ x : Site4D (cube4 L), plaqStressTensorField C.wilsonPlaq 0 0 x U) * O U) := by
    funext U
    simp_rw [plaqStressTensorFieldCov_diag]
    rw [Finset.sum_neg_distrib, neg_mul]
  have hval : -(2 * C.wilsonPlaq 1 * ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ (∑ x : Site4D (cube4 L), plaqStressTensorFieldCov C.wilsonPlaq 0 0 x U) *
        O U)) =
      2 * C.wilsonPlaq 1 * ymExpect4D G C.wilsonPlaq β (cube4 L)
        (fun U ↦
          (∑ x : Site4D (cube4 L), plaqStressTensorField C.wilsonPlaq 0 0 x U) * O U) := by
    rw [hfun, ymExpect4D_neg G C.wilsonPlaq β (cube4 L)
      (fun U ↦ (∑ x : Site4D (cube4 L), plaqStressTensorField C.wilsonPlaq 0 0 x U) * O U)]
    ring
  rw [hval]
  exact h2

/-- **ONE SYMMETRIC DIFFERENCE AGAINST AN OBSERVABLE:** the expectation of the symmetric
difference of the component `(μ, ν)` of the field with the sign changed times `O` is half the
expectation of the component at the site times the difference of the two shifts of `O`. -/
theorem ymExpect4D_latSymDiffStressCov_mul {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (μ ν : Fin 4) (x : Site4D N)
    {O : (Link4D N → G) → ℝ} (hO : Continuous O) :
    ymExpect4D G s β N (fun U ↦ latSymDiffStressCov s μ ν x U * O U) =
      (1 / 2 : ℝ) * ymExpect4D G s β N (fun U ↦
        plaqStressTensorFieldCov s μ ν x U *
          (O (shiftConfig (Pi.single ν 1) U) - O (shiftConfig (-Pi.single ν 1) U))) := by
  have hT1 : Continuous (fun U : Link4D N → G ↦
      plaqStressTensorFieldCov s μ ν (shiftSite4D x ν) U * O U) :=
    (continuous_plaqStressTensorFieldCov hs μ ν _).mul hO
  have hT2 : Continuous (fun U : Link4D N → G ↦
      plaqStressTensorFieldCov s μ ν (shiftSite4DBack x ν) U * O U) :=
    (continuous_plaqStressTensorFieldCov hs μ ν _).mul hO
  have hO1 : Continuous (fun U : Link4D N → G ↦
      plaqStressTensorFieldCov s μ ν x U * O (shiftConfig (Pi.single ν 1) U)) :=
    (continuous_plaqStressTensorFieldCov hs μ ν x).mul
      (hO.comp (continuous_shiftConfig_stressCov _))
  have hO2 : Continuous (fun U : Link4D N → G ↦
      plaqStressTensorFieldCov s μ ν x U * O (shiftConfig (-Pi.single ν 1) U)) :=
    (continuous_plaqStressTensorFieldCov hs μ ν x).mul
      (hO.comp (continuous_shiftConfig_stressCov _))
  have hlhs : (fun U : Link4D N → G ↦ latSymDiffStressCov s μ ν x U * O U) =
      fun U ↦ (1 / 2 : ℝ) * (plaqStressTensorFieldCov s μ ν (shiftSite4D x ν) U * O U -
        plaqStressTensorFieldCov s μ ν (shiftSite4DBack x ν) U * O U) := by
    funext U
    unfold latSymDiffStressCov
    ring
  have hrhs : (fun U : Link4D N → G ↦
      plaqStressTensorFieldCov s μ ν x U *
        (O (shiftConfig (Pi.single ν 1) U) - O (shiftConfig (-Pi.single ν 1) U))) =
      fun U ↦ plaqStressTensorFieldCov s μ ν x U * O (shiftConfig (Pi.single ν 1) U) -
        plaqStressTensorFieldCov s μ ν x U * O (shiftConfig (-Pi.single ν 1) U) := by
    funext U
    ring
  rw [hlhs, ymExpect4D_const_mul, hrhs,
    Aperanton.Peristrophe.ymExpect4D_sub hs β hT1 hT2,
    Aperanton.Peristrophe.ymExpect4D_sub hs β hO1 hO2]
  congr 1
  have h1 : ymExpect4D G s β N
      (fun U ↦ plaqStressTensorFieldCov s μ ν (shiftSite4D x ν) U * O U) =
      ymExpect4D G s β N
        (fun U ↦ plaqStressTensorFieldCov s μ ν x U * O (shiftConfig (Pi.single ν 1) U)) := by
    rw [← ymExpect4D_shiftConfig (G := G) s β (Pi.single ν 1)]
    congr 1
    funext U
    rw [shiftSite4D_eq_add_single, plaqStressTensorFieldCov_shift]
  have h2 : ymExpect4D G s β N
      (fun U ↦ plaqStressTensorFieldCov s μ ν (shiftSite4DBack x ν) U * O U) =
      ymExpect4D G s β N
        (fun U ↦ plaqStressTensorFieldCov s μ ν x U * O (shiftConfig (-Pi.single ν 1) U)) := by
    rw [← ymExpect4D_shiftConfig (G := G) s β (-Pi.single ν 1)]
    congr 1
    funext U
    have hback : shiftSite4DBack x ν = x + (-Pi.single ν 1) := sub_eq_add_neg x _
    rw [hback, plaqStressTensorFieldCov_shift]
  rw [h1, h2]

/-- **THE SUM OF THE SYMMETRIC DIFFERENCES AGAINST AN OBSERVABLE:** the form for the field with
the sign changed of `ymExpect4D_latSymDivStress_mul` of root 438. -/
theorem ymExpect4D_latSymDivStressCov_mul {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (μ : Fin 4) (x : Site4D N)
    {O : (Link4D N → G) → ℝ} (hO : Continuous O) :
    ymExpect4D G s β N (fun U ↦ latSymDivStressCov s μ x U * O U) =
      (1 / 2 : ℝ) * ∑ ν : Fin 4, ymExpect4D G s β N (fun U ↦
        plaqStressTensorFieldCov s μ ν x U *
          (O (shiftConfig (Pi.single ν 1) U) - O (shiftConfig (-Pi.single ν 1) U))) := by
  have heq : (fun U : Link4D N → G ↦ latSymDivStressCov s μ x U * O U) =
      fun U ↦ ∑ ν : Fin 4, latSymDiffStressCov s μ ν x U * O U := by
    funext U
    unfold latSymDivStressCov
    rw [Finset.sum_mul]
  rw [heq, Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
    (fun ν U ↦ latSymDiffStressCov s μ ν x U * O U)
    (fun ν _ ↦ (continuous_const.mul ((continuous_plaqStressTensorFieldCov hs μ ν _).sub
      (continuous_plaqStressTensorFieldCov hs μ ν _))).mul hO),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ ymExpect4D_latSymDiffStressCov_mul G hs β μ ν x hO

/-- Against an observable that the shifts do not change, the sum of the symmetric differences
of the field with the sign changed has the expectation zero. -/
theorem ymExpect4D_latSymDivStressCov_mul_shiftInv_eq_zero {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (μ : Fin 4) (x : Site4D N)
    {O : (Link4D N → G) → ℝ} (hO : Continuous O)
    (hO_inv : ∀ (v : Site4D N) (U : Link4D N → G), O (shiftConfig v U) = O U) :
    ymExpect4D G s β N (fun U ↦ latSymDivStressCov s μ x U * O U) = 0 := by
  have hzero : ymExpect4D G s β N (fun _ : Link4D N → G ↦ (0 : ℝ)) = 0 := by
    simpa using Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 0
  rw [ymExpect4D_latSymDivStressCov_mul G hs β μ x hO]
  have hsum0 : ∑ ν : Fin 4, ymExpect4D G s β N (fun U ↦
      plaqStressTensorFieldCov s μ ν x U *
        (O (shiftConfig (Pi.single ν 1) U) - O (shiftConfig (-Pi.single ν 1) U))) = 0 := by
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    have h0 : (fun U : Link4D N → G ↦
        plaqStressTensorFieldCov s μ ν x U *
          (O (shiftConfig (Pi.single ν 1) U) - O (shiftConfig (-Pi.single ν 1) U))) =
        fun _ ↦ (0 : ℝ) := by
      funext U
      rw [hO_inv, hO_inv, sub_self, mul_zero]
    rw [h0, hzero]
  rw [hsum0, mul_zero]

end LawsWithTheGroupNamed

/-! ## 5. The two witnesses of SU(2) of root 383 -/

section WitnessesOfSU2

/-- At the shear witness of root 383 the component `(0, 1)` of the field with the sign changed
is `1/2`, the value of the field of root 383. -/
theorem plaqStressTensorFieldCov_su2ShearWitnessConfig (L : ℕ) (hL : 2 ≤ L) :
    plaqStressTensorFieldCov su2GaugeCarrier.wilsonPlaq 0 1
        (0 : Site4D (cube4 L)) (su2ShearWitnessConfig (L := L)) = 1 / 2 ∧
      plaqStressTensorFieldCov su2GaugeCarrier.wilsonPlaq 0 1
        (0 : Site4D (cube4 L)) (su2ShearWitnessConfig (L := L)) ≠ 0 := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  rw [plaqStressTensorFieldCov_of_ne su2GaugeCarrier.wilsonPlaq h01]
  exact plaqStressTensorField_su2ShearWitnessConfig L hL

/-- At the anisotropic witness of root 383 the four diagonal components of the field with the
sign changed are `3/4`, `-1/4`, `-1/4`, `-1/4`: the values of the field of root 383 with the
sign changed. -/
theorem plaqStressTensorFieldCov_su2AnisoWitnessConfig (L : ℕ) (hL : 2 ≤ L) :
    plaqStressTensorFieldCov su2GaugeCarrier.wilsonPlaq 0 0
        (0 : Site4D (cube4 L)) (su2AnisoWitnessConfig (L := L)) = 3 / 4 ∧
    plaqStressTensorFieldCov su2GaugeCarrier.wilsonPlaq 1 1
        (0 : Site4D (cube4 L)) (su2AnisoWitnessConfig (L := L)) = -(1 / 4) ∧
    plaqStressTensorFieldCov su2GaugeCarrier.wilsonPlaq 2 2
        (0 : Site4D (cube4 L)) (su2AnisoWitnessConfig (L := L)) = -(1 / 4) ∧
    plaqStressTensorFieldCov su2GaugeCarrier.wilsonPlaq 3 3
        (0 : Site4D (cube4 L)) (su2AnisoWitnessConfig (L := L)) = -(1 / 4) ∧
    plaqStressTensorFieldCov su2GaugeCarrier.wilsonPlaq 0 0
        (0 : Site4D (cube4 L)) (su2AnisoWitnessConfig (L := L)) ≠ 0 := by
  obtain ⟨h0, h1, h2, h3, _⟩ := plaqStressTensorField_su2AnisoWitnessConfig L hL
  simp_rw [plaqStressTensorFieldCov_diag]
  rw [h0, h1, h2, h3]
  norm_num

end WitnessesOfSU2

end

end Aperanton.LatticeStressFieldDiagonalSignChanged4D
