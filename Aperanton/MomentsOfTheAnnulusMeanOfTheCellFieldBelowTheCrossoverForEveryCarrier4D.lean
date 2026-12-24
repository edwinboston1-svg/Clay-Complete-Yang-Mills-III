/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FullPlaquetteExponentAndSpanningAnnulusEstimateForEveryFaithfulCarrier4D

/-!
# The moments of the annulus mean of the cell field below the crossover, for every carrier

Namespace
`Aperanton.MomentsOfTheAnnulusMeanOfTheCellFieldBelowTheCrossoverForEveryCarrier4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Wilson's mean `ymExpect4D` of the plaquette function `charPlaq G R` of a continuous unitary
representation of dimension `d ≥ 1` (for a compact connected simple datum `L`, its plaquette
function `L.carrier.wilsonPlaq`), at a coupling `β > 0`, on a torus `cube4 M` of an even side
`M = 2 m`, `m ≥ 2`; the centred annulus mean `annulusCondCentred` of the 24-face cell field
`plaqCubeCellField` at the origin and a radius `r ≥ 1`.

## What it proves

1. `pow_le_factorial_div_mul_exp`: for `a > 0` and `x ≥ 0`, `x ^ k ≤ k! / a ^ k * exp (a x)`.
2. `carrier_annulus_moment`: at EVERY radius `r ≥ 1` and every order `k`,
   `E |annulusCondCentred r (cell) 0| ^ k ≤ k! / (d β) ^ k * (1 + exp (25 d²))`.
3. `carrier_annulus_moment_below_crossover`: at the radii with `r ^ 4 ≤ c β`,
   `E |annulusCondCentred r (cell) 0| ^ k ≤ k! (c / d) ^ k (r⁻¹) ^ (4 k) (1 + exp (25 d²))`.
4. `simple_annulus_moment`, `simple_annulus_moment_below_crossover`: 2 and 3 for the plaquette
   function of a compact connected simple datum, `d = L.repDim`.

## The row

Root 1754 holds the exponential of the annulus mean of the cell field at every strength up to
`d β` (`carrier_annulus`: at most `1 + exp (25 d²)`), and from it the first clause of the
statement on the spanning cut set event at the radii below the crossover (`carrier_diagonal`).
The second premise with moment bounds (root 2371, `CoverAnnulusOrdersLayer2AHyp`) asks the
moments `E |annulusCondCentred|^k ≤ (c_R C_ann)^k k! R^(-4k) + C_span exp (-(kappaBanachUV R))`.
Here the moments are read off `carrier_annulus` at the strength `d β`: they hold at every
radius with the size `(d β)^(-k)`, which is the size `R^(-4k)` at the radii `R^4 ≤ c β`.

## The constant at the values its hypotheses force

At `R^4 ≤ c β` the bound is `k! ((c / d) R^(-4))^k (1 + exp (25 d²))`; for `k ≥ 1` it is at
most `(c_R C_ann)^k k! R^(-4k)` once `(1 + exp (25 d²)) c / d ≤ c_R C_ann`. With the crossover
`R^4 ≤ 2 c_R C β` of root 1754 (`c = 2 c_R C`) this reads `C_ann ≥ 2 C (1 + exp (25 d²)) / d`.
For SU(2) in its defining representation `d = 2` and `exp (25 d²) = exp 100`.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594) in the form of the moment bounds of root 2371: the radii below the crossover, for every
carrier and at every order. What the clause takes after this module: the radii above the
crossover, where the top step of the cell field (the set 1223wx) leaves the moments of the
annulus mean of the kernel mean of the reference pickup.

## The controls

At `k = 0` the bound of 2 is `1 + exp (25 d²)` and the left side is `1`. The bound of 2 does
not fall with the radius: at `r ^ 4` above a multiple of `β` it is above `r^(-4k)`, and 3
asks `r ^ 4 ≤ c β`.

## Domain of the theorems

A compact second-countable Hausdorff group with a continuous unitary representation of
dimension `d ≥ 1`, `β > 0`, `M = 2 m` with `m ≥ 2`, `r ≥ 1`, every `k`.
-/

set_option autoImplicit false

namespace Aperanton.MomentsOfTheAnnulusMeanOfTheCellFieldBelowTheCrossoverForEveryCarrier4D

noncomputable section

open MeasureTheory Filter Topology
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson hiding slope
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.NormalizedSparseWilsonAnnulus4D Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D
open Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
open Aperanton.OneFixedSparseEventForAllAnnulusStrengths4D
open Aperanton.CarrierSmallBallRate4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D
open Aperanton.FullPlaquetteExponentAndSpanningAnnulusEstimateForEveryFaithfulCarrier4D

/-! ## Section 1. A power against the exponential -/

/-- **(1) `pow_le_factorial_div_mul_exp`.** For `a > 0` and `x ≥ 0`:
    `x ^ k ≤ k! / a ^ k * exp (a x)`. -/
theorem pow_le_factorial_div_mul_exp {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ (k.factorial : ℝ) / a ^ k * Real.exp (a * x) := by
  have h := Real.pow_div_factorial_le_exp (a * x) (mul_nonneg ha.le hx) k
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hak : 0 < a ^ k := pow_pos ha k
  rw [div_le_iff₀ hk, mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hak]
  linarith

/-! ## Section 2. The moments at every radius -/

/-- **(2) `carrier_annulus_moment`.** At every radius `r ≥ 1` and every order `k`, the `k`-th
    absolute moment of the centred annulus mean of the cell field is at most
    `k! / (d β) ^ k * (1 + exp (25 d²))`. -/
theorem carrier_annulus_moment
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {M m r : ℕ} [NeZero M] {β : ℝ} (he : M = 2 * m) (hm : 2 ≤ m) (hr : 1 ≤ r)
    (hβ : 0 < β) (k : ℕ) :
    ymExpect4D G (charPlaq G R) β (cube4 M)
        (fun U ↦ |annulusCondCentred G (charPlaq G R) β M r
          (plaqCubeCellField (charPlaq G R)) 0 U| ^ k) ≤
      (k.factorial : ℝ) / ((d : ℝ) * β) ^ k * (1 + Real.exp (25 * (d : ℝ) ^ 2)) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 0 < (d : ℝ) * β := mul_pos hd' hβ
  have hφ := continuous_plaqCubeCellField hs (N := cube4 M)
  have hAc : Continuous (annulusCondCentred G (charPlaq G R) β M r
      (plaqCubeCellField (charPlaq G R)) 0) :=
    continuous_annulusCondCentred G hs β (R := r) hφ 0
  have hexp : ymExpect4D G (charPlaq G R) β (cube4 M)
      (fun U ↦ Real.exp ((d : ℝ) * β * |annulusCondCentred G (charPlaq G R) β M r
        (plaqCubeCellField (charPlaq G R)) 0 U|)) ≤ 1 + Real.exp (25 * (d : ℝ) ^ 2) :=
    carrier_annulus R hd he hm hr hβ ha.le le_rfl
  have hc : (0 : ℝ) ≤ (k.factorial : ℝ) / ((d : ℝ) * β) ^ k := by positivity
  have hmono : ymExpect4D G (charPlaq G R) β (cube4 M)
        (fun U ↦ |annulusCondCentred G (charPlaq G R) β M r
          (plaqCubeCellField (charPlaq G R)) 0 U| ^ k) ≤
      ymExpect4D G (charPlaq G R) β (cube4 M)
        (fun U ↦ (k.factorial : ℝ) / ((d : ℝ) * β) ^ k *
          Real.exp ((d : ℝ) * β * |annulusCondCentred G (charPlaq G R) β M r
            (plaqCubeCellField (charPlaq G R)) 0 U|)) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M)
      ((hAc.abs).pow k)
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hAc.abs)))
      (fun U ↦ pow_le_factorial_div_mul_exp ha (abs_nonneg _) k)
  have hcm : ymExpect4D G (charPlaq G R) β (cube4 M)
        (fun U ↦ (k.factorial : ℝ) / ((d : ℝ) * β) ^ k *
          Real.exp ((d : ℝ) * β * |annulusCondCentred G (charPlaq G R) β M r
            (plaqCubeCellField (charPlaq G R)) 0 U|)) =
      (k.factorial : ℝ) / ((d : ℝ) * β) ^ k *
        ymExpect4D G (charPlaq G R) β (cube4 M)
          (fun U ↦ Real.exp ((d : ℝ) * β * |annulusCondCentred G (charPlaq G R) β M r
            (plaqCubeCellField (charPlaq G R)) 0 U|)) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G (charPlaq G R) β (cube4 M)
      ((k.factorial : ℝ) / ((d : ℝ) * β) ^ k)
      (fun U ↦ Real.exp ((d : ℝ) * β * |annulusCondCentred G (charPlaq G R) β M r
        (plaqCubeCellField (charPlaq G R)) 0 U|))
  rw [hcm] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left hexp hc)

/-! ## Section 3. The radii below the crossover -/

/-- **(3) `carrier_annulus_moment_below_crossover`.** At the radii with `r ^ 4 ≤ c β` the
    `k`-th absolute moment of the centred annulus mean of the cell field is at most
    `k! (c / d) ^ k (r⁻¹) ^ (4 k) (1 + exp (25 d²))`. -/
theorem carrier_annulus_moment_below_crossover
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {M m r : ℕ} [NeZero M] {β c : ℝ} (he : M = 2 * m) (hm : 2 ≤ m) (hr : 1 ≤ r)
    (hβ : 0 < β) (hcross : (r : ℝ) ^ 4 ≤ c * β) (k : ℕ) :
    ymExpect4D G (charPlaq G R) β (cube4 M)
        (fun U ↦ |annulusCondCentred G (charPlaq G R) β M r
          (plaqCubeCellField (charPlaq G R)) 0 U| ^ k) ≤
      (k.factorial : ℝ) * (c / (d : ℝ)) ^ k * ((r : ℝ)⁻¹) ^ (4 * k) *
        (1 + Real.exp (25 * (d : ℝ) ^ 2)) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := carrier_annulus_moment R hd he hm hr hβ k
  have hE : (0 : ℝ) ≤ 1 + Real.exp (25 * (d : ℝ) ^ 2) := by positivity
  have hkey : ((d : ℝ) * β)⁻¹ ≤ c / (d : ℝ) * ((r : ℝ)⁻¹) ^ 4 := by
    have h2 : c / (d : ℝ) * ((r : ℝ)⁻¹) ^ 4 = c / ((d : ℝ) * (r : ℝ) ^ 4) := by
      field_simp
    have h3 : (d : ℝ) * (r : ℝ) ^ 4 ≤ (d : ℝ) * (c * β) :=
      mul_le_mul_of_nonneg_left hcross hd'.le
    rw [h2, inv_eq_one_div, div_le_div_iff₀ (mul_pos hd' hβ) (by positivity)]
    linarith
  have hinv0 : (0 : ℝ) ≤ ((d : ℝ) * β)⁻¹ := (inv_pos.mpr (mul_pos hd' hβ)).le
  have hpow : ((d : ℝ) * β)⁻¹ ^ k ≤ (c / (d : ℝ) * ((r : ℝ)⁻¹) ^ 4) ^ k :=
    pow_le_pow_left₀ hinv0 hkey k
  have e1 : (k.factorial : ℝ) / ((d : ℝ) * β) ^ k =
      (k.factorial : ℝ) * ((d : ℝ) * β)⁻¹ ^ k := by
    rw [inv_pow, div_eq_mul_inv]
  have e2 : (c / (d : ℝ) * ((r : ℝ)⁻¹) ^ 4) ^ k =
      (c / (d : ℝ)) ^ k * ((r : ℝ)⁻¹) ^ (4 * k) := by
    rw [mul_pow, ← pow_mul]
  rw [e1] at h1
  rw [e2] at hpow
  have hk : (0 : ℝ) ≤ (k.factorial : ℝ) := by positivity
  refine h1.trans ?_
  calc (k.factorial : ℝ) * ((d : ℝ) * β)⁻¹ ^ k * (1 + Real.exp (25 * (d : ℝ) ^ 2))
      ≤ (k.factorial : ℝ) * ((c / (d : ℝ)) ^ k * ((r : ℝ)⁻¹) ^ (4 * k)) *
          (1 + Real.exp (25 * (d : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hk) hE
    _ = (k.factorial : ℝ) * (c / (d : ℝ)) ^ k * ((r : ℝ)⁻¹) ^ (4 * k) *
          (1 + Real.exp (25 * (d : ℝ) ^ 2)) := by ring

/-! ## Section 4. The simple datum -/

/-- **(4) `simple_annulus_moment`.** The bound of (2) for the plaquette function of a compact
    connected simple datum. -/
theorem simple_annulus_moment
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M m r : ℕ} [NeZero M] {β : ℝ} (he : M = 2 * m) (hm : 2 ≤ m) (hr : 1 ≤ r)
    (hβ : 0 < β) (k : ℕ) :
    ymExpect4D G L.carrier.wilsonPlaq β (cube4 M)
        (fun U ↦ |annulusCondCentred G L.carrier.wilsonPlaq β M r
          (plaqCubeCellField L.carrier.wilsonPlaq) 0 U| ^ k) ≤
      (k.factorial : ℝ) / ((L.repDim : ℝ) * β) ^ k *
        (1 + Real.exp (25 * (L.repDim : ℝ) ^ 2)) :=
  carrier_annulus_moment L.carrier.rep (le_trans (by norm_num) L.hrepDim) he hm hr hβ k

/-- **(4) `simple_annulus_moment_below_crossover`.** The bound of (3) for the plaquette
    function of a compact connected simple datum. -/
theorem simple_annulus_moment_below_crossover
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M m r : ℕ} [NeZero M] {β c : ℝ} (he : M = 2 * m) (hm : 2 ≤ m) (hr : 1 ≤ r)
    (hβ : 0 < β) (hcross : (r : ℝ) ^ 4 ≤ c * β) (k : ℕ) :
    ymExpect4D G L.carrier.wilsonPlaq β (cube4 M)
        (fun U ↦ |annulusCondCentred G L.carrier.wilsonPlaq β M r
          (plaqCubeCellField L.carrier.wilsonPlaq) 0 U| ^ k) ≤
      (k.factorial : ℝ) * (c / (L.repDim : ℝ)) ^ k * ((r : ℝ)⁻¹) ^ (4 * k) *
        (1 + Real.exp (25 * (L.repDim : ℝ) ^ 2)) :=
  carrier_annulus_moment_below_crossover L.carrier.rep (le_trans (by norm_num) L.hrepDim)
    he hm hr hβ hcross k

end

end Aperanton.MomentsOfTheAnnulusMeanOfTheCellFieldBelowTheCrossoverForEveryCarrier4D
