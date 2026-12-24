/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
import Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
import Aperanton.ThirdCumulantOfThreeWilsonCubesOnThePowerWindow4D

/-!
# The stress field as the third function of a reflected pair, and the stress cube of SU(2) on
# the axis

Namespace
`Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The Wilson mean `ymExpect4D`, the reflected pairing `reflPairing` and the third cumulant
`reflCumulant3` of a reflected pair (root 2209), the dial `dialCov` of a function (root 2248),
the three-point floor `ReflectedThreePointFloorAt` and its closing theorem (root 2219), the
smeared rescaled cube fields `rungSmeared` at the rungs of a two-loop schedule; the component
`0 0` of the lattice stress field, `plaqStressTensorField` (the module of the curvature, its
dual and the stress); for SU(2): the third cumulant of one plaquette and two cube fields on the
power window (`all_face_cube_cube`, root 2272), the entries of the lattice projection and their
limit numerators on the axis `0` (roots 2350 and 2416).

## What it holds

1. THE THIRD CUMULANT WITH ANY THIRD FUNCTION (`reflCumulant3_eq_wCum3_of_mean_zero`,
   `hasDerivAt_dialCov_reflected_pair`). For `A`, `B` of mean zero and every `D`, the third
   cumulant of the reflected pair with `D` is the third cumulant `wCum3 (A ∘ θ) (B ∘ θ) D`,
   and it is the derivative at zero of the covariance of `A ∘ θ` and `B ∘ θ` under Wilson's
   weight tilted by `exp (lam D)`. On the way `wCum3_rotate` and `wCum3_const_mul_right`.
2. THE FLOOR AND THE CLAUSE WITH THE STRESS FIELD OF A THIRD SYMBOL (`rungStress`,
   `rungStress_facts`, `rungStressPairing`, `rungStressThird`,
   `reflectedThreePointFloorAt_of_stress_third`,
   `reflectedThreePointFloorAt_of_stress_dial_slope`, `eventually_floor_of_stress_excess`,
   `exists_fourPointClause_of_stress_excess`, `exists_fourPointClause_of_stress_limits`). With
   `D` the smeared stress field of a third symbol supported at positive times: the three-point
   floor of root 2219 holds at a rung with the constant `δ` whenever `⟨D, D⟩ > 0` and
   `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩ ≤ k²`, `k` the third cumulant of the reflected
   pair with `D`, or the slope at zero of the covariance of `A ∘ θ`, `B ∘ θ` in the dial of
   `D`. If along the schedule the four pairings of the two cube fields tend to `a`, `b`, `c`,
   `c'`, the pairing of the stress field to `e > 0` and the third cumulant to `k`, with
   `e (a b + c c') < k²`, the four-point conjunct of `CoverSpanningCutSetLayer2AHyp` holds.
3. THE STRESS FIELD IN FACES (`sg0`, `planeFaces`, `sum_plane_mul_planeFaces`,
   `stress00_eq_half`, `stress00_eq_faces`). The component `0 0` of the stress field of a cube
   is half of the sum of its three plane averages through the axis `0` less half of the sum of
   the three others, and so `1 / (8 s 1)` times the sum over the twenty-four faces of the cube
   of the plaquette function with the sign `sg0`: `+1` on the twelve faces through the axis
   `0`, `-1` on the twelve others. A weight `exp (lam T₀₀)` moves the couplings of the two
   kinds of squares of the cube in opposite directions.
4. THE KERNEL OF A STRESS CUBE AND TWO CUBES ON THE AXIS (`stressKernel`, `stressKernel_eq`,
   `stressKernel_axis`, `stress_axis_kernel`). `stressKernel` is the signed sum over the faces
   of the first cube of the kernels of one face and two cubes of root 2272. On the axis `0`
   the limit numerators are diagonal, `-4` on the planes through the axis and `4` on the
   others (`pn0_diag_vals`): the sum over the planes of their cubes is zero (`sum_pn0_cube`),
   and with the sign of the stress field it is `-384` (`sum_sg0_pn0_cube`). There is `R` such
   that for three positions `n₁`, `n₂`, `n₃` of the axis with the three differences at least
   `R` in size: `((n₂ - n₁) (n₃ - n₂) (n₁ - n₃))⁴ stressKernel ≥ stressFloor`, with
   `stressFloor = (3 / 36864) · 23000 / (4 π²)³`. No hypothesis.
5. TWO CUBES AND A STRESS CUBE UNDER WILSON'S WEIGHT, SU(2) (`stress_eq_faces`,
   `stress_cube_cube`, `su2_axis_stress_third`). For `T ≥ 2`, an even side `M ≥ 16 T³⁶` and
   `β ≥ T³⁰⁰`: at all displacements of sup norm below `8 T`, `β³` times the third cumulant of
   two cube fields and the stress field of a third cube is within
   `3 tripleCost 1 6 1 1 / (8 T³)` of `stressKernel`. On the axis, with the kernel bound of 4
   and `3 tripleCost 1 6 1 1 D⁴ ≤ 4 stressFloor T³`, `D` the product of the three differences
   of the positions: `β³` times that third cumulant is at least `stressFloor / (2 D⁴)`.

## The constants at the values their hypotheses force

`stressFloor` is about `3.04 · 10⁻⁵`; the limit of `D⁴ stressKernel` on the axis is
`2 / (4 π²)³ = 1 / (32 π⁶)`, about `3.25 · 10⁻⁵`. The numerators are taken within `1 / 1000`
of the scaled entries; a product of three factors within `η ≤ 1` of three numbers of size at
most `4` is within `61 η` of their product (`prod_three_near`), and `24³ = 13824` triples of
faces give `-24576 + 13824 · 61 / 1000 < -23000`. The window of 5 asks `T³` above a constant
times `D⁴`: for positions of the size `t` it is `T` of the order `t⁴`, against `t³⁴` for the
four cubes of root 2416. A desk count (`proofplan_1219/eight/desk2.cjs`, no kernel statement):
with the limits of the kernels of SU(2) at the scale of the lattice, the cubes at the times
`t`, `2 t` and the stress cube at the time `t`, `k² / (e (a b + c c'))` is `817.8`; in the
spatial pinch of two cubes the signed sum of the numerators is `64 · 2`, on the axis `64 · 6`
in size, and without the sign it is zero for every triangle.

## The controls

Without the sign the kernel of three cubes has the leading term zero on the axis
(`sum_pn0_cube`), so the third cumulant of three cube fields is of lower order there; the sign
of the stress field gives `-384`. With `D` the first cube field, 2 is the floor of root 2248.
The statement of 2 with the limits is empty of content if `e (a b + c c') < k²` fails.

## The field it works towards

The four-point conjunct of `CoverSpanningCutSetLayer2AHyp` (root 626; the premise h2A of the
end theorem of root 1594): 2 holds it FROM six limits along the schedule, three two-point
functions of the cube field, one of the stress field and one three-point function, with one
strict inequality between them. It is a second road to the conjunct beside the carry of the
four-point function of root 2416; 4 and 5 hold the three-point function of SU(2) with the
stress cube at the scale of the lattice, where it is not zero.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D

open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)

noncomputable section

/-- The sign of a plane in the component `0 0` of the stress field: `1` on the three planes
through the axis `0`, `-1` on the three others. -/
def sg0 (a : Plane) : ℝ := if a.1.1 = 0 then 1 else -1

theorem abs_sg0 (a : Plane) : |sg0 a| = 1 := by
  unfold sg0
  split_ifs <;> simp

/-! ## Section 1. The third cumulant of a reflected pair with any third function -/

section Reflected

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.UVPlanarSquareCumulantWeld4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
open Aperanton.FourPointClauseOfTheCubeFieldFromAThreePointFloorOfAReflectedPair4D
open Aperanton.ThreePointFloorOfAReflectedPairFromTheSlopeOfItsTwoPointFunctionInTheCoupling4D
open Aperanton.ThreePointFloorOfAReflectedPairFromTheLocalDialOfItsSecondField4D
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
open Aperanton.GaugeCurvatureDualAndStress4D (plaqStressTensorField
  continuous_plaqStressTensorField plaqStressTensorField_local)

/-- The third cumulant is unchanged when its three places are turned. -/
theorem wCum3_rotate {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F H K : (Link4D N → G) → ℝ) :
    wCum3 s β N F H K = wCum3 s β N K F H := by
  have e1 : (fun U : Link4D N → G ↦ K U * F U * H U) = fun U ↦ F U * H U * K U := by
    funext U
    ring
  have e2 : (fun U : Link4D N → G ↦ K U * F U) = fun U ↦ F U * K U := by
    funext U
    ring
  have e3 : (fun U : Link4D N → G ↦ K U * H U) = fun U ↦ H U * K U := by
    funext U
    ring
  unfold wCum3
  rw [e1, e2, e3]
  ring

/-- The third cumulant with a constant multiple in the third place. -/
theorem wCum3_const_mul_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F H K : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) (hK : Continuous K) (c : ℝ) :
    wCum3 s β N F H (fun U ↦ c * K U) = c * wCum3 s β N F H K := by
  have h := wCum3_const_mul_sum_right hs β N hF hH c ({()} : Finset Unit)
    (fun _ ↦ K) (fun _ _ ↦ hK)
  simp only [Finset.sum_singleton] at h
  exact h

/-- **The third cumulant of a reflected pair with any third function.** For `A`, `B` of mean
    zero and every `D`: the third cumulant of the reflected pair with `D` is the third
    cumulant of `A ∘ θ`, `B ∘ θ` and `D`. -/
theorem reflCumulant3_eq_wCum3_of_mean_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (A B D : (Link4D N → G) → ℝ)
    (hA0 : ymExpect4D G s β N A = 0) (hB0 : ymExpect4D G s β N B = 0) :
    reflCumulant3 s β N A B D =
      wCum3 s β N (fun U ↦ A (reflLinkConfig0 U)) (fun U ↦ B (reflLinkConfig0 U)) D := by
  have R := fun F : (Link4D N → G) → ℝ ↦
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N F
  have e5 : ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U)) = 0 := (R A).trans hA0
  have e6 : ymExpect4D G s β N (fun U ↦ B (reflLinkConfig0 U)) = 0 := (R B).trans hB0
  have e7 : ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U)) =
      ymExpect4D G s β N (fun U ↦ A U * B U) := R (fun U ↦ A U * B U)
  unfold reflCumulant3 wCum3
  rw [e5, e6, e7]
  ring

/-- **The dial of the third function.** For continuous `A`, `B` of mean zero and a continuous
    `D`: the derivative at `lam = 0` of the covariance of `A ∘ θ` and `B ∘ θ` under the Wilson
    mean tilted by `exp (lam D)` is the third cumulant of the reflected pair with `D`. -/
theorem hasDerivAt_dialCov_reflected_pair {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {A B D : (Link4D N → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hD : Continuous D)
    (hA0 : ymExpect4D G s β N A = 0) (hB0 : ymExpect4D G s β N B = 0) :
    HasDerivAt (fun lam : ℝ ↦ dialCov s β N D lam (fun U ↦ A (reflLinkConfig0 U))
      (fun U ↦ B (reflLinkConfig0 U))) (reflCumulant3 s β N A B D) 0 := by
  have hAθ : Continuous fun U : Link4D N → G ↦ A (reflLinkConfig0 U) :=
    hA.comp (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  have hBθ : Continuous fun U : Link4D N → G ↦ B (reflLinkConfig0 U) :=
    hB.comp (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  rw [reflCumulant3_eq_wCum3_of_mean_zero hs_conj hs_inv β N A B D hA0 hB0]
  exact hasDerivAt_dialCov_zero hs β N hAθ hBθ hD

/-! ## Section 2. The floor and the clause with the stress field of a third symbol -/

/-- The smeared stress field `T₀₀` of a symbol at the rung `m`, with the scale of the rung. -/
def rungStress {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (x : Sym) :
    (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
  smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
    (fun y U ↦ canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m *
      plaqStressTensorField F.wilsonPlaq 0 0 y U) x.1

/-- The smeared stress field of a symbol supported at times at least `t₀` in a ball of radius
    `R` is continuous and reads the upper half of the torus of the rung, once the spacing is at
    most `t₀` and `R` plus the spacing is below half the side times the spacing. -/
theorem rungStress_facts {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ)
    (x : Sym) {R t₀ : ℝ} (hR : 0 < R)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hlow : twoLoopSpacing ℓ_conf M₁ m ≤ t₀)
    (hhigh : R + twoLoopSpacing ℓ_conf M₁ m <
      ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m) :
    Continuous (rungStress F ℓ_conf M₁ K m x) ∧
      ReadsUpperHalf (2 ^ K m * dyadicConfBase M₁ m) (rungStress F ℓ_conf M₁ K m x) := by
  have hM₀ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha : 0 < twoLoopSpacing ℓ_conf M₁ m := (twoLoopSpacing_properties hℓ hM₀).1 m
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hcont : ∀ y, Continuous (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m *
        plaqStressTensorField F.wilsonPlaq 0 0 y U) :=
    fun y ↦ continuous_const.mul (continuous_plaqStressTensorField hs 0 0 y)
  have hN0 : cube4 (twoLoopTorusSide M₁ K m) 0 = 2 * (2 ^ K m * dyadicConfBase M₁ m) := rfl
  have hlow' : ((1 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ t₀ := by
    rw [Nat.cast_one, one_mul]
    exact hlow
  have hhigh' : R + ((1 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m <
      ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
    rw [Nat.cast_one, one_mul]
    exact hhigh
  refine ⟨continuous_smeared _ _ _ hcont x.1, ?_⟩
  exact readsUpperHalf_smeared hN0 ha _ 1
    (fun y U V h ↦ congrArg
      (fun t : ℝ ↦ canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m * t)
      (plaqStressTensorField_local F.wilsonPlaq 0 0 y U V h)) hR hbdd hpos hlow' hhigh'

/-- The reflected pairing of the smeared stress field of a symbol with itself at the rung
    `m`. -/
def rungStressPairing {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (x : Sym) (m : ℕ) : ℝ :=
  reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
    (rungStress F ℓ_conf M₁ K m x) (rungStress F ℓ_conf M₁ K m x)

/-- The third cumulant of the reflected pair of the smeared cube fields of two symbols with
    the smeared stress field of a third symbol, at the rung `m`. -/
def rungStressThird {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (x₀ x₁ x₂ : Sym)
    (m : ℕ) : ℝ :=
  reflCumulant3 F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
    (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₁)
    (rungStress F ℓ_conf M₁ K m x₂)

/-- **The three-point floor with the stress field of a third symbol.** At a rung of the
    two-loop schedule, with `A`, `B` the smeared rescaled cube fields of two symbols and `D`
    the smeared stress field of a third symbol supported in a ball of radius `R` at times at
    least `t₀`: the floor holds with the constant `δ` whenever `⟨D, D⟩ > 0` and
    `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩` is at most the square of the third cumulant
    of the reflected pair with `D`. -/
theorem reflectedThreePointFloorAt_of_stress_third {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (x₀ x₁ x₂ : Sym) {R t₀ : ℝ} (hR : 0 < R)
    (hbdd₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → t₀ ≤ v 0)
    (hlow : twoLoopSpacing ℓ_conf M₁ m ≤ t₀)
    (hhigh : R + twoLoopSpacing ℓ_conf M₁ m <
      ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m)
    (hDpos : 0 < rungStressPairing F ℓ_conf M₁ K β_sc x₂ m) {δ : ℝ}
    (h3 : (δ + rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₁ m +
          rungPairing F ℓ_conf M₁ K β_sc x₀ x₁ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₀ m) *
        rungStressPairing F ℓ_conf M₁ K β_sc x₂ m ≤
      rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m ^ 2) :
    ReflectedThreePointFloorAt F ℓ_conf M₁ K β_sc x₀ x₁ δ m := by
  obtain ⟨hD, hDs⟩ := rungStress_facts F hℓ M₁ K m x₂ hR hbdd₂ hpos₂ hlow hhigh
  exact ⟨rungStress F ℓ_conf M₁ K m x₂, hD, hDs, hDpos, h3⟩

/-- **The three-point floor from the dial of the stress field.** If `g'` is the derivative at
    `lam = 0` of the covariance of `A ∘ θ` and `B ∘ θ` under the Wilson mean tilted by
    `exp (lam D)`, `D` the smeared stress field of a third symbol, the floor holds with the
    constant `δ` whenever `⟨D, D⟩ > 0` and
    `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩ ≤ g'²`. -/
theorem reflectedThreePointFloorAt_of_stress_dial_slope {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (x₀ x₁ x₂ : Sym) {R t₀ : ℝ} (hR : 0 < R)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → t₀ ≤ v 0)
    (hlow : twoLoopSpacing ℓ_conf M₁ m ≤ t₀)
    (hhigh : R + twoLoopSpacing ℓ_conf M₁ m <
      ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m)
    {g' : ℝ}
    (hg : HasDerivAt
      (fun lam : ℝ ↦ dialCov F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (rungStress F ℓ_conf M₁ K m x₂) lam
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U))
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U))) g' 0)
    (hDpos : 0 < rungStressPairing F ℓ_conf M₁ K β_sc x₂ m) {δ : ℝ}
    (h3 : (δ + rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₁ m +
          rungPairing F ℓ_conf M₁ K β_sc x₀ x₁ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₀ m) *
        rungStressPairing F ℓ_conf M₁ K β_sc x₂ m ≤ g' ^ 2) :
    ReflectedThreePointFloorAt F ℓ_conf M₁ K β_sc x₀ x₁ δ m := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs_conj : ∀ g u : G, F.wilsonPlaq (g * u * g⁻¹) = F.wilsonPlaq u :=
    fun g u ↦ charPlaq_conj G F.rep g u
  have hs_inv : ∀ u : G, F.wilsonPlaq u⁻¹ = F.wilsonPlaq u := fun u ↦ charPlaq_inv G F.rep u
  obtain ⟨hA, -, hA0⟩ :=
    rungSmeared_facts F hℓ M₁ K β_sc m x₀ hR hbdd₀ hpos₀ hlow hhigh
  obtain ⟨hB, -, hB0⟩ :=
    rungSmeared_facts F hℓ M₁ K β_sc m x₁ hR hbdd₁ hpos₁ hlow hhigh
  obtain ⟨hD, -⟩ := rungStress_facts F hℓ M₁ K m x₂ hR hbdd₂ hpos₂ hlow hhigh
  have hval := (hasDerivAt_dialCov_reflected_pair hs hs_conj hs_inv (β_sc m)
    (cube4 (twoLoopTorusSide M₁ K m)) hA hB hD hA0 hB0).unique hg
  rw [← hval] at h3
  exact reflectedThreePointFloorAt_of_stress_third F hℓ M₁ K β_sc m x₀ x₁ x₂ hR hbdd₂ hpos₂
    hlow hhigh hDpos h3

/-- **The three-point floor at the large rungs from the excess of the third cumulant with the
    stress field.** If at every large rung `⟨D, D⟩ > 0` and
    `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩` is at most the square of the third cumulant
    of the reflected pair with `D`, the floor holds with the constant `δ` at every large
    rung. -/
theorem eventually_floor_of_stress_excess {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (x₀ x₁ x₂ : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → t₀ ≤ v 0)
    (hRℓ : R < ℓ_conf) {δ : ℝ}
    (hex : ∀ᶠ m : ℕ in atTop, 0 < rungStressPairing F ℓ_conf M₁ K β_sc x₂ m ∧
      (δ + rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₁ m +
          rungPairing F ℓ_conf M₁ K β_sc x₀ x₁ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₀ m) *
        rungStressPairing F ℓ_conf M₁ K β_sc x₂ m ≤
      rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m ^ 2) :
    ∀ᶠ m : ℕ in atTop, ReflectedThreePointFloorAt F ℓ_conf M₁ K β_sc x₀ x₁ δ m := by
  filter_upwards [hex, eventually_rung_fits hℓ M₁ K ht₀ hRℓ] with m hm hfit
  exact reflectedThreePointFloorAt_of_stress_third F hℓ M₁ K β_sc m x₀ x₁ x₂ hR hbdd₂ hpos₂
    hfit.1 hfit.2 hm.1 hm.2

/-- **The last conjunct of the second premise from the excess of the third cumulant with the
    stress field.** For two symbols supported in a ball of a radius `R < ℓ_conf` at times at
    least `t₀ > 0`, at a positive distance from each other, a third symbol supported in the
    same ball at times at least `t₀`, and `δ₄ > 0`: if at every large rung `⟨D, D⟩ > 0` and
    `(δ₄ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩` is at most the square of the third cumulant
    of the reflected pair with the stress field `D` of the third symbol, there are a separated
    test quadruple and a positive constant with the four-point lower bound at every large
    rung. -/
theorem exists_fourPointClause_of_stress_excess {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (x₀ x₁ x₂ : Sym) {R t₀ δ₀₁ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    (hRℓ : R < ℓ_conf) {δ₄ : ℝ} (hδ₄ : 0 < δ₄)
    (hex : ∀ᶠ m : ℕ in atTop, 0 < rungStressPairing F ℓ_conf M₁ K β_sc x₂ m ∧
      (δ₄ + rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₁ m +
          rungPairing F ℓ_conf M₁ K β_sc x₀ x₁ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₀ m) *
        rungStressPairing F ℓ_conf M₁ K β_sc x₂ m ≤
      rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m ^ 2) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ : ℝ), 0 < δ ∧
      ∀ᶠ m : ℕ in atTop,
        δ ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) β_sc
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ :=
  exists_fourPointClause_of_reflected_three_point_floor F hℓ M₁ K β_sc x₀ x₁ hR ht₀ hδ₀₁
    hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁ hRℓ hδ₄
    (eventually_floor_of_stress_excess F hℓ M₁ K β_sc x₀ x₁ x₂ hR ht₀ hbdd₂ hpos₂ hRℓ hex)

/-- **The last conjunct of the second premise from six limits.** If along the schedule the
    reflected pairings of the two smeared cube fields tend to `a`, `b`, `c`, `c'`, the
    reflected pairing of the smeared stress field of the third symbol tends to `e > 0` and the
    third cumulant of the reflected pair with the stress field tends to `k`, with
    `e (a b + c c') < k²`, there are a separated test quadruple and a positive constant with
    the four-point lower bound at every large rung. -/
theorem exists_fourPointClause_of_stress_limits {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (x₀ x₁ x₂ : Sym) {R t₀ δ₀₁ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₂ : ∀ v : Spacetime4, x₂.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    (hRℓ : R < ℓ_conf) {a b c c' e k : ℝ}
    (hAA : Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₀ x₀) atTop (𝓝 a))
    (hBB : Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₁ x₁) atTop (𝓝 b))
    (hAB : Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₀ x₁) atTop (𝓝 c))
    (hBA : Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₁ x₀) atTop (𝓝 c'))
    (hDD : Tendsto (rungStressPairing F ℓ_conf M₁ K β_sc x₂) atTop (𝓝 e))
    (h3 : Tendsto (rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂) atTop (𝓝 k))
    (he : 0 < e) (hk : e * (a * b + c * c') < k ^ 2) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ : ℝ), 0 < δ ∧
      ∀ᶠ m : ℕ in atTop,
        δ ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) β_sc
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ := by
  have h2e : (0 : ℝ) < 2 * e := mul_pos (by norm_num) he
  have hδ₄ : 0 < (k ^ 2 - e * (a * b + c * c')) / (2 * e) := div_pos (by linarith) h2e
  have hδe : (k ^ 2 - e * (a * b + c * c')) / (2 * e) * e =
      (k ^ 2 - e * (a * b + c * c')) / 2 := by
    rw [div_mul_eq_mul_div, div_eq_div_iff h2e.ne' (by norm_num)]
    ring
  have hL : Tendsto (fun m : ℕ ↦
      ((k ^ 2 - e * (a * b + c * c')) / (2 * e) +
          rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₁ m +
          rungPairing F ℓ_conf M₁ K β_sc x₀ x₁ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₀ m) *
        rungStressPairing F ℓ_conf M₁ K β_sc x₂ m) atTop
      (𝓝 (((k ^ 2 - e * (a * b + c * c')) / (2 * e) + a * b + c * c') * e)) :=
    ((tendsto_const_nhds.add (hAA.mul hBB)).add (hAB.mul hBA)).mul hDD
  have hRt : Tendsto (fun m : ℕ ↦ rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m ^ 2) atTop
      (𝓝 (k ^ 2)) := h3.pow 2
  have hlt : ((k ^ 2 - e * (a * b + c * c')) / (2 * e) + a * b + c * c') * e < k ^ 2 := by
    have e1 : ((k ^ 2 - e * (a * b + c * c')) / (2 * e) + a * b + c * c') * e =
        (k ^ 2 - e * (a * b + c * c')) / (2 * e) * e + e * (a * b + c * c') := by ring
    rw [e1, hδe]
    linarith
  have hev := hL.eventually_lt hRt hlt
  have hpos := hDD.eventually (eventually_gt_nhds he)
  refine exists_fourPointClause_of_stress_excess F hℓ M₁ K β_sc x₀ x₁ x₂ hR ht₀ hδ₀₁
    hbdd₀ hbdd₁ hbdd₂ hpos₀ hpos₁ hpos₂ hsep₀₁ hRℓ hδ₄ ?_
  filter_upwards [hev, hpos] with m h1 h2
  exact ⟨h2, h1.le⟩

end Reflected

/-! ## Section 3. The stress field of a cube as a signed sum over its faces -/

section Faces

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
  (sum_plane p01 p02 p03 p12 p13 p23)

theorem sg0_p01 : sg0 p01 = 1 := ite_eq_left (by decide)

theorem sg0_p02 : sg0 p02 = 1 := ite_eq_left (by decide)

theorem sg0_p03 : sg0 p03 = 1 := ite_eq_left (by decide)

theorem sg0_p12 : sg0 p12 = -1 := ite_eq_right (by decide)

theorem sg0_p13 : sg0 p13 = -1 := ite_eq_right (by decide)

theorem sg0_p23 : sg0 p23 = -1 := ite_eq_right (by decide)

/-- The sum of the plaquette function over the four faces of a cube in one plane. -/
def planeFaces {G : Type*} [Group G] (s : G → ℝ) {N : Fin 4 → ℕ} (x : Site4D N)
    (U : Link4D N → G) (pq : Plane) : ℝ :=
  ∑ f : { η : Fin 4 → Bool // η pq.1.1 = false ∧ η pq.1.2 = false },
    s (plaquetteHolonomy4D U (cubeShiftSite x f.1, pq))

/-- A sum over the six planes of a weight of the plane times the sum over the four faces of
    the plane is the sum over the twenty-four faces of the cube with the weight of their
    plane. -/
theorem sum_plane_mul_planeFaces {G : Type*} [Group G] (s : G → ℝ) {N : Fin 4 → ℕ}
    (x : Site4D N) (U : Link4D N → G) (c : Plane → ℝ) :
    ∑ pq : Plane, c pq * planeFaces s x U pq =
      ∑ cf : CubeFace4D,
        c cf.1.2 * s (plaquetteHolonomy4D U (cubeShiftSite x cf.1.1, cf.1.2)) := by
  let ceqv : (Σ pq : Plane, { η : Fin 4 → Bool // η pq.1.1 = false ∧ η pq.1.2 = false }) ≃
      CubeFace4D := {
    toFun := fun p ↦ ⟨(p.2.1, p.1), p.2.2⟩
    invFun := fun cf ↦ ⟨cf.1.2, ⟨cf.1.1, cf.2⟩⟩
    left_inv := fun ⟨_, _, _⟩ ↦ rfl
    right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [← ceqv.sum_comp]
  have h1 : ∀ pq : Plane, c pq * planeFaces s x U pq =
      ∑ f : { η : Fin 4 → Bool // η pq.1.1 = false ∧ η pq.1.2 = false },
        c pq * s (plaquetteHolonomy4D U (cubeShiftSite x f.1, pq)) := fun pq ↦
    Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl fun pq _ ↦ h1 pq]
  exact (Fintype.sum_sigma (f := fun p : (Σ pq : Plane,
      { η : Fin 4 → Bool // η pq.1.1 = false ∧ η pq.1.2 = false }) ↦
    c p.1 * s (plaquetteHolonomy4D U (cubeShiftSite x p.2.1, p.1)))).symm

/-- **The component `0 0` of the stress field in plane averages**: half of the sum of the three
    plane averages of the cube through the axis `0`, less half of the sum of the three
    others. -/
theorem stress00_eq_half {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    plaqStressTensorField s 0 0 x U =
      (1 / 2 : ℝ) * (cubePlanePlaqAvg s x U 0 1 + cubePlanePlaqAvg s x U 0 2 +
        cubePlanePlaqAvg s x U 0 3 - cubePlanePlaqAvg s x U 1 2 -
        cubePlanePlaqAvg s x U 1 3 - cubePlanePlaqAvg s x U 2 3) := by
  have hsym := cubePlanePlaqAvg_symm s hs_inv x U
  simp only [plaqStressTensorField, ↓reduceIte, Fin.sum_univ_four, cubePlanePlaqAvg_diag,
    hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2]
  ring

/-- **The component `0 0` of the stress field in faces**: `1 / (8 s 1)` times the sum over the
    twenty-four faces of the cube of the plaquette function with the sign of the plane of the
    face. -/
theorem stress00_eq_faces {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    plaqStressTensorField s 0 0 x U =
      (∑ cf : CubeFace4D, sg0 cf.1.2 *
        s (plaquetteHolonomy4D U (cubeShiftSite x cf.1.1, cf.1.2))) / (8 * s 1) := by
  have h01 : cubePlanePlaqAvg s x U 0 1 = planeFaces s x U p01 / (4 * s 1) :=
    cubePlanePlaqAvg_eq_four_faces s hs_conj x U (by decide)
  have h02 : cubePlanePlaqAvg s x U 0 2 = planeFaces s x U p02 / (4 * s 1) :=
    cubePlanePlaqAvg_eq_four_faces s hs_conj x U (by decide)
  have h03 : cubePlanePlaqAvg s x U 0 3 = planeFaces s x U p03 / (4 * s 1) :=
    cubePlanePlaqAvg_eq_four_faces s hs_conj x U (by decide)
  have h12 : cubePlanePlaqAvg s x U 1 2 = planeFaces s x U p12 / (4 * s 1) :=
    cubePlanePlaqAvg_eq_four_faces s hs_conj x U (by decide)
  have h13 : cubePlanePlaqAvg s x U 1 3 = planeFaces s x U p13 / (4 * s 1) :=
    cubePlanePlaqAvg_eq_four_faces s hs_conj x U (by decide)
  have h23 : cubePlanePlaqAvg s x U 2 3 = planeFaces s x U p23 / (4 * s 1) :=
    cubePlanePlaqAvg_eq_four_faces s hs_conj x U (by decide)
  have hsum := sum_plane_mul_planeFaces s x U sg0
  rw [sum_plane, sg0_p01, sg0_p02, sg0_p03, sg0_p12, sg0_p13, sg0_p23] at hsum
  rw [stress00_eq_half s hs_inv x U, h01, h02, h03, h12, h13, h23, ← hsum]
  ring

end Faces

/-! ## Section 4. The kernel of a stress cube and two cubes on the axis -/

section Kernel

open Aperanton.ContinuumO4Restoration4D (CubeFace4D card_cubeFace4D)
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (offset)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry)
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
open Aperanton.EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
open Aperanton.LimitOfTheSecondDifferencesOfTheGreenFunctionOfZ4AtLargeDistance4D
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
open Aperanton.ThirdCumulantOfThreeWilsonCubesOnThePowerWindow4D (cubeFace tri planeKernel)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
open scoped Real

/-- A product of three factors, each within `η ≤ 1` of a number of size at most `4`, is within
    `61 η` of the product of the three numbers. -/
theorem prod_three_near {a₁ a₂ a₃ b₁ b₂ b₃ η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (h₁ : |a₁ - b₁| ≤ η) (h₂ : |a₂ - b₂| ≤ η) (h₃ : |a₃ - b₃| ≤ η)
    (k₁ : |b₁| ≤ 4) (k₂ : |b₂| ≤ 4) (k₃ : |b₃| ≤ 4) :
    |a₁ * a₂ * a₃ - b₁ * b₂ * b₃| ≤ 61 * η := by
  have h12 := abs_mul_sub_mul_le h₁ h₂ k₁ k₂
  have b12 : |b₁ * b₂| ≤ 16 := by
    rw [abs_mul]
    calc |b₁| * |b₂| ≤ 4 * 4 := mul_le_mul k₁ k₂ (abs_nonneg _) (by norm_num)
      _ = 16 := by norm_num
  have h := abs_mul_sub_mul_le h12 h₃ b12 k₃
  refine h.trans ?_
  nlinarith [mul_nonneg hη (sub_nonneg.mpr hη1),
    mul_nonneg (mul_nonneg hη hη) (sub_nonneg.mpr hη1), mul_nonneg hη hη]

/-- A sum over three faces of a function of their planes. -/
theorem sum_cubeFace3 (G : Plane → Plane → Plane → ℝ) :
    ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ u : CubeFace4D, G p.1.2 q.1.2 u.1.2 =
      64 * ∑ a : Plane, ∑ b : Plane, ∑ c : Plane, G a b c := by
  have h1 : ∀ a b : Plane, ∑ u : CubeFace4D, G a b u.1.2 = 4 * ∑ c : Plane, G a b c :=
    fun a b => sum_cubeFace fun c => G a b c
  have h2 : ∀ a : Plane, ∑ q : CubeFace4D, 4 * ∑ c : Plane, G a q.1.2 c =
      4 * ∑ b : Plane, 4 * ∑ c : Plane, G a b c :=
    fun a => sum_cubeFace fun b => 4 * ∑ c : Plane, G a b c
  have h3 : ∑ p : CubeFace4D, 4 * ∑ b : Plane, 4 * ∑ c : Plane, G p.1.2 b c =
      4 * ∑ a : Plane, 4 * ∑ b : Plane, 4 * ∑ c : Plane, G a b c :=
    sum_cubeFace fun a => 4 * ∑ b : Plane, 4 * ∑ c : Plane, G a b c
  simp only [h1]
  simp only [h2]
  rw [h3]
  simp only [← Finset.mul_sum]
  ring

/-- The triangle of a matrix that vanishes off the diagonal, with a weight on the first
    plane. -/
theorem tri_diag {n : Plane → Plane → ℝ} (hn : ∀ a b : Plane, a ≠ b → n a b = 0)
    (w : Plane → ℝ) (a : Plane) :
    ∑ b : Plane, ∑ c : Plane, w a * (n a b * n b c * n c a) = w a * n a a ^ 3 := by
  have h1 : ∀ b : Plane, ∑ c : Plane, w a * (n a b * n b c * n c a) =
      w a * (n a b * n b a * n a a) := fun b =>
    Finset.sum_eq_single a
      (fun c _ hc => by
        rw [hn c a hc]
        ring)
      (fun h => absurd (Finset.mem_univ a) h)
  have h2 : ∑ b : Plane, w a * (n a b * n b a * n a a) = w a * (n a a * n a a * n a a) :=
    Finset.sum_eq_single a
      (fun b _ hb => by
        rw [hn a b (Ne.symm hb)]
        ring)
      (fun h => absurd (Finset.mem_univ a) h)
  simp only [h1, h2]
  ring

set_option linter.unusedSimpArgs false in
/-- The limit numerators on the axis: `-4` on the three planes through the axis `0`, `4` on the
    three others. -/
theorem pn0_diag_vals : pn0 p01 p01 = -4 ∧ pn0 p02 p02 = -4 ∧ pn0 p03 p03 = -4 ∧
    pn0 p12 p12 = 4 ∧ pn0 p13 p13 = 4 ∧ pn0 p23 p23 = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [pn0, tt0, p01, p02, p03, p12, p13, p23, kr_self, kr_01, kr_02, kr_03,
      kr_10, kr_12, kr_13, kr_20, kr_21, kr_23, kr_30, kr_31, kr_32]
     norm_num)

/-- Without a sign the cubes of the limit numerators on the axis sum to zero over the
    planes. -/
theorem sum_pn0_cube : ∑ a : Plane, pn0 a a ^ 3 = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pn0_diag_vals
  rw [sum_plane, h1, h2, h3, h4, h5, h6]
  norm_num

/-- With the sign of the stress field the cubes of the limit numerators on the axis sum to
    `-384`. -/
theorem sum_sg0_pn0_cube : ∑ a : Plane, sg0 a * pn0 a a ^ 3 = -384 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pn0_diag_vals
  rw [sum_plane, sg0_p01, sg0_p02, sg0_p03, sg0_p12, sg0_p13, sg0_p23, h1, h2, h3, h4, h5, h6]
  norm_num

/-- The signed triangle of the limit numerators over three faces. -/
theorem stress_main_cycle :
    ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ u : CubeFace4D,
      sg0 p.1.2 * (pn0 p.1.2 q.1.2 * pn0 q.1.2 u.1.2 * pn0 u.1.2 p.1.2) = -24576 := by
  have h0 := sum_cubeFace3 (fun a b c : Plane => sg0 a * (pn0 a b * pn0 b c * pn0 c a))
  have h1 : ∑ a : Plane, ∑ b : Plane, ∑ c : Plane,
      sg0 a * (pn0 a b * pn0 b c * pn0 c a) = -384 := by
    rw [Finset.sum_congr rfl fun a _ => tri_diag (n := pn0) (fun a b h => pn0_off h) sg0 a]
    exact sum_sg0_pn0_cube
  rw [h1] at h0
  exact h0.trans (by norm_num)

theorem sum_add_const3 (G : CubeFace4D → CubeFace4D → CubeFace4D → ℝ) (c : ℝ) :
    ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ u : CubeFace4D, (G p q u + c) =
      (∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ u : CubeFace4D, G p q u) + 13824 * c := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_cubeFace4D,
    nsmul_eq_mul]
  push_cast
  ring

/-- A sum over three faces from above: each term within `61 η` of a term of a sum equal to
    `-24576`. -/
theorem sum3_upper {A N : CubeFace4D → CubeFace4D → CubeFace4D → ℝ} {η : ℝ}
    (hmain : ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ u : CubeFace4D, N p q u = -24576)
    (hterm : ∀ p q u : CubeFace4D, |A p q u - N p q u| ≤ 61 * η) :
    ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ u : CubeFace4D, A p q u ≤
      -24576 + 13824 * (61 * η) := by
  have e := sum_add_const3 N (61 * η)
  rw [hmain] at e
  rw [← e]
  exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
    Finset.sum_le_sum fun u _ => by
      linarith [(abs_le.mp (hterm p q u)).2]

/-- The signed triangle of three families of numbers within `η` of the limit numerators. -/
theorem stress_cycle_upper {F₁ F₂ F₃ : CubeFace4D → CubeFace4D → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hη1 : η ≤ 1)
    (h₁ : ∀ q p : CubeFace4D, |F₁ q p - pn0 q.1.2 p.1.2| ≤ η)
    (h₂ : ∀ q p : CubeFace4D, |F₂ q p - pn0 q.1.2 p.1.2| ≤ η)
    (h₃ : ∀ q p : CubeFace4D, |F₃ q p - pn0 q.1.2 p.1.2| ≤ η) :
    ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ u : CubeFace4D,
        sg0 p.1.2 * (F₁ p q * F₂ q u * F₃ u p) ≤ -24576 + 13824 * (61 * η) :=
  sum3_upper (A := fun p q u => sg0 p.1.2 * (F₁ p q * F₂ q u * F₃ u p))
    (N := fun p q u => sg0 p.1.2 * (pn0 p.1.2 q.1.2 * pn0 q.1.2 u.1.2 * pn0 u.1.2 p.1.2))
    stress_main_cycle
    (fun p q u => by
      have e : sg0 p.1.2 * (F₁ p q * F₂ q u * F₃ u p) -
          sg0 p.1.2 * (pn0 p.1.2 q.1.2 * pn0 q.1.2 u.1.2 * pn0 u.1.2 p.1.2) =
          sg0 p.1.2 * (F₁ p q * F₂ q u * F₃ u p -
            pn0 p.1.2 q.1.2 * pn0 q.1.2 u.1.2 * pn0 u.1.2 p.1.2) := by ring
      rw [e, abs_mul, abs_sg0, one_mul]
      exact prod_three_near hη hη1 (h₁ p q) (h₂ q u) (h₃ u p) (abs_pn0_le _ _)
        (abs_pn0_le _ _) (abs_pn0_le _ _))

/-- THE ENTRIES ON THE AXIS AT BOTH SIGNS. For every `η > 0` there is `R` such that at every
    position `n` of the axis with `|n| ≥ R` every scaled entry is within `η` of its limit
    numerator. -/
theorem axis_entry_abs {η : ℝ} (hη : 0 < η) :
    ∃ R : ℕ, ∀ n : ℤ, R ≤ n.natAbs → ∀ q p : CubeFace4D,
      |fe n q p - pn0 q.1.2 p.1.2| ≤ η := by
  have hpi : (0 : ℝ) < 4 * π ^ 2 := by positivity
  obtain ⟨R, hR⟩ := entry_near_pim (div_pos hη hpi)
  refine ⟨R + 1, fun n hn q p => ?_⟩
  have hnz : n ≠ 0 := by omega
  have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hnz
  have hinf : R ≤ infNormZ4 (ax n) := by
    rw [infNorm_ax]
    omega
  have h := hR (ax n) hinf q p
  rw [normSq_ax, pim_ax hn0] at h
  have e : 4 * π ^ 2 * (n : ℝ) ^ 4 * entry (ax n) q p - pn0 q.1.2 p.1.2 =
      (((n : ℝ) ^ 2) ^ 2 * entry (ax n) q p - pn0 q.1.2 p.1.2 / (4 * π ^ 2)) *
        (4 * π ^ 2) := by
    rw [sub_mul, div_mul_cancel₀ _ hpi.ne']
    ring
  unfold fe
  rw [e, abs_mul, abs_of_pos hpi]
  calc |((n : ℝ) ^ 2) ^ 2 * entry (ax n) q p - pn0 q.1.2 p.1.2 / (4 * π ^ 2)| * (4 * π ^ 2)
      ≤ η / (4 * π ^ 2) * (4 * π ^ 2) := mul_le_mul_of_nonneg_right h hpi.le
    _ = η := div_mul_cancel₀ _ hpi.ne'

/-- **The kernel of a stress cube and two cubes**: the signed sum over the faces of the first
    cube of the kernels of one face and two cubes, with the weight `1 / 16` of the stress
    field of SU(2) in faces. -/
def stressKernel (x₁ x₂ x₃ : SiteZ4) : ℝ :=
  (16 : ℝ)⁻¹ * ∑ p : CubeFace4D, sg0 p.1.2 * planeKernel (cubeFace x₁ p) x₂ x₃

/-- The kernel of a stress cube and two cubes as a signed sum over three faces of the
    triangles of the entries of the lattice projection. -/
theorem stressKernel_eq (x₁ x₂ x₃ : SiteZ4) :
    stressKernel x₁ x₂ x₃ = -(3 / 36864 : ℝ) *
      ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ u : CubeFace4D,
        sg0 p.1.2 * (entry (x₂ - x₁) p q * entry (x₃ - x₂) q u * entry (x₁ - x₃) u p) := by
  unfold stressKernel planeKernel
  simp only [tri, proj_faces]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun u _ => ?_
  ring

/-- The kernel at three positions of the axis through the scaled entries. -/
theorem stressKernel_axis (n₁ n₂ n₃ : ℤ) :
    (4 * π ^ 2) ^ 3 *
        (((n₂ - n₁ : ℤ) : ℝ) * ((n₃ - n₂ : ℤ) : ℝ) * ((n₁ - n₃ : ℤ) : ℝ)) ^ 4 *
        stressKernel (ax n₁) (ax n₂) (ax n₃) =
      -(3 / 36864 : ℝ) * ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ u : CubeFace4D,
        sg0 p.1.2 * (fe (n₂ - n₁) p q * fe (n₃ - n₂) q u * fe (n₁ - n₃) u p) := by
  rw [stressKernel_eq, ax_sub, ax_sub, ax_sub]
  simp only [fe, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun u _ => ?_
  ring

/-- The floor of the kernel of a stress cube and two cubes on the axis. -/
def stressFloor : ℝ := 3 / 36864 * (23000 / (4 * π ^ 2) ^ 3)

theorem stressFloor_pos : 0 < stressFloor := by
  unfold stressFloor
  positivity

/-- **THE KERNEL OF A STRESS CUBE AND TWO CUBES ON THE AXIS.** There is `R` such that for
    three positions of the axis `0` whose three differences are at least `R` in size, the
    fourth power of the product of the differences times the kernel is at least
    `stressFloor`. -/
theorem stress_axis_kernel : ∃ R : ℕ, ∀ n₁ n₂ n₃ : ℤ, R ≤ (n₂ - n₁).natAbs →
    R ≤ (n₃ - n₂).natAbs → R ≤ (n₁ - n₃).natAbs →
    stressFloor ≤
      (((n₂ - n₁ : ℤ) : ℝ) * ((n₃ - n₂ : ℤ) : ℝ) * ((n₁ - n₃ : ℤ) : ℝ)) ^ 4 *
        stressKernel (ax n₁) (ax n₂) (ax n₃) := by
  obtain ⟨R, hR⟩ := axis_entry_abs (η := 1 / 1000) (by norm_num)
  refine ⟨R, fun n₁ n₂ n₃ h12 h23 h31 => ?_⟩
  have hpi : (0 : ℝ) < (4 * π ^ 2) ^ 3 := by positivity
  have hsum := stress_cycle_upper (η := 1 / 1000) (by norm_num) (by norm_num)
    (hR (n₂ - n₁) h12) (hR (n₃ - n₂) h23) (hR (n₁ - n₃) h31)
  have hK : 3 / 36864 * 23000 ≤ (4 * π ^ 2) ^ 3 *
      (((n₂ - n₁ : ℤ) : ℝ) * ((n₃ - n₂ : ℤ) : ℝ) * ((n₁ - n₃ : ℤ) : ℝ)) ^ 4 *
      stressKernel (ax n₁) (ax n₂) (ax n₃) := by
    rw [stressKernel_axis n₁ n₂ n₃]
    linarith [hsum]
  have hfin : stressFloor = 3 / 36864 * 23000 / (4 * π ^ 2) ^ 3 := by
    unfold stressFloor
    ring
  rw [hfin, div_le_iff₀ hpi]
  calc 3 / 36864 * 23000 ≤ (4 * π ^ 2) ^ 3 *
        (((n₂ - n₁ : ℤ) : ℝ) * ((n₃ - n₂ : ℤ) : ℝ) * ((n₁ - n₃ : ℤ) : ℝ)) ^ 4 *
        stressKernel (ax n₁) (ax n₂) (ax n₃) := hK
    _ = (((n₂ - n₁ : ℤ) : ℝ) * ((n₃ - n₂ : ℤ) : ℝ) * ((n₁ - n₃ : ℤ) : ℝ)) ^ 4 *
        stressKernel (ax n₁) (ax n₂) (ax n₃) * (4 * π ^ 2) ^ 3 := by ring

end Kernel

/-! ## Section 5. Two cubes and a stress cube under Wilson's weight, SU(2) -/

section Law

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D

open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.AnnulusMeanSecondMomentBound4D

open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D hiding remainder

open Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
open Aperanton.WeitzenbockLatticeGreenTent4D

open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D

open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D hiding outer
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
open Aperanton.WickEstimateForThreeWilsonPlaquettesInAnAxialChart4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (Face Plane basis globalProj basis_bound global_norm basis_norm)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
  (liftFace freeError free_pair planeTile tile_moved)
open Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D (source_at_sum)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (tile_at)
open Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D

open Aperanton.ThirdCumulantOfThreeWilsonCubesOnThePowerWindow4D
open Aperanton.GaugeCurvatureDualAndStress4D (plaqStressTensorField)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (ax infNorm_ax)

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "S" => Site4D N

/-- A constant times a signed sum of differences. -/
theorem signed_sum_sub {ι : Type*} (t : Finset ι) (c b : ℝ) (σ W K : ι → ℝ) :
    b * (c * ∑ i ∈ t, σ i * W i) - c * ∑ i ∈ t, σ i * K i =
      c * ∑ i ∈ t, σ i * (b * W i - K i) := by
  have h : ∑ i ∈ t, σ i * (b * W i - K i) =
      b * ∑ i ∈ t, σ i * W i - ∑ i ∈ t, σ i * K i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h]
  ring

omit [NeZero M] in
/-- The stress field of a cube of SU(2) in the traces of its faces. -/
theorem stress_eq_faces (z : S) (U : Ω) :
    plaqStressTensorField χ 0 0 z U =
      (16 : ℝ)⁻¹ * ∑ p : CubeFace4D, sg0 p.1.2 * face (tile z p) U := by
  have h1 : χ (1 : G₂) = 2 :=
    (Aperanton.CarrierSmallBallRate4D.charPlaq_one_dim su2FundRep).trans (by norm_num)
  rw [stress00_eq_faces χ (fun g u ↦ charPlaq_conj G₂ su2FundRep g u)
    (fun u ↦ charPlaq_inv G₂ su2FundRep u) z U, h1]
  change (∑ cf : CubeFace4D, sg0 cf.1.2 *
      χ (plaquetteHolonomy4D U (cubeShiftSite z cf.1.1, cf.1.2))) / (8 * 2) =
    (16 : ℝ)⁻¹ * ∑ p : CubeFace4D, sg0 p.1.2 *
      χ (plaquetteHolonomy4D U (cubeShiftSite z p.1.1, p.1.2))
  ring

/-- **The law of two cubes and a stress cube on the power window.** For `T ≥ 2`, an even side
    `M ≥ 16 T³⁶` and `β ≥ T³⁰⁰`: at all displacements of sup norm below `8 T`, `β³` times the
    third cumulant of the cube fields at `z + x₂`, `z + x₃` and the stress field `T₀₀` of the
    cube at `z + x₁` is within `3 tripleCost 1 6 1 1 / (8 T³)` of the kernel of a stress cube
    and two cubes. -/
theorem stress_cube_cube {β : ℝ} {m T : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (hT : 2 ≤ T)
    (hM : 16 * T ^ 36 ≤ M) (hb : (T : ℝ) ^ 300 ≤ β) (z : S) {x₁ x₂ x₃ : SiteZ4}
    (h₁ : infNormZ4 x₁ + 1 ≤ 8 * T) (h₂ : infNormZ4 x₂ + 1 ≤ 8 * T)
    (h₃ : infNormZ4 x₃ + 1 ≤ 8 * T) :
    (T : ℝ) ^ 3 * |β ^ 3 * wCum3 χ β N (plaqCubeCellField χ (atSite z x₂))
        (plaqCubeCellField χ (atSite z x₃)) (plaqStressTensorField χ 0 0 (atSite z x₁)) -
      stressKernel x₁ x₂ x₃| ≤ 3 * tripleCost 1 6 1 1 / 8 := by
  have hs : Continuous χ := continuous_charPlaq G₂ su2FundRep
  have hY : Continuous (plaqCubeCellField χ (atSite z x₂) : Ω → ℝ) :=
    (cube (atSite z x₂)).continuous
  have hZ : Continuous (plaqCubeCellField χ (atSite z x₃) : Ω → ℝ) :=
    (cube (atSite z x₃)).continuous
  obtain ⟨f, hfd⟩ : ∃ f : CubeFace4D → ℝ, f = fun p ↦
      β ^ 3 * wCum3 χ β N (face (liftFace z (cubeFace x₁ p)))
          (plaqCubeCellField χ (atSite z x₂)) (plaqCubeCellField χ (atSite z x₃)) -
        planeKernel (cubeFace x₁ p) x₂ x₃ := ⟨_, rfl⟩
  have hf : ∀ p : CubeFace4D, (T : ℝ) ^ 3 * |f p| ≤ tripleCost 1 6 1 1 / 4 := fun p ↦ by
    rw [hfd]
    exact all_face_cube_cube he hm hT hM hb z
      (cubeFace_mem (d := 4 * T) (by omega) p) h₂ h₃
  have hfun : (plaqStressTensorField χ 0 0 (atSite z x₁) : Ω → ℝ) =
      fun U ↦ (16 : ℝ)⁻¹ * ∑ p ∈ (Finset.univ : Finset CubeFace4D),
        sg0 p.1.2 * face (tile (atSite z x₁) p) U :=
    funext fun U ↦ stress_eq_faces (atSite z x₁) U
  have hterm : ∀ p : CubeFace4D,
      wCum3 χ β N (plaqCubeCellField χ (atSite z x₂)) (plaqCubeCellField χ (atSite z x₃))
          (fun U ↦ sg0 p.1.2 * face (tile (atSite z x₁) p) U) =
        sg0 p.1.2 * wCum3 χ β N (face (liftFace z (cubeFace x₁ p)))
          (plaqCubeCellField χ (atSite z x₂)) (plaqCubeCellField χ (atSite z x₃)) := by
    intro p
    rw [wCum3_const_mul_right hs β N hY hZ (face_cont (tile (atSite z x₁) p)) (sg0 p.1.2),
      wCum3_rotate χ β N (plaqCubeCellField χ (atSite z x₂))
        (plaqCubeCellField χ (atSite z x₃)) (face (tile (atSite z x₁) p)), tile_face]
  have e : β ^ 3 * wCum3 χ β N (plaqCubeCellField χ (atSite z x₂))
        (plaqCubeCellField χ (atSite z x₃)) (plaqStressTensorField χ 0 0 (atSite z x₁)) -
      stressKernel x₁ x₂ x₃ = (16 : ℝ)⁻¹ * ∑ p : CubeFace4D, sg0 p.1.2 * f p := by
    rw [hfun, wCum3_const_mul_sum_right hs β N hY hZ (16 : ℝ)⁻¹ Finset.univ
      (fun (p : CubeFace4D) (U : Ω) ↦ sg0 p.1.2 * face (tile (atSite z x₁) p) U)
      (fun p _ ↦ continuous_const.mul (face_cont _)),
      Finset.sum_congr rfl fun p _ ↦ hterm p, hfd]
    unfold stressKernel
    exact signed_sum_sub Finset.univ (16 : ℝ)⁻¹ (β ^ 3) (fun p : CubeFace4D ↦ sg0 p.1.2)
      (fun p ↦ wCum3 χ β N (face (liftFace z (cubeFace x₁ p)))
        (plaqCubeCellField χ (atSite z x₂)) (plaqCubeCellField χ (atSite z x₃)))
      (fun p ↦ planeKernel (cubeFace x₁ p) x₂ x₃)
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (16 : ℝ)⁻¹)]
  have hT3 : (0 : ℝ) ≤ (T : ℝ) ^ 3 := by positivity
  have hsum : (T : ℝ) ^ 3 * |∑ p : CubeFace4D, sg0 p.1.2 * f p| ≤
      24 * (tripleCost 1 6 1 1 / 4) := by
    calc (T : ℝ) ^ 3 * |∑ p : CubeFace4D, sg0 p.1.2 * f p|
        ≤ (T : ℝ) ^ 3 * ∑ p : CubeFace4D, |f p| := by
          refine mul_le_mul_of_nonneg_left ?_ hT3
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
          rw [abs_mul, abs_sg0, one_mul]
      _ = ∑ p : CubeFace4D, (T : ℝ) ^ 3 * |f p| := Finset.mul_sum _ _ _
      _ ≤ ∑ _p : CubeFace4D, tripleCost 1 6 1 1 / 4 := Finset.sum_le_sum fun p _ ↦ hf p
      _ = 24 * (tripleCost 1 6 1 1 / 4) := by
          rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
          norm_num
  calc (T : ℝ) ^ 3 * ((16 : ℝ)⁻¹ * |∑ p : CubeFace4D, sg0 p.1.2 * f p|)
      = (16 : ℝ)⁻¹ * ((T : ℝ) ^ 3 * |∑ p : CubeFace4D, sg0 p.1.2 * f p|) := by ring
    _ ≤ (16 : ℝ)⁻¹ * (24 * (tripleCost 1 6 1 1 / 4)) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 3 * tripleCost 1 6 1 1 / 8 := by ring

/-- **TWO CUBES AND A STRESS CUBE ON THE AXIS UNDER WILSON'S WEIGHT, SU(2).** For `T ≥ 2`, an
    even side `M ≥ 16 T³⁶`, `β ≥ T³⁰⁰`, three positions of the axis `0` of size below `8 T`
    with the kernel bound of `stress_axis_kernel`, and
    `3 tripleCost 1 6 1 1 D ≤ 4 stressFloor T³`, `D` the fourth power of the product of the
    three differences of the positions: `β³` times the third cumulant of the cube fields at
    the second and third positions and the stress field of the cube at the first is at least
    `stressFloor / (2 D)`. -/
theorem su2_axis_stress_third {β : ℝ} {m T : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (hT : 2 ≤ T)
    (hM : 16 * T ^ 36 ≤ M) (hb : (T : ℝ) ^ 300 ≤ β) (z : S) {n₁ n₂ n₃ : ℤ}
    (hb₁ : n₁.natAbs + 1 ≤ 8 * T) (hb₂ : n₂.natAbs + 1 ≤ 8 * T)
    (hb₃ : n₃.natAbs + 1 ≤ 8 * T)
    (hker : stressFloor ≤
      (((n₂ - n₁ : ℤ) : ℝ) * ((n₃ - n₂ : ℤ) : ℝ) * ((n₁ - n₃ : ℤ) : ℝ)) ^ 4 *
        stressKernel (ax n₁) (ax n₂) (ax n₃))
    (hwin : 3 * tripleCost 1 6 1 1 *
        (((n₂ - n₁ : ℤ) : ℝ) * ((n₃ - n₂ : ℤ) : ℝ) * ((n₁ - n₃ : ℤ) : ℝ)) ^ 4 ≤
      4 * stressFloor * (T : ℝ) ^ 3) :
    stressFloor /
        (2 * (((n₂ - n₁ : ℤ) : ℝ) * ((n₃ - n₂ : ℤ) : ℝ) * ((n₁ - n₃ : ℤ) : ℝ)) ^ 4) ≤
      β ^ 3 * wCum3 χ β N (plaqCubeCellField χ (atSite z (ax n₂)))
        (plaqCubeCellField χ (atSite z (ax n₃)))
        (plaqStressTensorField χ 0 0 (atSite z (ax n₁))) := by
  have h := stress_cube_cube he hm hT hM hb z (x₁ := ax n₁) (x₂ := ax n₂) (x₃ := ax n₃)
    (by rw [infNorm_ax]; exact hb₁) (by rw [infNorm_ax]; exact hb₂)
    (by rw [infNorm_ax]; exact hb₃)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D =
      (((n₂ - n₁ : ℤ) : ℝ) * ((n₃ - n₂ : ℤ) : ℝ) * ((n₁ - n₃ : ℤ) : ℝ)) ^ 4 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = β ^ 3 * wCum3 χ β N (plaqCubeCellField χ (atSite z (ax n₂)))
      (plaqCubeCellField χ (atSite z (ax n₃)))
      (plaqStressTensorField χ 0 0 (atSite z (ax n₁))) := ⟨_, rfl⟩
  obtain ⟨Kv, hKv⟩ : ∃ Kv : ℝ, Kv = stressKernel (ax n₁) (ax n₂) (ax n₃) := ⟨_, rfl⟩
  have hDnn : 0 ≤ D := by
    rw [hD]
    positivity
  rw [← hD, ← hKv] at hker
  rw [← hD] at hwin
  rw [← hX, ← hKv] at h
  rw [← hD, ← hX]
  have hDpos : 0 < D := by
    rcases hDnn.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, zero_mul] at hker
      exact absurd hker (not_le.mpr stressFloor_pos)
  have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT3 : (0 : ℝ) < (T : ℝ) ^ 3 := pow_pos hT0 3
  have h1 : Kv - X ≤ |X - Kv| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have h2 : (T : ℝ) ^ 3 * (Kv - X) ≤ 3 * tripleCost 1 6 1 1 / 8 :=
    (mul_le_mul_of_nonneg_left h1 hT3.le).trans h
  have h4 : D * ((T : ℝ) ^ 3 * (Kv - X)) ≤ D * (3 * tripleCost 1 6 1 1 / 8) :=
    mul_le_mul_of_nonneg_left h2 hDpos.le
  have h3 : (T : ℝ) ^ 3 * (D * (Kv - X)) ≤ (T : ℝ) ^ 3 * (stressFloor / 2) := by
    nlinarith [h4, hwin]
  have h5 : D * (Kv - X) ≤ stressFloor / 2 := le_of_mul_le_mul_left h3 hT3
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * D)]
  nlinarith [h5, hker]

end Law

end
end Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
