/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponentOfSU2AtTheScaleOfTheLattice4D
import Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
import Aperanton.Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D

/-!
# The floors of the reflected pairs of the pseudoscalar and stress fields of SU(2) from a carry

Namespace `Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's mean `ymExpect4D` of SU(2) on the tori of a two-loop schedule (`twoLoopTorusSide`,
`twoLoopSpacing`); the pseudoscalar field `plaqDualPseudoscalarField` and the component
`(0, 1)` of the stress field `plaqStressTensorField` (root 383); the two laws at the scale of
the lattice of the module before this one; the cells of a pair `cellGap` (root 2391); the
reflected pair `reflPairOffDiag` of a time-positive test function `TimePositiveSchwartz4D`;
the weld of root 946 from pointwise floors of the two pairs to conjuncts 41 and 42 of the
tower statement for the tuned tower `tunedHypercubicReflWiredTower4D` (root 846).

## What it holds

* `PairCarry θ S a side β cone`: THE CARRY OF A PAIR FROM BELOW WITHIN A FACTOR, AT ONE LEVEL.
  For a sequence `S m` of functions of two points: for every `T₀` there are a level `j` and a
  window `t ≥ T₀` with `16 t³⁶ ≤ side j` and `t³⁰⁰ ≤ β j` such that at all but finitely many
  rungs `m`, at every pair whose cells at the level `j` are between `t` and `8 t - 1` apart
  with their gap in `cone`: `S m x ≤ θ S j x`. Where `S j x ≤ 0` this is
  `-S m x ≥ θ (-S j x)`: a bound from one side, with any factor. `pairCarry_of_levels`: a carry
  with errors `η j → 0` along windows `t j → ∞` (the form of `TwoPointCarry`, root 2391), at
  pairs where `S j ≤ 0`, gives `PairCarry (1 / 2)`.
* `floor_of_level_and_carry`: if `S j ≤ -c` on a set of pairs and `S m ≤ θ S j` there at all
  large `m`, with `θ ≥ 0`, then `θ c ≤ -S m` there at all large `m`.
* `axisBump r`, `axisBump_support`: a test function supported in the cube of sup-radius
  `r / 64` about `(r / 2, 0, 0, 0)`; at every pair of the support of its reflected pair the
  second point less the first is within `r / 32` of `(r, 0, 0, 0)` in every coordinate.
* `cellGap_axis`: for `t ≥ 4` and `r = 3 (t + 1) a` the cells of such a pair at the spacing `a`
  are between `t` and `8 t - 1` apart, and their gap `n` is in the cone `15 |n|² ≤ 16 n₀²`.
* `su2_pseudoscalar_level`, `su2_offdiag_level`: ONE LEVEL OF SU(2). There is `T₀ ≥ 4` such
  that on an even torus of the side `M ≥ 16 t³⁶`, `t ≥ T₀`, `β ≥ t³⁰⁰`, at every spacing
  `a > 0` and every pair whose cells are between `t` and `8 t - 1` apart:

      a⁻⁸ ⟨P(x₀) P(x₁)⟩ ≤ -a⁻⁸ / (8 π⁴ (256 t²)⁴ β²),
      β² a⁻⁸ ⟨T₀₁(x₀) T₀₁(x₁)⟩ ≤ -3 a⁻⁸ / (32 π⁴ (256 t²)⁴)   (gap in the cone),

  with `P`, `T₀₁` the two fields at the cells of the two points. `su2_means_zero`: the two
  fields have mean zero at every site, every coupling and every side.
* `pseudoPair`, `stressPair`: the pairs at the rungs of a schedule, `a_m⁻⁸ ⟨P P⟩_m` and
  `β_m² a_m⁻⁸ ⟨T₀₁ T₀₁⟩_m`. `su2_pseudoscalar_floor_of_carry`, `su2_offdiag_floor_of_carry`:
  IF the pair has the carry `PairCarry θ` with a factor `θ > 0` along the schedule (for the
  stress component asked only at gaps in the cone), THEN there are a test function `B` and
  `c > 0` with
  `c ≤ -pair m x` at every pair of the support of the reflected pair of `B`, at all large `m`.
* `su2_tunedTower_floors_of_carries`: IF both pairs have the carry, each with a positive
  factor, along a two-loop schedule with positive couplings, THEN the statements of conjuncts
  41 and 42 of the tower statement
  hold for the tuned tower with the stress multiplier `β_m a_m⁻⁴`, the exponents
  `canonicalReflWiredPUV` and any sign function `kroneckerThetaSign higherEmbed`: positive
  floors of the reflected two-point functions of the centred pseudoscalar field and of the
  centred component `(0, 1)` of the stress field, at all large rungs.

## The constants at the values their hypotheses force

At the level `j` the test function sits at the distance `r = 3 (t + 1) a_j`. The floor of the
pseudoscalar pair is `θ a_j⁻⁸ / (8 π⁴ (256 t²)⁴ β_j²)`; at `t = 4` it is about
`1.2 · 10⁻⁸ θ / (β_j² r⁸)`, against the size `1 / (4 π⁴ β_j² r⁸)`, about
`2.6 · 10⁻³ / (β_j² r⁸)`, of the pair at the distance `r`: the factor between them is the
bound `|n|² ≤ 256 t²` used for a gap of the size `3 (t + 1)`, the margin `2` of the law and
the factor `θ` of the carry. The floor of the stress pair is `3 θ a_j⁻⁸ / (32 π⁴ (256 t²)⁴)`,
with no coupling in it. `T₀` is not computed. The window `t` and the level `j` are those of
the carry: a floor is a positive number for one test function, and no logarithm of the
spacing enters it. The factor `θ` is free: a bound of the pair at the rungs from below by a
fixed fraction of its value at the level `j` is all that a floor reads; no limit of the pair
is asked.

## The controls

The hypothesis `t³⁰⁰ ≤ β j` of `PairCarry` excludes the coupling zero, where the reflected
pair of the pseudoscalar field is zero from a rung on
(`zero_beta_pseudoscalar_reflPair_eventually_zero`, root 963). Both pairs are negative on the
axis `0` and the two signs `kroneckerThetaSign` are `-1`: the sign that the reflection
positivity of root 578 gives at every rung. For the stress component the cone cannot be
dropped: on the axes `2` and `3` its pair at the scale of the lattice is positive
(`offLimit`, the module before this one). In `cellGap_axis` the bound `t ≥ 4` is used: at
`t = 2` the gap `(8, 2, 2, 2)` is admitted by the support and lies outside the cone.

## The field it works towards

The tower statement `FreeBaseTowerClassLayer3BAtScheduleLimitHyp` (root 937), the argument
`hfb` of the end theorems: its conjuncts 41 and 42. They are concluded here for the tuned
tower FROM the two carries `PairCarry`; the carry of the pair of a word of two plaquettes
through the levels of a schedule is the hypothesis of this text and is held by no statement of
the library. No clause of the tower statement is concluded without it.
-/

namespace Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecEuclideanModel4D (cubeBump_integral_re_pos)
open Aperanton.CompactSimpleGaugeData4D (FaithfulGaugeCarrier)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ShortDistanceVarianceFloor4D (TimePositiveSchwartz4D)
open Aperanton.GaugeCurvatureDualAndStress4D
  (plaqDualPseudoscalarField plaqStressTensorField plaqDualPseudoscalarField_shift
    plaqStressTensorField_shift)
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4 infNormZ4)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq natAbs_le_infNorm normSq_le)
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
  (exists_coord_eq_infNorm abs_coord_eq_infNorm)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov)
open Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D
  (normSq_pos_of_infNorm)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (cellGap idxSite_one_eq abs_floor_sub_floor_sub_lt)
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D
  (su2_pseudoscalar_pair_neg su2_offdiag_pair_cone)
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
  (canonicalReflWired_threeFloor_obs_and_zero_mean)
open Aperanton.ClayCompleteJaffeWittenTarget4D
  (latticeMixedSchwinger DisplacedPlaqMonomial4D ClosedLoopPoly4D)
open Aperanton.MultiChannelWightmanAndEMT4D (embedTag4D)
open Aperanton.RescaledOffDiagShellBound4D (centredShiftScale)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (canonicalReflWiredPUV)
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D (kroneckerThetaSign)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
  (freeBaseRenorm4D tunedHypercubicReflWiredTower4D)
open Aperanton.Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D
  (tunedTower_pseudoscalar_and_betaSq_stress_floors_on_ymExpect4D)
open scoped Real

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## Section 1. The carry of a pair at one level, and the floor it gives -/

/-- **THE CARRY OF A PAIR FROM BELOW WITHIN A FACTOR, AT ONE LEVEL.** For a sequence `S m` of
functions of two points, spacings `a`, sides `side`, couplings `β` and a set `cone` of
displacements: for
every `T₀` there are a level `j` and a window `t ≥ T₀` with `16 t³⁶ ≤ side j` and
`t³⁰⁰ ≤ β j` such that at all but finitely many rungs `m`, at every pair whose cells at the
level `j` are between `t` and `8 t - 1` apart with their gap in `cone`, the value at the rung
`m` is at most `θ` times the value at the level `j`. Where the value at the level `j` is not
positive, the size of the value at the rung `m` is at least `θ` times its size at the level
`j`: a bound from one side. -/
def PairCarry (θ : ℝ) (S : ℕ → SpacetimeN 2 → ℝ) (a : ℕ → ℝ) (side : ℕ → ℕ) (β : ℕ → ℝ)
    (cone : SiteZ4 → Prop) : Prop :=
  ∀ T₀ : ℕ, ∃ j t : ℕ, T₀ ≤ t ∧ 16 * t ^ 36 ≤ side j ∧ (t : ℝ) ^ 300 ≤ β j ∧
    ∀ᶠ m in atTop, ∀ x : SpacetimeN 2,
      t ≤ infNormZ4 (cellGap (a j) x) → infNormZ4 (cellGap (a j) x) + 1 ≤ 8 * t →
      cone (cellGap (a j) x) → S m x ≤ θ * S j x

/-- A carry with errors that tend to zero along windows that tend to infinity, at pairs where
the value at the level is not positive, gives the carry from below with the factor `1 / 2`. -/
theorem pairCarry_of_levels {S : ℕ → SpacetimeN 2 → ℝ} {a : ℕ → ℝ} {side : ℕ → ℕ}
    {β : ℕ → ℝ} {cone : SiteZ4 → Prop} {t : ℕ → ℕ} {η : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hside : ∀ᶠ j in atTop, 16 * t j ^ 36 ≤ side j)
    (hβ : ∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β j) (hη : Tendsto η atTop (𝓝 0))
    (hcarry : ∀ᶠ j in atTop, ∀ᶠ m in atTop, ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (a j) x) → infNormZ4 (cellGap (a j) x) + 1 ≤ 8 * t j →
      cone (cellGap (a j) x) → |S m x - S j x| ≤ η j * |S j x|)
    (hneg : ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (a j) x) → infNormZ4 (cellGap (a j) x) + 1 ≤ 8 * t j →
      cone (cellGap (a j) x) → S j x ≤ 0) :
    PairCarry (1 / 2) S a side β cone := by
  intro T₀
  have hη2 : ∀ᶠ j in atTop, η j < 1 / 2 := (tendsto_order.1 hη).2 (1 / 2) (by norm_num)
  obtain ⟨j, hT, hs, hb, he, hc, hn⟩ :=
    ((ht.eventually_ge_atTop T₀).and
      (hside.and (hβ.and (hη2.and (hcarry.and hneg))))).exists
  refine ⟨j, t j, hT, hs, hb, ?_⟩
  filter_upwards [hc] with m hm x h1 h2 h3
  have h4 := hm x h1 h2 h3
  have h5 := hn x h1 h2 h3
  rw [abs_of_nonpos h5] at h4
  have h7 := (abs_le.mp h4).2
  have h8 : η j * -S j x ≤ 1 / 2 * -S j x :=
    mul_le_mul_of_nonneg_right he.le (by linarith only [h5])
  linarith only [h7, h8]

/-- **The floor from one level and the carry.** If `S j ≤ -c` on a set of pairs and at all
large `m` the value `S m` is at most `θ S j` there, with `θ ≥ 0`, then `θ c ≤ -S m` there at
all large `m`. -/
theorem floor_of_level_and_carry {S : ℕ → SpacetimeN 2 → ℝ} {A : SpacetimeN 2 → Prop}
    {j : ℕ} {θ c : ℝ} (hθ : 0 ≤ θ) (hlev : ∀ x, A x → S j x ≤ -c)
    (hcarry : ∀ᶠ m in atTop, ∀ x, A x → S m x ≤ θ * S j x) :
    ∀ᶠ m in atTop, ∀ x, A x → θ * c ≤ -S m x := by
  filter_upwards [hcarry] with m hm x hx
  have h1 := mul_le_mul_of_nonneg_left (hlev x hx) hθ
  have h2 := hm x hx
  linarith only [h1, h2]

/-! ## Section 2. The test function on the axis `0` -/

/-- The pairs of the support of the reflected pair of a time-positive test function. -/
def OnSupport (B : TimePositiveSchwartz4D) (x : SpacetimeN 2) : Prop :=
  (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0

/-- The centre `(r / 2, 0, 0, 0)` of the test function. -/
def axisCentre (r : ℝ) : Spacetime4 := fun μ ↦ if μ = 0 then r / 2 else 0

/-- **The test function at the distance `r`**: a bump in the cube of sup-radius `r / 64` about
`(r / 2, 0, 0, 0)`, supported at the times at least `r / 4` in the ball of radius `r`. -/
def axisBump (r : ℝ) (hr : 0 < r) : TimePositiveSchwartz4D :=
  have h64 : 0 < r / 64 := div_pos hr (by norm_num)
  { R := r
    t₀ := r / 4
    hR := hr
    ht₀ := div_pos hr (by norm_num)
    f := cubeBump4D (r / 64) h64 (axisCentre r)
    hf_bdd := fun v hv ↦ by
      have hc : ∀ μ : Fin 4, |v μ - axisCentre r μ| < r / 64 :=
        cubeBump4DRaw_coord_lt_of_ne_zero h64 hv
      have h0 := abs_lt.mp (hc 0)
      have h1 := abs_lt.mp (hc 1)
      have h2 := abs_lt.mp (hc 2)
      have h3 := abs_lt.mp (hc 3)
      simp only [axisCentre, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, sub_zero]
        at h0 h1 h2 h3
      rw [euclidNormSq4_eq]
      have hs0 : (v 0) ^ 2 ≤ (33 * r / 64) ^ 2 :=
        sq_le_sq' (by linarith only [h0.1, hr]) (by linarith only [h0.2])
      have hs1 : (v 1) ^ 2 ≤ (r / 64) ^ 2 := sq_le_sq' h1.1.le h1.2.le
      have hs2 : (v 2) ^ 2 ≤ (r / 64) ^ 2 := sq_le_sq' h2.1.le h2.2.le
      have hs3 : (v 3) ^ 2 ≤ (r / 64) ^ 2 := sq_le_sq' h3.1.le h3.2.le
      nlinarith only [hs0, hs1, hs2, hs3, sq_nonneg r]
    hf_pos := fun v hv ↦ by
      have h0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero h64 hv 0)
      simp only [axisCentre, ↓reduceIte] at h0
      linarith only [h0.1, hr]
    hf_im := cubeBump4D_im_eq_zero (r / 64) h64 (axisCentre r)
    hf_re_nonneg := cubeBump4D_re_nonneg (r / 64) h64 (axisCentre r)
    hf_int_pos := cubeBump_integral_re_pos (r / 64) h64 (axisCentre r) }

/-- **The pairs of the support.** At a pair of the support of the reflected pair of
`axisBump r` the second point less the first is within `r / 32` of `(r, 0, 0, 0)` in every
coordinate. -/
theorem axisBump_support {r : ℝ} (hr : 0 < r) {x : SpacetimeN 2}
    (hx : OnSupport (axisBump r hr) x) :
    |x 1 0 - x 0 0 - r| < r / 32 ∧ |x 1 1 - x 0 1| < r / 32 ∧ |x 1 2 - x 0 2| < r / 32 ∧
      |x 1 3 - x 0 3| < r / 32 := by
  have h64 : 0 < r / 64 := div_pos hr (by norm_num)
  unfold OnSupport at hx
  rw [reflPair_apply] at hx
  have hx0 : (axisBump r hr).f (timeReflEquiv4 (x 0)) ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hx1 : (axisBump r hr).f (x 1) ≠ 0 := fun h1 ↦ hx (by simp [h1])
  have hx0' : cubeBump4D (r / 64) h64 (axisCentre r) (timeReflEquiv4 (x 0)) ≠ 0 := hx0
  have hx1' : cubeBump4D (r / 64) h64 (axisCentre r) (x 1) ≠ 0 := hx1
  have hc0 : ∀ μ : Fin 4, |timeReflEquiv4 (x 0) μ - axisCentre r μ| < r / 64 :=
    cubeBump4DRaw_coord_lt_of_ne_zero h64 hx0'
  have hc1 : ∀ μ : Fin 4, |x 1 μ - axisCentre r μ| < r / 64 :=
    cubeBump4DRaw_coord_lt_of_ne_zero h64 hx1'
  have a0 := abs_lt.mp (hc0 0)
  have a1 := abs_lt.mp (hc0 1)
  have a2 := abs_lt.mp (hc0 2)
  have a3 := abs_lt.mp (hc0 3)
  have b0 := abs_lt.mp (hc1 0)
  have b1 := abs_lt.mp (hc1 1)
  have b2 := abs_lt.mp (hc1 2)
  have b3 := abs_lt.mp (hc1 3)
  have e0 : timeReflEquiv4 (x 0) 0 = -(x 0 0) := rfl
  have e1 : timeReflEquiv4 (x 0) 1 = x 0 1 := rfl
  have e2 : timeReflEquiv4 (x 0) 2 = x 0 2 := rfl
  have e3 : timeReflEquiv4 (x 0) 3 = x 0 3 := rfl
  rw [e0] at a0
  rw [e1] at a1
  rw [e2] at a2
  rw [e3] at a3
  simp only [axisCentre, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, sub_zero]
    at a0 a1 a2 a3 b0 b1 b2 b3
  refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith only [a0.1, b0.1]
  · linarith only [a0.2, b0.2]
  · linarith only [a1.2, b1.1]
  · linarith only [a1.1, b1.2]
  · linarith only [a2.2, b2.1]
  · linarith only [a2.1, b2.2]
  · linarith only [a3.2, b3.1]
  · linarith only [a3.1, b3.2]

/-! ## Section 3. The cells of a pair of the support -/

theorem abs_div_sub_lt {a p q D ρ : ℝ} (ha : 0 < a) (h : |p - q - D * a| < ρ * a) :
    |p / a - q / a - D| < ρ := by
  have e : p / a - q / a - D = (p - q - D * a) / a := by
    rw [sub_div, sub_div, mul_div_assoc, div_self ha.ne', mul_one]
  rw [e, abs_div, abs_of_pos ha, div_lt_iff₀ ha]
  exact h

theorem abs_div_lt {a p q ρ : ℝ} (ha : 0 < a) (h : |p - q| < ρ * a) :
    |p / a - q / a| < ρ := by
  rw [← sub_div, abs_div, abs_of_pos ha, div_lt_iff₀ ha]
  exact h

/-- **THE CELLS OF A PAIR OF THE SUPPORT.** For `t ≥ 4` and `r = 3 (t + 1) a`: if the second
point of a pair less the first is within `r / 32` of `(r, 0, 0, 0)` in every coordinate, the
cells of the two points at the spacing `a` are between `t` and `8 t - 1` apart, and the gap
`n` of the cells is in the cone `15 |n|² ≤ 16 n₀²`. -/
theorem cellGap_axis {a r : ℝ} {t : ℕ} (ha : 0 < a) (ht : 4 ≤ t)
    (hr : r = 3 * ((t : ℝ) + 1) * a) {x : SpacetimeN 2}
    (h0 : |x 1 0 - x 0 0 - r| < r / 32) (h1 : |x 1 1 - x 0 1| < r / 32)
    (h2 : |x 1 2 - x 0 2| < r / 32) (h3 : |x 1 3 - x 0 3| < r / 32) :
    t ≤ infNormZ4 (cellGap a x) ∧ infNormZ4 (cellGap a x) + 1 ≤ 8 * t ∧
      15 * normSq (cellGap a x) ≤ 16 * ((cellGap a x 0 : ℤ) : ℝ) ^ 2 := by
  subst hr
  have htR : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have e32 : 3 * ((t : ℝ) + 1) * a / 32 = 3 * ((t : ℝ) + 1) / 32 * a := by ring
  rw [e32] at h0 h1 h2 h3
  have hfl : ∀ μ : Fin 4, |((cellGap a x μ : ℤ) : ℝ) - (x 1 μ / a - x 0 μ / a)| < 1 :=
    fun μ ↦ abs_floor_sub_floor_sub_lt (x 1 μ / a) (x 0 μ / a)
  have g0 := abs_lt.mp (hfl 0)
  have g1 := abs_lt.mp (hfl 1)
  have g2 := abs_lt.mp (hfl 2)
  have g3 := abs_lt.mp (hfl 3)
  have d0 := abs_lt.mp (abs_div_sub_lt ha h0)
  have d1 := abs_lt.mp (abs_div_lt ha h1)
  have d2 := abs_lt.mp (abs_div_lt ha h2)
  have d3 := abs_lt.mp (abs_div_lt ha h3)
  have hlo0 : 93 / 32 * ((t : ℝ) + 1) - 1 < ((cellGap a x 0 : ℤ) : ℝ) := by
    linarith only [g0.1, d0.1]
  have hhi0 : ((cellGap a x 0 : ℤ) : ℝ) < 99 / 32 * ((t : ℝ) + 1) + 1 := by
    linarith only [g0.2, d0.2]
  have hb1 : |((cellGap a x 1 : ℤ) : ℝ)| < 3 / 32 * ((t : ℝ) + 1) + 1 :=
    abs_lt.mpr ⟨by linarith only [g1.1, d1.1], by linarith only [g1.2, d1.2]⟩
  have hb2 : |((cellGap a x 2 : ℤ) : ℝ)| < 3 / 32 * ((t : ℝ) + 1) + 1 :=
    abs_lt.mpr ⟨by linarith only [g2.1, d2.1], by linarith only [g2.2, d2.2]⟩
  have hb3 : |((cellGap a x 3 : ℤ) : ℝ)| < 3 / 32 * ((t : ℝ) + 1) + 1 :=
    abs_lt.mpr ⟨by linarith only [g3.1, d3.1], by linarith only [g3.2, d3.2]⟩
  have hb0 : |((cellGap a x 0 : ℤ) : ℝ)| < 99 / 32 * ((t : ℝ) + 1) + 1 :=
    abs_lt.mpr ⟨by linarith only [hlo0, htR], hhi0⟩
  have hn0 : (t : ℝ) < ((cellGap a x 0 : ℤ) : ℝ) := by linarith only [hlo0, htR]
  have hn0' : (t : ℤ) < cellGap a x 0 := by exact_mod_cast hn0
  have hle0 := natAbs_le_infNorm (cellGap a x) 0
  obtain ⟨μ, hμ⟩ := exists_coord_eq_infNorm (cellGap a x)
  have hμu : |((cellGap a x μ : ℤ) : ℝ)| < 99 / 32 * ((t : ℝ) + 1) + 1 := by
    fin_cases μ
    · exact hb0
    · exact lt_of_lt_of_le hb1 (by linarith only [htR])
    · exact lt_of_lt_of_le hb2 (by linarith only [htR])
    · exact lt_of_lt_of_le hb3 (by linarith only [htR])
  rw [abs_coord_eq_infNorm hμ] at hμu
  have h8 : ((infNormZ4 (cellGap a x) + 1 : ℕ) : ℝ) ≤ ((8 * t : ℕ) : ℝ) := by
    push_cast
    linarith only [hμu, htR]
  have h8' : infNormZ4 (cellGap a x) + 1 ≤ 8 * t := by exact_mod_cast h8
  refine ⟨by omega, h8', ?_⟩
  unfold normSq
  rw [Fin.sum_univ_four]
  have q1 : ((cellGap a x 1 : ℤ) : ℝ) ^ 2 ≤ (3 / 32 * ((t : ℝ) + 1) + 1) ^ 2 :=
    sq_le_sq' (abs_lt.mp hb1).1.le (abs_lt.mp hb1).2.le
  have q2 : ((cellGap a x 2 : ℤ) : ℝ) ^ 2 ≤ (3 / 32 * ((t : ℝ) + 1) + 1) ^ 2 :=
    sq_le_sq' (abs_lt.mp hb2).1.le (abs_lt.mp hb2).2.le
  have q3 : ((cellGap a x 3 : ℤ) : ℝ) ^ 2 ≤ (3 / 32 * ((t : ℝ) + 1) + 1) ^ 2 :=
    sq_le_sq' (abs_lt.mp hb3).1.le (abs_lt.mp hb3).2.le
  have hB0 : (0 : ℝ) ≤ 93 / 32 * ((t : ℝ) + 1) - 1 := by linarith only [htR]
  have q0 : (93 / 32 * ((t : ℝ) + 1) - 1) ^ 2 ≤ ((cellGap a x 0 : ℤ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ hB0 hlo0.le 2
  have qAB : 45 * (3 / 32 * ((t : ℝ) + 1) + 1) ^ 2 ≤ (93 / 32 * ((t : ℝ) + 1) - 1) ^ 2 := by
    nlinarith only [htR, sq_nonneg ((t : ℝ) - 4)]
  linarith only [q0, q1, q2, q3, qAB]

/-- **The floor on the support of the test function of a level.** If a sequence `S` is at
most `-c` at the level `j` on the pairs whose cells at the spacing `a` are between `t` and
`8 t - 1` apart with their gap in `cone`, the set `cone` holds the cone `15 |n|² ≤ 16 n₀²`,
and `S m ≤ θ S j` on such pairs at all large `m`, with `θ ≥ 0`, then `θ c ≤ -S m` at all large
`m` on the support of the reflected pair of `axisBump (3 (t + 1) a)`. -/
theorem floor_on_axisBump {S : ℕ → SpacetimeN 2 → ℝ} {cone : SiteZ4 → Prop} {a θ c : ℝ}
    {t j : ℕ} (ha : 0 < a) (ht : 4 ≤ t) (hθ : 0 ≤ θ) (hr : 0 < 3 * ((t : ℝ) + 1) * a)
    (hcone : ∀ n : SiteZ4, 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2 → cone n)
    (hlev : ∀ x : SpacetimeN 2, t ≤ infNormZ4 (cellGap a x) →
      infNormZ4 (cellGap a x) + 1 ≤ 8 * t → cone (cellGap a x) → S j x ≤ -c)
    (hcarry : ∀ᶠ m in atTop, ∀ x : SpacetimeN 2, t ≤ infNormZ4 (cellGap a x) →
      infNormZ4 (cellGap a x) + 1 ≤ 8 * t → cone (cellGap a x) → S m x ≤ θ * S j x) :
    ∀ᶠ m in atTop, ∀ x : SpacetimeN 2,
      OnSupport (axisBump (3 * ((t : ℝ) + 1) * a) hr) x → θ * c ≤ -S m x := by
  have hwin : ∀ x : SpacetimeN 2, OnSupport (axisBump (3 * ((t : ℝ) + 1) * a) hr) x →
      t ≤ infNormZ4 (cellGap a x) ∧ infNormZ4 (cellGap a x) + 1 ≤ 8 * t ∧
        cone (cellGap a x) := fun x hx ↦ by
    obtain ⟨h0, h1, h2, h3⟩ := axisBump_support hr hx
    obtain ⟨w1, w2, w3⟩ := cellGap_axis ha ht rfl h0 h1 h2 h3
    exact ⟨w1, w2, hcone _ w3⟩
  exact floor_of_level_and_carry (S := S) (j := j)
    (A := OnSupport (axisBump (3 * ((t : ℝ) + 1) * a) hr)) hθ
    (fun x hx ↦ hlev x (hwin x hx).1 (hwin x hx).2.1 (hwin x hx).2.2)
    (by
      filter_upwards [hcarry] with m hm x hx
      exact hm x (hwin x hx).1 (hwin x hx).2.1 (hwin x hx).2.2)

/-! ## Section 4. One level of SU(2) -/

/-- The bound of a pair at one level from its law at the scale of the lattice, with a weight
`w`: with the coupling divided out, and with the coupling kept. -/
theorem pair_level_floor {Q L E b w : ℝ} {t : ℕ} (hQ : 0 < Q)
    (hQt : Q ≤ 256 * (t : ℝ) ^ 2) (hL : 0 ≤ L) (hb : 0 < b) (hw : 0 ≤ w)
    (hlaw : Q ^ 4 * (b ^ 2 * E) ≤ -L) :
    w * E ≤ -(w * (L / (256 * (t : ℝ) ^ 2) ^ 4 / b ^ 2)) ∧
      b ^ 2 * w * E ≤ -(w * (L / (256 * (t : ℝ) ^ 2) ^ 4)) := by
  have hQ4 : 0 < Q ^ 4 := pow_pos hQ 4
  have hQT : Q ^ 4 ≤ (256 * (t : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ hQ.le hQt 4
  have hb2 : 0 < b ^ 2 := pow_pos hb 2
  have h1 : b ^ 2 * E ≤ -L / Q ^ 4 := by
    rw [le_div_iff₀ hQ4]
    linarith only [hlaw]
  have h2 : -L / Q ^ 4 ≤ -(L / (256 * (t : ℝ) ^ 2) ^ 4) := by
    have h := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hQ4 hQT) hL
    have e1 : L * (1 / (256 * (t : ℝ) ^ 2) ^ 4) = L / (256 * (t : ℝ) ^ 2) ^ 4 := by ring
    have e2 : L * (1 / Q ^ 4) = L / Q ^ 4 := by ring
    rw [e1, e2] at h
    rw [neg_div]
    linarith only [h]
  have h3 : b ^ 2 * E ≤ -(L / (256 * (t : ℝ) ^ 2) ^ 4) := h1.trans h2
  have h4 : E ≤ -(L / (256 * (t : ℝ) ^ 2) ^ 4 / b ^ 2) := by
    rw [← neg_div, le_div_iff₀ hb2]
    linarith only [h3]
  constructor
  · have h5 := mul_le_mul_of_nonneg_left h4 hw
    rwa [mul_neg] at h5
  · have h5 := mul_le_mul_of_nonneg_left h3 hw
    rw [mul_neg] at h5
    have e : b ^ 2 * w * E = w * (b ^ 2 * E) := by ring
    rw [e]
    exact h5

/-- **The two fields of SU(2) have mean zero** at every site, every coupling and every side. -/
theorem su2_means_zero (L : IsCompactConnectedSimpleLieGroup G₂) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G₂ d_sc) (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = χ) {M : ℕ} [NeZero M] (β : ℝ) (z : Site4D (cube4 M)) :
    ymExpect4D G₂ χ β (cube4 M) (plaqDualPseudoscalarField χ z) = 0 ∧
      ymExpect4D G₂ χ β (cube4 M) (plaqStressTensorField χ 0 1 z) = 0 := by
  have hbare := (canonicalReflWired_threeFloor_obs_and_zero_mean F_sc L F_sc hplaq
    (ℓ_conf := 1) one_pos 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)).1
  have h0 := (hbare M β 0).2.2.2.1
  have h1 := (hbare M β 1).2.2.2.1
  rw [hchi] at h0 h1
  constructor
  · rw [ymExpect4D_site_const χ β (plaqDualPseudoscalarField χ)
      (plaqDualPseudoscalarField_shift χ) z]
    exact h0
  · rw [ymExpect4D_site_const χ β (plaqStressTensorField χ 0 1)
      (plaqStressTensorField_shift χ 0 1) z]
    exact h1

/-- **ONE LEVEL OF SU(2), THE PSEUDOSCALAR FIELD.** There is `T₀ ≥ 4` such that on an even
torus of the side `M ≥ 16 t³⁶`, `t ≥ T₀`, at `β ≥ t³⁰⁰`, every spacing `a > 0` and every pair
whose cells at the spacing `a` are between `t` and `8 t - 1` apart: `a⁻⁸` times the mean of
the product of the pseudoscalar fields at the cells of the two points is at most
`-a⁻⁸ / (8 π⁴ (256 t²)⁴ β²)`. -/
theorem su2_pseudoscalar_level (L : IsCompactConnectedSimpleLieGroup G₂) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G₂ d_sc) (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = χ) :
    ∃ T₀ : ℕ, 4 ≤ T₀ ∧ ∀ {M m t : ℕ} [NeZero M] {a β : ℝ}, M = 2 * m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → 0 < a → ∀ x : SpacetimeN 2,
        t ≤ infNormZ4 (cellGap a x) → infNormZ4 (cellGap a x) + 1 ≤ 8 * t →
          a⁻¹ ^ 8 * ymExpect4D G₂ χ β (cube4 M) (fun U ↦
              plaqDualPseudoscalarField χ (idxSite (cube4 M) (cellIdx a 2 x 0)) U *
                plaqDualPseudoscalarField χ (idxSite (cube4 M) (cellIdx a 2 x 1)) U) ≤
            -(a⁻¹ ^ 8 * (1 / (8 * π ^ 4) / (256 * (t : ℝ) ^ 2) ^ 4 / β ^ 2)) := by
  obtain ⟨T₁, hT⟩ := su2_pseudoscalar_pair_neg
  refine ⟨max T₁ 4, le_max_right _ _, ?_⟩
  intro M m t _ a β he ht hM hb ha x hw1 hw2
  have ht4 : 4 ≤ t := (le_max_right _ _).trans ht
  have htR : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith only [htR]
  have hβ : 0 < β := lt_of_lt_of_le (pow_pos ht0 300) hb
  have hm : 2 ≤ m := by
    have h1 : 1 ≤ t ^ 36 := Nat.one_le_pow _ _ (by omega)
    have hM' := hM
    rw [he] at hM'
    obtain ⟨p, hp⟩ : ∃ p : ℕ, p = t ^ 36 := ⟨_, rfl⟩
    rw [← hp] at h1 hM'
    omega
  have hlaw := hT he hm ((le_max_left _ _).trans ht) hM hb
    (idxSite (cube4 M) (cellIdx a 2 x 0)) hw1 hw2
  unfold wCov at hlaw
  rw [(su2_means_zero L F_sc hplaq hchi β (idxSite (cube4 M) (cellIdx a 2 x 0))).1, zero_mul,
    sub_zero] at hlaw
  rw [idxSite_one_eq]
  have hQ : 0 < normSq (cellGap a x) := normSq_pos_of_infNorm (by omega)
  have hN : (infNormZ4 (cellGap a x) : ℝ) ≤ 8 * (t : ℝ) := by
    have h1 : infNormZ4 (cellGap a x) ≤ 8 * t := by omega
    exact_mod_cast h1
  have h5 : (infNormZ4 (cellGap a x) : ℝ) ^ 2 ≤ (8 * (t : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
  have hQt : normSq (cellGap a x) ≤ 256 * (t : ℝ) ^ 2 := by
    nlinarith only [normSq_le (cellGap a x), h5]
  have e : (-1 : ℝ) / (8 * π ^ 4) = -(1 / (8 * π ^ 4)) := by ring
  rw [e] at hlaw
  exact (pair_level_floor hQ hQt (by positivity) hβ (pow_nonneg (inv_nonneg.mpr ha.le) 8)
    hlaw).1

/-- **ONE LEVEL OF SU(2), THE COMPONENT `(0, 1)` OF THE STRESS FIELD.** There is `T₀ ≥ 4` such
that under the same conditions, at every pair whose gap `n` of the cells is in the cone
`15 |n|² ≤ 16 n₀²`: `β² a⁻⁸` times the mean of the product of the components at the cells of
the two points is at most `-3 a⁻⁸ / (32 π⁴ (256 t²)⁴)`. -/
theorem su2_offdiag_level (L : IsCompactConnectedSimpleLieGroup G₂) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G₂ d_sc) (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = χ) :
    ∃ T₀ : ℕ, 4 ≤ T₀ ∧ ∀ {M m t : ℕ} [NeZero M] {a β : ℝ}, M = 2 * m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → 0 < a → ∀ x : SpacetimeN 2,
        t ≤ infNormZ4 (cellGap a x) → infNormZ4 (cellGap a x) + 1 ≤ 8 * t →
        15 * normSq (cellGap a x) ≤ 16 * ((cellGap a x 0 : ℤ) : ℝ) ^ 2 →
          β ^ 2 * a⁻¹ ^ 8 * ymExpect4D G₂ χ β (cube4 M) (fun U ↦
              plaqStressTensorField χ 0 1 (idxSite (cube4 M) (cellIdx a 2 x 0)) U *
                plaqStressTensorField χ 0 1 (idxSite (cube4 M) (cellIdx a 2 x 1)) U) ≤
            -(a⁻¹ ^ 8 * (3 / (32 * π ^ 4) / (256 * (t : ℝ) ^ 2) ^ 4)) := by
  obtain ⟨T₁, hT⟩ := su2_offdiag_pair_cone
  refine ⟨max T₁ 4, le_max_right _ _, ?_⟩
  intro M m t _ a β he ht hM hb ha x hw1 hw2 hcone
  have ht4 : 4 ≤ t := (le_max_right _ _).trans ht
  have htR : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith only [htR]
  have hβ : 0 < β := lt_of_lt_of_le (pow_pos ht0 300) hb
  have hm : 2 ≤ m := by
    have h1 : 1 ≤ t ^ 36 := Nat.one_le_pow _ _ (by omega)
    have hM' := hM
    rw [he] at hM'
    obtain ⟨p, hp⟩ : ∃ p : ℕ, p = t ^ 36 := ⟨_, rfl⟩
    rw [← hp] at h1 hM'
    omega
  have hlaw := hT he hm ((le_max_left _ _).trans ht) hM hb
    (idxSite (cube4 M) (cellIdx a 2 x 0)) hw1 hw2 hcone
  unfold wCov at hlaw
  rw [(su2_means_zero L F_sc hplaq hchi β (idxSite (cube4 M) (cellIdx a 2 x 0))).2, zero_mul,
    sub_zero] at hlaw
  rw [idxSite_one_eq]
  have hQ : 0 < normSq (cellGap a x) := normSq_pos_of_infNorm (by omega)
  have hN : (infNormZ4 (cellGap a x) : ℝ) ≤ 8 * (t : ℝ) := by
    have h1 : infNormZ4 (cellGap a x) ≤ 8 * t := by omega
    exact_mod_cast h1
  have h5 : (infNormZ4 (cellGap a x) : ℝ) ^ 2 ≤ (8 * (t : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
  have hQt : normSq (cellGap a x) ≤ 256 * (t : ℝ) ^ 2 := by
    nlinarith only [normSq_le (cellGap a x), h5]
  have e : (-3 : ℝ) / (32 * π ^ 4) = -(3 / (32 * π ^ 4)) := by ring
  rw [e] at hlaw
  exact (pair_level_floor hQ hQt (by positivity) hβ (pow_nonneg (inv_nonneg.mpr ha.le) 8)
    hlaw).2

/-! ## Section 5. The pairs at the rungs of a schedule, and their floors from the carries -/

/-- The pair of the pseudoscalar field at the rung `m`: `a_m⁻⁸` times the mean, under
Wilson's weight of SU(2) on the torus of the rung, of the product of the field at the cells
of the two points. -/
def pseudoPair (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (x : SpacetimeN 2) : ℝ :=
  (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
    ymExpect4D G₂ χ (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (fun U ↦
      plaqDualPseudoscalarField χ
          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
        plaqDualPseudoscalarField χ
          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U)

/-- The pair of the component `(0, 1)` of the stress field at the rung `m`: `β_m² a_m⁻⁸` times
the mean of the product of the component at the cells of the two points. -/
def stressPair (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (x : SpacetimeN 2) : ℝ :=
  β_sc m ^ 2 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
    ymExpect4D G₂ χ (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (fun U ↦
      plaqStressTensorField χ 0 1
          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
        plaqStressTensorField χ 0 1
          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U)

/-- **THE FLOOR OF THE PSEUDOSCALAR PAIR FROM ITS CARRY.** If the pair of the pseudoscalar
field of SU(2) has the carry `PairCarry θ` with a factor `θ > 0` along a schedule, there are a
time-positive test function `B` and `c > 0` such that at all large rungs `m`, at every pair of
the support of the reflected pair of `B`: `c ≤ -pseudoPair m x`. -/
theorem su2_pseudoscalar_floor_of_carry (L : IsCompactConnectedSimpleLieGroup G₂)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G₂ d_sc)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hchi : L.carrier.wilsonPlaq = χ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {θ : ℝ} (hθ : 0 < θ)
    (hcarry : PairCarry θ (pseudoPair ℓ_conf M₁ K β_sc) (twoLoopSpacing ℓ_conf M₁)
      (twoLoopTorusSide M₁ K) β_sc (fun _ ↦ True)) :
    ∃ (B : TimePositiveSchwartz4D) (c : ℝ), 0 < c ∧ ∀ᶠ m in atTop, ∀ x : SpacetimeN 2,
      OnSupport B x → c ≤ -pseudoPair ℓ_conf M₁ K β_sc m x := by
  obtain ⟨T₀, hT4, hT⟩ := su2_pseudoscalar_level L F_sc hplaq hchi
  obtain ⟨j, t, htT, hside, hβ, hc⟩ := hcarry T₀
  have ha : 0 < twoLoopSpacing ℓ_conf M₁ j :=
    (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 j
  have ht4 : 4 ≤ t := hT4.trans htT
  have htR : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith only [htR]
  have hβpos : 0 < β_sc j := lt_of_lt_of_le (pow_pos ht0 300) hβ
  have hr : 0 < 3 * ((t : ℝ) + 1) * twoLoopSpacing ℓ_conf M₁ j :=
    mul_pos (mul_pos (by norm_num) (by linarith only [ht0])) ha
  have hc₀ : 0 < (twoLoopSpacing ℓ_conf M₁ j)⁻¹ ^ 8 *
      (1 / (8 * π ^ 4) / (256 * (t : ℝ) ^ 2) ^ 4 / β_sc j ^ 2) :=
    mul_pos (pow_pos (inv_pos.mpr ha) 8)
      (div_pos (div_pos (by positivity) (pow_pos (mul_pos (by norm_num) (pow_pos ht0 2)) 4))
        (pow_pos hβpos 2))
  exact ⟨axisBump _ hr, _, mul_pos hθ hc₀,
    floor_on_axisBump (S := pseudoPair ℓ_conf M₁ K β_sc) (cone := fun _ ↦ True) (j := j)
      ha ht4 hθ.le hr (fun _ _ ↦ trivial)
      (fun x w1 w2 _ ↦ hT (M := twoLoopTorusSide M₁ K j)
        (m := 2 ^ K j * dyadicConfBase M₁ j) rfl htT hside hβ ha x w1 w2) hc⟩

/-- **THE FLOOR OF THE STRESS PAIR FROM ITS CARRY.** If the pair of the component `(0, 1)` of
the stress field of SU(2) has the carry `PairCarry θ` with a factor `θ > 0` along a schedule at
the pairs whose gap of cells is in the cone `15 |n|² ≤ 16 n₀²`, there are a time-positive test
function `B` and
`c > 0` such that at all large rungs `m`, at every pair of the support of the reflected pair
of `B`: `c ≤ -stressPair m x`. -/
theorem su2_offdiag_floor_of_carry (L : IsCompactConnectedSimpleLieGroup G₂)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G₂ d_sc)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hchi : L.carrier.wilsonPlaq = χ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {θ : ℝ} (hθ : 0 < θ)
    (hcarry : PairCarry θ (stressPair ℓ_conf M₁ K β_sc) (twoLoopSpacing ℓ_conf M₁)
      (twoLoopTorusSide M₁ K) β_sc (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)) :
    ∃ (B : TimePositiveSchwartz4D) (c : ℝ), 0 < c ∧ ∀ᶠ m in atTop, ∀ x : SpacetimeN 2,
      OnSupport B x → c ≤ -stressPair ℓ_conf M₁ K β_sc m x := by
  obtain ⟨T₀, hT4, hT⟩ := su2_offdiag_level L F_sc hplaq hchi
  obtain ⟨j, t, htT, hside, hβ, hc⟩ := hcarry T₀
  have ha : 0 < twoLoopSpacing ℓ_conf M₁ j :=
    (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 j
  have ht4 : 4 ≤ t := hT4.trans htT
  have htR : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith only [htR]
  have hr : 0 < 3 * ((t : ℝ) + 1) * twoLoopSpacing ℓ_conf M₁ j :=
    mul_pos (mul_pos (by norm_num) (by linarith only [ht0])) ha
  have hc₀ : 0 < (twoLoopSpacing ℓ_conf M₁ j)⁻¹ ^ 8 *
      (3 / (32 * π ^ 4) / (256 * (t : ℝ) ^ 2) ^ 4) :=
    mul_pos (pow_pos (inv_pos.mpr ha) 8)
      (div_pos (by positivity) (pow_pos (mul_pos (by norm_num) (pow_pos ht0 2)) 4))
  exact ⟨axisBump _ hr, _, mul_pos hθ hc₀,
    floor_on_axisBump (S := stressPair ℓ_conf M₁ K β_sc)
      (cone := fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2) (j := j)
      ha ht4 hθ.le hr (fun _ h ↦ h)
      (fun x w1 w2 w3 ↦ hT (M := twoLoopTorusSide M₁ K j)
        (m := 2 ^ K j * dyadicConfBase M₁ j) rfl htT hside hβ ha x w1 w2 w3) hc⟩

/-! ## Section 6. Conjuncts 41 and 42 of the tower statement for the tuned tower -/

/-- **CONJUNCTS 41 AND 42 FOR THE TUNED TOWER FROM THE TWO CARRIES, SU(2).** Along a two-loop
schedule with positive couplings: if the pair of the pseudoscalar field and the pair of the
component `(0, 1)` of the stress field have the carry `PairCarry` with positive factors (the
second at the gaps in the cone), there are two time-positive test functions and two positive
numbers with which the
floors of the reflected two-point functions of the two centred fields hold at all large
rungs, for the tuned tower with the stress multiplier `β_m a_m⁻⁴`, the exponents
`canonicalReflWiredPUV` and the signs `kroneckerThetaSign higherEmbed`. -/
theorem su2_tunedTower_floors_of_carries (L : IsCompactConnectedSimpleLieGroup G₂)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G₂ d_sc)
    (F_faith : FaithfulGaugeCarrier G₂ d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hchi : L.carrier.wilsonPlaq = χ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ)
    (δβ z_diag z_tr : ℕ → ℝ) (K : ℕ → ℕ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G₂ L β_cross δβ m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    {Higher : Type} (higherEmbed : (Σ h : Higher, Fin (4 ^ (fun _ : Higher ↦ 0) h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁)
    (h0 : PairCarry θ₀ (pseudoPair ℓ_conf M₁ K (twoLoopBetaSchedule G₂ L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G₂ L β_cross δβ) (fun _ ↦ True))
    (h1 : PairCarry θ₁ (stressPair ℓ_conf M₁ K (twoLoopBetaSchedule G₂ L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G₂ L β_cross δβ)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)) :
    ∃ (B_0mp B_st : TimePositiveSchwartz4D) (c_0mp c_st : ℝ),
      let a_lat := twoLoopSpacing ℓ_conf M₁
      let β_G := twoLoopBetaSchedule G₂ L β_cross δβ
      let b_tuned := tunedHypercubicReflWiredTower4D a_lat β_G z_diag (fun _ ↦ 1) z_tr polySub
        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos (fun _ ↦ one_pos)
      let base_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b_tuned
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl canonicalReflWiredPUV
      let θ_sign := kroneckerThetaSign higherEmbed
      0 < c_0mp * ((∫ v : Spacetime4, B_0mp.f v).re) ^ 2 ∧
      0 < c_st * ((∫ v : Spacetime4, B_st.f v).re) ^ 2 ∧
      (∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := a_lat m
        let φ_m := centredShiftScale F_sc.wilsonPlaq
          (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp)))
          (β_G m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
        c_0mp * ((∫ v : Spacetime4, B_0mp.f v).re) ^ 2 ≤
          θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_G m) (cube4 M_m) a_m 2
              ![φ_m, φ_m]
              (reflPairOffDiag B_0mp.R B_0mp.hR B_0mp.t₀ B_0mp.ht₀ B_0mp.f
                B_0mp.hf_bdd B_0mp.hf_pos).1).re) ∧
      (∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := a_lat m
        let φ_m := centredShiftScale F_sc.wilsonPlaq
          (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1))))
          (β_G m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
        c_st * ((∫ v : Spacetime4, B_st.f v).re) ^ 2 ≤
          θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_G m) (cube4 M_m) a_m 2
              ![φ_m, φ_m]
              (reflPairOffDiag B_st.R B_st.hR B_st.t₀ B_st.ht₀ B_st.f
                B_st.hf_bdd B_st.hf_pos).1).re) := by
  obtain ⟨B0, c0, hc0, hf0⟩ := su2_pseudoscalar_floor_of_carry L F_sc hplaq hchi hℓ M₁ K
    (twoLoopBetaSchedule G₂ L β_cross δβ) hθ₀ h0
  obtain ⟨B1, c1, hc1, hf1⟩ := su2_offdiag_floor_of_carry L F_sc hplaq hchi hℓ M₁ K
    (twoLoopBetaSchedule G₂ L β_cross δβ) hθ₁ h1
  refine ⟨B0, B1, c0, c1, ?_⟩
  refine tunedTower_pseudoscalar_and_betaSq_stress_floors_on_ymExpect4D F_sc L F_faith hplaq
    hℓ (z_lo := 1) one_pos hc0 hc1 M₁ β_cross δβ (twoLoopBetaSchedule G₂ L β_cross δβ) z_diag
    (fun _ ↦ 1) z_tr K polySub hβ_pos hzd_pos (fun _ ↦ le_rfl) higherEmbed B0 B1 ?_ ?_
  · filter_upwards [hf0] with m hm x hx
    have h := hm x hx
    rw [hplaq, hchi, mul_neg]
    exact h
  · filter_upwards [hf1] with m hm x hx
    have h := hm x hx
    rw [hplaq, hchi, one_pow, one_mul, mul_neg]
    exact h

end

end Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D
