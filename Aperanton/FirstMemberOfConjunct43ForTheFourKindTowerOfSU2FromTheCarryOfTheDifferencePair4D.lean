/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThirdFloorOfTheTowerWithFourKindsFromThePairOfTheDifferenceFieldAndItsState4D
import Aperanton.FloorsOfTheReflectedPairsOfThePseudoscalarAndStressFieldsOfSU2FromACarry4D
import Aperanton.LawOfTheDifferenceOfTwoCurvatureComponentsOfSU2AtTheScaleOfTheLattice4D

/-!
# The first member of conjunct 43 for the four-kind tower of SU(2) from the carry of the pair

Namespace `Aperanton.FourKindTowerDifferencePairCarryOfSU2`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's weight of SU(2) with the fundamental plaquette function, the lattice field
`ivfsWeylCurvDiff` (the difference of two raw curvature components), its law at the scale of
the lattice (root 2542), the carry `PairCarry` and the test function `axisBump` of root 2530,
the tower with four-kind curvature rows `withFourKindRows` (root 2553) and the first member of
conjunct 43 of the tower statement in the form of root 693.

## What it proves

* `curvDiff_congr`, `su2_curvDiff_eq`: the difference field of a representation depends on the
  representation through the real part of its character; for a group datum of SU(2) with the
  fundamental plaquette function it is the difference field of the fundamental representation.
* `su2_curvDiff_mean_zero`: the difference field of SU(2) has mean zero at every site.
* `su2_curvDiff_level`: ONE LEVEL. There is `T₀ ≥ 4` such that on an even torus of the side
  `M ≥ 16 t³⁶`, `t ≥ T₀`, at `β ≥ t³⁰⁰`, for every weight `w ≥ 0` and every pair whose cells are
  between `t` and `8 t - 1` apart with their gap `n` in the cone `15 |n|² ≤ 16 n₀²`: `w` times
  the mean of the product of the difference field at the two cells is at most
  `-w · 48 / (π⁴ (256 t²)⁴ β²)`.
* `diffPair`, `DiffPairCarry`: the pair `ζW_m² a_m⁻⁸ ⟨D D⟩` at the rung `m`, and its carry
  `PairCarry θ` on the cone.
* `su2_curvDiff_floor_of_carry`, `su2_curvDiff_floor_at_carrier_of_carry`: IF the pair has the
  carry with a factor `θ > 0`, THEN there are a time-positive test function `B` and `c > 0`
  with `c ≤ -diffPair m x` at all large rungs on the support of the reflected pair of `B`.
* `su2_fourKindTower_weyl_excited_of_carry`: IF the pair has the carry with a factor `θ > 0`
  along a two-loop schedule, THEN at every lattice limit of the mixed Schwinger functions of
  the centred tower with four-kind rows on any tower there is a curvature channel whose state
  is orthogonal to the vacuum and outside the span of the scalar, the pseudoscalar and the
  sixteen stress states: the first member of conjunct 43 of the tower statement.

## The constants at the values the hypotheses force

At the level `j` of the carry, with the window `t` and the spacing `a_j`, the floor is
`c = θ ζW_j² a_j⁻⁸ · 48 / (π⁴ (256 t²)⁴ β_j²)`, positive; the test function is the bump at the
distance `3 (t + 1) a_j` on the axis `0`. The carry asks, at all large rungs `m` and at the
pairs of the window of the level `j`, `ζW_m² a_m⁻⁸ ⟨D D⟩_m ≤ θ ζW_j² a_j⁻⁸ ⟨D D⟩_j`: the pair
with the factor of the fourth kind keeps a fraction `θ` of its negative value at one level.

## The controls

With `ζW = 1` the carry is the carry of the pair with the factor `a_m⁻⁸` alone, the scale of
the tower of root 846. The cone is the cone of roots 2530 and 2542; outside it the law of root
2542 does not give a sign. The level law asks an even side and `2 ≤ M / 2`.

## The field it works towards

The tower statement at the class with growth (root 2550; the argument `hfb` of the end
theorems, retyped): the first member of its conjunct 43 for the tower with four kinds, FROM
ONE hypothesis, the carry `DiffPairCarry`. The carry is held by no statement of the library.
It concludes no clause of the tower statement.
-/

set_option autoImplicit false

namespace Aperanton.FourKindTowerDifferencePairCarryOfSU2

noncomputable section

section LevelAndCarry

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
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D
open Aperanton.LawOfTheDifferenceOfTwoCurvatureComponents4D
  (su2_curvDiff_pair_cone curvQuadRaw_eq_bilinear)
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D (ivfsWeylCurvDiff)

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## Section 1. The difference field through the character, and its mean -/

/-- **The difference of two curvature components depends on the representation through the
real part of its character**: two continuous unitary representations with one real character
have one difference field, at every site and every configuration. -/
theorem curvDiff_congr {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d d' : ℕ}
    (R : ContUnitaryRep G d) (R' : ContUnitaryRep G d') (h : charPlaq G R = charPlaq G R')
    (y : Site4D N) (U : Link4D N → G) :
    ivfsWeylCurvDiff R y U = ivfsWeylCurvDiff R' y U := by
  unfold ivfsWeylCurvDiff
  rw [curvQuadRaw_eq_bilinear R, curvQuadRaw_eq_bilinear R, curvQuadRaw_eq_bilinear R',
    curvQuadRaw_eq_bilinear R', h]

/-- For a group datum of SU(2) whose plaquette function is the fundamental one, the difference
field of its carrier is the difference field of the fundamental representation. -/
theorem su2_curvDiff_eq (L : IsCompactConnectedSimpleLieGroup G₂)
    (hchi : L.carrier.wilsonPlaq = χ) {N : Fin 4 → ℕ} (y : Site4D N) (U : Link4D N → G₂) :
    ivfsWeylCurvDiff L.carrier.rep y U = ivfsWeylCurvDiff su2FundRep y U :=
  curvDiff_congr L.carrier.rep su2FundRep hchi y U

/-- **The difference field of SU(2) has mean zero** at every site, every coupling and every
side. -/
theorem su2_curvDiff_mean_zero (L : IsCompactConnectedSimpleLieGroup G₂) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G₂ d_sc) (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = χ) {M : ℕ} [NeZero M] (β : ℝ) (z : Site4D (cube4 M)) :
    ymExpect4D G₂ χ β (cube4 M) (ivfsWeylCurvDiff su2FundRep z) = 0 := by
  have hbare := (canonicalReflWired_threeFloor_obs_and_zero_mean F_sc L F_sc hplaq
    (ℓ_conf := 1) one_pos 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)).1
  have h2 : ymExpect4D G₂ L.carrier.wilsonPlaq β (cube4 M)
      (ivfsWeylCurvDiff L.carrier.rep (0 : Site4D (cube4 M))) = 0 := (hbare M β 2).2.2.2.1
  have hs := (hbare M β 2).2.1
  rw [ymExpect4D_site_const χ β (ivfsWeylCurvDiff su2FundRep)
    (fun x v U ↦ by
      rw [← su2_curvDiff_eq L hchi, ← su2_curvDiff_eq L hchi]
      exact hs x v U) z]
  have e : ivfsWeylCurvDiff su2FundRep (0 : Site4D (cube4 M)) =
      ivfsWeylCurvDiff L.carrier.rep (0 : Site4D (cube4 M)) :=
    funext fun U ↦ (su2_curvDiff_eq L hchi 0 U).symm
  rw [e, ← hchi]
  exact h2

/-! ## Section 2. One level of SU(2) -/

/-- **ONE LEVEL OF SU(2), THE DIFFERENCE FIELD.** There is `T₀ ≥ 4` such that on an even torus
of the side `M ≥ 16 t³⁶`, `t ≥ T₀`, at `β ≥ t³⁰⁰`, for every weight `w ≥ 0`, every spacing `a`
and every pair whose cells at the spacing `a` are between `t` and `8 t - 1` apart with their
gap `n` in the cone `15 |n|² ≤ 16 n₀²`: `w` times the mean of the product of the difference
field at the cells of the two points is at most `-w · 48 / (π⁴ (256 t²)⁴ β²)`. -/
theorem su2_curvDiff_level (L : IsCompactConnectedSimpleLieGroup G₂) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G₂ d_sc) (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = χ) :
    ∃ T₀ : ℕ, 4 ≤ T₀ ∧ ∀ {M m t : ℕ} [NeZero M] {a β w : ℝ}, M = 2 * m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → 0 ≤ w → ∀ x : SpacetimeN 2,
        t ≤ infNormZ4 (cellGap a x) → infNormZ4 (cellGap a x) + 1 ≤ 8 * t →
        15 * normSq (cellGap a x) ≤ 16 * ((cellGap a x 0 : ℤ) : ℝ) ^ 2 →
          w * ymExpect4D G₂ χ β (cube4 M) (fun U ↦
              ivfsWeylCurvDiff su2FundRep (idxSite (cube4 M) (cellIdx a 2 x 0)) U *
                ivfsWeylCurvDiff su2FundRep (idxSite (cube4 M) (cellIdx a 2 x 1)) U) ≤
            -(w * (48 / π ^ 4 / (256 * (t : ℝ) ^ 2) ^ 4 / β ^ 2)) := by
  obtain ⟨T₁, hT⟩ := su2_curvDiff_pair_cone
  refine ⟨max T₁ 4, le_max_right _ _, ?_⟩
  intro M m t _ a β w he ht hM hb hw x hw1 hw2 hcone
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
  rw [su2_curvDiff_mean_zero L F_sc hplaq hchi β (idxSite (cube4 M) (cellIdx a 2 x 0)),
    zero_mul, sub_zero] at hlaw
  rw [idxSite_one_eq]
  have hQ : 0 < normSq (cellGap a x) := normSq_pos_of_infNorm (by omega)
  have hN : (infNormZ4 (cellGap a x) : ℝ) ≤ 8 * (t : ℝ) := by
    have h1 : infNormZ4 (cellGap a x) ≤ 8 * t := by omega
    exact_mod_cast h1
  have h5 : (infNormZ4 (cellGap a x) : ℝ) ^ 2 ≤ (8 * (t : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
  have hQt : normSq (cellGap a x) ≤ 256 * (t : ℝ) ^ 2 := by
    nlinarith only [normSq_le (cellGap a x), h5]
  have e : (-48 : ℝ) / π ^ 4 = -(48 / π ^ 4) := by ring
  rw [e] at hlaw
  exact (pair_level_floor hQ hQt (by positivity) hβ hw hlaw).1

/-! ## Section 3. The pair at the rungs of a schedule, and its floor from the carry -/

/-- The pair of the difference field at the rung `m`, with the factor of the fourth kind:
`ζW_m² a_m⁻⁸` times the mean, under Wilson's weight of SU(2) on the torus of the rung, of the
product of the field at the cells of the two points. -/
def diffPair (ζW : ℕ → ℝ) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (m : ℕ) (x : SpacetimeN 2) : ℝ :=
  (ζW m) ^ 2 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
    ymExpect4D G₂ χ (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (fun U ↦
      ivfsWeylCurvDiff su2FundRep
          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
        ivfsWeylCurvDiff su2FundRep
          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U)

/-- **THE CARRY OF THE PAIR OF THE DIFFERENCE FIELD WITH THE FACTOR OF THE FOURTH KIND**: the
carry `PairCarry θ` of root 2530 for `diffPair`, along the spacings, sides and couplings of a
schedule, at the pairs whose gap `n` of cells is in the cone `15 |n|² ≤ 16 n₀²`. -/
def DiffPairCarry (θ : ℝ) (ζW : ℕ → ℝ) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_sc : ℕ → ℝ) : Prop :=
  PairCarry θ (diffPair ζW ℓ_conf M₁ K β_sc) (twoLoopSpacing ℓ_conf M₁)
    (twoLoopTorusSide M₁ K) β_sc (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)

/-- **THE FLOOR OF THE PAIR OF THE DIFFERENCE FIELD FROM ITS CARRY.** If the pair of the
difference field of SU(2) with a positive factor `ζW` has the carry `DiffPairCarry θ` with
`θ > 0` along a schedule, there are a time-positive test function `B` and `c > 0` such that at
all large rungs `m`, at every pair of the support of the reflected pair of `B`:
`c ≤ -diffPair m x`. -/
theorem su2_curvDiff_floor_of_carry (L : IsCompactConnectedSimpleLieGroup G₂)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G₂ d_sc)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hchi : L.carrier.wilsonPlaq = χ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc ζW : ℕ → ℝ)
    (hW : ∀ m : ℕ, 0 < ζW m) {θ : ℝ} (hθ : 0 < θ)
    (hcarry : DiffPairCarry θ ζW ℓ_conf M₁ K β_sc) :
    ∃ (B : TimePositiveSchwartz4D) (c : ℝ), 0 < c ∧ ∀ᶠ m in atTop, ∀ x : SpacetimeN 2,
      OnSupport B x → c ≤ -diffPair ζW ℓ_conf M₁ K β_sc m x := by
  obtain ⟨T₀, hT4, hT⟩ := su2_curvDiff_level L F_sc hplaq hchi
  obtain ⟨j, t, htT, hside, hβ, hc⟩ := hcarry T₀
  have ha : 0 < twoLoopSpacing ℓ_conf M₁ j :=
    (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 j
  have ht4 : 4 ≤ t := hT4.trans htT
  have htR : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith only [htR]
  have hβpos : 0 < β_sc j := lt_of_lt_of_le (pow_pos ht0 300) hβ
  have hr : 0 < 3 * ((t : ℝ) + 1) * twoLoopSpacing ℓ_conf M₁ j :=
    mul_pos (mul_pos (by norm_num) (by linarith only [ht0])) ha
  have hw : 0 < (ζW j) ^ 2 * (twoLoopSpacing ℓ_conf M₁ j)⁻¹ ^ 8 :=
    mul_pos (pow_pos (hW j) 2) (pow_pos (inv_pos.mpr ha) 8)
  have hc₀ : 0 < (ζW j) ^ 2 * (twoLoopSpacing ℓ_conf M₁ j)⁻¹ ^ 8 *
      (48 / π ^ 4 / (256 * (t : ℝ) ^ 2) ^ 4 / β_sc j ^ 2) :=
    mul_pos hw
      (div_pos (div_pos (by positivity) (pow_pos (mul_pos (by norm_num) (pow_pos ht0 2)) 4))
        (pow_pos hβpos 2))
  exact ⟨axisBump _ hr, _, mul_pos hθ hc₀,
    floor_on_axisBump (S := diffPair ζW ℓ_conf M₁ K β_sc)
      (cone := fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2) (j := j)
      ha ht4 hθ.le hr (fun _ h ↦ h)
      (fun x w1 w2 w3 ↦ hT (M := twoLoopTorusSide M₁ K j)
        (m := 2 ^ K j * dyadicConfBase M₁ j) rfl htT hside hβ hw.le x w1 w2 w3) hc⟩

/-- **THE FLOOR AT THE CARRIER.** Under the hypotheses of `su2_curvDiff_floor_of_carry`, the
floor in the terms of the plaquette function of the scale carrier and of the difference field
of the carrier of the group datum: `c ≤ ζW_m² a_m⁻⁸` times minus the mean of the product, at
all large rungs on the support of the reflected pair of the test function. -/
theorem su2_curvDiff_floor_at_carrier_of_carry (L : IsCompactConnectedSimpleLieGroup G₂)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G₂ d_sc)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hchi : L.carrier.wilsonPlaq = χ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc ζW : ℕ → ℝ)
    (hW : ∀ m : ℕ, 0 < ζW m) {θ : ℝ} (hθ : 0 < θ)
    (hcarry : DiffPairCarry θ ζW ℓ_conf M₁ K β_sc) :
    ∃ (B : TimePositiveSchwartz4D) (c : ℝ), 0 < c ∧ ∀ᶠ m in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
      c ≤
        (ζW m) ^ 2 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
          (-ymExpect4D G₂ F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦
              ivfsWeylCurvDiff L.carrier.rep
                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
              ivfsWeylCurvDiff L.carrier.rep
                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U)) := by
  obtain ⟨B, c, hc, hf⟩ := su2_curvDiff_floor_of_carry L F_sc hplaq hchi hℓ M₁ K β_sc ζW hW
    hθ hcarry
  refine ⟨B, c, hc, ?_⟩
  filter_upwards [hf] with m hm x hx
  have h := hm x hx
  have e : (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G₂ ↦
        ivfsWeylCurvDiff L.carrier.rep
            (idxSite (cube4 (twoLoopTorusSide M₁ K m))
              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
          ivfsWeylCurvDiff L.carrier.rep
            (idxSite (cube4 (twoLoopTorusSide M₁ K m))
              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U) =
      fun U ↦
        ivfsWeylCurvDiff su2FundRep
            (idxSite (cube4 (twoLoopTorusSide M₁ K m))
              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
          ivfsWeylCurvDiff su2FundRep
            (idxSite (cube4 (twoLoopTorusSide M₁ K m))
              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U :=
    funext fun U ↦ by rw [su2_curvDiff_eq L hchi, su2_curvDiff_eq L hchi]
  rw [e, hplaq, hchi, mul_neg]
  exact h

end LevelAndCarry

section Weld

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D
open Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open scoped InnerProductSpace
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
open Aperanton.ThirdFloorOfTheFourKindTower4D

/-! ## Section 4. The first member of conjunct 43 for the tower with four-kind rows -/

/-- **THE FIRST MEMBER OF CONJUNCT 43 FOR THE TOWER WITH FOUR-KIND ROWS OF SU(2), FROM THE CARRY
OF THE PAIR OF THE DIFFERENCE FIELD.** For a group datum of SU(2) with the fundamental
plaquette function, along a two-loop schedule, for the tower with the four-kind rows on any
tower `T` with a positive factor `ζW` of the fourth kind: if the pair `ζW_m² a_m⁻⁸ ⟨D D⟩` has
the carry `DiffPairCarry θ` with `θ > 0`, then at every lattice limit of the mixed Schwinger
functions of the centred tower there is a curvature channel whose state is orthogonal to the
vacuum and outside the span of the states of the scalar, the pseudoscalar and the sixteen
stress channels. -/
theorem su2_fourKindTower_weyl_excited_of_carry
    (L : IsCompactConnectedSimpleLieGroup SU2Group)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc)
    (F_faith : FaithfulGaugeCarrier SU2Group d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = charPlaq SU2Group su2FundRep)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K ν₀ : ℕ → ℕ) (hν₀ : StrictMono ν₀)
    (T : CurvatureRenormTower4D) (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    {θ : ℝ} (hθ : 0 < θ)
    (hcarry : DiffPairCarry θ ζW ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (μ : ℕ → ℕ) (hμ : StrictMono μ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix :
      IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
        (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
          (twoLoopBetaSchedule SU2Group L β_cross δβ)
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K
            (withFourKindRows T (twoLoopSpacing ℓ_conf M₁) ζs ζp ζT ζW
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hW)))
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix)
    (sys : MCTensorSO4System S S_mix (kroneckerThetaSign nonTagBijectiveEmbed))
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, kroneckerThetaSign nonTagBijectiveEmbed (αs i) : ℝ) : ℂ) *
          S_mix n αs F_s) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    let ch := mcGNSChannelState W_sys hpos_sys
    let Ω_f := mcGNSVacuum W_sys hpos_sys
    ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
      ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
      ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
        ch (embedTag4D (.curvQuad i j k l)) f ≠
          c₀ • ch (embedTag4D .scalar0pp) f +
            c₁ • ch (embedTag4D .pseudoscalar0mp) f +
            ∑ μ' : Fin 4, ∑ ν' : Fin 4,
              c₂ μ' ν' • ch (embedTag4D (.stress2pp μ' ν')) f := by
  obtain ⟨B, c, hc, hf⟩ := su2_curvDiff_floor_at_carrier_of_carry L F_sc hplaq hchi hℓ M₁ K
    (twoLoopBetaSchedule SU2Group L β_cross δβ) ζW hW hθ hcarry
  exact fourKindTower_weyl_excited_of_curvDiff_pair L F_sc F_faith hplaq hℓ hc M₁ β_cross δβ
    K ν₀ hν₀ T ζs ζp ζT ζW hW B hf S μ hμ S_mix hLat_mix sys hTimeRefl

end Weld

end

end Aperanton.FourKindTowerDifferencePairCarryOfSU2
