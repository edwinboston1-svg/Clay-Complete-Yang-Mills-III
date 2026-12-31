/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExcessAtTheLargeRungsWithTheStressFieldFromTheLawsOfTheCellsOfTheRungs4D
import Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
import Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
import Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D

/-!
# The three numbers of the excess at a rung as covariances of one block step at the weight of
# each level

Namespace
`Aperanton.NumbersOfTheExcessAtARungAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D`.

## What it binds

The three numbers of the excess of the third cumulant with the stress field at a rung of the
two-loop schedule: `rungPairing` (root 2252), `rungStressPairing` and `rungStressThird` (root
2451), with the smeared fields `rungSmeared` (root 2219) and `rungStress` (root 2451), the
pairing `reflPairing` and the third cumulant `reflCumulant3` of a reflected pair (root 2209);
the split of Wilson's mean of a product through the levels of a ladder of block steps
(`ymExpect4D_mul_sub_eq_sum_levelCov`, with `levelMean`, `towerBlock`, `levelCov`, root 2589);
the equality of the lattice of a rung with the finest lattice of the ladder over the box of a
lower level (`clause_box_eq`, root 2391) and the transport of configurations along an equality
of boxes (`castCfg`, `ymExpect4D_castCfg`, root 892); the invariance of Wilson's mean under the
reflection of the time (`ymExpect4D_reflLinkConfig0`).

## What it defines

For a rung `m`, a level `s₁ ≤ m`, the ladder of `m - s₁` block steps over the box
`cube4 (uvCoarseSide M₁ K s₁ m)` of the level `s₁`, and functions `H`, `Fn` of the fields of
the rung:

1. `onLadder M₁ K hsm Φ`: a function `Φ` of the fields of the rung read on the finest lattice
   of the ladder.
2. `rungLevelBase s aSeq β₀ M₁ K hsm H Fn c`: THE TERM OF THE LEVEL `s₁`: the mean, under the
   law of the coarsest level of the ladder, of the block of `H` times the block of `Fn` less
   `c`.
3. `rungLevelCov s aSeq β₀ M₁ K hsm H Fn j`: THE COVARIANCE OF THE LEVEL `j` OF THE LADDER
   (`levelCov` of root 2589): the mean over the fields of the level `j` of the ladder of the
   covariance, under ONE block step whose fine weight is the weight of the level `j + 1`, of
   the blocks of `H` and of `Fn` at the level `j + 1`. The level `j` of the ladder is the level
   `s₁ + j` of the schedule.

## What it proves

1. `ymExpect4D_mul_sub_eq_sum_levelCov_cast`: THE SPLIT ON A LATTICE EQUAL TO THE FINEST ONE.
   For a lattice `N₂` equal to the finest lattice of a ladder of `r` block steps over `Nc` and
   continuous `H`, `Fn` of the fields of `N₂`: Wilson's mean of `H (Fn - c)` is the mean at the
   level `0` of the block of `H` times the block of `Fn` less `c`, plus the sum over `j < r` of
   the covariances of the levels (root 2589 through `castCfg`).
2. `continuous_onLadder`, `rung_expect_mul_sub_eq_levels`: for continuous `H`, `Fn` of the
   fields of the rung `m` and `s₁ ≤ m`: Wilson's mean of `H (Fn - c)` on the lattice of the rung
   is `rungLevelBase H Fn c` plus the sum over `j < m - s₁` of `rungLevelCov H Fn j`.
3. `reflCumulant3_eq_expect_mul_sub`: THE THIRD CUMULANT OF A REFLECTED PAIR IS A MEAN OF A
   PRODUCT. For a continuous class function `s` with `s u⁻¹ = s u` and continuous `A`, `B`,
   `D`: `reflCumulant3 s β N A B D` is Wilson's mean of the reflected `A` times the reflected
   `B` times `D` less Wilson's mean of `D`.
4. `continuous_rungSmeared`, `continuous_rungStress`: the smeared cube field and the smeared
   stress field of a symbol at a rung are continuous.
5. THE THREE NUMBERS (`rungPairing_eq_levels`, `rungStressPairing_eq_levels`,
   `rungStressThird_eq_levels`). For every faithful carrier, every schedule, every sharpness
   sequence, every rung `m` and every level `s₁ ≤ m`: `rungPairing x y m` is
   `rungLevelBase H Fn 0` plus the sum over `j < m - s₁` of `rungLevelCov H Fn j`, with `H` the
   reflected smeared cube field of `x` and `Fn` the smeared cube field of `y`;
   `rungStressPairing x m` is the same with the smeared stress field of `x` in both places; and
   `rungStressThird x₀ x₁ x₂ m` is `rungLevelBase H Fn c` plus the sum of `rungLevelCov H Fn j`,
   with `H` the product of the reflected smeared cube fields of `x₀` and `x₁`, `Fn` the smeared
   stress field of `x₂` and `c` Wilson's mean of `Fn`.

## From which hypotheses

Every statement is an identity. Statements 1 and 2 take a continuous plaquette function
invariant under conjugation and continuous functions; statement 3 takes in addition
`s u⁻¹ = s u`; statement 5 takes `s₁ ≤ m` and no other hypothesis.

## The row

Root 2589 splits Wilson's mean of a product `H (F - c)` on the finest lattice of a ladder into
the mean at the coarsest level of the product of the blocks and the covariances of one block
step at the weight of each level; root 2587 holds the same split in the letters of the ladder's
pairs. Root 2498 holds the third cumulant through a ladder in one step from the finest to the
coarsest level (the law of total cumulance, with the pinned block of root 970). Root 2519
writes the three numbers of the excess at a rung as sums over the cells of the rung. Here the
three numbers are means of products on the lattice of the rung, which is the finest lattice of
the ladder over the box of every lower level, so that the split of root 2589 applies to each:
the pairings with `c = 0`, and the third cumulant as the covariance of the product of the two
reflected cube fields with the stress field. Searched on 2026-12-25 before the module was
written: the only module of the library that names a number of a rung (`rungPairing`,
`rungStressPairing`, `rungStressThird`) together with `levelCov`, `levelPairing`, `pinnedBlock`
or `ladderMean` is root 2498, in its header.

## The constants at the values the hypotheses force

No constant enters. The ladder of the statement 5 has `m - s₁` block steps; its level `j` is the
level `s₁ + j` of the schedule, its coupling is the coupling `β_sc m` of the rung at every
level, and the weight of its level `j + 1` is `towerLevelWeight … (m - s₁) (j + 1)` of root
845: Wilson's weight of the rung carried down `m - s₁ - j - 1` block steps.

## The controls

At `s₁ = m` the ladder has no step, the sum is empty, and the statement 5 reads: the number of
the rung is the mean of the product on the lattice of the rung (`towerBlock_top`,
`levelMean_top` of root 2589). With `H = 1` every covariance of a level is zero and
`rung_expect_mul_sub_eq_levels` reads: Wilson's mean of `Fn - c` is the mean of the block of
`Fn` at the level `s₁` less `c` (`levelMean_towerBlock` of root 2589).

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`StressExcessAtLargeRungs`, root 2489): each of its three numbers at a
rung is the term of a lower level plus covariances of one block step at the weight of each
level, the law whose conditional moments on the chart set of a region root 2593 bounds once
the chart potential of the level has a modulus.

## The names it supplies

`ymExpect4D_mul_sub_eq_sum_levelCov_cast`; `onLadder`; `continuous_onLadder`; `rungLevelBase`;
`rungLevelCov`; `rung_expect_mul_sub_eq_levels`; `reflCumulant3_eq_expect_mul_sub`;
`continuous_rungSmeared`; `continuous_rungStress`; `rungPairing_eq_levels`;
`rungStressPairing_eq_levels`; `rungStressThird_eq_levels`.

## The domain of the statements

Statements 1 to 3: every compact second countable Hausdorff group, every continuous plaquette
function invariant under conjugation (and under inversion in 3), every sharpness sequence,
every coupling. Statements 4 and 5: every faithful carrier, every two-loop torus side and
spacing of the library, every coupling sequence, every rung and every lower level.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.NumbersOfTheExcessAtARungAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D

noncomputable section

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
  continuous_plaqStressTensorField)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStress rungStressPairing rungStressThird)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVOctaveScales4D (uvCoarseSide)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (clause_box_eq)
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
  (castCfg continuous_castCfg ymExpect4D_castCfg)
open Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D

/-! ## Section 1. The split of a mean of a product on a lattice equal to the finest one -/

/-- **(1) `ymExpect4D_mul_sub_eq_sum_levelCov_cast`.** THE SPLIT ON A LATTICE EQUAL TO THE
    FINEST ONE OF THE LADDER: for a lattice `N₂` equal to the finest lattice of a ladder of `r`
    block steps over `Nc`, Wilson's mean of `H (Fn - c)` on `N₂` is the mean at the level `0`
    of the block of `H` times the block of `Fn` less `c`, plus the sum over `j < r` of the
    covariances of the levels; the blocks are those of `H` and `Fn` read on the finest lattice
    of the ladder. -/
theorem ymExpect4D_mul_sub_eq_sum_levelCov_cast
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) {N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₂ μ)]
    (h : scaleBox4D r Nc = N₂) {H Fn : (Link4D N₂ → G) → ℝ} (hH : Continuous H)
    (hF : Continuous Fn) (c : ℝ) :
    ymExpect4D G s β₀ N₂ (fun U ↦ H U * (Fn U - c)) =
      levelMean s aSeq β₀ Nc r 0
          (fun X ↦ towerBlock s aSeq β₀ Nc r (fun U ↦ H (castCfg h U)) 0 X *
            (towerBlock s aSeq β₀ Nc r (fun U ↦ Fn (castCfg h U)) 0 X - c)) +
        ∑ j ∈ Finset.range r,
          levelCov s aSeq β₀ Nc r (fun U ↦ H (castCfg h U)) (fun U ↦ Fn (castCfg h U))
            j := by
  have hc := continuous_castCfg (G := G) h
  have hH' : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ H (castCfg h U)) :=
    hH.comp hc
  have hF' : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ Fn (castCfg h U)) :=
    hF.comp hc
  have hcast := ymExpect4D_castCfg G s β₀ h (fun U ↦ H U * (Fn U - c))
  rw [← hcast]
  exact ymExpect4D_mul_sub_eq_sum_levelCov hs hs_conj aSeq β₀ Nc r hH' hF' c

/-! ## Section 2. The ladder of a rung over the box of a lower level -/

section Defs

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **(2) `onLadder`.** A function of the fields of the rung `m`, read on the finest lattice of
    the ladder of `m - s₁` block steps over the box of the level `s₁`. -/
def onLadder (M₁ : ℕ) (K : ℕ → ℕ) {s₁ m : ℕ} (hsm : s₁ ≤ m)
    (Φ : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ) :
    (Link4D (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m))) → G) → ℝ :=
  fun U ↦ Φ (castCfg (clause_box_eq K hsm) U)

end Defs

/-- **(2) `continuous_onLadder`.** A continuous function of the fields of the rung is
    continuous on the finest lattice of the ladder. -/
theorem continuous_onLadder {G : Type*} [TopologicalSpace G] (M₁ : ℕ) (K : ℕ → ℕ)
    {s₁ m : ℕ} (hsm : s₁ ≤ m)
    {Φ : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (onLadder M₁ K hsm Φ) :=
  hΦ.comp (continuous_castCfg (clause_box_eq K hsm))

section Defs

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **(2) `rungLevelBase`.** THE TERM OF THE LEVEL `s₁`: the mean, under the law of the
    coarsest level of the ladder of the rung `m` over the box of the level `s₁`, of the block
    of `H` times the block of `Fn` less `c`. -/
def rungLevelBase (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    {s₁ m : ℕ} (hsm : s₁ ≤ m)
    (H Fn : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ) (c : ℝ) : ℝ :=
  levelMean s aSeq β₀ (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁) 0
    (fun X ↦
      towerBlock s aSeq β₀ (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁)
          (onLadder M₁ K hsm H) 0 X *
        (towerBlock s aSeq β₀ (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁)
          (onLadder M₁ K hsm Fn) 0 X - c))

/-- **(2) `rungLevelCov`.** THE COVARIANCE OF THE LEVEL `j` OF THE LADDER of the rung `m` over
    the box of the level `s₁`: the mean over the fields of the level `j` of the covariance,
    under one block step whose fine weight is the weight of the level `j + 1`, of the blocks of
    `H` and of `Fn` at the level `j + 1`. -/
def rungLevelCov (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    {s₁ m : ℕ} (hsm : s₁ ≤ m)
    (H Fn : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ) (j : ℕ) : ℝ :=
  levelCov s aSeq β₀ (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁) (onLadder M₁ K hsm H)
    (onLadder M₁ K hsm Fn) j

end Defs

/-- **(2) `rung_expect_mul_sub_eq_levels`.** THE SPLIT ON THE LATTICE OF A RUNG: for continuous
    `H`, `Fn` of the fields of the rung `m` and a level `s₁ ≤ m`, Wilson's mean of `H (Fn - c)`
    is the term of the level `s₁` plus the sum over `j < m - s₁` of the covariances of the
    levels of the ladder. -/
theorem rung_expect_mul_sub_eq_levels
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M₁ : ℕ)
    [NeZero M₁] (K : ℕ → ℕ) {s₁ m : ℕ} (hsm : s₁ ≤ m)
    {H Fn : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ} (hH : Continuous H)
    (hF : Continuous Fn) (c : ℝ) :
    ymExpect4D G s β₀ (cube4 (twoLoopTorusSide M₁ K m)) (fun U ↦ H U * (Fn U - c)) =
      rungLevelBase s aSeq β₀ M₁ K hsm H Fn c +
        ∑ j ∈ Finset.range (m - s₁), rungLevelCov s aSeq β₀ M₁ K hsm H Fn j := by
  unfold rungLevelBase rungLevelCov onLadder
  exact ymExpect4D_mul_sub_eq_sum_levelCov_cast hs hs_conj aSeq β₀
    (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁) (clause_box_eq K hsm) hH hF c

/-! ## Section 3. The third cumulant of a reflected pair as a mean of a product -/

/-- **(3) `reflCumulant3_eq_expect_mul_sub`.** THE THIRD CUMULANT OF A REFLECTED PAIR IS A MEAN
    OF A PRODUCT: for a continuous class function `s` with `s u⁻¹ = s u` and continuous `A`,
    `B`, `D`, the third cumulant of the reflected pair `A`, `B` with `D` is Wilson's mean of
    the reflected `A` times the reflected `B` times `D` less Wilson's mean of `D`. -/
theorem reflCumulant3_eq_expect_mul_sub
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {A B D : (Link4D N → G) → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hD : Continuous D) :
    reflCumulant3 s β N A B D =
      ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) *
        (D U - ymExpect4D G s β N D)) := by
  have hAθ : Continuous (fun U : Link4D N → G ↦ A (reflLinkConfig0 U)) :=
    hA.comp (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  have hBθ : Continuous (fun U : Link4D N → G ↦ B (reflLinkConfig0 U)) :=
    hB.comp (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  have hH : Continuous (fun U : Link4D N → G ↦
      A (reflLinkConfig0 U) * B (reflLinkConfig0 U)) := hAθ.mul hBθ
  have hHD : Continuous (fun U : Link4D N → G ↦
      A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * D U) := hH.mul hD
  have hcH : Continuous (fun U : Link4D N → G ↦
      ymExpect4D G s β N D * (A (reflLinkConfig0 U) * B (reflLinkConfig0 U))) :=
    continuous_const.mul hH
  have e : (fun U : Link4D N → G ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) *
        (D U - ymExpect4D G s β N D)) =
      fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * D U -
        ymExpect4D G s β N D * (A (reflLinkConfig0 U) * B (reflLinkConfig0 U)) := by
    funext U
    ring
  rw [e, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hHD hcH,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (ymExpect4D G s β N D)
      (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U)),
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N
      (fun U ↦ A U * B U)]
  unfold reflCumulant3
  ring

/-! ## Section 4. The three numbers of the excess at a rung -/

/-- **(4) `continuous_rungSmeared`.** The smeared cube field of a symbol at a rung is
    continuous. -/
theorem continuous_rungSmeared
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ) (x : Sym) :
    Continuous (rungSmeared F ℓ_conf M₁ K β_sc m x) :=
  continuous_smeared _ _ _ (fun z ↦ continuous_faithfulRescaledCubeField F _ _ _ z) x.1

/-- **(4) `continuous_rungStress`.** The smeared stress field of a symbol at a rung is
    continuous. -/
theorem continuous_rungStress
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (x : Sym) :
    Continuous (rungStress F ℓ_conf M₁ K m x) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  exact continuous_smeared _ _ _
    (fun z ↦ continuous_const.mul (continuous_plaqStressTensorField hs 0 0 z)) x.1

/-- **(5) `rungPairing_eq_levels`.** THE PAIRING OF TWO SYMBOLS AT A RUNG THROUGH THE LEVELS OF
    ITS LADDER: for a level `s₁ ≤ m`, the pairing at the rung `m` is the term of the level `s₁`
    plus the sum over `j < m - s₁` of the covariances of one block step at the weight of each
    level, for the reflected smeared cube field of the first symbol and the smeared cube field
    of the second. -/
theorem rungPairing_eq_levels
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (aSeq : ℕ → ℝ)
    {s₁ m : ℕ} (hsm : s₁ ≤ m) (x y : Sym) :
    rungPairing F ℓ_conf M₁ K β_sc x y m =
      rungLevelBase F.wilsonPlaq aSeq (β_sc m) M₁ K hsm
          (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x (reflLinkConfig0 U))
          (rungSmeared F ℓ_conf M₁ K β_sc m y) 0 +
        ∑ j ∈ Finset.range (m - s₁),
          rungLevelCov F.wilsonPlaq aSeq (β_sc m) M₁ K hsm
            (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x (reflLinkConfig0 U))
            (rungSmeared F ℓ_conf M₁ K β_sc m y) j := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs_conj : ∀ g u : G, F.wilsonPlaq (g * u * g⁻¹) = F.wilsonPlaq u :=
    fun g u ↦ charPlaq_conj G F.rep g u
  have hx : Continuous (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      rungSmeared F ℓ_conf M₁ K β_sc m x (reflLinkConfig0 U)) :=
    (continuous_rungSmeared F ℓ_conf M₁ K β_sc m x).comp
      (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  have h := rung_expect_mul_sub_eq_levels hs hs_conj aSeq (β_sc m) M₁ K hsm hx
    (continuous_rungSmeared F ℓ_conf M₁ K β_sc m y) 0
  simp only [sub_zero] at h
  exact h

/-- **(5) `rungStressPairing_eq_levels`.** THE PAIRING OF THE STRESS FIELD OF A SYMBOL WITH
    ITSELF AT A RUNG THROUGH THE LEVELS OF ITS LADDER: for a level `s₁ ≤ m`, the term of the
    level `s₁` plus the sum over `j < m - s₁` of the covariances of one block step at the weight
    of each level, for the reflected smeared stress field and the smeared stress field of the
    symbol. -/
theorem rungStressPairing_eq_levels
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (aSeq : ℕ → ℝ)
    {s₁ m : ℕ} (hsm : s₁ ≤ m) (x : Sym) :
    rungStressPairing F ℓ_conf M₁ K β_sc x m =
      rungLevelBase F.wilsonPlaq aSeq (β_sc m) M₁ K hsm
          (fun U ↦ rungStress F ℓ_conf M₁ K m x (reflLinkConfig0 U))
          (rungStress F ℓ_conf M₁ K m x) 0 +
        ∑ j ∈ Finset.range (m - s₁),
          rungLevelCov F.wilsonPlaq aSeq (β_sc m) M₁ K hsm
            (fun U ↦ rungStress F ℓ_conf M₁ K m x (reflLinkConfig0 U))
            (rungStress F ℓ_conf M₁ K m x) j := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs_conj : ∀ g u : G, F.wilsonPlaq (g * u * g⁻¹) = F.wilsonPlaq u :=
    fun g u ↦ charPlaq_conj G F.rep g u
  have hx : Continuous (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      rungStress F ℓ_conf M₁ K m x (reflLinkConfig0 U)) :=
    (continuous_rungStress F ℓ_conf M₁ K m x).comp
      (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  have h := rung_expect_mul_sub_eq_levels hs hs_conj aSeq (β_sc m) M₁ K hsm hx
    (continuous_rungStress F ℓ_conf M₁ K m x) 0
  simp only [sub_zero] at h
  exact h

/-- **(5) `rungStressThird_eq_levels`.** THE THIRD CUMULANT OF THE REFLECTED PAIR WITH THE
    STRESS FIELD AT A RUNG THROUGH THE LEVELS OF ITS LADDER: for a level `s₁ ≤ m`, the term of
    the level `s₁` plus the sum over `j < m - s₁` of the covariances of one block step at the
    weight of each level, for the product of the reflected smeared cube fields of the first two
    symbols and the smeared stress field of the third, centred at its Wilson mean. -/
theorem rungStressThird_eq_levels
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (aSeq : ℕ → ℝ)
    {s₁ m : ℕ} (hsm : s₁ ≤ m) (x₀ x₁ x₂ : Sym) :
    rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m =
      rungLevelBase F.wilsonPlaq aSeq (β_sc m) M₁ K hsm
          (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U) *
            rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U))
          (rungStress F ℓ_conf M₁ K m x₂)
          (ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (rungStress F ℓ_conf M₁ K m x₂)) +
        ∑ j ∈ Finset.range (m - s₁),
          rungLevelCov F.wilsonPlaq aSeq (β_sc m) M₁ K hsm
            (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U) *
              rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U))
            (rungStress F ℓ_conf M₁ K m x₂) j := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs_conj : ∀ g u : G, F.wilsonPlaq (g * u * g⁻¹) = F.wilsonPlaq u :=
    fun g u ↦ charPlaq_conj G F.rep g u
  have hs_inv : ∀ u : G, F.wilsonPlaq u⁻¹ = F.wilsonPlaq u := fun u ↦ charPlaq_inv G F.rep u
  have h0 := continuous_rungSmeared F ℓ_conf M₁ K β_sc m x₀
  have h1 := continuous_rungSmeared F ℓ_conf M₁ K β_sc m x₁
  have h2 := continuous_rungStress F ℓ_conf M₁ K m x₂
  have hH : Continuous (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U) *
        rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U)) :=
    (h0.comp (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)).mul
      (h1.comp (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G))
  have hc : rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m =
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U) *
            rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U) *
          (rungStress F ℓ_conf M₁ K m x₂ U -
            ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (rungStress F ℓ_conf M₁ K m x₂))) :=
    reflCumulant3_eq_expect_mul_sub hs hs_conj hs_inv (β_sc m) _ h0 h1 h2
  rw [hc]
  exact rung_expect_mul_sub_eq_levels hs hs_conj aSeq (β_sc m) M₁ K hsm hH h2 _

end

end Aperanton.NumbersOfTheExcessAtARungAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
