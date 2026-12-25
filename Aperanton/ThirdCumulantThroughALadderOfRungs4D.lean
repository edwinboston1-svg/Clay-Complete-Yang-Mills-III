/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FourPointCumulantThroughALadderOfRungs4D
import Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D

/-!
# The third cumulant through a ladder of rungs

Namespace `Aperanton.ThirdCumulantThroughALadderOfRungs4D`.

## What it binds

Wilson's mean `ymExpect4D` on the finest box `scaleBox4D r Nc` of a ladder of `r` block steps
with the stapled kernels of the sharpnesses `aSeq`; the mean `ladderMean` under the coarsest
weight `iterStapledBoltzmann4D` and the pinned block `pinnedBlock` of a function of the finest
field (roots 1258 and its sources); the third cumulant `wCum3` (root 2212) and the third
cumulant `reflCumulant3` of a reflected pair with a third function (root 2209).

## What it holds

1. THE POLYNOMIAL AND THE DEFECT (`cum3Of`, `wCum3_eq_cum3Of`, `tripleDefect`). `cum3Of E A B D`
   is the third-cumulant polynomial of three functions under a mean `E`; under Wilson's mean it
   is `wCum3`. `tripleDefect` is the coarsest mean of the pinned block of the product of three
   functions less the product of their pinned blocks.
2. THE THIRD CUMULANT THROUGH THE LADDER, IN DEFECTS (`cum3Of_fine_sub_cum3Of_pinnedBlock`). For
   three continuous functions of the finest field: their third cumulant under Wilson's mean less
   the third cumulant of their pinned blocks under the coarsest weight is the three-fold defect
   less, for each of the three pairs, the pair defect of the pair times the mean of the third
   function.
3. THE LAW OF TOTAL CUMULANCE OF THE THIRD ORDER (`condCov`, `condCum3`, `condCum3_eq`,
   `ladderCov`, `wCum3_through_ladder`). With `condCov` the covariance and `condCum3` the third
   cumulant of the fine field at a fixed coarsest field, and `ladderCov` the covariance under
   the coarsest weight: `wCum3 A B D` is the third cumulant of the three pinned blocks under
   the coarsest weight, plus the coarsest mean of `condCum3 A B D`, plus the three covariances
   under the coarsest weight of the conditional covariance of a pair with the pinned block of
   the third function.
4. THE REFLECTED PAIR WITH A THIRD FUNCTION (`reflCumulant3_through_ladder`). For `A`, `B` of
   mean zero the third cumulant of the reflected pair with `D` is the right side of 3 at
   `A ∘ θ`, `B ∘ θ`, `D`.

## The domain

Compact second countable Hausdorff groups, every continuous plaquette function, every coupling,
every coarsest box, every number of rungs and every sequence of sharpnesses; continuous
functions of the finest field. The statements are identities: they hold no constant.

## The controls

At `r = 0` the pinned block of a function is the function and every conditional term is zero.
`condCum3_eq`: the conditional third cumulant is the cumulant polynomial of the pinned blocks
`P (A B D) - P (A B) P D - P (A D) P B - P (B D) P A + 2 P A P B P D`, the known form. Summed,
the three mixed terms and the conditional term are the defect form of 2 (the proof of 3 is that
sum). The order four of the same law is `cum4Of_fine_sub_cum4Of_pinnedBlock` of root 1258.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`exists_fourPointClause_of_stress_excess`, root 2451;
`StressExcessAtLargeRungs`, root 2489): its number `rungStressThird` is `reflCumulant3` of two
smeared cube fields and a smeared stress field at the rung. 4 reads it at any level of a ladder
as the third cumulant of three pinned blocks under the law of the level plus four terms that
hold a conditional cumulant of the fine field; the pinned blocks and the law of the level are
what the class of a level describes.
-/

set_option autoImplicit false

namespace Aperanton.ThirdCumulantThroughALadderOfRungs4D

open MeasureTheory
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D
open Aperanton.FourPointCumulantThroughALadderOfRungs4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
open Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (reflCumulant3_eq_wCum3_of_mean_zero)

/-- The third-cumulant polynomial of three functions under a mean `E`. -/
noncomputable def cum3Of {Ω : Type*} (E : (Ω → ℝ) → ℝ) (A B D : Ω → ℝ) : ℝ :=
  E (fun ω ↦ A ω * B ω * D ω) - E (fun ω ↦ A ω * B ω) * E D -
    E (fun ω ↦ A ω * D ω) * E B - E (fun ω ↦ B ω * D ω) * E A + 2 * E A * E B * E D

/-- Under Wilson's mean the third-cumulant polynomial is the third cumulant. -/
theorem wCum3_eq_cum3Of {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (A B D : (Link4D N → G) → ℝ) :
    wCum3 s β N A B D = cum3Of (ymExpect4D G s β N) A B D := rfl

/-- The three-fold defect: the coarsest mean of the pinned block of the product of three
    functions less the product of their pinned blocks. -/
noncomputable def tripleDefect (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (A B D : (Link4D (scaleBox4D r Nc) → G) → ℝ) : ℝ :=
  ladderMean G s aSeq β Nc r (fun V ↦
    pinnedBlock s aSeq β Nc r (fun U ↦ A U * B U * D U) V -
      pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V *
        pinnedBlock s aSeq β Nc r D V)

/-- **The third cumulant through a ladder of rungs, in defects.** For three continuous
    functions of the finest field: their third cumulant under Wilson's mean less the third
    cumulant of their pinned blocks under the coarsest weight is the three-fold defect less,
    for each of the three pairs, the pair defect of the pair times the mean of the third
    function. -/
theorem cum3Of_fine_sub_cum3Of_pinnedBlock
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {A B D : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hD : Continuous D) :
    cum3Of (ymExpect4D G s β (scaleBox4D r Nc)) A B D -
        cum3Of (ladderMean G s aSeq β Nc r) (pinnedBlock s aSeq β Nc r A)
          (pinnedBlock s aSeq β Nc r B) (pinnedBlock s aSeq β Nc r D) =
      tripleDefect G s aSeq β Nc r A B D -
        pairDefect G s aSeq β Nc r A B * ymExpect4D G s β (scaleBox4D r Nc) D -
        pairDefect G s aSeq β Nc r A D * ymExpect4D G s β (scaleBox4D r Nc) B -
        pairDefect G s aSeq β Nc r B D * ymExpect4D G s β (scaleBox4D r Nc) A := by
  have cAB : Continuous (fun U ↦ A U * B U) := hA.mul hB
  have cAD : Continuous (fun U ↦ A U * D U) := hA.mul hD
  have cBD : Continuous (fun U ↦ B U * D U) := hB.mul hD
  have cABD : Continuous (fun U ↦ A U * B U * D U) := (hA.mul hB).mul hD
  have mA : Continuous (pinnedBlock s aSeq β Nc r A) :=
    continuous_pinnedBlock G hs aSeq β Nc r hA
  have mB : Continuous (pinnedBlock s aSeq β Nc r B) :=
    continuous_pinnedBlock G hs aSeq β Nc r hB
  have mD : Continuous (pinnedBlock s aSeq β Nc r D) :=
    continuous_pinnedBlock G hs aSeq β Nc r hD
  have mAB : Continuous (fun V ↦
      pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V) := mA.mul mB
  have mAD : Continuous (fun V ↦
      pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r D V) := mA.mul mD
  have mBD : Continuous (fun V ↦
      pinnedBlock s aSeq β Nc r B V * pinnedBlock s aSeq β Nc r D V) := mB.mul mD
  have mABD : Continuous (fun V ↦
      pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V *
        pinnedBlock s aSeq β Nc r D V) := (mA.mul mB).mul mD
  have L3 := ladderMean_sub hs aSeq β Nc r
    (continuous_pinnedBlock G hs aSeq β Nc r cABD) mABD
  have PAB := ladderMean_sub hs aSeq β Nc r
    (continuous_pinnedBlock G hs aSeq β Nc r cAB) mAB
  have PAD := ladderMean_sub hs aSeq β Nc r
    (continuous_pinnedBlock G hs aSeq β Nc r cAD) mAD
  have PBD := ladderMean_sub hs aSeq β Nc r
    (continuous_pinnedBlock G hs aSeq β Nc r cBD) mBD
  have T3 := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r cABD
  have TAB := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r cAB
  have TAD := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r cAD
  have TBD := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r cBD
  have TA := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r hA
  have TB := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r hB
  have TD := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r hD
  simp only [cum3Of, tripleDefect, pairDefect]
  rw [L3, PAB, PAD, PBD, T3, TAB, TAD, TBD, TA, TB, TD]
  ring

/-- The covariance of two functions of the finest field at a fixed coarsest field. -/
noncomputable def condCov {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (A B : (Link4D (scaleBox4D r Nc) → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  pinnedBlock s aSeq β Nc r (fun U ↦ A U * B U) V -
    pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V

/-- The third cumulant of three functions of the finest field at a fixed coarsest field. -/
noncomputable def condCum3 {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (A B D : (Link4D (scaleBox4D r Nc) → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  pinnedBlock s aSeq β Nc r (fun U ↦ A U * B U * D U) V -
      pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V *
        pinnedBlock s aSeq β Nc r D V -
    condCov s aSeq β Nc r A B V * pinnedBlock s aSeq β Nc r D V -
    condCov s aSeq β Nc r A D V * pinnedBlock s aSeq β Nc r B V -
    condCov s aSeq β Nc r B D V * pinnedBlock s aSeq β Nc r A V

/-- The conditional third cumulant is the cumulant polynomial of the pinned blocks. -/
theorem condCum3_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (A B D : (Link4D (scaleBox4D r Nc) → G) → ℝ) (V : Link4D Nc → G) :
    condCum3 s aSeq β Nc r A B D V =
      pinnedBlock s aSeq β Nc r (fun U ↦ A U * B U * D U) V -
        pinnedBlock s aSeq β Nc r (fun U ↦ A U * B U) V * pinnedBlock s aSeq β Nc r D V -
        pinnedBlock s aSeq β Nc r (fun U ↦ A U * D U) V * pinnedBlock s aSeq β Nc r B V -
        pinnedBlock s aSeq β Nc r (fun U ↦ B U * D U) V * pinnedBlock s aSeq β Nc r A V +
        2 * pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V *
          pinnedBlock s aSeq β Nc r D V := by
  unfold condCum3 condCov
  ring

/-- The covariance of two functions of the coarsest field under the coarsest weight. -/
noncomputable def ladderCov (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (f g : (Link4D Nc → G) → ℝ) : ℝ :=
  ladderMean G s aSeq β Nc r (fun V ↦ f V * g V) -
    ladderMean G s aSeq β Nc r f * ladderMean G s aSeq β Nc r g

/-- **THE LAW OF TOTAL CUMULANCE OF THE THIRD ORDER THROUGH A LADDER OF RUNGS.** For three
    continuous functions of the finest field, the third cumulant under Wilson's mean is the
    third cumulant of the three pinned blocks under the coarsest weight, plus the coarsest
    mean of the conditional third cumulant, plus the three covariances under the coarsest
    weight of the conditional covariance of a pair with the pinned block of the third
    function. -/
theorem wCum3_through_ladder
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {A B D : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hD : Continuous D) :
    wCum3 s β (scaleBox4D r Nc) A B D =
      cum3Of (ladderMean G s aSeq β Nc r) (pinnedBlock s aSeq β Nc r A)
          (pinnedBlock s aSeq β Nc r B) (pinnedBlock s aSeq β Nc r D) +
        ladderMean G s aSeq β Nc r (condCum3 s aSeq β Nc r A B D) +
        ladderCov G s aSeq β Nc r (condCov s aSeq β Nc r A B) (pinnedBlock s aSeq β Nc r D) +
        ladderCov G s aSeq β Nc r (condCov s aSeq β Nc r A D) (pinnedBlock s aSeq β Nc r B) +
        ladderCov G s aSeq β Nc r (condCov s aSeq β Nc r B D)
          (pinnedBlock s aSeq β Nc r A) := by
  have cAB : Continuous (fun U ↦ A U * B U) := hA.mul hB
  have cAD : Continuous (fun U ↦ A U * D U) := hA.mul hD
  have cBD : Continuous (fun U ↦ B U * D U) := hB.mul hD
  have cABD : Continuous (fun U ↦ A U * B U * D U) := (hA.mul hB).mul hD
  have mA : Continuous (pinnedBlock s aSeq β Nc r A) :=
    continuous_pinnedBlock G hs aSeq β Nc r hA
  have mB : Continuous (pinnedBlock s aSeq β Nc r B) :=
    continuous_pinnedBlock G hs aSeq β Nc r hB
  have mD : Continuous (pinnedBlock s aSeq β Nc r D) :=
    continuous_pinnedBlock G hs aSeq β Nc r hD
  have kAB : Continuous (condCov s aSeq β Nc r A B) := by
    change Continuous (fun V ↦ pinnedBlock s aSeq β Nc r (fun U ↦ A U * B U) V -
      pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V)
    exact (continuous_pinnedBlock G hs aSeq β Nc r cAB).sub (mA.mul mB)
  have kAD : Continuous (condCov s aSeq β Nc r A D) := by
    change Continuous (fun V ↦ pinnedBlock s aSeq β Nc r (fun U ↦ A U * D U) V -
      pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r D V)
    exact (continuous_pinnedBlock G hs aSeq β Nc r cAD).sub (mA.mul mD)
  have kBD : Continuous (condCov s aSeq β Nc r B D) := by
    change Continuous (fun V ↦ pinnedBlock s aSeq β Nc r (fun U ↦ B U * D U) V -
      pinnedBlock s aSeq β Nc r B V * pinnedBlock s aSeq β Nc r D V)
    exact (continuous_pinnedBlock G hs aSeq β Nc r cBD).sub (mB.mul mD)
  have c0 : Continuous (fun V ↦ pinnedBlock s aSeq β Nc r (fun U ↦ A U * B U * D U) V -
      pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V *
        pinnedBlock s aSeq β Nc r D V) :=
    (continuous_pinnedBlock G hs aSeq β Nc r cABD).sub ((mA.mul mB).mul mD)
  have k1 : Continuous (fun V ↦
      condCov s aSeq β Nc r A B V * pinnedBlock s aSeq β Nc r D V) := kAB.mul mD
  have k2 : Continuous (fun V ↦
      condCov s aSeq β Nc r A D V * pinnedBlock s aSeq β Nc r B V) := kAD.mul mB
  have k3 : Continuous (fun V ↦
      condCov s aSeq β Nc r B D V * pinnedBlock s aSeq β Nc r A V) := kBD.mul mA
  have c01 : Continuous (fun V ↦ pinnedBlock s aSeq β Nc r (fun U ↦ A U * B U * D U) V -
      pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V *
        pinnedBlock s aSeq β Nc r D V -
      condCov s aSeq β Nc r A B V * pinnedBlock s aSeq β Nc r D V) := c0.sub k1
  have c012 : Continuous (fun V ↦ pinnedBlock s aSeq β Nc r (fun U ↦ A U * B U * D U) V -
      pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V *
        pinnedBlock s aSeq β Nc r D V -
      condCov s aSeq β Nc r A B V * pinnedBlock s aSeq β Nc r D V -
      condCov s aSeq β Nc r A D V * pinnedBlock s aSeq β Nc r B V) := c01.sub k2
  have s1 := ladderMean_sub hs aSeq β Nc r c0 k1
  have s2 := ladderMean_sub hs aSeq β Nc r c01 k2
  have s3 := ladderMean_sub hs aSeq β Nc r c012 k3
  have e0 : ladderMean G s aSeq β Nc r (condCum3 s aSeq β Nc r A B D) = _ := s3
  have td : tripleDefect G s aSeq β Nc r A B D =
      ladderMean G s aSeq β Nc r (fun V ↦
        pinnedBlock s aSeq β Nc r (fun U ↦ A U * B U * D U) V -
          pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V *
            pinnedBlock s aSeq β Nc r D V) := rfl
  have TA := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r hA
  have TB := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r hB
  have TD := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r hD
  have hAB : ladderCov G s aSeq β Nc r (condCov s aSeq β Nc r A B)
        (pinnedBlock s aSeq β Nc r D) =
      ladderMean G s aSeq β Nc r (fun V ↦
          condCov s aSeq β Nc r A B V * pinnedBlock s aSeq β Nc r D V) -
        pairDefect G s aSeq β Nc r A B * ymExpect4D G s β (scaleBox4D r Nc) D := by
    rw [TD]
    rfl
  have hAD : ladderCov G s aSeq β Nc r (condCov s aSeq β Nc r A D)
        (pinnedBlock s aSeq β Nc r B) =
      ladderMean G s aSeq β Nc r (fun V ↦
          condCov s aSeq β Nc r A D V * pinnedBlock s aSeq β Nc r B V) -
        pairDefect G s aSeq β Nc r A D * ymExpect4D G s β (scaleBox4D r Nc) B := by
    rw [TB]
    rfl
  have hBD : ladderCov G s aSeq β Nc r (condCov s aSeq β Nc r B D)
        (pinnedBlock s aSeq β Nc r A) =
      ladderMean G s aSeq β Nc r (fun V ↦
          condCov s aSeq β Nc r B D V * pinnedBlock s aSeq β Nc r A V) -
        pairDefect G s aSeq β Nc r B D * ymExpect4D G s β (scaleBox4D r Nc) A := by
    rw [TA]
    rfl
  have h1 := cum3Of_fine_sub_cum3Of_pinnedBlock hs aSeq β Nc r hA hB hD
  rw [wCum3_eq_cum3Of, hAB, hAD, hBD, e0]
  linarith [h1, td, s1, s2]

/-- **The third cumulant of a reflected pair with a third function, through a ladder of
    rungs.** For continuous `A`, `B` of mean zero and a continuous `D` on the finest box, the
    third cumulant of the reflected pair with `D` is the right side of the law of total
    cumulance at `A ∘ θ`, `B ∘ θ`, `D`. -/
theorem reflCumulant3_through_ladder
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {A B D : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hD : Continuous D)
    (hA0 : ymExpect4D G s β (scaleBox4D r Nc) A = 0)
    (hB0 : ymExpect4D G s β (scaleBox4D r Nc) B = 0) :
    reflCumulant3 s β (scaleBox4D r Nc) A B D =
      cum3Of (ladderMean G s aSeq β Nc r)
          (pinnedBlock s aSeq β Nc r (fun U ↦ A (reflLinkConfig0 U)))
          (pinnedBlock s aSeq β Nc r (fun U ↦ B (reflLinkConfig0 U)))
          (pinnedBlock s aSeq β Nc r D) +
        ladderMean G s aSeq β Nc r (condCum3 s aSeq β Nc r
          (fun U ↦ A (reflLinkConfig0 U)) (fun U ↦ B (reflLinkConfig0 U)) D) +
        ladderCov G s aSeq β Nc r (condCov s aSeq β Nc r
          (fun U ↦ A (reflLinkConfig0 U)) (fun U ↦ B (reflLinkConfig0 U)))
          (pinnedBlock s aSeq β Nc r D) +
        ladderCov G s aSeq β Nc r (condCov s aSeq β Nc r (fun U ↦ A (reflLinkConfig0 U)) D)
          (pinnedBlock s aSeq β Nc r (fun U ↦ B (reflLinkConfig0 U))) +
        ladderCov G s aSeq β Nc r (condCov s aSeq β Nc r (fun U ↦ B (reflLinkConfig0 U)) D)
          (pinnedBlock s aSeq β Nc r (fun U ↦ A (reflLinkConfig0 U))) := by
  have hAθ : Continuous fun U : Link4D (scaleBox4D r Nc) → G ↦ A (reflLinkConfig0 U) :=
    hA.comp (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  have hBθ : Continuous fun U : Link4D (scaleBox4D r Nc) → G ↦ B (reflLinkConfig0 U) :=
    hB.comp (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  rw [reflCumulant3_eq_wCum3_of_mean_zero hs_conj hs_inv β (scaleBox4D r Nc) A B D hA0 hB0]
  exact wCum3_through_ladder hs aSeq β Nc r hAθ hBθ hD

end Aperanton.ThirdCumulantThroughALadderOfRungs4D
