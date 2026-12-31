import Aperanton.CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D

/-!
# Known answers of `CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D`

K1: with the second function and the function of the block field equal to `1`, the statement on
two fine squares gives the integral of a function of one fine square: its Haar integral.
K2: with all three functions equal to `1`, the statement on the product of the two sums gives
`n²`, `n` the number of the fine squares (`n + n (n − 1) = n²`).
K3: at the colder setting `0` the coarse weight is `1`, and the variance of the energy of the
read tilt at tilt zero is the Haar variance of `β` times the sum over the fine squares,
`β² n (∫ s² − (∫ s)²)`: the fine squares are pairwise uncorrelated under the Haar measure.
K4: at the colder setting `0` the curvature of the read tilt at tilt zero is `0`, for every
hotter setting (twice the squares of the half box less those of the full box is zero).
K5: at the colder setting `0` a bound `w` of the curvature of the read tilt on `[0, 1]` is at
least `0`.
K6: where `b² · defectCurvature` at the coarse box of the side `2N` is above `2 / 45`, the
statement `ReadCurvStep` fails at every hotter setting and every depth.
K7: the same for `ReadCurvStepWhereCold` at a coarse box that reads at most `1 / 44`.
-/

set_option autoImplicit false

open Filter MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
open Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D
open Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D
open Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D
open Aperanton.FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D
open Aperanton.CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D
open Aperanton.CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D
open Aperanton.Klitys (plaqSum defectCurvature)

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f : G → ℝ} (hf : Continuous f)
    {p q : Plaquette4D Nf} (hpq : p ≠ q) :
    ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) ∂(linkHaar4D G Nf) =
      ∫ x : G, f x ∂(probHaar G) := by
  have h := integral_hol_mul_hol_mul_comp_pathBlockConf (Nc := Nc) hNf hf
    (continuous_const : Continuous (fun _ : G ↦ (1 : ℝ)))
    (continuous_const : Continuous (fun _ : Link4D Nc → G ↦ (1 : ℝ))) hpq
  simpa using h

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    ∫ U : Link4D Nf → G, plaqSum (fun _ : G ↦ (1 : ℝ)) U *
        (plaqSum (fun _ : G ↦ (1 : ℝ)) U * (fun _ : Link4D Nc → G ↦ (1 : ℝ))
          (pathBlockConf G (Nc := Nc) U)) ∂(linkHaar4D G Nf) =
      (Fintype.card (Plaquette4D Nf) : ℝ) ^ 2 := by
  refine (integral_plaqSum_mul_plaqSum_mul_comp_pathBlockConf (Nc := Nc) hNf
    (continuous_const : Continuous (fun _ : G ↦ (1 : ℝ)))
    (continuous_const : Continuous (fun _ : G ↦ (1 : ℝ)))
    (continuous_const : Continuous (fun _ : Link4D Nc → G ↦ (1 : ℝ)))).trans ?_
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul]
  ring

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) :
    tiltVar G (coarseRead G Nc (Nf := Nf) s 0) (readEnergy G Nc (Nf := Nf) s 0 β) 0 =
      β ^ 2 * ((Fintype.card (Plaquette4D Nf) : ℝ) *
        ((∫ g : G, s g ^ 2 ∂(probHaar G)) - (∫ g : G, s g ∂(probHaar G)) ^ 2)) := by
  rw [tiltVar_readEnergy_zero G Nc hNf hs 0 β]
  norm_num

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ)
    [NeZero N] : readCurv G s 0 β N 0 = 0 := by
  rw [readCurv_zero G hs 0 β N]
  norm_num

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ)
    [NeZero N] {w : ℝ} (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readCurv G s 0 β N t ≤ w) : 0 ≤ w := by
  have h := sq_mul_defectCurvature_le_of_readCurv_le G hs 0 β N hw
  norm_num at h
  exact h

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {b : ℝ} (hb : 0 ≤ b)
    (β : ℝ) (j N : ℕ) [NeZero N] [NeZero (2 * N)]
    (hbig : 2 / 45 < b ^ 2 * defectCurvature (charPlaq G R) b (2 * N)) :
    ¬ ReadCurvStep G R b β j N := fun h ↦
  absurd (sq_mul_defectCurvature_le_of_readCurvStep G R hb β j N h) (not_le.mpr hbig)

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {b : ℝ} (hb : 0 ≤ b)
    (β : ℝ) (j N : ℕ) [NeZero N] [NeZero (2 * N)]
    (hcold : swapDefect4D G (charPlaq G R) b (2 * N) ≤ 1 / 44)
    (hbig : 2 / 45 < b ^ 2 * defectCurvature (charPlaq G R) b (2 * N)) :
    ¬ ReadCurvStepWhereCold G R b β j N := fun h ↦
  absurd (sq_mul_defectCurvature_le_of_readCurvStepWhereCold G R hb β j N hcold h)
    (not_le.mpr hbig)
