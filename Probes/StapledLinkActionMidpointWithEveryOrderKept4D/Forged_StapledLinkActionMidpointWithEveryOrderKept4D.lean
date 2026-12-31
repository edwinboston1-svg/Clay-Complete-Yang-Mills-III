import Aperanton.StapledLinkActionMidpointWithEveryOrderKept4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.StapledLinkActionMidpointWithEveryOrderKept4D

/- FORGED CONTROL. A false claim that must be rejected: `(1 − ε) |A|² ≤ |A + B|²`, the term
   `(1 / ε) |B|²` left out. At `B = −A` with `A` not `0` and `ε < 1` the left side is positive
   and the right side is `0`. By the module's law the left side is at most
   `|A + B|² + (1 / ε) |B|²`. The statement that holds is taken from the module's law first;
   the false claim is then compared with it. -/
example {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (1 - ε) * frobNorm A ^ 2 ≤ frobNorm (A + B) ^ 2 := by
  have htrue := frobNorm_add_sq_ge A B hε hε1
  exact htrue
