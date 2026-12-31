import Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D

/- FORGED CONTROL. A false claim that must be rejected: the stiffness of the marginal of a box
   under a block kernel claimed to be the kernel's `α |c|²`, the variance of the block
   variable under the fibre left out. By the module's law the derivative of the box mean of
   the force is `α |c|² − α² Var(h)`, and the two agree only where that variance is `0` (the
   probe's case, a block map that does not read the fine field). The statement that holds is
   taken from the module's law first; the false claim is then compared with it. -/
example {a b : ℝ} (hlt : a < b) {D m : ℕ} {W : (Fin D → ℝ) → ℝ}
    {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W) (hB : ∀ j, Continuous (B j))
    (α : ℝ) (y c : Fin m → ℝ) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ boxProbExpect D a b (blockKernelPotential W B α y c τ)
        (blockKernelForce B α y c τ))
      (α * ∑ j : Fin m, c j ^ 2) t := by
  have htrue := blockKernel_boxMarginal_second_variation hlt hW hB α y c t
  exact htrue
