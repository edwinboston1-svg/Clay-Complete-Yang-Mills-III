import Aperanton.IntegratedSliceStiffnessAlongAnyLiftOfALinearBlockMap4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
open Aperanton.IntegratedSliceStiffnessAlongAnyLiftOfALinearBlockMap4D

/- FORGED CONTROL. A false claim that must be rejected: the fibre force along a lift claimed to
   be the fine force along the lift alone, the kernel force left out. The two agree only where
   the kernel force is `0` (at the sharpness `0`, or where the block variable sits at the point
   of the line). By the module's law the fibre force along a lift is the fine force along it
   minus the kernel force. The statement that holds is taken from the module's law first; the
   false claim is then compared with it. -/
example {D m : ℕ} (dW : Fin D → (Fin D → ℝ) → ℝ) (M : Fin m → Fin D → ℝ) (α : ℝ)
    (y c : Fin m → ℝ) (w : Fin D → ℝ)
    (hlift : ∀ j : Fin m, ∑ i : Fin D, M j i * w i = c j) (t : ℝ) (x : Fin D → ℝ) :
    ∑ i, w i * fibreForceCoordLin dW M α y c t i x = ∑ i, w i * dW i x := by
  have htrue := sum_mul_fibreForceCoordLin dW M α y c w hlift t x
  exact htrue
