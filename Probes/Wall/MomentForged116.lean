/- G116: row C4's bound for a mollified vector of the generator `x` with a kernel whose radius is
   below the radius of another generator `y`.  It must fail to elaborate by a type mismatch at the
   forged argument `hr`. -/
import Aperanton.OffDiagBoostMoment4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagTimeGap
open Aperanton.SymmetricJet Aperanton.OffDiagBoostCurves

theorem g116 {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x y : RotGen) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) (hr : r < y.δ) {τ s : ℝ}
    (hs : |s| < τ) :
    ∫ q : Spacetime4, Real.exp (-(τ * q 0)) * Real.exp (s * q 1)
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS)
          (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)) ≤
      ‖mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0‖ ^ 2 :=
  moment_le hS ho4 x hk hr hs
