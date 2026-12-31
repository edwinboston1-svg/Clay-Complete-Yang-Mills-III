/- G119: the form (O5) for the datum of a family `S` with the invariance under `O(4)` of ANOTHER
   family `S'`.  It must fail to elaborate by a type mismatch at the forged argument `ho4'`. -/
import Aperanton.OffDiagConeDecay4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.OffDiagBoostCurves
open Aperanton.MellinGap (ConeDecay)

theorem g119 {S S' : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (ho4' : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S' n (offDiagO4N n R F) = S' n F) :
    ConeDecay (osSemigroupC (osDataOfOffDiag hS))
      (fun y : Fin 3 → ℝ ↦ Cx.map (spaceOp hS y)) :=
  datum_coneDecay hS ho4'
