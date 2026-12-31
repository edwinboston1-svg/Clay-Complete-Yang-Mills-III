/- G118: row C6's cone for a family `S` with the invariance under `O(4)` of ANOTHER family `S'`
   (the wave of section 44's control has the four properties and no such invariance, and its
   measure sits off the cone).  It must fail to elaborate by a type mismatch at the forged
   argument `ho4'`. -/
import Aperanton.OffDiagConeAll4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.OffDiagBoostCurves

theorem g118 {S S' : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (ho4' : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S' n (offDiagO4N n R F) = S' n F)
    (u : OSHilbertC (osDataOfOffDiag hS)) :
    momentumMeasure (offDiag_spaceTimeLaws hS) u (ClosedForwardCone4D)ᶜ = 0 :=
  cone_all hS ho4' u
