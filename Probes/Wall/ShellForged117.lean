/- G117: row C6's shell for a vector `u` with the orthogonality to the vacuum of another vector
   `u'`.  It must fail to elaborate by a type mismatch at the forged argument `hu`. -/
import Aperanton.OffDiagConeAll4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.OffDiagBoostCurves

theorem g117 {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ)
    (u u' : OSHilbertC (osDataOfOffDiag hS))
    (hu : inner ℂ (osVacuumC (osDataOfOffDiag hS)) u' = 0) :
    momentumMeasure (offDiag_spaceTimeLaws hS) u (PositiveMassShell4D Δ)ᶜ = 0 :=
  shell_all hS ho4 hgap u hu
