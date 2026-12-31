/- G120: row U0 for letters of margin at least `μ` with `0 ≤ μ` and not `0 < μ` (at `μ = 0` the
   constants `growC`, `growA` of the growth are not finite bounds).  It must fail to elaborate by
   a type mismatch at the forged argument `hμ`. -/
import Aperanton.OffDiagWordTube4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap

theorem g120 {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hlaws : OffDiagLimitLaws C₀ S) {μ : ℝ} (hμ : 0 ≤ μ) :
    (wordSys (hlaws.osHyp hC₀) μ).TubeHyp List.length
      (fun l ↦ nuL (growA C₀ μ) (lettersOf l)) (growC μ) 2
      (fun y : Fin 3 → ℝ ↦ Cx.map (spaceOp (hlaws.osHyp hC₀) y)) tauM [] :=
  wordSys_tubeHyp hC₀ hlaws hμ
