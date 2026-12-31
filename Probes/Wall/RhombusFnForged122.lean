/- G122: row D4's value on the imaginary segment at a height `s` with `|s| < τ2` for another
   number `τ2`.  It must fail to elaborate by a type mismatch at the forged argument `hs`. -/
import Aperanton.OffDiagBoostRhombus4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.SymmetricJet Aperanton.OffDiagBoostCurves Aperanton.PolarPoint

theorem g122 {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : RotGen) (k : ℝ → ℝ) {τ τ2 s : ℝ} (hs : |s| < τ2) :
    gFun hS ho4 x k τ ((s : ℂ) * Complex.I) =
      inner ℂ (jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) (-chiR τ s)
          (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0))
        (hpow (osGen (osDataOfOffDiag hS)) ((rhoR τ s : ℝ) : ℂ)
          (jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) (-chiR τ s)
            (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0))) :=
  gFun_mul_I hS ho4 x k hs
