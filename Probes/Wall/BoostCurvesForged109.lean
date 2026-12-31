/- G109: C1's sum law with the radius of the other generator.  It must fail to elaborate by a type
   mismatch at the forged argument `hθy`. -/
import Aperanton.OffDiagBoostCurves4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagBoostCurves

theorem g109 {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x y : RotGen) {θ θ' φ φ' : ℝ} (hθy : |θ| ≤ y.δ) (hθ' : |θ'| ≤ x.δ) (hφ : |φ| ≤ y.δ)
    (hφ' : |φ'| ≤ y.δ) (hsum : θ + φ = θ' + φ') :
    inner ℂ (curveV hS x θ) (curveV hS y φ) = inner ℂ (curveV hS x θ') (curveV hS y φ') :=
  inner_curveV_sum hS ho4 x y hθy hθ' hφ hφ' hsum
