/- G121: row D3 with the radius of the generator `y` in the place of the radius of `x`.  It must
   fail to elaborate by a type mismatch at the forged argument `hx`. -/
import Aperanton.OffDiagBoostPair4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.SymmetricJet Aperanton.OffDiagBoostCurves

theorem g121 {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x y : RotGen) {r r2 : ℝ} {k l : ℝ → ℝ} (hk : IsKer r k) (hl : IsKer r2 l) {ρ σ : ℝ}
    (hρ : 0 ≤ ρ) (hρc : 0 ≤ ρ * Real.cos σ) (hx : r + |σ| ≤ y.δ) (hy : r2 + |σ| ≤ y.δ) :
    inner ℂ (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)
        (Cx.map (osSemigroup (osDataOfOffDiag hS) (ρ * Real.cos σ))
          (Cx.map (spaceOp hS (sinVec (ρ * Real.sin σ)))
            (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) y) l 0))) =
      inner ℂ (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k σ)
        (Cx.map (osSemigroup (osDataOfOffDiag hS) ρ)
          (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) y) l (-σ))) :=
  inner_mol_boost hS ho4 x y hk hl hρ hρc hx hy
