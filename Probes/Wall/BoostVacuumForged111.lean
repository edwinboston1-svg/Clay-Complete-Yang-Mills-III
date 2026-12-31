/- G111: C5's mollified curve of the vacuum with the hypothesis of another generator.  It must fail
   to elaborate by a type mismatch at the forged argument `hy`. -/
import Aperanton.OffDiagBoostVacuum4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagTimeGap
open Aperanton.SymmetricJet Aperanton.OffDiagBoostCurves

theorem g111 {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (x y : RotGen) (hy : y.P = vac) {r : ℝ} {κ : ℝ → ℝ} (hκ : IsKer r κ) {s : ℝ}
    (hs : r + |s| ≤ x.δ) :
    mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) κ s = (∫ u, κ u) • chainVec hS vac :=
  mol_vac hS x hy hκ hs
