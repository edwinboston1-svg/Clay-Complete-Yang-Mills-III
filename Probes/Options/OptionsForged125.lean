/-
  OptionsForged125.lean -- forgery G125, beside the known answers K50 to K53.

  Row P5 of the Clay spec page's section 65: a sector `q₀` cold at `ε` with the flux light at `η`
  AROUND THAT SECTOR gives a cold family.  Here the flux is light around ANOTHER sector `q₁`.

  Expected: refused; LEAN_RC=1, one error, an application type mismatch at the argument `hD`.
-/
import Aperanton.SectorPurityOptions

open Aperanton.SectorPurity

example {ι : Type*} [Fintype ι] (h f : ι → ℝ) (hf : ∀ q, 0 ≤ f q) (hfh : ∀ q, f q ≤ h q ^ 2)
    (hH : 0 < ∑ k, h k) (hF : 0 < ∑ k, f k) (ε η : ℝ) (hη : 0 ≤ η) (q₀ q₁ : ι)
    (hB : SectorCold h f q₀ ε) (hD : FluxLight h q₁ η) :
    FullCold h f (ε + 2 * Real.log (1 + η)) :=
  fullCold_of_sectorCold_of_fluxLight hf hfh hH hF hη hB hD
