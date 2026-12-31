/-
  OptionsForged124.lean -- forgery G124, beside the known answers K50 to K53 (CompanionSpecsProbe.lean).

  Row P4 of the Clay spec page's section 65: coldness SECTOR BY SECTOR at `ε` gives the defect at
  most `ε + log card`.  Here the theorem is applied with coldness IN THE WEIGHTED MEAN in the place
  of coldness sector by sector.  (W) does not give that bound by this theorem.

  Expected: refused; LEAN_RC=1, one error, an application type mismatch at the argument `hW`.
-/
import Aperanton.SectorPurityOptions

open Aperanton.SectorPurity

example {ι : Type*} [Fintype ι] (h f : ι → ℝ) (hh : ∀ q, 0 ≤ h q) (hf : ∀ q, 0 ≤ f q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) (hF : 0 < ∑ k, f k) (ε : ℝ)
    (hW : WeightedCold h f ε) : defect h f ≤ ε + Real.log (Fintype.card ι) :=
  defect_le_of_sectorwiseCold hh hf hfh hH hF hW
