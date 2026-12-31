import Aperanton.CoarseTimeSeamDefectComparison4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CoarseTimeSeamDefectComparison4D

/- FORGED CONTROL. A false claim that must be rejected: the swap defect claimed equal to the
   seam defect alone, the defect of the coarse marginals left out, at every depth, sharpness
   and pair of reference fields. ARGUED: the swap defect does not read the reference fields and
   the seam defect does. At the depth `0` the ladder's weight is Wilson's weight itself; for the
   group of two elements with `s` its faithful character and `β₀ = 1`, the unit field of the
   half box has the weight `exp (#plaquettes)` and the unit field with one link turned has the
   weight `exp (#plaquettes - 12)` (the link lies on six plaquettes, each falls by `2`), so the
   two seam defects differ by `24` and cannot both be the swap defect. The statement that holds
   is taken from the module's law first (`swapDefect4D_eq_seamDefect_add_marginalDefect`); the
   false claim is then compared with it. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (L_c : ℕ) [NeZero L_c]
    (r : ℕ) (V_h : Link4D (boxHalf4D L_c) → G) (V_f : Link4D (boxFull4D L_c) → G) :
    swapDefect4D G s β₀ (2 ^ r * L_c) = seamDefect G s aSeq β₀ L_c r V_h V_f := by
  have htrue := swapDefect4D_eq_seamDefect_add_marginalDefect G hs aSeq hβ₀ L_c r V_h V_f
  exact htrue
