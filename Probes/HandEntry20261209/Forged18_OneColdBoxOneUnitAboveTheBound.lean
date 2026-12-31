import Aperanton.SeamDefectBoundGivesOneColdBoxAtTheEntrance4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.SeamDefectBoundGivesOneColdBoxAtTheEntrance4D

/- FORGED CONTROL. A false claim that must be rejected: from the same bound of the seam defect,
   the last cold coupling claimed at least `β₀ + 1`. ARGUED: take `β₀` the last cold coupling of
   the side `N = 2 ^ (r + 1) * L_c` (it is nonnegative, the coupling `0` being cold), the bottom
   sharpness `aSeq 0 = 0` and `p = 1 / 80`. By the library's bar identity (`lastColdOf_bar`) the
   swap defect at `β₀` is `1 / 80`; by root 1043's seesaw the seam defect is the swap defect, so
   both hypotheses hold; the claim would read `lastColdOf + 1 ≤ lastColdOf`. The statement that
   holds is taken from the module's law first (`le_lastColdOf_of_seamDefect_le`); the false
   claim is then compared with it. -/
example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {bs : ℝ}
    (hb : ∀ g, |L.carrier.wilsonPlaq g| ≤ bs) (aSeq : ℕ → ℝ) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (L_c : ℕ) [NeZero L_c] (r : ℕ) (V_h : Link4D (boxHalf4D L_c) → G)
    (V_f : Link4D (boxFull4D L_c) → G) {p : ℝ}
    (hp : seamDefect G L.carrier.wilsonPlaq aSeq β₀ L_c (r + 1) V_h V_f ≤ p)
    (hsmall : p + 2 * (|aSeq 0| * bs) *
        (2 * (Fintype.card (Link4D (boxHalf4D L_c)) : ℝ) +
          (Fintype.card (Link4D (boxFull4D L_c)) : ℝ)) ≤ 1 / 80) :
    β₀ + 1 ≤ lastColdOf G L (2 ^ (r + 1) * L_c) := by
  have htrue := le_lastColdOf_of_seamDefect_le L hb aSeq hβ₀ L_c r V_h V_f hp hsmall
  exact htrue
