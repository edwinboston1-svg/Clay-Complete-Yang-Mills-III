import Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D

/- FORGED CONTROL. A false claim that must be rejected: under the hypotheses of `CPG2` the
   deficit of the coarse plaquette is at most `64 δ_f + 24 δ_w - 1` (the probe meets the
   hypotheses at the unit fields with `δ_f = δ_w = 0`, where the deficit is 0 and not at most
   `-1`). -/
example {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U : Link4D Nf → G} {V : Link4D Nc → G} {δ_f δ_w : ℝ} (pc : Plaquette4D Nc)
    (hU_cell : ∀ q ∈ cellPlaqFinset (Nf := Nf) pc.1,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f)
    (hw1 : (d : ℝ) - charPlaq G R
      ((longTwoStep U (dblSite4D (Nf := Nf) pc.1) pc.2.1.1)⁻¹ * V (pc.1, pc.2.1.1)) ≤ δ_w)
    (hw2 : (d : ℝ) - charPlaq G R
      ((longTwoStep U (dblSite4D (Nf := Nf) (shiftSite4D pc.1 pc.2.1.1)) pc.2.1.2)⁻¹ *
        V (shiftSite4D pc.1 pc.2.1.1, pc.2.1.2)) ≤ δ_w)
    (hw3 : (d : ℝ) - charPlaq G R
      ((longTwoStep U (dblSite4D (Nf := Nf) (shiftSite4D pc.1 pc.2.1.2)) pc.2.1.1)⁻¹ *
        V (shiftSite4D pc.1 pc.2.1.2, pc.2.1.1)) ≤ δ_w)
    (hw4 : (d : ℝ) - charPlaq G R
      ((longTwoStep U (dblSite4D (Nf := Nf) pc.1) pc.2.1.2)⁻¹ * V (pc.1, pc.2.1.2)) ≤ δ_w) :
    (d : ℝ) - charPlaq G R (plaquetteHolonomy4D V pc) ≤ 64 * δ_f + 24 * δ_w - 1 :=
  coarsePlaquette_deficit_le_of_cell R hNf pc hU_cell hw1 hw2 hw3 hw4
