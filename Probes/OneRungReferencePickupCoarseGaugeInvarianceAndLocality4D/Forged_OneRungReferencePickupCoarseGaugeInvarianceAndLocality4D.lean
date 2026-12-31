import Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D

/- FORGED CONTROL. A false claim that must be rejected: under the hypotheses of
   `abs_oneRungRefPickup_le` the absolute value of the reference pickup is at most `B - 1`
   (the module proves the bound `B`; the probe shows the instance `F = 1`, `B = 1`, at which the
   pickup is 1 and the claimed bound is 0). -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Λ : Finset (Site4D Nc)) {F : (Link4D Nf → G) → ℝ} (hF : Measurable F) {B : ℝ}
    (hb : ∀ U, |F U| ≤ B) (Vc : Link4D Nc → G) :
    |oneRungRefPickup G hNf s a β Λ F Vc| ≤ B - 1 :=
  abs_oneRungRefPickup_le G hNf hs a β Λ hF hb Vc
