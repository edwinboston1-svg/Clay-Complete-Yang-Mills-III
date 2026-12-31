import Aperanton.PlaquetteSetLargeFieldPerPlaquetteWeight4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PlaquetteSetLargeFieldPerPlaquetteWeight4D

/- FORGED CONTROL. It must fail on its claim: the weight of a set of plaquettes of several
   classes is claimed at the rate `δ / 4` of ONE plaquette per plaquette (the exact exponent
   `P.card` on the one-plaquette weight). The module holds the rate `δ / 96` per plaquette; the
   rate `δ / 4` with the exponent `P.card` is a theorem inside one reflection orbit only. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) (P : Finset (Plaquette4D N)) :
    wilsonProb4D G s β N {U | ∀ p ∈ P, δ ≤ s 1 - s (plaquetteHolonomy4D U p)} ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^ P.card :=
  wilsonProb4D_plaquetteSet_rough_le_perPlaquette n hN n' hn' hs hs_conj hs_inv hmax hW h1W hm
    hβ P
