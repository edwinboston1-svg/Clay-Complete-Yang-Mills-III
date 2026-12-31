import Aperanton.PlaquetteSetLargeFieldPerPlaquetteWeight4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PlaquetteSetLargeFieldPerPlaquetteWeight4D

/-- The known answer of the weight: at `K = 1` and `β = 0` both forms are `1`. -/
example (δ : ℝ) :
    ((1 : ℝ) ^ (((24 : ℕ) : ℝ)⁻¹) * Real.exp (-(0 * δ / 96))) ^ 24 =
      1 * Real.exp (-(0 * δ / 4)) :=
  perPlaquetteWeight_pow_24 zero_le_one 0 δ

/-- The known answer: the EMPTY set of plaquettes. The event is the whole space and the bound
    is `1`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) :
    wilsonProb4D G s β N
        {U | ∀ q ∈ (∅ : Finset (Plaquette4D N)), δ ≤ s 1 - s (plaquetteHolonomy4D U q)} ≤
      1 := by
  have h := wilsonProb4D_plaquetteSet_rough_le_perPlaquette n hN n' hn' hs hs_conj hs_inv hmax
    hW h1W hm hβ (∅ : Finset (Plaquette4D N))
  rwa [Finset.card_empty, pow_zero] at h

/-- The known answer: a set of ONE plaquette. The exponent is `1` and the bound is the weight
    per plaquette itself. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) (p : Plaquette4D N) :
    wilsonProb4D G s β N
        {U | ∀ q ∈ ({p} : Finset (Plaquette4D N)), δ ≤ s 1 - s (plaquetteHolonomy4D U q)} ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16) ^ (((24 : ℕ) : ℝ)⁻¹) * Real.exp (-(β * δ / 96)) := by
  have h := wilsonProb4D_plaquetteSet_rough_le_perPlaquette n hN n' hn' hs hs_conj hs_inv hmax
    hW h1W hm hβ ({p} : Finset (Plaquette4D N))
  rwa [Finset.card_singleton, pow_one] at h
