import Aperanton.PlaquetteSetLargeFieldBoundAllClasses4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PlaquetteSetLargeFieldBoundAllClasses4D

/- FORGED CONTROL. It must fail on its claim: for an arbitrary set of plaquettes (all classes
   mixed) the exponent `P.card` is claimed in the place of `(P.card + 23) / 24`. The theorem
   gives the weight of the largest class; the product over the classes is not proved. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) (P : Finset (Plaquette4D N)) (hP : P.Nonempty)
    (hε : (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) ≤ 1) :
    wilsonProb4D G s β N {U | ∀ p ∈ P, δ ≤ s 1 - s (plaquetteHolonomy4D U p)} ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^ P.card :=
  wilsonProb4D_plaquetteSet_rough_le_pow n hN n' hn' hs hs_conj hs_inv hmax hW h1W hm hβ P hP hε
