import Aperanton.PlaquetteSetLargeFieldBoundAllClasses4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PlaquetteSetLargeFieldBoundAllClasses4D

/-- The known answer: for a set of ONE plaquette (any plaquette of the box) the bound is the
    library's one-plaquette large-field bound of row `EB4`, in its own form: the constant
    `(probHaar G W)⁻¹ ^ 16`, the rate `exp (-(β δ / 4))`, the exponent `1`. -/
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
      (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) := by
  obtain ⟨k, -, hk1, hkc, hk⟩ := wilsonProb4D_plaquetteSet_rough_le n hN n' hn' hs hs_conj
    hs_inv hmax hW h1W hm hβ {p} (Finset.singleton_nonempty p)
  rw [Finset.card_singleton] at hkc
  have hk' : k = 1 := by omega
  rw [hk', pow_one] at hk
  exact hk

/-- The number of classes of plaquettes: six planes, two parities for each of the two transverse
    coordinates. -/
example : Fintype.card ({pq : Fin 4 × Fin 4 // pq.1 < pq.2} × Fin 2 × Fin 2) = 6 * (2 * 2) :=
  card_plaqClass
