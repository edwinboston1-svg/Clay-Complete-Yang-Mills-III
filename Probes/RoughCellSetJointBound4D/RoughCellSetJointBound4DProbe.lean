import Aperanton.RoughCellSetJointBound4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.RoughCellSetJointBound4D

/-- The known answer: ONE cell that holds ONE plaquette. There is one choice, and the bound is
    the library's one-plaquette large-field bound of row `EB4`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β)
    (hε : (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) ≤ 1)
    (p : Plaquette4D N) :
    wilsonProb4D G s β N
        {U | ∀ x ∈ ({()} : Finset Unit), ∃ q ∈ ({p} : Finset (Plaquette4D N)),
          δ ≤ s 1 - s (plaquetteHolonomy4D U q)} ≤
      (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) := by
  have h := wilsonProb4D_roughCells_le n hN n' hn' hs hs_conj hs_inv hmax hW h1W hm hβ hε
    ({()} : Finset Unit) (Finset.singleton_nonempty ()) (fun _ ↦ ({p} : Finset (Plaquette4D N)))
    (c := 1) (fun _ _ ↦ by rw [Finset.card_singleton])
    (fun x _ x' _ hne ↦ absurd (Subsingleton.elim x x') hne)
  have e : ((({()} : Finset Unit).card + 23) / 24) = 1 := by rw [Finset.card_singleton]
  rw [e, Finset.card_singleton, Nat.cast_one, one_pow, one_mul, pow_one] at h
  exact h
