import Aperanton.PlaquetteClassJointLargeFieldBound4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.PlaquetteChessboard4D
open Aperanton.PlaquetteClassJointLargeFieldBound4D

/-- The known answer: for a set of ONE plaquette, of ANY plane and at ANY site, the bound of the
    event is the library's one-plaquette large-field bound (row `EB4`): the same constant
    `(probHaar G W)⁻¹ ^ 16` and the same rate `exp (-(β δ / 4))`. The class of the one site is
    its own pair of parities. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) {a b : Fin 4} (hab : a < b)
    (σ : Equiv.Perm (Fin 4)) (hσ1 : σ 1 = a) (hσ0 : σ 0 = b) (y : Site4D N) :
    wilsonProb4D G s β N {U | δ ≤ s 1 - plaqVal s a b hab U y} ≤
      (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) := by
  have hE : MeasurableSet {U : Link4D N → G | δ ≤ s 1 - plaqVal s a b hab U y} :=
    (isClosed_le continuous_const
      (continuous_const.sub (continuous_plaqVal hs a b hab y))).measurableSet
  have h := wilsonProb4D_le_of_planeClass_rough n hN n' hn' hs hs_conj hs_inv hmax hW h1W hm
    hβ hab σ hσ1 hσ0 (Nat.mod_lt (y (σ 2)).val two_pos) (Nat.mod_lt (y (σ 3)).val two_pos)
    {y} (fun z hz ↦ by
      rw [Finset.mem_singleton.mp hz]
      exact ⟨rfl, rfl⟩)
    hE (fun U hU z hz ↦ by
      rw [Finset.mem_singleton.mp hz]
      exact hU)
  rwa [Finset.card_singleton, pow_one] at h
