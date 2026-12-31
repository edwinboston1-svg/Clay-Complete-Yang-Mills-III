import Aperanton.PlaquetteSetJointLargeFieldBound4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PlaquetteArrangementChessboardJointBound4D
open Aperanton.PlaquetteSetJointLargeFieldBound4D

/-- The known answer: for a set of ONE plaquette the joint bound is the library's one-plaquette
    large-field bound (row `EB4`): the same constant `(probHaar G W)⁻¹ ^ 16` and the same rate
    `exp (-(β δ / 4))`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [NeZero (n 2)] [NeZero (n 3)] {n₂' n₃' : ℕ}
    (h2 : n 2 = 2 * n₂') (h3 : n 3 = 2 * n₃') {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) (i : ZMod (N 0) × ZMod (N 1) × ZMod (n 2) × ZMod (n 3)) :
    wilsonProb4D G s β N
        {U | ∀ j ∈ ({i} : Finset (ZMod (N 0) × ZMod (N 1) × ZMod (n 2) × ZMod (n 3))),
          δ ≤ s 1 - orbitPlaqVal s n U j.1 j.2.1 j.2.2.1 j.2.2.2} ≤
      (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) := by
  have h := orbit_plaquetteSet_largeField_of_floor n hN h2 h3 hs hs_conj hs_inv hmax hW h1W hm
    hβ {i}
  rwa [Finset.card_singleton, pow_one] at h
