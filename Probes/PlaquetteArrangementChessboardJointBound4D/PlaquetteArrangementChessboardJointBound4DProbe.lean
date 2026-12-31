import Aperanton.PlaquetteArrangementChessboardJointBound4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.PlaquetteArrangementChessboardJointBound4D

/-- The known answer on the four axes: a family of two constant plaquette functions. The
    expectation of an arrangement is the product of its constants, and the theorem returns
    exactly that product: the bound is attained. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [NeZero (n 2)] [NeZero (n 3)] {n₂' n₃' : ℕ}
    (h2 : n 2 = 2 * n₂') (h3 : n 3 = 2 * n₃') {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (c : Bool → ℝ) (hc : ∀ a, 0 < c a)
    (τ : ZMod (N 0) → ZMod (N 1) → ZMod (n 2) → ZMod (n 3) → Bool) :
    ymExpect4D G s β N (fun _ ↦ ∏ t₀ : ZMod (N 0), ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2),
        ∏ k₃ : ZMod (n 3), c (τ t₀ t₁ k₂ k₃)) ≤
      ∏ t₀ : ZMod (N 0), ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
        c (τ t₀ t₁ k₂ k₃) :=
  ymExpect4D_orbit_arrangement_le n hN h2 h3 hs hs_conj hs_inv β (fun a _ ↦ c a)
    (fun _ ↦ continuous_const) (fun a _ ↦ (hc a).le) c hc
    (fun _ ↦ le_of_eq (ymExpect4D_const G hs β N _)) τ
