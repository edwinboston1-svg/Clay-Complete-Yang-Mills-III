import Aperanton.PlaquetteSetJointLargeFieldBound4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PlaquetteArrangementChessboardJointBound4D
open Aperanton.PlaquetteSetJointLargeFieldBound4D

/- FORGED CONTROL. It must fail on its claim: the weight of a set of rough plaquettes is claimed
   with the exponent `S.card ^ 2` in the place of `S.card` (a set of two rough plaquettes
   weighted as four). The theorem gives the product of the one-plaquette weights and no more. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [NeZero (n 2)] [NeZero (n 3)] {n₂' n₃' : ℕ}
    (h2 : n 2 = 2 * n₂') (h3 : n 3 = 2 * n₃') {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (ZMod (N 0) × ZMod (N 1) × ZMod (n 2) × ZMod (n 3))) :
    wilsonProb4D G s β N
        {U | ∀ i ∈ S, δ ≤ s 1 - orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2} ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^ (S.card ^ 2) :=
  orbit_plaquetteSet_largeField_of_floor n hN h2 h3 hs hs_conj hs_inv hmax hW h1W hm hβ S
