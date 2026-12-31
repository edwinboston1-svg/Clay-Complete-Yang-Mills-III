import Aperanton.PlaquetteArrangementChessboardJointBound4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.PlaquetteArrangementChessboardJointBound4D

/- FORGED CONTROL. It must fail on its claim: the joint bound for a set of plaquettes is claimed
   from the bound of ONE plaquette (`E[h(plaquette at the base site)] ≤ W`, a marginal bound) in
   the place of the bound of the product over the WHOLE orbit. The theorem asks for the product
   over the orbit; a marginal bound is a different statement. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [NeZero (n 2)] [NeZero (n 3)] {n₂' n₃' : ℕ}
    (h2 : n 2 = 2 * n₂') (h3 : n 3 = 2 * n₃') {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh0 : ∀ r, 0 ≤ h r) {W : ℝ} (hW : 0 < W)
    (hmarg : ymExpect4D G s β N (fun U ↦ h (orbitPlaqVal s n U 0 0 0 0)) ≤ W)
    (S : Finset (ZMod (N 0) × ZMod (N 1) × ZMod (n 2) × ZMod (n 3))) :
    ymExpect4D G s β N
        (fun U ↦ ∏ i ∈ S, h (orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2)) ≤
      W ^ S.card :=
  ymExpect4D_orbit_set_joint_le n hN h2 h3 hs hs_conj hs_inv β hh hh0 hW hmarg S
