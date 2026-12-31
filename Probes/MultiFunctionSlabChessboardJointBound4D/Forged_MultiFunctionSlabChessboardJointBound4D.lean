import Aperanton.MultiFunctionSlabChessboardJointBound4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.MultiFunctionSlabChessboardJointBound4D

/- FORGED CONTROL. It must fail on its claim: the joint bound for a set of slabs is claimed from
   the bound of ONE slab (`E[g(·, 0)] ≤ w`, a marginal bound) in the place of the bound of the
   product over ALL slabs. The theorem asks for the product over all slabs; the marginal bound
   is a different statement (the bound of one rough cell of root 852 is of that kind). -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (g : (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_cont : ∀ t, Continuous (fun U ↦ g U t)) (hg_nn : ∀ U t, 0 ≤ g U t)
    (hg_supp : ∀ (t : ℕ), t < n → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      g U (t : ZMod (N 0)) = g V (t : ZMod (N 0)))
    (hg_refl : ∀ U t, g (reflLinkConfig0 U) t = g U (-t - 1))
    (hg_shift : ∀ U (j : ℤ) t, g (shift0Conf j U) t = g U (t + (j : ZMod (N 0))))
    {w : ℝ} (hw : 0 < w)
    (hmarg : ymExpect4D G s β N (fun U ↦ g U 0) ≤ w)
    (B : Finset (ZMod (N 0))) :
    ymExpect4D G s β N (fun U ↦ ∏ t ∈ B, g U t) ≤ w ^ B.card :=
  ymExpect4D_slab_set_joint_le hN0 hn hs hs_conj hs_inv β g hg_cont hg_nn hg_supp hg_refl
    hg_shift hw hmarg B
