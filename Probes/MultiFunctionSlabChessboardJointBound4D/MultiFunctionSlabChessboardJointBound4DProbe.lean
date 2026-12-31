import Aperanton.MultiFunctionSlabChessboardJointBound4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.MultiFunctionSlabChessboardJointBound4D

/-- The known answer: a family of two constant slab functions. The expectation of an arrangement
    is the product of its constants, and the theorem returns exactly that product: the bound is
    attained. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (c : Bool → ℝ) (hc : ∀ a, 0 < c a)
    (τ : ZMod (N 0) → Bool) :
    ymExpect4D G s β N (fun _ ↦ ∏ t : ZMod (N 0), c (τ t)) ≤ ∏ t : ZMod (N 0), c (τ t) :=
  ymExpect4D_multi_slab_chess_axis0 hN0 hn hs hs_conj hs_inv β (fun a _ _ ↦ c a)
    (fun _ _ ↦ continuous_const) (fun a _ _ ↦ (hc a).le) (fun _ _ _ _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) c hc
    (fun a ↦ by
      rw [Finset.prod_const, Finset.card_univ, ZMod.card, ymExpect4D_const G hs β N])
    τ

/-- The combinatorial statement at numbers: on a ring of four slabs with two kinds, the function
    `Z τ = ∏ t, w (τ t)` with the weights `1 / 2` and `1` has the mirror inequality with
    equality, and the theorem returns `Z τ ≤ ∏ t, w (τ t)`. -/
example (w : Bool → ℝ) (hw : ∀ a, 0 < w a)
    (hRP : ∀ (c : ZMod 4) (τ : ZMod 4 → Bool),
      (∏ t : ZMod 4, w (τ t)) ^ 2 ≤
        (∏ t : ZMod 4, w (keepRefl 2 c τ t)) * ∏ t : ZMod 4, w (otherRefl 2 c τ t))
    (τ : ZMod 4 → Bool) : ∏ t : ZMod 4, w (τ t) ≤ ∏ t : ZMod 4, w (τ t) :=
  arrangement_le_prod_of_reflection_positive (m := 4) (n := 2) rfl
    (fun σ ↦ ∏ t : ZMod 4, w (σ t)) (fun σ ↦ Finset.prod_nonneg fun t _ ↦ (hw _).le) hRP w hw
    (fun a ↦ by
      rw [Finset.prod_const, Finset.card_univ, ZMod.card]) τ
