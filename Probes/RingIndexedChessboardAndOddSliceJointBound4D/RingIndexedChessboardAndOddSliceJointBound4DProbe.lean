import Aperanton.RingIndexedChessboardAndOddSliceJointBound4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.RingIndexedChessboardAndOddSliceJointBound4D

/-- The known answer on the odd slices: a family of two constant slice functions. The expectation
    of an arrangement is the product of its constants, and the theorem returns exactly that
    product: the bound is attained. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n n' : ℕ} [NeZero n] (hN0 : N 0 = 2 * n) (hn : 0 < n) (hnn' : n = 2 * n') {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (c : Bool → ℝ) (hc : ∀ a, 0 < c a)
    (τ : ZMod n → Bool) :
    ymExpect4D G s β N (fun _ ↦ ∏ k : ZMod n, c (τ k)) ≤ ∏ k : ZMod n, c (τ k) :=
  ymExpect4D_multi_odd_slice_chess_axis0 hN0 hn hnn' hs hs_conj hs_inv β (fun a _ _ ↦ c a)
    (fun _ _ ↦ continuous_const) (fun a _ _ ↦ (hc a).le) (fun _ _ _ _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) c hc
    (fun a ↦ by
      rw [Finset.prod_const, Finset.card_univ, ZMod.card, ymExpect4D_const G hs β N])
    τ

/-- The odd slice of the position `1` on a ring of four odd slices (side `8`) mirrors to the odd
    slice of the position `2`: `-(2 * 1 + 1) = 2 * 2 + 1` modulo `8`. -/
example :
    ((2 * (-(1 : ZMod 4) - 1).val + 1 : ℕ) : ZMod 8) =
      -((2 * (1 : ZMod 4).val + 1 : ℕ) : ZMod 8) :=
  oddPos_neg (n := 4) (M := 8) rfl 1
