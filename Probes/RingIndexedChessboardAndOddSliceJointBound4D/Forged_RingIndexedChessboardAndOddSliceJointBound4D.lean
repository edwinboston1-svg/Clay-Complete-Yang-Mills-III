import Aperanton.RingIndexedChessboardAndOddSliceJointBound4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.RingIndexedChessboardAndOddSliceJointBound4D

/- FORGED CONTROL. It must fail on its claim: the estimate of the odd slices for several
   functions is claimed on a side whose half is ODD (`n = 2 n' + 1`). There a slice lies on the
   mirror plane and the two halves of the ring are not mirror images of each other; the theorem
   asks for `n = 2 n'`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n n' : ℕ} [NeZero n] (hN0 : N 0 = 2 * n) (hn : 0 < n) (hodd : n = 2 * n' + 1)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (c : Bool → ℝ) (hc : ∀ a, 0 < c a)
    (τ : ZMod n → Bool) :
    ymExpect4D G s β N (fun _ ↦ ∏ k : ZMod n, c (τ k)) ≤ ∏ k : ZMod n, c (τ k) :=
  ymExpect4D_multi_odd_slice_chess_axis0 hN0 hn hodd hs hs_conj hs_inv β (fun a _ _ ↦ c a)
    (fun _ _ ↦ continuous_const) (fun a _ _ ↦ (hc a).le) (fun _ _ _ _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) c hc
    (fun a ↦ by
      rw [Finset.prod_const, Finset.card_univ, ZMod.card, ymExpect4D_const G hs β N])
    τ
