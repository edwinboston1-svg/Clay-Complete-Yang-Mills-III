import Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D

/- FORGED CONTROL. A false claim that must be rejected: under the hypotheses of `WSR0` the mean
   over the larger set is within `ε` of `c`, with no term for the complement of the event (the
   module proves the bound `ε + 2 B E_S[1_{Eᶜ}]`; the probe shows the instance `F = 1`, `c = 0`,
   `ε = 0`, `E` empty, at which the mean is 1 and the claimed bound is 0). -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {F : (Link4D Nf → G) → ℝ} (hF_m : Measurable F) {B : ℝ} (hF_b : ∀ U, |F U| ≤ B)
    {c ε : ℝ} (hc : |c| ≤ B) (hε : 0 ≤ ε)
    {E : Set (Link4D Nf → G)} (hE : MeasurableSet E) (Vc : Link4D Nc → G)
    (hclose : ∀ U' ∈ E,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a F Vc U' - c| ≤ ε)
    (U : Link4D Nf → G) :
    |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S F Vc U - c| ≤ ε :=
  stepSetCondExpect_near_const_of_inner_on_event G hs a β S_a S hsub hF_m hF_b hc hε hE Vc
    hclose U
