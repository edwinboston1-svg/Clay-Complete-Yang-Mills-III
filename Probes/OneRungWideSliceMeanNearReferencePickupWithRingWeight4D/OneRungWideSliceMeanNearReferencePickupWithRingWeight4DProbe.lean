import Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D

/- PROBE 1 (the claim of the control is false). With `F = 1`, `c = 0`, `B = 1`, `ε = 0` and the
   empty event `E` the hypotheses of `WSR0` hold (the closeness is asked of no configuration),
   and the one-rung mean of the constant 1 is 1: so `|E_S[F] - c| ≤ ε` fails there. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    ¬ (|stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun _ ↦ (1 : ℝ)) Vc U - 0| ≤ 0) := by
  rw [stepSetCondExpect_const G hs a β S 1 Vc U, sub_zero, abs_one]
  norm_num

/- PROBE 2 (the instance of `WSR0` at the whole space). When the inner mean is within `ε` of `c`
   at every configuration, the theorem returns its bound with the indicator of the empty set. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {F : (Link4D Nf → G) → ℝ} (hF_m : Measurable F) {B : ℝ} (hF_b : ∀ U, |F U| ≤ B)
    {c ε : ℝ} (hc : |c| ≤ B) (hε : 0 ≤ ε) (Vc : Link4D Nc → G)
    (hclose : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a F Vc U' - c| ≤ ε)
    (U : Link4D Nf → G) :
    |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S F Vc U - c| ≤
      ε + 2 * B * stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        ((Set.univ : Set (Link4D Nf → G))ᶜ.indicator fun _ ↦ (1 : ℝ)) Vc U :=
  stepSetCondExpect_near_const_of_inner_on_event G hs a β S_a S hsub hF_m hF_b hc hε
    MeasurableSet.univ Vc (fun U' _ ↦ hclose U') U

/- PROBE 3 (the good ring of the empty region). The empty region has no 2-ring: every fine
   configuration is in its good ring. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ_f δ_w : ℝ) (Vc : Link4D Nc → G)
    (U' : Link4D Nf → G) :
    U' ∈ goodRingEvent L hNf δ_f δ_w (∅ : Finset (Site4D Nc)) Vc := by
  change ∀ y ∈ regCollarBlocks Nc 2 (∅ : Finset (Site4D Nc)),
    y ∉ (∅ : Finset (Site4D Nc)) → (Vc, U') ∉ cellBadStepEvent L hNf δ_f δ_w y
  intro y hy _
  obtain ⟨_, z₀, hz₀, _⟩ := Finset.mem_filter.mp hy
  exact absurd hz₀ (Finset.notMem_empty _)

/- PROBE 4 (the main statement is available for every group of the class). The radius of the
   first rung inside a wide slice is positive and at most 1/100. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧ r_0 ≤ 1 / 100 := by
  obtain ⟨r_0, hpos, -, h100, -⟩ := nestedBallAnnulus_wideSlice_mean_near_refPickup L
  exact ⟨r_0, hpos, h100⟩
