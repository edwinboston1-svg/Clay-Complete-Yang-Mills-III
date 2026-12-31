import Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D

/-! Known answers of `LevelsHalveAboveAColdCouplingAndOneSideWindow4D`:
the hypothesis of CG5 (the halving at every side under `aW 4`) gives the hypothesis of LC2;
LC1 at one coupling, by `levelsHalve_self` (the doubling at one coupling keeps the box cold);
a uniform step gives the window hypothesis of LC6. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.LevelsHalvingUnboundedCold4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D

/-- CG5's hypothesis gives LC2's: the side `2 ^ 4 * M` serves. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ δ : ℝ} (hβ₁ : 0 ≤ β₁) (hδ : 0 ≤ δ)
    (hlev : ∀ b : ℝ, β₁ ≤ b → ∀ (N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep b (b + δ) K) :
    ColdGain (swapDefect4D G C.wilsonPlaq) β₁ δ :=
  coldGain_of_levelsHalve_at_one_side G C hβ₁ hδ fun b hb hc ↦ by
    obtain ⟨M, hM, hA⟩ := hc
    have hN : NeZero (2 ^ 4 * M) := ⟨(Nat.mul_pos (by norm_num) hM).ne'⟩
    have h4 := W9Walk.lemma_W1 C.interfaceICrit_swapDefect4D b M hA 4
    exact ⟨2 ^ 4 * M, hN, h4, hlev b hb (2 ^ 4 * M) h4⟩

/-- LC1 at one coupling: a box under `aW 4` has a cold doubled box at the same coupling. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {b : ℝ} (hb : 0 ≤ b) (N : ℕ) [NeZero N]
    (hA : swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4) :
    swapDefect4D G C.wilsonPlaq b (2 * N) ≤ 1 / 80 :=
  cold_next_of_levelsHalve G C hb hb N hA
    (Filter.Eventually.of_forall fun K ↦ levelsHalve_self G (slice4 N) C.rep hb K)

/-- A uniform step gives the window hypothesis of LC6. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {δ : ℝ} (hδ : 0 < δ)
    (hlev : ∀ b : ℝ, 1 / (430 * (d : ℝ)) ≤ b →
      ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
      ∃ N : ℕ, ∃ _ : NeZero N, swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 ∧
        ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep b (b + δ) K) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  unboundedCold_of_levelsHalve_window_above_strong_window G C fun _ ↦
    ⟨δ, hδ, fun b hb _ hc ↦ hlev b hb hc⟩
