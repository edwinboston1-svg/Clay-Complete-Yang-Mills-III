import Aperanton.LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D

/-! Known answers of `LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D`:
LZ2 at the coupling zero from `levelsHalve_self`; LZ6 gives any conclusion from the hypotheses
of LH2, here (UNB) itself; two links of the loop of the slice of side four are distinct; LZ5 for
SU(2) at the coupling 1 and the truncation 1. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.LevelsHalvingUnboundedCold4D
open Aperanton.LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D

/-- LZ2 at the coupling zero. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d) (K : ℕ) :
    ∃ i₀ : SliceMode M d K, ∀ i, i ≠ i₀ → gramEig G M R 0 K i = 0 :=
  oneLevel_of_levelsHalve_from_zero G M R (le_refl (0 : ℝ))
    (levelsHalve_self G M R (le_refl (0 : ℝ)) K)

/-- From the hypotheses of LH2: (UNB), through `False`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (βs : ℕ → ℝ) (h0 : βs 0 = 0)
    (hβs : ∀ j, 0 ≤ βs j) (htop : Tendsto βs atTop atTop)
    (hlev : ∀ (j N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep (βs j) (βs (j + 1)) K) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  (levelsHalve_walk_hypothesis_false G C βs h0 hβs htop hlev).elim

/-- Two links of the loop of the slice of side four. -/
example : side4Loop.link 0 ≠ side4Loop.link 2 :=
  side4Loop.link_injective.ne (by decide)

/-- LZ5 for SU(2), at the coupling 1 and the truncation 1. -/
example : ¬ LevelsHalve SU2Group (slice4 1) su2GaugeCarrier.rep 0 1 1 :=
  not_levelsHalve_from_zero SU2Group su2GaugeCarrier one_pos le_rfl
