import Aperanton.DecayOfCorrelationsFromTheReadingOfABoxAndAtEveryStageOfASchedule4D

/-!
# A forged claim, staked to be refused

`box_two_slab_cluster_of_le` claimed with the base `43 r` in the place of `86 r`: the factor two
of `exp x - 1 ≤ 2 x` left out. Staked before the run: `LEAN_RC=1`, one error (a type mismatch).
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.WilsonSlabCluster4D
open Aperanton.DecayOfCorrelationsFromTheReadingOfABoxAndAtEveryStageOfASchedule4D

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : ℕ) [NeZero M] (L : ℕ) [NeZero L] {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β M ≤ r) (hr86 : r ≤ 1 / 86)
    (p : ZMod L) (ℓ₁ ℓ₂ : List (SliceObs G (slice4 M))) (hne₁ : ℓ₁ ≠ []) (hne₂ : ℓ₂ ≠ [])
    (g g' : ℕ) (hL : ℓ₁.length + g + ℓ₂.length + g' = L) (hg' : M ≤ g' + 1) :
    |ymExpect4D G (charPlaq G R) β (cons4 L (slice4 M))
        (fun U ↦ slabFn p ℓ₁ U * slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂ U) -
      ymExpect4D G (charPlaq G R) β (cons4 L (slice4 M)) (slabFn p ℓ₁) *
        ymExpect4D G (charPlaq G R) β (cons4 L (slice4 M))
          (slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂)| ≤
      slabC ℓ₁ * slabC ℓ₂ *
        ((43 * r) ^ (((g + 1 : ℕ) : ℝ) / (M : ℝ)) + 6 * (43 * r) ^ ((g' + 1) / M)) :=
  box_two_slab_cluster_of_le G R hβ M L hr hr86 p ℓ₁ ℓ₂ hne₁ hne₂ g g' hL hg'
