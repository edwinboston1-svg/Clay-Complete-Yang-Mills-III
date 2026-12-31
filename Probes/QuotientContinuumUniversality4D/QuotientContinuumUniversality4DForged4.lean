/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientContinuumUniversality4D

/-!
# Control `Forged4` for `Aperanton.QuotientContinuumUniversality4D`

Bends the Haar pushforward hypothesis `Measure.map π_G (probHaar G_sc) = probHaar G` of
`ballCondExpect_and_annulus_cover_pullback_eq` to `= Measure.dirac 1` (for a trivial homomorphism
`π_G = 1`, `Measure.map 1 (probHaar G_sc) = Measure.dirac 1 ≠ probHaar G`). Lean must refuse
`hhaar_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientContinuumUniversality4DForged4

open MeasureTheory
open Aperanton Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.QuotientContinuumUniversality4D

theorem forged4_ballCondPartition_pullback_with_dirac_one
    {G_sc G : Type*}
    [iG1 : Group G_sc] [iT1 : TopologicalSpace G_sc] [iTG1 : IsTopologicalGroup G_sc]
    [iC1 : CompactSpace G_sc] [iH1 : T2Space G_sc] [iS1 : SecondCountableTopology G_sc]
    [iM1 : MeasurableSpace G_sc] [iB1 : BorelSpace G_sc]
    [iG2 : Group G] [iT2 : TopologicalSpace G] [iTG2 : IsTopologicalGroup G]
    [iC2 : CompactSpace G] [iH2 : T2Space G] [iS2 : SecondCountableTopology G]
    [iM2 : MeasurableSpace G] [iB2 : BorelSpace G]
    (π_G : G_sc →* G) (hπ_cont : Continuous π_G)
    (hhaar_bad : Measure.map π_G (probHaar G_sc) = Measure.dirac 1)
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (M r R : ℕ) [iM : NeZero M] (z : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G_sc) :
    ballCondPartition G_sc (s ∘ π_G) β M r z W =
      ballCondPartition G s β M r z (fun e ↦ π_G (W e)) :=
  (@ballCondExpect_and_annulus_cover_pullback_eq G_sc G
    iG1 iT1 iTG1 iC1 iH1 iS1 iM1 iB1
    iG2 iT2 iTG2 iC2 iH2 iS2 iM2 iB2
    π_G hπ_cont hhaar_bad s hs β M r R iM z W).1

end Aperanton.QuotientContinuumUniversality4DForged4
