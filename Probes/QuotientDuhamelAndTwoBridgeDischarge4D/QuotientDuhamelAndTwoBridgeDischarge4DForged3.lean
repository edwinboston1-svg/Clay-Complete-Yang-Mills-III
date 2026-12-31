/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D

/-!
# Control `Forged3` for `Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D`

Bends the lattice-measure observable continuity hypothesis `Continuous Ψ` in
`ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov` (`QDBD3a`) to
`hΨ_bad : Measurable Ψ`. Lean must refuse `hΨ_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientDuhamelAndTwoBridgeDischarge4DForged3

open MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVOctaveScales4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

theorem forged3_plaqCov_integral_with_measurable_instead_of_continuous
    (G_sc G : Type)
    [iGsc : Group G_sc] [tGsc : TopologicalSpace G_sc] [tgGsc : IsTopologicalGroup G_sc]
    [cGsc : CompactSpace G_sc] [t2Gsc : T2Space G_sc] [scGsc : SecondCountableTopology G_sc]
    [mGsc : MeasurableSpace G_sc] [bGsc : BorelSpace G_sc]
    [iG : Group G] [tG : TopologicalSpace G]
    (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [iFin : Fintype π_G.ker]
    (s : G → ℝ) (hs_cont : Continuous (s ∘ π_G))
    (β_G α β_sc : ℝ) (M : ℕ) [iM : NeZero M]
    (Ψ : (Link4D (cube4 M) → G_sc) → ℝ) (hΨ_bad : Measurable Ψ) :
    ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π_G s β_G α) β_G (cube4 M) Ψ -
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) Ψ =
      ∫ t in (0 : ℝ)..1, ∑ p : Plaquette4D (cube4 M),
        duhamelActionCovPair (linkHaar4D G_sc (cube4 M))
          (wilsonAction4D F_sc.wilsonPlaq β_sc)
          (wilsonAction4D (sheetTamedCoverPlaq F_sc π_G s β_G α) β_G)
          Ψ
          (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G s β_G α β_sc
            (plaquetteHolonomy4D U p)) t :=
  @ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov
    G_sc G iGsc tGsc tgGsc cGsc t2Gsc scGsc mGsc bGsc iG tG
    d_sc F_sc π_G iFin s hs_cont β_G α β_sc M iM Ψ hΨ_bad

end Aperanton.QuotientDuhamelAndTwoBridgeDischarge4DForged3
