import Aperanton.RegionConditionalExpectation4D

/-!
# Control of RegionConditionalExpectation4D: a function that reads the region

The pull-out `ymExpect4D (H · Φ) = ymExpect4D (H · regionCondExpect Φ)` asks that `H` does not
read the links of the region. Here `H` is asked only not to read the links OUTSIDE it.

The window cluster (the Clay-synthesis page's 9T). It must stop with exactly one error.
2026-11-29. Written by the script s3/repair/c1b/gen_c1b.mjs from the text of the library.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.RegionConditionalExpectation4D

namespace Aperanton.RegionConditionalExpectation4DForged1

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem forged_function_that_reads_the_region {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H Φ : (Link4D N → G) → ℝ}
    (hH_cont : Continuous H) (hΦ_cont : Continuous Φ)
    (hH_ext : ∀ U₁ U₂ : Link4D N → G, (∀ e : Link4D N, P e → U₁ e = U₂ e) → H U₁ = H U₂) :
    ymExpect4D G s β N (fun U ↦ H U * Φ U) =
      ymExpect4D G s β N (fun U ↦ H U * regionCondExpect G s β P Φ U) :=
  ymExpect4D_mul_regionCondExpect_eq G hs β P hH_cont hΦ_cont hH_ext

end

end Aperanton.RegionConditionalExpectation4DForged1
