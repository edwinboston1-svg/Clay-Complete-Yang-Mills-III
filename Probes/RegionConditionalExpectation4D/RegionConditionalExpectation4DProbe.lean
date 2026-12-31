import Aperanton.RegionConditionalExpectation4D

/-!
# Probe of RegionConditionalExpectation4D (the window cluster, the Clay-synthesis page's 9T)

P1: the main statement of the module, word for word, at the group SU(2),
`ymExpect4D_mul_regionCondExpect_eq`:
the pull-out of the conditional expectation given the links outside a set of links.
In this file `G` abbreviates `SU2Group`: every instance argument of the theorem is found by Lean
for that group. The other hypotheses of the statement stay hypotheses of the row. It is also the
control of this folder without its bend.

The row proves no cold box and no hypothesis of a route. 2026-11-29.
Written by the script s3/repair/c1b/gen_c1b.mjs from the text of the library.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.RegionConditionalExpectation4D

namespace Aperanton.RegionConditionalExpectation4DProbe

noncomputable section

/-- The group of the row. -/
abbrev G : Type := SU2Group

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- P1. The main statement at SU(2). -/
theorem p1_at_su2 {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H Φ : (Link4D N → G) → ℝ}
    (hH_cont : Continuous H) (hΦ_cont : Continuous Φ)
    (hH_ext : ∀ U₁ U₂ : Link4D N → G, (∀ e : Link4D N, ¬ P e → U₁ e = U₂ e) → H U₁ = H U₂) :
    ymExpect4D G s β N (fun U ↦ H U * Φ U) =
      ymExpect4D G s β N (fun U ↦ H U * regionCondExpect G s β P Φ U) :=
  ymExpect4D_mul_regionCondExpect_eq G hs β P hH_cont hΦ_cont hH_ext

end

end Aperanton.RegionConditionalExpectation4DProbe
