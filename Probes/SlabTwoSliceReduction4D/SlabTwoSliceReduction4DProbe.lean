import Aperanton.SlabTwoSliceReduction4D

/-!
# Probe of SlabTwoSliceReduction4D (the window cluster, the Clay-synthesis page's 9T)

P1: the main statement of the module, word for word, at the group SU(2),
`ymExpect4D_mul_slab_eq`:
the reduction of a function of a time slab to a function of its two boundary slices.
In this file `G` abbreviates `SU2Group`: every instance argument of the theorem is found by Lean
for that group. The other hypotheses of the statement stay hypotheses of the row. It is also the
control of this folder without its bend.

The row proves no cold box and no hypothesis of a route. 2026-11-29.
Written by the script s3/repair/c1b/gen_c1b.mjs from the text of the library.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.RegionConditionalExpectation4D
open Aperanton.SlabTwoSliceReduction4D

namespace Aperanton.SlabTwoSliceReduction4DProbe

noncomputable section

/-- The group of the row. -/
abbrev G : Type := SU2Group

variable {L : ℕ} [NeZero L] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- P1. The main statement at SU(2). -/
theorem p1_at_su2 {s : G → ℝ} (hs : Continuous s) (β : ℝ) (a : ZMod L) {w : ℕ}
    (hw1 : 1 ≤ w) (hwL : w + 1 ≤ L) {H F : (Link4D (cons4 L Ms) → G) → ℝ}
    (hH : Continuous H) (hF : Continuous F)
    (hH_ext : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms), ¬ slabInterior a w e → U₁ e = U₂ e) → H U₁ = H U₂)
    (hF_loc : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms), slabClosed a w e → U₁ e = U₂ e) → F U₁ = F U₂) :
    ymExpect4D G s β (cons4 L Ms) (fun U ↦ H U * F U) =
      ymExpect4D G s β (cons4 L Ms) (fun U ↦
        H U * slabTwoSliceFn G s β a w F (sliceAt a U) (sliceAt (a + (w : ZMod L)) U)) :=
  ymExpect4D_mul_slab_eq G hs β a hw1 hwL hH hF hH_ext hF_loc

end

end Aperanton.SlabTwoSliceReduction4DProbe
