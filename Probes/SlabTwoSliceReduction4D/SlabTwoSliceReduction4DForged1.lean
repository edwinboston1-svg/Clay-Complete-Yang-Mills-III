import Aperanton.SlabTwoSliceReduction4D

/-!
# Control of SlabTwoSliceReduction4D: a function of a wider slab

The reduction asks that `F` reads only the links of the closed slab of `w + 1` slices. Here
`F` is allowed the closed slab of `w + 2` slices.

The window cluster (the Clay-synthesis page's 9T). It must stop with exactly one error.
2026-11-29. Written by the script s3/repair/c1b/gen_c1b.mjs from the text of the library.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.RegionConditionalExpectation4D
open Aperanton.SlabTwoSliceReduction4D

namespace Aperanton.SlabTwoSliceReduction4DForged1

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {L : ℕ} [NeZero L] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

theorem forged_function_of_a_wider_slab {s : G → ℝ} (hs : Continuous s) (β : ℝ) (a : ZMod L) {w : ℕ}
    (hw1 : 1 ≤ w) (hwL : w + 1 ≤ L) {H F : (Link4D (cons4 L Ms) → G) → ℝ}
    (hH : Continuous H) (hF : Continuous F)
    (hH_ext : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms), ¬ slabInterior a w e → U₁ e = U₂ e) → H U₁ = H U₂)
    (hF_loc : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms), slabClosed a (w + 1) e → U₁ e = U₂ e) → F U₁ = F U₂) :
    ymExpect4D G s β (cons4 L Ms) (fun U ↦ H U * F U) =
      ymExpect4D G s β (cons4 L Ms) (fun U ↦
        H U * slabTwoSliceFn G s β a w F (sliceAt a U) (sliceAt (a + (w : ZMod L)) U)) :=
  ymExpect4D_mul_slab_eq G hs β a hw1 hwL hH hF hH_ext hF_loc

end

end Aperanton.SlabTwoSliceReduction4DForged1
