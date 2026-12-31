import Aperanton.TwoSliceVarianceCluster4D

/-!
# Probe of TwoSliceVarianceCluster4D (the window cluster, the Clay-synthesis page's 9T)

P1: the main statement of the module, word for word, at the group SU(2),
`wilson_twoSlice_variance_cluster`:
the cluster inequality for a sum of products of slice functions on two slices.
In this file `G` abbreviates `SU2Group`: every instance argument of the theorem is found by Lean
for that group. The other hypotheses of the statement stay hypotheses of the row. It is also the
control of this folder without its bend.

The row proves no cold box and no hypothesis of a route. 2026-11-29.
Written by the script s3/repair/c1b/gen_c1b.mjs from the text of the library.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D Aperanton.WeightedGramBlocks
open Aperanton.WeightedSliceTrace4D Aperanton.WilsonSlabCluster4D
open Aperanton.TwoSliceKernelGramBound
open Aperanton.TwoSliceVarianceCluster4D

namespace Aperanton.TwoSliceVarianceCluster4DProbe

noncomputable section

/-- The group of the row. -/
abbrev G : Type := SU2Group


/-- P1. The main statement at SU(2). -/
theorem p1_at_su2 {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (N : ℕ) [NeZero N] (L : ℕ) [NeZero L]
    (hA : exactAxis0Defect G R β N Ms < Real.log 2)
    {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ Va Vb : Link3D Ms → G, |tensorSum fa fb Va Vb| ≤ C) (n g h g' : ℕ)
    (hL : 2 * (n + 1 + 1) + g + h + g' = L) (hg' : N ≤ g' + 1) :
    |ymExpect4D G (charPlaq G R) β (cons4 L Ms) (pairFn (tensorSum fa fb) n (g + h)) -
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) (meanFn (tensorSum fa fb) n) ^ 2| ≤
      (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((h : ℝ) / (N : ℝ)) *
          (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (pairFn (tensorSum fa fb) n g) -
            ymExpect4D G (charPlaq G R) β (cons4 L Ms) (meanFn (tensorSum fa fb) n) ^ 2) +
        12 * C ^ 2 * (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N) :=
  wilson_twoSlice_variance_cluster G R hβ Ms N L hA fa fb hC0 hC n g h g' hL hg'

end

end Aperanton.TwoSliceVarianceCluster4DProbe
