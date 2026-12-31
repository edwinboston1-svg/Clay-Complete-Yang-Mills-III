import Aperanton.TwoSliceUniformDensity4D

/-!
# Control of TwoSliceUniformDensity4D: the defect below log 3

The inequality asks the defect of the Wilson measure `exactAxis0Defect G R β N Ms` below
`log 2`. Here it is given below `log 3`.

The window cluster (the Clay-synthesis page's 9T). It must stop with exactly one error.
2026-11-29. Written by the script s3/repair/c1b/gen_c1b.mjs from the text of the library.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.WeightedGramBlocks Aperanton.WilsonSlabCluster4D
open Aperanton.TwoSliceVarianceCluster4D
open Aperanton.TwoSliceUniformDensity4D

namespace Aperanton.TwoSliceUniformDensity4DForged1

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem forged_defect_below_log_three {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (N : ℕ) [NeZero N] (L : ℕ) [NeZero L]
    (hA : exactAxis0Defect G R β N Ms < Real.log 3)
    (Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ)
    (hΦ : Continuous (fun p : (Link3D Ms → G) × (Link3D Ms → G) ↦ Φ p.1 p.2))
    (hΦl : ∀ (g : Site3D Ms → G) (Va Vb : Link3D Ms → G), Φ (gauge3D g Va) Vb = Φ Va Vb)
    (hΦr : ∀ (g : Site3D Ms → G) (Va Vb : Link3D Ms → G), Φ Va (gauge3D g Vb) = Φ Va Vb)
    {C : ℝ} (hC : ∀ Va Vb : Link3D Ms → G, |Φ Va Vb| ≤ C) (n g h g' : ℕ)
    (hL : 2 * (n + 1 + 1) + g + h + g' = L) (hg' : N ≤ g' + 1) :
    |ymExpect4D G (charPlaq G R) β (cons4 L Ms) (pairFn Φ n (g + h)) -
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) (meanFn Φ n) ^ 2| ≤
      (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((h : ℝ) / (N : ℝ)) *
          (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (pairFn Φ n g) -
            ymExpect4D G (charPlaq G R) β (cons4 L Ms) (meanFn Φ n) ^ 2) +
        12 * C ^ 2 * (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N) :=
  wilson_twoSliceFn_variance_cluster G R hβ Ms N L hA Φ hΦ hΦl hΦr hC n g h g' hL hg'

end

end Aperanton.TwoSliceUniformDensity4DForged1
