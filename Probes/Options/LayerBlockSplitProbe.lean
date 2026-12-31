/-
  LayerBlockSplitProbe.lean -- known answers K68 for the module LayerBlockSplit4D (the Clay spec
  page's section 101, staked `03dfe9921f`; there K-LB).

    K68a  at `β = 0` the weight of a block is `1`, for every group and every plaquette function.
    K68b  at `β = 0` the weight of the two cut layers is `1`.  (So LB4 reads `1 = 1 · 1 · 1`
          there.)
    K68c  at `m = 1` the four indices of the two halves are the residues `0, 1, 2, 3` of the
          circle of length four.
  Expected: accepted; the `#print axioms` lines within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.LayerBlockSplit4D

open MeasureTheory Aperanton.LatticeGaugeModel4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D

namespace Aperanton.Probes.LayerBlockSplit

/-- K68a. -/
theorem k68a {G : Type*} [Group G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}
    (s : G → ℝ) (x : Block G Ms m) : halfW (wilsonP s 0) x = 1 := by
  simp [halfW, tempW, spatW, wilsonP]

/-- K68b. -/
theorem k68b {G : Type*} [Group G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}
    (s : G → ℝ) (x x' : Block G Ms m) : kRaw (wilsonP s 0) x x' = 1 := by
  simp [kRaw, tempW, wilsonP]

/-- K68c. -/
theorem k68c :
    (blockIdx 1 (Sum.inl 0)).val = 0 ∧ (blockIdx 1 (Sum.inl 1)).val = 1 ∧
      (blockIdx 1 (Sum.inr 0)).val = 2 ∧ (blockIdx 1 (Sum.inr 1)).val = 3 :=
  ⟨timeLo_val 1 0, timeLo_val 1 1, timeHi_val 1 0, timeHi_val 1 1⟩

end Aperanton.Probes.LayerBlockSplit

#print axioms Aperanton.Probes.LayerBlockSplit.k68a
#print axioms Aperanton.Probes.LayerBlockSplit.k68b
#print axioms Aperanton.Probes.LayerBlockSplit.k68c
