import Aperanton.SparseWilsonGrid4D

/-!
# Known answers for SparseWilsonGrid4D

K1. The node 0 of every grid has the offset 0.
K2. The side of the rung j over the base m is 2^(j+1) m.
K3. The minimum of the costs of a rung is nonnegative.
K4. The minimum is at most the cost at the node 0, which is the positive part of the excess of
    the score at the centre over 1/60.
K5. Every setting of absolute value at most one is within 1/(j+1) of a node of the rung j.
-/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SignedWilsonIntervals4D Aperanton.SparseWilsonGrid4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
  (M : ℕ) [NeZero M]

-- K1
example (n m j : ℕ) : offset n m j 0 = 0 := by simp [offset]

-- K2
example (m j : ℕ) : side m j = 2 ^ (j + 1) * m := by unfold side; ring

-- K3
example (b ε q : ℝ) (j : ℕ) : 0 ≤ minimumCost F M b ε q j := minimum_nonneg F M b ε q j

-- K4
example (b ε q : ℝ) (j : ℕ) :
    minimumCost F M b ε q j ≤ max 0 (score F M b ε q j 0 - 1 / 60) := by
  have h := minimum_le F M b ε q j 0
    (Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (by positivity), by positivity⟩)
  simpa [cost, offset] using h

-- K5
example (n m j : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    ∃ i ∈ nodes n m j, |offset n m j i - t| ≤ 1 / ((j : ℝ) + 1) := by
  obtain ⟨i, hi, h, _⟩ := round n m j t ht
  exact ⟨i, hi, h⟩

end
