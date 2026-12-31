import Aperanton.SignedWilsonIntervals4D

/-!
# Known answers for SignedWilsonIntervals4D

K1. With the shift zero the balance is 46 Z_full - 45 Z_half^2.
K2. A cold reading passes through the balance to the bar 1/45.
K3. At the setting zero every box has an interval on which the integral of the balance is
    nonnegative.
K4. A nonnegative integral of the balance on an interval gives a setting of that interval at
    which the box reads at most 1/45.
-/

set_option autoImplicit false

open Set MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SignedWilsonIntervals4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)

-- K1
example (N : ℕ) [NeZero N] (t : ℝ) :
    balance F N 0 t = 46 * fullZ F N t - 45 * (halfZ F N t) ^ 2 := by
  simp [balance]

-- K2
example (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t)
    (hc : swapDefect4D G F.wilsonPlaq t N ≤ 1 / 80) :
    swapDefect4D G F.wilsonPlaq t N ≤ 1 / 45 :=
  comparison_of_balance F N ht (balance_of_cold F N 0 ht hc).le

-- K3
example (N : ℕ) [NeZero N] :
    ∃ u : ℝ, 0 < u ∧ u ≤ 0 + 1 ∧ 0 ≤ ∫ x in (0 : ℝ)..u, balance F N 0 x :=
  interval_of_cold F N 0 le_rfl one_pos
    (by rw [swapDefect4D_beta_zero]; norm_num)

-- K4
example (N : ℕ) [NeZero N] {r l u : ℝ} (hl : 0 ≤ l) (hlu : l < u)
    (hs : 0 ≤ ∫ t in l..u, balance F N r t) :
    ∃ t ∈ Icc l u, swapDefect4D G F.wilsonPlaq t N ≤ 1 / 45 :=
  select_interval F N hl hlu hs

end
