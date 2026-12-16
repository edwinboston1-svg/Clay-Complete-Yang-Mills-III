import Aperanton.TwoWallsAtTheWilsonComparison4D
import Aperanton.ColdSetStructure4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

/-!
# The first hypothesis of root 1368 at the Wilson comparison as a bound on the cost of finite sequences of couplings

Namespace `Aperanton.FiniteWilsonCost`. The module imports root 1372
`TwoWallsAtTheWilsonComparison4D` and `ColdSetStructure4D`. `F` is a faithful carrier,
`c = faithfulOneLoopSlope F`, `T = twoLoopStep c` and `A = swapDefect4D G F.wilsonPlaq`.

* `charge F M y j = |y (j + 1) - T (y j)| + (max 0 (A (y j) (2 ^ j * M) - 1 / 60))²`: the
  distance of one step of a sequence of couplings from the two-loop step, plus the square of
  the excess of the comparison over `1 / 60` on the side `2 ^ j * M`. `charge_nn`: it is not
  negative.
* `finiteCost F`: there are a base side `M ≥ 1`, ceilings `R j` and a number `B` such that for
  every `n` some sequence `y` with `c ≤ y j ≤ R j` at every `j` has
  `∑_{j < n} charge F M y j ≤ B`. The sequence may depend on `n`.
* `wall_iff`: `Wall1WeakCouplingColdRoute4D A c` of root 1368 holds exactly when `finiteCost F`
  holds.
* `boundedStarts F`: there are `M ≥ 1`, `Y` and `B` such that for every `n` some sequence `y`
  with `y 0 ≤ Y` and `c ≤ y j` for `j ≤ n` has `∑_{j < n} charge F M y j ≤ B`.
* `wall_iff_boundedStarts`: `Wall1WeakCouplingColdRoute4D A c` holds exactly when
  `boundedStarts F` holds.

The proof of `wall_iff` from right to left. The ceilings give a sequence `v` that is the limit,
along a subsequence of the horizons, of the sequences of the horizons. The charge is continuous
in the couplings, so the partial sums of the charge of `v` are at most `B` and the charge of `v`
is summable. Where a charge is below `(1 / 180)²` the comparison is at most `1 / 45`, and four
doublings at a fixed coupling give `1 / 80` on the side `16 * 2 ^ j * M`
(`swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth`). `chain_of_eventual` of root 1370 gives
the chain. From left to right a cold chain has no excess at any rung, and its steps are within
its summable errors of the two-loop step.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D Aperanton.FinishLineUnificationAndReduction4D
open Aperanton.UnifiedColdRouteAtTheWilsonComparison4D Aperanton.OptimalFourDimSymBoxContraction4D

namespace Aperanton.FiniteWilsonCost
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

def charge (M : ℕ) (y : ℕ → ℝ) (j : ℕ) :=
  |y (j+1) - twoLoopStep (faithfulOneLoopSlope F) (y j)| +
    (max 0 (swapDefect4D G F.wilsonPlaq (y j) (2^j*M) - 1/60))^2

omit [T2Space G] [SecondCountableTopology G] in
theorem charge_nn (M : ℕ) (y : ℕ → ℝ) (j : ℕ) : 0 ≤ charge F M y j :=
  add_nonneg (abs_nonneg _) (sq_nonneg _)

def finiteCost : Prop :=
  ∃ (M : ℕ) (R : ℕ → ℝ) (B : ℝ), 1 ≤ M ∧ ∀ n : ℕ, ∃ y : ℕ → ℝ,
    (∀ j, y j ∈ Icc (faithfulOneLoopSlope F) (R j)) ∧
    ∑ j ∈ Finset.range n, charge F M y j ≤ B

theorem wall_iff :
    TwoWallsToClayStandard4D.Wall1WeakCouplingColdRoute4D
      (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) ↔ finiteCost F := by
  have hc := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  rw [TwoWallsAtTheWilsonComparison4D.wall1_iff_exists_coldSequence,
    ← unifiedColdRoute_iff_exists_coldSequence]
  constructor
  · intro hr
    obtain ⟨ch⟩ := summableTwoLoopColdChain_of_unified_cold_route hc hr
    refine ⟨ch.M, ch.y, ∑' j, ch.err j, ch.hM, fun n ↦
      ⟨ch.y, fun j ↦ ⟨ch.hy_ge j, le_rfl⟩, ?_⟩⟩
    refine (Finset.sum_le_sum (g := ch.err) fun j _ ↦ ?_).trans
      (ch.herr_sum.sum_le_tsum _ (fun j _ ↦ ch.herr_nn j))
    have hz : swapDefect4D G F.wilsonPlaq (ch.y j) (2^j*ch.M) - 1/60 ≤ 0 := by
      linarith [ch.hcold j]
    unfold charge
    rw [max_eq_left hz, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact ch.hstep j
  · rintro ⟨M, R, B, hM, h⟩
    choose y hy hb using h
    have hcomp : IsCompact (Set.pi Set.univ (fun j ↦ Icc (faithfulOneLoopSlope F) (R j))) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨v, hv, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := y) (fun n j _ ↦ hy n j)
    have hvlo (j : ℕ) := (hv j (Set.mem_univ j)).1
    have hl (j : ℕ) := tendsto_pi_nhds.mp hlim j
    have hcost (j : ℕ) :
        Tendsto (fun n ↦ charge F M (y (φ n)) j) atTop (𝓝 (charge F M v j)) := by
      have hs := ((continuousOn_twoLoopStep (faithfulOneLoopSlope F)).continuousAt
        (isOpen_Ioi.mem_nhds (hc.trans_le (hvlo j)))).tendsto.comp (hl j)
      have hd := (Aperanton.Psychrotes.continuous_swapDefect4D_charPlaq F.rep
        (2^j*M)).continuousAt.tendsto.comp (hl j)
      exact ((hl (j+1)).sub hs).abs.add
        ((tendsto_const_nhds.max (hd.sub_const (1/60))).pow 2)
    have hs : Summable (charge F M v) := by
      refine summable_of_sum_range_le (c := B) (charge_nn F M v) fun n ↦ ?_
      apply le_of_tendsto (tendsto_finsetSum (Finset.range n) (fun j _ ↦ hcost j))
      filter_upwards [eventually_ge_atTop n] with l hnl
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (hnl.trans (hφ.id_le l))) (fun j _ _ ↦ charge_nn F M _ j)).trans
        (hb (φ l))
    have he : ∀ᶠ j in atTop, swapDefect4D G F.wilsonPlaq (v j) (2^j*(16*M)) ≤ 1/80 := by
      filter_upwards [hs.tendsto_atTop_zero.eventually
        (gt_mem_nhds (show (0:ℝ) < (1/180)^2 by norm_num))] with j hj
      change charge F M v j < (1/180)^2 at hj
      unfold charge at hj
      rw [show 2^j*(16*M) = 16*(2^j*M) by ring]
      apply swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G F.rep
      change swapDefect4D G F.wilsonPlaq (v j) (2^j*M) ≤ 1/45
      have hm := le_max_right 0 (swapDefect4D G F.wilsonPlaq (v j) (2^j*M) - 1/60)
      by_contra! hbad
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/180)
        (le_trans (by linarith) hm) 2
      linarith [abs_nonneg (v (j+1) - twoLoopStep (faithfulOneLoopSlope F) (v j))]
    obtain ⟨ch,_⟩ := chain_of_eventual (A := swapDefect4D G F.wilsonPlaq) (M := 16*M)
      (y := v) hc (by omega) hs (Eventually.of_forall hvlo)
      (Eventually.of_forall fun j ↦ le_add_of_nonneg_right (sq_nonneg _)) he
    exact .from_summable_cold_chain ⟨ch⟩

/-- A scalar bound on the initial coupling suffices. All constraints stop at the
finite horizon. Even the starting point may depend on the horizon. -/
def boundedStarts : Prop :=
  ∃ (M : ℕ) (Y B : ℝ), 1 ≤ M ∧ ∀ n : ℕ, ∃ y : ℕ → ℝ,
    y 0 ≤ Y ∧ (∀ j ≤ n, faithfulOneLoopSlope F ≤ y j) ∧
    ∑ j ∈ Finset.range n, charge F M y j ≤ B

theorem wall_iff_boundedStarts :
    TwoWallsToClayStandard4D.Wall1WeakCouplingColdRoute4D
      (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) ↔ boundedStarts F := by
  rw [wall_iff]
  constructor
  · rintro ⟨M, R, B, hM, h⟩
    refine ⟨M, R 0, B, hM, fun n ↦ ?_⟩
    obtain ⟨y, hy, hb⟩ := h n
    exact ⟨y, (hy 0).2, fun j _ ↦ (hy j).1, hb⟩
  rintro ⟨M, Y, B, hM, h⟩
  let c := faithfulOneLoopSlope F
  have hc : 0 < c := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  let b := (51/121:ℝ)*c^2*Real.log 2
  have hb : 0 ≤ b := by
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold b
    positivity
  let D := c*Real.log 2 + b/c + B
  refine ⟨M, fun j ↦ max c (Y + j*D), B, hM, fun n ↦ ?_⟩
  obtain ⟨y, hy, hlow, hcost⟩ := h n
  have upper : ∀ j ≤ n, y j ≤ Y + j*D := by
    intro j
    induction j with
    | zero => intro _; simpa using hy
    | succ j ih =>
      intro hj
      have hstep : charge F M y j ≤ B :=
        (Finset.single_le_sum (f := charge F M y) (fun i _ ↦ charge_nn F M y i)
          (Finset.mem_range.mpr hj)).trans hcost
      have ht : |y (j+1) - twoLoopStep c (y j)| ≤ B :=
        (le_add_of_nonneg_right (sq_nonneg _)).trans hstep
      have hdiv := div_le_div_of_nonneg_left hb hc (hlow j (by omega))
      have hd : y (j+1) - (y j + c*Real.log 2 + b/y j) ≤ B := (abs_le.mp ht).2
      push_cast
      unfold D
      linarith [ih (by omega)]
  let z (j : ℕ) := if j ≤ n then y j else c
  refine ⟨z, ?_, le_trans (le_of_eq ?_) hcost⟩
  · intro j
    unfold z
    split_ifs with hj
    · exact ⟨hlow j hj, le_max_of_le_right (upper j hj)⟩
    · exact ⟨le_rfl, le_max_left _ _⟩
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn := Finset.mem_range.mp hj
    simp only [charge, z, ite_eq_left hjn.le, ite_eq_left (show j+1 ≤ n from hjn)]

end
end Aperanton.FiniteWilsonCost
