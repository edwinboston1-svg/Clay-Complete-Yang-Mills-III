/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedWilsonIntervals4D
import Aperanton.SparseWilsonResponse4D
import Aperanton.ColdSetStructure4D

/-!
# A finite minimum of signed MUV7 estimates on each two-loop rung

At the next dyadic side L, test the offsets i/D for -D ≤ i ≤ D where
D = 1000 (j + 1 + 192 d L⁴). The cost at i is the absolute offset plus
the positive part of the excess of doubledEstimate over 1/60.

For any fixed positive ε and q, the existence of a positive base and an
intercept with these minima tending to zero is equivalent to the existence
of the faithful cold two-loop schedule. The minimum is over a fixed finite
grid, while its entries still involve Wilson integrals. The limit is not
assumed or proved in the equivalence.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Aperanton.SparseWilsonGrid4D
open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.StapledPolymerTwoLoopTrajectoryAndTransfer4D
open Aperanton.SignedWilsonIntervals4D Aperanton.SparseWilson Aperanton.SparseResponse

noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
  (M : ℕ) [NeZero M]

def side (m j : ℕ) := 2 * (2^j*m)

def denom (n m j : ℕ) := 1000 * (j + 1 + 192 * n * (side m j)^4)
def nodes (n m j : ℕ) : Finset ℤ := Finset.Icc (-(denom n m j : ℤ)) (denom n m j : ℤ)
def offset (n m j : ℕ) (i : ℤ) : ℝ := (i : ℝ)/(denom n m j : ℝ)

lemma dpos (n m j : ℕ) : 0 < (denom n m j : ℝ) := by unfold denom; positivity
lemma inhabited_nodes (n m j : ℕ) : (nodes n m j).Nonempty :=
  ⟨0, Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (by positivity), by positivity⟩⟩

lemma round (n m j : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    ∃ i ∈ nodes n m j,
      |offset n m j i - t| ≤ 1/((j : ℝ)+1) ∧
      192 * (n:ℝ) * (side m j : ℝ)^4 * |offset n m j i - t| ≤ 1/1000 := by
  let D := denom n m j
  have hD : 0 < (D : ℝ) := dpos n m j
  let i : ℤ := ⌊t*(D : ℝ)⌋
  have hlo : -(D : ℤ) ≤ i := by
    apply Int.le_floor.mpr
    push_cast
    nlinarith [(abs_le.mp ht).1]
  have hle : (i:ℝ) ≤ t*(D : ℝ) := Int.floor_le _
  have hhi : i ≤ (D : ℤ) := by
    have : (i:ℝ) ≤ (D:ℝ) := by nlinarith [(abs_le.mp ht).2]
    exact_mod_cast this
  have hclose : |offset n m j i - t| ≤ 1/(D:ℝ) := by
    change |(i:ℝ)/D-t| ≤ _
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hD).mpr hle)), neg_sub,
      sub_le_iff_le_add, ← add_div, le_div_iff₀ hD]
    have hi : t*(D:ℝ) < (i:ℝ)+1 := Int.lt_floor_add_one _
    linarith
  have hDval : (D:ℝ) = 1000 * ((j:ℝ)+1+192*(n:ℝ)*(side m j : ℝ)^4) := by
    unfold D denom
    push_cast
    rfl
  refine ⟨i, Finset.mem_Icc.mpr ⟨hlo,hhi⟩, hclose.trans ?_, ?_⟩
  · apply one_div_le_one_div_of_le (by positivity)
    rw [hDval]
    have : 0 ≤ 192*(n:ℝ)*(side m j : ℝ)^4 := by positivity
    linarith
  · apply le_trans (mul_le_mul_of_nonneg_left hclose (by positivity))
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hD, hDval]
    linarith

def slope := faithfulOneLoopSlope F * Real.log 2

def score (b ε q : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  doubledEstimate F M (cap ε (slope F) q) ε q (center F b j)
    (faithfulTwoLoopStep F b (fun _ ↦ 0) j + u) j

def cost (b ε q : ℝ) (j : ℕ) (i : ℤ) : ℝ :=
  |offset d M j i| + max 0 (score F M b ε q j (offset d M j i) - 1/60)

def minimumCost (b ε q : ℝ) (j : ℕ) : ℝ :=
  ((nodes d M j).image (cost F M b ε q j)).min'
    ((inhabited_nodes d M j).image _)

theorem minimum_attained (b ε q : ℝ) (j : ℕ) :
    ∃ i ∈ nodes d M j, cost F M b ε q j i = minimumCost F M b ε q j :=
  Finset.mem_image.mp (Finset.min'_mem _ _)

theorem minimum_nonneg (b ε q : ℝ) (j : ℕ) : 0 ≤ minimumCost F M b ε q j := by
  obtain ⟨i, _, hi⟩ := minimum_attained F M b ε q j
  rw [← hi]
  exact add_nonneg (abs_nonneg _) (le_max_left _ _)

theorem minimum_le (b ε q : ℝ) (j : ℕ) (i : ℤ) (hi : i ∈ nodes d M j) :
    minimumCost F M b ε q j ≤ cost F M b ε q j i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)

private lemma slope_pos : 0 < slope F :=
  mul_pos (ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F) (Real.log_pos one_lt_two)

theorem eventual_score {b ε q : ℝ} (hb : 2 * faithfulOneLoopSlope F ≤ b)
    (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ j : ℕ in atTop, ∀ u : ℝ, |u| ≤ slope F / 2 →
      |score F M b ε q j u -
        swapDefect4D G F.wilsonPlaq (center F b (j+1) + u) (side M j)| ≤ 1/1000 := by
  have hs := slope_pos F
  have hc := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  let k := cap ε (slope F) q
  have ht : Tendsto (faithfulTwoLoopStep F b (fun _ ↦ 0)) atTop (𝓝 (slope F)) :=
    tendsto_faithfulTwoLoopStep F hb tendsto_const_nhds
  filter_upwards [eventual_doubled F M hε hs hq,
    ht.eventually (lt_mem_nhds (show slope F / 2 < slope F by linarith)),
    (bound_summable (2*M) k hq).tendsto_atTop_zero.eventually
      (gt_mem_nhds (show (0:ℝ) < 1/13000 by norm_num))] with j hj hstep htail
  intro u hu
  have hy : slope F * j ≤ center F b j := by
    rw [mul_comm]
    exact (le_add_of_nonneg_left hc.le).trans
      (faithfulTwoLoopBetaSchedule_linear_lower_bound F hb (fun _ ↦ neg_nonpos.mpr hc.le) j)
  have hh : 0 ≤ faithfulTwoLoopStep F b (fun _ ↦ 0) j + u := by
    linarith [(abs_le.mp hu).1]
  have hd := hj (center F b j) _ hy hh
  have hsum : center F b j + (faithfulTwoLoopStep F b (fun _ ↦ 0) j + u) =
      center F b (j+1) + u := by unfold faithfulTwoLoopStep center; ring
  dsimp only at hd
  rw [hsum] at hd
  unfold score side
  change bound (2*M) (cap ε (slope F) q) q j < 1/13000 at htail
  rw [abs_le]
  constructor <;> linarith only [hd.1, hd.2, htail]

/-- Recover the schedule on a rescaled base, including the crossover. -/
theorem schedule_of_minimum {b ε q : ℝ} (hb : 2 * faithfulOneLoopSlope F ≤ b)
    (hε : 0 < ε) (hq : 0 < q) (hlim : Tendsto (minimumCost F M b ε q) atTop (𝓝 0)) :
    ∃ (j : ℕ) (e : ℕ → ℝ), ColdSchedule F (dyadicConfBase (16*M) j)
      (b + (j : ℝ) * (faithfulOneLoopSlope F * Real.log 2)) e := by
  apply schedule_of_nearby F hb
  let ρ := minimumCost F M b ε q
  have hr : Tendsto (fun m : ℕ ↦ ρ (m-1)) atTop (𝓝 0) :=
    hlim.comp (tendsto_sub_atTop_nat 1)
  refine ⟨_, hr, ?_⟩
  have hs := slope_pos F
  have hev : ∀ᶠ j : ℕ in atTop, ∃ t : ℝ, |t-center F b (j+1)| ≤ ρ j ∧
      swapDefect4D G F.wilsonPlaq t (side M j) ≤ 1/45 := by
    filter_upwards [eventual_score F M hb hε hq,
      hlim.eventually (gt_mem_nhds (half_pos hs)),
      hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/1000 by norm_num))] with j hj h1 h2
    obtain ⟨i, _, hi⟩ := minimum_attained F M b ε q j
    let u := offset d M j i
    have h3 : |u| ≤ minimumCost F M b ε q j :=
      (le_add_of_nonneg_right (le_max_left _ _)).trans hi.le
    have h4 : score F M b ε q j u - 1/60 ≤ minimumCost F M b ε q j :=
      (le_max_right _ _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hi.le)
    refine ⟨center F b (j+1) + u, by rw [add_sub_cancel_left]; exact h3, ?_⟩
    linarith only [h4, h2, (abs_le.mp (hj u (h3.trans h1.le))).1]
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hev
  refine eventually_atTop.mpr ⟨j₀+1, ?_⟩
  rintro (_|j) hj
  · omega
  · simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, side, dyadicConfBase, pow_succ,
      Nat.mul_comm (2^j) 2, Nat.mul_assoc] using hj₀ j (by omega)

/-- Round each coupling correction down to a prescribed finite grid. -/
theorem minimum_of_schedule {b ε q : ℝ} {e : ℕ → ℝ} (hε : 0 < ε) (hq : 0 < q)
    (hc : ColdSchedule F M b e) :
    Tendsto (minimumCost F M b ε q) atTop (𝓝 0) := by
  obtain ⟨hb, _, he, hc⟩ := hc
  let a (j : ℕ) := |e (j+1)| + 1/((j : ℝ)+1)
  have ha : Tendsto a atTop (𝓝 0) := by
    have ht : Tendsto (fun j ↦ e (j+1)) atTop (𝓝 0) := he.comp (tendsto_add_atTop_nat 1)
    simpa [a] using ht.abs.add tendsto_one_div_add_atTop_nhds_zero_nat
  apply squeeze_zero' (Eventually.of_forall (minimum_nonneg F M b ε q)) _ ha
  filter_upwards [eventual_score F M hb hε hq,
    ha.eventually (gt_mem_nhds (half_pos (slope_pos F))),
    ha.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with j hj h1 h2
  have ht : |e (j+1)| ≤ 1 :=
    (le_add_of_nonneg_right (show 0 ≤ 1/((j:ℝ)+1) by positivity)).trans h2.le
  obtain ⟨i, hi, herr, hbudget⟩ := round d M j _ ht
  let u := offset d M j i
  have hu : |u| ≤ a j := by
    have ht' := abs_add_le (u-e (j+1)) (e (j+1))
    rw [sub_add_cancel] at ht'
    exact ht'.trans (by rw [add_comm]; exact add_le_add_right herr _)
  have hA : swapDefect4D G F.wilsonPlaq (center F b (j+1) + e (j+1)) (side M j) ≤ 1/80 := by
    have h : side M j = dyadicConfBase M (j+1) := by unfold side dyadicConfBase; ring
    rw [h]
    simpa [center, faithfulTwoLoopBetaSchedule] using hc (j+1)
  have hB : |swapDefect4D G F.wilsonPlaq (center F b (j+1) + u) (side M j) -
      swapDefect4D G F.wilsonPlaq (center F b (j+1) + e (j+1)) (side M j)| ≤ 1/1000 := by
    apply (Psychrotes.swapDefect4D_lipschitz F.rep _ _ _).trans
    rw [add_sub_add_left_eq_sub]
    exact hbudget
  have hU : score F M b ε q j u ≤ 1/60 := by
    linarith only [hA, (abs_le.mp hB).2, (abs_le.mp (hj u (hu.trans h1.le))).2]
  apply (minimum_le F M b ε q j i hi).trans
  change |u| + max 0 (score F M b ε q j u - 1/60) ≤ a j
  rw [max_eq_left (sub_nonpos.mpr hU), add_zero]
  exact hu

theorem cold_iff_sparse_grid {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    (∃ (M : ℕ) (b : ℝ) (e : ℕ → ℝ), 0 < M ∧ ColdSchedule F M b e) ↔
    (∃ (M : ℕ) (_ : NeZero M) (b : ℝ), 2 * faithfulOneLoopSlope F ≤ b ∧
      Tendsto (minimumCost F M b ε q) atTop (𝓝 0)) := by
  constructor
  · rintro ⟨m, b, e, hm, h⟩
    let _ : NeZero m := ⟨hm.ne'⟩
    exact ⟨m, inferInstance, b, h.1, minimum_of_schedule F m hε hq h⟩
  · rintro ⟨m, hm, b, hb, h⟩
    obtain ⟨j, e, he⟩ := schedule_of_minimum F m hb hε hq h
    exact ⟨_, _, e, dyadicConfBase_pos (show 0 < 16*m by have := NeZero.pos m; positivity) j, he⟩

end
end Aperanton.SparseWilsonGrid4D
