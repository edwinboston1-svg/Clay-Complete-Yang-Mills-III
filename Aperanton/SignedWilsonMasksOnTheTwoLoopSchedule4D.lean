import Aperanton.TwoLoopRescaledSchedule4D
import Aperanton.FiniteHaarPriceForSignedWilsonPairs4D

/-!
# Arbitrary finite masks on the two-loop Wilson schedule

Given any bound on the number of selected steps, the retention and a single
factor 4/3 hold eventually, with no bound on the indices apart from the
power window and the degree accuracy. The threshold can depend on that
cardinality bound. The last two inequalities concern the downstream use of
the predictor and are conditional on their displayed hypotheses.
-/

namespace Aperanton.SignedWilsonMasksOnTheTwoLoopSchedule4D

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayCompleteJaffeWittenTarget4D (oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.FiniteHaarPriceForSignedWilsonPairs4D

set_option autoImplicit false
noncomputable section

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "c₁" => oneLoopBetaSlope4D SU2Group L₂
local notation "coupling" => twoLoopBetaSchedule SU2Group L₂

set_option maxHeartbeats 1000000 in
-- Expand the logarithm argument at both consecutive schedule indices.
theorem schedule_step {b : ℝ} {e : ℕ → ℝ} (hb : 2 * c₁ ≤ b) (hl : ∀ n, -c₁ ≤ e n)
    (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ n in atTop, coupling b e n ≤ coupling b e (n+1) ∧
      coupling b e (n+1) ≤ coupling b e n + 4*c₁ := by
  have hc := (oneLoopSlope_and_dyadicStep_pos SU2Group L₂).1
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs := (twoLoopBetaSchedule_pos_and_tendsto_atTop SU2Group L₂ hb hl).1
  have h₀ : ∀ᶠ n in atTop, |e n| < c₁ * Real.log 2 / 4 := by
    simpa only [Real.dist_eq, sub_zero] using
      (Metric.tendsto_nhds.mp he (c₁ * Real.log 2 / 4) (by positivity))
  obtain ⟨J,hJ⟩ := eventually_atTop.1 h₀
  refine eventually_atTop.2 ⟨J, ?_⟩
  intro n hn
  let x := b / c₁ + (n : ℝ) * Real.log 2
  have hx : 2 ≤ x := hs n
  have hy : 0 < x := by linarith
  have h₁ := Real.log_le_log hy (show x ≤ x+Real.log 2 by linarith)
  have h₂ := Real.log_le_log (by positivity : 0 < x+Real.log 2)
    (show x+Real.log 2 ≤ 2*x by linarith)
  rw [Real.log_mul (by norm_num) hy.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ hc.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hc.le
  have h₅ := mul_le_mul_of_nonneg_left hu hc.le
  have h₆ := abs_lt.mp (hJ n hn)
  have h₇ := abs_lt.mp (hJ (n+1) (by omega))
  simp only [twoLoopBetaSchedule, Nat.cast_add, Nat.cast_one]
  rw [add_mul (n : ℝ) 1 (Real.log 2), one_mul,
    ← add_assoc (b / c₁) _ (Real.log 2)]
  unfold x at h₃ h₄
  constructor <;> linarith only [h₃,h₄,h₅,h₆.1,h₆.2,h₇.1,h₇.2,hc, mul_pos hc hp]

theorem schedule_drift {b : ℝ} {e : ℕ → ℝ} (hb : 2 * c₁ ≤ b) (hl : ∀ n, -c₁ ≤ e n)
    (he : Tendsto e atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ m j i : ℕ, J ≤ j → i < m-j → ∀ o : Channel,
      1-ε ≤ drift o (coupling b e) m i ∧ drift o (coupling b e) m i ≤ 1 := by
  obtain ⟨_,hpos,ht⟩ := twoLoopBetaSchedule_pos_and_tendsto_atTop SU2Group L₂ hb hl
  obtain ⟨J,hJ⟩ := eventually_atTop.1
    ((schedule_step hb hl he).and (ht.eventually (eventually_ge_atTop (8*c₁/ε))))
  refine ⟨J, ?_⟩
  intro m j i hj hi o
  cases o with
  | stress => simp only [drift]; exact ⟨by linarith,le_rfl⟩
  | pseudo =>
    let n := m-i-1
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hJ n (by unfold n; omega)
    have h₄ := (div_le_iff₀ hε).mp h₃
    have h₅ : 1-ε/2 ≤ coupling b e n / coupling b e (n+1) := by
      rw [le_div_iff₀ (hpos _)]
      linarith only [h₂,h₄,mul_le_mul_of_nonneg_left h₁ hε.le]
    have h₆ := (div_le_one (hpos (n+1))).mpr h₁
    change 1-ε ≤ (coupling b e n / coupling b e (m-i))^2 ∧
      (coupling b e n / coupling b e (m-i))^2 ≤ 1
    rw [show m-i = n+1 by unfold n; omega]
    exact ⟨by linarith only [h₅,sq_nonneg (coupling b e n / coupling b e (n+1)-1)],
      pow_le_one₀ (div_nonneg (hpos _).le (hpos _).le) h₆⟩

theorem small_loss {u g : ℕ → ℝ} (A : Finset ℕ) {ε : ℝ} (he : 0 < ε)
    (hu : ∀ i ∈ A, 0 < u i) (hg : ∀ i ∈ A, 1 - ε ≤ g i)
    (he₁ : ε ≤ 1 / 16) (he₂ : (A.card : ℝ) * ε ≤ 1 / 16)
    (hh : ∀ i ∈ A, (1 - ε) * u i ≤ 256 * (1 + ε) * u (i + 1)) :
    (∀ i ∈ A, 1/2 ≤ ratio u g i) ∧
    (∏ i ∈ A, u i) ≤ (4/3) * ∏ i ∈ A, (256*g i*u (i+1)) := by
  have h (i : ℕ) (hi : i ∈ A) : 1-3*ε ≤ ratio u g i := by
    refine le_trans ?_ (ratio_lower he.le (hu i hi) (by linarith [hg i hi]) (hh i hi))
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg ε, mul_le_mul_of_nonneg_right (hg i hi) (by linarith : 0 ≤ 1-ε)]
  refine ⟨fun i hi ↦ le_trans (by linarith) (h i hi), ?_⟩
  have hp : 0 ≤ 1-3*ε := by linarith
  have h₀ := Finset.prod_le_prod₀ (s := A)
    (fun i hi ↦ mul_nonneg hp (hu i hi).le)
    (fun i hi ↦ (le_div_iff₀ (hu i hi)).mp (h i hi))
  rw [Finset.prod_mul_distrib, Finset.prod_const] at h₀
  have h₁ : 3/4 ≤ (1-3*ε)^A.card := by
    rw [sub_eq_add_neg]
    exact le_trans (by linarith) (one_add_mul_le_pow (by linarith) A.card)
  have h₂ : 0 ≤ ∏ i ∈ A, u i := Finset.prod_nonneg fun i hi ↦ (hu i hi).le
  linarith only [h₀, mul_le_mul_of_nonneg_right h₁ h₂]

set_option maxHeartbeats 1000000 in
-- Specialize the finite mask bounds at the dependent torus side and degree.
/-- Quantifiers in order. The selected rows need not form an interval.
The threshold can increase with B. The schedule need not be cold. -/
theorem paid_masks (o : Channel) (B : ℕ) {b : ℝ} {e : ℕ → ℝ}
    (hb : 2 * c₁ ≤ b) (hl : ∀ n, -c₁ ≤ e n) (he : Tendsto e atTop (𝓝 0)) :
    ∃ J T : ℕ, ∀ {M : ℕ} [NeZero M] (K : ℕ → ℕ) (j m w D : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M K m))) (A : Finset ℕ),
      let βs := coupling b e
      let N := twoLoopTorusSide M K m
      let u := contracts D o βs m w z
      let g := drift o βs m
      J ≤ j → 0 < w → A ⊆ Finset.range (m-j) → A.card ≤ B →
      8 * Real.exp 1 * βs m ≤ D →
      (∀ i ∈ A, T ≤ 128*(2^i*w) ∧ 16*(128*(2^i*w))^36 ≤ N ∧
        ((128*(2^i*w) : ℕ) : ℝ)^300 ≤ βs m ∧
        allowance N D (2^i*w) (βs m) ≤ 1/(16*((B:ℝ)+1))/2 * coeff o) →
      (∀ i ∈ A, 1/2 ≤ ratio u g i) ∧
      (∏ i ∈ A, u i) ≤ (4/3) * ∏ i ∈ A, (256*g i*u (i+1)) := by
  let ε := 1/(16*((B:ℝ)+1))
  have hε : 0 < ε := by unfold ε; positivity
  have h₀ : ε ≤ 1/16 := by
    unfold ε
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) B])
  obtain ⟨J,hJ⟩ := schedule_drift hb hl he hε
  obtain ⟨T,hT⟩ := finite_retained o hε (by linarith)
  refine ⟨J,T,?_⟩
  intro M _ K j m w D z A βs N u g hj hw hA hB hd hp
  have hcard : (A.card : ℝ)*ε ≤ 1/16 := by
    have hba : (A.card : ℝ) ≤ B := by exact_mod_cast hB
    unfold ε
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨l,hl'⟩ := twoLoopTorusSide_even M K m
  have hN : twoLoopTorusSide M K m = 2*l := hl'.trans (two_mul l).symm
  have h (i : ℕ) (hi : i ∈ A) :
      0 < u i ∧ (1-ε) * u i ≤ 256 * (1+ε) * u (i+1) := by
    have hj' := hp i hi
    have hl₂ : 2 ≤ l := by
      have hw₁ : 0 < (128*(2^i*w))^36 := by positivity
      have hN' : N = 2*l := hN
      omega
    unfold u contracts
    rw [pow_succ', mul_assoc 2]
    exact hT hN hl₂ (by positivity : 0 < 2^i*w) hj'.1 hj'.2.1 hj'.2.2.1 hd hj'.2.2.2 z
  exact small_loss A hε (fun i hi ↦ (h i hi).1)
    (fun i hi ↦ (hJ m j i hj (Finset.mem_range.mp (hA hi)) o).1) h₀ hcard
    (fun i hi ↦ (h i hi).2)

theorem physical_scale (ℓ : ℝ) (M j m h : ℕ) (hj : j ≤ m) :
    twoLoopSpacing ℓ M m * ((2^(m-j)*h : ℕ) : ℝ) = twoLoopSpacing ℓ M j * h := by
  have ha : dyadicConfBase M m = 2^(m-j) * dyadicConfBase M j := by
    unfold dyadicConfBase
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
  unfold twoLoopSpacing
  rw [ha, Nat.cast_mul, Nat.cast_mul]
  have hp : (0 : ℝ) < ↑(2^(m-j) : ℕ) := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_left_comm ℓ _ (h : ℝ),
    mul_div_mul_left _ _ hp.ne']

/-- Include both boundary terms when translating the cap. -/
theorem both_boundaries {u v loss gain γ : ℝ} (hu : 0 < u)
    (h : v = u - loss + gain) :
    1/2 ≤ 256*γ*v/u ↔ u ≤ 512*γ*(u-loss+gain) := by
  rw [le_div_iff₀ hu, h]
  constructor <;> intro h' <;> linarith only [h']

set_option maxHeartbeats 1000000 in
-- Compare the exact 66th powers at the spatial threshold.
/-- The spatial hypothesis and the last temporal interpolation have distinct
roles. This theorem does not assert either estimate on an untested row. -/
theorem patch_margin {u v d : ℝ} (hu : 0 < u) (_hv : 0 ≤ v)
    (ht : v ^ 66 ≤ 512 ^ 5 * u ^ 66) (hd : 4 * d ≤ v / 48) :
    u/16 < u-v/4-64*d := by
  have h₀ : v < (45/28)*u := by
    by_contra! h
    have h₁ := pow_le_pow_left₀ (by positivity) h 66
    rw [mul_pow] at h₁
    have h₂ : (512:ℝ)^5 < (45/28)^66 := by norm_num
    exact (mul_lt_mul_of_pos_right h₂ (pow_pos hu 66)).not_ge (h₁.trans ht)
  linarith only [h₀,hd]

end
end Aperanton.SignedWilsonMasksOnTheTwoLoopSchedule4D
