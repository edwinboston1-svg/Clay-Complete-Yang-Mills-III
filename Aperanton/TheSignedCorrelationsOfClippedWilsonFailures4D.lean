import Aperanton.TheCorrelatedMomentsOfWilsonWallFailures4D

/-!
# Signed changes of failure means and correlated losses on consecutive Wilson walls

The two terms are on the anchor fiber. Only the comparison mean
freezes the anchor under the global law. All ordered off-diagonal
covariances retain their signs. No decorrelation hypothesis is used.
-/

namespace Aperanton.WilsonFailureClusters4D
open Aperanton.WilsonSurvivalMoments4D
open Aperanton.WilsonSurvivorHazard4D
open Aperanton.WilsonFirstFailure4D
open Aperanton.WilsonFresh4D
open Aperanton.WilsonRingLoss4D (move_through)
open Aperanton.WilsonBandCharge4D
open Aperanton.WilsonReturnBand4D (Reads FreeShell haar_formula joined_free held_free)
open Aperanton.WilsonRingLoss4D (signal_zero)
open Aperanton.WilsonTiltRun4D
open Aperanton.WilsonFifthRun4D
open Aperanton.WilsonFifthTime4D (wave wave_sq wave_ct)
open Aperanton.WilsonCommonPredictions4D
open Aperanton.WilsonFourShell4D hiding residual loss
open Aperanton.WilsonDirectCurrent4D
open Aperanton.WilsonNextWall4D (nextAt)
open Aperanton.WilsonReturnBand4D (sub_right)
open Aperanton.WilsonPriceTransport4D (creditScale inward outward)
open Aperanton.WilsonWallCutoff4D (late_geometry)
open Aperanton.WilsonWallNeighborhood4D hiding residual
open Aperanton.WilsonFourShell4D (residual)
open Aperanton.WilsonWallDrift4D
open Aperanton.WilsonRingLoss4D (fixed_parameter signal_fixed rim rim_mem inclusion
  expectation_add expectation_scale)
open Aperanton.SignedOrderWilson4D
open Aperanton.HeldOriginWilson4D (origin shiftOn selected)
open Aperanton.WilsonInnerRecord4D (localHead edge edge_cont square_pos)
open Aperanton.WilsonLateTilt4D (start start_mem)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_triangle torusInfDist_symm)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integrable_cont)
open Filter Topology
open MeasureTheory hiding average
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.PinnedHeadTest4D
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.Peristrophe (cube4)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D (uvAnnulusRadius)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (eventually_uvAnnulusRadius)

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "G" => SU2Group
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "I₁" => Set.Icc (0 : ℝ) 1
local notation "slopeC" => oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
local notation "sched" => twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup


def excessCharge (β t w p l : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) (V : Ω) :=
  max 0 (retained β t w p l Y u T R e a k V - p * envelope β t Y u T a k / 32)

/-- Both orders, with no diagonal or absolute value. -/
def offDiag (J : Finset ℕ) (m : ℕ → ℝ) (C : ℕ → ℕ → ℝ) :=
  ∑ i ∈ J, ∑ j ∈ J.erase i, (C i j - m i * m j)

theorem sum_pairs (J : Finset ℕ) (m : ℕ → ℝ) (C : ℕ → ℕ → ℝ)
    (hd : ∀ i, C i i ≤ m i) :
    ∑ i ∈ J, ∑ j ∈ J, C i j ≤
      (∑ i ∈ J, m i)^2 + (∑ i ∈ J, m i) + offDiag J m C := by
  rw [sq,Finset.sum_mul,← Finset.sum_add_distrib,offDiag,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.mul_sum]
  have he := Finset.sum_erase_add J (fun j ↦ C i j - m i * m j) hi
  have ht := Finset.sum_sub_distrib (s := J) (f := fun j ↦ C i j) (g := fun j ↦ m i * m j)
  rw [ht] at he
  linarith only [he,hd i,sq_nonneg (m i)]

theorem alternative {k : ℕ} (hk : 258 ≤ k) (q m : ℕ → ℝ) (C : ℕ → ℕ → ℝ)
    (hq : ∀ i < k, 1 / 129 < q i) (hd : ∀ i, C i i ≤ m i)
    (hh : 3 * (∑ i ∈ Finset.range k, m i) ^ 2 <
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, C i j) :
    (k:ℝ) / 258 < ∑ i ∈ Finset.range k, (q i - m i) ∨
      ((k:ℝ) / 258)^2 < offDiag (Finset.range k) m C := by
  let J := Finset.range k
  have he : (k:ℝ) / 129 < ∑ i ∈ J, q i := by
    have h := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega : k ≠ 0))
      (f := fun _ ↦ (1:ℝ)/129) (g := q) fun i hi ↦ hq i (Finset.mem_range.mp hi)
    simpa [J,div_eq_mul_inv] using h
  rw [Finset.sum_sub_distrib]
  by_cases h : (k:ℝ) / 258 < ∑ i ∈ J, q i - ∑ i ∈ J, m i
  · exact Or.inl h
  right
  have h₀ : (k:ℝ)/258 ≤ ∑ i ∈ J, m i := by linarith only [he,not_lt.mp h]
  have h₁ : 1 ≤ (k:ℝ)/258 := by linarith only [show (258:ℝ) ≤ k by exact_mod_cast hk]
  have h₂ := pow_le_pow_left₀ (by positivity) h₀ 2
  have h₄ := mul_le_mul_of_nonneg_left (h₁.trans h₀) (zero_le_one.trans (h₁.trans h₀))
  change 3 * (∑ i ∈ J, m i)^2 < ∑ i ∈ J, ∑ j ∈ J, C i j at hh
  change _ < offDiag J m C
  linarith only [h₂,h₄,hh,sum_pairs J m C hd]

set_option maxHeartbeats 1500000 in
-- Compare the same frozen loss in the two normalized laws.
/-- This support estimate uses only the wall at the selected occurrence.
The exponential bound need not be uniform in the cutoff. -/
theorem positive_loss (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (ρ : ℕ → ℕ) (i : ℕ) (V : Ω)
    (hf : FreeShell Y u (WilsonFresh4D.sampled T a k ρ i))
    (hd : ∀ l ∈ WilsonFresh4D.sampled T a k ρ i, l ∉ T a)
    (hx : envelope β t Y u T a k < 32 * wallSignal β t Y u (T a) V ^ 2) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k ρ
    let q := 1 - frozenMean β t Y u T a k ρ i V
    let m := average β t Y v (failAt f i)
    1 / 129 < q ∧ q ≤ Real.exp (price β (WilsonFresh4D.sampled T a k ρ i)) * m ∧ 0 < m := by
  intro v f q m
  let D := WilsonFresh4D.sampled T a k ρ i
  let E := wallEnergy β t Y u D
  let x := wallSignal β t Y u (T a) V
  let g := fun W ↦ accept x (wallSignal β t Y u D W)
  have cg : Continuous g := accept_ct continuous_const (wallSignal_cont β t hc u _)
  have hE : E < 32 * x^2 :=
    (energy_envelope β t hc u T a (min_le_left k (ρ i))).trans_lt hx
  have hn : 0 ≤ E := wall_nonneg β t hc u D
  have h₀ := mean_comparison β t hc u (Finset.Subset.refl (T a)) D V
  dsimp only at h₀
  rw [frozen β t Y u (Finset.Subset.refl (T a)),sub_add_sub_cancel] at h₀
  change x^2 ≤ (x^2 + 4*E) * q at h₀
  have hq : 1 / 129 < q := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ x^2+4*E by positivity)
    linarith only [h₀,hE]
  have hv : FreeShell Y v D := by
    refine ⟨?_,hf.2⟩
    intro l hl
    simp [v,fasten,hd l hl,hf.1 l hl]
  have hg : Reads D (fun W ↦ 1 - g W) := fun W Z h ↦
    congrArg (fun z ↦ 1 - accept x z) (WilsonBandFloor4D.free_read β t Y u D W Z h)
  let d := fun W ↦ 1 - g W
  have cd : Continuous d := continuous_const.sub cg
  have nd (W) : 0 ≤ d W := sub_nonneg.mpr (accept_bounds _ _).2
  have h₁ : average β t Y u d ≤ (WilsonReturnBand4D.ratio β D)^2 * average β t Y v d :=
    WilsonBandFloor4D.shell_transfer β t hc (B := D) hf hv cd nd hg
  have he : average β t Y v d = average β t Y v (failAt f i) := by
    have h : shiftOn v Y Y 0 := fun _ ↦ (add_zero _).symm
    apply h.test β t
    intro W
    change 1 - accept x (wallSignal β t Y u D (fill v W)) =
      1 - accept (wallSignal β t Y u (T a) (fill v W)) (wallSignal β t Y u D (fill v W))
    rw [show wallSignal β t Y u (T a) (fill v W) = x from
      signal_fixed β t Y u (Finset.Subset.refl (T a)) u V W]
  have hq' : average β t Y u d = q := by
    unfold d
    rw [avg_sub β t hc u (f := fun _ ↦ 1) continuous_const cg,
      mean_on_fiber β t hc u (fun _ ↦ 1) 1 (fun _ ↦ rfl)]
    rfl
  have ha : q ≤ Real.exp (price β D) * m := by
    rw [← hq',exp_price]
    exact h₁.trans_eq (congrArg ((WilsonReturnBand4D.ratio β D)^2 * ·) he)
  have hb : 0 < Real.exp (price β D) * m :=
    ((by norm_num : (0:ℝ) < 1/129).trans hq).trans_le ha
  exact ⟨hq,ha,pos_of_mul_pos_right hb (Real.exp_pos _).le⟩

set_option maxHeartbeats 2000000 in
-- Keep each earlier or terminal occurrence on the same anchor fiber.
/-- Either many marginal losses disappear on conditioning, or the
signed sum of off-diagonal covariances is quadratic in block length. -/
theorem signed_pairs (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) (hk : 258 ≤ k)
    (hd : separate Y u (T a) (WilsonFresh4D.sampled T a k Nat.succ) k)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) (ht : t ∈ I₁)
    (V : Ω) (h : 0 < excessCharge β t w p l Y u T R e a k V) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k Nat.succ
    let q := fun i ↦ 1 - frozenMean β t Y u T a k Nat.succ i V
    let m := fun i ↦ average β t Y v (failAt f i)
    let C := fun i j ↦ pairing β t Y v (failAt f i) (failAt f j)
    let J := Finset.range k
    (∀ i < k, 1 / 129 < q i ∧ 0 < m i) ∧
    3 * (∑ i ∈ J, m i)^2 < ∑ i ∈ J, ∑ j ∈ J, C i j ∧
    ((k:ℝ) / 258 < ∑ i ∈ J, (q i - m i) ∨ ((k:ℝ) / 258)^2 < offDiag J m C) := by
  intro v f q m C J
  let x := wallSignal β t Y u (T a) V
  let E := envelope β t Y u T a k
  have hn : 0 ≤ E := (wall_nonneg β t hc u _).trans
    (energy_envelope β t hc u T a (Nat.zero_le k))
  have h₀ : p * E / 32 < retained β t w p l Y u T R e a k V :=
    sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))
  have hr := (div_nonneg (mul_nonneg hp.1 hn) (by norm_num : (0:ℝ) ≤ 32)).trans_lt h₀
  have hh := ratio_charge β t hc u T R e a k hw hw' hp hl ht V Nat.succ J
  obtain ⟨_,hD,_,_,hZ,hr'⟩ := hh
  let b := max 0 (x^2-2)
  let c := average β t Y v (mass f J) ^ 2 / average β t Y v (fun W ↦ mass f J W ^ 2)
  have hX : E < 32 * x^2 := by
    have hc' : 0 ≤ c := by
      have cg := mass_ct (trial_ct β t hc u T a k Nat.succ) J
      have h' := ordered_mean β t hc v (f := fun _ ↦ 0) continuous_const (cg.pow 2)
        (fun _ ↦ sq_nonneg _)
      rw [mean_on_fiber β t hc v _ 0 (fun _ ↦ rfl)] at h'
      exact div_nonneg (sq_nonneg _) h'
    have hb : b ≤ x^2 := max_le (sq_nonneg _) (sub_le_self _ (by norm_num))
    have hb' : 0 ≤ b := le_max_left _ _
    have h₁ := (lt_max_iff.mp h₀).resolve_left (not_lt.mpr
      (div_nonneg (mul_nonneg hp.1 hn) (by norm_num)))
    change average β t Y v (low β t w p l Y u T R e a k) ≤ p*b*(1-c) at hZ
    have h₂ := h₁.trans_le ((sub_le_self _ (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4/5) hp.1) hD)).trans hZ)
    apply lt_of_mul_lt_mul_left _ hp.1
    linarith only [h₂,mul_nonneg (mul_nonneg hp.1 hb') hc',mul_le_mul_of_nonneg_left hb hp.1]
  have hq (i) (hi : i < k) : 1 / 129 < q i ∧ 0 < m i := by
    have h' := positive_loss β t hc u T a k Nat.succ i V (hd.1 i hi) (hd.2.1 i hi) hX
    exact ⟨h'.1,h'.2.2⟩
  have hm : 0 < ∑ i ∈ J, m i :=
    Finset.sum_pos (fun i hi ↦ (hq i (Finset.mem_range.mp hi)).2)
      (Finset.nonempty_range_iff.mpr (by omega : k ≠ 0))
  have hf : ∀ i W, f i W ∈ I₁ := fun _ _ ↦ accept_bounds _ _
  obtain ⟨hm',hs',hd'⟩ := moments β t hc v (trial_ct β t hc u T a k Nat.succ) hf J
  have hs := (hr' hr).2 (hm.trans_eq hm'.symm)
  rw [hm',hs'] at hs
  exact ⟨hq,hs,alternative hk q m C (fun i hi ↦ (hq i hi).1)
    (fun i ↦ (hd' i i).2.trans (min_le_left _ _)) hs⟩

def excessSlice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (S : Set ℝ) (w p L₀ : ℝ) (R e a k : ℕ) :=
  ∫ t in (0 : ℝ)..w, S.indicator (fun s ↦ average β s Y u (excessCharge β s w p L₀ Y u T R e a k)) t

theorem slice_excess (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {S : Set ℝ} (hs : MeasurableSet S)
    (R e a k : ℕ)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) :
    let Q := retainedSlice β Y u T S w p l R e a k
    let P := excessSlice β Y u T S w p l R e a k
    0 ≤ P ∧ P ≤ Q ∧ 32 * (Q-P) ≤
      p * (2 * commonSlice β Y u T S w a k + tariffSlice β Y u T S w a k) := by
  let U := fun t ↦ low β t w p l Y u T R e a k
  let Z := fun t ↦ retained β t w p l Y u T R e a k
  let test := fun (g : ℝ → Ω → ℝ) ↦ S.indicator (fun s ↦ average β s Y u (g s))
  let W := S.indicator (fun t ↦ tariffAt β t Y u T a k)
  let P := fun t ↦ excessCharge β t w p l Y u T R e a k
  let D := S.indicator (fun t ↦ commonAt β t Y u T a k)
  have ca : regular U := low_regular β w p l hc u T R e a k
  have cb := regular_read β hc u (T a) ca
  have cd := regular_read β hc u (T a) (debit_ct β hc u T a k)
  unfold regular at cb cd
  have cc : Continuous (fun z : I₁ × Ω ↦ Z z.1 z.2) :=
    continuous_const.max (cb.sub (continuous_const.mul cd))
  have cp : Continuous (fun z : I₁ × Ω ↦ P z.1 z.2) :=
    continuous_const.max (cc.sub ((continuous_const.mul
      ((envelope_ct β hc u T a k).comp continuous_fst)).div_const _))
  have it (g : ℝ → Ω → ℝ) (cg : Continuous (fun z : I₁ × Ω ↦ g z.1 z.2)) :
      IntervalIntegrable (test g) volume 0 w := by
    apply restrict_time le_rfl hw.le hw'
    apply masked hs
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    rw [continuousOn_iff_continuous_domRestrict]
    exact fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
      (f := fun t V ↦ g t V) cg
  have hwc : IntervalIntegrable W volume 0 w :=
    restrict_time le_rfl hw.le hw' (masked hs (tariff_time β hc u T a k))
  have hd : IntervalIntegrable D volume 0 w :=
    restrict_time le_rfl hw.le hw' (masked hs (common_time β hc u T a k))
  have hh (t : ℝ) (ht : t ∈ Set.Icc 0 w) :
      0 ≤ test P t ∧ test P t ≤ test Z t ∧
      32 * (test Z t - test P t) ≤ p * (2 * D t + W t) := by
    by_cases h : t ∈ S
    · simp only [test,D,W,Set.indicator_of_mem h]
      let s : I₁ := ⟨t,ht.1,ht.2.trans hw'⟩
      have ce : Continuous (fun V : Ω ↦ (s,V)) := continuous_const.prodMk continuous_id'
      have cP := cp.comp ce
      have cZ := cc.comp ce
      change Continuous (P t) at cP
      change Continuous (Z t) at cZ
      let C := p * envelope β t Y u T a k
      have hn : 0 ≤ C := mul_nonneg hp.1 ((wall_nonneg β t hc u _).trans
        (energy_envelope β t hc u T a (Nat.zero_le k)))
      have h₁ := ordered_mean β t hc u (f := fun _ ↦ 0) continuous_const cP
        (fun V ↦ le_max_left _ _)
      rw [mean_on_fiber β t hc u (fun _ ↦ 0) 0 (fun _ ↦ rfl)] at h₁
      have h₂ := ordered_mean β t hc u cP cZ (fun V ↦ max_le (le_max_left _ _)
        (sub_le_self _ (div_nonneg hn (by norm_num))))
      have h₃ := ordered_mean β t hc u (f := fun V ↦ Z t V - P t V) (g := fun _ ↦ C/32)
        (cZ.sub cP) continuous_const (fun V ↦ sub_le_comm.mpr (le_max_right _ _))
      rw [avg_sub β t hc u cZ cP,
        mean_on_fiber β t hc u (fun _ ↦ C/32) (C/32) (fun _ ↦ rfl)] at h₃
      refine ⟨h₁,h₂,?_⟩
      rw [mul_comm]
      exact (le_div_iff₀ (by norm_num : (0:ℝ) < 32)).mp h₃
    simp [test,D,W,Set.indicator_of_notMem h]
  change 0 ≤ (∫ t in (0:ℝ)..w, test P t) ∧
    (∫ t in (0:ℝ)..w, test P t) ≤ (∫ t in (0:ℝ)..w, test Z t) ∧
    32 * ((∫ t in (0:ℝ)..w, test Z t) - (∫ t in (0:ℝ)..w, test P t)) ≤
      p * (2 * (∫ t in (0:ℝ)..w, D t) + (∫ t in (0:ℝ)..w, W t))
  refine ⟨intervalIntegral.integral_nonneg hw.le (fun t h ↦ (hh t h).1),
    intervalIntegral.integral_mono_on hw.le (it P cp) (it Z cc) (fun t h ↦ (hh t h).2.1),?_⟩
  rw [← intervalIntegral.integral_sub (it Z cc) (it P cp),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hd.const_mul 2) hwc,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hw.le (((it Z cc).sub (it P cp)).const_mul _)
    (((hd.const_mul _).add hwc).const_mul _) (fun t h ↦ (hh t h).2.2)

def excessTotal (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (z : ℝ) :=
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  ∑ i ∈ Finset.range 5, blocks (fun j ↦ excessSlice β Y u T S
    (if i = 4 then cutoff β q R else 1) (q^i) (floorAt z j) R (4 * D + J) (i*D+j*k) k) (rounds R)

theorem five_excess (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {q z : ℝ} (hq : q ∈ I₁)
    (R D J : ℕ) (ha : 0 < cutoff β q R) (ha' : cutoff β q R ≤ 1) :
    let F := retainedTotal β q R Y u T D J z
    let Z := excessTotal β q R Y u T D J z
    0 ≤ Z ∧ Z ≤ F ∧ 32 * (F-Z) ≤
      2 * kept β q R Y u T D J + paid β q R Y u T D J := by
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  let w := fun i : ℕ ↦ if i = 4 then cutoff β q R else 1
  let F := fun i j ↦ retainedSlice β Y u T S (w i) (q^i) (floorAt z j) R (4*D+J) (i*D+j*k) k
  let Z := fun i j ↦ excessSlice β Y u T S (w i) (q^i) (floorAt z j) R (4*D+J) (i*D+j*k) k
  let C := fun i j ↦ commonSlice β Y u T S (w i) (i*D+j*k) k
  let E := fun i j ↦ tariffSlice β Y u T S (w i) (i*D+j*k) k
  have hs := persistent_measurable β hc u T (4*D) J R
  have hh (i j : ℕ) :
      0 ≤ Z i j ∧ Z i j ≤ F i j ∧ 32 * (F i j - Z i j) ≤ q^i * (2 * C i j + E i j) := by
    have hw : 0 < w i ∧ w i ≤ 1 := by
      unfold w
      split
      · exact ⟨ha,ha'⟩
      exact ⟨zero_lt_one,le_rfl⟩
    exact slice_excess β hc u T hs R (4*D+J) (i*D+j*k) k
      hw.1 hw.2 ⟨pow_nonneg hq.1 i,pow_le_one₀ hq.1 hq.2⟩
      (l := floorAt z j)
  have hn (j : ℕ) : 0 ≤ ratio^j / 113 := by unfold ratio; positivity
  change 0 ≤ (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R)) ∧
    (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R)) ≤
      (∑ i ∈ Finset.range 5, blocks (F i) (rounds R)) ∧
    32 * ((∑ i ∈ Finset.range 5, blocks (F i) (rounds R)) -
      (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R))) ≤
      2 * (∑ i ∈ Finset.range 5, q^i * blocks (C i) (rounds R)) +
        ∑ i ∈ Finset.range 5, q^i * blocks (E i) (rounds R)
  refine ⟨Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (hn _) (hh i j).1,Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hh i j).2.1 (hn j),?_⟩
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  unfold blocks
  rw [← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hh' := mul_le_mul_of_nonneg_left (hh i j).2.2 (hn j)
  linarith only [hh']

theorem absorb {Q L₀ G₀ A U B H F Z n ε : ℝ}
    (hn : 0 ≤ n) (he : 0 ≤ ε) (hu : 0 ≤ U) (hz : 0 ≤ Z)
    (hg : G₀ ≤ H + 20 * ε * n) (hh : H - F ≤ 1920 * n) (hd : F - L₀ ≤ ε * n)
    (ha : U + A ≤ L₀ + (1920 + 23 * ε) * n)
    (hl : L₀ ≤ 5 * Q + 4 * (1920 + 23 * ε) * n)
    (hs : 32 * (Q - Z) ≤ 2 * G₀ + A)
    (hr : U + A / 5 ≤ Q + (1920 + 23 * ε) * n)
    (hb : B + A / 5 ≤ Q + (1920 + 27 * ε) * n) :
    17 * Q ≤ 32 * Z + 15 * (1920 + 23 * ε) * n ∧
    L₀ ≤ 10 * Z + 9 * (1920 + 23 * ε) * n ∧
    U + A / 5 ≤ 2 * Z + 2 * (1920 + 23 * ε) * n ∧ B + A / 5 ≤ 2 * Z + (3840 + 50 * ε) * n := by
  have h₁ : 17*Q ≤ 32*Z + 15*(1920 + 23*ε)*n := by
    linarith only [hu,hg,hh,hd,ha,hl,hs,mul_nonneg he hn]
  have h₂ : Q ≤ 2*Z + (1920 + 23*ε)*n := by linarith only [h₁,hz,hn,mul_nonneg he hn]
  exact ⟨h₁,by linarith only [hl,h₂],by linarith only [hr,h₂],by linarith only [hb,h₂]⟩

set_option maxHeartbeats 4800000 in
-- Apply the original bounded physical schedule, then restrict the charged anchors.
/-- The last two excess integrals remain unpaid. Every positive contribution
in either integral satisfies the signed alternative on the consecutive
future walls, including the terminal occurrence. -/
theorem physical_pairs {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * slopeC ≤ b₀) (hd : ∀ m, -slopeC ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (N : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := sched b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let J := R / 32 - 4 * D
    0 < cutoff β q R ∧ cutoff β q R ≤ ε * (start β)^3 ∧ 32 ≤ J ∧ max N 258 ≤ span R J ∧
    ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    let Y := source β R c b σ x
    let T := fun i ↦ joined x R (i*D)
    let B := allEnds β q Y blank T
    let U := residual β q R Y blank (joined x R) D J
    let G₁ := kept β q R Y blank (joined x R) D J
    let A₁ := paid β q R Y blank (joined x R) D J
    (∀ d ≤ R / 32, ∀ a w : ℝ, cutoff β q R ≤ a → a ≤ w → w ≤ 1 →
      q^4 * jointAbs β a w R d c b σ x ≤ ε * n) ∧
    (∀ T : Finset (Link4D (cube4 M₂)), q^4 * forwardPart β Y blank T ≤ ε * n) ∧
    (∀ r d, r ≤ d → d ≤ R / 32 → ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 →
      let F := fun i ↦ windowEnergy β a w Y blank (joined x R i)
      jointAbs β a w R d c b σ x - F d ∈ Set.Icc (0:ℝ) (jointAbs β a w R r c b σ x - F r)) ∧
    0 ≤ A₁ ∧ U + A₁ ≤ G₁ + ε * n ∧
    outstanding β q R Y blank T - U ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    U ≤ 2 * B ∧ B ≤ U + 2 * ε * n ∧
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let Ls := fun j ↦ nearPair (x j) R D
    let W := ∑ j, residual β q R (Z j) (u j) (rim (x j) R) D J
    let B' := ∑ j, allEnds β q (Z j) (u j) (Ls j)
    let C := ∑ j, cleanPrice β q (mixed β Y (u j) (v j)) (u j) 5 (E j)
    let G₂ := ∑ j, kept β q R (Z j) (u j) (rim (x j) R) D J
    let A₂ := ∑ j, paid β q R (Z j) (u j) (rim (x j) R) D J
    let X := fun j ↦ mixed β Y (u j) (v j)
    let H := high β q R Y blank (joined x R) D J (ε * n) +
      ∑ j, high β q R (X j) (u j) (rim (x j) R) D J ε
    let F := deficits β q R Y blank (joined x R) D J (ε * n) +
      ∑ j, deficits β q R (X j) (u j) (rim (x j) R) D J ε
    let L₁ := lowTotal β q R Y blank (joined x R) D J (ε*n)
    let L₂ := ∑ j, lowTotal β q R (X j) (u j) (rim (x j) R) D J ε
    (∀ j, ∀ d ≤ R / 32, ∀ a w : ℝ, cutoff β q R ≤ a → a ≤ w → w ≤ 1 →
      q^4 * mixedAbs β a w R d c (b j) (σ j) (x j) (u j) (v j) ≤ ε) ∧
    (∀ j, ∀ T : Finset (Link4D (cube4 M₂)), q^4 * forwardPart β (Z j) (u j) T ≤ ε) ∧
    (∀ j, ∀ r d, r ≤ d → d ≤ R / 32 → ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 →
      let F := fun i ↦ windowEnergy β a w (Z j) (u j) (rim (x j) R i)
      let A := fun i ↦ mixedAbs β a w R i c (b j) (σ j) (x j) (u j) (v j)
      A d - F d ∈ Set.Icc (0:ℝ) (A r - F r)) ∧
    (∀ j, ∀ d ≤ R / 32, ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 → (w-a) * (R:ℝ)^2 ≤ 1 →
      let A := mixedAbs β a w R d c (b j) (σ j) (x j) (u j) (v j)
      let I := windowEnergy β a w (Z j) (u j) (rim (x j) R d)
      q^4 * |heldEdge β a w R d c (b j) (σ j) (x j) (u j) (v j)| ≤ ε ∧
      q^4 * (A - I) ∈ Set.Icc (0:ℝ) (2*ε)) ∧
    0 ≤ A₂ ∧ W + A₂ ≤ G₂ + ε * n ∧
    U + W + (A₁ + A₂) ≤ G₁ + G₂ + 2 * ε * n ∧
    H - F ∈ Set.Icc (0 : ℝ) (1920 * n) ∧
    U + W + (A₁ + A₂) ≤ F + (1920 + 22 * ε) * n ∧
    B + B' + (A₁ + A₂) ≤ F + (1920 + 26 * ε) * n ∧
    ordinaryBand β Y blank (joined x R) (4*D+J) ∧
    (∀ j, ordinaryBand β (X j) (u j) (rim (x j) R) (4*D+J)) ∧
    0 ≤ L₁ ∧ 0 ≤ L₂ ∧ F - (L₁ + L₂) ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    U + W + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 23 * ε) * n ∧
    B + B' + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 27 * ε) * n ∧
    (∑ j, outstanding β q R (Z j) (u j) (Ls j)) - W ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    W ≤ 2 * B' ∧ B' ≤ W + 2 * ε * n ∧
    W ≤ 3/2 * C + ε * n ∧ C ≤ 3/2 * W + 5/2 * ε * n ∧
    let Q₁ := retainedTotal β q R Y blank (joined x R) D J (ε*n)
    let Q₂ := ∑ j, retainedTotal β q R (X j) (u j) (rim (x j) R) D J ε
    0 ≤ Q₁ ∧ Q₁ ≤ L₁ ∧ 5 * (L₁-Q₁) ≤ 4*A₁ ∧
    0 ≤ Q₂ ∧ Q₂ ≤ L₂ ∧ 5 * (L₂-Q₂) ≤ 4*A₂ ∧
    L₁ + L₂ ≤ 5 * (Q₁ + Q₂) + 4 * (1920 + 23 * ε) * n ∧
    U + W + (A₁ + A₂)/5 ≤ Q₁ + Q₂ + (1920 + 23 * ε) * n ∧
    B + B' + (A₁ + A₂)/5 ≤ Q₁ + Q₂ + (1920 + 27 * ε) * n ∧
    let Z₁ := excessTotal β q R Y blank (joined x R) D J (ε*n)
    let Z₂ := ∑ j, excessTotal β q R (X j) (u j) (rim (x j) R) D J ε
    0 ≤ Z₁ ∧ Z₁ ≤ Q₁ ∧ 32 * (Q₁-Z₁) ≤ 2*G₁ + A₁ ∧
    0 ≤ Z₂ ∧ Z₂ ≤ Q₂ ∧ 32 * (Q₂-Z₂) ≤ 2*G₂ + A₂ ∧
    17*(Q₁+Q₂) ≤ 32*(Z₁+Z₂) + 15*(1920 + 23*ε)*n ∧
    L₁+L₂ ≤ 10*(Z₁+Z₂) + 9*(1920 + 23*ε)*n ∧
    U+W+(A₁+A₂)/5 ≤ 2*(Z₁+Z₂) + 2*(1920 + 23*ε)*n ∧
    B+B'+(A₁+A₂)/5 ≤ 2*(Z₁+Z₂) + (3840 + 50*ε)*n := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_hazards (M₁ := M₁) hℓ hδ hb hd ha hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c N ε hε
  filter_upwards [h c (max N 258) ε hε, h c (max N 258) 1 zero_lt_one,
    physical_price (M₁ := M₁) hℓ hδ hb hd hP zero_lt_one,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK] with m hm h₁ hp hx
  intro R β M₂ q J
  have hJ : 32 ≤ J := hm.2.2.1
  have hR : 128 ≤ R := by unfold J at hJ; omega
  have hβ : 0 ≤ β := ((twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.1 m).le
  have hcut : cutoff β q R ≤ 1 := h₁.2.1.trans (by
    rw [one_mul]
    exact pow_le_one₀ (start_mem hβ).1.le (start_mem hβ).2)
  have hqR : q * R ≤ 1 := hp _ (by positivity) le_rfl
  have hq : q ∈ I₁ := by
    have hq₀ : 0 ≤ q := by unfold q; positivity
    exact ⟨hq₀, (le_mul_of_one_le_right hq₀
      (by exact_mod_cast (show 1 ≤ R by omega) : 1 ≤ (R:ℝ))).trans hqR⟩
  refine ⟨hm.1,hm.2.1,hJ,(le_max_left _ _).trans hm.2.2.2.1,?_⟩
  intro n b σ x sep Y T B U G₁ A₁
  obtain ⟨ha₁,hf₁,he₁,hn₁,hg₁,ho₁,hb₁,hb₁',hh⟩ := hm.2.2.2.2 n b σ x sep
  refine ⟨ha₁,hf₁,he₁,hn₁,hg₁,ho₁,hb₁,hb₁',?_⟩
  intro u v hu hv E hE Z Ls W B' C G₂ A₂ X H F L₁ L₂
  obtain ⟨ha₂,hf₂,he₂,hs₂,hn₂,hg₂,hg,hprice,hf,hb',ho,ho',hL,hL',hdiff,hU,hB,
    ho₂,hb₂,hb₂',hc,hc',hq₁,hq₁',h₁',hq₂,hq₂',h₂',hl,hr,hb₁₀⟩ := hh u v hu hv E hE
  refine ⟨ha₂,hf₂,he₂,hs₂,hn₂,hg₂,hg,hprice,hf,hb',ho,ho',hL,hL',hdiff,hU,hB,
    ho₂,hb₂,hb₂',hc,hc',?_⟩
  intro Q₁ Q₂
  refine ⟨hq₁,hq₁',h₁',hq₂,hq₂',h₂',hl,hr,hb₁₀,?_⟩
  intro Z₁ Z₂
  have hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
    fun i j h' ↦ hx.2.2.2 _ _ (sep i j h')
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have h₀ : 0 ≤ U := base_nonneg β hy blank (joined x R) hq.1 R D J hm.1
  have h₀' : 0 ≤ W := Finset.sum_nonneg fun j _ ↦
    base_nonneg β (mixed_cont _ (source_cont _ _ _ _ _ _) _ _)
      (u j) (rim (x j) R) hq.1 R D J hm.1
  have hz : 0 ≤ Z₁ ∧ Z₁ ≤ Q₁ ∧ 32*(Q₁-Z₁) ≤ 2*G₁ + A₁ :=
    five_excess β hy blank (joined x R) hq (z := ε*n) R D J hm.1 hcut
  have ht (j : Fin n) :
      let Q := retainedTotal β q R (X j) (u j) (rim (x j) R) D J ε
      let P₀ := excessTotal β q R (X j) (u j) (rim (x j) R) D J ε
      0 ≤ P₀ ∧ P₀ ≤ Q ∧ 32 * (Q-P₀) ≤ 2 * kept β q R (Z j) (u j) (rim (x j) R) D J +
        paid β q R (Z j) (u j) (rim (x j) R) D J := by
    have h := five_excess β (mixed_cont β hy (u j) (v j)) (u j) (rim (x j) R)
      hq (z := ε) R D J hm.1 hcut
    have s := selected_budget β q hR c b σ x hs j (hu j) (v j) D J
    exact ⟨h.1,h.2.1,h.2.2.trans_eq (congrArg₂ (· + ·)
      (congrArg ((2:ℝ) * ·) s.2.2.1) s.2.2.2.1)⟩
  have hz₂ : 32 * (Q₂-Z₂) ≤ 2*G₂ + A₂ := by
    unfold Q₂ Z₂ G₂ A₂
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ (ht j).2.2
  have hn : 0 ≤ Z₂ := Finset.sum_nonneg fun j _ ↦ (ht j).1
  refine ⟨hz.1,hz.2.1,hz.2.2,hn,Finset.sum_le_sum fun j _ ↦ (ht j).2.1,hz₂,?_⟩
  have hg₁' := kept_high β q hm.1 hcut hy blank (joined x R) D J
    (mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n))
  have hg₂' : G₂ ≤ (∑ j, high β q R (X j) (u j) (rim (x j) R) D J ε) + 10*ε*n := by
    have h (j : Fin n) : kept β q R (Z j) (u j) (rim (x j) R) D J ≤
        high β q R (X j) (u j) (rim (x j) R) D J ε + 10*ε :=
      (selected_budget β q hR c b σ x hs j (hu j) (v j) D J).2.2.1.symm.trans_le
        (kept_high β q hm.1 hcut (mixed_cont β hy _ _) _ _ D J hε.le)
    have h' := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h j
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_comm (n:ℝ)] at h'
    exact h'
  refine absorb (G₀ := G₁+G₂) (H := H) (F := F) (L₀ := L₁+L₂) (Nat.cast_nonneg n) hε.le
    (add_nonneg h₀ h₀') (add_nonneg hz.1 hn) ?_ hprice.2 hdiff.2 hU hl ?_ hr hb₁₀
  · unfold H
    linarith only [hg₁',hg₂']
  linarith only [hz.2.2,hz₂]

end
end Aperanton.WilsonFailureClusters4D
