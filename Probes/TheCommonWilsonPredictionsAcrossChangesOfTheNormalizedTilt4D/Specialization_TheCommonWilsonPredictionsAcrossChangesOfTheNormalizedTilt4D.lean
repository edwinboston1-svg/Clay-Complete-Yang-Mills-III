import Aperanton.TheCommonWilsonPredictionsAcrossChangesOfTheNormalizedTilt4D

open Aperanton.WilsonTiltRun4D
open Aperanton.WilsonFifthRun4D
open Aperanton.WilsonFifthTime4D (wave wave_sq wave_ct)
open Aperanton.WilsonCommonPredictions4D
open Aperanton.WilsonFourShell4D hiding residual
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

local notation "π₀" => linkHaar4D G (cube4 M)


-- The selection theorem is applied before either choice of mask.
example (β q : ℝ) {R D k : ℕ} (hr : 128 ≤ R) (hm : R / 2 < M)
    (hr' : 64 * (4 * D) ≤ R) (hk : 0 < k) (hl : 128 * k ≤ R) (c : Bool → ℝ)
    (hs : scalePrice β R c ≤ (R : ℝ) ^ 5 * creditScale c)
    {ε : ℝ} (hp : 28672 * k * creditScale c * (q * R) ^ 4 ≤ ε)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (u v : Fin n → L → Option G)
    (hu : ∀ j, throughRadius (x j) (4 * R / 5) (u j))
    (hv : ∀ j, throughRadius (x j) (4 * R / 5) (v j))
    (hw : cutoff β q R ∈ I₁) :
    let Y := source β R c b σ x
    let Z := fun j ↦ mixed β Y (u j) (v j)
    let J := R / 32 - 4*D
    let S := persistent β Y blank (joined x R) (4*D) J R
    let F := fun j ↦ persistent β (Z j) (u j) (rim (x j) R) (4*D) J R
    ∃ d, 4 * D ≤ d ∧ d + k ≤ R / 32 ∧
      q^4 * tariffSlice β Y blank (joined x R) S (cutoff β q R) d k +
        (∑ j, q^4 * tariffSlice β (Z j) (u j) (rim (x j) R) (F j) (cutoff β q R) d k) ≤ ε*n := by
  intro Y Z J S F
  obtain ⟨d, A, B, h₁, h₂, ht, hj, hm'⟩ :=
    both_clocks β q hr hm hr' hk hl c hs hp b σ x sep u v hu hv
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hz (j) : Continuous (Z j) := mixed_cont β hy _ _
  exact ⟨d, h₁, h₂, le_trans (add_le_add (initial β q hy hj hw J).1.2
    (Finset.sum_le_sum fun j _ ↦ (initial β q (hz j) (hm' j).2 hw J).1.2)) ht⟩

-- A simultaneous denominator and the denominator of a held origin.
example (β t : ℝ) (R : ℕ) (c : Bool → ℝ) {n : ℕ}
    (b σ : Fin n → Bool) (x : Fin n → Λ) (j : Fin n) (u v : L → Option G)
    (T : Finset L) (V : Ω) :
    let Y := source β R c b σ x
    let Z := origin β R c (b j) (σ j) (x j) u v
    0 < parent β blank (PinnedHeadTest4D.tilt Y t) ∧
    0 < parent β (fasten T blank V) (PinnedHeadTest4D.tilt Y t) ∧
    0 < parent β u (PinnedHeadTest4D.tilt Z t) ∧
    0 < parent β (fasten T u V) (PinnedHeadTest4D.tilt Z t) := by
  intro Y Z
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hz : Continuous Z := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  exact ⟨denominator_pos β t hy _, denominator_pos β t hy _,
    denominator_pos β t hz _, denominator_pos β t hz _⟩


-- If there is a single intermediate wall whose signed curvature never
-- exceeds the stated threshold, pay the entire high charge on that field.
example (β t : ℝ) {R e a k : ℕ} (hr : 128 ≤ R) (hk : a + k ≤ e) (he : e = R / 32)
    (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    {w p L₀ : ℝ} (hw : 0 < w) (hp : 0 < p) (hl : 0 ≤ L₀) {E : Set Ω} (hE : MeasurableSet E) :
    let Y := source β R c b σ x
    let T := joined x R
    let h := lag w p
    let F := pathAt β t Y blank T a
    (∀ V ∈ E, ∃ i ≤ k, ∀ d : ℝ, (d = 1 ∨ d = -1) →
      ∀ z ∈ Set.Ioo 0 h, 2*h*(remaining β (t+d*z) Y blank -
        remaining β (t+d*z) Y (fasten (T (a+i)) blank V)) ≤ |F V i|) →
    average β t Y blank (E.indicator (fun V ↦ tall w p L₀ (F V) k)) ≤ 192 / w := by
  intro Y T h F h₀
  have hc : Continuous Y := source_cont _ _ _ _ _ _
  have h₁ : History β Y blank T e := he.symm ▸ joint_history β hr c b σ x sep
  have ch (i : ℕ) : Continuous (fun V ↦ F V i) := wallSignal_cont β t hc _ _
  obtain ⟨hn,ha⟩ := allowance_bounds β t p hw hc h₁
  refine le_trans (masked_mean β t hc blank
    (continuous_const.max ((continuous_const.mul
      (common_ct (F := fun i V ↦ F V i) ch k)).sub continuous_const))
    (allowance_ct β w p hc blank T e continuous_const continuous_id') hE ?_) ha
  intro V
  by_cases hv : V ∈ E
  · rw [Set.indicator_of_mem hv]
    by_contra! hh
    obtain ⟨d,hd,hs⟩ := unpaid_support β t hc blank T hk hw hp hl
      (V := V) (lt_max_of_lt_right (sub_pos.mpr hh))
    obtain ⟨i,hi,hy⟩ := h₀ V hv
    obtain ⟨_,hpos,_,r,hr',_,z,hz,hz'⟩ := hs i hi
    have ha' := hy d hd z ⟨hz.1,hz.2.trans hr'.2⟩
    have eq : |F V i| = d * F V i := by
      rw [← abs_of_pos (show 0 < d * F V i from hpos), abs_mul]
      rcases hd with rfl|rfl <;> simp
    exact (not_lt.mpr (ha'.trans_eq eq)) hz'
  rw [Set.indicator_of_notMem hv]
  exact hn V


-- The scalar pass uses exactly the two normalized probabilities
-- proportional to 1 and exp(a*t). Every record reads the same bit.
-- The Wilson walls do not have this deterministic common bit.
example {a : ℝ} (ha : 128 ≤ a) (k : ℕ) :
    let p := fun t ↦ Real.exp (a*t) / (1+Real.exp (a*t))
    let m := fun t ↦ a / (1+Real.exp (a*t))
    let A := fun (t : ℝ) ↦ 48 *
      (max 1 (Real.sqrt (p (t+1) / p t)) + max 1 (Real.sqrt (p (t-1) / p t)))
    (∀ t, HasDerivAt (fun r ↦ Real.log (p r)) (m t) t) ∧
    a / 64 ≤ ∫ t in (0:ℝ)..(1/a),
      p t * max 0 (tall 1 1 1 (fun _ ↦ m t) k - A t) := by
  intro p m A
  have ha' : 0 < a := by linarith
  have cp : Continuous p := by unfold p; fun_prop (disch := intros; positivity)
  have cm : Continuous m := by unfold m; fun_prop (disch := intros; positivity)
  have hp (t) : 0 < p t := by unfold p; positivity
  have hu (t) : p t ≤ 1 := (div_le_one (by positivity : 0 < 1+Real.exp (a*t))).mpr
    (by linarith)
  have ca : Continuous A := by
    unfold A
    exact continuous_const.mul
      ((continuous_const.max
        (((cp.comp (continuous_id'.add continuous_const)).div cp (fun t ↦ (hp t).ne')).sqrt)).add
        (continuous_const.max
        (((cp.comp (continuous_id'.sub continuous_const)).div cp (fun t ↦ (hp t).ne')).sqrt)))
  have ht (r : ℝ) : tall 1 1 1 (fun _ ↦ r) k = max 0 (r^2 - 1) := by
    have hn : running (fun _ ↦ 0) k = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => simp [running,ih]
    simp [tall,common,excursion,hn,max_eq_right (sq_nonneg r)]
  constructor
  · intro t
    have he : HasDerivAt (fun r ↦ Real.exp (a*r)) (Real.exp (a*t)*a) t :=
      ((hasDerivAt_id' t).const_mul a).exp.congr_deriv (by ring)
    apply ((he.div (he.const_add 1) (by positivity)).log (hp t).ne').congr_deriv
    unfold m
    try dsimp
    field_simp
    ring
  simp_rw [ht]
  have cf : Continuous (fun t ↦ p t * max 0 (max 0 (m t ^ 2 - 1) - A t)) :=
    cp.mul (continuous_const.max ((continuous_const.max
      ((cm.pow 2).sub continuous_const)).sub ca))
  have hw : 0 < 1/a := by positivity
  have low (t : ℝ) (h : t ∈ Set.Icc 0 (1/a)) :
      a^2/64 ≤ p t * max 0 (max 0 (m t ^ 2 - 1) - A t) := by
    have he := Real.one_le_exp_iff.mpr (mul_nonneg ha'.le h.1)
    have hf : Real.exp (a*t) ≤ 3 := (Real.exp_le_exp.mpr
      (by linarith only [(le_div_iff₀ ha').mp h.2] : a*t ≤ 1)).trans Real.exp_one_lt_three.le
    have hq : (1:ℝ)/2 ≤ p t := (le_div_iff₀ (by positivity : 0 < 1+Real.exp (a*t))).mpr
      (by linarith)
    have hg (s) : max 1 (Real.sqrt (p s / p t)) ≤ 2 := max_le (by norm_num)
      (Real.sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ (hp t)).mpr (by linarith only [hu s,hq])⟩)
    have hab : A t ≤ 192 := by unfold A; linarith only [hg (t+1),hg (t-1)]
    have hm : a/4 ≤ m t := (le_div_iff₀ (by positivity : 0 < 1+Real.exp (a*t))).mpr
      (by linarith only [mul_le_mul_of_nonneg_left hf ha'.le])
    have hx : a^2/32 ≤ max 0 (max 0 (m t ^ 2 - 1) - A t) := by
      apply le_max_of_le_right
      have hl := le_max_right (0:ℝ) (m t ^ 2 - 1)
      linarith only [hl,hab,pow_le_pow_left₀ (by positivity) hm 2,
        pow_le_pow_left₀ (by norm_num) ha 2]
    exact (show a^2/64 = 1/2*(a^2/32) by ring).le.trans
      (mul_le_mul hq hx (by positivity) (hp t).le)
  have hh := intervalIntegral.integral_mono_on hw.le intervalIntegrable_const
    (cf.intervalIntegrable (μ := volume) 0 (1/a)) low
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
  exact (show a / 64 = (1/a)*(a^2/64) by field_simp).le.trans hh


-- Negative curvature of the fourth root of the row density is necessary
-- for a large score with insufficient likelihood growth.
example {F D B : ℝ → ℝ} (hf : ∀ x, HasDerivAt F (D x) x)
    (hd : ∀ x, HasDerivAt D (B x) x) {h : ℝ} (hh : 0 < h) (hp : 0 < D 0)
    (hg : 32 * Real.exp ((F h - F 0) / 2) < h ^ 2 * D 0 ^ 2) :
    ∃ z ∈ Set.Ioo 0 h, D z ^ 2 / 4 < -B z := by
  let W := fun x ↦ Real.exp ((F x - F 0) / 4)
  let Z := fun x ↦ W x * (D x / 4)
  let Q := fun x ↦ W x / 4 * (B x + D x ^ 2 / 4)
  have hw (x) : HasDerivAt W (Z x) x := ((hf x).sub_const (F 0) |>.div_const 4).exp
  have hz (x) : HasDerivAt Z (Q x) x := by
    apply ((hw x).mul ((hd x).div_const 4)).congr_deriv
    unfold Q Z
    ring
  have cw : Continuous W := continuous_iff_continuousAt.mpr fun x ↦ (hw x).continuousAt
  have cz : Continuous Z := continuous_iff_continuousAt.mpr fun x ↦ (hz x).continuousAt
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope W Z hh cw.continuousOn fun x _ ↦ hw x
  have h₀ : W 0 = 1 := by simp [W]
  have eq : W h ^ 2 = Real.exp ((F h - F 0) / 2) := by
    rw [sq]
    unfold W
    rw [← Real.exp_add]
    congr 1
    ring
  have hr' : Z r < Z 0 := by
    by_contra! h₁
    rw [h₀,sub_zero] at he
    have ha : Z 0 = D 0 / 4 := by simp [Z,h₀]
    have hb : h * D 0 / 4 ≤ W h := by
      rw [ha] at h₁
      linarith only [mul_le_mul_of_nonneg_left h₁ hh.le,(eq_div_iff hh.ne').mp he]
    rw [← eq] at hg
    linarith only [hg, pow_le_pow_left₀ (by positivity) hb 2,sq_nonneg (W h)]
  obtain ⟨z,hs,hs'⟩ := exists_hasDerivAt_eq_slope Z Q hr.1 cz.continuousOn fun x _ ↦ hz x
  have hq : Q z < 0 := hs'.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr hr') (sub_pos.mpr hr.1))
  refine ⟨z,⟨hs.1,hs.2.trans hr.2⟩,?_⟩
  have h₂ : B z + D z ^ 2 / 4 < 0 := by
    by_contra! hn
    exact (not_le.mpr hq) (mul_nonneg (div_nonneg (Real.exp_pos _).le (by norm_num)) hn)
  linarith


-- At an actual fastened record the proposed quarter-square curvature
-- condition cannot hold everywhere when the signal has positive energy.
example (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : Finset L) :
    let m := wallSignal β t Y u T
    let B := fun V ↦ remaining β t Y u - remaining β t Y (fasten T u V) - m V ^ 2 / 4
    3 / 4 * wallEnergy β t Y u T ≤ average β t Y u (fun V ↦ max 0 (B V)) ∧
      (0 < wallEnergy β t Y u T → ∃ V, 0 < B (fill u V)) := by
  intro m B
  have cf := vWall_cont β t hc u T
  have cm : Continuous m := wallSignal_cont β t hc u T
  have cb : Continuous B := (continuous_const.sub cf).sub ((cm.pow 2).div_const 4)
  have he : average β t Y u B = 3 / 4 * wallEnergy β t Y u T := by
    have eq : B = fun V ↦ (remaining β t Y u - vWall β t Y u T V) -
        (1/4) * m V ^ 2 := by funext V; unfold B vWall; ring
    rw [eq, avg_sub β t hc u (f := fun V ↦ remaining β t Y u - vWall β t Y u T V)
      (g := fun V ↦ (1/4) * m V ^ 2) (continuous_const.sub cf)
      (continuous_const.mul (cm.pow 2)),avg_sub β t hc u continuous_const cf,
      expectation_scale β t hc u (f := fun V ↦ m V ^ 2) (cm.pow 2),
      mean_on_fiber β t hc u (fun _ ↦ remaining β t Y u) _ (fun _ ↦ rfl),hidden β t hc]
    change _ - _ - 1/4 * wallEnergy β t Y u T = _
    ring
  have cl : Continuous (fun V ↦ max 0 (B V)) := continuous_const.max cb
  have h := ordered_mean β t hc u cb cl fun _ ↦ le_max_right _ _
  rw [he] at h
  refine ⟨h,fun hp ↦ ?_⟩
  by_contra! hn
  rw [mean_on_fiber β t hc u _ 0 (fun V ↦ max_eq_left (hn V))] at h
  linarith

end
