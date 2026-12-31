import Aperanton.TheConditionalCostOfReversalsInTheWilsonBand4D

open Aperanton.WilsonBandCharge4D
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

-- Run the two actual normalized clocks with the initial fifth weight.
example (β q : ℝ) {R : ℕ} (hr : 128 ≤ R)
    (ha : 0 < cutoff β q R) (c : Bool → ℝ) {n : ℕ}
    (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (j : Fin n) (u v : L → Option G) (hu : throughRadius (x j) (4 * R / 5) u)
    (hv : throughRadius (x j) (4 * R / 5) v) (t : ℝ) (a k : ℕ)
    (hk : a + k ≤ R / 32) {z : ℝ} (hz : 0 ≤ z) :
    let Y := source β R c b σ x
    let X := mixed β Y u v
    let w := cutoff β q R
    let P := fun Z h T l ↦
      average β t Z h (fun V ↦ unpaid β t w (q^4) l Z h T (R/32) a k V *
        Real.exp (bandLoss β t w (q^4) l Z h T (R/32) a k V)) ≤
        q^4 * wallEnergy β t Z h (T a)
    ordinaryBand β Y blank (joined x R) (R/32) ∧ ordinaryBand β X u (rim (x j) R) (R/32) ∧
    P Y blank (joined x R) (z*n) ∧ P X u (rim (x j) R) z := by
  intro Y X w P
  obtain ⟨h₁,h₂⟩ := both_bands β hr c b σ x sep
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  exact ⟨h₁,h₂ j u v hu hv,deficit_moment β t hy blank _ hk ha (by positivity) (by positivity),
    deficit_moment β t (mixed_cont _ hy _ _) u _ hk ha (by positivity) hz⟩

-- The truly fixed boundary cannot supply a positive uniform trial cost.
example (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : ℕ → Finset L)
    (a i : ℕ) {w p l : ℝ} (hw : 0 < w) (hp : 0 ≤ p) (hl : 0 ≤ l) {V : Ω}
    (hu : 0 < unpaid β t w p l Y u T (a + (i + 1)) a (i + 1) V) :
    WilsonBandCharge4D.loss β t Y u (fun j ↦ seen T (a + (i + 1)) (a+j))
      (passTest β t w p l Y u T a) i V = 0 := by
  have he := (passed β t Y u T le_rfl hw hp hl hu).2 i (Nat.lt_succ_self i)
  have hs : seen T (a + (i + 1)) (a+i) = Finset.univ := by
    ext x
    have ht : Finset.Ioo (a+i) (a + (i + 1)) = ∅ := by ext y; simp; omega
    simp [seen,fixedBand,ht]
  change 1 - average β t Y (fasten (seen T (a + (i + 1)) (a+i)) u V)
    (passTest β t w p l Y u T a i) = 0
  rw [hs,mean_on_fiber β t hc _ _ 1, sub_self]
  intro W
  rw [show fill (fasten Finset.univ u V) W = V by funext x; simp [fill,fasten]]
  exact he

-- Doubling the exponent already fails for a half-success trial.
example : 1 < Real.exp (2 * (1 - 1/2)) * (1/2) := by
  rw [show (2:ℝ) * (1 - 1/2) = 1 by norm_num]
  linarith only [Real.exp_one_gt_d9]

-- Even strictly positive losses can leave at least half unpaid.
example {R k : ℕ} (hr : 2 ≤ R) {d U : ℝ} (hu : 0 ≤ U) (hd : k * d ≤ 1) :
    U/2 ≤ max 0 (U - U * Real.exp (k*d) / (R:ℝ)^6) := by
  have h : Real.exp (k*d) ≤ 3 := (Real.exp_le_exp.mpr hd).trans Real.exp_one_lt_three.le
  have hh : (2:ℝ)^6 ≤ (R:ℝ)^6 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hr) 6
  have h₁ : U * Real.exp (k*d) / (R:ℝ)^6 ≤ U/2 :=
    (div_le_iff₀ (by positivity)).mpr (by
      linarith only [mul_le_mul_of_nonneg_left h hu,mul_le_mul_of_nonneg_left hh hu,hu])
  exact le_max_of_le_right (by linarith only [h₁])

-- The scalar pass uses exactly the two normalized probabilities
-- proportional to 1 and exp(a*t). Every record reads the same bit.
-- The Wilson walls do not have this deterministic common bit.
example {a : ℝ} (ha : 128 ≤ a) (k : ℕ) :
    let p := fun t ↦ Real.exp (a*t) / (1+Real.exp (a*t))
    let m := fun t ↦ a / (1+Real.exp (a*t))
    let A := fun (t : ℝ) ↦ 48 *
      (max 1 (Real.sqrt (p (t+1) / p t)) + max 1 (Real.sqrt (p (t-1) / p t)))
    (∀ t, HasDerivAt (fun r ↦ Real.log (p r)) (m t) t) ∧
    (∀ t ∈ Set.Icc 0 (1/a),
       let f := min 1 (max 0 (1+(m t ^ 2 - 1 - A t)))
       f = 1 ∧ (∑ _i ∈ Finset.range k, (1-f)) = 0) ∧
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
  have lower (t : ℝ) (h : t ∈ Set.Icc 0 (1/a)) :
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
  constructor
  · intro t ht'
    have h₁ : 0 < p t * max 0 (max 0 (m t ^ 2 - 1) - A t) :=
      lt_of_lt_of_le (by positivity) (lower t ht')
    have h₂ := (lt_max_iff.mp (pos_of_mul_pos_right h₁ (hp t).le)).resolve_left (lt_irrefl _)
    have h₃ : 0 ≤ A t := by unfold A; positivity
    have h₄ : A t < m t ^ 2 - 1 :=
      (lt_max_iff.mp (sub_pos.mp h₂)).resolve_left (not_lt.mpr h₃)
    have he : min 1 (max 0 (1+(m t ^ 2 - 1 - A t))) = 1 :=
      min_eq_left (le_max_of_le_right (by linarith only [h₄]))
    simp [he]
  have hh := intervalIntegral.integral_mono_on hw.le intervalIntegrable_const
    (cf.intervalIntegrable (μ := volume) 0 (1/a)) lower
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
  exact (show a / 64 = (1/a)*(a^2/64) by field_simp).le.trans hh


end
