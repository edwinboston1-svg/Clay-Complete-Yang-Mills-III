import Aperanton.TheCommonWilsonPredictionsAcrossChangesOfTheNormalizedTilt4D

/-!
# Redrawing a band of Wilson walls during a change of tilt

At fixed t keep the exterior and the earlier records. Test the next
wall with both likelihood ratios and the deviation from the first
prediction of the block. Accumulate the conditional loss on each redraw.
The original normalized law pays an exponential moment of this sum
on the surviving part of the block. The auxiliary tilts need no
common time of reversal. A bound for low conditional loss is open.
-/

namespace Aperanton.WilsonBandCharge4D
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

/-- Links held fixed before the next trial. The last boundary at e
is left in place throughout. All intervening records can be redrawn. -/
def fixedBand (T : ℕ → Finset L) (e i : ℕ) : Finset L :=
  Finset.univ \ (Finset.Ioo i e).biUnion T

theorem fixedBand_mono (T : ℕ → Finset L) (e : ℕ) {i j : ℕ} (h : i ≤ j) :
    fixedBand T e i ⊆ fixedBand T e j := by
  intro l hl
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hn ↦ (Finset.mem_sdiff.mp hl).2 ?_⟩
  obtain ⟨r,hr,he⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ioo.mp hr
  exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_Ioo.mpr ⟨h.trans_lt h₁,h₂⟩,he⟩

/-- A previous wall may share links with a later record. Pin the
observed links explicitly in the growing set. -/
def seen (T : ℕ → Finset L) (e i : ℕ) :=
  fixedBand T e i ∪ (Finset.range (i+1)).biUnion T

theorem seen_mono (T : ℕ → Finset L) (e : ℕ) {i j : ℕ} (h : i ≤ j) :
    seen T e i ⊆ seen T e j := by
  intro l hl
  rcases Finset.mem_union.mp hl with h₁|h₁
  · exact Finset.mem_union_left _ (fixedBand_mono T e h h₁)
  obtain ⟨r,hr,he⟩ := Finset.mem_biUnion.mp h₁
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨r,Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.succ_le_succ h)),he⟩)

theorem seen_wall (T : ℕ → Finset L) (e : ℕ) {i j : ℕ} (h : i ≤ j) :
    T i ⊆ seen T e j := fun _ hl ↦
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),hl⟩)

def loss (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (A : ℕ → Finset L) (f : ℕ → Ω → ℝ) (i : ℕ) (U : Ω) :=
  1 - redraw β t Y (A i) u (f i) U

theorem exp_survival (p : ℝ) : Real.exp (1-p) * p ≤ 1 := by
  have h : p ≤ Real.exp (p-1) := by linarith only [Real.add_one_le_exp (p-1)]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show 1-p+(p-1) = 0 by ring,Real.exp_zero]

/-- One exact normalized conditioning step. The density of the
previous successful trials stays fixed during this redraw. -/
theorem next_trial (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (A : Finset L) {F f : Ω → ℝ} (cF : Continuous F)
    (cf : Continuous f) (hn : ∀ V, 0 ≤ F V)
    (hf : ∀ U V, F (fill (fasten A u U) V) = F U) :
    average β t Y u (fun V ↦ F V * (Real.exp (1 - redraw β t Y A u f V) * f V)) ≤
      average β t Y u F := by
  let p := redraw β t Y A u f
  let H := fun V ↦ F V * Real.exp (1-p V)
  have cp : Continuous p := redraw_cont β t hc cf A u
  have ch : Continuous H := cF.mul (continuous_const.sub cp).rexp
  have he := pull β t hc u A ch cf (fun U V ↦ by
    simp only [H,p,hf,fixed_read])
  unfold pairing at he
  simp only [← mul_assoc]
  rw [← he]
  apply ordered_mean β t hc u (ch.mul cp) cF
  intro V
  change F V * Real.exp (1-p V) * p V ≤ F V
  rw [mul_assoc]
  exact mul_le_of_le_one_right (hn V) (exp_survival _)

theorem earlier_read (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    {A B : Finset L} (h : A ⊆ B) (f : Ω → ℝ) (U V : Ω) :
    redraw β t Y A u f (fill (fasten B u U) V) = redraw β t Y A u f U := by
  have he : fasten A u (fill (fasten B u U) V) = fasten A u U := by
    funext l
    by_cases hl : l ∈ A
    · simp [fasten,hl,h hl,fill]
    simp [fasten,hl]
  simp only [redraw,he]

set_option maxHeartbeats 500000 in
-- Induct with the full record weight as the fixed factor.
theorem trials (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {A : ℕ → Finset L} (hm : ∀ i j, i ≤ j → A i ⊆ A j)
    {F : Ω → ℝ} (cF : Continuous F) (hn : ∀ V, 0 ≤ F V)
    (hf : ∀ j U V, F (fill (fasten (A j) u U) V) = F U)
    {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (hp : ∀ i V, 0 ≤ f i V)
    (hr : ∀ i j, i < j → ∀ U V, f i (fill (fasten (A j) u U) V) = f i U)
    (k : ℕ) :
    average β t Y u (fun V ↦ F V *
      ∏ i ∈ Finset.range k, (Real.exp (loss β t Y u A f i V) * f i V)) ≤
    average β t Y u F := by
  induction k with
  | zero => simp
  | succ k ih =>
    let H := fun V ↦ F V *
      ∏ i ∈ Finset.range k, (Real.exp (loss β t Y u A f i V) * f i V)
    have ch : Continuous H := by
      refine cF.mul (continuous_finsetProd _ fun i _ ↦ ?_)
      exact (continuous_const.sub (redraw_cont β t hc (cf i) (A i) u)).rexp.mul (cf i)
    have hh (V) : 0 ≤ H V := mul_nonneg (hn V)
      (Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le (hp i V))
    have he (U V) : H (fill (fasten (A k) u U) V) = H U := by
      unfold H
      rw [hf]
      refine congrArg (F U * ·) (Finset.prod_congr rfl ?_)
      refine fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      simp only [hr i k hi',loss,earlier_read β t Y u (hm i k hi'.le)]
    simp only [Finset.prod_range_succ,← mul_assoc (F _)]
    exact (next_trial β t hc u (A k) ch (cf k) hh he).trans ih

/-- Slack in the necessary single-wall test. A negative slack
of at least one rules out the field, a smaller failure costs its size.
Both likelihoods have the actual normalized denominator at t. -/
def passTest (β t w p L₀ : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a i : ℕ) (V : Ω) :=
  let x := wallSignal β t Y u (T a) V
  let B := T (a+(i+1))
  let y := wallSignal β t Y u B V
  let r := fun s ↦ rootRatio β t s Y u B V
  min 1 (max 0 (1 + (p * (x^2 - 4 * (y-x)^2) - L₀/w -
    48/w * (max 1 (r (t + lag w p)) + max 1 (r (t - lag w p))))))

theorem passTest_ct {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    (β w p L₀ : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a i : ℕ) {t : P → ℝ} (ht : Continuous t) {Z : P → Ω}
    (hz : Continuous Z) : Continuous (fun z ↦ passTest β (t z) w p L₀ Y u T a i (Z z)) := by
  have cx := signal_ct β hc u (T a) ht hz
  have cy := signal_ct β hc u (T (a+(i+1))) ht hz
  exact continuous_const.min (continuous_const.max (continuous_const.add
    (((continuous_const.mul ((cx.pow 2).sub (continuous_const.mul ((cy.sub cx).pow 2)))).sub
      continuous_const).sub (continuous_const.mul
        ((continuous_const.max (rootRatio_ct β hc u _ ht (ht.add continuous_const) hz)).add
          (continuous_const.max (rootRatio_ct β hc u _ ht (ht.sub continuous_const) hz)))))))

theorem passed (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) {e a k : ℕ} (hk : a + k ≤ e)
    {w p L₀ : ℝ} (hw : 0 < w) (hp : 0 ≤ p) (hl : 0 ≤ L₀)
    {V : Ω} (hu : 0 < unpaid β t w p L₀ Y u T e a k V) :
    unpaid β t w p L₀ Y u T e a k V ≤ p * wallSignal β t Y u (T a) V ^ 2 ∧
    ∀ i < k, passTest β t w p L₀ Y u T a i V = 1 := by
  let F := pathAt β t Y u T a V
  let A := allowance β t w p Y u T e V
  have hn (s) : 0 ≤ likelihoodMax β t s Y u T e V := zero_le_one.trans (recordMax_one _ _)
  have ha : 0 ≤ A := mul_nonneg (by positivity : 0 ≤ 48/w) (add_nonneg (hn _) (hn _))
  have hh : A < tall w p L₀ F k := sub_pos.mp ((lt_max_iff.mp hu).resolve_left (lt_irrefl _))
  have h₁ := (lt_max_iff.mp hh).resolve_left (not_lt.mpr ha)
  have h₂ : 0 < common F k := pos_of_mul_pos_right
    (ha.trans_lt (h₁.trans_le (sub_le_self _ (div_nonneg hl hw.le)))) hp
  have h₃ := (lt_max_iff.mp h₂).resolve_left (lt_irrefl _)
  have hc : common F k = F 0 ^ 2 - 4 * excursion F k := max_eq_right h₃.le
  have he : tall w p L₀ F k = p * common F k - L₀ / w := max_eq_right (ha.trans_lt h₁).le
  rw [hc] at h₁
  constructor
  · change max 0 (tall w p L₀ F k - A) ≤ p * F 0 ^ 2
    rw [he,hc]
    have h₄ : 0 ≤ excursion F k := by unfold excursion; positivity
    exact max_le (by positivity) (by
      linarith only [ha, div_nonneg hl hw.le, mul_nonneg hp h₄])
  intro i hi
  let r := fun s ↦ rootRatio β t s Y u (T (a+(i+1))) V
  have hr (s) : max 1 (r s) ≤ likelihoodMax β t s Y u T e V :=
    max_le (recordMax_one _ _) (recordMax_ge (fun j ↦ rootRatio β t s Y u (T j) V)
      (show a+(i+1) < e+1 by omega))
  have h₄ : 48/w * (max 1 (r (t+lag w p)) + max 1 (r (t-lag w p))) ≤ A :=
    mul_le_mul_of_nonneg_left (add_le_add (hr _) (hr _)) (by positivity)
  apply min_eq_left
  apply le_max_of_le_right
  change (1:ℝ) ≤ 1 + (p * (F 0 ^ 2 - 4 * (F (i+1) - F 0)^2) - L₀/w -
    48/w * (max 1 (r (t+lag w p)) + max 1 (r (t-lag w p))))
  linarith only [h₁,h₄,mul_le_mul_of_nonneg_left (excursion_ge F (show i+1 ≤ k from hi)) hp]

def bandLoss (β t w p L₀ : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (e a k : ℕ) (V : Ω) :=
  ∑ i ∈ Finset.range k, loss β t Y u (fun j ↦ seen T e (a+j))
    (passTest β t w p L₀ Y u T a) i V

theorem bandLoss_regular (β w p L₀ : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (e a k : ℕ) :
    regular (fun t ↦ bandLoss β t w p L₀ Y u T e a k) := by
  unfold regular bandLoss
  refine continuous_finsetSum _ fun i _ ↦ continuous_const.sub ?_
  exact regular_read β hc u _ (f := fun t ↦ passTest β t w p L₀ Y u T a i)
    (passTest_ct β w p L₀ hc u T a i (continuous_subtype_val.comp continuous_fst) continuous_snd)

theorem unpaid_ct {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    (β w p L₀ : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (e a k : ℕ) {t : P → ℝ} (ht : Continuous t) {Z : P → Ω}
    (hz : Continuous Z) : Continuous (fun z ↦ unpaid β (t z) w p L₀ Y u T e a k (Z z)) := by
  have ka (i : ℕ) : Continuous (fun z ↦ pathAt β (t z) Y u T a (Z z) i) :=
    signal_ct β hc u _ ht hz
  exact continuous_const.max ((continuous_const.max ((continuous_const.mul
    (common_ct (F := fun i z ↦ pathAt β (t z) Y u T a (Z z) i) ka k)).sub
      continuous_const)).sub (allowance_ct β w p hc u T e ht hz))

theorem loss_ct (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (A : ℕ → Finset L) {f : ℕ → Ω → ℝ} (i : ℕ) (cf : Continuous (f i)) :
    Continuous (loss β t Y u A f i) :=
  continuous_const.sub (redraw_cont β t hc cf _ _)

set_option maxHeartbeats 850000 in
-- The test reads the normalized likelihood at two different tilts.
/-- The expectation of the deficit times the exponential of the
cumulative conditional loss costs at most the first wall energy.
No lower bound on any conditional failure probability is required. -/
theorem deficit_moment (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {e a k : ℕ} (hk : a + k ≤ e)
    {w p L₀ : ℝ} (hw : 0 < w) (hp : 0 ≤ p) (hl : 0 ≤ L₀) :
    average β t Y u (fun V ↦ unpaid β t w p L₀ Y u T e a k V *
      Real.exp (bandLoss β t w p L₀ Y u T e a k V)) ≤ p * wallEnergy β t Y u (T a) := by
  let A := fun j ↦ seen T e (a+j)
  let f := passTest β t w p L₀ Y u T a
  let F := fun V ↦ p * wallSignal β t Y u (T a) V ^ 2
  let G₀ := loss β t Y u A f
  have cx := (wallSignal_cont β t hc u (T a)).pow 2
  have cF : Continuous F := continuous_const.mul cx
  have cf (i) : Continuous (f i) := passTest_ct β w p L₀ hc u T a i continuous_const continuous_id'
  have cg (i) : Continuous (G₀ i) := loss_ct β t hc u A i (cf i)
  have hn (i V) : 0 ≤ f i V := le_min zero_le_one (le_max_left _ _)
  have ha (j) : T a ⊆ A j := seen_wall T e (by omega)
  have hh (i j : ℕ) (hi : i < j) (U V : Ω) :
      f i (fill (fasten (A j) u U) V) = f i U := by
    have hb : T (a+(i+1)) ⊆ A j := seen_wall T e (by omega)
    have he (s) : rootRatio β t s Y u (T (a+(i+1))) (fill (fasten (A j) u U) V) =
        rootRatio β t s Y u (T (a+(i+1))) U :=
      rootRatio_eq β t s hc hc fun r ↦ signal_fixed β r Y u hb u U V
    simp only [f,passTest,signal_fixed β t Y u (ha j) u U V,signal_fixed β t Y u hb u U V,he]
  have hb := trials β t hc u (A := A) (fun _ _ h ↦ seen_mono T e (Nat.add_le_add_left h _))
    cF (fun V ↦ mul_nonneg hp (sq_nonneg _))
    (fun j U V ↦ by simp only [F,signal_fixed β t Y u (ha j) u U V]) cf hn hh k
  refine le_trans ?_ (hb.trans_eq (expectation_scale β t hc u cx p))
  have cu := unpaid_ct β w p L₀ hc u T e a k (P := Ω) (t := fun _ ↦ t)
    continuous_const continuous_id'
  have ct : Continuous (bandLoss β t w p L₀ Y u T e a k) :=
    continuous_finsetSum _ fun i _ ↦ cg i
  refine ordered_mean β t hc u (cu.mul ct.rexp) (cF.mul (continuous_finsetProd _ fun i _ ↦
    (cg i).rexp.mul (cf i))) ?_
  intro V
  by_cases hu : 0 < unpaid β t w p L₀ Y u T e a k V
  · obtain ⟨h₁,h₂⟩ := passed β t Y u T hk hw hp hl hu
    have he : ∏ i ∈ Finset.range k, f i V = 1 :=
      Finset.prod_eq_one fun i hi ↦ h₂ i (Finset.mem_range.mp hi)
    rw [Finset.prod_mul_distrib,he,mul_one,← Real.exp_sum]
    exact mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hu) (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg hp (sq_nonneg _))
      (Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le (hn i V)))

/-- The trial law is ordinary Wilson on the still open links.
The test f may itself use several different normalized tilts. -/
def ordinaryBand (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L) (e : ℕ) :=
  ∀ (t : ℝ) (i : ℕ) (f : Ω → ℝ),
    redraw β t Y (seen T e i) u f = redraw β 0 (fun _ ↦ 0) (seen T e i) u f

theorem on_band (β : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (e : ℕ) (J : Finset L)
    (hi : ∀ j < e, T j ⊆ J)
    (hy : ∀ U V, (∀ l ∉ J, U l = V l) → Y U = Y V) :
    ordinaryBand β Y u T e := by
  intro t i f
  funext U
  let h := fasten (seen T e i) u U
  have hs : shiftOn h Y (fun _ ↦ 0) (Y (fill h U)) := by
    intro V
    rw [zero_add]
    apply hy
    intro l hl
    have hm : l ∈ seen T e i := by
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩)
      intro hn
      obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp hn
      exact hl (hi j (Finset.mem_Ioo.mp hj).2 he)
    simp [h,fill,fasten,hm]
  refine (hs.test β t (f := f) (g := f) (fun _ ↦ rfl)).trans ?_
  have he : PinnedHeadTest4D.tilt (fun _ : Ω ↦ 0) t =
      PinnedHeadTest4D.tilt (fun _ ↦ 0) 0 := by
    funext W
    simp [PinnedHeadTest4D.tilt]
  simp only [redraw,average,h,he]

theorem both_bands (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    let Y := source β R c b σ x
    ordinaryBand β Y blank (joined x R) (R/32) ∧
    ∀ j, ∀ u v : L → Option G, throughRadius (x j) (4 * R / 5) u →
      throughRadius (x j) (4 * R / 5) v →
      ordinaryBand β (mixed β Y u v) u (rim (x j) R) (R/32) := by
  intro Y
  let e := R/32
  let J := fun k ↦ insidePair (x k) R e 0
  have hh : (0+1)*e ≤ R/32 := by simp [e]
  constructor
  · apply on_band β Y blank _ _ (Finset.univ.biUnion J)
    · intro j hj l hl
      obtain ⟨k,hk,he⟩ := Finset.mem_biUnion.mp hl
      exact Finset.mem_biUnion.mpr ⟨k,hk,inclusion (x k) R hj he⟩
    apply outside_fixed (· ∈ Finset.univ.biUnion J)
    intro l hl
    obtain ⟨k,_,he⟩ := Finset.mem_biUnion.mp hl
    refine (both_miss β R c b σ x l ?_).2
    have hb := (pair_buffer hr hh (cover (x k) R 1) (cover (x k) R 1)).2 l he
    intro j
    by_cases eq : j = k
    · exact hb.2 (x j) (.inl (congrArg x eq))
    exact hb.2 (x j) (.inr (sep j k eq))
  intro j u v hu hv
  apply on_band β _ _ _ _ (J j) (fun _ h ↦ inclusion (x j) R h)
  obtain ⟨h₁,h₂⟩ := pair_buffer hr hh hu hv
  apply buffered_miss β R c b σ x h₁
  intro l hl k
  by_cases eq : k = j
  · exact (h₂ l hl).2 (x k) (.inl (congrArg x eq))
  exact (h₂ l hl).2 (x k) (.inr (sep k j eq))

set_option maxHeartbeats 650000 in
-- A score on a replacement wall is tested before the histories grow.
/-- Positive weight even on a replacement field forces an actual rapid
fall and a conditional variance deficit. The witness is local to this
field and index. The direction can be chosen by the anchor alone. -/
theorem reversal_on_redraw (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (a i : ℕ)
    {w p L₀ : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : 0 < p) (hl : 0 ≤ L₀)
    {V : Ω} (hu : 0 < passTest β t w p L₀ Y u T a i V) :
    let B := T (a+(i+1))
    let x := wallSignal β t Y u (T a) V
    let y := wallSignal β t Y u B V
    let h := lag w p
    0 < x * y ∧ ∀ d : ℝ, (d = 1 ∨ d = -1) → 0 < d * x →
      ∃ r ∈ Set.Ioo 0 h, 2 * (d * wallSignal β (t+d*r) Y u B V) < d * y ∧
      ∃ z ∈ Set.Ioo 0 r, d * y < 2 * h *
        (remaining β (t+d*z) Y u - remaining β (t+d*z) Y (fasten B u V)) := by
  intro B x y h
  let Z := fun s ↦ max 1 (rootRatio β t s Y u B V)
  have hz (s) : 1 ≤ Z s := le_max_left _ _
  have h₁ : 0 < 1 + (p * (x^2 - 4 * (y-x)^2) - L₀/w -
      48/w * (Z (t+h) + Z (t-h))) :=
    (lt_max_iff.mp (lt_min_iff.mp hu).2).resolve_left (lt_irrefl _)
  have h₂ : 48 * (Z (t+h) + Z (t-h)) < w * (1 + p * (x^2 - 4 * (y-x)^2)) := by
    rw [div_mul_eq_mul_div] at h₁
    rw [mul_comm w, ← div_lt_iff₀ hw]
    linarith only [h₁,div_nonneg hl hw.le]
  have h₃ : 0 < x^2 - 4 * (y-x)^2 := by
    by_contra! hn
    linarith only [h₂,hw',hz (t+h),hz (t-h),
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hw hp).le hn]
  have hxy : 0 < x * y := by linarith only [h₃,sq_nonneg x,sq_nonneg y]
  refine ⟨hxy,?_⟩
  intro d hd hx
  have hy : 0 < d * y := by
    rcases hd with rfl | rfl
    · rw [one_mul] at hx ⊢
      exact pos_of_mul_pos_right hxy hx.le
    rw [neg_one_mul,neg_pos] at hx ⊢
    exact lt_of_not_ge fun hn ↦ (not_le.mpr hxy) (mul_nonpos_of_nonpos_of_nonneg hx.le hn)
  let Lg := fun x ↦ logRow β (t+d*x) Y u B V
  let D := fun x ↦ d * wallSignal β (t+d*x) Y u B V
  let C := fun x ↦ remaining β (t+d*x) Y (fasten B u V) - remaining β (t+d*x) Y u
  have dd : d^2 = 1 := by rcases hd with rfl|rfl <;> norm_num
  have ct (x : ℝ) : HasDerivAt (fun r ↦ t+d*r) d x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul d).const_add t)
  have hg (x) : HasDerivAt Lg (D x) x := by
    apply ((log_score β (t+d*x) hc u B V).comp x (ct x)).congr_deriv
    unfold D
    ring
  have hd' (x) : HasDerivAt D (C x) x := by
    apply (((score_change β (t+d*x) hc u B V).comp x (ct x)).const_mul d).congr_deriv
    change d * (C x * d) = C x
    linear_combination C x * dd
  have he : Real.exp ((Lg h - Lg 0) / 2) ≤ Z (t+h) + Z (t-h) := by
    have h₄ : rootRatio β t (t+d*h) Y u B V ≤ Z (t+d*h) := le_max_right _ _
    simp only [Lg,mul_zero,add_zero,sub_div,Real.exp_sub]
    refine h₄.trans ?_
    rcases hd with rfl|rfl
    · rw [one_mul]
      exact le_add_of_nonneg_right (zero_le_one.trans (hz _))
    rw [neg_one_mul,← sub_eq_add_neg]
    exact le_add_of_nonneg_left (zero_le_one.trans (hz _))
  have ee : D 0 = d * y := by simp only [D,y,mul_zero,add_zero]
  have hh : h ^ 2 = w*p := Real.sq_sqrt (mul_pos hw hp).le
  have hm : 32 * Real.exp ((Lg h - Lg 0) / 2) < h ^ 2 * D 0 ^ 2 := by
    rw [ee,mul_pow,dd,one_mul,hh]
    linarith only [h₂,he,hz (t+h),hz (t-h),hw',
      mul_nonneg (mul_pos hw hp).le (sq_nonneg (3*x-4*y))]
  obtain ⟨r,hr,hr',z,hz₀,hz₁⟩ := retreat hg hd' (Real.sqrt_pos.mpr (mul_pos hw hp))
    (ee.symm ▸ hy) hm
  rw [ee] at hr' hz₁
  unfold C at hz₁
  rw [neg_sub] at hz₁
  exact ⟨r,hr,hr',z,hz₀,hz₁⟩

/-- Keep only the part that the exponential moment cannot pay. -/
def low (β t w p L₀ : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (R e a k : ℕ) (V : Ω) :=
  let U := unpaid β t w p L₀ Y u T e a k V
  max 0 (U - U * Real.exp (bandLoss β t w p L₀ Y u T e a k V) / (R:ℝ)^6)

theorem low_support (β t w p L₀ : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) {R : ℕ} (hr : 0 < R) (e a k : ℕ)
    {V : Ω} (h : 0 < low β t w p L₀ Y u T R e a k V) :
    0 < unpaid β t w p L₀ Y u T e a k V ∧
    bandLoss β t w p L₀ Y u T e a k V < 6 * Real.log R := by
  let U := unpaid β t w p L₀ Y u T e a k V
  let X := bandLoss β t w p L₀ Y u T e a k V
  have hn : 0 ≤ U := le_max_left _ _
  have he : U * Real.exp X / (R:ℝ)^6 < U :=
    sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))
  have hu : 0 < U := lt_of_le_of_lt (by positivity) he
  refine ⟨hu,?_⟩
  have ht := lt_of_mul_lt_mul_left ((div_lt_iff₀ (by positivity)).mp he) hn
  have hs := Real.log_lt_log (Real.exp_pos _) ht
  rw [Real.log_exp,Real.log_pow] at hs
  norm_num at hs
  exact hs

def lowSlice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (S : Set ℝ) (w p L₀ : ℝ) (R e a k : ℕ) :=
  ∫ t in (0 : ℝ)..w, S.indicator (fun s ↦ average β s Y u (low β s w p L₀ Y u T R e a k)) t

set_option maxHeartbeats 1000000 in
-- Carry both means and their difference on the identical masked time interval.
theorem slice_cost (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {S : Set ℝ} (hs : MeasurableSet S)
    {R e a k : ℕ} (hr : 0 < R) (hk : a + k ≤ e)
    {w p L₀ : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ L₀) :
    let D := deficitSlice β Y u T S w p L₀ e a k
    let B := lowSlice β Y u T S w p L₀ R e a k
    0 ≤ B ∧ D - B ∈ Set.Icc (0 : ℝ) (slice β Y u T S w a / (R:ℝ)^6) := by
  let U := fun t ↦ unpaid β t w p L₀ Y u T e a k
  let B := fun t ↦ low β t w p L₀ Y u T R e a k
  let C := fun t V ↦ U t V * Real.exp (bandLoss β t w p L₀ Y u T e a k V)
  let test := fun (g : ℝ → Ω → ℝ) ↦ S.indicator (fun s ↦ average β s Y u (g s))
  let W := S.indicator (fun t ↦ wallEnergy β t Y u (T a))
  let r := (R:ℝ)^6
  have hr' : 0 < r := by unfold r; positivity
  have ca : regular U := unpaid_ct β w p L₀ hc u T e a k
    (continuous_subtype_val.comp continuous_fst) continuous_snd
  have cb : regular (fun t ↦ bandLoss β t w p L₀ Y u T e a k) :=
    bandLoss_regular β w p L₀ hc u T e a k
  unfold regular at ca cb
  have cc : Continuous (fun z : I₁ × Ω ↦ B z.1 z.2) :=
    continuous_const.max (ca.sub ((ca.mul cb.rexp).div_const _))
  have it (g : ℝ → Ω → ℝ) (cg : Continuous (fun z : I₁ × Ω ↦ g z.1 z.2)) :
      IntervalIntegrable (test g) volume 0 w := by
    apply restrict_time le_rfl hw.le hw'
    apply masked hs
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    rw [continuousOn_iff_continuous_domRestrict]
    exact fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
      (f := fun t V ↦ g t V) cg
  have hwc : IntervalIntegrable W volume 0 w :=
    restrict_time le_rfl hw.le hw' (masked hs (energy_time β hc u _))
  have hh (t : ℝ) (ht : t ∈ Set.Icc 0 w) :
      0 ≤ test B t ∧ 0 ≤ test U t - test B t ∧ r * (test U t - test B t) ≤ W t := by
    by_cases h : t ∈ S
    · simp only [test,W,Set.indicator_of_mem h]
      let s : I₁ := ⟨t,ht.1,ht.2.trans hw'⟩
      have ce : Continuous (fun V : Ω ↦ (s,V)) := continuous_const.prodMk continuous_id'
      have cu := ca.comp ce
      have cB := cc.comp ce
      change Continuous (U t) at cu
      change Continuous (B t) at cB
      have cC : Continuous (C t) := cu.mul (cb.comp ce).rexp
      have hn (V) : 0 ≤ U t V := le_max_left _ _
      have h₁ := ordered_mean β t hc u (f := fun _ ↦ 0) continuous_const cB
        (fun V ↦ le_max_left _ _)
      rw [mean_on_fiber β t hc u (fun _ ↦ 0) 0 (fun _ ↦ rfl)] at h₁
      have h₂ := ordered_mean β t hc u cB cu (fun V ↦ max_le (hn V)
        (sub_le_self _ (div_nonneg (mul_nonneg (hn V) (Real.exp_pos _).le) hr'.le)))
      have h₃ := ordered_mean β t hc u (f := fun V ↦ r * (U t V - B t V))
        (continuous_const.mul (cu.sub cB)) cC (fun V ↦ by
          rw [mul_comm,← le_div_iff₀ hr']
          exact sub_le_comm.mpr (le_max_right _ _))
      erw [expectation_scale β t hc u (cu.sub cB),avg_sub β t hc u cu cB] at h₃
      exact ⟨h₁,sub_nonneg.mpr h₂,h₃.trans ((deficit_moment β t hc u T hk hw hp.1 hl).trans
        (mul_le_of_le_one_left (wall_nonneg β t hc u _) hp.2))⟩
    simp [test,W,Set.indicator_of_notMem h]
  change 0 ≤ (∫ t in (0:ℝ)..w, test B t) ∧
    (∫ t in (0:ℝ)..w, test U t) - (∫ t in (0:ℝ)..w, test B t) ∈
      Set.Icc (0:ℝ) ((∫ t in (0:ℝ)..w, W t) / r)
  rw [← intervalIntegral.integral_sub (it U ca) (it B cc)]
  refine ⟨intervalIntegral.integral_nonneg hw.le (fun t h ↦ (hh t h).1),
    intervalIntegral.integral_nonneg hw.le (fun t h ↦ (hh t h).2.1),?_⟩
  rw [le_div_iff₀ hr',mul_comm,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hw.le (((it U ca).sub (it B cc)).const_mul _)
    hwc (fun t h ↦ (hh t h).2.2)

theorem sum_cost {f g : ℕ → ℝ} {H : ℝ} (hn : 0 ≤ H) (m : ℕ)
    (h : ∀ j < m, f j - g j ∈ Set.Icc (0 : ℝ) H) :
    blocks f m - blocks g m ∈ Set.Icc (0 : ℝ) H := by
  have he : blocks (fun _ ↦ H) m + ratio^m * H = H := by
    clear h
    induction m with
    | zero => simp [blocks]
    | succ m ih =>
      simp only [blocks,Finset.sum_range_succ,pow_succ] at ih ⊢
      unfold ratio at ih ⊢
      linarith only [ih]
  unfold blocks
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hp (i : ℕ) : 0 ≤ ratio ^ i / 113 := by unfold ratio; positivity
  refine ⟨Finset.sum_nonneg fun i hi ↦ mul_nonneg (hp _) (h i (Finset.mem_range.mp hi)).1,?_⟩
  have hh : blocks (fun _ ↦ H) m ≤ H := by
    exact (le_add_of_nonneg_right (by unfold ratio; positivity)).trans_eq he
  exact le_trans (Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (h i (Finset.mem_range.mp hi)).2 (hp _)) hh

def lowTotal (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (z : ℝ) :=
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  ∑ i ∈ Finset.range 5, blocks (fun j ↦ lowSlice β Y u T S
    (if i = 4 then cutoff β q R else 1) (q^i) (floorAt z j) R (4 * D + J) (i*D+j*k) k) (rounds R)

theorem five_cost (β : ℝ) {Y Z : Ω → ℝ} (hc : Continuous Y) (hz : Continuous Z)
    (u : L → Option G) (T : ℕ → Finset L) {q z : ℝ} (hq : q ∈ I₁) (hp : 0 ≤ z)
    {R : ℕ} (hr : 0 < R) (D J : ℕ) (ha : 0 < cutoff β q R) (ha' : cutoff β q R ≤ 1)
    (he : ∀ t d, wallEnergy β t Y u (T d) = wallEnergy β t Z u (T d))
    {H : ℝ} (ho : ∀ U V, |Z U - Z V| ≤ H) :
    0 ≤ lowTotal β q R Y u T D J z ∧
    deficits β q R Y u T D J z - lowTotal β q R Y u T D J z ∈
      Set.Icc (0:ℝ) (5 * (H / (R:ℝ)^6)) := by
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  let w := fun i : ℕ ↦ if i = 4 then cutoff β q R else 1
  let B := fun i j ↦ lowSlice β Y u T S (w i) (q^i) (floorAt z j) R (4*D+J) (i*D+j*k) k
  let F := fun i j ↦ deficitSlice β Y u T S (w i) (q^i) (floorAt z j) (4*D+J) (i*D+j*k) k
  have hn : 0 ≤ H := (abs_nonneg _).trans (ho 1 1)
  have hs := persistent_measurable β hc u T (4*D) J R
  have hh (i : ℕ) (hi : i < 5) (j : ℕ) (hj : j < rounds R) :
      0 ≤ B i j ∧ F i j - B i j ∈ Set.Icc (0:ℝ) (H / (R:ℝ)^6) := by
    have hw : 0 < w i ∧ w i ≤ 1 := by
      unfold w
      split
      · exact ⟨ha,ha'⟩
      exact ⟨zero_lt_one,le_rfl⟩
    have h₁ : (j+1)*k ≤ J := (Nat.mul_le_mul_right k hj).trans (by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self J (rounds R))
    have h₂ := Nat.mul_le_mul_right D (show i ≤ 4 by omega)
    rw [Nat.succ_mul] at h₁
    obtain ⟨hb,hl,hu⟩ := slice_cost β hc u T hs hr (show i*D+j*k+k ≤ 4*D+J by omega)
      hw.1 hw.2 (p := q^i) ⟨pow_nonneg hq.1 i,pow_le_one₀ hq.1 hq.2⟩
      (L₀ := floorAt z j) (by unfold floorAt; positivity)
    refine ⟨hb,hl,hu.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
    unfold slice
    simp_rw [he]
    exact (slice_bounds β hz u T hs ⟨hw.1.le,hw.2⟩ _ ho).2
  have hg (i : ℕ) (hi : i < 5) := sum_cost (f := F i) (g := B i)
    (show 0 ≤ H / (R:ℝ)^6 by positivity) (rounds R) (fun j h ↦ (hh i hi j h).2)
  unfold deficits lowTotal
  dsimp only
  rw [← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ mul_nonneg
    (by unfold ratio; positivity) (hh i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)).1,
    Finset.sum_nonneg fun i hi ↦ (hg i (Finset.mem_range.mp hi)).1,?_⟩
  exact (Finset.sum_le_sum (s := Finset.range 5) fun i hi ↦
    (hg i (Finset.mem_range.mp hi)).2).trans_eq (by norm_num)

/-- On the remaining fields the number of ordinary redraws whose
mean test weight is at most 1-δ is strictly below 6 log R / δ.
This counts conditional trials and does not posit independent walls. -/
theorem few_failures (β t w p L₀ : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {e : ℕ} (hg : ordinaryBand β Y u T e)
    {R : ℕ} (hr : 0 < R) (a k : ℕ) {V : Ω}
    (h : 0 < low β t w p L₀ Y u T R e a k V) {δ : ℝ} (hd : 0 < δ) :
    let f := passTest β t w p L₀ Y u T a
    let P := fun i ↦ redraw β 0 (fun _ ↦ 0) (seen T e (a+i)) u (f i) V
    (((Finset.range k).filter (fun i ↦ P i ≤ 1-δ)).card : ℝ) < 6 * Real.log R / δ := by
  intro f P
  let H := (Finset.range k).filter (fun i ↦ P i ≤ 1-δ)
  have hn (i : ℕ) : 0 ≤ 1 - P i := by
    let v := fasten (seen T e (a+i)) u V
    have cf : Continuous (f i) :=
      passTest_ct β w p L₀ hc u T a i continuous_const continuous_id'
    have h₁ := ordered_mean β 0 (Y := fun _ ↦ 0) continuous_const v cf (g := fun _ ↦ 1)
      continuous_const fun U ↦ min_le_left _ _
    rw [mean_on_fiber β 0 continuous_const v (fun _ ↦ 1) 1 (fun _ ↦ rfl)] at h₁
    exact sub_nonneg.mpr h₁
  have he := (low_support β t w p L₀ Y u T hr e a k h).2
  unfold bandLoss loss at he
  have eq := hg t
  simp_rw [eq] at he
  rw [lt_div_iff₀ hd]
  calc
    (H.card : ℝ) * δ = ∑ _i ∈ H, δ := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ H, (1 - P i) := Finset.sum_le_sum fun i hi ↦ by
      linarith only [(Finset.mem_filter.mp hi).2]
    _ ≤ ∑ i ∈ Finset.range k, (1 - P i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ hn i
    _ < 6 * Real.log R := he

theorem both_costs (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (hm : R / 2 < M)
    (D J : ℕ) {q : ℝ} (hq : q ∈ I₁) (ha : 0 < cutoff β q R) (ha' : cutoff β q R ≤ 1)
    (c : Bool → ℝ) {ε : ℝ} (hε : 0 < ε) (hsize : 10 * scalePrice β R c ≤ (R : ℝ) ^ 6 * ε)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (u v : Fin n → L → Option G)
    (hu : ∀ j, throughRadius (x j) (4 * R / 5) (u j))
    (hv : ∀ j, throughRadius (x j) (4 * R / 5) (v j)) :
    let Y := source β R c b σ x
    let X := fun j ↦ mixed β Y (u j) (v j)
    let F := deficits β q R Y blank (joined x R) D J (ε*n) +
      ∑ j, deficits β q R (X j) (u j) (rim (x j) R) D J ε
    let L₁ := lowTotal β q R Y blank (joined x R) D J (ε*n)
    let L₂ := ∑ j, lowTotal β q R (X j) (u j) (rim (x j) R) D J ε
    0 ≤ L₁ ∧ 0 ≤ L₂ ∧ F - (L₁ + L₂) ∈ Set.Icc (0 : ℝ) (ε * n) := by
  intro Y X F L₁ L₂
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hR : 0 < R := by omega
  have h₁ := five_cost β hy hy blank (joined x R) hq (z := ε*n) (by positivity)
    hR D J ha ha' (fun _ _ ↦ rfl) (oscillation β hm c b σ x)
  have h₂ (j : Fin n) : 0 ≤ lowTotal β q R (X j) (u j) (rim (x j) R) D J ε ∧
      deficits β q R (X j) (u j) (rim (x j) R) D J ε -
        lowTotal β q R (X j) (u j) (rim (x j) R) D J ε ∈
          Set.Icc (0:ℝ) (5 * (scalePrice β R c / (R : ℝ) ^ 6)) := by
    let Z := origin β R c (b j) (σ j) (x j) (u j) (v j)
    have hz : Continuous Z := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
    obtain ⟨_,s⟩ := selected β (by omega : 4 ≤ R) c b σ x sep j (hu j) (v j)
    exact five_cost β (mixed_cont _ hy (u j) (v j)) hz (u j) (rim (x j) R) hq hε.le
      hR D J ha ha' (fun t _ ↦ s.wall β t hz _) (one_range β hr hm c (b j) (σ j) (x j)
        (hu j) (hv j))
  have hcount : countPrice R c b σ ≤ scalePrice β R c * n := by
    refine (tuple_price (by omega : 1 ≤ R) c b σ).trans ?_
    unfold scalePrice
    rw [add_mul, mul_right_comm _ (n:ℝ)]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨h₁.1,Finset.sum_nonneg fun j _ ↦ (h₂ j).1,?_⟩
  unfold F L₁ L₂
  rw [add_sub_add_comm,← Finset.sum_sub_distrib]
  refine ⟨add_nonneg h₁.2.1 (Finset.sum_nonneg fun j _ ↦ (h₂ j).2.1),?_⟩
  refine (add_le_add h₁.2.2 (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (h₂ j).2.2)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity)]
  linarith only [hcount,mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α := ℝ) n)]

set_option maxHeartbeats 1800000 in
-- Preserve every assignment and interval of physical_deficits.
/-- On the bounded two-loop schedule, the part of the combined deficits
paid by band redraw costs at most ε n, uniformly in both assignments.
The two low-loss terms are still required. -/
theorem physical_band {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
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
    0 < cutoff β q R ∧ cutoff β q R ≤ ε * (start β)^3 ∧ 32 ≤ J ∧ N ≤ span R J ∧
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
    W ≤ 3/2 * C + ε * n ∧ C ≤ 3/2 * W + 5/2 * ε * n := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_deficits (M₁ := M₁) hℓ hδ hb hd ha hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c N ε hε
  obtain ⟨r,hr⟩ := exists_nat_gt (10 * creditScale c / ε)
  filter_upwards [h c N ε hε, h c N 1 zero_lt_one,
    physical_price (M₁ := M₁) hℓ hδ hb hd hP zero_lt_one,
    CornerResponseWilson4D.eventually_large (M₁ := M₁) hℓ hδ hb hd ha 0 zero_lt_one,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK, eventually_ge_atTop (r+2)]
    with m hm h₁ hp ht hx hmr
  intro R β M₂ q J
  have hJ : 32 ≤ J := hm.2.2.1
  have hR : 128 ≤ R := by unfold J at hJ; omega
  have he : 4 * D + J = R / 32 := by unfold J at hJ ⊢; omega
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
  change 0 + 48 * β < 1 * R at ht
  have hsc := scale_uniform β (show 1 ≤ R by omega)
    (by rw [abs_of_nonneg hβ]; linarith only [ht,hβ]) c
  have hsize : 10 * scalePrice β R c ≤ (R : ℝ) ^ 6 * ε := by
    have hbnd : m + R / 2 ≤ R + 2 := hx.2.1
    have hpr : 10 * creditScale c ≤ R * ε := ((div_lt_iff₀ hε).mp hr).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show r ≤ R by omega)) hε.le)
    linarith only [hsc, mul_le_mul_of_nonneg_left hpr (by positivity : 0 ≤ (R:ℝ) ^ 5)]
  refine ⟨hm.1,hm.2.1,hJ,hm.2.2.2.1,?_⟩
  intro n b σ x sep Y T B U G₁ A₁
  obtain ⟨ha₁,hf₁,he₁,hn₁,hg₁,ho₁,hb₁,hb₁',hh⟩ := hm.2.2.2.2 n b σ x sep
  refine ⟨ha₁,hf₁,he₁,hn₁,hg₁,ho₁,hb₁,hb₁',?_⟩
  intro u v hu hv E hE Z Ls W B' C G₂ A₂ X H F L₁ L₂
  obtain ⟨ha₂,hf₂,he₂,hs₂,hn₂,hg₂,hg,hprice,hf,hb',ho₂,hb₂,hb₂',hcl⟩ := hh u v hu hv E hE
  have hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
    fun i j h' ↦ hx.2.2.2 _ _ (sep i j h')
  obtain ⟨ho,ho'⟩ := both_bands β hR c b σ x hs
  obtain ⟨hL,hL',hdiff⟩ := both_costs β hR hx.2.2.1 D J hq hm.1 hcut c hε hsize
    b σ x hs u v hu hv
  refine ⟨ha₂,hf₂,he₂,hs₂,hn₂,hg₂,hg,hprice,hf,hb',?_,?_,hL,hL',hdiff,?_,?_,ho₂,hb₂,hb₂',hcl⟩
  · rw [he]
    exact ho
  · rw [he]
    exact fun j ↦ ho' j (u j) (v j) (hu j) (hv j)
  · change U + W + (A₁ + A₂) ≤ F + (1920 + 22 * ε) * n at hf
    change F - (L₁ + L₂) ∈ Set.Icc (0:ℝ) (ε*n) at hdiff
    linarith only [hf,hdiff.2]
  · change B + B' + (A₁ + A₂) ≤ F + (1920 + 26 * ε) * n at hb'
    change F - (L₁ + L₂) ∈ Set.Icc (0:ℝ) (ε*n) at hdiff
    linarith only [hb',hdiff.2]

end
end Aperanton.WilsonBandCharge4D
