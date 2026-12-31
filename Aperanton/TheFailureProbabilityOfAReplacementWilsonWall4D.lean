import Aperanton.TheConditionalCostOfReversalsInTheWilsonBand4D

/-!
# How often a replacement Wilson wall fails the reversal test

Apply Cantelli's inequality with a fixed anchor under the normalized law.
Compare with the conditional redraw through the free links of one wall.
The lower bound on the mean of one minus the clipped test is positive
on surviving fields at interior trials. Its squared density ratio costs
too much to reach the exponential threshold. The final boundary is fixed.
-/

namespace Aperanton.WilsonBandFloor4D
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

local notation "π₀" => linkHaar4D G (cube4 M)

theorem half_anchor {x y w p l z : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : 0 < p)
    (hl : 0 ≤ l) (hz : 1 ≤ z)
    (hs : 0 < min 1 (max 0 (1 + (p * (x ^ 2 - 4 * (y - x) ^ 2) - l / w - 48 / w * z)))) :
    x^2 < 2*x*y := by
  have h := (lt_max_iff.mp (lt_min_iff.mp hs).2).resolve_left (lt_irrefl _)
  have hh : 1 < 48/w * z := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hw]
    linarith only [hz,hw']
  have ha : 0 < p * (x^2 - 4 * (y-x)^2) := by linarith only [h,hh,div_nonneg hl hw.le]
  have hb := pos_of_mul_pos_right ha hp.le
  linarith only [hb,sq_nonneg (x - 2*y)]

/-- Cantelli's bound for the actual globally centered signal and a
continuous test supported on the correct side of half the anchor. -/
theorem centered_failure (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (B : Finset L) (x : ℝ)
    {f : Ω → ℝ} (cf : Continuous f) (hu : ∀ V, f V ≤ 1)
    (hs : ∀ V, 0 < f V → x ^ 2 < 2 * x * wallSignal β t Y u B V) :
    x^2 ≤ (x^2 + 4 * wallEnergy β t Y u B) *
      average β t Y u (fun V ↦ 1 - f V) := by
  let y := wallSignal β t Y u B
  let W := wallEnergy β t Y u B
  let C := x^2 + 4 * W
  have hn : 0 ≤ W := wall_nonneg β t hc u B
  have cy : Continuous y := wallSignal_cont β t hc u B
  have hh (V) : C^2 * f V ≤
      (4*x^2 * (y V)^2 + (16*x*W) * y V) + 16*W^2 := by
    have h : C^2 * f V ≤ (2*x*y V + 4*W)^2 := by
      by_cases hv : 0 < f V
      · exact (mul_le_of_le_one_right (sq_nonneg _) (hu V)).trans
          (pow_le_pow_left₀ (by positivity)
            (add_le_add (hs V hv).le le_rfl) 2)
      exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt hv)).trans (sq_nonneg _)
    linarith only [h]
  have h := ordered_mean β t hc u (f := fun V ↦ C^2 * f V)
    (g := fun V ↦ (4*x^2 * (y V)^2 + (16*x*W) * y V) + 16*W^2)
    (continuous_const.mul cf)
    (((continuous_const.mul (cy.pow 2)).add (continuous_const.mul cy)).add continuous_const) hh
  have hz : average β t Y u y = 0 := signal_zero β t hc u B
  erw [expectation_scale β t hc u cf,expectation_add β t hc u
    ((continuous_const.mul (cy.pow 2)).add (continuous_const.mul cy)) continuous_const,
    mean_linear β t hc u (cy.pow 2) cy, hz,
    mean_on_fiber β t hc u (fun _ ↦ 16*W^2) (16*W^2) (fun _ ↦ rfl)] at h
  change C^2 * average β t Y u f ≤ 4*x^2 * W + 16*x*W * 0 + 16*W^2 at h
  have he : C * average β t Y u f ≤ 4*W := by
    rcases (show 0 ≤ C by unfold C; positivity).eq_or_lt with he|he
    · rw [← he,zero_mul]
      positivity
    apply le_of_mul_le_mul_left _ he
    unfold C at h ⊢
    linarith only [h]
  rw [avg_sub β t hc u (f := fun _ ↦ 1) continuous_const cf,
    mean_on_fiber β t hc u (fun _ ↦ 1) 1 (fun _ ↦ rfl)]
  change x^2 ≤ C * (1 - average β t Y u f)
  unfold C at he ⊢
  linarith only [he]

theorem shell_transfer (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u v : L → Option G} {B : Finset L} (hu : FreeShell Y u B) (hv : FreeShell Y v B)
    {g : Ω → ℝ} (cg : Continuous g) (hg : ∀ U, 0 ≤ g U) (hr : Reads B g) :
    average β t Y u g ≤ (WilsonReturnBand4D.ratio β B)^2 * average β t Y v g := by
  let z := fun _ : Ω ↦ (0:ℝ)
  let m := average 0 0 z blank g
  have hm : 0 ≤ m := by
    have h := ordered_mean 0 0 (Y := z) continuous_const blank (f := fun _ ↦ 0)
      continuous_const cg hg
    rw [mean_on_fiber 0 0 continuous_const blank (fun _ ↦ 0) 0 (fun _ ↦ rfl)] at h
    exact h
  have eq (w : L → Option G) (hw : FreeShell Y w B) (U) :
      average 0 0 z (fasten Bᶜ w U) g = m := by
    unfold m z
    rw [haar_formula,haar_formula]
    apply integral_congr_ae
    refine .of_forall fun W ↦ hr _ _ (fun l hl ↦ ?_)
    simp [fill,fasten,blank,hl,hw.1 l hl]
  have ha := WilsonReturnBand4D.compare β t hc hu cg (g := fun _ ↦ m) continuous_const
    hg (fun _ ↦ hm) fun U ↦ by
      rw [mean_on_fiber 0 0 continuous_const _ (fun _ ↦ m) m (fun _ ↦ rfl)]
      exact (eq u hu U).le
  have hb := WilsonReturnBand4D.compare β t hc hv (f := fun _ ↦ m) continuous_const cg
    (fun _ ↦ hm) hg fun U ↦ by
      rw [mean_on_fiber 0 0 continuous_const _ (fun _ ↦ m) m (fun _ ↦ rfl)]
      exact (eq v hv U).ge
  rw [mean_on_fiber β t hc u (fun _ ↦ m) m (fun _ ↦ rfl)] at ha
  rw [mean_on_fiber β t hc v (fun _ ↦ m) m (fun _ ↦ rfl)] at hb
  rw [sq,mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)

theorem available {Y : Ω → ℝ} {u : L → Option G} {T : ℕ → Finset L}
    {e j : ℕ} (h : j + 1 < e) (hf : FreeShell Y u (T (j + 1)))
    (hd : ∀ i ≤ j, ∀ l ∈ T (j + 1), l ∉ T i) (V : Ω) :
    FreeShell Y (fasten (seen T e j) u V) (T (j + 1)) := by
  refine ⟨?_,hf.2⟩
  intro l hl
  have he : l ∉ seen T e j := by
    intro hx
    rcases Finset.mem_union.mp hx with ha | ha
    · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_biUnion.mpr
        ⟨j + 1, Finset.mem_Ioo.mpr ⟨by omega,h⟩,hl⟩)
    obtain ⟨i,hi,hh⟩ := Finset.mem_biUnion.mp ha
    exact hd i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) l hl hh
  simp [fasten,he,hf.1 l hl]

theorem free_read (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (B : Finset L) :
    Reads B (wallSignal β t Y u B) := by
  intro U V h
  have hh : fasten B u U = fasten B u V := by
    funext l
    by_cases hl : l ∈ B
    · simp [fasten,hl,h l hl]
    simp [fasten,hl]
  simp only [wallSignal,redraw,hh]

def floorTest (β t w p l : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (e a i : ℕ) (V : Ω) :=
  let x := wallSignal β t Y u (T a) V
  let B := T (a + (i + 1))
  let C := x^2 + 4 * wallEnergy β t Y u B
  x^2 ≤ C * ((WilsonReturnBand4D.ratio β B)^2 *
    loss β t Y u (fun j ↦ seen T e (a+j)) (passTest β t w p l Y u T a) i V)

set_option maxHeartbeats 1000000 in
-- Compare the globally centered signal with the same test after fastening.
/-- For every fresh interior wall, compare the actual conditional
failure with the centered one-wall bound. No sign assumption is needed. -/
theorem trial_floor (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {e a i : ℕ} (hj : a + (i + 1) < e)
    (hf : FreeShell Y u (T (a + (i + 1))))
    (hd : ∀ r ≤ a + i, ∀ b ∈ T (a + (i + 1)), b ∉ T r)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : 0 < p) (hl : 0 ≤ l) (V : Ω) :
    floorTest β t w p l Y u T e a i V := by
  let B := T (a + (i + 1))
  let v := fasten (seen T e (a+i)) u V
  let f := passTest β t w p l Y u T a i
  let g := fun W ↦ f (fill v W)
  let x := wallSignal β t Y u (T a) V
  have hv : FreeShell Y v B := by
    have h₁ := available (T := T) (j := a+i) (e := e) (Y := Y) (u := u) (by omega)
      (by rw [Nat.add_assoc]; exact hf) (by rw [Nat.add_assoc]; exact hd) V
    rw [Nat.add_assoc] at h₁
    exact h₁
  have cf : Continuous f := passTest_ct β w p l hc u T a i continuous_const continuous_id'
  have cg : Continuous g := cf.comp (pin_field v)
  have hm (U) : g U ≤ 1 := min_le_left _ _
  have ha (s U) : wallSignal β s Y u (T a) (fill v U) = wallSignal β s Y u (T a) V :=
    signal_fixed β s Y u (seen_wall T e (show a ≤ a+i by omega)) u V U
  have hb (s U) : wallSignal β s Y u B (fill v U) = wallSignal β s Y u B U :=
    free_read β s Y u B _ _ fun b h ↦ by simp [fill,hv.1 b h]
  have hs (U) (h : 0 < g U) : x^2 < 2*x*wallSignal β t Y u B U := by
    unfold g f passTest at h
    simp only [ha,show T (a + (i + 1)) = B from rfl,hb] at h
    exact half_anchor hw hw' hp hl
      (le_add_of_le_of_nonneg (le_max_left _ _) (zero_le_one.trans (le_max_left _ _))) h
  have hg : Reads B (fun U ↦ 1 - g U) := by
    intro U W he
    have hy (s) : wallSignal β s Y u B (fill v U) = wallSignal β s Y u B (fill v W) := by
      rw [hb,hb]
      exact free_read β s Y u B U W he
    have hr (s) : rootRatio β t s Y u B (fill v U) = rootRatio β t s Y u B (fill v W) :=
      rootRatio_eq β t s hc hc hy
    simp only [g,f,passTest,ha,show T (a + (i + 1)) = B from rfl,hr,hy]
  have h₁ := centered_failure β t hc u B x cg hm hs
  have h₂ := shell_transfer β t hc hf hv (g := fun U ↦ 1 - g U)
    (continuous_const.sub cg)
    (fun U ↦ sub_nonneg.mpr (hm U)) hg
  have he : average β t Y v g = average β t Y v f := by
    have eq : shiftOn v Y Y 0 := fun _ ↦ (add_zero _).symm
    apply eq.test
    intro U
    have hh : fill v (fill v U) = fill v U := by
      funext b
      cases h : v b <;> simp [fill,h]
    simp only [g,hh]
  rw [avg_sub β t hc v (f := fun _ ↦ 1) continuous_const cg,
    mean_on_fiber β t hc v (fun _ ↦ 1) 1 (fun _ ↦ rfl),he] at h₂
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂
    (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (wall_nonneg β t hc u _))))

/-- Both applications use the complete source in the new test.
The held pin and exterior change have their original order. -/
theorem both_trials (β t : ℝ) {R : ℕ} (hr : 128 ≤ R)
    {a i : ℕ} (hi : a + (i + 1) < R / 32)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : 0 < p) (hl : 0 ≤ l)
    (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (V : Ω) :
    let Y := source β R c b σ x
    floorTest β t w p (l*n) Y blank (joined x R) (R/32) a i V ∧
    ∀ j, ∀ u v : L → Option G, throughRadius (x j) (4 * R / 5) u →
      throughRadius (x j) (4 * R / 5) v →
      floorTest β t w p l (mixed β Y u v) u (rim (x j) R) (R/32) a i V := by
  intro Y
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  constructor
  · exact trial_floor β t hy hi (joined_free β hr c b σ x sep hi)
      (fun r h ↦ (joint_bridge β hr c b σ x sep (show r < a+(i+1) by omega) hi.le).1)
      hw hw' hp (by positivity) V
  intro j u v hu hv
  have hfree : FreeShell (mixed β Y u v) u (rim (x j) R (a+(i+1))) := by
    have h₁ : (0+1) * (a+(i+1)+1) ≤ R/32 := by omega
    obtain ⟨h₂,h₃⟩ := pair_buffer hr h₁ hu hv
    have he := inclusion (x j) R (Nat.lt_succ_self (a+(i+1)))
    refine ⟨fun b h ↦ (h₃ b (he h)).1,?_⟩
    intro U W h
    apply buffered_miss β R c b σ x h₂ _ U W (fun l hl ↦ h l (fun hl' ↦ hl (he hl')))
    intro l hl m
    by_cases eq : m = j
    · exact (h₃ l hl).2 (x m) (.inl (congrArg x eq))
    exact (h₃ l hl).2 (x m) (.inr (sep m j eq))
  exact trial_floor β t (mixed_cont _ hy u v) hi hfree
    (fun r h ↦ (held_bridge β hr c (b j) (σ j) (x j) hu hv
      (show r < a+(i+1) by omega) hi.le).1) hw hw' hp hl V

/-- Every nonempty wall touches at least one plaquette, even at a join. -/
theorem one_face {B : Finset L} (h : B.Nonempty) :
    1 ≤ (WilsonReturnBand4D.touches B).card := by
  obtain ⟨⟨z,d⟩,hd⟩ := h
  apply Finset.card_pos.mpr
  by_cases he : d < 3
  · refine ⟨(z,⟨(d,3),he⟩),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(z,d),?_,hd⟩⟩
    exact Finset.mem_insert_self _ _
  have hl : (0 : Fin 4) < d := by omega
  refine ⟨(z,⟨(0,d),hl⟩),Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(z,d),?_,hd⟩⟩
  simp [LinkForceSchwingerDyson4D.plaqBoundary]

theorem ratio_large {β P : ℝ} {R : ℕ} (hr : 1 ≤ R)
    (hp : 1 ≤ P * R)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    {B : Finset L} (hb : B.Nonempty) :
    (R:ℝ) ≤ (WilsonReturnBand4D.ratio β B)^2 := by
  have he : P * (R:ℝ)^4 ≤ Real.exp (β * (53899 / 2500)) := by
    rw [Real.exp_neg] at hq
    rw [← div_le_one (Real.exp_pos _),div_eq_mul_inv]
    exact le_trans (le_of_eq (by ring)) hq
  have ht : (R : ℝ) ^ 3 ≤ Real.exp (β * (53899 / 2500)) := by
    exact le_trans (by
      linarith only [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (R : ℝ) ^ 3)]) he
  have hn : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hl := Real.log_le_log (by positivity) ht
  rw [Real.log_pow,Real.log_exp] at hl
  norm_num at hl
  have hc : (1:ℝ) ≤ (WilsonReturnBand4D.touches B).card := by exact_mod_cast one_face hb
  unfold WilsonReturnBand4D.ratio
  rw [sq,← Real.exp_add,← Real.log_le_iff_le_exp hn]
  linarith only [hl,le_abs_self β,abs_nonneg β,mul_le_mul_of_nonneg_left hc (abs_nonneg β)]

/-- Value of the lower bound, with zero credit at fixed or empty walls. -/
def guaranteed (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (e a i : ℕ) (V : Ω) :=
  let B := T (a+(i+1))
  let x := wallSignal β t Y u (T a) V
  if a+(i+1) < e ∧ B.Nonempty then
    (x^2 / (x^2 + 4 * wallEnergy β t Y u B)) / (WilsonReturnBand4D.ratio β B)^2
  else 0

theorem cost_le_loss (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (e a i : ℕ) (V : Ω)
    (w p l : ℝ) (h : a + (i + 1) < e → floorTest β t w p l Y u T e a i V) :
    guaranteed β t Y u T e a i V ≤
      loss β t Y u (fun j ↦ seen T e (a+j)) (passTest β t w p l Y u T a) i V := by
  let v := fasten (seen T e (a+i)) u V
  let f := passTest β t w p l Y u T a i
  have hf : Continuous f := passTest_ct β w p l hc u T a i continuous_const continuous_id'
  have hn : 0 ≤ 1 - average β t Y v f := by
    have hh := ordered_mean β t hc v hf (g := fun _ ↦ 1) continuous_const fun U ↦ min_le_left _ _
    rw [mean_on_fiber β t hc v (fun _ ↦ 1) 1 (fun _ ↦ rfl)] at hh
    exact sub_nonneg.mpr hh
  let B := T (a+(i+1))
  let x := wallSignal β t Y u (T a) V
  have hr : 0 < (WilsonReturnBand4D.ratio β B)^2 := pow_pos (Real.exp_pos _) _
  have hw := wall_nonneg β t hc u B
  unfold guaranteed
  dsimp only
  split
  next he =>
    by_cases hx : x = 0
    · change x^2 / _ / _ ≤ _
      rw [hx,zero_pow (by decide : 2 ≠ 0),zero_div,zero_div]
      exact hn
    have hp : 0 < x^2 + 4 * wallEnergy β t Y u B := by positivity
    rw [div_le_iff₀ hr,div_le_iff₀ hp,mul_comm _ (x^2 + _),
      mul_comm _ ((WilsonReturnBand4D.ratio β B)^2)]
    exact h he.1
  exact hn

/-- Even summing all of these guaranteed contributions cannot pay
the exponential threshold on the physical schedule. -/
theorem sum_ceiling (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (e a k : ℕ) (V : Ω)
    {P : ℝ} {R : ℕ} (hr : 128 ≤ R) (hk : k ≤ R) (hp : 1 ≤ P * R)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1) :
    (∑ i ∈ Finset.range k, guaranteed β t Y u T e a i V) ≤ 1 ∧ 1 < 6 * Real.log R := by
  have hR : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hi (i) : guaranteed β t Y u T e a i V ≤ 1/R := by
    unfold guaranteed
    dsimp only
    split
    next h =>
      have hr' := ratio_large (by omega : 1 ≤ R) hp hq h.2
      refine div_le_div₀ zero_le_one ?_ hR hr'
      have he := wall_nonneg β t hc u (T (a+(i+1)))
      exact div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)
    positivity
  constructor
  · refine (Finset.sum_le_sum (s := Finset.range k) (fun i _ ↦ hi i)).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_one hR]
    exact_mod_cast hk
  have hh : 1 < Real.log R := (Real.lt_log_iff_exp_lt hR).mpr
    (Real.exp_one_lt_three.trans (by exact_mod_cast (show 3 < R by omega)))
  linarith only [hh]

theorem full_trial_sum (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (e a k : ℕ) (V : Ω)
    (w p l : ℝ) (h : ∀ i < k, a + (i + 1) < e → floorTest β t w p l Y u T e a i V) :
    (∑ i ∈ Finset.range k, guaranteed β t Y u T e a i V) ≤
      bandLoss β t w p l Y u T e a k V :=
  Finset.sum_le_sum fun i hi ↦ cost_le_loss β t hc u T e a i V w p l (h i (Finset.mem_range.mp hi))

/-- On a positive deficit every genuinely new, nonterminal trial
earns a strictly positive amount. The radius is kept explicit. -/
theorem strict_credit (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) {e a k : ℕ} (hk : a + k ≤ e)
    {w p l : ℝ} (hw : 0 < w) (hp : 0 < p) (hl : 0 ≤ l)
    {V : Ω} (hu : 0 < unpaid β t w p l Y u T e a k V)
    {i : ℕ} (hi : i < k) (he : a + (i + 1) < e) :
    0 < guaranteed β t Y u T e a i V := by
  obtain ⟨d,_,hd⟩ := unpaid_support β t hc u T hk hw hp hl hu
  have ha : wallSignal β t Y u (T a) V ≠ 0 := by
    have h := (hd 0 (Nat.zero_le k)).2.1
    simp only [pathAt,Nat.add_zero] at h
    exact right_ne_zero_of_mul h.ne'
  have hb : (T (a+(i+1))).Nonempty := by
    by_contra hn
    have h := (hd (i+1) hi).2.1
    let B := T (a+(i+1))
    have eq (W : Ω) : wallSignal β t Y u B W = wallSignal β t Y u B V :=
      free_read β t Y u B _ _ fun b h ↦ (hn ⟨b,h⟩).elim
    have hz : wallSignal β t Y u B V = 0 :=
      (mean_on_fiber β t hc u _ _ (fun U ↦ eq (fill u U))).symm.trans (signal_zero β t hc u B)
    change 0 < d * wallSignal β t Y u B V at h
    rw [hz,mul_zero] at h
    exact (lt_irrefl _) h
  have h' := wall_nonneg β t hc u (T (a+(i+1)))
  unfold guaranteed
  dsimp only
  rw [ite_eq_left ⟨he,hb⟩]
  unfold WilsonReturnBand4D.ratio
  positivity

/-- On the joined and full pinned mixed laws with separate block
thresholds. The sum includes the last boundary with zero credit. -/
theorem both_sums (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (a k : ℕ)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : 0 < p) (hl : 0 ≤ l)
    (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (V : Ω) :
    let Y := source β R c b σ x
    let S := fun Z u T z ↦ (∑ i ∈ Finset.range k, guaranteed β t Z u T (R/32) a i V) ≤
      bandLoss β t w p z Z u T (R/32) a k V
    S Y blank (joined x R) (l*n) ∧
    ∀ j, ∀ u v : L → Option G, throughRadius (x j) (4 * R / 5) u →
      throughRadius (x j) (4 * R / 5) v →
      S (mixed β Y u v) u (rim (x j) R) l := by
  intro Y S
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  constructor
  · exact full_trial_sum β t hy _ _ _ _ _ _ _ _ _ fun i _ hi ↦
      (both_trials β t hr hi hw hw' hp hl c b σ x sep V).1
  intro j u v hu hv
  exact full_trial_sum β t (mixed_cont β hy u v) _ _ _ _ _ _ _ _ _ fun i _ hi ↦
    (both_trials β t hr hi hw hw' hp hl c b σ x sep V).2 j u v hu hv

/-- The physical schedule makes this particular floor too small.
This does not upper bound the actual loss. -/
theorem physical_ceiling {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * slopeC ≤ b₀) (hd : ∀ m, -slopeC ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) {P : ℝ} (hP : 0 < P) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := sched b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    ∀ (Y : (Link4D (cube4 M₂) → G) → ℝ), Continuous Y →
      ∀ (u : Link4D (cube4 M₂) → Option G) (T : ℕ → Finset (Link4D (cube4 M₂)))
        (t : ℝ) (e a k : ℕ), k ≤ R → ∀ V,
        (∑ i ∈ Finset.range k, guaranteed β t Y u T e a i V) ≤ 1 ∧ 1 < 6 * Real.log R := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1 / P)
  filter_upwards [physical_price (M₁ := M₁) hℓ hδ hb hd hP zero_lt_one,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (r+130)] with m hp hx hm
  intro R β M₂ Y hc u T t e a k hk V
  have hbnd : m + R / 2 ≤ R + 2 := hx.2.1
  have hR : 128 ≤ R := by omega
  have hpR : 1 ≤ P * R := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hP).mp hr).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show r ≤ R by omega)) hP.le)
  exact sum_ceiling β t hc u T e a k V hR hk hpR (hp _ (by positivity) le_rfl)

end
end Aperanton.WilsonBandFloor4D
