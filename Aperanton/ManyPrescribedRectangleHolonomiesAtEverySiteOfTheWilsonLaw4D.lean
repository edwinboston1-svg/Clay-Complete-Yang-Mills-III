import Aperanton.TotalVariationUnderTranslationOfTheWilsonAction4D
import Aperanton.Su2ToronEaterAdjointRigidityAndAntiperiodicGap4D

/-!
# Many rectangular holonomies in fixed open sets at every Wilson site

All rectangles at a site share a complete side. On the rectangle of
height r use only the far long side, which does not occur on any of
the shorter rectangles. The conditional Haar estimate on this side
therefore multiplies the exponential moment of the preceding tests.

For any continuous nonnegative test positive somewhere on SU(2), its
sum over the rectangles is bounded below by a positive multiple of
the number of rectangles at every site. For C j rectangles we can
choose C for any prescribed exponential decay of the failure probability.
For j² rectangles the bound is exp (−rate j² / 2). Neither estimate
requires the test to be a class function.
-/

noncomputable section

open MeasureTheory Filter Topology Set Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2RotationVariance
open Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D
open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D
open Aperanton.TotalVariationUnderTranslationOfTheWilsonAction4D
  (integrate ensemble probability)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.ACommonEnergyWindowForTheTwoWilsonBoxes4D (volume_half volume_full)
open Aperanton.ExcludingTheNearFlatTailOfTheWilsonComparison4D (long_side)

namespace Aperanton.ManyPrescribedRectangleHolonomiesAtEverySiteOfTheWilsonLaw4D

local notation "G" => SU2Group
local notation "μ₀" => probHaar G

section Geometry

variable {N : Fin 4 → ℕ}
local notation "X" => field N
local notation "S" => Site4D N

def up (x : S) (m : ℕ) (U : X) := axisPathHolonomy U 1 m x

def back (x : S) (b m : ℕ) (U : X) :=
  (axisPathHolonomy U 0 b x * up (iterShiftSite 0 b x) m U)⁻¹

def rectangle (x : S) (b m : ℕ) (U : X) :=
  up x m U * axisPathHolonomy U 0 b (iterShiftSite 1 m x) * back x b m U

theorem up_cont (x : S) (m : ℕ) : Continuous (up x m) := path_cont 1 x m

theorem back_cont (x : S) (b m : ℕ) : Continuous (back x b m) :=
  ((path_cont 0 x b).mul (up_cont _ _)).inv

theorem rectangle_cont (x : S) (b m : ℕ) : Continuous (rectangle x b m) :=
  ((up_cont x m).mul (path_cont _ _ _)).mul (back_cont _ _ _)

theorem corner (x : S) (b m : ℕ) :
    iterShiftSite 0 b (iterShiftSite 1 m x) =
      iterShiftSite 1 m (iterShiftSite 0 b x) := by
  funext i
  by_cases h : i = 0
  · subst i
    rw [iterShiftSite_self, iterShiftSite_of_ne (by decide : (0 : Fin 4) ≠ 1),
      iterShiftSite_of_ne (by decide : (0 : Fin 4) ≠ 1), iterShiftSite_self]
  by_cases h' : i = 1
  · subst i
    rw [iterShiftSite_of_ne (by decide : (1 : Fin 4) ≠ 0), iterShiftSite_self,
      iterShiftSite_self, iterShiftSite_of_ne (by decide : (1 : Fin 4) ≠ 0)]
  simp only [iterShiftSite_of_ne h, iterShiftSite_of_ne h']

theorem rectangle_gauge (x : S) (b m : ℕ) (U : X) (γ : S → G) :
    rectangle x b m (gaugeTransform4D γ U) =
      γ x * rectangle x b m U * (γ x)⁻¹ := by
  unfold rectangle back up
  simp only [axisPathHolonomy_gaugeTransform4D, corner]
  group

def upperLink (x : S) (m r : ℕ) := wire 0 (iterShiftSite 1 m x) r

theorem up_update (x y : S) (h m r : ℕ) (U : X) (z : G) :
    up y h (Function.update U (upperLink x m r) z) = up y h U := by
  apply path_congr
  intro a _
  apply Function.update_of_ne
  exact fun he ↦ (by decide : (1 : Fin 4) ≠ 0) (congrArg Prod.snd he)

theorem horizontal_update (x : S) {h m : ℕ} (hm : m < N 1) (hh : h < m)
    (b r : ℕ) (U : X) (z : G) :
    axisPathHolonomy (Function.update U (upperLink x m r) z) 0 b (iterShiftSite 1 h x) =
      axisPathHolonomy U 0 b (iterShiftSite 1 h x) := by
  apply path_congr
  intro a _
  apply Function.update_of_ne
  intro he
  have hu := congrArg (fun e : Link4D N ↦ e.1 1) he
  simp only [upperLink, wire, iterShiftSite_of_ne (by decide : (1 : Fin 4) ≠ 0)] at hu
  exact wire_separate 1 x (hh.trans hm) hm hh.ne hu

theorem back_update (x : S) {m : ℕ} (hm : m < N 1) (hh : 0 < m)
    (b h r : ℕ) (U : X) (z : G) :
    back x b h (Function.update U (upperLink x m r) z) = back x b h U := by
  have he := horizontal_update x hm hh b r U z
  simp only [iterShiftSite] at he
  rw [back, back, he, up_update]

theorem rectangle_update (x : S) {h m : ℕ} (hm : m < N 1) (hh : h < m)
    (b r : ℕ) (U : X) (z : G) :
    rectangle x b h (Function.update U (upperLink x m r) z) = rectangle x b h U := by
  rw [rectangle, rectangle, up_update, horizontal_update x hm hh,
    back_update x hm (Nat.zero_lt_of_lt hh)]

def tally (x : S) (b n : ℕ) (f : G → ℝ) (U : X) :=
  ∑ i ∈ Finset.range n, f (rectangle x b (i + 1) U)

theorem tally_cont (x : S) (b n : ℕ) {f : G → ℝ} (hf : Continuous f) :
    Continuous (tally x b n f) :=
  continuous_finsetSum _ (fun _ _ ↦ hf.comp (rectangle_cont _ _ _))

theorem tally_update (x : S) {n : ℕ} (hn : n + 1 < N 1)
    (b r : ℕ) (f : G → ℝ) (U : X) (z : G) :
    tally x b n f (Function.update U (upperLink x (n + 1) r) z) = tally x b n f U := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [rectangle_update x hn (Nat.succ_lt_succ (Finset.mem_range.mp hi))]

end Geometry

section Moment

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => field N
local notation "S" => Site4D N

def gain (f : G → ℝ) (g : G) := 1 - Real.exp (-f g)

def rate (f : G → ℝ) := (∫ z, gain f z ∂μ₀) / 4

theorem gain_cont {f : G → ℝ} (hf : Continuous f) : Continuous (gain f) :=
  continuous_const.sub (Real.continuous_exp.comp hf.neg)

theorem gain_nonneg {f : G → ℝ} (hn : ∀ z, 0 ≤ f z) (z : G) : 0 ≤ gain f z :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hn _)))

theorem rate_pos {f : G → ℝ} (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (hp : ∃ z, 0 < f z) : 0 < rate f := by
  apply div_pos _ (by norm_num)
  refine (integral_pos_iff_support_of_nonneg (gain_nonneg hn)
    ((gain_cont hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr ?_
  obtain ⟨z, hz⟩ := hp
  have h : 0 < gain f z :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz))
  exact (gain_cont hf).isOpen_support.measure_pos μ₀ ⟨z, h.ne'⟩

theorem integral_gain (f : G → ℝ) (A B : G) :
    (∫ z, gain f (A * z * B) ∂μ₀) = 4 * rate f := by
  have he := integral_mul_left_eq_self (μ := μ₀) (fun w ↦ gain f (w * B)) A
  rw [he, integral_mul_right_eq_self]
  unfold rate
  ring

def damp (x : S) (b n : ℕ) (f : G → ℝ) (U : X) := Real.exp (-tally x b n f U)

omit [∀ i, NeZero (N i)] in
theorem damp_cont (x : S) (b n : ℕ) {f : G → ℝ} (hf : Continuous f) :
    Continuous (damp x b n f) := Real.continuous_exp.comp (tally_cont _ _ _ hf).neg

omit [∀ i, NeZero (N i)] in
theorem damp_diff (x : S) (b n : ℕ) (f : G → ℝ) (U : X) :
    damp x b n f U - damp x b (n + 1) f U =
      damp x b n f U * gain f (rectangle x b (n + 1) U) := by
  simp only [damp, tally, gain, Finset.sum_range_succ, neg_add, Real.exp_add]
  ring

private lemma cint {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [CompactSpace Y]
    [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → ℝ} (hf : Continuous f) :
    Integrable f ν := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem line_minor (hn : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hk : 768 * t ≤ (2 : ℝ) ^ k) (hb : 2 ^ k ≤ N 0) (x : S)
    {F : X → G → ℝ} (hc : Continuous (Function.uncurry F))
    (he : Outside 0 x (2 ^ k) F) (hp : ∀ U z, 0 ≤ F U z) :
    av t N (fun U ↦ ∫ z, (1 / 2 : ℝ) * F U z ∂μ₀) ≤
      av t N (fun U ↦ F U (axisPathHolonomy U 0 (2 ^ k) x)) := by
  have hw := line_identity t 0 x hb hc he
  have h₀ : Continuous (fun U ↦ ∫ z, (1 / 2 : ℝ) * F U z ∂μ₀) :=
    continuous_integral_compact μ₀ _ (continuous_const.mul hc)
  have h₁ : Continuous (fun U ↦ ∫ z, lineDensity t 0 x k U z * F U z ∂μ₀) :=
    continuous_integral_compact μ₀ _ ((line_cont t 0 x k).mul hc)
  refine le_trans (av_mono t h₀ h₁ ?_) hw.symm.le
  intro U
  have hf : Continuous (F U) := hc.comp (continuous_const.prodMk continuous_id')
  refine integral_mono (cint (continuous_const.mul hf))
    (cint ((line_density t 0 x k U).cont.mul hf)) ?_
  intro z
  have hu := (abs_le.mp (line_decay t 0 x hn ht hk 0 U z)).1
  rw [Nat.add_zero, pow_zero, pow_one] at hu
  exact mul_le_mul_of_nonneg_right (by linarith only [hu]) (hp U z)

theorem one_more (hn : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 ≤ t) {k n : ℕ}
    (hk : 768 * t ≤ (2 : ℝ) ^ k) (hb : 2 ^ k ≤ N 0) (hm : n + 1 < N 1)
    (x : S) {f : G → ℝ} (hf : Continuous f) (hp : ∀ z, 0 ≤ f z) :
    av t N (damp x (2 ^ k) (n + 1) f) ≤
      Real.exp (-(2 * rate f)) * av t N (damp x (2 ^ k) n f) := by
  let b := 2 ^ k
  let F := fun (U : X) (z : G) ↦ damp x b n f U *
    gain f (up x (n + 1) U * z * back x b (n + 1) U)
  have hc : Continuous (Function.uncurry F) :=
    ((damp_cont x b n hf).comp continuous_fst).mul ((gain_cont hf).comp
      ((((up_cont x (n + 1)).comp continuous_fst).mul continuous_snd).mul
        ((back_cont x b (n + 1)).comp continuous_fst)))
  have he : Outside 0 (iterShiftSite 1 (n + 1) x) b F := by
    intro r _ U z
    funext y
    change F (Function.update U (upperLink x (n + 1) r) z) y = F U y
    unfold F damp
    rw [tally_update x hm, up_update, back_update x hm (by omega)]
  have h₀ := line_minor hn ht hk hb _ hc he
    (fun U z ↦ mul_nonneg (Real.exp_pos _).le (gain_nonneg hp _))
  have h₁ (U : X) : (∫ z, (1 / 2 : ℝ) * F U z ∂μ₀) = 2 * rate f * damp x b n f U := by
    unfold F
    rw [integral_const_mul, integral_const_mul, integral_gain]
    ring
  have h₂ (U : X) : F U (axisPathHolonomy U 0 b (iterShiftSite 1 (n + 1) x)) =
      damp x b n f U - damp x b (n + 1) f U := (damp_diff _ _ _ _ _).symm
  change av t N _ ≤ av t N
    (fun U ↦ F U (axisPathHolonomy U 0 b (iterShiftSite 1 (n + 1) x))) at h₀
  simp_rw [h₁, h₂] at h₀
  rw [av_mul, av_sub t (damp_cont _ _ _ hf) (damp_cont _ _ _ hf)] at h₀
  have h₃ : 0 ≤ av t N (damp x b n f) := by
    rw [← integrate]
    exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
  change av t N (damp x b (n + 1) f) ≤ _ * av t N (damp x b n f)
  linarith only [h₀, mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2 * rate f))) h₃]

theorem many (hn : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 ≤ t) {k n : ℕ}
    (hk : 768 * t ≤ (2 : ℝ) ^ k) (hb : 2 ^ k ≤ N 0) (hm : n < N 1)
    (x : S) {f : G → ℝ} (hf : Continuous f) (hp : ∀ z, 0 ≤ f z) :
    av t N (damp x (2 ^ k) n f) ≤ Real.exp (-(2 * rate f) * n) := by
  induction n with
  | zero =>
    have h : damp x (2 ^ k) 0 f = fun _ ↦ 1 := by funext; simp [damp, tally]
    simp [h, av_const]
  | succ n ih =>
    refine (one_more hn ht hk hb hm x hf hp).trans ?_
    rw [Nat.cast_succ, mul_add, mul_one, add_comm, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le

end Moment

section Probability

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => field N
local notation "S" => Site4D N

def thin (x : S) (b n : ℕ) (f : G → ℝ) :=
  {U : X | tally x b n f U < rate f * n}

def missed (N : Fin 4 → ℕ) (b n : ℕ) (f : G → ℝ) := ⋃ x : Site4D N, thin x b n f

theorem thin_measurable (x : S) (b n : ℕ) {f : G → ℝ} (hf : Continuous f) :
    MeasurableSet (thin x b n f) :=
  (isOpen_lt (tally_cont _ _ _ hf) continuous_const).measurableSet

theorem missed_measurable (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (b n : ℕ) {f : G → ℝ}
    (hf : Continuous f) : MeasurableSet (missed N b n f) :=
  MeasurableSet.iUnion fun _ ↦ thin_measurable _ _ _ hf

omit [∀ i, NeZero (N i)] in
theorem ample {b n : ℕ} {f : G → ℝ} {U : X} (h : U ∉ missed N b n f) (x : S) :
    rate f * n ≤ tally x b n f U :=
  le_of_not_gt fun hh ↦ h (Set.mem_iUnion.mpr ⟨x, hh⟩)

theorem thin_bound (hn : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 ≤ t) {k n : ℕ}
    (hk : 768 * t ≤ (2 : ℝ) ^ k) (hb : 2 ^ k ≤ N 0) (hm : n < N 1)
    (x : S) {f : G → ℝ} (hf : Continuous f) (hp : ∀ z, 0 ≤ f z) :
    (ensemble N t).real (thin x (2 ^ k) n f) ≤ Real.exp (-rate f * n) := by
  let _ := probability N t
  let B := thin x (2 ^ k) n f
  have hi : Integrable (damp x (2 ^ k) n f) (ensemble N t) := cint (damp_cont _ _ _ hf)
  have h : (ensemble N t).real B * Real.exp (-rate f * n) ≤
      ∫ U, damp x (2 ^ k) n f U ∂ensemble N t := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine (setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn
      (thin_measurable x _ n hf) ?_).trans
      (setIntegral_le_integral hi (Eventually.of_forall (fun _ ↦ (Real.exp_pos _).le)))
    intro U hu
    change tally x (2 ^ k) n f U < rate f * n at hu
    unfold damp
    apply Real.exp_le_exp.mpr
    linarith only [hu]
  rw [integrate] at h
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-rate f * n))
  rw [← Real.exp_add, show -rate f * n + -rate f * n = -(2 * rate f) * n by ring]
  exact h.trans (many hn ht hk hb hm x hf hp)

theorem missed_bound (hn : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 ≤ t) {k n : ℕ}
    (hk : 768 * t ≤ (2 : ℝ) ^ k) (hb : 2 ^ k ≤ N 0) (hm : n < N 1)
    {f : G → ℝ} (hf : Continuous f) (hp : ∀ z, 0 ≤ f z) :
    (ensemble N t).real (missed N (2 ^ k) n f) ≤ sites N * Real.exp (-rate f * n) := by
  let _ := probability N t
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum (fun x _ ↦ thin_bound hn ht hk hb hm x hf hp)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Probability

section Boxes

open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (band_bound)

def lengthIndex (j : ℕ) := Nat.log 2 (256 * j)
def reach (j : ℕ) := 2 ^ lengthIndex j

theorem reach_le {j : ℕ} (hj : 120 ≤ j) : reach j ≤ 256 * j :=
  Nat.pow_log_le_self _ (by omega)

theorem reach_ge {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) :
    768 * t ≤ (2 : ℝ) ^ lengthIndex j := by
  have hh : 256 * j < 2 ^ (lengthIndex j + 1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hh
  have he : 128 * (j : ℝ) ≤ 2 ^ lengthIndex j := by
    exact_mod_cast (show 128 * j ≤ 2 ^ lengthIndex j by omega)
  linarith only [he, (band_bound hj ht).2, Nat.cast_nonneg (α := ℝ) j]

def Fits (j : ℕ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :=
  (∀ i, 8192 * (6 * j) ^ 2 ≤ N i) ∧ sites N ≤ Real.exp (9 * j)

theorem both_fit (M : ℕ) [NeZero M] :
    ∀ᶠ j : ℕ in atTop, Fits j (boxHalf4D (2 ^ j * M)) ∧ Fits j (boxFull4D (2 ^ j * M)) := by
  filter_upwards [eventually_ge_atTop 120, eventually_ge_atTop M] with j hj hm
  have h₀ := long_side M hj
  have h₁ := h₀.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  have ha : (2 : ℝ) ^ j ≤ Real.exp j := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (show 2 ≤ Real.exp 1 by linarith only [Real.add_one_le_exp 1]) j
  have h₂ : (120 : ℝ) ≤ j := by exact_mod_cast hj
  have hm' : (M : ℝ) ≤ j := by exact_mod_cast hm
  have hb : (M : ℝ) ≤ Real.exp j := by linarith only [hm', Real.add_one_le_exp j]
  have hc : (16 : ℝ) ≤ Real.exp j := by linarith only [h₂, Real.add_one_le_exp j]
  have hu : 16 * (↑(2 ^ j * M : ℕ) : ℝ) ^ 4 ≤ Real.exp (9 * j) := by
    push_cast
    calc
      _ ≤ Real.exp j * (Real.exp j * Real.exp j) ^ 4 := by gcongr
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
        push_cast
        congr 1
        ring
  constructor
  · refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact h₀
      all_goals exact h₁
    · rw [volume_half]
      exact (mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 16) (by positivity)).trans hu
  · refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> exact h₁
    · rwa [volume_full]

theorem enough (R : ℝ) (C : ℕ) {f : G → ℝ} (hf : Continuous f) (hp : ∀ z, 0 ≤ f z)
    (hc : R + 9 ≤ rate f * C) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)], Fits j N →
      (ensemble N t).real (missed N (reach j) (C * j) f) ≤ Real.exp (-R * j) := by
  filter_upwards [eventually_ge_atTop 120, eventually_ge_atTop C] with j hj hC
  intro t ht N _ hn
  have hn' (i : Fin 4) : 2 ≤ N i := le_trans (by nlinarith) (hn.1 i)
  have hb : reach j ≤ N 0 := (reach_le hj).trans (le_trans (by nlinarith) (hn.1 0))
  have hm : C * j < N 1 := lt_of_lt_of_le (by nlinarith) (hn.1 1)
  refine (missed_bound hn' (band_bound hj ht).1.le (reach_ge hj ht) hb hm hf hp).trans ?_
  refine (mul_le_mul_of_nonneg_right hn.2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) j)]

theorem frequent (R : ℝ) {f : G → ℝ} (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (hp : ∃ z, 0 < f z) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j,
      ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)], Fits j N →
        (ensemble N t).real (missed N (reach j) (C * j) f) ≤ Real.exp (-R * j) := by
  have hr := rate_pos hf hn hp
  obtain ⟨c, hc⟩ := exists_nat_ge ((R + 9) / rate f)
  refine ⟨c + 1, by omega, enough R _ hf hn ?_⟩
  have h := (div_le_iff₀ hr).mp hc
  push_cast
  linarith only [h, hr]

theorem quadratic {f : G → ℝ} (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (hp : ∃ z, 0 < f z) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)], Fits j N →
      (ensemble N t).real (missed N (reach j) (j ^ 2) f) ≤
        Real.exp (-(rate f / 2) * (j : ℝ) ^ 2) := by
  have hr := rate_pos hf hn hp
  obtain ⟨c, hc⟩ := exists_nat_ge (18 / rate f)
  filter_upwards [eventually_ge_atTop 120, eventually_ge_atTop c] with j hj hj'
  intro t ht N _ hN
  have hn' (i : Fin 4) : 2 ≤ N i := le_trans (by nlinarith) (hN.1 i)
  have hb : reach j ≤ N 0 := (reach_le hj).trans (le_trans (by nlinarith) (hN.1 0))
  have hm : j ^ 2 < N 1 := lt_of_lt_of_le (by nlinarith) (hN.1 1)
  refine (missed_bound hn' (band_bound hj ht).1.le (reach_ge hj ht) hb hm hf hn).trans ?_
  refine (mul_le_mul_of_nonneg_right hN.2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_pow]
  have h := (div_le_iff₀ hr).mp (hc.trans (Nat.cast_le.mpr hj'))
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) j)]

end Boxes

end Aperanton.ManyPrescribedRectangleHolonomiesAtEverySiteOfTheWilsonLaw4D
