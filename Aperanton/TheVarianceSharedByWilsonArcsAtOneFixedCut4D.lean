/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.TheConditionalVarianceInsideTheSignedWilsonArcExcess4D

/-!
# Variance common to all arcs with a fixed first cut

Let d be the density shift at the first cut, D the shift at both cuts.
The two slab row energies give d exactly. The squared capture of the
pinned row gives (1 + d)² ≤ exp(a). In particular d < a throughout
the cold test. Both shifts have mean zero on the short circle.

Let m be the minimum conditional variance over both cuts. With the
first cut fixed at x, the additional variance present for every second
cut, in charge units, is R = u (min_y V(x,y) − m). Take the largest
g in [0,R] satisfying −d g ≤ a − d. This removes all of R unless
−d (R − 1) > a. The change of measure costs at most a in the mean.

Retain the original two-cut multiplier l. Since l (u m + g) lies
between zero and √a, the correction to the preceding comparison costs
at most a/2. The resulting inequality retains both reflection terms
and the original pinned square.
-/

namespace Aperanton.WilsonCutRows

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D Aperanton.LayerReflectionForm4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.SlabTwoSliceReduction4D Aperanton.WilsonPinnedArcs
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
  (energy energy_pos rows_cont pinned pinned_eq capture_square)
open Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D
  (contrast_integral integral_cuts circle circle_pos closed_square axisLoss)
open Aperanton.TraceRung (slice4 kernel_box_facts)
open Aperanton.WilsonCutVariance
open private read delta_cont arc_ct from
  Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D

noncomputable section
set_option autoImplicit false
local notation "G" => SU2Group
local notation "W" => su2GaugeCarrier
local notation "χ" => charPlaq G su2FundRep
local notation "A" => swapDefect4D G χ
local notation "E" => ymExpect4D G χ
variable (N : ℕ) [NeZero N]
local notation "M" => slice4 N
local notation "H" => (2 * N)
local notation "L" => (2 * H)
local notation "P" => cons4 H M
local notation "Ω" => (Link4D P → G)
local notation "Ξ" => (Link3D M → G)
local notation "μ" => sliceHaar3D G M
local notation "i₀" => (N - 1)
local notation "i₁" => (i₀ + i₀ + 1)
local notation "slabs" => (fun b : ℝ ↦ wilsonSlab W b M)
local notation "Z" => (fun b : ℝ ↦ circle W b M)

def leftCut (U : Ω) : Ξ := sliceAt (0 : ZMod H) U

private theorem periods : H = i₀ + i₀ + 1 + 1 ∧ L = i₁ + i₁ + 1 + 1 := by
  have := NeZero.pos N
  omega

def row (t : ℝ) (i : ℕ) (x : Ξ) := energy μ (slabs t i x)

theorem row_pos (t : ℝ) (i : ℕ) (x : Ξ) : 0 < row N t i x := by
  have hc := wilsonLayer_continuous W t M
  have hb : Continuous (Function.uncurry (slabs t i)) := continuous_slab μ hc i
  exact energy_pos μ (hb.comp (continuous_const.prodMk continuous_id))
    (slab_pos μ hc (wilsonLayer_pos W t M) i x)

theorem row_cont (t : ℝ) (i : ℕ) : Continuous (row N t i) :=
  rows_cont μ (continuous_slab μ (wilsonLayer_continuous W t M) i)

/-- Relative change of the first marginal on going around twice. -/
def shift (t : ℝ) (x : Ξ) := Z t H / Z t L * (row N t i₁ x / row N t i₀ x) - 1

theorem shift_cont (t : ℝ) : Continuous (shift N t) :=
  (continuous_const.mul ((row_cont N t i₁).div (row_cont N t i₀)
    (fun x ↦ (row_pos N t i₀ x).ne'))).sub continuous_const

private theorem ratio {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) :
    Z t H ^ 2 / Z t L = Real.exp a := by
  rw [(kernel_box_facts G su2FundRep ht N).1] at he
  change axisLoss W t M H = a at he
  rw [← he, axisLoss, Real.exp_sub, two_mul (Real.log _), Real.exp_add,
    Real.exp_log (circle_pos W t M H), Real.exp_log (circle_pos W t M L), sq]

theorem shift_square {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) (x : Ξ) :
    (1 + shift N t x) ^ 2 ≤ Real.exp a := by
  have hc := wilsonLayer_continuous W t M
  have hb : Continuous (Function.uncurry (slabs t i₀)) := continuous_slab μ hc i₀
  have hs (x y : Ξ) : slabs t i₀ x y = slabs t i₀ y x :=
    slab_symm μ hc (wilsonLayer_symm W t M) i₀ x y
  have hj : joinSlabs μ (slabs t i₀) (slabs t i₀) = slabs t i₁ := join_slab μ hc i₀ i₀
  have h := capture_square μ hb (slab_pos μ hc (wilsonLayer_pos W t M) i₀) hs
    (f := slabs t i₀ x) (hb.comp (continuous_const.prodMk continuous_id))
  have hz : mass μ (slabs t i₀) = Z t H := (closed_square W t M i₀ H (periods N).1).symm
  have hw : mass μ (slabs t i₁) = Z t L := (closed_square W t M i₁ L (periods N).2).symm
  rw [← pinned_eq μ hs x, pinned, hj, hz, hw] at h
  change (row N t i₁ x / (Z t H * row N t i₀ x)) ^ 2 ≤ Z t L / Z t H ^ 2 at h
  have hp := circle_pos W t M H
  have hq := circle_pos W t M L
  have hr := row_pos N t i₀ x
  rw [← ratio N ht he, shift, add_comm 1, sub_add_cancel]
  field_simp at h ⊢
  nlinarith only [h]

theorem shift_lt {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a)
    (ha : 0 < a) (ha' : a ≤ 1 / 80) (x : Ξ) : shift N t x < a := by
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hl
  have h := shift_square N ht he x
  have hb : 0 < a * (1 - a - a ^ 2) :=
    mul_pos ha (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha')])
  by_contra! hn
  have hm : (1 + a) ^ 2 ≤ Real.exp a := (pow_le_pow_left₀ (by positivity)
    (add_le_add_right hn 1) 2).trans h
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ -a + 1 by linarith), hl, hb]

private theorem row_integral (t : ℝ) (i k : ℕ) [NeZero k] (hk : k = i + i + 1 + 1)
    {g : Ξ → ℝ} (hg : Continuous g) :
    E t (cons4 k M) (fun U ↦ g (sliceAt (0 : ZMod k) U)) =
      (∫ x : Ξ, row N t i x * g x ∂μ) / Z t k := by
  have h := integral_cuts W t M i k hk (F := fun p ↦ g p.1) (hg.comp continuous_fst)
  have hc : Continuous (Function.uncurry (slabs t i)) :=
    continuous_slab μ (wilsonLayer_continuous W t M) i
  have hi : Integrable (fun p : Ξ × Ξ ↦ slabs t i p.1 p.2 ^ 2 * g p.1) ((μ).prod μ) :=
    integrable_of_continuous_compact _ ((hc.pow 2).mul (hg.comp continuous_fst))
  refine h.trans ?_
  rw [integral_prod _ hi]
  simp_rw [integral_mul_const]
  rfl

theorem marginal (t : ℝ) {g : Ξ → ℝ} (hg : Continuous g) :
    E t P (fun U ↦ delta N t U * g (leftCut N U)) =
      E t P (fun U ↦ shift N t (leftCut N U) * g (leftCut N U)) := by
  have h := contrast_integral W t M i₀ H (periods N).1
    (F := fun p ↦ g p.1) (hg.comp continuous_fst)
  refine h.trans ?_
  change E t (cons4 L M) (fun U ↦ g (sliceAt (0 : ZMod L) U)) -
    E t P (fun U ↦ g (leftCut N U)) = _
  refine (congrArg₂ (· - ·) (row_integral N t i₁ L (periods N).2 hg)
    (row_integral N t i₀ H (periods N).1 hg)).trans ?_
  refine Eq.trans ?_ (row_integral N t i₀ H (periods N).1 (g := fun x ↦ shift N t x * g x)
    ((shift_cont N t).mul hg)).symm
  have hi : Integrable (fun x ↦ Z t H / Z t L * (row N t i₁ x * g x)) μ :=
    integrable_of_continuous_compact _ (continuous_const.mul ((row_cont N t i₁).mul hg))
  have hj : Integrable (fun x ↦ row N t i₀ x * g x) μ :=
    integrable_of_continuous_compact _ ((row_cont N t i₀).mul hg)
  have hq : ∀ x, row N t i₀ x * (shift N t x * g x) =
      Z t H / Z t L * (row N t i₁ x * g x) - row N t i₀ x * g x := by
    intro x
    have hp := row_pos N t i₀ x
    unfold shift
    field_simp
  simp_rw [hq]
  rw [integral_sub hi hj, integral_const_mul]
  have h₁ := circle_pos W t M H
  have h₂ := circle_pos W t M L
  field_simp

theorem shift_mean (t : ℝ) : E t P (fun U ↦ shift N t (leftCut N U)) = 0 := by
  have h := marginal N t (g := fun _ ↦ 1) continuous_const
  simp only [mul_one, delta_mean] at h
  exact h.symm

/-- Portion of a row of size r removable against the marginal shift d. -/
def remove (a d r : ℝ) := (a - d) / max (a - d) (-d * r) * r

theorem remove_bounds {a d r : ℝ} (hd : d < a) (hr : 0 ≤ r) :
    0 ≤ remove a d r ∧ remove a d r ≤ r ∧ -d * remove a d r ≤ a - d := by
  have hp := sub_pos.mpr hd
  have hl := le_max_left (a - d) (-d * r)
  have hm := hp.trans_le hl
  unfold remove
  refine ⟨by positivity, mul_le_of_le_one_left hr ((div_le_one hm).mpr hl), ?_⟩
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_right (a - d) (-d * r))
    (div_nonneg hp.le hm.le)).trans_eq (div_mul_cancel₀ _ hm.ne')

theorem remove_eq_iff {a d r : ℝ} (hd : d < a) (hr : 0 ≤ r) :
    remove a d r = r ↔ -d * (r - 1) ≤ a := by
  have hp := sub_pos.mpr hd
  have hm := hp.trans_le (le_max_left (a - d) (-d * r))
  rcases hr.eq_or_lt with h|h
  · subst r
    simp [remove, hd.le]
  rw [remove, mul_eq_right₀ h.ne', div_eq_one_iff_eq hm.ne', eq_comm, max_eq_left_iff]
  constructor <;> intro hle <;> linarith only [hle]

local notation "ø" => (fun _ : Ξ ↦ (0 : ℝ))
local notation "V" => (fun t ↦ arcVar N t (centre N t))

private theorem var_ct (t : ℝ) : Continuous (Function.uncurry (V t)) := by
  have hc := continuous_charPlaq G su2FundRep
  have hf := arc_ct N t (centre N t) H 0
  have hv : Continuous (fun p : Ξ × Ξ ↦ face N t (centre N t) p.1 p.2) :=
    continuous_slabTwoSliceFn G hc t (0 : ZMod H) N hf
  exact (continuous_slabTwoSliceFn G hc t (0 : ZMod H) N (hf.pow 2)).sub (hv.pow 2)

/-- Minimum conditional variance when the first cut is fixed. -/
def base (t : ℝ) (x : Ξ) := sInf ((V t x) '' Set.univ)

theorem base_cont (t : ℝ) : Continuous (base N t) :=
  isCompact_univ.continuous_sInf (f := V t) (var_ct N t)

private theorem attained {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (f : X → X → ℝ) (hf : Continuous (Function.uncurry f)) (x : X) :
    ∃ y, sInf (f x '' Set.univ) = f x y ∧ ∀ z, f x y ≤ f x z := by
  have hk : Continuous (fun z : X ↦ (x,z)) := continuous_const.prodMk continuous_id
  have hc : Continuous (f x) := hf.comp' hk
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hm : IsLeast (f x '' Set.univ) (f x y) := by
    refine ⟨Set.mem_image_of_mem _ (Set.mem_univ y), ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hy hz
  exact ⟨y, hm.csInf_eq, fun z ↦ hy (Set.mem_univ z)⟩

theorem base_attained (t : ℝ) (x : Ξ) :
    ∃ y : Ξ, base N t x = V t x y ∧ ∀ z, V t x y ≤ V t x z :=
  attained (V t) (var_ct N t) x

theorem base_le (t : ℝ) (U : Ω) : base N t (leftCut N U) ≤ fluctuation N t U := by
  obtain ⟨y, he, hy⟩ := base_attained N t (leftCut N U)
  rw [he]
  exact hy _

/-- Additional variance shared by every second cut, in the scale of the charge. -/
def available (t u m : ℝ) (x : Ξ) := u * (base N t x - m)

def shareRow (t a u m : ℝ) (x : Ξ) :=
  remove a (shift N t x) (available N t u m x)

theorem shareRow_cont {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) (ha : 0 < a)
    (ha' : a ≤ 1 / 80) (u m : ℝ) : Continuous (shareRow N t a u m) := by
  have hc := shift_cont N t
  have hr : Continuous (available N t u m) :=
    continuous_const.mul ((base_cont N t).sub continuous_const)
  have hb : Continuous (fun x ↦ a - shift N t x) := continuous_const.sub hc
  exact (hb.div (hb.max (hc.neg.mul hr)) fun x ↦
    ((sub_pos.mpr (shift_lt N ht he ha ha' x)).trans_le (le_max_left _ _)).ne').mul hr

theorem entire_row_iff {t a u m : ℝ} (ht : 0 ≤ t) (he : A t H = a) (ha : 0 < a)
    (ha' : a ≤ 1 / 80) (hu : 0 ≤ u) (hm : ∀ x, m ≤ base N t x) (x : Ξ) :
    shareRow N t a u m x = available N t u m x ↔
      -shift N t x * (available N t u m x - 1) ≤ a :=
  remove_eq_iff (shift_lt N ht he ha ha' x) (mul_nonneg hu (sub_nonneg.mpr (hm x)))

open Aperanton.WilsonArcBalance (charge portion combined excess surplus)
open private portion_cont portion_cap centered_product from
  Aperanton.TheConditionalVarianceInsideTheSignedWilsonArcExcess4D
open private density energy_cont charge_ct from
  Aperanton.CancellationOfTheFourArcSquareAgainstThePinnedWilsonContact4D
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.WilsonSmallSlope (factor)

def recovered (t a u m : ℝ) (U : Ω) :=
  (1 - portion N t ø 0 u a U) * delta N t U *
    (u * m + shareRow N t a u m (leftCut N U))

omit [NeZero N] in
private theorem lifted {g : Ξ → ℝ} (hg : Continuous g) :
    Continuous (fun U : Ω ↦ g (leftCut N U)) :=
  hg.comp (continuous_sliceAt 0)

private theorem recovered_cont {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) (ha : 0 < a)
    (ha' : a ≤ 1 / 80) (u m : ℝ) : Continuous (recovered N t a u m) :=
  ((continuous_const.sub (portion_cont N t u ha)).mul (delta_cont N t)).mul
    (continuous_const.add (lifted N (shareRow_cont N ht he ha ha' u m)))

/-- One power of a pays the signed marginal term and a/2 pays the
change due to the two-cut multiplier. -/
theorem recovered_bound {t a u m : ℝ} (ht : 0 < t) (he : A t H = a)
    (ha : 0 < a) (ha' : a ≤ 1 / 80) (hu : 0 < u) (hm : 0 ≤ m)
    (hv : ∀ x, m ≤ base N t x) :
    -(3 * a / 2) ≤ E t P (recovered N t a u m) := by
  let g := shareRow N t a u m
  have hg : Continuous g := shareRow_cont N ht.le he ha ha' u m
  have hs := continuous_charPlaq G su2FundRep
  have hb (x : Ξ) : 0 ≤ g x ∧ g x ≤ available N t u m x ∧
      -shift N t x * g x ≤ a - shift N t x :=
    remove_bounds (shift_lt N ht.le he ha ha' x) (mul_nonneg hu.le (sub_nonneg.mpr (hv x)))
  let d : C(Ω, ℝ) := ⟨delta N t, delta_cont N t⟩
  let b : C(Ω, ℝ) := ⟨recovered N t a u m, recovered_cont N ht.le he ha ha' u m⟩
  let r : C(Ω, ℝ) := ⟨fun U ↦ g (leftCut N U), lifted N hg⟩
  let j : C(Ω, ℝ) := ⟨fun U ↦ shift N t (leftCut N U), lifted N (shift_cont N t)⟩
  let k : C(Ω, ℝ) := ContinuousMap.const _ a
  let c := u * m - Real.sqrt a / 2
  have hd : read N t H d = 0 := delta_mean N t
  have hj : read N t H j = 0 := shift_mean N t
  have h2 : read N t H (d ^ 2) ≤ a := density N ht he ha ha'
  have hk : read N t H k = a := ymExpect4D_const G hs t P a
  have hmono {f h : C(Ω, ℝ)} (hp : ∀ U, f U ≤ h U) : read N t H f ≤ read N t H h :=
    ymExpect4D_mono G hs t P f.continuous h.continuous hp
  have hmarg : read N t H (d * r) = read N t H (j * r) := marginal N t hg
  have hlow : read N t H (j - k) ≤ read N t H (j * r) := by
    apply hmono
    intro U
    change shift N t (leftCut N U) - a ≤ shift N t (leftCut N U) * g (leftCut N U)
    linarith only [(hb (leftCut N U)).2.2]
  have hsigned : read N t H ((-4 : ℝ) • (b - c • d - d * r)) ≤
      read N t H (d ^ 2 + k) := by
    apply hmono
    intro U
    let v := u * m + g (leftCut N U)
    have hn : 0 ≤ v := add_nonneg (mul_nonneg hu.le hm) (hb _).1
    have hv' : v / u ≤ fluctuation N t U := by
      rw [div_le_iff₀ hu]
      have h := (hb (leftCut N U)).2.1
      unfold available at h
      unfold v
      linarith only [h, mul_le_mul_of_nonneg_left (base_le N t U) hu.le]
    have hcap := portion_cap N ha hu.le (div_nonneg hn hu.le) U hv'
    rw [mul_div_cancel₀ _ hu.ne'] at hcap
    have h := (abs_le.mp (centered_product (d := delta N t U) ha hcap)).1
    change (-4 : ℝ) * (recovered N t a u m U - c * delta N t U -
      delta N t U * g (leftCut N U)) ≤ delta N t U ^ 2 + a
    unfold recovered
    unfold c
    unfold v at h
    unfold g at h ⊢
    linarith only [h]
  simp only [map_smul, map_sub, map_add, smul_eq_mul, hd, hj, hk, mul_zero, sub_zero]
    at hsigned hlow
  change -(3 * a / 2) ≤ read N t H b
  linarith only [hsigned, hlow, hmarg, h2]

def tail (t a u m : ℝ) (U : Ω) :=
  excess N t ø 0 u a U + recovered N t a u m U

theorem tail_eq (t a u m : ℝ) (U : Ω) :
    tail N t a u m U = (1 - portion N t ø 0 u a U) *
      ((1 - delta N t U) * (u * reading N t U ^ 2) -
        delta N t U * (u * (fluctuation N t U - m) -
          shareRow N t a u m (leftCut N U))) := by
  unfold tail excess recovered charge
  rw [energy_zero, contact_eq]
  ring

/-- Signed curvature after removing the common and first-cut parts of
the conditional variance at the very same two-cut multiplier. -/
theorem weighted_rows (hn : 4 ≤ N) {t a : ℝ} (ht : 0 < t) (he : A t H = a)
    (ha : 0 < a) (ha' : a ≤ 1 / 80)
    (seq : ℕ → ℝ) {B : Fin 4 → ℕ} [∀ i, NeZero (B i)] {r : ℕ} (e : scaleBox4D r B = P) :
    let u := factor a * a / t ^ 2
    ∃ x : Ξ, reserve N t ≤ base N t x ∧
      (∀ y, base N t x ≤ base N t y) ∧
      factor a * (weightedShift N t + slope N t ^ 2 / 2 +
          (overlap N t + surplus N t ø) / t ^ 2) +
        2 * captured seq t B r e (combined N t ø 0 u a) / a ≤
      10 + 4 * E t P (tail N t a u (base N t x)) / a := by
  intro u
  obtain ⟨x, _, hw⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (base_cont N t).continuousOn
  have hv : ∀ y, base N t x ≤ base N t y := fun y ↦ hw (Set.mem_univ y)
  obtain ⟨y, hy, _⟩ := base_attained N t x
  have hm : reserve N t ≤ base N t x := hy.symm ▸ arc_variance_floor N hn ht (centre N t) x y
  refine ⟨x, hm, hv, ?_⟩
  have hf := WilsonSmallSlope.factor_pos ha (by linarith only [ha'])
  have hu : 0 < u := by unfold u; positivity
  have h := recovered_bound N ht he ha ha' hu ((reserve_pos N ht).le.trans hm) hv
  have hp : Continuous (fun U ↦ u * WilsonArcBalance.energy N t ø U) :=
    continuous_const.mul (energy_cont N t continuous_const)
  have hx := charge_ct N t (h := ø) continuous_const 0 u
  have hb : Continuous (excess N t ø 0 u a) :=
    (continuous_const.sub (portion_cont N t u ha)).mul (hp.sub ((delta_cont N t).mul hx))
  refine (WilsonArcBalance.weighted N ht he ha ha' (h := ø) continuous_const 0 seq e).trans ?_
  change 4 + 4 * E t P (excess N t ø 0 u a) / a ≤ _
  unfold tail
  rw [ymExpect4D_add G (continuous_charPlaq G su2FundRep) t P hb
    (recovered_cont N ht.le he ha ha' u (base N t x))]
  field_simp
  linarith only [h]

end
end Aperanton.WilsonCutRows
