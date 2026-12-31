import Aperanton.RemovingThePeriodicReturnFromAnyTwoWilsonSlices4D

/-!
# A reflected Wilson square at one physical unit

The multiplier reads the quarter- and half-unit vacuum reflections only.
This gives a uniform lower bound. A finite upper bound at the half unit
is a separate test. No hypothesis of coldness enters either implication.
-/

noncomputable section

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D (integrable_of_continuous_compact)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
open Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D
open Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D
open Aperanton.WeightedGramBlocks (integral_mul_sq_le)
open Aperanton.ThePositiveEigenfunctionOfTheExactWilsonLayer4D (wilson_wave)
open Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D (oneLoopBetaSlope4D)
open Aperanton.W4Bridge Aperanton.OutsideDatum

namespace Aperanton.WilsonSquareSignal

set_option synthInstance.maxSize 512
section Finite

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]
local notation "G" => SU2Group
local notation "X" => (Link3D S → G)
local notation "σ" => sliceHaar3D G S
local notation "K" t:max => wilsonLayer su2GaugeCarrier t S

variable {t l : ℝ} {v : (Link3D S → SU2Group) → ℝ} {p : Site3D S → ℝ}
local notation "W" => divided S t l

def Wave (t l : ℝ) (v : X → ℝ) : Prop :=
  0 < l ∧ Continuous v ∧ (∀ x, 0 < v x) ∧ energy σ v = 1 ∧
    (∀ x, evolve σ (K t) v x = l * v x) ∧
    ∀ (g : Site3D S → G) x, v (gauge3D g x) = v x

theorem wave_exists (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (t : ℝ) :
    ∃ (l : ℝ) (v : (Link3D S → G) → ℝ), Wave t l v := wilson_wave S t

theorem schur_one (h : Wave t l v) (g : X → ℝ) (hg : Continuous g) :
    energy σ (evolve σ W g) ≤ energy σ g := by
  have ha := schur σ (divided_ct S t l)
    (fun x y ↦ (div_pos (wilsonLayer_pos su2GaugeCarrier t S x y) h.1).le)
    (divided_symm S t l) h.2.1 h.2.2.1 zero_lt_one (divided_wave h.1 h.2.2.2.2.1) hg
  simpa only [one_pow, one_mul] using ha

theorem divided_positive (ht : 0 ≤ t) (hl : 0 < l) (g : X → ℝ) (hg : Continuous g) :
    0 ≤ form σ W g := by
  have he (x) : evolve σ W g x = evolve σ (K t) g x / l := by
    simpa only [Function.iterate_one, pow_one] using! scaled_iterate σ (K t) l g 1 x
  unfold form
  simp_rw [he, ← mul_div_assoc, integral_div]
  exact div_nonneg (positive_form ht hg) hl.le

/-- The joint probability uses the normalized ground wave at both ends.
Its two pushed-forward marginals integrate every continuous square against v². -/
theorem ground_marginals (h : Wave t l v) {a : X → ℝ} (ha : Continuous a) :
    ground σ W v 0 (fun _ ↦ 1) = 1 ∧
    ground σ W v 0 (fun q ↦ a q.1 ^ 2) = energy σ (fun x ↦ v x * a x) ∧
    ground σ W v 0 (fun q ↦ a q.2 ^ 2) = energy σ (fun x ↦ v x * a x) := by
  have hw := divided_ct S t l
  have hv := h.2.1
  have he := divided_wave h.1 h.2.2.2.2.1
  refine ⟨ground_one σ hw hv h.2.2.2.1 he 0, ?_, ?_⟩
  · have hh := ground_pair σ hw hv 0 (a := fun x ↦ a x ^ 2) (b := fun _ ↦ 1)
      (ha.pow 2) continuous_const
    simp only [mul_one, Nat.zero_add, Function.iterate_one] at hh
    simp_rw [he] at hh
    refine hh.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    ring
  · have hh := ground_pair σ hw hv 0 (a := fun _ ↦ 1) (b := fun x ↦ a x ^ 2)
      continuous_const (ha.pow 2)
    simp only [one_mul, mul_one, Nat.zero_add, Function.iterate_one] at hh
    erw [symmetry σ hw (divided_symm S t l) hv (hv.mul (ha.pow 2))] at hh
    refine hh.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    dsimp only [Pi.mul_apply, Pi.pow_apply]
    rw [he]
    ring

theorem dirichlet (h : Wave t l v) {a : X → ℝ} (ha : Continuous a) :
    ground σ W v 0 (fun q ↦ (a q.1 - a q.2) ^ 2) / 2 =
      energy σ (fun x ↦ v x * a x) - form σ W (fun x ↦ v x * a x) := by
  have hm := ground_marginals h ha
  have he : ground σ W v 0 (fun q ↦ a q.1 * a q.2) = form σ W (fun x ↦ v x * a x) :=
    ground_pair σ (divided_ct S t l) h.2.1 0 ha ha
  have hc (F : X × X → ℝ) (hf : Continuous F) :
      Integrable (fun q ↦ testArc σ W 0 F q * (v q.1 * v q.2)) ((σ).prod σ) :=
    integrable_of_continuous_compact _ (((continuous_slab σ (divided_ct S t l) 0).mul hf).mul
      ((h.2.1.comp continuous_fst).mul (h.2.1.comp continuous_snd)))
  have ha₁ := hc (fun q ↦ a q.1 ^ 2) ((ha.comp continuous_fst).pow 2)
  have ha₂ := hc (fun q ↦ a q.2 ^ 2) ((ha.comp continuous_snd).pow 2)
  have ha₃ := hc (fun q ↦ a q.1 * a q.2) ((ha.comp continuous_fst).mul (ha.comp continuous_snd))
  rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0)]
  calc
    _ = ground σ W v 0 (fun q ↦ a q.1 ^ 2) + ground σ W v 0 (fun q ↦ a q.2 ^ 2) -
        2 * ground σ W v 0 (fun q ↦ a q.1 * a q.2) := by
      unfold ground
      erw [← integral_add ha₁ ha₂, ← integral_const_mul, ← integral_sub (ha₁.add ha₂)
        (ha₃.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      dsimp only [testArc, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      ring
    _ = _ := by rw [hm.2.1, hm.2.2, he]; ring

local notation "R" => series σ W (seed v p)

theorem all_positive (hs : ∀ j, 2 ≤ S j) (ht : 32956 / 100000 ≤ t)
    (h : Wave t l v) (hp : ∑ z, p z ≠ 0) (j : ℕ) : 0 < R j := by
  refine propagates (E := R) (fun _ ↦ energy_nonneg σ _)
    (energy_convex σ (divided_ct S t l) (divided_symm S t l) (seed_ct h.2.1 p)) ?_ j
  have he (x) : (evolve σ W)^[1] (seed v p) x = evolve σ (K t) (seed v p) x / l := by
    simpa only [Function.iterate_one, pow_one] using!
      scaled_iterate σ (K t) l (seed v p) 1 x
  unfold series energy
  simp_rw [he, div_pow, integral_div]
  exact div_pos (first_energy hs ht h.2.1 h.2.2.1 hp) (pow_pos h.1 2)

def lift (t l : ℝ) (v : X → ℝ) (p : Site3D S → ℝ) (d j : ℕ) (x : X) :=
  strength (series σ (divided S t l) (seed v p)) d *
    (evolve σ (divided S t l))^[j] (seed v p) x

theorem lift_energy (t l : ℝ) (v : X → ℝ) (p : Site3D S → ℝ) (d j : ℕ) :
    energy σ (lift t l v p d j) =
      strength (series σ (divided S t l) (seed v p)) d ^ 2 *
        series σ (divided S t l) (seed v p) j := by
  unfold lift series energy
  simp_rw [mul_pow, integral_const_mul]

theorem lift_properties (h : Wave t l v) (p : Site3D S → ℝ) (d j : ℕ) :
    Continuous (lift t l v p d j) ∧ (∫ x, v x * lift t l v p d j x ∂σ) = 0 ∧
      ∀ (g : Site3D S → G) x, lift t l v p d j (gauge3D g x) = lift t l v p d j x := by
  have hc := seed_ct h.2.1 p
  have hw := divided_ct S t l
  refine ⟨continuous_const.mul (iterate_cont σ hw hc j), ?_, fun g x ↦ ?_⟩
  · have ho := centered_iterates σ hw (divided_symm S t l) h.2.1
      (divided_wave h.1 h.2.2.2.2.1) hc (centered h.2.1 h.2.2.2.1 p) j
    unfold lift
    simp_rw [mul_left_comm (v _) (strength _ _), integral_const_mul, ho, mul_zero]
  · cases j with
    | zero => simp only [lift, Function.iterate_zero_apply, seed, invariant, h.2.2.2.2.2]
    | succ j =>
      have hg (y) : W (gauge3D g x) y = W x y := by
        unfold divided
        exact congrArg (· / l)
          (Aperanton.UniformGaugeProjectionOfTheFullWilsonSlab4D.projected_left S t 0 g x y)
      simp only [lift, Function.iterate_succ_apply', evolve, hg]

theorem response (hs : ∀ j, 2 ≤ S j) (ht : 32956 / 100000 ≤ t)
    (h : Wave t l v) (hp : ∑ z, p z ≠ 0) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    Real.exp (-(n : ℝ) * loss R d) ≤ energy σ (lift t l v p d (4*d+n)) := by
  rw [lift_energy]
  exact later_floor (all_positive hs ht h hp)
    (energy_convex σ (divided_ct S t l) (divided_symm S t l) (seed_ct h.2.1 p)) hd n

theorem unit_floor (hs : ∀ j, 2 ≤ S j) (ht : 32956 / 100000 ≤ t)
    (h : Wave t l v) (hp : ∑ z, p z ≠ 0) {d : ℕ} (hd : 0 < d) :
    1 ≤ energy σ (lift t l v p d (4*d)) := by
  simpa using response hs ht h hp hd 0

theorem physical_step (hs : ∀ j, 2 ≤ S j) (ht : 32956 / 100000 ≤ t)
    (h : Wave t l v) (hp : ∑ z, p z ≠ 0) {d : ℕ} (hd : 0 < d)
    {B : ℝ} (hb : energy σ (lift t l v p d (2 * d)) ≤ B) {j : ℕ} (hj : 2 * d ≤ j) :
    1 - (4 * Real.log B) * (1 / (8 * (d : ℝ))) ≤
      quotient σ W ((evolve σ W)^[j] (seed v p)) := by
  rw [lift_energy] at hb
  have he := all_positive hs ht h hp
  have hh := rate_of_price he hd hb
  have hw := divided_ct S t l
  have hu := divided_symm S t l
  have hc := seed_ct h.2.1 p
  have hl := step_floor he (energy_convex σ hw hu hc) hd hj
  have hf := (form_bounds σ hw hu (divided_positive (by linarith) h.1) (schur_one h)
    (iterate_cont σ hw hc j)).1
  unfold series at hl
  rw [Function.iterate_succ_apply'] at hl
  apply le_trans _ ((le_div_iff₀ (he j)).mpr (hl.trans hf) :
    Real.exp (-loss R d) ≤ quotient σ W ((evolve σ W)^[j] (seed v p)))
  linarith only [hh, Real.add_one_le_exp (-loss R d)]

/-- Here k = 2d is the quarter separation. The Hilbert vector has
advanced d steps. Its one-step quotient controls the half-unit price. -/
theorem quarter_test (hs : ∀ j, 2 ≤ S j) (ht : 32956 / 100000 ≤ t)
    (h : Wave t l v) (hp : ∑ z, p z ≠ 0) {d : ℕ} (hd : 0 < d)
    {M : ℝ} (hsmall : M / (8 * (d : ℝ)) ≤ 1 / 2)
    (hq : 1 - M / (8 * (d : ℝ)) ≤ quotient σ W ((evolve σ W)^[d] (seed v p))) :
    energy σ (lift t l v p d (2*d)) ≤ Real.exp M := by
  have he := all_positive hs ht h hp
  have hw := divided_ct S t l
  have hu := divided_symm S t l
  have hc := seed_ct h.2.1 p
  have hn := divided_positive (S := S) (t := t) (by linarith) h.1
  let q := fun i ↦ quotient σ W ((evolve σ W)^[i] (seed v p))
  have hm : Monotone q := by
    apply monotone_nat_of_le_succ
    intro i
    have hh := he (i+1)
    unfold series at hh
    unfold q
    rw [Function.iterate_succ_apply'] at hh ⊢
    exact quotient_rises σ hw hu hn (iterate_cont σ hw hc i) (he i) hh
  let u := M / (8 * (d : ℝ))
  have ha : Real.exp (-(2*u)) ≤ 1-u := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have ha' : 0 ≤ 1-u := by unfold u; linarith
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*u)) ha'
    have h0 : 0 ≤ u := by
      have hb := (form_bounds σ hw hu hn (schur_one h) (iterate_cont σ hw hc d)).2.1
      have hq' : q d ≤ 1 := (div_le_one (he d)).mpr hb
      have ht₀ : 1-u ≤ 1 := hq.trans hq'
      linarith only [ht₀]
    have h1 : 0 ≤ 1-2*u := by unfold u; linarith
    nlinarith only [hh, mul_nonneg h0 h1]
  have hr (j : ℕ) : Real.exp (-(4*u) * (j : ℝ)) * R d ≤ R (d+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      let g := (evolve σ W)^[d+j] (seed v p)
      have hl : Real.exp (-(2*u)) ≤ q (d+j) := ha.trans (hq.trans (hm (by omega)))
      have hv : Real.exp (-(2*u)) * R (d+j) ≤ form σ W g := (le_div_iff₀ (he _)).mp hl
      have hb := (form_bounds σ hw hu hn (schur_one h) (iterate_cont σ hw hc (d+j))).2.2
      have hstep := (pow_le_pow_left₀ (mul_pos (Real.exp_pos _) (he _)).le hv 2).trans hb
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, sq (R (d+j)), ← mul_assoc] at hstep
      rw [Nat.cast_succ, mul_add, mul_one, add_comm, Real.exp_add, mul_assoc, ← Nat.add_assoc]
      apply (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans
      apply le_of_mul_le_mul_right _ (he (d+j))
      rw [show -(4*u) = -(2*u) + -(2*u) by ring]
      unfold series
      rw [Function.iterate_succ_apply' _ (d+j),
        mul_comm (energy σ (evolve σ W ((evolve σ W)^[d+j] (seed v p))))]
      exact hstep
  have hr' := hr d
  rw [← two_mul, show -(4*u) * (d : ℝ) = -(M/2) by
    unfold u; field_simp; ring, Real.exp_neg, inv_mul_eq_div] at hr'
  have hz : R d / R (2*d) ≤ Real.exp (M/2) := by
    rw [div_le_iff₀ (he _), mul_comm]
    exact (div_le_iff₀ (Real.exp_pos _)).mp hr'
  rw [lift_energy, price he]
  exact (pow_le_pow_left₀ (div_pos (he _) (he _)).le hz 2).trans_eq (by
    rw [sq, ← Real.exp_add, add_halves])

/-- A predictor on the physical slice. This divides out the ground wave
after every advance, with no periodic seam left in the transition. -/
def predictor (t l : ℝ) (v : X → ℝ) (p : Site3D S → ℝ) (i : ℕ) (x : X) :=
  (evolve σ (divided S t l))^[i] (seed v p) x / v x

def innovation (t l : ℝ) (v : X → ℝ) (p : Site3D S → ℝ) (i : ℕ) (q : X × X) :=
  (predictor t l v p i q.2 - predictor t l v p (i+1) q.1) ^ 2

theorem predicts (h : Wave t l v) (p : Site3D S → ℝ) (i : ℕ) (x : X) :
    (∫ y, W x y * v y / v x * predictor t l v p i y ∂σ) =
      predictor t l v p (i+1) x := by
  unfold predictor
  rw [Function.iterate_succ_apply']
  unfold evolve
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hy := h.2.2.1 y
  field_simp

theorem noise (h : Wave t l v) (p : Site3D S → ℝ) (i : ℕ) :
    ground σ W v 0 (innovation t l v p i) =
      series σ W (seed v p) i - series σ W (seed v p) (i+1) := by
  let g := predictor t l v p
  have hw := divided_ct S t l
  have hg (j) : Continuous (g j) :=
    (iterate_cont σ hw (seed_ct h.2.1 p) j).div h.2.1 fun x ↦ (h.2.2.1 x).ne'
  have hv (j) : (fun x ↦ v x * g j x) = (evolve σ W)^[j] (seed v p) :=
    funext fun x ↦ mul_div_cancel₀ _ (h.2.2.1 x).ne'
  have h₁ := (ground_marginals h (hg (i+1))).2.1
  have h₂ := (ground_marginals h (hg i)).2.2
  have h₃ := ground_pair σ hw h.2.1 0 (hg (i+1)) (hg i)
  rw [hv] at h₁ h₂
  have hvx (j x) : v x * g j x = (evolve σ W)^[j] (seed v p) x := congrFun (hv j) x
  simp only [hvx, Nat.zero_add, Function.iterate_one] at h₃
  rw [← Function.iterate_succ_apply' (evolve σ W) i] at h₃
  have hc (F : X × X → ℝ) (hf : Continuous F) :
      Integrable (fun q ↦ testArc σ W 0 F q * (v q.1 * v q.2)) ((σ).prod σ) :=
    integrable_of_continuous_compact _ (((continuous_slab σ hw 0).mul hf).mul
      ((h.2.1.comp continuous_fst).mul (h.2.1.comp continuous_snd)))
  have ha₁ := hc (fun q ↦ g (i+1) q.1 ^ 2) (((hg _).comp continuous_fst).pow 2)
  have ha₂ := hc (fun q ↦ g i q.2 ^ 2) (((hg _).comp continuous_snd).pow 2)
  have ha₃ := hc (fun q ↦ g (i+1) q.1 * g i q.2)
    (((hg _).comp continuous_fst).mul ((hg _).comp continuous_snd))
  calc
    _ = ground σ W v 0 (fun q ↦ g (i+1) q.1 ^ 2) + ground σ W v 0 (fun q ↦ g i q.2 ^ 2) -
        2 * ground σ W v 0 (fun q ↦ g (i+1) q.1 * g i q.2) := by
      unfold ground
      erw [← integral_add ha₁ ha₂, ← integral_const_mul, ← integral_sub (ha₁.add ha₂)
        (ha₃.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      dsimp only [testArc, innovation, g, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      ring
    _ = _ := by
      rw [h₁, h₂, h₃]
      simp only [energy, series, sq]
      ring

/-- A volume-free bound in terms of a strictly earlier cooled state.
Replacing the earlier energy by the current one would need another argument. -/
theorem noise_window (h : Wave t l v) (p : Site3D S → ℝ) (i r : ℕ) :
    ((r:ℝ)+1) * ground σ W v 0 (innovation t l v p (i+r)) ≤
      series σ W (seed v p) i := by
  let e := series σ W (seed v p)
  have hm : Antitone (fun j ↦ e j - e (j+1)) := by
    apply antitone_nat_of_succ_le
    intro j
    have hc : e (j+1)^2 ≤ e j * e (j+2) :=
      energy_convex σ (divided_ct S t l) (divided_symm S t l) (seed_ct h.2.1 p) j
    change e (j+1) - e (j+2) ≤ e j - e (j+1)
    by_contra! hx
    have hz : 0 ≤ e j + e (j+2) := add_nonneg (energy_nonneg σ _) (energy_nonneg σ _)
    nlinarith only [hc, sq_nonneg (e j - e (j+2)),
      mul_self_lt_mul_self hz (show e j + e (j+2) < 2*e (j+1) by linarith)]
  rw [noise h]
  have hh : ((r : ℝ)+1) * (e (i+r) - e (i+r+1)) ≤ e i - e (i+r+1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hl : e (i+r+1) - e (i+r+1+1) ≤ e (i+r) - e (i+r+1) := hm (by omega)
      rw [← Nat.add_assoc, Nat.cast_succ]
      linarith only [ih, mul_le_mul_of_nonneg_left hl (show 0 ≤ (r:ℝ)+1 by positivity)]
  exact hh.trans (sub_le_self _ (energy_nonneg σ _))

theorem quarter_variance (hs : ∀ j, 2 ≤ S j) (ht : 32956 / 100000 ≤ t)
    (h : Wave t l v) (hp : ∑ z, p z ≠ 0) {d : ℕ} (hd : 0 < d)
    {M : ℝ} (hsmall : M / (8 * (d : ℝ)) ≤ 1 / 2)
    (hb : ground σ W v 0 (innovation t l v p d) ≤ M / (8 * (d : ℝ)) * R d) :
    energy σ (lift t l v p d (2*d)) ≤ Real.exp M := by
  rw [noise h] at hb
  apply quarter_test hs ht h hp hd hsmall
  apply (le_div_iff₀ (all_positive hs ht h hp d)).mpr
  unfold series
  have hf := (form_bounds σ (divided_ct S t l) (divided_symm S t l)
    (divided_positive (by linarith) h.1) (schur_one h)
    (iterate_cont σ (divided_ct S t l) (seed_ct h.2.1 p) d)).1
  unfold series at hb
  rw [Function.iterate_succ_apply'] at hb
  linarith only [hb, hf]

/-- A true two-cut cylinder. Its temporal length is specified by m+1
and the independent return length by n+1. -/
def insertion (t l : ℝ) (v : X → ℝ) (p : Site3D S → ℝ) (d : ℕ) (q : X × X) :=
  strength (series σ (divided S t l) (seed v p)) d ^ 2 *
    ((probe p q.1 - mean v p) * (probe p q.2 - mean v p))

theorem measured (h : Wave t l v) (p : Site3D S → ℝ) (d m j k : ℕ)
    (hm : m + 1 = j + (k + j)) :
    Tendsto (fun n ↦ expectation S t m n (insertion t l v p d)) atTop
      (𝓝 (matrixElement σ (K t) l (lift t l v p d j) (lift t l v p d j) k)) := by
  let a := fun x ↦ probe p x - mean v p
  have ha : Continuous a := (probe_ct p).sub continuous_const
  have hi : Continuous (insertion t l v p d) :=
    continuous_const.mul ((ha.comp continuous_fst).mul (ha.comp continuous_snd))
  have hw := divided_ct S t l
  have hc := seed_ct h.2.1 p
  let c := strength (series σ W (seed v p)) d
  let u := (evolve σ W)^[j] (seed v p)
  have h₀ : ground σ W v m (insertion t l v p d) =
      c^2 * ground σ W v m (fun q ↦ a q.1 * a q.2) := by
    unfold ground
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only [testArc, insertion, a, c]
    ring
  have hh : (evolve σ W)^[k] (lift t l v p d j) = fun x ↦ c * (evolve σ W)^[k] u x := by
    clear hm
    induction k with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' _ i]
      funext x
      unfold evolve
      simp_rw [mul_left_comm (W x _) c, integral_const_mul]
  have eq : ground σ W v m (insertion t l v p d) =
      matrixElement σ (K t) l (lift t l v p d j) (lift t l v p d j) k := by
    rw [h₀, ground_pair σ hw h.2.1 m ha ha, hm]
    change c^2 * (∫ x, seed v p x * (evolve σ W)^[j+(k+j)] (seed v p) x ∂σ) = _
    simp_rw [Function.iterate_add_apply]
    rw [shift_pair σ hw (divided_symm S t l) hc
      (iterate_cont σ hw (iterate_cont σ hw hc j) k), matrixElement, ← integral_div,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hq : (evolve σ (K t))^[k] (lift t l v p d j) x / l ^ k =
        c * (evolve σ W)^[k] u x :=
      (scaled_iterate σ (K t) l (lift t l v p d j) k x).symm.trans (congrFun hh x)
    dsimp only
    rw [mul_div_assoc, hq]
    change c^2 * (u x * (evolve σ W)^[k] u x) = c * u x * (c * (evolve σ W)^[k] u x)
    ring
  rw [← eq]
  exact vacuum_limit m h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 hi

end Finite

section Schedule

local notation "G" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "c₁" => oneLoopBetaSlope4D G L₂
local notation "coupling" => twoLoopBetaSchedule G L₂
variable {M : ℕ} {b : ℝ} {e : ℕ → ℝ} {K : ℕ → ℕ}

def ticks (M i : ℕ) := dyadicConfBase M i / 8

theorem clock_exact (hM : 0 < M) {i : ℕ} (hi : 3 ≤ i) :
    0 < ticks M i ∧ 8 * ticks M i = dyadicConfBase M i ∧
      (8 * (ticks M i : ℝ)) * twoLoopSpacing 1 M i = 1 := by
  have ha : 8 ∣ dyadicConfBase M i := by
    exact dvd_mul_of_dvd_left (show 2 ^ 3 ∣ 2 ^ i from pow_dvd_pow 2 hi) M
  have he : 8 * ticks M i = dyadicConfBase M i := Nat.mul_div_cancel' ha
  have hh := dyadicConfBase_pos hM i
  refine ⟨by omega, he, ?_⟩
  have hu : 8 * (ticks M i : ℝ) = (dyadicConfBase M i : ℝ) := by exact_mod_cast he
  rw [hu]
  exact (twoLoopSpacing_properties zero_lt_one hM).2.1 i

local notation "s" i:max => spatial (halfIndex M K i)
variable {l : ℕ → ℝ} {v : ∀ i, WilsonSlice G (halfIndex M K i) → ℝ}
  {p : ∀ i, Site3D (spatial (halfIndex M K i)) → ℝ}

def sequence (M : ℕ) (K : ℕ → ℕ) (b : ℝ) (e l : ℕ → ℝ)
    (v : ∀ i, WilsonSlice G (halfIndex M K i) → ℝ)
    (p : ∀ i, Site3D (spatial (halfIndex M K i)) → ℝ) (i : ℕ) :=
  lift (coupling b e i) (l i) (v i) (p i) (ticks M i) (4 * ticks M i)

theorem scheduled_floor (hM : 0 < M) (hb : 2 * c₁ ≤ b) (he : ∀ i, -c₁ ≤ e i)
    (hw : ∀ i, Wave (coupling b e i) (l i) (v i)) (hp : ∀ i, ∑ z, p i z ≠ 0) :
    ∀ᶠ i in atTop, 1 ≤ energy (sliceHaar3D G (s i)) (sequence M K b e l v p i) := by
  have ht := (twoLoopBetaSchedule_pos_and_tendsto_atTop G L₂ hb he).2.2
  filter_upwards [eventually_ge_atTop 3, ht.eventually (eventually_ge_atTop (32956 / 100000))]
    with i hi hi'
  exact unit_floor (S := spatial (halfIndex M K i)) (fun j ↦ by unfold spatial; omega)
     hi' (hw i) (hp i) (clock_exact hM hi).1

theorem survives_if_matched (hM : 0 < M) (hb : 2 * c₁ ≤ b) (he : ∀ i, -c₁ ≤ e i)
    (hw : ∀ i, Wave (coupling b e i) (l i) (v i)) (hp : ∀ i, ∑ z, p i z ≠ 0)
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (D : OSData Y)
    {L : Filter ℕ} [L.NeBot] (hL : L ≤ atTop) {x : Y}
    (hm : Matches D (halfIndex M K) (coupling b e) (twoLoopSpacing 1 M) l v L x
      (sequence M K b e l v p)) :
    ∃ ψ : OSHilbert D, inner ℝ (osVacuum D) ψ = 0 ∧ osSemigroup D 1 ψ ≠ 0 :=
  survives_of_floor D _ _ _ _ _ hm zero_lt_one ((scheduled_floor hM hb he hw hp).filter_mono hL)

end Schedule
end Aperanton.WilsonSquareSignal
