import Aperanton.FourthPowerCostOfIndependentRotationsInTheWilsonLaw4D
import Aperanton.StraightTransportsBetweenTwoPrescribedWilsonSlices4D

/-!
# The sum of local rotation responses of the Wilson transition

Integrate one middle slice between arbitrary neighbors. The centered
symmetric likelihoods for rotations of links sharing no plaquette are
orthogonal. Their variance costs the fourth power of the rotation size.
A quadratic inequality in all the response coefficients survives averaging
both boundary gauges and integrating the far endpoint against the vacuum.

The result controls the sum over every link of the squared changes in
the predicted observable, with no factor for the number of links. It
applies to arbitrary continuous observables of the entire next slice.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D
  (mean cost packet evolve packet_cost packet_norm packet_cont)
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
open Aperanton.SimpleLieMatrixReduction4D (frobNorm frobNorm_nonneg)
open Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D (sum_rawSliceFeat_mul)
open Aperanton.SimultaneousRightTranslationsOfTheWilsonTransferLaw4D
open Aperanton.FourthPowerCostOfIndependentRotationsInTheWilsonLaw4D
  (loss loss_nn ratio evenRatio even_cont even_move even_square Bounds Separate small_loss)
open Aperanton.StraightTransportsBetweenTwoPrescribedWilsonSlices4D
  (raw raw_cont raw_positive raw_symm bridge Window project_both predict)

namespace Aperanton.SimultaneousLocalRotationResponsesOfTheWilsonTransition4D

local notation "G" => SU2Group
local notation "R" => su2FundRep

private lemma cInt {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Taylor

def rate (k : ℕ) (t x : ℝ) := t * (1 - term t x k / total k t x)

theorem rate_bounds (k : ℕ) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    0 ≤ rate k t x ∧ rate k t x ≤ t := by
  have he := term_nn ht hx k
  have hp := total_pos k ht hx
  have hs : term t x k ≤ total k t x := Finset.single_le_sum
    (f := term t x) (fun i _ ↦ term_nn ht hx i) (Finset.mem_range.mpr (by omega))
  exact ⟨mul_nonneg ht (sub_nonneg.mpr ((div_le_one hp).mpr hs)),
    mul_le_of_le_one_right ht (sub_le_self _ (div_nonneg he hp.le))⟩

theorem rate_anti (k : ℕ) {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hxy : x ≤ y) :
    rate k t y ≤ rate k t x := by
  have hy := hx.trans hxy
  apply mul_le_mul_of_nonneg_left _ ht
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (total_pos k ht hx) (total_pos k ht hy)]
  unfold total
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hnk : n ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have hm := pow_le_pow_left₀ (mul_nonneg ht hx)
    (mul_le_mul_of_nonneg_left hxy ht) (k - n)
  unfold term
  rw [div_mul_div_comm, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hnk, pow_add]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel hnk, pow_add]
  have hh := mul_le_mul_of_nonneg_right hm (show 0 ≤ (t * x) ^ n * (t * y) ^ n by
    positivity)
  linarith only [hh]

theorem deriv_total (k : ℕ) (t x : ℝ) :
    HasDerivAt (total k t) (t * (total k t x - term t x k)) x := by
  have hh (i : ℕ) : HasDerivAt (fun y ↦ term t y (i + 1)) (t * term t x i) x := by
    have hc := (((hasDerivAt_id' x).const_mul t).pow (i + 1)).div_const
      (((i + 1).factorial : ℕ) : ℝ)
    convert hc using 1
    · rfl
    · simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_one, term]
      field_simp
  have hs := HasDerivAt.fun_sum (u := Finset.range k) (fun i _ ↦ hh i)
  have he (y : ℝ) : total k t y =
      (∑ i ∈ Finset.range k, term t y (i + 1)) + 1 := by
    rw [total, Finset.sum_range_succ']
    simp [term]
  have hf : t * (total k t x - term t x k) = ∑ i ∈ Finset.range k, t * term t x i := by
    rw [total, Finset.sum_range_succ, add_sub_cancel_right, Finset.mul_sum]
  rw [hf, show total k t = _ from funext he]
  exact hs.add_const _

theorem deriv_log (k : ℕ) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    HasDerivAt (fun y ↦ Real.log (total k t y)) (rate k t x) x := by
  have hp := total_pos k ht hx
  have he : rate k t x = t * (total k t x - term t x k) / total k t x := by
    unfold rate
    field_simp
  rw [he]
  exact (deriv_total k t x).log hp.ne'

theorem log_upper (k : ℕ) {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (total k t y) - Real.log (total k t x) ≤ rate k t x * (y - x) := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope (fun a ↦ Real.log (total k t a))
      (rate k t) h (fun z hz ↦
        (deriv_log k ht (hx.trans hz.1)).continuousAt.continuousWithinAt)
      (fun z hz ↦ deriv_log k ht (hx.trans hz.1.le))
    exact (div_le_iff₀ (sub_pos.mpr h)).mp (he.symm.le.trans (rate_anti k ht hx hz.1.le))
  · simp [h]
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope (fun a ↦ Real.log (total k t a))
      (rate k t) h (fun z hz ↦
        (deriv_log k ht (hy.trans hz.1)).continuousAt.continuousWithinAt)
      (fun z hz ↦ deriv_log k ht (hy.trans hz.1.le))
    have hl := (le_div_iff₀ (sub_pos.mpr h)).mp
      ((rate_anti k ht (hy.trans hz.1.le) hz.2.le).trans he.le)
    linarith only [hl]

theorem taylor_pair (k : ℕ) {t : ℝ} (ht : 0 ≤ t) {r : ℝ} {x y z : G}
    (h : PairClose R x y z r) :
    |Real.log (wPoly G R t k x) + Real.log (wPoly G R t k z) -
      2 * Real.log (wPoly G R t k y)| ≤ charge t r := by
  let C := frobNorm (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let v := shiftedChar G R y
  let u := shiftedChar G R x
  let w := shiftedChar G R z
  have hv := zero_le_one.trans (shiftedChar_bounds G R y).1
  have hu := zero_le_one.trans (shiftedChar_bounds G R x).1
  have hw := zero_le_one.trans (shiftedChar_bounds G R z).1
  refine abs_le.mpr ⟨by linarith only [log_char k ht h], ?_⟩
  have he : u + w - 2 * v ≤ C * r ^ 2 := by
    unfold u v w shiftedChar C
    linarith only [(abs_le.mp (pairClose_charPlaq R h).2).2]
  have hs := rate_bounds k ht hv
  have hc : 0 ≤ C * r ^ 2 := mul_nonneg (frobNorm_nonneg _) (sq_nonneg _)
  change Real.log (total k t u) + Real.log (total k t w) -
    2 * Real.log (total k t v) ≤ t * (C + 2 * C ^ 2) * r ^ 2
  have hb : 0 ≤ t * C ^ 2 * r ^ 2 := mul_nonneg (mul_nonneg ht (sq_nonneg _)) (sq_nonneg _)
  linarith only [log_upper k ht hv hu, log_upper k ht hv hw,
    mul_le_mul_of_nonneg_left he hs.1, mul_le_mul_of_nonneg_right hs.2 hc, hb]

end Taylor

section Responses

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] {p : X → ℝ}
  {ι : Type*} {g : ι → X}

def response (u : X) (f : X → ℝ) (x : X) := (f (x * u⁻¹) + f (x * u)) / 2 - f x
def score (p : X → ℝ) (u : X) (x : X) := evenRatio p u x - 1

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem response_cont (u : X) {f : X → ℝ} (hf : Continuous f) :
    Continuous (response u f) :=
  (((hf.comp (continuous_id'.mul continuous_const)).add
    (hf.comp (continuous_id'.mul continuous_const))).div_const _).sub hf

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem score_cont (hc : Continuous p) (hp : ∀ x, 0 < p x) (u : X) :
    Continuous (score p u) := (even_cont hc hp u).sub continuous_const

def value (μ : Measure X) (p f : X → ℝ) := ∫ x, p x * f x ∂μ

local notation "E" => value μ p

omit [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
  [BorelSpace X] [IsFiniteMeasure μ] in
theorem value_const (v : ℝ) : E (fun _ ↦ v) = (∫ x, p x ∂μ) * v :=
  integral_mul_const _ _

omit [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
  [BorelSpace X] [IsFiniteMeasure μ] in
theorem value_scale (c : ℝ) (f : X → ℝ) : E (fun x ↦ c * f x) = c * E f := by
  simp only [value, mul_left_comm (p _) c, integral_const_mul]

omit [Group X] [IsTopologicalGroup X] in
theorem value_sub (hc : Continuous p) {f h : X → ℝ} (hf : Continuous f)
    (hh : Continuous h) : E (fun x ↦ f x - h x) = E f - E h := by
  simp only [value, mul_sub]
  exact integral_sub (cInt (hc.mul hf)) (cInt (hc.mul hh))

omit [Group X] [IsTopologicalGroup X] in
theorem value_linear (hc : Continuous p) (s : Finset ι) {F : ι → X → ℝ}
    (h : ∀ i, Continuous (F i)) (c : ι → ℝ) :
    E (fun x ↦ ∑ i ∈ s, c i * F i x) = ∑ i ∈ s, c i * E (F i) := by
  have hi (i) : Integrable (fun x ↦ c i * (p x * F i x)) μ :=
    cInt (continuous_const.mul (hc.mul (h i)))
  simp only [value, Finset.mul_sum, mul_left_comm (p _) (c _)]
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  simp only [integral_const_mul]

variable [μ.IsMulRightInvariant]

theorem response_identity (hc : Continuous p) (hp : ∀ x, 0 < p x) (u : X)
    {f : X → ℝ} (hf : Continuous f) :
    E (response u f) = E (fun x ↦ score p u x * f x) := by
  have hi (z : X) : Integrable (fun x ↦ p x * f (x * z)) μ :=
    cInt (hc.mul (hf.comp (continuous_id'.mul continuous_const)))
  have hf' (z : X) := hf.comp (continuous_id'.mul (continuous_const (y := z)))
  have he (x : X) : score p u x * f x = evenRatio p u x * f x - f x := by
    rw [score, sub_mul, one_mul]
  simp_rw [he]
  unfold response
  erw [value_sub μ hc (f := fun x ↦ (f (x * u⁻¹) + f (x * u)) / 2)
    (((hf' _).add (hf' _)).div_const _) hf,
    value_sub μ hc (f := fun x ↦ evenRatio p u x * f x) ((even_cont hc hp u).mul hf) hf]
  unfold value
  rw [even_move hc hp u hf]
  simp only [← mul_div_assoc, mul_add]
  rw [integral_div, integral_add (hi _) (hi _)]

theorem score_fixed (hc : Continuous p) (hp : ∀ x, 0 < p x)
    {u : X} {f : X → ℝ} (hf : Continuous f) (he : ∀ x, f (x * u) = f x) :
    E (fun x ↦ score p u x * f x) = 0 := by
  rw [← response_identity μ hc hp u hf]
  have hx (x : X) : response u f x = 0 := by
    rw [response, he, Aperanton.FourthPowerCostOfIndependentRotationsInTheWilsonLaw4D.inv_fixed
      he x]
    ring
  simp [value, hx]

theorem score_cross (hc : Continuous p) (hp : ∀ x, 0 < p x)
    {s : Finset ι} (hs : Separate p g s) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hij : j ≠ i) :
    E (fun x ↦ score p (g i) x * score p (g j) x) = 0 :=
  score_fixed μ hc hp (score_cont hc hp _) fun x ↦ congrArg (· - 1) (hs j hj i hi hij x)

theorem score_variance (hc : Continuous p) (hp : ∀ x, 0 < p x)
    {u : X} {K : ℝ} (hk : Bounds p u K) :
    E (fun x ↦ score p u x ^ 2) ≤ loss K * ∫ x, p x ∂μ := by
  have hu := even_cont hc hp u
  have hs := even_square (μ := μ) hc hp hk (w := fun _ ↦ 1)
    continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ rfl)
  simp only [mul_one] at hs
  have hz := score_fixed μ hc hp (u := u) (f := fun _ ↦ 1) continuous_const (fun _ ↦ rfl)
  simp only [mul_one] at hz
  have he (x) : score p u x ^ 2 = evenRatio p u x ^ 2 - 2 * score p u x - 1 := by
    unfold score
    ring
  simp_rw [he]
  have hr := score_cont hc hp u
  rw [value_sub μ hc (f := fun x ↦ evenRatio p u x ^ 2 - 2 * score p u x)
    ((hu.pow 2).sub (continuous_const.mul hr)) continuous_const,
    value_sub μ hc (f := fun x ↦ evenRatio p u x ^ 2) (h := fun x ↦ 2 * score p u x)
      (hu.pow 2) (continuous_const.mul hr), value_scale, hz, value_const]
  unfold value
  linarith only [hs]

end Responses

section Finite

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] {p : X → ℝ}
  {ι : Type*} {g : ι → X} {s : Finset ι}

local notation "E" => value μ p

def form (s : Finset ι) (c : ι → ℝ) (f : ι → X → ℝ) (x : X) :=
  ∑ i ∈ s, c i * f i x

omit [Group X] [IsTopologicalGroup X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem form_cont (s : Finset ι) (c : ι → ℝ)
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (form s c f) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hf i)

omit [Group X] [IsTopologicalGroup X] in
theorem form_pair (hp : Continuous p) (s : Finset ι) (c : ι → ℝ)
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) {z : X → ℝ} (hz : Continuous z) :
    E (fun x ↦ form s c f x * z x) =
      ∑ i ∈ s, c i * E (fun x ↦ f i x * z x) := by
  simp only [form, Finset.sum_mul, mul_assoc]
  exact value_linear μ hp s (F := fun i x ↦ f i x * z x) (fun i ↦ (hf i).mul hz) c

variable [μ.IsMulRightInvariant]

theorem summed_score (hc : Continuous p) (hp : ∀ x, 0 < p x)
    (hs : Separate p g s) {K : ℝ} (hk : ∀ i ∈ s, Bounds p (g i) K)
    (c : ι → ℝ) :
    E (fun x ↦ form s c (fun i ↦ score p (g i)) x ^ 2) ≤
      loss K * (∑ i ∈ s, c i ^ 2) * ∫ x, p x ∂μ := by
  classical
  let v := fun i ↦ score p (g i)
  have hv (i) : Continuous (v i) := score_cont hc hp _
  let F := form s c v
  have he (i : ι) (hi : i ∈ s) : E (fun x ↦ v i x * F x) =
      c i * E (fun x ↦ v i x ^ 2) := by
    simp_rw [mul_comm (v i _)]
    rw [form_pair μ hc s c hv (hv i), Finset.sum_eq_single_of_mem i hi]
    · simp only [sq]
    · intro j hj hji
      rw [show E (fun x ↦ v j x * v i x) = 0 from score_cross μ hc hp hs hj hi hji.symm,
        mul_zero]
  change E (fun x ↦ F x ^ 2) ≤ _
  simp_rw [sq (F _)]
  rw [form_pair μ hc s c hv (form_cont s c hv), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [he i hi, ← mul_assoc, ← sq]
  exact (mul_le_mul_of_nonneg_left (score_variance μ hc hp (hk i hi))
    (sq_nonneg (c i))).trans_eq (by ring)

def moving (s : Finset ι) (c : ι → ℝ) (g : ι → X) (f : X → ℝ) :=
  form s c (fun i ↦ response (g i) f)

theorem centered_change (hc : Continuous p) (hp : ∀ x, 0 < p x)
    (g : ι → X) (s : Finset ι) {f : X → ℝ} (hf : Continuous f) (c : ι → ℝ) (v : ℝ) :
    E (moving s c g f) =
      E (fun x ↦ form s c (fun i ↦ score p (g i)) x * (f x - v)) := by
  unfold moving
  unfold form
  rw [value_linear μ hc s (F := fun i ↦ response (g i) f) (fun i ↦ response_cont _ hf)]
  erw [form_pair μ hc s c (f := fun i ↦ score p (g i)) (z := fun x ↦ f x - v)
    (fun i ↦ score_cont hc hp _) (hf.sub continuous_const)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← response_identity μ hc hp (g i) (f := fun x ↦ f x - v) (hf.sub continuous_const)]
  have he : response (g i) (fun x ↦ f x - v) = response (g i) f := by
    funext x
    unfold response
    ring
  rw [he]

theorem summed_change (hc : Continuous p) (hp : ∀ x, 0 < p x)
    (hs : Separate p g s) {K : ℝ} (hk : ∀ i ∈ s, Bounds p (g i) K)
    {f : X → ℝ} (hf : Continuous f) (c : ι → ℝ) (v : ℝ) :
    2 * E (moving s c g f) - E (fun x ↦ (f x - v) ^ 2) ≤
      E (fun _ ↦ loss K * ∑ i ∈ s, c i ^ 2) := by
  let U := form s c (fun i ↦ score p (g i))
  have hu : Continuous U := form_cont s c (fun i ↦ score_cont hc hp _)
  rw [centered_change μ hc hp g s hf c v, value_const, mul_comm (∫ x, p x ∂μ)]
  refine le_trans ?_ (summed_score μ hc hp hs hk c)
  have hz : Continuous (fun x ↦ f x - v) := hf.sub continuous_const
  rw [← value_scale, ← value_sub μ hc (f := fun x ↦ 2 * (U x * (f x - v)))
    (h := fun x ↦ (f x - v) ^ 2) (continuous_const.mul (hu.mul hz)) (hz.pow 2)]
  exact integral_mono (cInt (hc.mul ((continuous_const.mul (hu.mul hz)).sub (hz.pow 2))))
    (cInt (hc.mul (hu.pow 2))) fun x ↦ mul_le_mul_of_nonneg_left
      (show 2 * (U x * (f x - v)) - (f x - v) ^ 2 ≤ U x ^ 2 by
        linarith only [sq_nonneg (U x - (f x - v))]) (hp x).le

end Finite

section Middle

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {t : ℝ} (k : ℕ)
local notation "X" => Config S
local notation "Z" => Link3D S
local notation "Y" => Plaquette3D S
local notation "μS" => sliceHaar3D G S
local notation "H" => halfSpat3D G R t k
local notation "W" => wPoly G R t k

def law (k : ℕ) (t : ℝ) (x z y : X) := raw t k x y * raw t k z y

theorem law_cont (t : ℝ) (x z : X) : Continuous (law k t x z) :=
  by
    have hc (u : X) : Continuous (raw t k u) :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_rawSliceFeat G R t i)
    exact (hc x).mul (hc z)

theorem law_pos (ht : 0 ≤ t) (x z y : X) : 0 < law k t x z y :=
  mul_pos (raw_positive t k ht _ _) (raw_positive t k ht _ _)

def face (k : ℕ) (t : ℝ) (p : Y) (y : X) :=
  Real.log (wPoly G R t k (plaquetteHolonomy3D y p))

def side (k : ℕ) (t : ℝ) (x : X) (i : Z) (y : X) :=
  Real.log (wPoly G R t k (y i * (x i)⁻¹))

theorem log_law (ht : 0 ≤ t) (x z y : X) :
    Real.log (law k t x z y) =
      Real.log (H x) + Real.log (H z) + ∑ p, face k t p y +
        (∑ i, side k t x i y) + ∑ i, side k t z i y := by
  have hp (u : G) := zero_lt_one.trans_le (wPoly_bounds G R ht k u).1
  have hq (x : X) : 0 < ∏ i, W (y i * (x i)⁻¹) := Finset.prod_pos fun _ _ ↦ hp _
  have hs : 0 < spatWeight3D G R t k y := Finset.prod_pos fun _ _ ↦ hp _
  have he (x : X) : Real.log (raw t k x y) =
      Real.log (spatWeight3D G R t k y) / 2 + Real.log (H x) +
        ∑ i, side k t x i y := by
    rw [raw_symm t k]
    unfold raw
    rw [sum_rawSliceFeat_mul G R ht, Real.log_mul
      (mul_pos (spatial_pos S t k ht y) (spatial_pos S t k ht x)).ne' (hq x).ne',
      Real.log_mul (spatial_pos S t k ht y).ne' (spatial_pos S t k ht x).ne',
      Real.log_prod (fun _ _ ↦ (hp _).ne')]
    change Real.log (Real.sqrt (spatWeight3D G R t k y)) + _ + _ = _
    rw [Real.log_sqrt hs.le]
    rfl
  rw [law, Real.log_mul (raw_positive t k ht _ _).ne' (raw_positive t k ht _ _).ne',
    he, he]
  have hh : Real.log (spatWeight3D G R t k y) = ∑ p, face k t p y := by
    exact Real.log_prod (fun _ _ ↦ (hp _).ne')
  rw [hh]
  ring

def second (f : X → ℝ) (g y : X) := f (y * g) + f (y * g⁻¹) - 2 * f y

omit [∀ i, NeZero (S i)] in
theorem second_sum {ι : Type} [Fintype ι] (f : ι → X → ℝ) (g y : X) :
    second (fun x ↦ ∑ i, f i x) g y = ∑ i, second (f i) g y := by
  simp only [second, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem face_bound (ht : 0 ≤ t) (g y : X) :
    |second (fun u ↦ ∑ p, face k t p u) g y| ≤ spatialPrice t g := by
  rw [second_sum (face k t)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun p _ ↦ taylor_pair k ht (plaq_close y g p))

theorem side_bound (ht : 0 ≤ t) (x g y : X) :
    |second (fun u ↦ ∑ i, side k t x i u) g y| ≤ timePrice t g := by
  rw [second_sum (side k t x)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have he := edge_close y g 1 i (x i)⁻¹
  simp only [gauge3D, Pi.one_apply, inv_one, one_mul, mul_one] at he
  exact taylor_pair k ht he

theorem law_bounds (ht : 0 ≤ t) (x z g : X) :
    Bounds (law k t x z) g (totalPrice t g) := by
  intro y
  have hp := law_pos k ht x z
  have h₁ := abs_le.mp (face_bound k ht g y)
  have h₂ := abs_le.mp (side_bound k ht x g y)
  have h₃ := abs_le.mp (side_bound k ht z g y)
  have hl := price_le ht g
  unfold price at hl
  unfold second at h₁ h₂ h₃
  have hv (u : X) : 0 < ratio (law k t x z) u y := div_pos (hp _) (hp _)
  rw [Real.log_mul (hv _).ne' (hv _).ne', ratio, ratio, Real.log_div (hp _).ne' (hp _).ne',
    Real.log_div (hp _).ne' (hp _).ne', log_law k ht, log_law k ht, log_law k ht]
  exact abs_le.mpr ⟨by linarith only [h₁, h₂, h₃, hl], by linarith only [h₁, h₂, h₃, hl]⟩

end Middle

section Colours

variable {S : Fin 3 → ℕ}
local notation "X" => Config S
local notation "Z" => Link3D S
local notation "Y" => Plaquette3D S

def rotate (g : X) (i : Z) : X := fun e ↦ if e = i then g i else 1

theorem inv_rotate (g : X) (i : Z) : (rotate g i)⁻¹ = rotate g⁻¹ i := by
  funext e
  by_cases h : e = i <;> simp [rotate, h]

def Incident (p : Plaquette3D S) (e : Z) :=
  e = (p.1, p.2.1.1) ∨ e = (shiftSite3D p.1 p.2.1.1, p.2.1.2) ∨
    e = (shiftSite3D p.1 p.2.1.2, p.2.1.1) ∨ e = (p.1, p.2.1.2)

variable (hS : ∀ i, 2 ∣ S i)

def parity (x : Site3D S) : ZMod 2 := ∑ i, ZMod.castHom (hS i) (ZMod 2) (x i)

theorem parity_shift (x : Site3D S) (a : Fin 3) :
    parity hS (shiftSite3D x a) = parity hS x + 1 := by
  have h (i : Fin 3) : ZMod.castHom (hS i) (ZMod 2) (shiftSite3D x a i) =
      ZMod.castHom (hS i) (ZMod 2) (x i) + if i = a then 1 else 0 := by
    by_cases hi : i = a
    · subst i
      simp only [shiftSite3D, Function.update_self, map_add, map_one, ite_true]
    · simp [shiftSite3D, hi]
  simp only [parity, h, Finset.sum_add_distrib]
  simp

theorem parallel_face {i j : Link3D S} (hd : i.2 = j.2) (hp : parity hS i.1 = parity hS j.1)
    (hn : i ≠ j) (p : Plaquette3D S) (hi : Incident p i) (hj : Incident p j) : False := by
  have he := ne_of_lt p.2.2
  have hi' (x : ZMod 2) : x ≠ x + 1 := by
    intro h
    exact zero_ne_one (α := ZMod 2) (add_left_cancel ((add_zero x).trans h))
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
    simp only at hd hp <;> first
    | exact hn rfl
    | exact he hd
    | exact he hd.symm
    | rw [parity_shift] at hp; exact hi' _ hp
    | rw [parity_shift] at hp; exact hi' _ hp.symm

def colour (i : Z) := (i.2, parity hS i.1)

def row (h : Fin 3 × ZMod 2) [∀ i, NeZero (S i)] :=
  Finset.univ.filter fun i : Z ↦ colour hS i = h

theorem fixed_face {p : Y} {i : Z} (hi : ¬ Incident p i)
    (k : ℕ) (t : ℝ) (g y : X) : face k t p (y * rotate g i) = face k t p y := by
  unfold Incident at hi
  push Not at hi
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hi
  simp [face, plaquetteHolonomy3D, rotate, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃, Ne.symm h₄]

theorem fixed_side {e i : Z} (he : e ≠ i) (k : ℕ) (t : ℝ) (x g y : X) :
    side k t x e (y * rotate g i) = side k t x e y := by
  simp [side, rotate, he]

theorem commute {i j : Z} (h : i ≠ j) (g v : X) :
    rotate g i * rotate v j = rotate v j * rotate g i := by
  funext e
  by_cases he : e = i
  · subst e
    simp [rotate, h]
  · simp [rotate, he]

def diff (u : X) (f : X → ℝ) (x : X) := f (x * u) - f x

theorem diff_fixed {f : X → ℝ} {i j : Z} (hn : i ≠ j)
    (hf : (∀ u y, f (y * rotate u i) = f y) ∨
      (∀ u y, f (y * rotate u j) = f y)) (g v x : X) :
    diff (rotate g i) f (x * rotate v j) = diff (rotate g i) f x := by
  rcases hf with hi|hj
  · simp [diff, hi]
  · rw [diff, diff, mul_assoc, ← commute hn, ← mul_assoc, hj, hj]

variable [∀ i, NeZero (S i)] {t : ℝ} (k : ℕ)

theorem log_diff (ht : 0 ≤ t) (x z u y : X) :
    Real.log (ratio (law k t x z) u y) =
      ∑ p, diff u (face k t p) y +
        (∑ i, diff u (side k t x i) y) + ∑ i, diff u (side k t z i) y := by
  have hp := law_pos k ht x z
  rw [ratio, Real.log_div (hp _).ne' (hp _).ne', log_law k ht, log_law k ht]
  simp only [diff, Finset.sum_sub_distrib]
  ring

theorem ratio_fixed (ht : 0 ≤ t) (x z g v : X) {i j : Z}
    (hc : colour hS i = colour hS j) (hn : i ≠ j) (y : X) :
    ratio (law k t x z) (rotate g i) (y * rotate v j) =
      ratio (law k t x z) (rotate g i) y := by
  have hp := law_pos k ht x z
  have hr (w : X) : 0 < ratio (law k t x z) (rotate g i) w := div_pos (hp _) (hp _)
  have h₁ (p : Y) : diff (rotate g i) (face k t p) (y * rotate v j) =
      diff (rotate g i) (face k t p) y := by
    apply diff_fixed hn
    by_cases hi : Incident p i
    · have hj := parallel_face hS (congrArg Prod.fst hc) (congrArg Prod.snd hc) hn p hi
      exact Or.inr (fixed_face hj k t)
    · exact Or.inl (fixed_face hi k t)
  have h₂ (a : X) (e : Z) : diff (rotate g i) (side k t a e) (y * rotate v j) =
      diff (rotate g i) (side k t a e) y := by
    apply diff_fixed hn
    by_cases he : e = i
    · subst e
      exact Or.inr (fixed_side hn k t a)
    · exact Or.inl (fixed_side he k t a)
  apply Real.log_injOn_pos (hr _) (hr _)
  simp only [log_diff k ht, h₁, h₂]

theorem separate (ht : 0 ≤ t) (x z g : X) (h : Fin 3 × ZMod 2) :
    Separate (law k t x z) (rotate g) (row hS h) := by
  intro i hi j hj hn y
  have hc := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  simp only [evenRatio, inv_rotate, ratio_fixed hS k ht x z _ g hc hn y]

theorem single_price (t : ℝ) (g : X) (i : Z) :
    totalPrice t (rotate g i) = 18 * t * factor * turn (g i) ^ 2 := by
  unfold totalPrice distanceSq
  rw [Finset.sum_eq_single i]
  · simp only [rotate, ite_true]
  · intro j _ hj
    simp [rotate, hj, turn, su2FundRep.ρ_one, Aperanton.SimpleLieMatrixReduction4D.frobNorm]
  · simp

end Colours

section Transfer

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {t : ℝ} {k : ℕ} {b : Modes S k}
local notation "X" => Config S
local notation "Z" => Link3D S
local notation "μS" => sliceHaar3D G S
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "P" => mean S t k b
local notation "K" => transition S t k b

theorem one_sided {p f : X → ℝ} (hp : Continuous p) (hn : ∀ x, 0 ≤ p x)
    (hf : Continuous f) : value μS p f ≤ 0 ↔
      Window (Real.log 2) (value μS p (fun x ↦ 2 * |f x| - f x * (-1)))
        (value μS p (fun x ↦ |f x|)) := by
  have hm := integral_mono (μ := μS) (f := fun x ↦ p x * (-f x))
    (g := fun x ↦ p x * |f x|) (cInt (hp.mul hf.neg)) (cInt (hp.mul hf.abs))
    (fun x ↦ mul_le_mul_of_nonneg_left (neg_le_abs _) (hn x))
  simp only [mul_neg, integral_neg] at hm
  have ha : 0 ≤ value μS p (fun x ↦ |f x|) :=
    integral_nonneg fun x ↦ mul_nonneg (hn x) (abs_nonneg _)
  have he (x : X) : f x * (-1) = (-1 : ℝ) * f x := mul_comm _ _
  simp_rw [he]
  rw [value_sub μS hp (f := fun x ↦ 2 * |f x|) (h := fun x ↦ -1 * f x)
    (continuous_const.mul hf.abs) (continuous_const.mul hf), value_scale, value_scale]
  have hl := Real.exp_log (by norm_num : (0 : ℝ) < 2)
  change -value μS p f ≤ value μS p (fun x ↦ |f x|) at hm
  constructor
  · intro hh
    constructor
    · rw [Real.exp_neg, hl]
      linarith only [ha, hm]
    · rw [hl]
      linarith only [hh]
  · intro hh
    have h := hh.hi
    rw [hl] at h
    linarith only [h]

theorem transfer_nonpos (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (h : ∀ x z, value μS (law k t x z) f ≤ 0) (x : X) : P f x ≤ 0 := by
  let a := fun y ↦ 2 * |f y| - f y * (-1)
  let c := fun y ↦ |f y|
  have ha : Continuous a :=
    (continuous_const.mul hf.abs).sub (hf.mul continuous_const)
  have hw (u z : X) : Window (Real.log 2)
      (bridge (raw t k) u z a) (bridge (raw t k) u z c) :=
    (one_sided (law_cont k t u z) (fun y ↦ (law_pos k ht u z y).le) hf).mp (h u z)
  exact (one_sided (transition_cont S t k b x) (fun y ↦ (transition_pos S t k ht hb x y).le)
    hf).mpr (predict S t k ht hb ha hf.abs (project_both ht k ha hf.abs hw) x)

def spread (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ) (b : Modes S k)
    (f : Config S → ℝ) (x : Config S) :=
  mean S t k b (fun y ↦ (f y - mean S t k b f x) ^ 2) x

theorem transfer_change (ht : 0 ≤ t) (hb : E b = Λ) (hS : ∀ i, 2 ∣ S i)
    (g : X) (h : Fin 3 × ZMod 2) {M : ℝ}
    (hg : ∀ i, 18 * t * factor * turn (g i) ^ 2 ≤ M)
    {f : X → ℝ} (hf : Continuous f) (c : Z → ℝ) (x : X) :
    2 * (∑ i ∈ row hS h, c i * P (response (rotate g i) f) x) -
      spread S t k b f x ≤ loss M * ∑ i ∈ row hS h, c i ^ 2 := by
  let u := moving (row hS h) c (rotate g) f
  let v := fun y ↦ (f y - P f x) ^ 2
  let d := loss M * ∑ i ∈ row hS h, c i ^ 2
  let F := fun y ↦ 2 * u y - v y - d
  have hu : Continuous u := form_cont _ _ (fun i ↦ response_cont (rotate g i) hf)
  have hv : Continuous v := (hf.sub continuous_const).pow 2
  have ha : Continuous (fun y ↦ 2 * u y - v y) := (continuous_const.mul hu).sub hv
  have hc : Continuous F := ha.sub continuous_const
  have he (p : X → ℝ) (hp : Continuous p) : value μS p F =
      2 * value μS p u - value μS p v - value μS p (fun _ ↦ d) := by
    unfold F
    rw [value_sub μS hp ha continuous_const,
      value_sub μS hp (f := fun y ↦ 2 * u y) (continuous_const.mul hu) hv, value_scale]
  have hs (a z : X) : value μS (law k t a z) F ≤ 0 := by
    let _ : Measure.IsMulRightInvariant μS := by unfold sliceHaar3D; infer_instance
    have hk (i : Z) (_ : i ∈ row hS h) : Bounds (law k t a z) (rotate g i) M := by
      intro y
      exact (law_bounds k ht a z (rotate g i) y).trans ((single_price t g i).le.trans (hg i))
    rw [he _ (law_cont k t a z)]
    exact sub_nonpos.mpr (summed_change μS (law_cont k t a z) (law_pos k ht a z)
      (separate hS k ht a z g h) hk hf c (P f x))
  have hm : value μS (K x) F ≤ 0 := transfer_nonpos ht hb hc hs x
  rw [he _ (transition_cont S t k b x), value_const μS d,
    transition_mass S t k ht hb, one_mul] at hm
  have hh : value μS (K x) v = spread S t k b f x := rfl
  unfold u moving form at hm
  rw [value_linear μS (transition_cont S t k b x) _
    (F := fun i ↦ response (rotate g i) f) (fun i ↦ response_cont (rotate g i) hf), hh] at hm
  exact sub_nonpos.mp hm

end Transfer

section Global

open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D (mean_cont stationary)

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {t : ℝ} {k : ℕ} {b : Modes S k}
local notation "X" => Config S
local notation "Z" => Link3D S
local notation "μS" => sliceHaar3D G S
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "P" => mean S t k b
local notation "K" => transition S t k b
local notation "V" => vacuum S t k b
local notation "W" => spread S t k b

theorem spread_nonneg (ht : 0 ≤ t) (hb : E b = Λ) (f : X → ℝ) (x : X) :
    0 ≤ W f x :=
  integral_nonneg fun y ↦ mul_nonneg (transition_pos S t k ht hb x y).le (sq_nonneg _)

theorem spread_eq (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f) (x : X) :
    W f x = P (fun y ↦ f y ^ 2) x - P f x ^ 2 := by
  let v := P f x
  have he (y : X) : K x y * (f y - v) ^ 2 =
      K x y * f y ^ 2 + v ^ 2 * K x y - 2 * v * (K x y * f y) := by ring
  have hc := transition_cont S t k b x
  have h₀ : Integrable (fun y ↦ K x y * f y ^ 2) μS := cInt (hc.mul (hf.pow 2))
  have h₁ : Integrable (fun y ↦ v ^ 2 * K x y) μS := cInt (continuous_const.mul hc)
  have h₂ : Integrable (fun y ↦ 2 * v * (K x y * f y)) μS :=
    cInt (continuous_const.mul (hc.mul hf))
  change (∫ y, K x y * (f y - v) ^ 2 ∂μS) = _
  simp_rw [he]
  erw [integral_sub (h₀.add h₁) h₂, integral_add h₀ h₁, integral_const_mul,
    integral_const_mul, transition_mass S t k ht hb]
  unfold v mean
  ring

theorem one_row (ht : 0 ≤ t) (hb : E b = Λ) (hS : ∀ i, 2 ∣ S i)
    (g : X) (h : Fin 3 × ZMod 2) {M : ℝ} (hm : 0 < M)
    (hg : ∀ i, 18 * t * factor * turn (g i) ^ 2 ≤ M) {f : X → ℝ}
    (hf : Continuous f) (x : X) :
    ∑ i ∈ row hS h, P (response (rotate g i) f) x ^ 2 ≤ loss M * W f x := by
  let u := fun i ↦ P (response (rotate g i) f) x
  let A := ∑ i ∈ row hS h, u i ^ 2
  let d := loss M
  have hd : 0 < d := sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hm))
  have hv := transfer_change ht hb hS g h hg hf (fun i ↦ u i / d) x
  have h₁ (i) : u i / d * P (response (rotate g i) f) x = u i ^ 2 / d := by
    change u i / d * u i = _
    rw [div_mul_eq_mul_div, sq]
  simp_rw [h₁, div_pow] at hv
  rw [← Finset.sum_div, ← Finset.sum_div] at hv
  change 2 * (A / d) - W f x ≤ d * (A / d ^ 2) at hv
  field_simp at hv
  change A ≤ d * W f x
  linarith only [hv]

def allResponses (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ) (b : Modes S k)
    (g : Config S) (f : Config S → ℝ) (x : Config S) :=
  ∑ i, mean S t k b (response (rotate g i) f) x ^ 2

local notation "A" => allResponses S t k b

theorem all_links (ht : 0 ≤ t) (hb : E b = Λ) (hS : ∀ i, 2 ∣ S i)
    (g : X) {M : ℝ} (hm : 0 < M) (hg : ∀ i, 18 * t * factor * turn (g i) ^ 2 ≤ M)
    {f : X → ℝ} (hf : Continuous f) (x : X) :
    A g f x ≤ 6 * loss M * W f x := by
  unfold allResponses
  rw [← Finset.sum_fiberwise Finset.univ (colour hS)]
  refine (Finset.sum_le_sum fun h _ ↦ one_row ht hb hS g h hm hg hf x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card,
    nsmul_eq_mul]
  push_cast
  ring

def energy (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ) (b : Modes S k)
    (f : Config S → ℝ) := ∫ x, vacuum S t k b x ^ 2 * f x ^ 2 ∂sliceHaar3D G S

def expense (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ) (b : Modes S k)
    (g : Config S) (f : Config S → ℝ) :=
  ∫ x, vacuum S t k b x ^ 2 * allResponses S t k b g f x ∂sliceHaar3D G S

local notation "B" => energy S t k b
local notation "D" => expense S t k b

theorem drop (ht : 0 ≤ t) (hb : E b = Λ) (hS : ∀ i, 2 ∣ S i)
    (g : X) {M : ℝ} (hm : 0 < M) (hg : ∀ i, 18 * t * factor * turn (g i) ^ 2 ≤ M)
    {f : X → ℝ} (hf : Continuous f) :
    D g f ≤ 6 * loss M * (B f - B (P f)) := by
  have h₀ := (vacuum_cont S t k b).pow 2
  have h₁ : Continuous (A g f) := continuous_finsetSum _ fun i _ ↦
    (mean_cont S t k ht hb (response_cont (rotate g i) hf)).pow 2
  have h₂ : Integrable (fun x ↦ V x ^ 2 * P (fun y ↦ f y ^ 2) x) μS :=
    cInt (h₀.mul (mean_cont S t k ht hb (hf.pow 2)))
  have h₃ : Integrable (fun x ↦ V x ^ 2 * P f x ^ 2) μS :=
    cInt (h₀.mul ((mean_cont S t k ht hb hf).pow 2))
  have he : B f = ∫ x, V x ^ 2 * P (fun y ↦ f y ^ 2) x ∂μS :=
    (stationary S t k ht hb (f := fun y ↦ f y ^ 2) (hf.pow 2)).symm
  rw [he, energy, ← integral_sub h₂ h₃, ← integral_const_mul]
  refine integral_mono (cInt (h₀.mul h₁)) ((h₂.sub h₃).const_mul _) (fun x ↦ ?_)
  change V x ^ 2 * A g f x ≤
    6 * loss M * (V x ^ 2 * P (fun y ↦ f y ^ 2) x - V x ^ 2 * P f x ^ 2)
  rw [← mul_sub, mul_left_comm (6 * loss M), ← spread_eq ht hb hf]
  exact mul_le_mul_of_nonneg_left (all_links ht hb hS g hm hg hf x) (sq_nonneg _)

theorem telescope (ht : 0 ≤ t) (hb : E b = Λ) (hS : ∀ i, 2 ∣ S i)
    {M : ℝ} (hm : 0 < M) (g : ℕ → X) (hg : ∀ n i, 18 * t * factor * turn (g n i) ^ 2 ≤ M)
    {f : X → ℝ} (hf : Continuous f) (n : ℕ) :
    ∑ l ∈ Finset.range n, D (g l) (P^[l] f) ≤ 6 * loss M * (B f - B (P^[n] f)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : Continuous (P^[n] f) := by
      clear ih
      induction n with
      | zero => exact hf
      | succ m h =>
        rw [Function.iterate_succ_apply']
        exact mean_cont S t k ht hb h
    rw [Finset.sum_range_succ, Function.iterate_succ_apply']
    linarith only [ih, drop ht hb hS (g n) hm (hg n) hc]

theorem summable_expense (ht : 0 ≤ t) (hb : E b = Λ) (hS : ∀ i, 2 ∣ S i)
    {M : ℝ} (hm : 0 < M) (g : ℕ → X) (hg : ∀ n i, 18 * t * factor * turn (g n i) ^ 2 ≤ M)
    {f : X → ℝ} (hf : Continuous f) :
    Summable (fun l ↦ D (g l) (P^[l] f)) := by
  refine summable_of_sum_range_le (c := 6 * loss M * B f) (fun n ↦ ?_) (fun n ↦ ?_)
  · exact integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · refine (telescope ht hb hS hm g hg hf n).trans ?_
    exact mul_le_mul_of_nonneg_left (sub_le_self _
      (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg (by norm_num) (loss_nn _))

theorem fourth_telescope (ht : 0 ≤ t) (hb : E b = Λ) (hS : ∀ i, 2 ∣ S i)
    {M : ℝ} (hm : 0 < M) (hu : M ≤ 1 / 2) (g : ℕ → X)
    (hg : ∀ n i, 18 * t * factor * turn (g n i) ^ 2 ≤ M)
    {f : X → ℝ} (hf : Continuous f) (n : ℕ) :
    ∑ l ∈ Finset.range n, D (g l) (P^[l] f) ≤ 24 * M ^ 2 * B f := by
  refine (telescope ht hb hS hm g hg hf n).trans ?_
  have hl : 6 * loss M ≤ 24 * M ^ 2 := by linarith only [small_loss hm.le hu]
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ ?_)
    (mul_nonneg (by norm_num) (loss_nn M))).trans (mul_le_mul_of_nonneg_right hl ?_) <;>
    exact integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem mode_response (ht : 0 ≤ t) (hb : E b = Λ) (hS : ∀ i, 2 ∣ S i)
    (g : X) {M : ℝ} (hm : 0 < M) (hg : ∀ i, 18 * t * factor * turn (g i) ^ 2 ≤ M)
    (i : Modes S k) :
    D g (relative S t k b i) ≤ 6 * loss M * (1 - (E i / Λ) ^ 2) * E i := by
  let u := relative S t k b i
  have hv (x : X) : P u x = (E i / Λ) * u x := relative_eigen S t k ht hb i x
  have he : B u = E i := by
    have hr (x : X) : V x ^ 2 * u x ^ 2 = wave S t k i x * wave S t k i x := by
      have hp := vacuum_pos S t k ht hb x
      unfold u relative
      field_simp
    unfold energy
    simp_rw [hr]
    simpa using wave_inner S t k i i
  have he' : B (P u) = (E i / Λ) ^ 2 * E i := by
    have hu (x : X) : V x ^ 2 * P u x ^ 2 = (E i / Λ) ^ 2 * (V x ^ 2 * u x ^ 2) := by
      rw [hv, mul_pow, mul_left_comm]
    refine Eq.trans ?_ (congrArg ((E i / Λ) ^ 2 * ·) he)
    unfold energy
    simp_rw [hu, integral_const_mul]
  refine (drop ht hb hS g hm hg (relative_cont S t k ht hb i)).trans_eq ?_
  change 6 * loss M * (B u - B (P u)) = _
  rw [he, he']
  ring

end Global

section Intervals

open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (band_bound)

theorem interval_all {j L : ℕ} [NeZero L] (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    {b : Modes (space L) (4 * j)}
    (hb : gramEig G (space L) R t (4 * j) b = gramTopEig G (space L) R t (4 * j))
    (g : ℕ → Config (space L))
    (hg : ∀ n i, 6 * (j : ℝ) * factor * turn (g n i) ^ 2 ≤ 1)
    {f : Config (space L) → ℝ} (hf : Continuous f) (n : ℕ) :
    let P := mean (space L) t (4 * j) b
    ∑ l ∈ Finset.range n, expense (space L) t (4 * j) b (g l) (P^[l] f) ≤
      6 * energy (space L) t (4 * j) b f := by
  obtain ⟨hp, hu⟩ := band_bound hj ht
  have hS : ∀ i, 2 ∣ space L i := fun _ ↦ dvd_mul_right _ _
  have ha (l : ℕ) (i) : 18 * t * factor * turn (g l i) ^ 2 ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right hu (mul_nonneg factor_nn (sq_nonneg (turn (g l i))))
    linarith only [h, hg l i]
  have h := fourth_telescope hp.le hb hS (by norm_num : (0 : ℝ) < 1 / 2)
    le_rfl g ha hf n
  norm_num at h
  exact h

end Intervals

end Aperanton.SimultaneousLocalRotationResponsesOfTheWilsonTransition4D
