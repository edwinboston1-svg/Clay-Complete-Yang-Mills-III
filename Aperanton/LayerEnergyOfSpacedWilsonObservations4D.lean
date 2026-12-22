import Aperanton.ConditionalResamplingOfSeparatedColumnsOfTheWilsonStrip4D

/-!
# The resampling error for an average of separated observations

The residual covariance between different observation times is
small. Compare each diagonal term to the loss in moving to the next
observation. A bound on the sum of those successive losses then
gives an inverse square of the observation count, together with
the explicitly accumulated covariance error.
-/

noncomputable section

open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
open Aperanton.PersistenceUnderConditionalWilsonResamplingSchedules4D
  (pairing pairing_comm square_cost)
open Aperanton.AlternatingRetainedTimesOnAFullWilsonLine4D (Uniform)
open Aperanton.DistantTestsOfAConditionallyResampledWilsonLine4D (Bounded)
open Aperanton.ConditionalResamplingOfSeparatedColumnsOfTheWilsonStrip4D

namespace Aperanton.LayerEnergyOfSpacedWilsonObservations4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "R" => su2FundRep
variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {N : ℕ}
local notation "Z" => Link3D S
local notation "Ω" => History S N
local notation "Y" => C(Ω, ℝ)
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def average (n : ℕ) (F : ℕ → Y) : Y := (n : ℝ)⁻¹ • ∑ i ∈ range n, F i

omit [∀ i, NeZero (S i)] in
theorem average_apply (n : ℕ) (F : ℕ → Y) (a : Ω) :
    average n F a = (n : ℝ)⁻¹ * ∑ i ∈ range n, F i a := by
  simp only [average, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.sum_apply]

omit [∀ i, NeZero (S i)] in
theorem average_bounded {n : ℕ} (hn : 0 < n) {F : ℕ → Y}
    (h : ∀ i < n, Bounded (F i)) : Bounded (average n F) := by
  intro a
  rw [average_apply, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i hi ↦ h i (mem_range.mp hi) a)) (by positivity)).trans ?_
  simp [inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0)]

section Pairing

variable {w : History S N → ℝ} (hw : Continuous w)

include hw in
theorem pairing_minus (f g h : Y) :
    pairing w (f - g) h = pairing w f h - pairing w g h := by
  have hi (u : Y) : Integrable (fun a ↦ w a * (u a * h a)) πN :=
    cInt (hw.mul (u.continuous.mul h.continuous))
  unfold pairing
  rw [← integral_sub (hi f) (hi g)]
  exact integral_congr_ae (ae_of_all _ fun a ↦ by
    simp only [ContinuousMap.sub_apply,sub_mul,mul_sub])

include hw in
theorem pairing_average (n : ℕ) (F : ℕ → Y) (g : Y) :
    pairing w (average n F) g = (n : ℝ)⁻¹ * ∑ i ∈ range n, pairing w (F i) g := by
  have hi (i : ℕ) : Integrable (fun a ↦ w a * (F i a * g a)) πN :=
    cInt (hw.mul ((F i).continuous.mul g.continuous))
  unfold pairing
  rw [← integral_finsetSum _ (fun i _ ↦ hi i), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  dsimp only
  rw [average_apply,mul_assoc,mul_left_comm, Finset.sum_mul, Finset.mul_sum]

end Pairing

variable {β : ℝ} {m : ℕ} {q : Modes S m} (ht : 0 ≤ β)
    (hq : gramEig G S R β m q = gramTopEig G S R β m) (x : Config S)
    {L : List (Link3D S)} (hl : L.Pairwise Separate)

local notation "Q" => cylinder ht hq x N
local notation "hc" => cylinder_cont ht hq x N
local notation "hp" => cylinder_pos ht hq x N
local notation "P" => layer ht hq x L

def residual (L : List Z) (f g : Y) :=
  pairing Q f g - pairing Q f (layer ht hq x L g)

local notation "E" => residual ht hq x L

include hl in
theorem residual_comm (f g : Y) : E f g = E g f := by
  unfold residual
  rw [pairing_comm Q f g, layer_symm ht hq x hl f g]

include hl in
theorem residual_self (f : Y) : E f f = cost πN Q f (P f) := by
  have he := layer_test ht hq x L f _ (layer_omits ht hq x hl f)
  rw [pairing_comm Q _ f] at he
  rw [square_cost hc, he]
  unfold residual
  ring

include hl in
theorem residual_nonneg (f : Y) : 0 ≤ E f f := by
  rw [residual_self ht hq x hl]
  exact integral_nonneg fun _ ↦ mul_nonneg (hp _).le (sq_nonneg _)

include hl in
theorem residual_le (f : Y) : E f f ≤ pairing Q f f := by
  have he := layer_test ht hq x L f _ (layer_omits ht hq x hl f)
  rw [pairing_comm Q _ f] at he
  unfold residual
  rw [← he]
  exact sub_le_self _ (integral_nonneg fun _ ↦ mul_nonneg (hp _).le (mul_self_nonneg _))

theorem residual_minus (f g h : Y) : E (f - g) h = E f h - E g h := by
  unfold residual
  rw [pairing_minus hc, pairing_minus hc]
  ring

include hl in
theorem residual_step (f g : Y) : E f f ≤ cost πN Q f g + 2 * E f g := by
  have hh := residual_le ht hq x hl (f - g)
  rw [residual_minus, residual_comm ht hq x hl f (f - g),
    residual_comm ht hq x hl g (f - g), residual_minus, residual_minus,
    residual_comm ht hq x hl g f] at hh
  have hv : pairing Q (f - g) (f - g) = cost πN Q f g := by
    simp only [pairing,cost,ContinuousMap.sub_apply,sq]
  linarith only [hh,hv,residual_nonneg ht hq x hl g]

theorem residual_average (n : ℕ) (F : ℕ → Y) (g : Y) :
    E (average n F) g = (n : ℝ)⁻¹ * ∑ i ∈ range n, E (F i) g := by
  unfold residual
  rw [pairing_average hc, pairing_average hc, sum_sub_distrib, mul_sub]

include hl in
theorem mean_energy {n : ℕ} (hn : 0 < n) (F : ℕ → Y) :
    (n : ℝ) ^ 2 * cost πN Q (average n F) (P (average n F)) =
      ∑ i ∈ range n, ∑ j ∈ range n, E (F i) (F j) := by
  have he (i) : E (F i) (average n F) = (n : ℝ)⁻¹ * ∑ j ∈ range n, E (F i) (F j) := by
    rw [residual_comm ht hq x hl, residual_average]
    exact congrArg (_ * ·) (sum_congr rfl fun _ _ ↦ residual_comm ht hq x hl _ _)
  rw [← residual_self ht hq x hl, residual_average]
  simp_rw [he]
  rw [← Finset.mul_sum]
  have hx : (n : ℝ) ≠ 0 := by positivity
  field_simp

include hl in
theorem energy_bound {n : ℕ} (hn : 0 < n) (F : ℕ → Y) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i < n, ∀ j ≤ n, i ≠ j → E (F i) (F j) ≤ b) :
    (n : ℝ) ^ 2 * cost πN Q (average n F) (P (average n F)) ≤
      (∑ i ∈ range n, cost πN Q (F i) (F (i + 1))) + ((n : ℝ) ^ 2 + 2 * n) * b := by
  rw [mean_energy ht hq x hl hn]
  have hh (i : ℕ) (hi : i ∈ range n) :
      ∑ j ∈ range n, E (F i) (F j) ≤
        cost πN Q (F i) (F (i + 1)) + (2 * b + n * b) := by
    have he := mem_range.mp hi
    have hd := (residual_step ht hq x hl (F i) (F (i + 1))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h i he (i + 1) he (by omega))
        (by norm_num : (0 : ℝ) ≤ 2)))
    have hj (j : ℕ) (hj : j ∈ range n) :
        E (F i) (F j) ≤ (if j = i then E (F i) (F i) else 0) + b := by
      by_cases hji : j = i
      · subst j
        simpa only [ite_true] using le_add_of_nonneg_right (a := E (F i) (F i)) hb
      · simpa only [ite_eq_right hji, zero_add] using h i he j (mem_range.mp hj).le (Ne.symm hji)
    have hu := sum_le_sum hj
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left hi, sum_const, card_range, nsmul_eq_mul] at hu
    linarith only [hu,hd]
  have ha := sum_le_sum hh
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at ha
  exact ha.trans_eq (by ring)

include hl in
theorem spaced_energy (hS : ∀ i, 2 ≤ S i) {ε : ℝ} (hε : 0 ≤ ε) {n d : ℕ}
    (h : Uniform β (1 + ε) n) (hd : d = 4 * (n + 1)) {k : ℕ} (hk : 0 < k)
    (τ : ℕ → ℕ) (hτ : ∀ i ≤ k, τ i ≤ N)
    (hs : ∀ i < k, ∀ j ≤ k, i ≠ j → τ i + d ≤ τ j ∨ τ j + d ≤ τ i)
    (F : ℕ → Y) (hf : ∀ i ≤ k, Bounded (F i)) (hu : ∀ i ≤ k, LocalAt L (τ i) (F i)) :
    (k : ℝ) ^ 2 * cost πN Q (average k F) (P (average k F)) ≤
      (∑ i ∈ range k, cost πN Q (F i) (F (i + 1))) +
        ((k : ℝ) ^ 2 + 2 * k) * (L.length * (2 * ε * weight πN Q)) := by
  have hw : 0 ≤ weight πN Q := integral_nonneg fun y ↦ (hp y).le
  refine energy_bound ht hq x hl hk F (by positivity) ?_
  exact fun i hi j hj hij ↦ (le_abs_self _).trans (layer_cross ht hq x hS hε h hd
    (hτ i hi.le) (hτ j hj) (hs i hi j hj hij) hl (hf i hi.le) (hf j hj)
    (hu i hi.le) (hu j hj))

end Aperanton.LayerEnergyOfSpacedWilsonObservations4D
