import Aperanton.SimultaneousLocalRotationResponsesOfTheWilsonTransition4D

/-!
# Learning a Wilson slice one link at a time

Take two neighboring slices under the stationary transfer law before
gauge averaging. For every subset of links form a slice using the new
field there and the old field elsewhere. Prediction of a gauge invariant
observable of the new field needs only these carried values. Its squared
norm increases with each revelation.

Delete the single temporal factor at a switching link. The conditional
mean with this one deletion uses neither value on that link. Comparison
of the two positive weights bounds its error at both neighboring cuts
by the increase in explained square, times exp(4t). A finite interpolation
over all cuts selects a single cut controlling the sum over all links.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D
  (mean mean_cont stationary)
open Aperanton.StraightTransportsBetweenTwoPrescribedWilsonSlices4D
  (raw raw_cont raw_positive raw_symm raw_project raw_same)
open Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D (sum_rawSliceFeat_mul)

namespace Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D

local notation "G" => SU2Group
local notation "R" => su2FundRep

section Selection

variable {I : Type} [Fintype I] [DecidableEq I]

def bit (a : Finset I) (i : I) (x : ℝ) := if i ∈ a then x else 1 - x
def ballot (a : Finset I) (x : ℝ) := ∏ i, bit a i x

def flip (i : I) (a : Finset I) := if i ∈ a then a.erase i else insert i a

omit [Fintype I] in
theorem flip_twice (i : I) : Function.Involutive (flip i) := by
  intro a
  by_cases h : i ∈ a <;> simp [flip, h]

theorem ballot_sum (x : ℝ) : ∑ a : Finset I, ballot a x = 1 := by
  have he (a : Finset I) : ballot a x = (∏ _i ∈ a, x) * ∏ _i ∈ univ \ a, (1 - x) := by
    have ha : (∏ i ∈ a, bit a i x) = ∏ _i ∈ a, x :=
      Finset.prod_congr rfl fun i hi ↦ by simp [bit, hi]
    have hb : (∏ i ∈ univ \ a, bit a i x) = ∏ _i ∈ univ \ a, (1 - x) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [bit, (Finset.mem_sdiff.mp hi).2]
    rw [← ha, ← hb, mul_comm, Finset.prod_sdiff (Finset.subset_univ a)]
    rfl
  simp_rw [he]
  have hu : (univ : Finset I).powerset = univ := by ext; simp
  have h := Finset.prod_add (fun _ : I ↦ x) (fun _ ↦ 1 - x) univ
  rw [hu, show x + (1 - x) = 1 by ring, Finset.prod_const_one] at h
  exact h.symm

def partialWeight (a : Finset I) (i : I) (x : ℝ) :=
  ∏ j ∈ (univ : Finset I).erase i, bit a j x

def delta (u : Finset I → ℝ) (a : Finset I) (i : I) := u (insert i a) - u (a.erase i)
def edgeTotal (u : Finset I → ℝ) (a : Finset I) := ∑ i, delta u a i
def poll (u : Finset I → ℝ) (x : ℝ) := ∑ a, ballot a x * u a

theorem reindex (u : Finset I → ℝ) (i : I) (x : ℝ) :
    ∑ a, partialWeight a i x * (if i ∈ a then 1 else -1) * u a =
      ∑ a, ballot a x * delta u a i := by
  let v := fun a ↦ partialWeight a i x * (if i ∈ a then 1 else -1) * u a
  let w := fun a ↦ ballot a x * delta u a i
  have hr (a) : partialWeight (flip i a) i x = partialWeight a i x := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hn := (Finset.mem_erase.mp hj).1
    by_cases h : i ∈ a <;> simp [bit, flip, h, hn]
  have he (a : Finset I) : v a + v (flip i a) = w a + w (flip i a) := by
    have hh (s : Finset I) : ballot s x = bit s i x * partialWeight s i x :=
      (Finset.mul_prod_erase _ (fun j ↦ bit s j x) (Finset.mem_univ i)).symm
    unfold v w
    rw [hh, hh, hr]
    by_cases h : i ∈ a <;> simp [delta, bit, flip, h] <;> ring
  have h (f : Finset I → ℝ) : ∑ a, f (flip i a) = ∑ a, f a :=
    Fintype.sum_bijective (flip i) (flip_twice i).bijective _ _ fun _ ↦ rfl
  have hs := Finset.sum_congr (s₁ := univ) rfl (fun a _ ↦ he a)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h v, h w] at hs
  change ∑ a, v a = ∑ a, w a
  linarith only [hs]

theorem poll_deriv (u : Finset I → ℝ) (x : ℝ) :
    HasDerivAt (poll u) (poll (edgeTotal u) x) x := by
  have hb (a : Finset I) (i : I) :
      HasDerivAt (bit a i) (if i ∈ a then 1 else -1) x := by
    unfold bit
    by_cases hi : i ∈ a
    · simpa [hi] using hasDerivAt_id' x
    · simpa [hi] using (hasDerivAt_id' x).const_sub 1
  have hd (a : Finset I) := (HasDerivAt.fun_finsetProd (u := univ)
    (f := bit a) (fun i _ ↦ hb a i)).mul_const (u a)
  have hs := HasDerivAt.fun_sum (u := univ) fun a _ ↦ hd a
  have he : poll (edgeTotal u) x =
      ∑ a, (∑ i, partialWeight a i x * (if i ∈ a then 1 else -1)) * u a := by
    simp only [poll, edgeTotal, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun a i ↦
      partialWeight a i x * (if i ∈ a then 1 else -1) * u a)]
    exact Finset.sum_congr rfl fun i _ ↦ (reindex u i x).symm
  rw [he]
  exact hs

theorem endpoints (u : Finset I → ℝ) : poll u 0 = u ∅ ∧ poll u 1 = u univ := by
  constructor
  · unfold poll
    rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
    · simp [ballot, bit]
    · intro a _ ha
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr ha
      have he : ballot a 0 = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bit, hi])
      rw [he, zero_mul]
  · unfold poll
    rw [Finset.sum_eq_single_of_mem univ (Finset.mem_univ _)]
    · simp [ballot, bit]
    · intro a _ ha
      obtain ⟨i, hi⟩ : ∃ i, i ∉ a := by
        by_contra! hall
        exact ha (Finset.eq_univ_of_forall hall)
      have he : ballot a 1 = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bit, hi])
      rw [he, zero_mul]

theorem choose_cut (u : Finset I → ℝ) :
    ∃ a, edgeTotal u a ≤ u univ - u ∅ := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (poll u) (poll (edgeTotal u))
    (show (0 : ℝ) < 1 by norm_num)
    (fun x _ ↦ (poll_deriv u x).continuousAt.continuousWithinAt) (fun x _ ↦ poll_deriv u x)
  rw [(endpoints u).1, (endpoints u).2, sub_zero, div_one] at he
  by_contra! hall
  have hp (a : Finset I) : 0 < ballot a x :=
    Finset.prod_pos fun i _ ↦ by
      unfold bit
      split
      · exact hx.1
      · exact sub_pos.mpr hx.2
  have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun a _ ↦ mul_lt_mul_of_pos_left (hall a) (hp a))
  rw [← Finset.sum_mul, ballot_sum, one_mul] at hh
  exact (lt_irrefl _ (hh.trans_eq he))

/-- The law of a random cut is universal. Draw one uniform reveal probability
for the whole slice, then include each link independently at that probability. -/
def weight (a : Finset I) := ∫ x in (0 : ℝ)..1, ballot a x

theorem ballot_cont (a : Finset I) : Continuous (ballot a) := by
  apply continuous_finsetProd
  intro i _
  unfold bit
  by_cases h : i ∈ a
  · simp only [h, ↓reduceIte]
    exact continuous_id
  · simp only [h, ↓reduceIte]
    exact continuous_const.sub continuous_id

theorem weight_nn (a : Finset I) : 0 ≤ weight a := by
  refine intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ Finset.prod_nonneg fun i _ ↦ ?_
  unfold bit
  split
  · exact hx.1
  · exact sub_nonneg.mpr hx.2

theorem poll_integral (u : Finset I → ℝ) :
    ∫ x in (0 : ℝ)..1, poll u x = ∑ a, weight a * u a := by
  have hc (a) : Continuous (fun x ↦ ballot a x * u a) := (ballot_cont a).mul continuous_const
  unfold poll weight
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ (hc i).intervalIntegrable _ _)]
  exact Finset.sum_congr rfl fun a _ ↦ intervalIntegral.integral_mul_const _ _

theorem weight_sum : ∑ a : Finset I, weight a = 1 := by
  have h := poll_integral (fun _ : Finset I ↦ 1)
  simpa [poll, ballot_sum] using h.symm

theorem weighted_edges (u : Finset I → ℝ) :
    ∑ a, weight a * edgeTotal u a = u univ - u ∅ := by
  have hc : Continuous (poll (edgeTotal u)) :=
    continuous_finsetSum _ fun i _ ↦ (ballot_cont i).mul continuous_const
  rw [← poll_integral, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ poll_deriv u x) (hc.intervalIntegrable _ _), (endpoints u).1, (endpoints u).2]

end Selection

private lemma cInt {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]
local notation "X" => Config S
local notation "Z" => Link3D S
local notation "μS" => sliceHaar3D G S

def patch (a : Finset Z) (y u : X) : X := fun i ↦ if i ∈ a then y i else u i

omit [∀ i, NeZero (S i)] in
theorem patch_cont (a : Finset Z) : Continuous (Function.uncurry (patch a)) := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : i ∈ a
  · simpa [Function.uncurry, patch, h, Function.comp_def] using
      ((continuous_apply i : Continuous (fun y : X ↦ y i)).comp
        (continuous_fst : Continuous (Prod.fst : X × X → X)))
  · simpa [Function.uncurry, patch, h, Function.comp_def] using
      ((continuous_apply i : Continuous (fun y : X ↦ y i)).comp
        (continuous_snd : Continuous (Prod.snd : X × X → X)))

omit [∀ i, NeZero (S i)] in
theorem patch_right (a : Finset Z) (y : X) : Continuous (patch a y) :=
  (patch_cont a).comp (continuous_const.prodMk continuous_id)

theorem resample (a : Finset Z) {h : X → ℝ} (hc : Continuous h) :
    ∫ y, h y ∂μS = ∫ y, ∫ u, h (patch a y u) ∂μS ∂μS := by
  let _ : Measure.IsMulLeftInvariant μS := by unfold sliceHaar3D; infer_instance
  let _ : Measure.IsMulRightInvariant μS := by unfold sliceHaar3D; infer_instance
  have he (y : X) : ∫ u, h (patch a y u) ∂μS = ∫ u, h (y * patch a 1 u) ∂μS := by
    rw [← integral_mul_left_eq_self (fun u ↦ h (patch a y u)) y]
    congr 1
    funext u
    apply congrArg h
    funext i
    by_cases hi : i ∈ a <;> simp [patch, hi]
  simp_rw [he]
  rw [integral_integral_swap]
  · simp_rw [integral_mul_right_eq_self h, integral_const, probReal_univ, one_smul]
  · exact cInt (hc.comp (continuous_fst.mul ((patch_right a 1).comp continuous_snd)))

def Reads (a : Finset Z) (h : X → ℝ) : Prop := ∀ y u, h (patch a y u) = h y

section Conditional

variable {a d : Finset (Link3D S)} {p q f m g : Config S → ℝ}

omit [∀ i, NeZero (S i)] in
theorem Reads.mono (hf : Reads a f) (had : a ⊆ d) : Reads d f := by
  intro y u
  have he : patch a (patch d y u) u = patch a y u := by
    funext i
    by_cases hi : i ∈ a
    · simp [patch, hi, had hi]
    · simp [patch, hi]
  rw [← hf (patch d y u) u, he, hf]

omit [∀ i, NeZero (S i)] in
theorem Reads.mul (hf : Reads a f) (hg : Reads a g) : Reads a (fun y ↦ f y * g y) :=
  fun y u ↦ by simp only [hf y u, hg y u]

omit [∀ i, NeZero (S i)] in
theorem Reads.sub (hf : Reads a f) (hg : Reads a g) : Reads a (fun y ↦ f y - g y) :=
  fun y u ↦ by simp only [hf y u, hg y u]

def center (a : Finset Z) (p f : X → ℝ) (y : X) :=
  (∫ u, p (patch a y u) * f (patch a y u) ∂μS) / ∫ u, p (patch a y u) ∂μS

theorem center_reads (a : Finset Z) (p f : X → ℝ) : Reads a (center a p f) := by
  intro y u
  have he (v) : patch a (patch a y u) v = patch a y v := by
    funext i
    by_cases hi : i ∈ a <;> simp [patch, hi]
  simp_rw [center, he]

theorem denom_pos (a : Finset Z) (hp : Continuous p) (hpos : ∀ y, 0 < p y) (y : X) :
    0 < ∫ u, p (patch a y u) ∂μS := by
  have : (sliceHaar3D G S).IsOpenPosMeasure := by unfold sliceHaar3D; infer_instance
  have hc := hp.comp (patch_right a y)
  exact integral_pos_of_integrable_nonneg_nonzero hc (cInt hc)
    (fun u ↦ (hpos _).le) (hpos (patch a y y)).ne'

theorem center_joint (a : Finset Z) {w : X → X → ℝ} (hw : Continuous (Function.uncurry w))
    (hpos : ∀ x y, 0 < w x y) (hf : Continuous f) :
    Continuous (fun r : X × X ↦ center a (w r.1) f r.2) := by
  have hz : Continuous (fun r : (X × X) × X ↦ patch a r.1.2 r.2) :=
    (patch_cont a).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hp : Continuous (fun r : (X × X) × X ↦ w r.1.1 (patch a r.1.2 r.2)) :=
    hw.comp ((continuous_fst.comp continuous_fst).prodMk hz)
  refine (continuous_integral_compact μS (fun (r : X × X) u ↦
    w r.1 (patch a r.2 u) * f (patch a r.2 u)) (hp.mul (hf.comp hz))).div
    (continuous_integral_compact μS (fun (r : X × X) u ↦ w r.1 (patch a r.2 u)) hp) ?_
  exact fun r ↦ (denom_pos a
    (show Continuous (w r.1) from hw.comp (continuous_const.prodMk continuous_id))
    (hpos r.1) r.2).ne'

theorem center_cont (a : Finset Z) (hp : Continuous p) (hpos : ∀ y, 0 < p y)
    (hf : Continuous f) : Continuous (center a p f) :=
  (center_joint a (w := fun _ ↦ p) (hp.comp continuous_snd) (fun _ ↦ hpos) hf).comp
    (continuous_id.prodMk continuous_id)

structure Fits (a : Finset Z) (p f m : X → ℝ) : Prop where
  cont : Continuous m
  reads : Reads a m
  zero : ∀ v : X → ℝ, Continuous v → Reads a v →
    ∫ y, p y * (f y - m y) * v y ∂μS = 0

theorem center_fits (a : Finset Z) (hp : Continuous p) (hpos : ∀ y, 0 < p y)
    (hf : Continuous f) : Fits a p f (center a p f) := by
  have hm := center_cont a hp hpos hf
  have hr := center_reads a p f
  refine ⟨hm, hr, fun v hv hrv ↦ ?_⟩
  rw [resample a (h := fun y ↦ p y * (f y - center a p f y) * v y)
    ((hp.mul (hf.sub hm)).mul hv)]
  have he (y) : ∫ u, p (patch a y u) *
      (f (patch a y u) - center a p f (patch a y u)) * v (patch a y u) ∂μS = 0 := by
    have hc := hp.comp (patch_right a y)
    simp_rw [hr y, hrv y]
    rw [integral_mul_const]
    simp_rw [mul_sub]
    erw [integral_sub (cInt (hc.mul (hf.comp (patch_right a y)))) (cInt (hc.mul continuous_const)),
      integral_mul_const, center, mul_div_cancel₀ _ (denom_pos a hp hpos y).ne', sub_self, zero_mul]
  simp_rw [he, integral_zero]

theorem Fits.scale (hm : Fits a p f m) {v : X → ℝ} (hv : Continuous v)
    (hr : Reads a v) (he : ∀ y, q y = p y * v y) : Fits a q f m := by
  refine ⟨hm.cont, hm.reads, fun g hg hrg ↦ ?_⟩
  convert hm.zero (fun y ↦ v y * g y) (hv.mul hg) (hr.mul hrg) using 1
  congr 1
  funext y
  rw [he]
  ring

def mass (p f : X → ℝ) := ∫ y, p y * f y ^ 2 ∂μS

def err (p f g : X → ℝ) := mass p (fun y ↦ f y - g y)

theorem err_nn (hp : ∀ y, 0 < p y) (f g) : 0 ≤ err p f g :=
  integral_nonneg fun y ↦ mul_nonneg (hp y).le (sq_nonneg _)

theorem Fits.pythagoras (hm : Fits a p f m) (hp : Continuous p) (hf : Continuous f)
    (hg : Continuous g) (hr : Reads a g) :
    err p f g = err p f m + err p m g := by
  have hz := hm.zero (fun y ↦ m y - g y) (hm.cont.sub hg) (hm.reads.sub hr)
  simp only [err, mass]
  rw [← integral_add (cInt (f := fun y ↦ p y * (f y - m y) ^ 2)
    (hp.mul ((hf.sub hm.cont).pow 2))) (cInt (f := fun y ↦ p y * (m y - g y) ^ 2)
    (hp.mul ((hm.cont.sub hg).pow 2)))]
  have he (y) : p y * (f y - g y) ^ 2 =
      p y * (f y - m y) ^ 2 + p y * (m y - g y) ^ 2 +
        2 * (p y * (f y - m y) * (m y - g y)) := by ring
  simp_rw [he]
  rw [integral_add, integral_const_mul, hz, mul_zero, add_zero]
  · exact cInt ((hp.mul ((hf.sub hm.cont).pow 2)).add (hp.mul ((hm.cont.sub hg).pow 2)))
  · exact cInt (continuous_const.mul ((hp.mul (hf.sub hm.cont)).mul (hm.cont.sub hg)))

theorem Fits.split (hm : Fits a p f m) (hp : Continuous p) (hf : Continuous f) :
    mass p f = err p f m + mass p m := by
  simpa only [err, sub_zero] using
    hm.pythagoras hp hf (g := fun _ ↦ 0) continuous_const (fun _ _ ↦ rfl)

theorem Fits.tower (hg : Fits d p f g) (hm : Fits a p f m) (had : a ⊆ d)
    (hp : Continuous p) (hf : Continuous f) : Fits a p g m := by
  refine ⟨hm.cont, hm.reads, fun v hv hr ↦ ?_⟩
  have he (y) : p y * (g y - m y) * v y =
      p y * (f y - m y) * v y - p y * (f y - g y) * v y := by ring
  simp_rw [he]
  erw [integral_sub (cInt ((hp.mul (hf.sub hm.cont)).mul hv))
    (cInt ((hp.mul (hf.sub hg.cont)).mul hv)), hm.zero v hv hr,
    hg.zero v hv (hr.mono had), sub_zero]

theorem Fits.gain (hg : Fits d p f g) (hm : Fits a p f m) (had : a ⊆ d)
    (hp : Continuous p) (hf : Continuous f) : err p g m = mass p g - mass p m :=
  eq_sub_of_add_eq ((hg.tower hm had hp hf).split hp hg.cont).symm

theorem err_le (hp : Continuous p) (hq : Continuous q) (hf : Continuous f)
    (hg : Continuous g) {c : ℝ} (he : ∀ y, p y ≤ c * q y) :
    err p f g ≤ c * err q f g := by
  unfold err mass
  rw [← integral_const_mul]
  refine integral_mono (cInt (hp.mul ((hf.sub hg).pow 2)))
    (cInt (continuous_const.mul (hq.mul ((hf.sub hg).pow 2)))) fun y ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he y) (sq_nonneg _)

/-- Use the same prediction at the more informative cut for two different
weights. Compare the cost of the optimal predictions at the smaller cut. -/
theorem compare {h : X → ℝ} (had : a ⊆ d) (hf : Continuous f)
    (hp : Continuous p) (hp' : ∀ y, 0 < p y)
    (hq : Continuous q) (hq' : ∀ y, 0 < q y)
    (hm : Fits a p f m) (hg : Fits d p f g) (hh : Fits a q f h) (hG : Fits d q f g)
    {c : ℝ} (hc : 0 ≤ c) (h₁ : ∀ y, p y ≤ c * q y) (h₂ : ∀ y, q y ≤ p y) :
    err p m h ≤ err p g h ∧ err p g h ≤ c * (mass p g - mass p m) := by
  have hpyt := (hg.tower hm had hp hf).pythagoras hp hg.cont hh.cont hh.reads
  have hqyt := (hG.tower hh had hq hf).pythagoras hq hg.cont hm.cont hm.reads
  refine ⟨by rw [hpyt]; exact le_add_of_nonneg_left (err_nn hp' _ _), ?_⟩
  rw [← hg.gain hm had hp hf]
  refine (err_le hp hq hg.cont hh.cont h₁).trans (mul_le_mul_of_nonneg_left ?_ hc)
  have hqp : err q g m ≤ err p g m := by
    simpa only [one_mul] using err_le hq hp hg.cont hm.cont
      (c := 1) (fun y ↦ by rw [one_mul]; exact h₂ y)
  exact (le_add_of_nonneg_right (err_nn hq' h m)).trans (hqyt.symm.le.trans hqp)

end Conditional

section Wilson

variable {t : ℝ} {k : ℕ} {b : Modes S k}
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "V" => vacuum S t k b
local notation "H" => halfSpat3D G R t k
local notation "W" => wPoly G R t k

def strip (t : ℝ) (k : ℕ) (a : Finset Z) (x y : X) :=
  ∏ i ∈ a, wPoly G R t k (x i * (y i)⁻¹)

def back (t : ℝ) (b : Modes S k) (a : Finset Z) (x y : X) :=
  vacuum S t k b y * halfSpat3D G R t k y * strip t k (univ \ a) x y

def front (t : ℝ) (b : Modes S k) (a : Finset Z) (x y : X) :=
  vacuum S t k b x * halfSpat3D G R t k x / gramTopEig G S R t k * strip t k a x y

def pair (t : ℝ) (b : Modes S k) (x y : X) :=
  vacuum S t k b x * raw t k x y * vacuum S t k b y / gramTopEig G S R t k

omit [∀ i, NeZero (S i)] in
theorem strip_pos (ht : 0 ≤ t) (k : ℕ) (a : Finset Z) (x y : X) : 0 < strip t k a x y :=
  Finset.prod_pos fun _ _ ↦ zero_lt_one.trans_le (wPoly_bounds G R ht k _).1

omit [∀ i, NeZero (S i)] in
theorem strip_cont (t : ℝ) (k : ℕ) (a : Finset Z) :
    Continuous (Function.uncurry (strip t k a)) :=
  continuous_finsetProd _ fun i _ ↦ (continuous_wPoly G R t k).comp
    (((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd).inv)

theorem back_joint (t : ℝ) (b : Modes S k) (a : Finset Z) :
    Continuous (Function.uncurry (back t b a)) :=
  (((vacuum_cont S t k b).mul (continuous_halfSpat3D G R t k)).comp continuous_snd).mul
    (strip_cont t k _)

omit [∀ i, NeZero (S i)] in
private lemma fixed {f : X → X → ℝ} (h : Continuous (Function.uncurry f)) (x : X) :
    Continuous (f x) := h.comp (continuous_const.prodMk continuous_id)

theorem back_cont (t : ℝ) (b : Modes S k) (a : Finset Z) (x : X) :
    Continuous (back t b a x) :=
  fixed (back_joint t b a) x

theorem back_pos (ht : 0 ≤ t) (hb : E b = Λ) (a : Finset Z) (x y : X) : 0 < back t b a x y :=
  mul_pos (mul_pos (vacuum_pos S t k ht hb _) (spatial_pos S t k ht _))
    (strip_pos ht k _ _ _)

theorem front_cont (t : ℝ) (b : Modes S k) (a : Finset Z) (x : X) :
    Continuous (front t b a x) :=
  continuous_const.mul (fixed (strip_cont t k a) x)

theorem front_pos (ht : 0 ≤ t) (hb : E b = Λ) (a : Finset Z) (x y : X) :
    0 < front t b a x y :=
  mul_pos (div_pos (mul_pos (vacuum_pos S t k ht hb _) (spatial_pos S t k ht _))
    (gramTopEig_pos G R ht S k)) (strip_pos ht k _ _ _)

theorem front_reads (t : ℝ) (b : Modes S k) (a : Finset Z) (x : X) :
    Reads a (front t b a x) := by
  intro y u
  unfold front strip
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by simp [patch, hi]

theorem pair_joint (t : ℝ) (b : Modes S k) : Continuous (Function.uncurry (pair t b)) :=
  ((((vacuum_cont S t k b).comp continuous_fst).mul (raw_cont t k)).mul
    ((vacuum_cont S t k b).comp continuous_snd)).div_const _

theorem pair_cont (t : ℝ) (b : Modes S k) (x : X) : Continuous (pair t b x) :=
  fixed (pair_joint t b) x

theorem pair_pos (ht : 0 ≤ t) (hb : E b = Λ) (x y : X) : 0 < pair t b x y :=
  div_pos (mul_pos (mul_pos (vacuum_pos S t k ht hb x) (raw_positive t k ht x y))
    (vacuum_pos S t k ht hb y)) (gramTopEig_pos G R ht S k)

theorem factor (ht : 0 ≤ t) (b : Modes S k) (a : Finset Z) (x y : X) :
    pair t b x y = back t b a x y * front t b a x y := by
  have he : strip t k (univ \ a) x y * strip t k a x y = strip t k univ x y :=
    Finset.prod_sdiff (Finset.subset_univ a)
  unfold pair back front raw
  rw [sum_rawSliceFeat_mul G R ht]
  change vacuum S t k b x * (H x * H y * strip t k univ x y) * vacuum S t k b y / Λ = _
  rw [← he]
  ring

def forecast (t : ℝ) (b : Modes S k) (f : X → ℝ) (a : Finset Z) (x : X) :=
  center a (back t b a x) f

def without (t : ℝ) (b : Modes S k) (f : X → ℝ) (a : Finset Z) (e : Z) (x : X) :=
  center (a.erase e) (back t b (insert e a) x) f

theorem forecast_fits (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (a : Finset Z) (x : X) : Fits a (pair t b x) f (forecast t b f a x) :=
  (center_fits a (back_cont t b a x) (back_pos ht hb a x) hf).scale
    (front_cont t b a x) (front_reads t b a x) (factor ht b a x)

theorem forecast_joint (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (a : Finset Z) : Continuous (Function.uncurry (forecast t b f a)) :=
  center_joint a (back_joint t b a) (back_pos ht hb a) hf

theorem without_joint (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (a : Finset Z) (e : Z) : Continuous (Function.uncurry (without t b f a e)) :=
  center_joint _ (back_joint t b _) (back_pos ht hb _) hf

/-- The new field on the cut and the old field off it determine the prediction. -/
theorem forecast_patch (t : ℝ) (b : Modes S k) (f : X → ℝ) (a : Finset Z) (x y : X) :
    forecast t b f a (patch a y x) (patch a y x) = forecast t b f a x y := by
  have he : back t b a (patch a y x) = back t b a x := by
    funext z
    unfold back strip
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by simp [patch, (Finset.mem_sdiff.mp hi).2]
  unfold forecast
  rw [he, center_reads a _ _ y x]

/-- The same mixed slice with one arbitrary link substituted gives the same
deleted prediction regardless of the two original values on that link. -/
theorem without_patch (t : ℝ) (b : Modes S k) (f : X → ℝ) (a : Finset Z)
    (e : Z) (x y : X) (z : G) :
    let u := Function.update (patch a y x) e z
    without t b f a e u u = without t b f a e x y := by
  intro u
  have he : back t b (insert e a) u = back t b (insert e a) x := by
    funext v
    unfold back strip
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hn := (Finset.mem_sdiff.mp hi).2
    simp only [Finset.mem_insert, not_or] at hn
    simp [u, Function.update_of_ne hn.1, patch, hn.2]
  have hz (v) : patch (a.erase e) u v = patch (a.erase e) y v := by
    funext i
    by_cases hi : i ∈ a.erase e
    · obtain ⟨hne, ha⟩ := Finset.mem_erase.mp hi
      simp [u, patch, hi, Function.update_of_ne hne, ha]
    · simp [patch, hi]
  unfold without
  rw [he]
  simp_rw [center, hz]

theorem insertion (ht : 0 ≤ t) (b : Modes S k) {a : Finset Z} {e : Z} (he : e ∉ a)
    (x y : X) : pair t b x y =
      back t b (insert e a) x y * (front t b a x y * W (x e * (y e)⁻¹)) := by
  rw [factor ht b (insert e a)]
  unfold front strip
  rw [Finset.prod_insert he]
  ring

theorem adjacent (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    {a : Finset Z} {e : Z} (he : e ∉ a) (x : X) :
    let p := pair t b x
    let u := forecast t b f a x
    let v := forecast t b f (insert e a) x
    let h := center a (back t b (insert e a) x) f
    err p u h ≤ err p v h ∧
      err p v h ≤ Real.exp (4 * t) * (mass p v - mass p u) := by
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_wPoly G R t k).continuousOn
  let d := insert e a
  let w := back t b d x
  let v := fun y ↦ front t b a x y * W z
  let q := fun y ↦ w y * v y
  have ha : a ⊆ d := Finset.subset_insert _ _
  have hv : Continuous v := (front_cont t b a x).mul continuous_const
  have hr : Reads a v := (front_reads t b a x).mul (g := fun _ ↦ W z) (fun _ _ ↦ rfl)
  have hc : Continuous q := (back_cont t b d x).mul hv
  have hw : ∀ y, 0 < w y := back_pos ht hb d x
  have hq : ∀ y, 0 < q y := fun y ↦ mul_pos (hw y)
    (mul_pos (front_pos ht hb a x y) (zero_lt_one.trans_le (wPoly_bounds G R ht k z).1))
  have hs (s : Finset Z) (hs : a ⊆ s) : Fits s q f (center s w f) :=
    (center_fits s (back_cont t b d x) hw hf).scale hv (hr.mono hs) (fun _ ↦ rfl)
  refine compare ha hf (pair_cont t b x) (pair_pos ht hb x) hc hq
    (forecast_fits ht hb hf a x) (forecast_fits ht hb hf d x)
    (hs a Subset.rfl) (hs d ha) (Real.exp_pos _).le ?_ ?_
  · intro y
    rw [insertion ht b he]
    have hl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (wPoly_compare ht k (x e * (y e)⁻¹) z) (front_pos ht hb a x y).le) (hw y).le
    refine hl.trans_eq ?_
    unfold q v
    ring
  · intro y
    rw [insertion ht b he]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hz (Set.mem_univ (x e * (y e)⁻¹))) (front_pos ht hb a x y).le) (hw y).le

theorem one_link (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (a : Finset Z) (e : Z) (x : X) :
    err (pair t b x) (forecast t b f a x) (without t b f a e x) ≤
      Real.exp (4 * t) * (mass (pair t b x) (forecast t b f (insert e a) x) -
        mass (pair t b x) (forecast t b f (a.erase e) x)) := by
  by_cases he : e ∈ a
  · have h := adjacent ht hb hf (Finset.notMem_erase e a) x
    rw [Finset.insert_erase he] at h
    unfold without
    rw [Finset.insert_eq_of_mem he]
    exact h.2
  · unfold without
    rw [Finset.erase_eq_of_notMem he]
    have h := adjacent ht hb hf he x
    exact h.1.trans h.2

local notation "Γ" => (Site3D S → G)
local notation "νS" => siteHaar3D G S
local notation "P" => mean S t k b

def Invariant (f : X → ℝ) := ∀ (g : Γ) (x : X), f (gauge3D g x) = f x

theorem raw_on_invariant (ht : 0 ≤ t) (k : ℕ) {h : X → ℝ} (hc : Continuous h)
    (hi : Invariant h) (x : X) :
    ∫ y, raw t k x y * h y ∂μS = ∫ y, layer S t k x y * h y ∂μS := by
  let u := fun (g : Γ) (y : X) ↦ raw t k x (gauge3D g y) * h y
  have he (g) : ∫ y, raw t k x y * h y ∂μS = ∫ y, u g y ∂μS := by
    let me := (gaugeHomeomorph3D G (M := S) g).toMeasurableEquiv
    have hmp : MeasurePreserving me μS μS := measurePreserving_gauge3D G g
    conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change raw t k x (gauge3D g y) * h (gauge3D g y) = raw t k x (gauge3D g y) * h y
    rw [hi]
  have hw : Continuous (fun r : Γ × X ↦ gauge3D r.1 r.2) :=
    continuous_pi fun e ↦ (((continuous_apply e.1).comp continuous_fst).mul
      ((continuous_apply e).comp continuous_snd)).mul
      ((continuous_apply (shiftSite3D e.1 e.2)).comp continuous_fst).inv
  have hu : Continuous (Function.uncurry u) :=
    ((raw_cont t k).comp (continuous_const.prodMk hw)).mul (hc.comp continuous_snd)
  have hy (y) : layer S t k x y * h y = ∫ g, u g y ∂νS := by
    rw [layer_symm, raw_project t k ht, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    exact congrArg (· * h y) (raw_symm t k (gauge3D g y) x)
  simp_rw [hy]
  rw [← integral_integral_swap (f := u) (cInt hu)]
  simp_rw [← he, integral_const, probReal_univ, one_smul]

theorem pair_action (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (hi : Invariant f) (x : X) :
    ∫ y, pair t b x y * f y ∂μS = V x ^ 2 * P f x := by
  have hv : Invariant (fun y ↦ V y * f y) := by
    intro g y
    simp only [vacuum, wave_gauge, hi g y]
  have he (y) : pair t b x y * f y = V x / Λ * (raw t k x y * (V y * f y)) := by
    unfold pair
    ring
  simp_rw [he]
  rw [integral_const_mul, raw_on_invariant ht k (h := fun y ↦ V y * f y)
    ((vacuum_cont S t k b).mul hf) hv,
    ← integral_const_mul, mean, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hx := (vacuum_pos S t k ht hb x).ne'
  unfold transition
  field_simp

theorem pair_marginal (ht : 0 ≤ t) (hb : E b = Λ) (x : X) :
    ∫ y, pair t b x y ∂μS = V x ^ 2 := by
  simpa only [mean, mul_one, transition_mass S t k ht hb] using
    pair_action ht hb (f := fun _ ↦ 1) continuous_const (fun _ _ ↦ rfl) x

theorem forecast_empty (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (hi : Invariant f) (x y : X) : forecast t b f ∅ x y = P f x := by
  let m := forecast t b f ∅ x
  have hm : Fits ∅ (pair t b x) f m := forecast_fits ht hb hf _ x
  have he (z) : m z = m y := by
    have hz : patch ∅ y z = z := by funext i; simp [patch]
    rw [← hz, hm.reads]
  have hz := hm.zero (fun _ ↦ 1) continuous_const (fun _ _ ↦ rfl)
  simp_rw [mul_one, he, mul_sub] at hz
  erw [integral_sub (cInt ((pair_cont t b x).mul hf))
    (cInt ((pair_cont t b x).mul continuous_const)), integral_mul_const,
    pair_action ht hb hf hi, pair_marginal ht hb, sub_eq_zero] at hz
  exact mul_left_cancel₀ (pow_ne_zero 2 (vacuum_pos S t k ht hb x).ne') hz.symm

theorem forecast_full (ht : 0 ≤ t) (hb : E b = Λ) (f : X → ℝ) (x y : X) :
    forecast t b f univ x y = f y := by
  have he (u : X) : patch univ y u = y := by funext i; simp [patch]
  simp only [forecast, center, he, integral_const, probReal_univ, one_smul]
  exact mul_div_cancel_left₀ _ (back_pos ht hb univ x y).ne'

def square (t : ℝ) (b : Modes S k) (u : X → X → ℝ) :=
  ∫ x, mass (pair t b x) (u x) ∂μS

def gain (t : ℝ) (b : Modes S k) (f : X → ℝ) (a : Finset Z) :=
  square t b (forecast t b f a)

def damage (t : ℝ) (b : Modes S k) (f : X → ℝ) (a : Finset Z) :=
  ∑ e, square t b (fun x y ↦ forecast t b f a x y - without t b f a e x y)

def energy (t : ℝ) (b : Modes S k) (f : X → ℝ) :=
  ∫ x, vacuum S t k b x ^ 2 * f x ^ 2 ∂μS

theorem mass_cont (t : ℝ) (b : Modes S k) {u : X → X → ℝ}
    (hu : Continuous (Function.uncurry u)) :
    Continuous (fun x ↦ mass (pair t b x) (u x)) :=
  continuous_integral_compact μS (fun x y ↦ pair t b x y * u x y ^ 2)
    ((pair_joint t b).mul (hu.pow 2))

theorem gain_mono (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f) :
    Monotone (gain t b f) := by
  intro a d had
  refine integral_mono (cInt (mass_cont t b (forecast_joint ht hb hf a)))
    (cInt (mass_cont t b (forecast_joint ht hb hf d))) fun x ↦ ?_
  apply sub_nonneg.mp
  rw [← (forecast_fits ht hb hf d x).gain (forecast_fits ht hb hf a x) had (pair_cont t b x) hf]
  exact err_nn (pair_pos ht hb x) _ _

theorem gain_edges (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (hi : Invariant f) :
    gain t b f ∅ = energy t b (P f) ∧ gain t b f univ = energy t b f := by
  constructor
  · unfold gain square mass energy
    simp_rw [forecast_empty ht hb hf hi, integral_mul_const, pair_marginal ht hb]
  · unfold gain square mass energy
    have hv : Invariant (fun x ↦ f x ^ 2) := by
      intro g x
      simp only [hi g x]
    simp_rw [forecast_full ht hb, pair_action ht hb (f := fun x ↦ f x ^ 2) (hf.pow 2) hv]
    exact stationary S t k ht hb (f := fun x ↦ f x ^ 2) (hf.pow 2)

theorem damage_bound (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (a : Finset Z) :
    damage t b f a ≤ Real.exp (4 * t) * edgeTotal (gain t b f) a := by
  unfold damage edgeTotal
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  unfold delta gain square
  rw [← integral_sub (cInt (mass_cont t b (forecast_joint ht hb hf (insert e a))))
    (cInt (mass_cont t b (forecast_joint ht hb hf (a.erase e)))), ← integral_const_mul]
  have hc : Continuous (Function.uncurry
      (fun x y ↦ forecast t b f a x y - without t b f a e x y)) :=
    (forecast_joint ht hb hf a).sub (without_joint ht hb hf a e)
  exact integral_mono (cInt (mass_cont t b hc))
    (cInt (continuous_const.mul ((mass_cont t b (forecast_joint ht hb hf (insert e a))).sub
      (mass_cont t b (forecast_joint ht hb hf (a.erase e)))))) (one_link ht hb hf a e)

theorem simultaneous (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (hi : Invariant f) :
    ∃ a, energy t b (P f) ≤ gain t b f a ∧ gain t b f a ≤ energy t b f ∧
      damage t b f a ≤ Real.exp (4 * t) * (energy t b f - energy t b (P f)) := by
  obtain ⟨a, ha⟩ := choose_cut (gain t b f)
  obtain ⟨h₁, h₂⟩ := gain_edges ht hb hf hi
  have hm := gain_mono ht hb hf
  rw [h₂, h₁] at ha
  exact ⟨a, h₁.symm.le.trans (hm (Finset.empty_subset a)),
    (hm (Finset.subset_univ a)).trans h₂.le,
    (damage_bound ht hb hf a).trans (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)⟩

/-- A single cut serves a whole family with arbitrary nonnegative weights. -/
theorem shared (ht : 0 ≤ t) (hb : E b = Λ) {ι : Type} (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) (hi : ∀ i ∈ s, Invariant (f i)) :
    ∃ a, ∑ i ∈ s, w i * damage t b (f i) a ≤
      Real.exp (4 * t) * ∑ i ∈ s, w i * (energy t b (f i) - energy t b (P (f i))) := by
  let u (a : Finset Z) := ∑ i ∈ s, w i * gain t b (f i) a
  obtain ⟨a, ha⟩ := choose_cut u
  have he : edgeTotal u a = ∑ i ∈ s, w i * edgeTotal (gain t b (f i)) a := by
    simp only [edgeTotal, delta, u, ← Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
    rw [Finset.sum_comm]
  have hm : u univ - u ∅ =
      ∑ i ∈ s, w i * (energy t b (f i) - energy t b (P (f i))) := by
    unfold u
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i h ↦ ?_
    obtain ⟨hl, hr⟩ := gain_edges ht hb (hf i h) (hi i h)
    rw [hr, hl, mul_sub]
  refine ⟨a, ?_⟩
  rw [← hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)
  rw [he, Finset.mul_sum]
  refine Finset.sum_le_sum fun i h ↦ ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (damage_bound ht hb (hf i h) a) (hw i h)

def risk (t : ℝ) (b : Modes S k) (f : X → ℝ) :=
  ∑ a, weight a * damage t b f a

theorem risk_nn (ht : 0 ≤ t) (hb : E b = Λ) (f : X → ℝ) :
    0 ≤ risk t b f :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg (weight_nn a) (Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun x ↦ integral_nonneg fun y ↦
      mul_nonneg (pair_pos ht hb x y).le (sq_nonneg _))

theorem risk_bound (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (hi : Invariant f) :
    risk t b f ≤ Real.exp (4 * t) * (energy t b f - energy t b (P f)) := by
  obtain ⟨hl, hr⟩ := gain_edges ht hb hf hi
  rw [← hr, ← hl, ← weighted_edges, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (damage_bound ht hb hf a) (weight_nn a)

open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D
  (packet packet_cont packet_norm packet_iterate ratio ratio_mem mean_packet evolve
    variationRate interval_factor)
open Aperanton.ElectricLatticeChainFormEverySliceRates4D (nat_mul_pow_mul_le)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D (band_bound)

local notation "F" => packet S t k b
local notation "r" => ratio S t k

theorem packet_risk (ht : 0 ≤ t) (hb : E b = Λ) (c : Modes S k → ℝ) :
    risk t b (F c) ≤ Real.exp (4 * t) * ∑ i, c i ^ 2 * E i * (1 - (r i) ^ 2) := by
  have hi : Invariant (F c) := by
    intro g x
    simp only [packet, relative, vacuum, wave_gauge]
  refine (risk_bound ht hb (packet_cont S t k ht hb c) hi).trans_eq ?_
  unfold energy
  rw [mean_packet S t k ht hb, packet_norm S t k ht hb, packet_norm S t k ht hb,
    ← Finset.sum_sub_distrib]
  exact congrArg (Real.exp (4 * t) * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)

theorem smoothing (ht : 0 ≤ t) (hb : E b = Λ) (c : Modes S k → ℝ) (m : ℕ) :
    (m : ℝ) * risk t b (P^[m] (F c)) ≤
      Real.exp (4 * t) * (energy t b (F c) - energy t b (P^[m] (F c))) := by
  let d := evolve S t k c m
  have h (i) : m * (d i ^ 2 * E i * (1 - (r i) ^ 2)) ≤ c i ^ 2 * E i - d i ^ 2 * E i := by
    obtain ⟨hp, hq⟩ := ratio_mem S t k ht i
    have hu := pow_le_one₀ hp hq (n := 2)
    have hv := (nat_mul_pow_mul_le (sq_nonneg (r i)) hu m).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_one₀ (sq_nonneg _) hu)) hu)
    have hd : d i ^ 2 = c i ^ 2 * ((r i) ^ 2) ^ m := by
      simp only [d, evolve, mul_pow, ← pow_mul, Nat.mul_comm m]
    rw [hd]
    linarith only [mul_le_mul_of_nonneg_left hv
      (mul_nonneg (sq_nonneg (c i)) (gramEig_nonneg G S R t k i))]
  unfold energy
  rw [packet_iterate S t k ht hb, packet_norm S t k ht hb, packet_norm S t k ht hb,
    ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (packet_risk ht hb d) (Nat.cast_nonneg m)).trans ?_
  rw [mul_left_comm, Finset.mul_sum (a := (m : ℝ))]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h i) (Real.exp_pos _).le

theorem interval_risk {j : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (hb : E b = Λ) (c : Modes S k → ℝ) {m : ℕ} (hm : 2 ^ j ≤ 2 * m) :
    2 * risk t b (P^[m] (F c)) ≤ variationRate j * energy t b (F c) := by
  have hp := (band_bound hj ht).1.le
  have h₁ := (smoothing hp hb c m).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (show 0 ≤ energy t b (P^[m] (F c)) from
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))) (Real.exp_pos _).le)
  have h₂ := mul_le_mul_of_nonneg_right (interval_factor hj ht hm)
    (show 0 ≤ energy t b (F c) from integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hn : 0 < 2 ^ j := by positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  push_cast at h₂
  apply le_of_mul_le_mul_left _ hm'
  linarith only [h₁, h₂]

/-- On the two-loop windows, use one and the same law of cuts for every
superposition of relative modes propagated to half the physical time. -/
theorem wilson_erasure (M : ℕ) [NeZero M] {j : ℕ} (hj : 120 ≤ j)
    {β : ℝ} (hβ : β ∈ band j) :
    let L := 2 ^ j * M
    let B := fun _ : Fin 3 ↦ 2 * L
    let d := 4 * j
    ∃ v : Modes B d, gramEig G B R β d v = gramTopEig G B R β d ∧
      ∀ c : Modes B d → ℝ, 2 * risk β v ((mean B β d v)^[L / 2] (packet B β d v c)) ≤
        variationRate j * ∑ i, c i ^ 2 * gramEig G B R β d i := by
  intro L B d
  obtain ⟨v, hv⟩ := exists_gramEig_eq_top G B R β d
  have he : 2 * (L / 2) = L := Nat.mul_div_cancel'
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : j ≠ 0)) _)
  have hm : 2 ^ j ≤ 2 * (L / 2) := by
    rw [he]
    exact Nat.le_mul_of_pos_right _ (NeZero.pos M)
  refine ⟨v, hv, fun c ↦ ?_⟩
  have h := interval_risk hj hβ hv c hm
  unfold energy at h
  rwa [packet_norm B β d (band_bound hj hβ).1.le hv] at h

end Wilson

end Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D
