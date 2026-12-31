import Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D
import Aperanton.TorusOfSU2WithSignsAtItsPlanesFromTheSumsOverTheWindingClassesAtItsSites4D
import Aperanton.PartitionFunctionOfSU2OnTheTorusOfSideFourFromBelow4D
import Aperanton.WilsonCubeLossAgainstASeamLoopWithOneLongPrivateArc4D
import Aperanton.PhysicalWilsonTraceOnTheSignedTwoLoopSchedule4D

/-!
# From one periodic Wilson test to all vacuum times

A one-step violation propagates by log convexity to any fixed later
power of a symmetric kernel. This avoids a spectral decomposition,
an eigenbasis across couplings and a finite-time rounding loss.
-/

noncomputable section

open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
open Aperanton.FreeAndPeriodicCylinderBoundsForTheRetainedWilsonTrace4D
  (energy_upper evolve_iterate)
open Aperanton.ThePositiveEigenfunctionOfTheExactWilsonLayer4D
open Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D
open Aperanton.WilsonCubeLossAgainstASeamLoopWithOneLongPrivateArc4D (full_slab_bound)
open Aperanton.WeightedGramBlocks (integral_mul_sq_le)
open Aperanton.SU2StapledNormalizer4D (chi)

namespace Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D

/-- A scalar squared-norm sequence. No division by a possibly null norm. -/
theorem recover_step {E : ℕ → ℝ} (hn : ∀ i, 0 ≤ E i)
    (hc : ∀ i, E (i + 1) ^ 2 ≤ E i * E (i + 2))
    {q : ℝ} (hq : 0 ≤ q) {L : ℕ} (hL : 0 < L) (he : E L ≤ q ^ L * E 0) :
    E 1 ≤ q * E 0 := by
  by_contra! hb
  have step (i : ℕ) : q * E i < E (i + 1) := by
    induction i with
    | zero => exact hb
    | succ i ih =>
      by_contra! h
      have hp := (mul_nonneg hq (hn i)).trans_lt ih
      have hu := (hc i).trans (mul_le_mul_of_nonneg_left h (hn i))
      linarith only [hu, mul_lt_mul_of_pos_right ih hp]
  have bound (i : ℕ) : q ^ i * E 0 ≤ E i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hq).trans (step i).le
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  rw [pow_succ', mul_assoc] at he
  exact (step i).not_ge (he.trans (mul_le_mul_of_nonneg_left (bound i) hq))

section Kernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {w : X → X → ℝ} {v : X → ℝ} {l : ℝ}

theorem iterate_cont (hw : Continuous (Function.uncurry w)) {f : X → ℝ} (hf : Continuous f)
    (n : ℕ) : Continuous ((evolve μ w)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact evolve_cont μ hw ih

theorem centered_iterates (hw : Continuous (Function.uncurry w)) (hs : ∀ x y, w x y = w y x)
    (hv : Continuous v) (he : ∀ x, evolve μ w v x = l * v x)
    {f : X → ℝ} (hf : Continuous f) (ho : (∫ x, v x * f x ∂μ) = 0) (n : ℕ) :
    (∫ x, v x * (evolve μ w)^[n] f x ∂μ) = 0 := by
  induction n with
  | zero => exact ho
  | succ n ih =>
    rw [Function.iterate_succ_apply', symmetry μ hw hs hv (iterate_cont μ hw hf n)]
    simp_rw [he, mul_assoc, integral_const_mul, ih, mul_zero]

theorem energy_convex (hw : Continuous (Function.uncurry w)) (hs : ∀ x y, w x y = w y x)
    {f : X → ℝ} (hf : Continuous f) (n : ℕ) :
    energy μ ((evolve μ w)^[n+1] f) ^ 2 ≤
      energy μ ((evolve μ w)^[n] f) * energy μ ((evolve μ w)^[n+2] f) := by
  have hc := iterate_cont μ hw hf n
  have hc' := evolve_cont μ hw hc
  have h := integral_mul_sq_le μ hc (evolve_cont μ hw hc')
  rw [symmetry μ hw hs hc hc'] at h
  rw [Function.iterate_succ_apply' _ (n+1), Function.iterate_succ_apply' _ n]
  simpa only [energy, sq] using h

/-- A single slab estimate gives every time, including those strictly
shorter than the slab. Only the vacuum complement must satisfy the input. -/
theorem all_powers (hw : Continuous (Function.uncurry w)) (hs : ∀ x y, w x y = w y x)
    (hv : Continuous v) (he : ∀ x, evolve μ w v x = l * v x)
    {q : ℝ} (hq : 0 ≤ q) (m : ℕ)
    (hslab : ∀ f : X → ℝ, Continuous f → 0 < energy μ f → (∫ x, v x * f x ∂μ) = 0 →
      energy μ (evolve μ (slab μ w m) f) ≤ q ^ (m + 1) * energy μ f)
    {f : X → ℝ} (hf : Continuous f) (ho : (∫ x, v x * f x ∂μ) = 0) (n : ℕ) :
    energy μ ((evolve μ w)^[n] f) ≤ q ^ n * energy μ f := by
  have step (g : X → ℝ) (hg : Continuous g) (hog : (∫ x, v x * g x ∂μ) = 0) :
      energy μ (evolve μ w g) ≤ q * energy μ g := by
    rcases (energy_nonneg μ g).eq_or_lt with h|h
    · exact (energy_upper μ hw hg).trans_eq (by rw [← h, mul_zero, mul_zero])
    apply recover_step (E := fun i ↦ energy μ ((evolve μ w)^[i] g))
      (fun i ↦ energy_nonneg μ _) (energy_convex μ hw hs hg) hq (Nat.succ_pos m)
    rw [evolve_iterate μ hw hg m]
    exact hslab g hg h hog
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (step _ (iterate_cont μ hw hf n) (centered_iterates μ hw hs hv he hf ho n)).trans
      (mul_le_mul_of_nonneg_left ih hq)

def matrixElement (w : X → X → ℝ) (l : ℝ) (g f : X → ℝ) (n : ℕ) : ℝ :=
  (∫ x, g x * (evolve μ w)^[n] f x ∂μ) / l ^ n

theorem paired (hw : Continuous (Function.uncurry w)) (hl : 0 < l)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) {a γ : ℝ} (n : ℕ)
    (h : energy μ ((evolve μ w)^[n] f) ≤
      ((l * Real.exp (-a * γ)) ^ 2) ^ n * energy μ f) :
    matrixElement μ w l g f n ^ 2 ≤
      Real.exp (-2 * ((n : ℝ) * a) * γ) * energy μ g * energy μ f := by
  have hc := integral_mul_sq_le μ hg (iterate_cont μ hw hf n)
  have hh : (∫ x, g x * (evolve μ w)^[n] f x ∂μ) ^ 2 ≤
      energy μ g * energy μ ((evolve μ w)^[n] f) := by
    simpa only [energy, sq] using hc
  rw [matrixElement, div_pow, div_le_iff₀ (by positivity)]
  refine (hh.trans (mul_le_mul_of_nonneg_left h (energy_nonneg μ g))).trans_eq ?_
  rw [← pow_mul, Nat.mul_comm 2 n, pow_mul, mul_pow, mul_pow,
    ← Real.exp_nat_mul, sq (Real.exp _), ← Real.exp_add,
    show ↑n * (-a * γ) + ↑n * (-a * γ) = -2 * ((n : ℝ) * a) * γ by ring]
  ring

end Kernel

local notation "G" => SU2Group
variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ)
local notation "σ" => sliceHaar3D G S
local notation "K" => wilsonLayer su2GaugeCarrier t S
local notation "Y" => (Link3D S → G)

/-- One actual thermal excess is enough, at any spatial aspect ratio. -/
theorem all_times_of_excess {v : Y → ℝ} (hv : Continuous v) (hn : energy σ v = 1)
    {l : ℝ} (hl : 0 < l) (he : ∀ x, evolve σ K v x = l * v x)
    (m : ℕ) {a γ : ℝ} (h : normalizedCircle S t l m - 1 ≤
      (Real.exp (-a * γ) ^ 2) ^ (m + 1))
    {f : Y → ℝ} (hf : Continuous f) (ho : (∫ x, v x * f x ∂σ) = 0) (n : ℕ) :
    energy σ ((evolve σ K)^[n] f) ≤ ((l * Real.exp (-a * γ)) ^ 2) ^ n * energy σ f := by
  have hc := wilsonLayer_continuous su2GaugeCarrier t S
  have hs := wilsonLayer_symm su2GaugeCarrier t S
  rw [circle_eq, div_sub_one (by positivity), div_le_iff₀ (by positivity)] at h
  refine all_powers σ hc hs hv he (by positivity) m ?_ hf ho n
  intro g hg _ hgo
  refine (remainder_bound σ (continuous_slab σ hc m) hv hn
    (slab_wave σ hc hv he m) hg hgo).trans ?_
  refine mul_le_mul_of_nonneg_right (h.trans_eq ?_) (energy_nonneg σ g)
  rw [mul_pow, mul_pow, ← pow_mul l, Nat.mul_comm, pow_mul, mul_comm]

/-- Every real continuous wave is tested. Only the right wave needs centering. -/
def VacuumEstimate (l : ℝ) (v : Y → ℝ) (a γ : ℝ) : Prop :=
  0 < l ∧ Continuous v ∧ (∀ x, 0 < v x) ∧ energy σ v = 1 ∧
  (∀ x, evolve σ K v x = l * v x) ∧ (∀ (u : Site3D S → G) x, v (gauge3D u x) = v x) ∧
  ∀ f : Y → ℝ, Continuous f → (∫ x, v x * f x ∂σ) = 0 → ∀ n : ℕ,
    energy σ ((evolve σ K)^[n] f) ≤ ((l * Real.exp (-a * γ)) ^ 2) ^ n * energy σ f ∧
    ∀ g : Y → ℝ, Continuous g → matrixElement σ K l g f n ^ 2 ≤
      Real.exp (-2 * ((n : ℝ) * a) * γ) * energy σ g * energy σ f

/-- Every spatial volume and real coupling has a strict rate in lattice units. -/
theorem finite_volume :
    ∃ (l : ℝ) (v : Y → ℝ) (γ : ℝ), 0 < γ ∧ VacuumEstimate S t l v 1 γ := by
  obtain ⟨l,v,hl,hv,hp,hn,he,hg⟩ := wilson_wave S t
  have hc := wilsonLayer_continuous su2GaugeCarrier t S
  have hs := wilsonLayer_symm su2GaugeCarrier t S
  obtain ⟨r,hr,hrl,h⟩ := finite_contraction σ hc (wilsonLayer_pos su2GaugeCarrier t S)
    hs hv hp hn hl he
  let γ := -Real.log (r/l)
  have hγ : 0 < γ := neg_pos.mpr (Real.log_neg (div_pos hr hl) ((div_lt_one hl).mpr hrl))
  have hq : l * Real.exp (-(1 : ℝ) * γ) = r := by
    unfold γ
    rw [neg_one_mul, neg_neg, Real.exp_log (div_pos hr hl), mul_div_cancel₀ _ hl.ne']
  refine ⟨l,v,γ,hγ,hl,hv,hp,hn,he,hg,fun f hf ho n ↦ ?_⟩
  have hu : energy σ ((evolve σ K)^[n] f) ≤
      ((l * Real.exp (-(1 : ℝ) * γ)) ^ 2) ^ n * energy σ f := by
    rw [hq]
    refine all_powers σ hc hs hv he (sq_nonneg _) 0 ?_ hf ho n
    intro u hu _ hou
    rw [pow_one]
    exact h u hu hou
  exact ⟨hu, fun g hg' ↦ paired σ hc hl hf hg' n hu⟩

/-- Converting a squared-norm estimate at L=m + 1 uses the length 2L of
the short periodic partition function. -/
theorem physical_power {a ℓ : ℝ} (hℓ : 0 < ℓ) {b : ℕ} (ha : (b : ℝ) * a = ℓ)
    (k m : ℕ) (hside : 2 * (m + 1) = 2 ^ k * b) (l : ℝ) :
    ((l * Real.exp (-a * (Real.log (25/2) / ℓ))) ^ 2) ^ (m + 1) =
      (2/25 : ℝ) ^ (2 ^ k : ℕ) * (l ^ (m + 1)) ^ 2 := by
  have hs : (2 : ℝ) * (m + 1 : ℝ) = 2 ^ k * b := by exact_mod_cast hside
  have ht : ((m : ℝ)+1) * 2 * a = 2 ^ k * ℓ := by
    rw [← ha, ← mul_assoc, ← hs]
    ring
  have hr : (2/25 : ℝ) ^ (2 ^ k : ℕ) = Real.exp (-((2 : ℝ)^k * Real.log (25/2))) := by
    rw [Real.exp_neg, show (2 : ℝ)^k = ((2 ^ k : ℕ) : ℝ) by norm_cast,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 25/2), ← inv_pow]
    norm_num
  rw [← pow_mul, Nat.mul_comm 2 (m + 1), pow_mul, mul_pow, mul_pow, ← Real.exp_nat_mul,
    sq (Real.exp _), ← Real.exp_add, hr, mul_comm ((l ^ (m + 1)) ^ 2)]
  push_cast
  have hh : ((m : ℝ)+1) * (-a * (Real.log (25/2) / ℓ)) +
      ((m : ℝ)+1) * (-a * (Real.log (25/2) / ℓ)) = -((2 : ℝ)^k * Real.log (25/2)) := by
    field_simp
    linarith only [ht]
  rw [hh]

/-- The one cold test at this coupling gives one common vacuum for all
times and all insertions. There is no spectral or eigenfunction premise. -/
theorem all_times_of_cold {β : ℝ} (hβ : 0 ≤ β) {b : ℕ}
    (hbase : swapDefect4D G chi β b ≤ 1 / 80) {a ℓ : ℝ} (hℓ : 0 < ℓ)
    (ha : (b : ℝ) * a = ℓ) (k m : ℕ) (hside : 2 * (m + 1) = 2 ^ k * b) :
    ∃ l v, VacuumEstimate (spatial m) β l v a (Real.log (25/2) / ℓ) := by
  let ν := sliceHaar3D G (spatial m)
  let W := wilsonLayer su2GaugeCarrier β (spatial m)
  have hc := wilsonLayer_continuous su2GaugeCarrier β (spatial m)
  have hs := wilsonLayer_symm su2GaugeCarrier β (spatial m)
  obtain ⟨l,v,hl,hv,hp,hn,he,hg⟩ := wilson_wave (spatial m) β
  refine ⟨l,v,hl,hv,hp,hn,he,hg,fun f hf ho n ↦ ?_⟩
  have h : energy ν ((evolve ν W)^[n] f) ≤
      ((l * Real.exp (-a * (Real.log (25/2) / ℓ))) ^ 2) ^ n * energy ν f := by
    refine all_powers ν hc hs hv he (sq_nonneg _) m ?_ hf ho n
    intro u hu hu₀ hou
    rw [physical_power hℓ ha k m hside]
    exact full_slab_bound hβ hbase k m hside hv hp (pow_pos hl _)
      (slab_wave ν hc hv he m) hu hu₀ hou
  exact ⟨h, fun g hg' ↦ paired ν hc hl hf hg' n h⟩

/-- The base is chosen before the entire strong-coupling interval and all
infrared doublings. This interval does not reach the ultraviolet limit. -/
theorem uniform_window :
    ∀ β : ℝ, 0 ≤ β → β ≤ 32957 / 100000 →
      ∀ k m : ℕ, 2 * (m + 1) = 2 ^ k * 512 →
        ∃ l v, VacuumEstimate (spatial m) β l v 1 (Real.log (25/2) / ((512 : ℕ) : ℝ)) := by
  intro β hβ hu k m hs
  have h : swapDefect4D G chi β 512 ≤ 49 / 6250 :=
    Aperanton.CommonWilsonSeed4D.uniform_512 hβ hu
  exact all_times_of_cold hβ (h.trans (by norm_num))
    (by positivity) (mul_one _) k m hs

/-- At the stopped bar itself the finite box already has a strict
one-step rate. The physical size here is the *short* period times a. -/
theorem at_stopped_bar (m : ℕ)
    (h : exactAxis0Defect G su2FundRep t (2 * (m + 1)) S ≤ 0.28)
    {a : ℝ} (ha : 0 < a) :
    ∃ l v, VacuumEstimate S t l v a (Real.log 6 / (2 * ((m : ℝ)+1) * a)) := by
  let γ := Real.log 6 / (2 * ((m : ℝ)+1) * a)
  obtain ⟨l,v,hl,hv,hp,hn,he,hg⟩ := wilson_wave S t
  have hs := (wilson_strip S t hv hp hn hl he m).2.1 h
  have heq : (Real.exp (-a * γ) ^ 2) ^ (m + 1) = 1 / 6 := by
    rw [← pow_mul, ← Real.exp_nat_mul]
    push_cast
    have hu : 2 * ((m : ℝ)+1) * (-a * γ) = -Real.log 6 := by
      unfold γ
      field_simp
    rw [hu, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 6), one_div]
  have ht : normalizedCircle S t l m - 1 ≤ (Real.exp (-a * γ) ^ 2) ^ (m + 1) := by
    rw [heq]
    exact hs.le.trans (by norm_num)
  refine ⟨l,v,hl,hv,hp,hn,he,hg,fun f hf ho n ↦ ?_⟩
  have hu := all_times_of_excess S t hv hn hl he m ht hf ho n
  exact ⟨hu, fun g hg' ↦ paired σ (wilsonLayer_continuous su2GaugeCarrier t S) hl hf hg' n hu⟩

section ExactTrace

open Aperanton.BalabanSeamCancellation4D
open Aperanton.SwapDefectEverySide (axisLog)
open Aperanton.WilsonGramVacuum4D (excited)
open Aperanton.SwapDefectEnlargement (cubeSlice cubeSlice_pos)
open Aperanton.WilsonBetweenBoxes4D (CubeBound first_interval)

private theorem circle_log {l : ℝ} (hl : 0 < l) (m : ℕ) :
    Real.log (normalizedCircle S t l m) =
      axisLog G su2FundRep t S (2 * (m + 1)) - ((2 * (m + 1) : ℕ) : ℝ) * Real.log l := by
  have hp : 0 < wilsonPartition4D G su2GaugeCarrier.wilsonPlaq t (cons4 (2 * (m + 1)) S) :=
    wilsonPartition4D_pos G (continuous_charPlaq G su2FundRep) t _
  rw [normalizedCircle, Real.log_div hp.ne' (pow_pos hl _).ne', Real.log_pow,
    axisLog, dite_eq_left (by omega)]
  rfl

/-- Identify the exact positive wave with the intensive temporal free energy.
Both logarithmic remainders lie in the same bounded interval at every even period. -/
theorem log_wave (ht : 0 ≤ t) {v : Y → ℝ} (hv : Continuous v) (hp : ∀ x, 0 < v x)
    (hn : energy σ v = 1) {l : ℝ} (hl : 0 < l) (he : ∀ x, evolve σ K v x = l * v x) :
    Real.log l = timeFreeEnergy G su2FundRep t S := by
  let d := Real.log l - timeFreeEnergy G su2FundRep t S
  let b := exactAxis0Defect G su2FundRep t 1 S
  by_contra h
  have hd : 0 < |d| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨m,hm⟩ := exists_nat_gt (b / |d|)
  let p := 2 * (m + 1)
  have hpos : 0 < p := by unfold p; omega
  have hlarge : b < (p : ℝ) * |d| :=
    (div_lt_iff₀ hd).mp (hm.trans_le (by exact_mod_cast (show m ≤ p by unfold p; omega)))
  have hb : exactAxis0Defect G su2FundRep t (2 * (m + 1)) S ≤ b :=
    exactAxis0Defect_antitone G su2FundRep ht 1 _ one_pos hpos S
  obtain ⟨h₁,h₂⟩ := wilson_thermal_bounds S t hv hp hn hl he m
  have h₃ := Real.log_le_log (Real.exp_pos _) h₁
  have h₄ := Real.log_le_log ((Real.exp_pos _).trans_le h₁) h₂
  rw [Real.log_exp, circle_log S t hl] at h₃
  rw [Real.log_exp, circle_log S t hl] at h₄
  obtain ⟨_,h₅,h₆⟩ := timeExcitation_bounds G su2FundRep ht S (2 * (m + 1)) hpos
  unfold timeExcitation at h₅ h₆
  rw [← abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p), ← abs_mul] at hlarge
  apply (not_le_of_gt hlarge)
  unfold d p
  rw [abs_le]
  constructor <;> linarith only [h₃, h₄, h₅, h₆, hb]

theorem exact_excess (ht : 0 ≤ t) {v : Y → ℝ} (hv : Continuous v) (hp : ∀ x, 0 < v x)
    (hn : energy σ v = 1) {l : ℝ} (hl : 0 < l) (he : ∀ x, evolve σ K v x = l * v x)
    (m : ℕ) :
    normalizedCircle S t l m - 1 = excited G su2FundRep t S (2 * (m + 1)) := by
  have h := (Real.exp_pos _).trans_le (wilson_thermal_bounds S t hv hp hn hl he m).1
  unfold excited timeExcitation
  rw [← log_wave S t ht hv hp hn hl he, ← circle_log S t hl, Real.exp_log h]

local instance cubeNZ (H : ℕ) [NeZero H] (a : Fin 3) : NeZero (cubeSlice H a) :=
  ⟨(cubeSlice_pos (NeZero.pos H) a).ne'⟩

/-- One late even period suffices. The spatial side is 2H with no dyadic restriction. -/
theorem every_size {β q a : ℝ} {b H : ℕ} [NeZero H] (hβ : 0 ≤ β)
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (h : CubeBound β b H q) :
    ∃ l v, VacuumEstimate (cubeSlice H) β l v a (-Real.log q / ((b : ℝ) * a)) := by
  let γ := -Real.log q / ((b : ℝ) * a)
  obtain ⟨l,v,hl,hv,hp,hn,he,hg⟩ := wilson_wave (cubeSlice H) β
  have hr := h.exactTrace (2 * (H + 1)) (by omega)
  have hx : normalizedCircle (cubeSlice H) β l H - 1 ≤ (Real.exp (-a * γ) ^ 2) ^ (H + 1) := by
    rw [exact_excess _ β hβ hv hp hn hl he]
    refine hr.trans_eq ?_
    rw [Real.rpow_def_of_pos hq, ← pow_mul, ← Real.exp_nat_mul]
    congr 1
    unfold γ
    field_simp
  refine ⟨l,v,hl,hv,hp,hn,he,hg,fun f hf ho n ↦ ?_⟩
  have hu := all_times_of_excess _ β hv hn hl he H hx hf ho n
  exact ⟨hu, fun g hg' ↦ paired _ (wilsonLayer_continuous su2GaugeCarrier β _) hl hf hg' n hu⟩

theorem window_every_size {β : ℝ} (hβ : 0 ≤ β) (hu : β ≤ 32957 / 100000)
    {H : ℕ} [NeZero H] (hH : 512 ≤ H) :
    ∃ l v, VacuumEstimate (cubeSlice H) β l v 1 (-Real.log ((28 / 125) ^ 2) / 512) := by
  simpa only [Nat.cast_ofNat, mul_one] using
    every_size hβ (by norm_num) (a := 1) one_pos (by norm_num) (first_interval hβ hu hH)

open Aperanton.SignedWilsonSchedule4D (Exchange step_bounds target start side schedule_trace)

/-- At every coupling of the signed comparison, conditioned on its one
exchange inequality. The time spacing is the same for all spatial sizes. -/
theorem every_step {j : ℕ} (hex : Exchange j) (i : ℕ) {β : ℝ}
    (ht : β ∈ Set.Icc (start i) (target i)) {H : ℕ} [NeZero H]
    (hH : 4 * side j i ≤ H) {a : ℝ} (ha : 0 < a) :
    ∃ l v, VacuumEstimate (cubeSlice H) β l v a
      (-Real.log ((28 / 125) ^ 2) / (((4 * side j i : ℕ) : ℝ) * a)) :=
  every_size (by linarith only [(step_bounds i).1, ht.1]) (by norm_num) ha
    (by unfold side Aperanton.SignedWilsonSchedule4D.base; positivity)
    (schedule_trace hex i ht H hH)

open Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D
  (period scale reading wide pairChance chance_bounds)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (half_side)

theorem wide_reading {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {b : ℕ} {q : ℝ}
    (h : CubeBound β b (period m) q) :
    reading β m ≤ 54 * q ^ ((period m : ℝ) / b) := by
  have hs := h.exactTrace (period m) le_rfl
  have hd := (timeExcitation_bounds G su2FundRep hβ (cubeSlice (period m))
    (period m) (NeZero.pos _)).2.1
  have hi := Real.add_one_le_exp (timeExcitation G su2FundRep β (cubeSlice (period m)) (period m))
  unfold excited at hs
  have hz : reading β m ≤ 27 * swapDefect4D G (charPlaq G su2FundRep) β (period m) :=
    half_side G su2FundRep hβ (period m)
  rw [Aperanton.ColdCubeVarianceRate4D.swapDefect4D_eq_exactAxis0Defect_cubeRep
    G su2FundRep hβ] at hz
  change reading β m ≤ 27 * exactAxis0Defect G su2FundRep β (period m) (cubeSlice (period m)) at hz
  linarith only [hs, hd, hi, hz]

/-- A trace at spatial side n and period n/2 controls independent starts
on the wider slice of side 2n, without identifying the two measures. -/
theorem independent_pair_floor {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {b : ℕ} {q : ℝ}
    (h : CubeBound β b (period m) q) :
    1 - 54 * q ^ ((period m : ℝ) / b) - Real.exp (-(0.06 * scale m)) ≤ pairChance β m := by
  have hx := wide_reading hβ m h
  have hu := (chance_bounds β (wide m) m (0.03 * scale m)).2
  rw [show 2 * (0.03 * scale m) = 0.06 * scale m by ring] at hu
  change Real.exp (-reading β m) ≤ pairChance β m + _ at hu
  linarith only [hu, hx, Real.add_one_le_exp (-reading β m)]

/-- A numerical bound for the actual stopped-test event on the entire common
seed interval. In particular the estimate does not have a shrinking coupling width. -/
theorem seed_pair {β : ℝ} (hβ : 0 ≤ β) (hu : β ≤ 32957 / 100000)
    (m : ℕ) (hn : 2097152 ≤ scale m) :
    0.99999 ≤ pairChance β m ∧ Real.exp (-(0.0465 * scale m)) ≤ pairChance β m := by
  have hp : (4096 : ℝ) ≤ period m := by unfold scale at hn; linarith
  have hr := independent_pair_floor hβ m (first_interval (H := period m) hβ hu
    (by have : 4096 ≤ period m := by exact_mod_cast hp
        omega))
  have hq : (((28 / 125 : ℝ) ^ 2) ^ ((period m : ℝ) / (512 : ℕ))) ≤
      ((28 / 125 : ℝ) ^ 2) ^ (8 : ℕ) := by
    rw [← Real.rpow_natCast ((28 / 125 : ℝ) ^ 2) 8]
    refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
    push_cast at hp ⊢
    linarith only [hp]
  have he : Real.exp (-(0.06 * scale m)) ≤ 1 / 120000 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [hn, Real.add_one_le_exp (0.06 * scale m)])
  have h : 0.99999 ≤ pairChance β m := by linarith only [hr, hq, he]
  refine ⟨h, le_trans ?_ h⟩
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith only [hn, Real.add_one_le_exp (0.0465 * scale m)]

open Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D
  (likelihood signed_replacement)

/-- Quantitative replacement on every large enough even circle and every
continuous signed test, for one fixed exact wave before all tests are chosen. -/
theorem periodic_error {β q : ℝ} {b H : ℕ} [NeZero H] (hβ : 0 ≤ β)
    (h : CubeBound β b H q) (m : ℕ) (hm : H ≤ 2 * (m + 1))
    {v : (Link3D (cubeSlice H) → G) → ℝ} (hv : Continuous v) (hp : ∀ x, 0 < v x)
    (hn : energy (sliceHaar3D G (cubeSlice H)) v = 1) {l : ℝ} (hl : 0 < l)
    (he : ∀ x, evolve (sliceHaar3D G (cubeSlice H))
      (wilsonLayer su2GaugeCarrier β (cubeSlice H)) v x = l * v x)
    {F : (Link4D (cons4 (m + m + 1 + 1) (cubeSlice H)) → G) → ℝ} (hf : Continuous F) :
    let P := ymExpect4D G su2GaugeCarrier.wilsonPlaq β (cons4 (m + m + 1 + 1) (cubeSlice H))
    (P (fun U ↦ F U * likelihood (cubeSlice H) β m v l U) - P F) ^ 2 ≤
      P (fun U ↦ F U ^ 2) * q ^ (((2 * (m + 1) : ℕ) : ℝ) / b) := by
  intro P
  refine (signed_replacement _ β m hv hn hl he hf).trans ?_
  rw [exact_excess _ β hβ hv hp hn hl he]
  exact mul_le_mul_of_nonneg_left (h.exactTrace _ hm)
    (ymExpect4D_sq_nonneg G (continuous_charPlaq G su2FundRep) β _ F)

open Aperanton.OccupiedStrip4D (A)
open Aperanton.CommonWilsonSeed4D (wilson_powers)
open Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D (chance_of_margin)
open Aperanton.WilsonBetweenBoxes4D (all_sizes)

/-- One failure forces a simultaneous lower bound on *every* smaller
box up to p/512, at this coupling. No relation of divisibility is imposed. -/
theorem every_smaller_box {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (hn : 2097152 ≤ scale m)
    (hfail : pairChance β m < Real.exp (-(0.0465 * scale m)))
    (b : ℕ) (hb : 0 < b) (hsize : 512 * b ≤ period m) : 31 / 200 ≤ A b β := by
  by_contra! h
  have hh := wilson_powers hβ h 9
  have hq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32 / 5)
    (Aperanton.CommonWilsonSeed4D.wilson_nonneg hβ b))
    (show 32 / 5 * A b β ≤ 124 / 125 by linarith only [h]) (2 ^ 9 : ℕ)
  have hsmall : (124 / 125 : ℝ) ^ (2 ^ 9 : ℕ) ≤ 0.08 := by
    have hu : (124 / 125 : ℝ) ^ (64 : ℕ) ≤ 64 / 100 := by norm_num
    rw [show (2 ^ 9 : ℕ) = 64 * 8 by rfl, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hu 8).trans (by norm_num)
  have hbase : 32 / 5 * A (512 * b) β ≤ 0.08 := hh.trans (hq.trans hsmall)
  have hc := all_sizes hβ (by positivity) hsize (by linarith only [hbase])
    (by norm_num) hbase
  have hs := wide_reading hβ m hc
  have hl : (0.08 : ℝ) ^ ((period m : ℝ) / ((512 * b : ℕ) : ℝ)) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  apply hfail.not_ge
  refine chance_of_margin (m := m) (M := wide m) (u := 0.03 * scale m)
    (v := 0.0465 * scale m) (t := β) (by linarith only [hn]) ?_
  change reading β m ≤ 0.0465 * scale m - 1
  linarith only [hs, hl, hn]

/-- Exact divisibility gives the same bar through the tested period itself. -/
theorem every_dyadic_ancestor {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (hn : 2097152 ≤ scale m)
    (hfail : pairChance β m < Real.exp (-(0.0465 * scale m)))
    (k b : ℕ) (hsize : 2 ^ k * b = period m) : 31 / 200 ≤ A b β := by
  by_contra! h
  have hh := wilson_powers hβ h k
  rw [hsize] at hh
  have hr : (32 / 5 * A b β) ^ (2 ^ k : ℕ) ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by norm_num) (Aperanton.CommonWilsonSeed4D.wilson_nonneg hβ b))
      (by linarith only [h])
  have hz : reading β m ≤ 27 * A (period m) β :=
    half_side G su2FundRep hβ (period m)
  apply hfail.not_ge
  refine chance_of_margin (m := m) (M := wide m) (u := 0.03 * scale m)
    (v := 0.0465 * scale m) (t := β) (by linarith only [hn]) ?_
  change reading β m ≤ 0.0465 * scale m - 1
  linarith only [hh, hr, hz, hn]

open Aperanton.SignedWilsonSchedule4D (First initial first_of_hit)
open Aperanton.CommonWilsonSeed4D (wilson_double)

private theorem prior_crossing (j i : ℕ) {β : ℝ} (ht : β ∈ Set.Icc (start i) (target i))
    (hh : 0.10 ≤ A (side j i) β) :
    ∃ r ≤ i, ∃ l u, First j r l u ∧ u ≤ β := by
  induction i generalizing β with
  | zero =>
    obtain ⟨l,u,h,hu⟩ := first_of_hit (initial j) ht hh
    exact ⟨0,le_rfl,l,u,h,hu⟩
  | succ i ih =>
    by_cases hc : 0.10 ≤ A (side j i) (target i)
    · obtain ⟨r,hr,l,u,h,hu⟩ := ih ⟨(step_bounds i).2.1,le_rfl⟩ hc
      exact ⟨r, Nat.le_succ_of_le hr,l,u,h,hu.trans ht.1⟩
    have h0 : 0 ≤ target i := by linarith only [(step_bounds i).1, (step_bounds i).2.1]
    have hbase : A (side j (i + 1)) (start (i + 1)) ≤ 0.035 := by
      rw [show side j (i + 1) = 2 * side j i by unfold side; rw [pow_succ', mul_assoc]]
      exact wilson_double (β := target i) h0 (by linarith only [lt_of_not_ge hc])
    obtain ⟨l,u,h,hu⟩ := first_of_hit hbase ht hh
    exact ⟨_, le_rfl,l,u,h,hu⟩

/-- The obstruction lies in the elapsed part of the real schedule, on
each base for which the tested period is a dyadic multiple of the current side. -/
theorem crossing_before_failure {j i k : ℕ} {β : ℝ} (ht : β ∈ Set.Icc (start i) (target i))
    (m : ℕ) (hn : 2097152 ≤ scale m) (hsize : 2 ^ k * side j i = period m)
    (hfail : pairChance β m < Real.exp (-(0.0465 * scale m))) :
    ∃ r ≤ i, ∃ l u, First j r l u ∧ u ≤ β := by
  have hβ : 0 ≤ β := by linarith only [ht.1, (step_bounds i).1]
  exact prior_crossing j i ht ((show (0.10 : ℝ) ≤ 31 / 200 by norm_num).trans
    (every_dyadic_ancestor hβ m hn hfail k _ hsize))

end ExactTrace

section Winding

open Aperanton.DoublingOfASideOfTheTorusWithTheTurnsOfItsPlanes4D (Pl threeMeans six)
open Aperanton.TorusOfSU2FromTheWindingClasses4D
  (classSite cls su2_swapDefect4D_le_of_classes su2_halfBox_le_of_classes)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)

/-- Combine the winding upper comparison with the lower bound for the
actual four-torus. Only the normalized class sum remains to be estimated. -/
theorem side_two_of_winding {β : ℝ} (hβ : 0 ≤ β) {B : (Pl → ZMod 2) → ℝ}
    (hB : ∀ᶠ j in atTop, ∀ k c,
      classSite (N := fun _ ↦ 2) (fun _ ↦ ⟨1, rfl⟩) β j k c ≤ B c)
    (h : threeMeans (fun a b c d e g ↦ cls B (six a b c d e g)) ≤
      Real.exp 0.14 * ((1 + 64 * spinLevel 1 β ^ 6) ^ 4 * (1 + 768 * spinLevel 1 β ^ 6)) ^ 2)
    {a : ℝ} (ha : 0 < a) :
    ∃ l v, VacuumEstimate (spatial 0) β l v a (Real.log 6 / (2 * a)) := by
  let y := (1 + 64 * spinLevel 1 β ^ 6) ^ 4 * (1 + 768 * spinLevel 1 β ^ 6)
  have hy : 0 < y := by unfold y; positivity
  have hi := su2_halfBox_le_of_classes (n := 2) (m := 0) hβ rfl hB
  have hc : Continuous chi := continuous_charPlaq G su2FundRep
  have hz := wilsonPartition4D_pos G hc β (boxHalf4D 2)
  have hp := pos_of_mul_pos_right (hz.trans_le hi)
    (pow_pos (pow_pos (tiltZ_pos (continuous_charPlaq G su2FundRep) β) _) 8).le
  have hu := Real.log_le_log hp h
  change _ ≤ Real.log (Real.exp 0.14 * y ^ 2) at hu
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hy 2).ne', Real.log_exp, Real.log_pow] at hu
  have hd := Real.log_le_log (pow_pos hy 4)
    (Aperanton.TorusOfSideFourFromBelow4D.wilsonPartition4D_four_ge hβ)
  rw [Real.log_pow] at hd
  push_cast at hu hd
  have hdef : swapDefect4D G chi β 2 ≤ 0.28 := by
    refine (su2_swapDefect4D_le_of_classes (n := 2) (m := 0) hβ rfl hB).trans ?_
    linarith only [hu, hd]
  rw [Aperanton.ColdCubeVarianceRate4D.swapDefect4D_eq_exactAxis0Defect_cubeRep
    G su2FundRep hβ] at hdef
  simpa only [Nat.cast_zero, zero_add, mul_one] using
    at_stopped_bar (spatial 0) β 0 hdef ha

end Winding

end Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D
