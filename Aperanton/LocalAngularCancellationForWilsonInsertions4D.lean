/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WilsonAngularVariance4D
import Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D
import Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
import Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
import Aperanton.SwapDefectOfTheWilsonLatticeAtSmallCouplingFromTheGasOfClusters4D
import Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D
import Aperanton.OneStepCut4D
import Aperanton.DobrushinMeasure

/-!
# Local angular cancellation for Wilson insertions

Integrate out each selected coarse link while holding the fine field fixed.
The conditional mean cancels before the sum over the changed sharpnesses.
For a local observable both the covariance and the quadratic error only
use its support. The plaquette estimates hold on tori of every side.

Take two independent Wilson fields in the fine box. Sample a retained
field from each with its own normalized stapled kernel. The normalized
determinant of the opposite cuts gives one scalar on each scale. Complete
a square in the two scalars to split the change of the normalized defect
into the mean square with weight 2 / (1 + x²) and a signed transport.
Their sharpness responses cancel at each bond.

The square root of the mean square with this weight is Lipschitz for
simultaneous changes in the sharpness on either replica. Its bound uses
the sum of the squared changes on the two time slices, with no contribution
from the bulk. The last section converts a bound on the signed increment
to the cold iteration via the original Wilson log moment generating functions.
-/

namespace Aperanton.LocalAngularCancellationForWilsonInsertions4D

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (integral_eq_integral_integral_update)
open Aperanton.Measure (OscBound)
open Aperanton.OneStep4D (DependsOn)
open Aperanton.SU2StapledNormalizer4D Aperanton.SU2CentredStapleCoercivity4D
open Aperanton.WilsonStapleRadialResponse4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.AngularCompensationInTheWilsonBlock4D
open Aperanton.WilsonAngularVariance4D (insertion_expansion)

set_option autoImplicit false
noncomputable section

/-! ## Product integration at one selected link -/

abbrev Links (I : Type*) := I → SU2Group
abbrev Kernels (I : Type*) := I → SU2Group → ℝ

section Product

variable {I : Type*}

structure Normal (K : Kernels I) : Prop where
  cont : ∀ i, Continuous (K i)
  pos : ∀ i v, 0 < K i v
  mass : ∀ i, ∫ v, K i v ∂probHaar SU2Group = 1

variable [Fintype I]

def productHaar (I : Type*) [Fintype I] :=
  MeasureTheory.Measure.pi fun _ : I ↦ probHaar SU2Group

instance : IsProbabilityMeasure (productHaar I) := by
  unfold productHaar
  infer_instance

def weight (K : Kernels I) (V : Links I) := ∏ i, K i (V i)

def avg (K : Kernels I) (F : Links I → ℝ) :=
  ∫ V, weight K V * F V ∂productHaar I

def connected (K : Kernels I) (F H : Links I → ℝ) :=
  avg K (fun V ↦ F V * H V) - avg K F * avg K H

variable {K : Kernels I} {F G : Links I → ℝ}

theorem Normal.weight_pos (h : Normal K) (V : Links I) : 0 < weight K V :=
  Finset.prod_pos fun _ _ ↦ h.pos _ _

theorem Normal.weight_cont (h : Normal K) : Continuous (weight K) :=
  continuous_finsetProd _ fun i _ ↦ (h.cont i).comp (continuous_apply i)

theorem Normal.one (h : Normal K) :
    ∫ V, weight K V ∂productHaar I = 1 := by
  rw [productHaar, show weight K = (fun V ↦ ∏ i, K i (V i)) from rfl,
    integral_fintype_pi_prod _ _ h.cont]
  exact Finset.prod_eq_one fun i _ ↦ h.mass i

theorem Normal.const (h : Normal K) (b : ℝ) : avg K (fun _ ↦ b) = b := by
  rw [avg, integral_mul_const, h.one, one_mul]

theorem compact_int {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
    {μ : MeasureTheory.Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Normal.mono (h : Normal K) (hf : Continuous F) (hg : Continuous G)
    (hle : ∀ V, F V ≤ G V) : avg K F ≤ avg K G :=
  integral_mono (compact_int (h.weight_cont.mul hf))
    (compact_int (h.weight_cont.mul hg))
    (fun V ↦ mul_le_mul_of_nonneg_left (hle V) (h.weight_pos V).le)

theorem avg_scale (K : Kernels I) (F : Links I → ℝ) (b : ℝ) :
    avg K (fun V ↦ b * F V) = b * avg K F := by
  simp only [avg, ← integral_const_mul, mul_left_comm b]

theorem Normal.sub (h : Normal K) (hf : Continuous F) (hg : Continuous G) :
    avg K (fun V ↦ F V - G V) = avg K F - avg K G := by
  simp only [avg, mul_sub]
  exact integral_sub (compact_int (h.weight_cont.mul hf))
    (compact_int (h.weight_cont.mul hg))

theorem Normal.abs_mono (h : Normal K) (hf : Continuous F) (hg : Continuous G)
    (hle : ∀ V, |F V| ≤ G V) : |avg K F| ≤ avg K G := by
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono (compact_int (h.weight_cont.mul hf)).abs
    (compact_int (h.weight_cont.mul hg)) (fun V ↦ ?_)
  rw [abs_mul, abs_of_pos (h.weight_pos V)]
  exact mul_le_mul_of_nonneg_left (hle V) (h.weight_pos V).le

theorem Normal.sum (h : Normal K) {P : Type*} (S : Finset P) (f : P → Links I → ℝ)
    (hf : ∀ p ∈ S, Continuous (f p)) :
    avg K (fun V ↦ ∑ p ∈ S, f p V) = ∑ p ∈ S, avg K (f p) := by
  simp only [avg, Finset.mul_sum]
  exact integral_finsetSum _ fun p hp ↦
    (compact_int (h.weight_cont.mul (hf p hp)))

variable [DecidableEq I]

def reduceAt (K : Kernels I) (i : I) (F : Links I → ℝ) (V : Links I) :=
  ∫ x, K i x * F (Function.update V i x) ∂probHaar SU2Group

def exterior (K : Kernels I) (i : I) (V : Links I) :=
  ∏ j ∈ univ.erase i, K j (V j)

theorem weight_update (K : Kernels I) (V : Links I) (i : I) (v : SU2Group) :
    weight K (Function.update V i v) = exterior K i V * K i v := by
  rw [weight, ← Finset.prod_erase_mul _ _ (mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]

theorem Normal.reduce (h : Normal K) (i : I) (hf : Continuous F) :
    avg K F = ∫ V, exterior K i V * reduceAt K i F V ∂productHaar I := by
  have hc : Continuous (fun V ↦ weight K V * F V) := h.weight_cont.mul hf
  rw [avg, productHaar, integral_eq_integral_integral_update
    (probHaar SU2Group) i hc.measurable (compact_int hc)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  simp only [reduceAt, weight_update, integral_const_mul, mul_assoc]

omit [Fintype I] in
theorem update_cont (i : I) :
    Continuous (fun p : Links I × SU2Group ↦ Function.update p.1 i p.2) := by
  apply continuous_pi
  intro j
  by_cases he : j = i
  · subst j
    simpa only [Function.update_self] using
      (continuous_snd : Continuous (fun p : Links I × SU2Group ↦ p.2))
  · simp only [Function.update_of_ne he]
    exact (continuous_apply j).comp continuous_fst

omit [Fintype I] in
theorem Normal.reduce_cont [Finite I] (h : Normal K) (i : I) (hf : Continuous F) :
    Continuous (reduceAt K i F) :=
  continuous_integral_compact (probHaar SU2Group) _
    (((h.cont i).comp continuous_snd).mul (hf.comp (update_cont i)))

theorem Normal.project (h : Normal K) (i : I) (hf : Continuous F) :
    avg K (reduceAt K i F) = avg K F := by
  rw [h.reduce i (h.reduce_cont i hf), h.reduce i hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  simp only [reduceAt, Function.update_idem, integral_mul_const, h.mass i, one_mul]

theorem Normal.independent (h : Normal K) (i : I) (hf : Continuous F)
    (hi : ∀ V v, F (Function.update V i v) = F V) {e : SU2Group → ℝ} (he : Continuous e) :
    avg K (fun V ↦ F V * e (V i)) =
      avg K F * ∫ v, K i v * e v ∂probHaar SU2Group := by
  rw [h.reduce i (F := fun V ↦ F V * e (V i)) (hf.mul (he.comp (continuous_apply i))),
    h.reduce i hf, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  have hu (v : SU2Group) : K i v * (F V * e v) = F V * (K i v * e v) := mul_left_comm _ _ _
  simp only [reduceAt, hi, Function.update_self, hu, integral_const_mul, integral_mul_const,
    h.mass i, one_mul, mul_assoc]

omit [DecidableEq I] in
theorem Normal.single (h : Normal K) (i : I) {e : SU2Group → ℝ} (he : Continuous e) :
    avg K (fun V ↦ e (V i)) = ∫ v, K i v * e v ∂probHaar SU2Group := by
  classical
  simpa only [one_mul, h.const] using
    h.independent i (F := fun _ ↦ 1) continuous_const (fun _ _ ↦ rfl) he

/-- Replace the test in a one-link covariance by its fluctuation around
its mean over this link. Only values on this coordinate fibre enter. -/
theorem Normal.localize (h : Normal K) (i : I) (hf : Continuous F)
    {e : SU2Group → ℝ} (he : Continuous e) :
    connected K F (fun V ↦ e (V i)) =
      avg K (fun V ↦ (F V - reduceAt K i F V) * e (V i)) := by
  have he' : Continuous (fun V : Links I ↦ e (V i)) := he.comp (continuous_apply i)
  have hp (V : Links I) (v : SU2Group) :
      reduceAt K i F (Function.update V i v) = reduceAt K i F V := by
    simp only [reduceAt, Function.update_idem]
  simp only [sub_mul]
  rw [connected, h.sub (F := fun V ↦ F V * e (V i))
    (G := fun V ↦ reduceAt K i F V * e (V i)) (hf.mul he') ((h.reduce_cont i hf).mul he'),
    h.independent i (h.reduce_cont i hf) hp he, h.project i hf, h.single i he]

omit [Fintype I] in
theorem Normal.oscillation (h : Normal K) {d : I → ℝ} (hd : OscBound F d)
    (hf : Continuous F) (i : I) (V : Links I) :
    |F V - reduceAt K i F V| ≤ d i := by
  let μ := probHaar SU2Group
  have hu : Continuous fun x ↦ Function.update V i x :=
    (update_cont i).comp (continuous_const.prodMk continuous_id)
  have hi (b : ℝ) : ∫ v, K i v * b ∂μ = b := by
    rw [integral_mul_const, h.mass i, one_mul]
  have hp (v : SU2Group) : |F V - F (Function.update V i v)| ≤ d i := by
    simpa only [Function.update_eq_self] using hd i V (V i) v
  have hl : F V - d i ≤ reduceAt K i F V :=
    calc
      _ = ∫ v, K i v * (F V - d i) ∂μ := (hi _).symm
      _ ≤ _ := integral_mono (compact_int ((h.cont i).mul continuous_const))
        (compact_int ((h.cont i).mul (hf.comp hu))) fun v ↦
          mul_le_mul_of_nonneg_left (by
              simp only [Function.comp_apply]
              linarith [(abs_le.mp (hp v)).2]) (h.pos i v).le
  have hr : reduceAt K i F V ≤ F V + d i :=
    calc
      _ ≤ ∫ v, K i v * (F V + d i) ∂μ :=
        integral_mono (compact_int ((h.cont i).mul (hf.comp hu)))
          (compact_int ((h.cont i).mul continuous_const)) fun v ↦
            mul_le_mul_of_nonneg_left (by
              simp only [Function.comp_apply]
              linarith [(abs_le.mp (hp v)).1]) (h.pos i v).le
      _ = _ := hi _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Normal.connected_abs (h : Normal K) (i : I) {d : I → ℝ} (hd : OscBound F d)
    (hf : Continuous F) {e : SU2Group → ℝ} (he : Continuous e) (hp : ∀ v, 0 ≤ e v) :
    |connected K F (fun V ↦ e (V i))| ≤ d i * ∫ v, K i v * e v ∂probHaar SU2Group := by
  have he' : Continuous (fun V : Links I ↦ e (V i)) := he.comp (continuous_apply i)
  rw [h.localize i hf he, ← h.single i he, ← avg_scale]
  refine h.abs_mono ((hf.sub (h.reduce_cont i hf)).mul he') (continuous_const.mul he') ?_
  intro V
  rw [abs_mul, abs_of_nonneg (hp (V i))]
  exact mul_le_mul_of_nonneg_right (h.oscillation hd hf i V) (hp _)

end Product

/-! ## Exact restriction of the perturbation to the coordinates read by a test -/

section Support

variable {I : Type*} [Fintype I] [DecidableEq I] {K L : Kernels I} {F : Links I → ℝ}

theorem replace_coordinate (hk : Normal K) (hl : Normal L) (i : I)
    (hkl : ∀ j, j ≠ i → K j = L j) (hf : Continuous F)
    (hi : ∀ V v, F (Function.update V i v) = F V) :
    avg K F = avg L F := by
  have he (V : Links I) : exterior K i V = exterior L i V :=
    Finset.prod_congr rfl fun j hj ↦ congrFun (hkl j (ne_of_mem_erase hj)) _
  rw [hk.reduce i hf, hl.reduce i hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  simp only [he, reduceAt, hi, integral_mul_const, hk.mass, hl.mass]

theorem replace_coordinates (hk : Normal K) (hl : Normal L) (hf : Continuous F)
    (s : Finset I) (hi : ∀ i ∈ s, ∀ V v, F (Function.update V i v) = F V)
    (hkl : ∀ j ∉ s, K j = L j) : avg K F = avg L F := by
  induction s using Finset.induction_on generalizing K with
  | empty =>
    have h : K = L := funext (fun j ↦ hkl j (notMem_empty j))
    rw [h]
  | @insert i s _ ih =>
    let A := Function.update K i (L i)
    have ha : Normal A := by
      constructor
      · intro j
        by_cases he : j = i
        · simpa [A, he] using hl.cont i
        · simpa [A, he] using hk.cont j
      · intro j v
        by_cases he : j = i
        · simpa [A, he] using hl.pos i v
        · simpa [A, he] using hk.pos j v
      · intro j
        by_cases he : j = i
        · simpa [A, he] using hl.mass i
        · simpa [A, he] using hk.mass j
    have he : avg K F = avg A F :=
      replace_coordinate hk ha i (fun j hj ↦ (Function.update_of_ne hj _ _).symm) hf
        (hi i (mem_insert_self _ _))
    refine he.trans (ih ha (fun j hj ↦ hi j (mem_insert_of_mem hj)) ?_)
    intro j hj
    by_cases hji : j = i
    · simp [A, hji]
    · rw [show A j = K j from Function.update_of_ne hji _ _]
      exact hkl j (by simp [hji, hj])

omit [DecidableEq I] in
theorem connected_sum (h : Normal K) (q : I → ℝ) (e : I → SU2Group → ℝ)
    (he : ∀ i, Continuous (e i)) (hf : Continuous F) :
    connected K F (fun V ↦ ∑ i, q i * e i (V i)) =
      ∑ i, q i * connected K F (fun V ↦ e i (V i)) := by
  have hu (i : I) : Continuous (fun V : Links I ↦ e i (V i)) :=
    (he i).comp (continuous_apply i)
  have hh (V : Links I) (i : I) : F V * (q i * e i (V i)) = q i * (F V * e i (V i)) :=
    mul_left_comm _ _ _
  simp only [connected, Finset.mul_sum, hh]
  rw [h.sum univ (fun i V ↦ q i * (F V * e i (V i))) (fun i _ ↦
    continuous_const.mul (hf.mul (hu i))),
    h.sum univ (fun i V ↦ q i * e i (V i)) (fun i _ ↦ continuous_const.mul (hu i))]
  simp only [avg_scale, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib,
    mul_left_comm (avg K F)]

end Support

/-! ## The normalized SU(2) angular law at arbitrary link sharpnesses -/

section Angular

variable {Nf Nc : Fin 4 → ℕ}

def law (U : Links (Link4D Nf)) (c : Link4D Nc → ℝ) : Kernels (Link4D Nc) :=
  fun i v ↦ stapledLinkKer SU2Group chi (c i) U i v

def direction (a : ℝ) (q : Link4D Nc → ℝ) (t : ℝ) := fun i ↦ a - t * q i

theorem chi_cont : Continuous chi := continuous_charPlaq SU2Group su2FundRep

theorem normal_law (U : Links (Link4D Nf)) (c : Link4D Nc → ℝ) :
    Normal (law U c) := by
  refine ⟨fun i ↦ ?_, fun i v ↦ stapledLinkKer_pos SU2Group chi_cont (c i) U i v,
    fun i ↦ integral_stapledLinkKer SU2Group chi_cont (c i) U i⟩
  have hc : Continuous (fun v ↦ stapledLinkAct chi (c i) U i v) := by
    simp_rw [stapledLinkAct_def]
    exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦ chi_cont.comp (continuous_const.mul continuous_id))
  exact (Real.continuous_exp.comp hc).div_const _

theorem angle_cont (U : Links (Link4D Nf)) (i : Link4D Nc) : Continuous (angular U i) := by
  unfold angular stapledPathDeficit
  exact (continuous_const.sub
    (continuous_const.mul (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦
      chi_cont.comp (continuous_const.mul continuous_id)))).sub continuous_const

variable [∀ j, NeZero (Nc j)] (U : Links (Link4D Nf))

def average (c : Link4D Nc → ℝ) (F : Links (Link4D Nc) → ℝ) := avg (law U c) F

def response (c q : Link4D Nc → ℝ) (F : Links (Link4D Nc) → ℝ) :=
  connected (law U c) F (energy U q)

def bondResponse (c : Link4D Nc → ℝ) (F : Links (Link4D Nc) → ℝ) (i : Link4D Nc) :=
  connected (law U c) F (fun V ↦ angular U i (V i))

def compensated (a r : ℝ) := 3 / 2 - residual (a * r)

theorem average_eq (a : ℝ) (q : Link4D Nc → ℝ) (t : ℝ) (F : Links (Link4D Nc) → ℝ) :
    average U (direction a q t) F =
      ∫ V, density U a q t V * F V ∂linkHaar4D SU2Group Nc := rfl

theorem average_const (a : ℝ) (F : Links (Link4D Nc) → ℝ) :
    average U (fun _ ↦ a) F =
      ∫ V, stapledBlockKer SU2Group chi a U V * F V ∂linkHaar4D SU2Group Nc := rfl

theorem average_log (a : ℝ) (F : Links (Link4D Nc) → ℝ) :
    expMean SU2Group (logDensity U a) F = average U (fun _ ↦ a) F := by
  simpa only [zero_mul, add_zero, sub_zero, average, avg, law, weight, productHaar,
    density, linkHaar4D] using mean_eq U a (fun _ : Link4D Nc ↦ 0) F 0

theorem response_log (a : ℝ) (q : Link4D Nc → ℝ) (F : Links (Link4D Nc) → ℝ) :
    expCov SU2Group (logDensity U a) F (energy U q) = response U (fun _ ↦ a) q F := by
  simp only [expCov, average_log]
  rfl

theorem compensation (c : Link4D Nc → ℝ) (i : Link4D Nc) :
    c i * (∫ v, law U c i v * angular U i v ∂probHaar SU2Group) =
      compensated (c i) (pathRadius U i) := by
  have h := angular_compensation U (c i) i
  rw [← average_const, average, (normal_law _ _).single i (angle_cont U i)] at h
  exact h

theorem compensation_bound (c : Link4D Nc → ℝ) (i : Link4D Nc) {b : ℝ}
    (hb : 0 < b) (hc : b ≤ c i) :
    (∫ v, law U c i v * angular U i v ∂probHaar SU2Group) ≤ 3 / (2 * b) := by
  have h := compensation U c i
  have h₀ := (residual_range (mul_nonneg (hb.le.trans hc) (radius_nonneg U i))).1
  have hp : 0 ≤ ∫ v, law U c i v * angular U i v ∂probHaar SU2Group :=
    integral_nonneg fun v ↦ mul_nonneg ((normal_law U c).pos i v).le (angular_nonneg U i v)
  unfold compensated at h
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hc hp]

end Angular

/-! ## First response after subtraction of the conditional angular mean -/

section Response

variable {Nf Nc : Fin 4 → ℕ} [∀ j, NeZero (Nc j)] (U : Links (Link4D Nf))
    (c q : Link4D Nc → ℝ) {F : Links (Link4D Nc) → ℝ}

theorem connected_response (hf : Continuous F) :
    response U c q F = ∑ i, q i * bondResponse U c F i :=
  connected_sum (normal_law U c) q (angular U) (angle_cont U) hf

theorem local_response (hf : Continuous F) (i : Link4D Nc) :
    bondResponse U c F i = average U c
      (fun V ↦ (F V - reduceAt (law U c) i F V) * angular U i (V i)) :=
  (normal_law U c).localize i hf (angle_cont U i)

/-- The full radial term is removed by the angular mean at the actual
path radius, even on an incoherent cell. -/
theorem radial_subtraction (F : Links (Link4D Nc) → ℝ) (i : Link4D Nc) :
    c i * bondResponse U c F i =
      c i * average U c (fun V ↦ F V * angular U i (V i)) -
      compensated (c i) (pathRadius U i) * average U c F := by
  rw [bondResponse, connected, (normal_law U c).single i (angle_cont U i),
    ← compensation U c i, average, average]
  ring

theorem no_response (hf : Continuous F) (i : Link4D Nc)
    (hi : ∀ V v, F (Function.update V i v) = F V) :
    bondResponse U c F i = 0 := by
  rw [bondResponse, connected, (normal_law U c).independent i hf hi (angle_cont U i),
    (normal_law U c).single i (angle_cont U i), sub_self]

theorem bond_bound (hf : Continuous F) {d : Link4D Nc → ℝ} (hd : OscBound F d)
    (i : Link4D Nc) {b : ℝ} (hb : 0 < b) (hc : b ≤ c i) :
    |bondResponse U c F i| ≤ d i * (3 / (2 * b)) := by
  have hp : 0 ≤ d i := (abs_nonneg _).trans (hd i (fun _ ↦ 1) 1 1)
  exact ((normal_law U c).connected_abs i hd hf (angle_cont U i) (angular_nonneg U i)).trans
    (mul_le_mul_of_nonneg_left (compensation_bound U c i hb hc) hp)

theorem response_bound (hf : Continuous F) {d : Link4D Nc → ℝ} (hd : OscBound F d)
    {b : ℝ} (hb : 0 < b) (hc : ∀ i, b ≤ c i) :
    |response U c q F| ≤ 3 / (2 * b) * ∑ i, |q i| * d i := by
  rw [connected_response U c q hf, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, mul_comm (3 / (2 * b)), mul_assoc]
  exact mul_le_mul_of_nonneg_left (bond_bound U c hf hd i hb (hc i)) (abs_nonneg _)

theorem sharpness_derivative (a t : ℝ) (hf : Continuous F) :
    HasDerivAt (fun s ↦ average U (direction a q s) F)
      (response U (direction a q t) q F) t :=
  angular_covariance U a q hf t

theorem finite_shift (hf : Continuous F) {d : Link4D Nc → ℝ} (hd : OscBound F d)
    {a b : ℝ} (hb : 0 < b) (ha : b ≤ a) (hq : ∀ i, b ≤ a - q i) :
    |average U (fun i ↦ a - q i) F - average U (fun _ ↦ a) F| ≤
      3 / (2 * b) * ∑ i, |q i| * d i := by
  let f := fun t ↦ average U (direction a q t) F
  have hh (t : ℝ) : HasDerivAt f (response U (direction a q t) q F) t :=
    sharpness_derivative U q a t hf
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f
    (fun t ↦ response U (direction a q t) q F) zero_lt_one
    (fun x _ ↦ (hh x).continuousAt.continuousWithinAt) (fun x _ ↦ hh x)
  have hc (i : Link4D Nc) : b ≤ direction a q t i := by
    unfold direction
    nlinarith [ht.1, ht.2, mul_le_mul_of_nonneg_left (hq i) ht.1.le]
  have h := response_bound U (direction a q t) q hf hd hb hc
  rw [he] at h
  have h₁ : direction a q 1 = fun i ↦ a - q i := by funext i; simp [direction]
  have h₀ : direction a q 0 = fun _ ↦ a := by funext i; simp [direction]
  simpa only [f, h₁, h₀, sub_zero, div_one] using h

end Response

/-! ## Finite changes with no charge for links outside the support -/

section Supported

variable {Nf Nc : Fin 4 → ℕ} [∀ j, NeZero (Nc j)] (U : Links (Link4D Nf))
    (s : Finset (Link4D Nc)) {F : Links (Link4D Nc) → ℝ}

omit [∀ j, NeZero (Nc j)] in
theorem unchanged (hs : DependsOn (· ∈ s) F) (i : Link4D Nc) (hi : i ∉ s)
    (V : Links (Link4D Nc)) (v : SU2Group) : F (Function.update V i v) = F V :=
  hs _ _ fun j hj ↦ by
    have hji : j ≠ i := fun he ↦ hi (he ▸ hj)
    exact Function.update_of_ne hji _ _

theorem support_average {c c' : Link4D Nc → ℝ} (hf : Continuous F)
    (hs : DependsOn (· ∈ s) F) (hc : ∀ i ∈ s, c i = c' i) :
    average U c F = average U c' F := by
  refine replace_coordinates (normal_law U c) (normal_law U c') hf sᶜ
    (fun i hi ↦ unchanged s hs i (mem_compl.mp hi)) ?_
  intro j hj
  have hj' : j ∈ s := by simpa using hj
  funext v
  simp only [law, hc j hj']

theorem support_response (c q : Link4D Nc → ℝ) (hf : Continuous F)
    (hs : DependsOn (· ∈ s) F) :
    response U c q F = ∑ i ∈ s, q i * bondResponse U c F i := by
  rw [connected_response U c q hf]
  exact (Finset.sum_subset (subset_univ s) fun i _ hi ↦
    by rw [no_response U c hf i (unchanged s hs i hi), mul_zero]).symm

omit [∀ j, NeZero (Nc j)] in
theorem oscillation_support {D : ℝ} (hd : ∀ V, |F V| ≤ D) (hs : DependsOn (· ∈ s) F) :
    OscBound F (fun i ↦ if i ∈ s then 2 * D else 0) := by
  intro i V v w
  dsimp only
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hd _) (hd _))
  · rw [ite_eq_right hi, unchanged s hs i hi, unchanged s hs i hi, sub_self, abs_zero]

theorem local_bound (c q : Link4D Nc → ℝ) (hf : Continuous F) (hs : DependsOn (· ∈ s) F)
    {D : ℝ} (hd : ∀ V, |F V| ≤ D) {b : ℝ} (hb : 0 < b) (hc : ∀ i ∈ s, b ≤ c i) :
    |response U c q F| ≤ 3 * D / b * ∑ i ∈ s, |q i| := by
  rw [support_response U s c q hf hs, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have h := bond_bound U c hf (oscillation_support s hd hs) i hb (hc i hi)
  rw [ite_eq_left hi] at h
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

def restrictTo (q : Link4D Nc → ℝ) (i : Link4D Nc) := if i ∈ s then q i else 0

theorem local_expansion (q : Link4D Nc → ℝ) (hf : Continuous F) (hs : DependsOn (· ∈ s) F)
    {D : ℝ} (hd : ∀ V, |F V| ≤ D) {a b : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (hq : ∀ i ∈ s, b ≤ a - q i) :
    |average U (fun i ↦ a - q i) F - average U (fun _ ↦ a) F -
      (∑ i ∈ s, q i * bondResponse U (fun _ ↦ a) F i)| ≤
        D * (9 / (4 * b ^ 2) * ∑ i ∈ s, q i ^ 2) := by
  have h₁ (i : Link4D Nc) : b ≤ a - restrictTo s q i := by
    unfold restrictTo
    split
    · exact hq i (by assumption)
    · simpa using ha
  have ht := insertion_expansion U a (restrictTo s q) hb ha h₁ hf hd
  have h₂ : average U (direction a (restrictTo s q) 1) F = average U (fun i ↦ a - q i) F :=
    support_average U s hf hs (fun i hi ↦ by simp [direction, restrictTo, hi])
  have h₃ : response U (fun _ ↦ a) (restrictTo s q) F =
      ∑ i ∈ s, q i * bondResponse U (fun _ ↦ a) F i := by
    rw [support_response U s _ _ hf hs]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [restrictTo, ite_eq_left hi]
  have h₄ : ∑ i, restrictTo s q i ^ 2 = ∑ i ∈ s, q i ^ 2 := by
    rw [← Finset.sum_subset (subset_univ s) (f := fun i ↦ restrictTo s q i ^ 2)
      (fun i _ hi ↦ by simp [restrictTo, hi])]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [restrictTo, ite_eq_left hi]
  rw [← average_eq, ← average_const, response_log, h₂, h₃, h₄] at ht
  exact ht

end Supported

/-! ## A bound independent of the box on each Wilson plaquette -/

open Aperanton.SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D
  (plaqLinks mem_plaqLinks)
open Aperanton.SwapDefectOfTheWilsonLatticeAtSmallCouplingFromTheGasOfClusters4D
  (card_plaqLinks_le)

section Plaquettes

variable {Nf Nc : Fin 4 → ℕ}

abbrev faceLinks (p : Plaquette4D Nc) :=
  SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D.plaqLinks p

def traceP (p : Plaquette4D Nc) (V : Links (Link4D Nc)) :=
  chi (plaquetteHolonomy4D V p)

theorem traceP_cont (p : Plaquette4D Nc) : Continuous (traceP p) :=
  chi_cont.comp (continuous_plaquetteHolonomy4D SU2Group p)

theorem traceP_bound (p : Plaquette4D Nc) (V : Links (Link4D Nc)) : |traceP p V| ≤ 2 := by
  simpa only [traceP, chi, Nat.cast_ofNat] using
    abs_charPlaq_le_dim SU2Group su2FundRep (plaquetteHolonomy4D V p)

theorem traceP_support (p : Plaquette4D Nc) : DependsOn (· ∈ faceLinks p) (traceP p) := by
  apply OneStep4D.dependsOn_hol (Q := p) _ chi
  intro i hi
  rw [faceLinks, mem_plaqLinks]
  rcases hi with h | h | h | h <;> simp [← h]

theorem sum_support_bound {I : Type*} (s : Finset I) (f : I → ℝ) {b : ℝ}
    (h : ∀ i ∈ s, f i ≤ b) : ∑ i ∈ s, f i ≤ s.card * b := by
  simpa only [sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum h : ∑ i ∈ s, f i ≤ ∑ _i ∈ s, b)

variable [∀ j, NeZero (Nc j)] (U : Links (Link4D Nf)) (q : Link4D Nc → ℝ)

/-- The change may involve every link in the torus. Both estimates read
the four links of the selected plaquette and no others. -/
theorem plaquette_response (p : Plaquette4D Nc) {a b δ : ℝ}
    (hb : 0 < b) (ha : b ≤ a) (hd : 0 ≤ δ)
    (hq : ∀ i ∈ faceLinks p, b ≤ a - q i ∧ |q i| ≤ δ) :
    let L := response U (fun _ ↦ a) q (traceP p)
    |L| ≤ 24 * δ / b ∧
      |average U (fun i ↦ a - q i) (traceP p) - average U (fun _ ↦ a) (traceP p) - L| ≤
        18 * δ ^ 2 / b ^ 2 := by
  intro L
  have hc : ((faceLinks p).card : ℝ) ≤ 4 := by exact_mod_cast card_plaqLinks_le p
  have h₁ := sum_support_bound (faceLinks p) (fun i ↦ |q i|) (fun i hi ↦ (hq i hi).2)
  have h₂ := sum_support_bound (faceLinks p) (fun i ↦ q i ^ 2) (b := δ ^ 2) fun i hi ↦ by
    rw [← sq_abs]
    gcongr
    exact (hq i hi).2
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right hc hd)
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  refine ⟨(local_bound U _ (fun _ ↦ a) q (traceP_cont p) (traceP_support p) (traceP_bound p)
    hb (fun _ _ ↦ ha)).trans ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left h₃ (by positivity : (0 : ℝ) ≤ 3 * 2 / b)).trans_eq
      (by ring)
  · rw [show L = _ from support_response U _ _ q (traceP_cont p) (traceP_support p)]
    refine (local_expansion U _ q (traceP_cont p) (traceP_support p) (traceP_bound p)
      hb ha (fun i hi ↦ (hq i hi).1)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄
      (by positivity : (0 : ℝ) ≤ 9 / (4 * b ^ 2))) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (by ring)

end Plaquettes

/-! ## Locality of the normalized Wilson replica observable -/

open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.WilsonTimeSymmetries4D (sliceAt continuous_sliceAt)

abbrev shape (m : ℕ) := cons4 (m + m + 1 + 1) (spatial m)
abbrev Bond (m : ℕ) := Link4D (shape m)
abbrev Field (m : ℕ) := Links (Bond m)
abbrev Pair (m : ℕ) := WilsonSlice SU2Group m × WilsonSlice SU2Group m

def double (m : ℕ) := 2 * m + 1

theorem shape_double (m : ℕ) (j : Fin 4) : shape (double m) j = 2 * shape m j := by
  cases j using Fin.cases <;> simp [shape, spatial, double] <;> omega

def lower (m : ℕ) := ZMod.finEquiv (m + m + 1 + 1) 0

def upper (m : ℕ) :=
  ZMod.finEquiv (m + m + 1 + 1) (Fin.succ (⟨m, by omega⟩ : Fin (m + m + 1)))

def sliceLink (m : ℕ) (t : ZMod (m + m + 1 + 1)) (e : Link3D (spatial m)) : Bond m :=
  (consSite4D t e.1, e.2.succ)

def cut (m : ℕ) : Finset (Bond m) :=
  univ.image (sliceLink m (lower m)) ∪ univ.image (sliceLink m (upper m))

theorem cut_size (m : ℕ) : (cut m).card ≤ 6 * (2 * (2 * (m + 1))) ^ 3 := by
  have hc : Fintype.card (Link3D (spatial m)) = (2 * (2 * (m + 1))) ^ 3 * 3 := by
    unfold Link3D Site3D
    rw [Fintype.card_prod, Fintype.card_pi]
    simp [spatial, ZMod.card]
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_univ, hc]
  omega

def endpoints (m : ℕ) : Field m → Pair m := oppositeCuts (spatial m) m

theorem endpoints_eq (m : ℕ) (V : Field m) :
    endpoints m V = (sliceAt (lower m) V, sliceAt (upper m) V) := rfl

theorem endpoints_cont (m : ℕ) : Continuous (endpoints m) :=
  (continuous_sliceAt (lower m)).prodMk (continuous_sliceAt (upper m))

theorem endpoints_local (m : ℕ) (V W : Field m) (h : ∀ i ∈ cut m, V i = W i) :
    endpoints m V = endpoints m W := by
  rw [endpoints_eq, endpoints_eq]
  apply Prod.ext
  · exact funext fun e ↦ h (sliceLink m (lower m) e)
      (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  · exact funext fun e ↦ h (sliceLink m (upper m) e)
      (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))

def label (m : ℕ) (β : ℝ) : Pair m × Pair m → ℝ := wilsonEta su2GaugeCarrier β m

theorem label_cont (m : ℕ) (β : ℝ) : Continuous (label m β) := by
  have hw := wilsonLayer_continuous su2GaugeCarrier β (spatial m)
  exact eta_continuous (continuous_slab _ hw m)
    (slab_pos _ hw (wilsonLayer_pos su2GaugeCarrier β (spatial m)) m)

theorem label_bound (m : ℕ) (β : ℝ) (p : Pair m × Pair m) : |label m β p| < 1 :=
  eta_abs_lt_one (slab_pos _ (wilsonLayer_continuous su2GaugeCarrier β (spatial m))
    (wilsonLayer_pos su2GaugeCarrier β (spatial m)) m) p

def observable (m : ℕ) (β : ℝ) (V W : Field m) :=
  label m β (endpoints m V, endpoints m W)

theorem observable_bound (m : ℕ) (β : ℝ) (V W : Field m) :
    |observable m β V W| < 1 := label_bound m β _

theorem observable_cont (m : ℕ) (β : ℝ) :
    Continuous (Function.uncurry (observable m β)) :=
  (label_cont m β).comp (((endpoints_cont m).comp continuous_fst).prodMk
    ((endpoints_cont m).comp continuous_snd))

theorem observable_left (m : ℕ) (β : ℝ) (W : Field m) :
    DependsOn (· ∈ cut m) (fun V ↦ observable m β V W) := by
  intro V V' h
  exact congrArg (fun z ↦ label m β (z, endpoints m W)) (endpoints_local m V V' h)

theorem observable_right (m : ℕ) (β : ℝ) (V : Field m) :
    DependsOn (· ∈ cut m) (observable m β V) := by
  intro W W' h
  exact congrArg (fun z ↦ label m β (endpoints m V, z)) (endpoints_local m W W' h)

/-! ## Probability laws for the two independent Wilson fields -/

section Densities

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [BorelSpace X]
    {μ : MeasureTheory.Measure X} [IsProbabilityMeasure μ] {w : X → ℝ}

def weighted (μ : MeasureTheory.Measure X) (w : X → ℝ) :=
  μ.withDensity fun x ↦ ENNReal.ofReal (w x)

theorem weighted_probability (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (h : ∫ x, w x ∂μ = 1) : IsProbabilityMeasure (weighted μ w) := by
  constructor
  rw [weighted, withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (compact_int hw)
      (Filter.Eventually.of_forall fun x ↦ (hp x).le), h, ENNReal.ofReal_one]

omit [CompactSpace X] [T2Space X] [IsProbabilityMeasure μ] in
theorem weighted_integral (hw : Continuous w) (hp : ∀ x, 0 < w x) (f : X → ℝ) :
    (∫ x, f x ∂weighted μ w) = ∫ x, w x * f x ∂μ := by
  rw [weighted, integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal (hp x).le, smul_eq_mul]

end Densities

def boltzmann (m : ℕ) (β : ℝ) (U : Field m) :=
  wilsonBoltzmann4D chi β U / wilsonPartition4D SU2Group chi β (shape m)

theorem boltzmann_cont (m : ℕ) (β : ℝ) : Continuous (boltzmann m β) :=
  (continuous_wilsonBoltzmann4D SU2Group chi_cont β).div_const _

theorem boltzmann_pos (m : ℕ) (β : ℝ) (U : Field m) : 0 < boltzmann m β U :=
  div_pos (Real.exp_pos _) (wilsonPartition4D_pos SU2Group chi_cont β _)

def wilson (m : ℕ) (β : ℝ) :=
  weighted (linkHaar4D SU2Group (shape m)) (boltzmann m β)

instance wilson_probability (m : ℕ) (β : ℝ) : IsProbabilityMeasure (wilson m β) := by
  apply weighted_probability (boltzmann_cont m β) (boltzmann_pos m β)
  unfold boltzmann
  rw [integral_div]
  exact div_self (wilsonPartition4D_pos SU2Group chi_cont β _).ne'

theorem wilson_integral (m : ℕ) (β : ℝ) (f : Field m → ℝ) :
    (∫ U, f U ∂wilson m β) = ymExpect4D SU2Group chi β (shape m) f := by
  rw [wilson, weighted_integral (boltzmann_cont m β) (boltzmann_pos m β), ymExpect4D]
  simp only [boltzmann, div_mul_eq_mul_div, integral_div]

theorem endpoints_integral (m : ℕ) (β : ℝ) {f : Pair m → ℝ} (hf : Continuous f) :
    (∫ U, f (endpoints m U) ∂wilson m β) =
      ∫ p, f p ∂wilsonEndpointLaw su2GaugeCarrier β m := by
  rw [wilson_integral]
  exact ymExpect4D_oppositeCuts su2GaugeCarrier β (spatial m) m f hf

def replicas (m : ℕ) (β : ℝ) := (wilson m β).prod (wilson m β)

instance replicas_probability (m : ℕ) (β : ℝ) : IsProbabilityMeasure (replicas m β) := by
  unfold replicas
  infer_instance

theorem replica_integral (m : ℕ) (β : ℝ) {f : Pair m × Pair m → ℝ} (hf : Continuous f) :
    (∫ p, f (endpoints m p.1, endpoints m p.2) ∂replicas m β) =
      ∫ z, f z ∂wilsonReplicaLaw su2GaugeCarrier β m := by
  let μ := wilsonEndpointLaw su2GaugeCarrier β m
  let _ : IsProbabilityMeasure μ := wilsonEndpointLaw_probability _ _ _
  have : BorelSpace (WilsonSlice SU2Group m) := inferInstance
  have : BorelSpace (Pair m) := inferInstance
  have : SecondCountableTopology (Pair m) := inferInstance
  have hc : Continuous (fun p : Field m × Field m ↦ f (endpoints m p.1, endpoints m p.2)) :=
    hf.comp (((endpoints_cont m).comp continuous_fst).prodMk
      ((endpoints_cont m).comp continuous_snd))
  change _ = ∫ z, f z ∂μ.prod μ
  rw [replicas, integral_prod _ (compact_int hc), integral_prod _ (compact_int hf)]
  have hg : Continuous (fun x ↦ ∫ y, f (x, y) ∂μ) :=
    continuous_integral_compact μ (fun x y ↦ f (x, y)) hf
  rw [← endpoints_integral m β hg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  exact endpoints_integral m β (f := fun y ↦ f (endpoints m U, y))
    (hf.comp (continuous_const.prodMk continuous_id))

/-- The observable is the normalized determinant of two Wilson transfer
amplitudes. Its squared transform lies in [0,1]. -/
def risk (x : ℝ) := 2 * x ^ 2 / (1 + x ^ 2)

theorem risk_cont : Continuous risk :=
  (continuous_const.mul (continuous_id'.pow 2)).div (continuous_const.add
    (continuous_id'.pow 2)) (fun x ↦ (by positivity : (0 : ℝ) < 1 + x ^ 2).ne')

theorem risk_bounds {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ risk x ∧ risk x ≤ 1 := by
  unfold risk
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [sq_abs x, abs_nonneg x]

def defect (m : ℕ) (β : ℝ) :=
  1 - Real.exp (-swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β (2 * (m + 1)))

theorem defect_eq (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    defect m β = ∫ z, risk (observable m β z.1 z.2) ∂replicas m β := by
  refine (normalized_replica_identity su2GaugeCarrier β m hβ).trans ?_
  exact (replica_integral m β (f := fun p ↦ risk (label m β p))
    (risk_cont.comp (label_cont m β))).symm

theorem defect_bounds (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ defect m β ∧ defect m β < 1 := by
  refine ⟨?_, sub_lt_self _ (Real.exp_pos _)⟩
  rw [defect_eq m hβ]
  exact integral_nonneg fun z ↦ (risk_bounds (observable_bound m β z.1 z.2).le).1

theorem cold_of_defect {m : ℕ} {β : ℝ} (h : defect m β ≤ 1 / 81) :
    swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β (2 * (m + 1)) < 1 / 80 := by
  let d := swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β (2 * (m + 1))
  change 1 - Real.exp (-d) ≤ 1 / 81 at h
  rw [Real.exp_neg, ← one_div] at h
  have h' : (80 : ℝ) / 81 ≤ 1 / Real.exp d := by linarith
  have he := (le_div_iff₀ (Real.exp_pos d)).mp h'
  apply Real.exp_lt_exp.mp
  change Real.exp d < _
  linarith [Real.add_one_lt_exp (show (1 : ℝ) / 80 ≠ 0 by norm_num)]

/-! ## Joint law of the fine and retained fields -/

open Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D (continuous_stapledLinkKer_pair)

abbrev Trial (m : ℕ) := Field (double m) × Field m
abbrev Sharpness (m : ℕ) := Bond m → ℝ

def kernel (m : ℕ) (c : Sharpness m) (p : Trial m) := weight (law p.1 c) p.2

theorem kernel_cont (m : ℕ) (c : Sharpness m) : Continuous (kernel m c) :=
  continuous_finsetProd _ fun i _ ↦
    (continuous_stapledLinkKer_pair (G := SU2Group) (shape (double m)) (shape m)
      chi_cont (c i) i).comp
        (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

theorem kernel_pos (m : ℕ) (c : Sharpness m) (p : Trial m) : 0 < kernel m c p :=
  (normal_law p.1 c).weight_pos p.2

def trial (m : ℕ) (β : ℝ) (c : Sharpness m) :=
  weighted ((wilson (double m) β).prod (productHaar (Bond m))) (kernel m c)

instance trial_probability (m : ℕ) (β : ℝ) (c : Sharpness m) :
    IsProbabilityMeasure (trial m β c) := by
  apply weighted_probability (kernel_cont m c) (kernel_pos m c)
  rw [integral_prod _ (compact_int (kernel_cont m c))]
  have h (U : Field (double m)) : ∫ V, kernel m c (U, V) ∂productHaar (Bond m) = 1 :=
    (normal_law U c).one
  simp_rw [h]
  simp

theorem trial_integral (m : ℕ) (β : ℝ) (c : Sharpness m) {F : Trial m → ℝ}
    (hf : Continuous F) :
    (∫ p, F p ∂trial m β c) =
      ∫ U, average U c (fun V ↦ F (U, V)) ∂wilson (double m) β := by
  have h : Continuous (fun p ↦ kernel m c p * F p) := (kernel_cont m c).mul hf
  rw [trial, weighted_integral (kernel_cont m c) (kernel_pos m c), integral_prod _ (compact_int h)]
  rfl

theorem trial_fine (m : ℕ) (β : ℝ) (c : Sharpness m) {F : Field (double m) → ℝ}
    (hf : Continuous F) :
    (∫ p, F p.1 ∂trial m β c) = ∫ U, F U ∂wilson (double m) β := by
  rw [trial_integral m β c (F := fun p ↦ F p.1) (hf.comp continuous_fst)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (normal_law U c).const (F U))

def joint (m : ℕ) (β : ℝ) (c d : Sharpness m) := (trial m β c).prod (trial m β d)

instance joint_probability (m : ℕ) (β : ℝ) (c d : Sharpness m) :
    IsProbabilityMeasure (joint m β c d) := by
  unfold joint
  infer_instance

abbrev Draw (m : ℕ) := Trial m × Trial m

local instance trial_borel (m : ℕ) : BorelSpace (Trial m) := by
  have : BorelSpace (Field m) := inferInstance
  have : BorelSpace (Field (double m)) := inferInstance
  unfold Trial
  infer_instance

local instance trial_countable (m : ℕ) : SecondCountableTopology (Trial m) := by
  unfold Trial
  infer_instance

def input (m : ℕ) (z : Draw m) : Field (double m) × Field (double m) := (z.1.1, z.2.1)
def output (m : ℕ) (z : Draw m) : Field m × Field m := (z.1.2, z.2.2)

theorem input_cont (m : ℕ) : Continuous (input m) :=
  (continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)

theorem output_cont (m : ℕ) : Continuous (output m) :=
  (continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)

theorem joint_fine (m : ℕ) (β : ℝ) (c d : Sharpness m)
    {F : Field (double m) × Field (double m) → ℝ} (hf : Continuous F) :
    (∫ z, F (input m z) ∂joint m β c d) = ∫ p, F p ∂replicas (double m) β := by
  have h : Continuous (fun z ↦ F (input m z)) := hf.comp (input_cont m)
  rw [joint, integral_prod _ (compact_int h), replicas, integral_prod _ (compact_int hf)]
  have hg : Continuous (fun x ↦ ∫ y, F (x, y) ∂wilson (double m) β) :=
    continuous_integral_compact _ (fun x y ↦ F (x, y)) hf
  rw [← trial_fine m β c hg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  exact trial_fine m β d (F := fun y ↦ F (p.1, y)) (hf.comp (continuous_const.prodMk continuous_id))

/-! ## Signed transport of the normalized square

The coarse predictor can be the determinant ratio at a different coupling.
Completing the square keeps both coefficients bounded on the full range of
the two ratios. In particular a small sum of direct and crossed weights does
not require a cutoff.
-/

def errorSquare (x y : ℝ) := 2 * (x - y) ^ 2 / (1 + x ^ 2)

def signedTest (x y : ℝ) := 2 * y * (2 * x - y) / (1 + x ^ 2)

theorem risk_identity (x y : ℝ) :
    risk x = errorSquare x y + signedTest x y := by
  rw [risk, errorSquare, signedTest, ← add_div]
  congr 1
  ring

theorem diagonal_test (x : ℝ) : signedTest x x = risk x := by
  rw [signedTest, risk, two_mul x, add_sub_cancel_right, sq]
  ring

theorem errorSquare_cont : Continuous (Function.uncurry errorSquare) := by
  unfold Function.uncurry errorSquare
  exact (continuous_const.mul ((continuous_fst.sub continuous_snd).pow 2)).div
    (continuous_const.add (continuous_fst.pow 2))
    (fun p ↦ (by positivity : (0 : ℝ) < 1 + p.1 ^ 2).ne')

theorem signedTest_cont : Continuous (Function.uncurry signedTest) := by
  unfold Function.uncurry signedTest
  exact ((continuous_const.mul continuous_snd).mul
    ((continuous_const.mul continuous_fst).sub continuous_snd)).div
    (continuous_const.add (continuous_fst.pow 2))
    (fun p ↦ (by positivity : (0 : ℝ) < 1 + p.1 ^ 2).ne')

theorem error_bounds (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    0 ≤ errorSquare x y ∧ errorSquare x y ≤ 4 := by
  have hy₂ : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
  rw [errorSquare, div_le_iff₀ (by positivity)]
  exact ⟨by positivity, by nlinarith [sq_nonneg (x + y)]⟩

theorem signed_bounds {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    -4 ≤ signedTest x y ∧ signedTest x y ≤ 1 := by
  have hr := risk_bounds hx
  have he := error_bounds x hy
  rw [risk_identity x y] at hr
  constructor <;> linarith

theorem error_comparison {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    (x - y) ^ 2 ≤ errorSquare x y ∧ errorSquare x y ≤ 2 * (x - y) ^ 2 := by
  have hx₂ : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  rw [errorSquare, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left hx₂ (sq_nonneg (x - y))
  constructor <;> nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (x - y))]

/-! ## One exact signed step between the periodic boxes -/

def before (m : ℕ) (β : ℝ) : Draw m → ℝ :=
  Function.uncurry (observable (double m) β) ∘ input m

def after (m : ℕ) (γ : ℝ) : Draw m → ℝ :=
  Function.uncurry (observable m γ) ∘ output m

def residualTest (m : ℕ) (β γ : ℝ) (z : Draw m) :=
  errorSquare (before m β z) (after m γ z)

def transportedTest (m : ℕ) (β γ : ℝ) (z : Draw m) :=
  signedTest (before m β z) (after m γ z)

theorem before_cont (m : ℕ) (β : ℝ) : Continuous (before m β) :=
  (observable_cont (double m) β).comp (input_cont m)

theorem after_cont (m : ℕ) (γ : ℝ) : Continuous (after m γ) :=
  (observable_cont m γ).comp (output_cont m)

theorem residualTest_cont (m : ℕ) (β γ : ℝ) : Continuous (residualTest m β γ) :=
  errorSquare_cont.comp ((before_cont m β).prodMk (after_cont m γ))

theorem transportedTest_cont (m : ℕ) (β γ : ℝ) : Continuous (transportedTest m β γ) :=
  signedTest_cont.comp ((before_cont m β).prodMk (after_cont m γ))

theorem residual_range_test (m : ℕ) (β γ : ℝ) (z : Draw m) :
    0 ≤ residualTest m β γ z ∧ residualTest m β γ z ≤ 4 :=
  error_bounds _ (observable_bound m γ _ _).le

theorem transported_range_test (m : ℕ) (β γ : ℝ) (z : Draw m) :
    -4 ≤ transportedTest m β γ z ∧ transportedTest m β γ z ≤ 1 :=
  signed_bounds (observable_bound (double m) β _ _).le (observable_bound m γ _ _).le

def loss (m : ℕ) (β γ : ℝ) (c d : Sharpness m) :=
  ∫ z, residualTest m β γ z ∂joint m β c d

def transport (m : ℕ) (β γ : ℝ) (c d : Sharpness m) :=
  (∫ z, transportedTest m β γ z ∂joint m β c d) -
    ∫ p, risk (observable m γ p.1 p.2) ∂replicas m γ

def meanSquare (m : ℕ) (β γ : ℝ) (c d : Sharpness m) :=
  ∫ z, (before m β z - after m γ z) ^ 2 ∂joint m β c d

theorem loss_comparison (m : ℕ) (β γ : ℝ) (c d : Sharpness m) :
    meanSquare m β γ c d ≤ loss m β γ c d ∧
      loss m β γ c d ≤ 2 * meanSquare m β γ c d := by
  have h (z : Draw m) := error_comparison
    (observable_bound (double m) β z.1.1 z.2.1).le (after m γ z)
  have hs : Continuous (fun z ↦ (before m β z - after m γ z) ^ 2) :=
    ((before_cont m β).sub (after_cont m γ)).pow 2
  unfold meanSquare loss
  rw [← integral_const_mul]
  exact ⟨integral_mono (compact_int hs) (compact_int (residualTest_cont m β γ))
    (fun z ↦ (h z).1), integral_mono (compact_int (residualTest_cont m β γ))
      (compact_int (continuous_const.mul hs)) (fun z ↦ (h z).2)⟩

theorem signed_step (m : ℕ) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (c d : Sharpness m) :
    defect (double m) β - defect m γ = loss m β γ c d + transport m β γ c d := by
  have h (z : Draw m) : risk (before m β z) =
      residualTest m β γ z + transportedTest m β γ z := risk_identity _ _
  have ht : defect (double m) β = ∫ z, risk (before m β z) ∂joint m β c d :=
    (defect_eq (double m) hβ).trans
      (joint_fine m β c d (F := fun p ↦ risk (observable (double m) β p.1 p.2))
        (risk_cont.comp (observable_cont (double m) β))).symm
  simp_rw [ht, h]
  rw [integral_add (compact_int (residualTest_cont m β γ))
    (compact_int (transportedTest_cont m β γ)), defect_eq m hγ, add_sub_assoc]
  rfl

theorem finite_cancellation (m : ℕ) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (c d c' d' : Sharpness m) :
    transport m β γ c' d' - transport m β γ c d =
      -(loss m β γ c' d' - loss m β γ c d) := by
  linarith only [signed_step m hβ hγ c d, signed_step m hβ hγ c' d']

/-! ## Cancellation separately at every bond of either replica -/

section Cancellation

variable {Nf Nc : Fin 4 → ℕ} [∀ j, NeZero (Nc j)] (U : Links (Link4D Nf))
    (c : Link4D Nc → ℝ)

theorem cancel_bond {F G : Links (Link4D Nc) → ℝ} (hf : Continuous F)
    {r : ℝ} (he : ∀ V, F V + G V = r) (i : Link4D Nc) :
    bondResponse U c G i = -bondResponse U c F i := by
  have e : G = fun V ↦ r - F V := funext fun V ↦ by linarith only [he V]
  let H := fun V : Links (Link4D Nc) ↦ angular U i (V i)
  have hH : Continuous H := (angle_cont U i).comp (continuous_apply i)
  change connected (law U c) G H = -connected (law U c) F H
  have h := normal_law U c
  rw [e, connected, connected]
  simp only [sub_mul]
  rw [h.sub (F := fun V ↦ r * H V) (G := fun V ↦ F V * H V)
    (continuous_const.mul hH) (hf.mul hH), h.sub continuous_const hf,
    h.const, avg_scale]
  ring

theorem bond_square (i : Link4D Nc) (x : ℝ) {Y : Links (Link4D Nc) → ℝ}
    (hy : Continuous Y) :
    bondResponse U c (fun V ↦ signedTest x (Y V)) i =
      -bondResponse U c (fun V ↦ errorSquare x (Y V)) i :=
  cancel_bond U c (errorSquare_cont.comp (continuous_const.prodMk hy))
    (r := risk x) (fun V ↦ (risk_identity x (Y V)).symm) i

end Cancellation

theorem first_cancellation (m : ℕ) (β γ : ℝ) (c : Sharpness m) (U : Field (double m))
    (p : Trial m) (i : Bond m) :
    bondResponse U c (fun V ↦ transportedTest m β γ ((U, V), p)) i =
      -bondResponse U c (fun V ↦ residualTest m β γ ((U, V), p)) i :=
  bond_square U c i (observable (double m) β U p.1) (Y := fun V ↦ observable m γ V p.2)
    ((observable_cont m γ).comp (continuous_id.prodMk continuous_const))

theorem second_cancellation (m : ℕ) (β γ : ℝ) (d : Sharpness m) (W : Field (double m))
    (p : Trial m) (i : Bond m) :
    bondResponse W d (fun V ↦ transportedTest m β γ (p, (W, V))) i =
      -bondResponse W d (fun V ↦ residualTest m β γ (p, (W, V))) i :=
  bond_square W d i (observable (double m) β p.1 W) (Y := observable m γ p.2)
    ((observable_cont m γ).comp (continuous_const.prodMk continuous_id))

/-! ## A square-root estimate for a nonnegative insertion

The variance law controls a simultaneous change of all the active links
in Euclidean norm. Working with the square root preserves the gain for an
insertion whose mean is already small.
-/

section Schwarz

variable {I : Type*} [Fintype I] {K : Kernels I} {F H : Links I → ℝ}

theorem Normal.add (h : Normal K) (hf : Continuous F) (hg : Continuous H) :
    avg K (fun V ↦ F V + H V) = avg K F + avg K H := by
  simp only [avg, mul_add]
  exact integral_add (compact_int (h.weight_cont.mul hf))
    (compact_int (h.weight_cont.mul hg))

theorem Normal.mean_nonneg (h : Normal K) (hp : ∀ V, 0 ≤ F V) : 0 ≤ avg K F :=
  integral_nonneg fun V ↦ mul_nonneg (h.weight_pos V).le (hp V)

theorem Normal.schwarz (h : Normal K) (hf : Continuous F) (hh : Continuous H) :
    avg K (fun V ↦ F V * H V) ^ 2 ≤
      avg K (fun V ↦ F V * F V) * avg K (fun V ↦ H V * H V) := by
  have hq (t : ℝ) :
      0 ≤ avg K (fun V ↦ H V * H V) * (t * t) +
        (-2 * avg K (fun V ↦ F V * H V)) * t + avg K (fun V ↦ F V * F V) := by
    have hp : 0 ≤ avg K (fun V ↦ (t * t) * (H V * H V) + (-2 * t) * (F V * H V) +
        F V * F V) :=
      h.mean_nonneg fun V ↦ by nlinarith only [sq_nonneg (t * H V - F V)]
    rw [h.add (F := fun V ↦ (t * t) * (H V * H V) + (-2 * t) * (F V * H V))
      (H := fun V ↦ F V * F V) ((continuous_const.mul (hh.mul hh)).add
        (continuous_const.mul (hf.mul hh))) (hf.mul hf),
      h.add (F := fun V ↦ (t * t) * (H V * H V)) (H := fun V ↦ (-2 * t) * (F V * H V))
        (continuous_const.mul (hh.mul hh)) (continuous_const.mul (hf.mul hh)),
      avg_scale, avg_scale] at hp
    linarith only [hp]
  have hv := discrim_le_zero hq
  unfold discrim at hv
  linarith only [hv]

theorem Normal.cov_bound (h : Normal K) (hf : Continuous F) (hh : Continuous H)
    (hb : ∀ V, 0 ≤ F V ∧ F V ≤ 4) :
    connected K F H ^ 2 ≤ 4 * avg K F * connected K H H := by
  let R := fun V ↦ H V - avg K H
  have hr : Continuous R := hh.sub continuous_const
  have e : avg K (fun V ↦ F V * R V) = connected K F H := by
    simp only [R, mul_sub, connected]
    rw [h.sub (F := fun V ↦ F V * H V) (G := fun V ↦ F V * avg K H)
      (hf.mul hh) (hf.mul continuous_const)]
    simp only [avg, ← mul_assoc, integral_mul_const]
  have ev : avg K (fun V ↦ R V * R V) = connected K H H := by
    have et : avg K R = 0 := by
      unfold R
      rw [h.sub hh continuous_const, h.const, sub_self]
    have ez : avg K (fun V ↦ H V * R V) = connected K H H := by
      simp only [R, mul_sub, connected]
      rw [h.sub (F := fun V ↦ H V * H V) (G := fun V ↦ H V * avg K H)
        (hh.mul hh) (hh.mul continuous_const)]
      simp only [avg, ← mul_assoc, integral_mul_const]
    have ew (V : Links I) : R V * R V = H V * R V - avg K H * R V :=
      sub_mul (H V) (avg K H) (R V)
    simp_rw [ew]
    rw [h.sub (F := fun V ↦ H V * R V) (G := fun V ↦ avg K H * R V)
      (hh.mul hr) (continuous_const.mul hr), ez, avg_scale, et, mul_zero, sub_zero]
  have hf₂ : avg K (fun V ↦ F V * F V) ≤ 4 * avg K F := by
    rw [← avg_scale]
    exact h.mono (hf.mul hf) (continuous_const.mul hf)
      (fun V ↦ mul_le_mul_of_nonneg_right (hb V).2 (hb V).1)
  rw [← e, ← ev]
  exact (h.schwarz hf hr).trans (mul_le_mul_of_nonneg_right hf₂
    (h.mean_nonneg fun V ↦ mul_self_nonneg _))

end Schwarz

open scoped Topology

theorem sqrt_control {f g : ℝ → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hd : ∀ t, HasDerivAt f (g t) t) (hp : ∀ t, 0 ≤ f t)
    (hb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t ^ 2 ≤ 4 * f t * v) :
    |Real.sqrt (f 1) - Real.sqrt (f 0)| ≤ Real.sqrt v := by
  let e := fun ε : ℝ ↦ |Real.sqrt (f 1 + ε) - Real.sqrt (f 0 + ε)|
  have hc : Continuous e :=
    ((continuous_const.add continuous_id').sqrt.sub
      (continuous_const.add continuous_id').sqrt).abs
  have h₀ : e 0 = |Real.sqrt (f 1) - Real.sqrt (f 0)| := by simp [e]
  rw [← h₀]
  refine le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  let F := fun t ↦ Real.sqrt (f t + ε)
  let G := fun t ↦ g t / (2 * Real.sqrt (f t + ε))
  have hd' (t : ℝ) : HasDerivAt F (G t) t :=
    ((hd t).add_const ε).sqrt (add_pos_of_nonneg_of_pos (hp t) he).ne'
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun x _ ↦ (hd' x).continuousAt.continuousWithinAt) (fun x _ ↦ hd' x)
  have hpos := add_pos_of_nonneg_of_pos (hp t) he
  change |F 1 - F 0| ≤ _
  rw [show F 1 - F 0 = G t by simpa using hs.symm]
  apply Real.abs_le_sqrt
  unfold G
  rw [div_pow, div_le_iff₀ (by positivity), mul_pow, Real.sq_sqrt hpos.le]
  nlinarith only [hb t ht, mul_nonneg hv he.le]

section Shift

variable {Nf Nc : Fin 4 → ℕ} [∀ j, NeZero (Nc j)] (U : Links (Link4D Nf))
    (q : Link4D Nc → ℝ) {F : Links (Link4D Nc) → ℝ}

theorem angular_variance (a t : ℝ) {b : ℝ} (hb : 0 < b) (hc : ∀ i, b ≤ a - t * q i) :
    connected (law U (direction a q t)) (energy U q) (energy U q) ≤
      9 / (4 * b ^ 2) * ∑ i, q i ^ 2 := by
  have h := WilsonAngularVariance4D.variance_bound U a q t hb hc
  unfold expVar expCov WilsonAngularVariance4D.tilt at h
  simp_rw [mean_eq] at h
  exact h

theorem sqrt_shift (hf : Continuous F) (hd : ∀ V, 0 ≤ F V ∧ F V ≤ 4)
    {a b : ℝ} (hb : 0 < b) (ha : b ≤ a) (hq : ∀ i, b ≤ a - q i) :
    |Real.sqrt (average U (fun i ↦ a - q i) F) - Real.sqrt (average U (fun _ ↦ a) F)| ≤
      Real.sqrt (9 / (4 * b ^ 2) * ∑ i, q i ^ 2) := by
  have h₁ : direction a q 1 = fun i ↦ a - q i := by funext i; simp [direction]
  have h₀ : direction a q 0 = fun _ ↦ a := by funext i; simp [direction]
  have he : Continuous (energy U q) :=
    continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((angle_cont U i).comp (continuous_apply i))
  have hp (t : ℝ) : 0 ≤ average U (direction a q t) F :=
    (normal_law U _).mean_nonneg fun V ↦ (hd V).1
  rw [← h₁, ← h₀]
  refine sqrt_control (g := fun t ↦ response U (direction a q t) q F)
    (by positivity) (fun t ↦ sharpness_derivative U q a t hf) hp ?_
  intro t ht
  have hc (i : Link4D Nc) : b ≤ a - t * q i := by
    nlinarith [ht.1, ht.2, mul_le_mul_of_nonneg_left (hq i) ht.1.le]
  exact ((normal_law U (direction a q t)).cov_bound hf he hd).trans
    (mul_le_mul_of_nonneg_left (angular_variance U q a t hb hc)
      (mul_nonneg (by norm_num) (hp t)))

theorem sqrt_shift_local (s : Finset (Link4D Nc)) (hf : Continuous F)
    (hs : DependsOn (· ∈ s) F) (hd : ∀ V, 0 ≤ F V ∧ F V ≤ 4)
    {a b : ℝ} (hb : 0 < b) (ha : b ≤ a) (hq : ∀ i ∈ s, b ≤ a - q i) :
    |Real.sqrt (average U (fun i ↦ a - q i) F) - Real.sqrt (average U (fun _ ↦ a) F)| ≤
      Real.sqrt (9 / (4 * b ^ 2) * ∑ i ∈ s, q i ^ 2) := by
  have h₁ (i : Link4D Nc) : b ≤ a - restrictTo s q i := by
    unfold restrictTo
    split
    · exact hq i (by assumption)
    · simpa using ha
  have h₂ : average U (fun i ↦ a - restrictTo s q i) F = average U (fun i ↦ a - q i) F :=
    support_average U s hf hs (fun i hi ↦ by simp [restrictTo, hi])
  have h₃ : ∑ i, restrictTo s q i ^ 2 = ∑ i ∈ s, q i ^ 2 := by
    rw [← Finset.sum_subset (subset_univ s) (f := fun i ↦ restrictTo s q i ^ 2)
      (fun i _ hi ↦ by simp [restrictTo, hi])]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [restrictTo, ite_eq_left hi]
  rw [← h₂, ← h₃]
  exact sqrt_shift U _ hf hd hb ha h₁

end Shift

/-! ## Passing the square-root estimate through the Wilson integral -/

section Mixtures

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X)
    [IsProbabilityMeasure μ] {f g : X → ℝ}

theorem mean_sqrt_le (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) :
    (∫ x, Real.sqrt (f x) ∂μ) ≤ Real.sqrt (∫ x, f x ∂μ) := by
  let c := ∫ x, Real.sqrt (f x) ∂μ
  have h (x : X) : 2 * c * Real.sqrt (f x) - c ^ 2 ≤ f x := by
    nlinarith [sq_nonneg (Real.sqrt (f x) - c), Real.sq_sqrt (hp x)]
  have he := integral_mono (μ := μ)
    (((compact_int hf.sqrt).const_mul (2 * c)).sub (integrable_const (c ^ 2))) (compact_int hf) h
  simp only [Pi.sub_apply] at he
  rw [integral_sub ((compact_int hf.sqrt).const_mul (2 * c)) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at he
  apply Real.le_sqrt_of_sq_le
  change c ^ 2 ≤ _
  change 2 * c * c - c ^ 2 ≤ _ at he
  linarith only [he]

theorem sqrt_mixture_le (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x, 0 ≤ f x) (hq : ∀ x, 0 ≤ g x) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, Real.sqrt (f x) ≤ Real.sqrt (g x) + r) :
    Real.sqrt (∫ x, f x ∂μ) ≤ Real.sqrt (∫ x, g x ∂μ) + r := by
  have hl (x : X) : f x ≤ g x + 2 * r * Real.sqrt (g x) + r ^ 2 := by
    have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h x) 2
    rw [Real.sq_sqrt (hp x), add_sq, Real.sq_sqrt (hq x)] at ht
    linarith only [ht]
  have h₁ : Integrable g μ := compact_int hg
  have h₂ : Integrable (fun x ↦ 2 * r * Real.sqrt (g x)) μ :=
    (compact_int hg.sqrt).const_mul _
  have he := integral_mono (compact_int hf) ((h₁.add h₂).add (integrable_const _)) hl
  simp only [Pi.add_apply] at he
  rw [integral_add (f := fun x ↦ g x + 2 * r * Real.sqrt (g x)) (h₁.add h₂) (integrable_const _),
    integral_add h₁ h₂, integral_const_mul, integral_const, probReal_univ, one_smul] at he
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (integral_nonneg hq)]
  linarith only [he, mul_le_mul_of_nonneg_left (mean_sqrt_le μ hg hq)
    (by positivity : 0 ≤ 2 * r)]

theorem sqrt_mixture (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x, 0 ≤ f x) (hq : ∀ x, 0 ≤ g x) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, |Real.sqrt (f x) - Real.sqrt (g x)| ≤ r) :
    |Real.sqrt (∫ x, f x ∂μ) - Real.sqrt (∫ x, g x ∂μ)| ≤ r := by
  have h₁ := sqrt_mixture_le μ hf hg hp hq hr fun x ↦ by linarith only [(abs_le.mp (h x)).2]
  have h₂ := sqrt_mixture_le μ hg hf hq hp hr fun x ↦ by linarith only [(abs_le.mp (h x)).1]
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

end Mixtures

def cutCost (m : ℕ) (b : ℝ) (q : Sharpness m) :=
  Real.sqrt (9 / (4 * b ^ 2) * ∑ i ∈ cut m, q i ^ 2)

theorem conditional_cont (m : ℕ) (c : Sharpness m) {F : Trial m → ℝ} (hf : Continuous F) :
    Continuous (fun U ↦ average U c (fun V ↦ F (U, V))) :=
  continuous_integral_compact (productHaar (Bond m))
    (fun U V ↦ kernel m c (U, V) * F (U, V)) ((kernel_cont m c).mul hf)

theorem trial_shift (m : ℕ) (β : ℝ) (q : Sharpness m) {F : Trial m → ℝ}
    (hf : Continuous F) (hd : ∀ p, 0 ≤ F p ∧ F p ≤ 4)
    (hs : ∀ U, DependsOn (· ∈ cut m) (fun V ↦ F (U, V)))
    {a b : ℝ} (hb : 0 < b) (ha : b ≤ a) (hq : ∀ i ∈ cut m, b ≤ a - q i) :
    |Real.sqrt (∫ p, F p ∂trial m β (fun i ↦ a - q i)) -
      Real.sqrt (∫ p, F p ∂trial m β (fun _ ↦ a))| ≤ cutCost m b q := by
  have hp (c : Sharpness m) (U : Field (double m)) :
      0 ≤ average U c (fun V ↦ F (U, V)) :=
    (normal_law U c).mean_nonneg fun V ↦ (hd (U, V)).1
  rw [trial_integral m β _ hf, trial_integral m β _ hf]
  refine sqrt_mixture _ (conditional_cont m _ hf) (conditional_cont m _ hf)
    (hp _) (hp _) (Real.sqrt_nonneg _) fun U ↦ ?_
  exact sqrt_shift_local U q (cut m) (F := fun V ↦ F (U, V))
    (hf.comp (continuous_const.prodMk continuous_id)) (hs U) (fun V ↦ hd (U, V)) hb ha hq

theorem joint_shift (m : ℕ) (β : ℝ) (c q : Sharpness m) {F : Draw m → ℝ}
    (hf : Continuous F) (hd : ∀ z, 0 ≤ F z ∧ F z ≤ 4)
    (hs : ∀ p U, DependsOn (· ∈ cut m) (fun V ↦ F (p, (U, V))))
    {a b : ℝ} (hb : 0 < b) (ha : b ≤ a) (hq : ∀ i ∈ cut m, b ≤ a - q i) :
    |Real.sqrt (∫ z, F z ∂joint m β c (fun i ↦ a - q i)) -
      Real.sqrt (∫ z, F z ∂joint m β c (fun _ ↦ a))| ≤ cutCost m b q := by
  have hc (d : Sharpness m) : Continuous (fun p ↦ ∫ w, F (p, w) ∂trial m β d) :=
    continuous_integral_compact _ (fun p w ↦ F (p, w)) hf
  have hp (d : Sharpness m) (p : Trial m) : 0 ≤ ∫ w, F (p, w) ∂trial m β d :=
    integral_nonneg fun w ↦ (hd (p, w)).1
  unfold joint
  rw [integral_prod _ (compact_int hf), integral_prod _ (compact_int hf)]
  refine sqrt_mixture _ (hc _) (hc _) (hp _) (hp _) (Real.sqrt_nonneg _) fun p ↦ ?_
  exact trial_shift m β q (F := fun w ↦ F (p, w)) (hf.comp (continuous_const.prodMk continuous_id))
    (fun w ↦ hd (p, w)) (hs p) hb ha hq

theorem joint_swap (m : ℕ) (β : ℝ) (c d : Sharpness m) {F : Draw m → ℝ}
    (hf : Continuous F) :
    (∫ z, F z ∂joint m β c d) = ∫ z, F z.swap ∂joint m β d c := by
  have h : Continuous (fun z : Draw m ↦ F z.swap) := hf.comp continuous_swap
  unfold joint
  rw [integral_prod_symm _ (compact_int hf), integral_prod _ (compact_int h)]
  rfl

theorem loss_shift_right (m : ℕ) (β γ : ℝ) (c q : Sharpness m)
    {a b : ℝ} (hb : 0 < b) (ha : b ≤ a) (hq : ∀ i ∈ cut m, b ≤ a - q i) :
    |Real.sqrt (loss m β γ c (fun i ↦ a - q i)) -
      Real.sqrt (loss m β γ c (fun _ ↦ a))| ≤ cutCost m b q := by
  refine joint_shift m β c q (residualTest_cont m β γ)
    (residual_range_test m β γ) ?_ hb ha hq
  intro p U V W he
  exact congrArg (errorSquare (observable (double m) β p.1 U))
    (observable_right m γ p.2 V W he)

theorem loss_shift_left (m : ℕ) (β γ : ℝ) (d q : Sharpness m)
    {a b : ℝ} (hb : 0 < b) (ha : b ≤ a) (hq : ∀ i ∈ cut m, b ≤ a - q i) :
    |Real.sqrt (loss m β γ (fun i ↦ a - q i) d) -
      Real.sqrt (loss m β γ (fun _ ↦ a) d)| ≤ cutCost m b q := by
  have hc : Continuous (fun z : Draw m ↦ residualTest m β γ z.swap) :=
    (residualTest_cont m β γ).comp continuous_swap
  unfold loss
  rw [joint_swap m β _ _ (residualTest_cont m β γ),
    joint_swap m β _ _ (residualTest_cont m β γ)]
  refine joint_shift m β d q hc (fun z ↦ residual_range_test m β γ z.swap) ?_ hb ha hq
  intro p U V W he
  exact congrArg (errorSquare (observable (double m) β U p.1))
    (observable_left m γ p.2 V W he)

theorem loss_shift (m : ℕ) (β γ : ℝ) (q r : Sharpness m)
    {a b : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (hq : ∀ i ∈ cut m, b ≤ a - q i) (hr : ∀ i ∈ cut m, b ≤ a - r i) :
    |Real.sqrt (loss m β γ (fun i ↦ a - q i) (fun i ↦ a - r i)) -
      Real.sqrt (loss m β γ (fun _ ↦ a) (fun _ ↦ a))| ≤ cutCost m b q + cutCost m b r :=
  (abs_sub_le _ _ _).trans
    (add_le_add (loss_shift_left m β γ (fun i ↦ a - r i) q hb ha hq)
      (loss_shift_right m β γ (fun _ ↦ a) r hb ha hr))

/-! ## The signed change in the Wilson log moment generating functions

Freeze the coarse coupling and change only the fine coupling. The coarse
reference then disappears from the difference of the transports.
-/

open Aperanton.SecondStatementInTheTheoryOwnMean4D
  (cgfMismatch swapDefect4D_add_sub_eq_cgfMismatch)

def increment (m : ℕ) (β t γ : ℝ) (c d c' d' : Sharpness m) :=
  (loss m (β + t) γ c' d' - loss m β γ c d) +
    (transport m (β + t) γ c' d' - transport m β γ c d)

theorem increment_eq (m : ℕ) {β t γ : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (c d c' d' : Sharpness m) :
    increment m β t γ c d c' d' = defect (double m) (β + t) - defect (double m) β := by
  unfold increment
  linarith only [signed_step m hβ hγ c d, signed_step m (add_nonneg hβ ht) hγ c' d']

theorem side_double (m : ℕ) : 2 * (double m + 1) = 2 * (2 * (m + 1)) := by
  unfold double
  omega

def gain (m : ℕ) (β t : ℝ) :=
  cgfMismatch su2GaugeCarrier.wilsonPlaq β t (2 * (2 * (m + 1)))

theorem increment_gain (m : ℕ) {β t γ : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (c d c' d' : Sharpness m) :
    increment m β t γ c d c' d' =
      (1 - defect (double m) β) * (1 - Real.exp (-gain m β t)) := by
  have hc : Continuous su2GaugeCarrier.wilsonPlaq := chi_cont
  rw [increment_eq m hβ ht hγ, gain, ← swapDefect4D_add_sub_eq_cgfMismatch hc hβ ht]
  unfold defect
  rw [side_double, sub_sub_cancel, mul_sub, mul_one, ← Real.exp_add]
  ring_nf

theorem gain_le_iff (m : ℕ) {β t γ : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (c d c' d' : Sharpness m) (r : ℝ) :
    gain m β t ≤ r ↔
      increment m β t γ c d c' d' ≤
        (1 - defect (double m) β) * (1 - Real.exp (-r)) := by
  have h := sub_pos.mpr (defect_bounds (double m) hβ).2
  rw [increment_gain m hβ ht hγ, mul_le_mul_iff_right₀ h, sub_le_sub_iff_left,
    Real.exp_le_exp, neg_le_neg_iff]

theorem gain_below_budget (m : ℕ) {β t γ : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    {c d c' d' : Sharpness m} (ha : defect (double m) β ≤ 1 / 152)
    (h : increment m β t γ c d c' d' ≤ 1 / 152) :
    gain m β t ≤ 1 / 150 := by
  apply (gain_le_iff m hβ ht hγ c d c' d' _).mpr
  have he : Real.exp (-(1 / 150)) ≤ 150 / 151 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp ((1 : ℝ) / 150)]
  refine h.trans ?_
  have h₁ : (151 : ℝ) / 152 ≤ 1 - defect (double m) β := by linarith only [ha]
  have h₂ : (1 : ℝ) / 151 ≤ 1 - Real.exp (-(1 / 150)) := by linarith only [he]
  exact le_trans (by norm_num : (1 : ℝ) / 152 ≤ 151 / 152 * (1 / 151))
    (mul_le_mul h₁ h₂ (by norm_num) (by linarith only [ha]))

theorem loss_nonneg (m : ℕ) (β γ : ℝ) (c d : Sharpness m) : 0 ≤ loss m β γ c d :=
  integral_nonneg fun z ↦ (residual_range_test m β γ z).1

theorem loss_bound (m : ℕ) (β γ : ℝ) (c d : Sharpness m) : loss m β γ c d ≤ 4 := by
  have le : loss m β γ c d ≤ ∫ _z, (4 : ℝ) ∂joint m β c d :=
    integral_mono (compact_int (residualTest_cont m β γ)) (integrable_const _)
      (fun z ↦ (residual_range_test m β γ z).2)
  simpa using le

theorem transport_bounds (m : ℕ) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (c d : Sharpness m) :
    -5 ≤ transport m β γ c d ∧ transport m β γ c d ≤ 1 := by
  have he := signed_step m hβ hγ c d
  constructor <;> linarith only [he, (defect_bounds (double m) hβ).1,
    (defect_bounds (double m) hβ).2, (defect_bounds m hγ).1, (defect_bounds m hγ).2,
    loss_bound m β γ c d, loss_nonneg m β γ c d]

/-- Use a uniform sharpness for the loss estimate, and the two perturbed
sharpnesses for the signed observable. The change can affect the whole
lattice. Only the two cuts enter the price of changing either kernel. -/
theorem gain_of_cut_bound (m : ℕ) {β t γ : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (c d q r : Sharpness m) {a b : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (hq : ∀ i ∈ cut m, b ≤ a - q i) (hr : ∀ i ∈ cut m, b ≤ a - r i)
    (h0 : defect (double m) β ≤ 1 / 152)
    (h : (Real.sqrt (loss m (β + t) γ (fun _ ↦ a) (fun _ ↦ a)) +
          (cutCost m b q + cutCost m b r)) ^ 2 - loss m β γ c d +
        (transport m (β + t) γ (fun i ↦ a - q i) (fun i ↦ a - r i) -
          transport m β γ c d) ≤ 1 / 152) :
    gain m β t ≤ 1 / 150 := by
  apply gain_below_budget m hβ ht hγ (c := c) (d := d)
    (c' := fun i ↦ a - q i) (d' := fun i ↦ a - r i) h0
  have hl := (abs_le.mp (loss_shift m (β + t) γ q r hb ha hq hr)).2
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sub_le_iff_le_add'.mp hl) 2
  rw [Real.sq_sqrt (loss_nonneg _ _ _ _ _)] at hs
  unfold increment
  linarith only [hs, h]

/-! ## The cold threshold at the next side -/

open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D
  (wilson_double_cap cold_next_of_cgf)

theorem doubled_defect (m : ℕ) {β : ℝ}
    (hc : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β (2 * (m + 1)) ≤ 1 / 80) :
    defect (double m) β ≤ 1 / 152 := by
  rw [defect, side_double]
  have he := Real.add_one_le_exp
    (-swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β (2 * (2 * (m + 1))))
  linarith only [he, wilson_double_cap su2GaugeCarrier hc]

theorem cold_step (m : ℕ) {β t γ : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (hc : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β (2 * (m + 1)) ≤ 1 / 80)
    {c d c' d' : Sharpness m} (h : increment m β t γ c d c' d' ≤ 1 / 152) :
    gain m β t ≤ 1 / 150 ∧
      swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (β + t) (2 * (double m + 1)) <
        1 / 80 := by
  have hg := gain_below_budget m hβ ht hγ (doubled_defect m hc) h
  rw [side_double]
  exact ⟨hg, cold_next_of_cgf su2GaugeCarrier hβ ht hc hg⟩

/-- The side and coupling can vary along any finite or infinite list of
steps. The signed budget is per step, so its sum need not be small. -/
theorem cold_iteration (s : ℕ → ℕ) (y : ℕ → ℝ) (n : ℕ)
    (hs : ∀ k < n, s (k + 1) = double (s k)) (hy : 0 ≤ y 0)
    (ht : ∀ k < n, y k ≤ y (k + 1))
    (h0 : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (y 0) (2 * (s 0 + 1)) ≤ 1 / 80)
    (h : ∀ k < n, swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
        (y k) (2 * (s k + 1)) ≤ 1 / 80 →
      ∃ γ : ℝ, 0 ≤ γ ∧ ∃ c d c' d' : Sharpness (s k),
        increment (s k) (y k) (y (k + 1) - y k) γ c d c' d' ≤ 1 / 152) :
    (∀ k ≤ n, swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (y k) (2 * (s k + 1)) ≤
      1 / 80) ∧ ∀ k < n, gain (s k) (y k) (y (k + 1) - y k) ≤ 1 / 150 := by
  have hn (k : ℕ) (hk : k ≤ n) : 0 ≤ y k := by
    induction k with
    | zero => exact hy
    | succ k ih => exact (ih (by omega)).trans (ht k hk)
  have e (k : ℕ) (hk : k < n) (hc : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
      (y k) (2 * (s k + 1)) ≤ 1 / 80) :
      gain (s k) (y k) (y (k + 1) - y k) ≤ 1 / 150 ∧
        swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (y (k + 1)) (2 * (s (k + 1) + 1)) <
          1 / 80 := by
    obtain ⟨γ, hγ, c, d, c', d', hi⟩ := h k hk hc
    simpa only [add_sub_cancel, hs k hk] using
      cold_step (s k) (hn k hk.le) (sub_nonneg.mpr (ht k hk)) hγ hc hi
  have hall (k : ℕ) (hk : k ≤ n) : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
      (y k) (2 * (s k + 1)) ≤ 1 / 80 := by
    induction k with
    | zero => exact h0
    | succ k ih => exact (e k hk (ih (by omega))).2.le
  exact ⟨hall, fun k hk ↦ (e k hk (hall k hk.le)).1⟩

end
end Aperanton.LocalAngularCancellationForWilsonInsertions4D
