import Aperanton.AlternatingRetainedTimesOnAFullWilsonLine4D

/-!
# Conditional covariance across a stretch of one Wilson line

The two tests can read the entire exterior. One reads only the late
part of the chosen line and the other only its early part. Integrating
out the gap and crossing the early spins controls their conditional
covariance, with no volume factor. The error can have any prescribed
exponential rate on the two-loop intervals.
-/

noncomputable section

open MeasureTheory Finset
open Filter (atTop)
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D
  (Route CutBound patch patch_empty norm_pos front front_sub)
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D renaming norm → marginal
open Aperanton.PersistenceUnderConditionalWilsonResamplingSchedules4D
  (Ignores pairing pairing_comm renew renewed renew_test square_cost)
open Aperanton.ConditionalWilsonResamplingAcrossTwoSeparatedSetsOfTimes4D
  (joint joint_cut joint_eq)
open Aperanton.StraightSpatialBondAsAStapledWilsonLine4D
open Aperanton.IntegrationOfTheStapledWilsonLineBetweenRetainedTimes4D
  (density density_cont density_equal gap gap_cut)
open Aperanton.AlternatingRetainedTimesOnAFullWilsonLine4D
  (Uniform multiply_cut gap_bound split_spin)
open Aperanton.LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D
  (interval_bound spacing spacing_pos)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)

namespace Aperanton.DistantTestsOfAConditionallyResampledWilsonLine4D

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

def Bounded (f : Y) := ∀ a, |f a| ≤ 1

section Pair

variable {w : History S N → ℝ} (hw : Continuous w) (hp : ∀ a, 0 < w a)
    (r : Route S) {s u v : Finset ℕ}

theorem renew_symm (s : Finset ℕ) (f g : Y) :
    pairing w f (renew hw hp r s g) = pairing w g (renew hw hp r s f) := by
  rw [pairing_comm, ← renew_test hw hp r s f _ (renewed hw hp r s g), pairing_comm,
    renew_test hw hp r s g _ (renewed hw hp r s f), pairing_comm]

theorem renew_bounded (s : Finset ℕ) {f : Y} (h : Bounded f) :
    Bounded (renew hw hp r s f) := by
  intro a
  have hn := norm_pos r s hw hp a
  change |marginal r s (fun b ↦ w b * f b) a / marginal r s w a| ≤ 1
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, one_mul]
  refine abs_integral_le_integral_abs.trans ?_
  have hb : Continuous (patch r s a) :=
    Aperanton.ConditionalWilsonResamplingAcrossTwoSeparatedSetsOfTimes4D.patch_at r _ _
  apply integral_mono (cInt (((hw.mul f.continuous).comp hb).abs)) (cInt (hw.comp hb))
  intro b
  dsimp only [Function.comp_apply, Pi.mul_apply]
  rw [abs_mul, abs_of_pos (hp _)]
  exact mul_le_of_le_one_right (hp _).le (h _)

include hw hp in
theorem cost_bound {f g : Y} (hf : Bounded f) (hg : Bounded g) :
    cost πN w f g ≤ 4 * weight πN w := by
  unfold cost weight
  rw [← integral_const_mul]
  apply integral_mono (cInt (hw.mul ((f.continuous.sub g.continuous).pow 2)))
    (cInt (continuous_const.mul hw))
  intro x
  have he := (abs_sub _ _).trans (add_le_add (hf x) (hg x))
  exact (mul_le_mul_of_nonneg_left (show (f x - g x) ^ 2 ≤ 4 by
    nlinarith [(abs_le.mp he).1, (abs_le.mp he).2]) (hp x).le).trans_eq (mul_comm _ _)

include hw hp in
theorem gap_lower {ε : ℝ} (hε : 0 ≤ ε) (hu : u ⊆ s) (hv : v ⊆ s)
    (h : CutBound r s (marginal r u w) v (1 + ε)) {f g : Y} (hf : Bounded f) (hg : Bounded g)
    (hf' : Ignores r u f) (hg' : Ignores r u g)
    (hf'' : Ignores r v f) (hg'' : Ignores r (s \ v) g) :
    pairing w f g - pairing w f (renew hw hp r s g) ≤ 2 * ε * weight πN w := by
  have he := joint_cut r hw hp hu hv h f g hf' hg' hf'' hg''
  rw [joint_eq r hw hp] at he
  have h₁ := mul_le_mul_of_nonneg_left (cost_bound hw hp hf hg) hε
  linarith only [he, h₁, square_cost hw f g]

include hw hp in
theorem gap_pair {ε : ℝ} (hε : 0 ≤ ε) (hu : u ⊆ s) (hv : v ⊆ s)
    (h : CutBound r s (marginal r u w) v (1 + ε)) {f g : Y} (hf : Bounded f) (hg : Bounded g)
    (hf' : Ignores r u f) (hg' : Ignores r u g)
    (hf'' : Ignores r v f) (hg'' : Ignores r (s \ v) g) :
    |pairing w f g - pairing w f (renew hw hp r s g)| ≤ 2 * ε * weight πN w := by
  refine abs_le.mpr ⟨?_, gap_lower hw hp r hε hu hv h hf hg hf' hg' hf'' hg''⟩
  have hn : Bounded (-f) := fun a ↦ by simpa using hf a
  have hs {b : Finset ℕ} (hh : Ignores r b f) : Ignores r b (-f) :=
    fun a c ↦ congrArg Neg.neg (hh a c)
  have hm := gap_lower hw hp r hε hu hv h hn hg (hs hf') hg' (hs hf'') hg''
  have hi (q : Y) : pairing w (-f) q = -pairing w f q := by
    simp only [pairing, ContinuousMap.neg_apply, neg_mul, mul_neg, integral_neg]
  rw [hi, hi] at hm
  linarith only [hm]

end Pair

section Wilson

variable (e : Link3D S) (t : ℝ) (H : Environment) {l d n : ℕ}

theorem marginal_empty {f : Ω → ℝ} (a : Ω) :
    marginal (straight e) ∅ f a = f a := by
  simp [marginal,patch_empty,probReal_univ]

theorem gap_marginal (hl : l + d ≤ N) (a : Ω) :
    marginal (straight e) (Ioo l (l + d)) (density t H e 0 N) a =
      density t H e 0 l a * (gap t H e l d a *
        density t H e (l + d) (N - (l + d)) a) := by
  have hx : Ioo l (l + d) ⊆ Ioo (0 + l) (0 + l + (N - l)) := by
    intro i hi
    have := mem_Ioo.mp hi
    exact mem_Ioo.mpr (by omega)
  have he := gap_cut t H e (l := 0) (n := l) (m := N - l) (by omega : 0 + l + (N - l) ≤ N)
    (empty_subset _) hx a
  have hu := gap_cut t H e (l := l) (n := d) (m := N - (l + d))
    (by omega : l + d + (N - (l + d)) ≤ N) Subset.rfl (empty_subset _) a
  simp only [union_empty, marginal_empty, show d + (N - (l + d)) = N - l by omega] at hu
  simpa only [zero_add, empty_union, Nat.add_sub_of_le (show l ≤ N by omega),
    marginal_empty, hu, gap] using he

omit [∀ i, NeZero (S i)] in
theorem side_cut {s v : Finset ℕ} (hv : v ⊆ s) (hl : l + d ≤ N)
    (hh : (∀ i, l ≤ i → i ≤ l + d → i ∉ v) ∨
      (∀ i, l ≤ i → i ≤ l + d → i ∈ s → i ∈ v)) :
    CutBound (straight e) s (density (N := N) t H e l d) v 1 := by
  intro a b
  rw [one_mul]
  rcases hh with h|h
  · refine le_of_eq (congrArg₂ (· * ·) (density_equal t H e ?_) (density_equal t H e ?_))
    · intro i hi hj
      rw [(split_spin e hv a b (hj.trans hl)).1, ite_eq_right (h i hi hj)]
    · intro i hi hj
      rw [(split_spin e hv a b (hj.trans hl)).2, ite_eq_right (h i hi hj)]
  · rw [mul_comm]
    refine le_of_eq (congrArg₂ (· * ·) (density_equal t H e ?_) (density_equal t H e ?_))
    · intro i hi hj
      have hn : i ∉ s \ v := fun ha ↦ (mem_sdiff.mp ha).2 (h i hi hj (mem_sdiff.mp ha).1)
      rw [spin_patch _ _ _ _ (hj.trans hl), ite_eq_right hn]
    · intro i hi hj
      rw [spin_patch _ _ _ _ (hj.trans hl), spin_patch _ _ _ _ (hj.trans hl)]
      simp only [show i ∈ v ↔ i ∈ s from ⟨fun h ↦ hv h, h i hi hj⟩]

local notation "I" => Ioo 0 N

theorem crossing_gap {a : ℝ} (ha : 1 ≤ a) (h : Uniform t a n)
    (hd : d = 4 * (n + 1)) (hl : l + d ≤ N) :
    CutBound (straight e) I
      (marginal (straight e) (Ioo l (l + d)) (density (N := N) t H e 0 N))
      (front I (l + 1)) a := by
  have hv := front_sub I (l + 1)
  have hp := side_cut e t H hv (show 0 + l ≤ N by omega)
    (Or.inr fun i _ hi h' ↦ mem_inter.mpr ⟨h',mem_range.mpr (by omega)⟩)
  have hq := side_cut e t H hv (show l + d + (N - (l + d)) ≤ N by omega)
    (Or.inl fun i hi _ hm ↦ by have := mem_range.mp (mem_inter.mp hm).2; omega)
  have hg : CutBound (straight e) I (gap (N := N) t H e l d) (front I (l + 1)) a := by
    subst d
    exact gap_bound e t H hv ha h hl
  have hc (i j : ℕ) (b : Ω) : 0 < density t H e i j b := stretch_pos _ _ _ _ _
  have hz (b : Ω) : 0 < gap t H e l d b :=
    norm_pos _ _ (density_cont _ _ _ _ _) (hc _ _) _
  have hr := multiply_cut hz (hc _ _) (zero_le_one.trans ha) hg hq
  have hy := multiply_cut (hc _ _) (fun x ↦ mul_pos (hz x) (hc (l + d) (N - (l + d)) x))
    zero_le_one hp hr
  intro x y
  simp only [gap_marginal e t H hl]
  simpa only [one_mul,mul_one] using hy x y

variable {β : ℝ} {m : ℕ} {c : Modes S m} (ht : 0 ≤ β)
    (hc : gramEig G S R β m c = gramTopEig G S R β m) (x : Config S)

local notation "Q" => cylinder ht hc x N

theorem cylinder_gap_cut (hS : ∀ i, 2 ≤ S i) {a : ℝ} (ha : 1 ≤ a) (h : Uniform β a n)
    (hd : d = 4 * (n + 1)) (hl : l + d ≤ N) :
    CutBound (straight e) I (marginal (straight e) (Ioo l (l + d)) Q)
      (front I (l + 1)) a := by
  have hs : Ioo l (l + d) ⊆ I := fun i hi ↦ by
    have := mem_Ioo.mp hi
    exact mem_Ioo.mpr (by omega)
  intro b z
  obtain ⟨A,C,_,he⟩ := cylinder_representation hS e ht hc x b
  let f := density (N := N) β A e 0 N
  have hh (y : Ω) (hy : Same e b y) :
      marginal (straight e) (Ioo l (l + d)) Q y =
        C * marginal (straight e) (Ioo l (l + d)) f y := by
    unfold marginal
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p ↦ he _ (hy.patch_right hs p))
  have hb := Same.refl e b
  rw [hh _ (hb.patch_right (front_sub _ _) z), hh _ (hb.patch_right sdiff_subset z),
    hh _ hb, hh _ (hb.patch_right Subset.rfl z), mul_mul_mul_comm,
    mul_mul_mul_comm C (marginal _ _ _ b), mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (crossing_gap e β A ha h hd hl b z) (mul_self_nonneg C)

def Reads (N : ℕ) (i : ℕ) (f : History S N → ℝ) :=
  ∀ s : Finset ℕ, s ⊆ Ioo 0 N → i ∉ s → Ignores (straight e) s f

theorem distant_pair (hS : ∀ i, 2 ≤ S i) {ε : ℝ} (hε : 0 ≤ ε) (h : Uniform β (1 + ε) n)
    (hd : d = 4 * (n + 1)) {i j : ℕ} (hi : i + d ≤ j) (hj : j ≤ N)
    {f g : Y} (hf : Bounded f) (hg : Bounded g)
    (hf' : Reads e N j f) (hg' : Reads e N i g) :
    |pairing Q f g - pairing Q f
      (renew (cylinder_cont ht hc x N) (cylinder_pos ht hc x N) (straight e) I g)| ≤
        2 * ε * weight πN Q := by
  have hi' := hi.trans hj
  have hu : Ioo i (i + d) ⊆ I := fun _ h ↦ by
    have := mem_Ioo.mp h
    exact mem_Ioo.mpr (by omega)
  have hv := front_sub I (i + 1)
  refine gap_pair _ _ (straight e) hε hu hv (cylinder_gap_cut e ht hc x hS
    (le_add_of_nonneg_right hε) h hd hi') hf hg (hf' _ hu ?_) (hg' _ hu left_notMem_Ioo)
    (hf' _ hv ?_) (hg' _ sdiff_subset ?_)
  · exact fun he ↦ hi.not_gt (mem_Ioo.mp he).2
  · intro he
    have := mem_range.mp (mem_inter.mp he).2
    omega
  · intro he
    exact (mem_sdiff.mp he).2 (mem_inter.mpr ⟨(mem_sdiff.mp he).1,
      mem_range.mpr (Nat.lt_succ_self _)⟩)

theorem separated (hS : ∀ i, 2 ≤ S i) {ε : ℝ} (hε : 0 ≤ ε) (h : Uniform β (1 + ε) n)
    (hd : d = 4 * (n + 1)) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hs : i + d ≤ j ∨ j + d ≤ i)
    {f g : Y} (hf : Bounded f) (hg : Bounded g)
    (hf' : Reads e N i f) (hg' : Reads e N j g) :
    |pairing Q f g - pairing Q f
      (renew (cylinder_cont ht hc x N) (cylinder_pos ht hc x N) (straight e) I g)| ≤
        2 * ε * weight πN Q := by
  rcases hs with hs|hs
  · rw [pairing_comm Q f g, renew_symm]
    exact distant_pair e ht hc x hS hε h hd hs hj hg hf hg' hf'
  · exact distant_pair e ht hc x hS hε h hd hs hi hf hg hf' hg'

theorem uniform_comparison (A : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j,
      Uniform t (1 + Real.exp (-(A * j))) ⌈Real.exp ((j : ℝ) / 3)⌉₊ := by
  filter_upwards [interval_bound A] with j hj t hβ
  exact hj t hβ _ (Nat.le_ceil _)

end Wilson

end Aperanton.DistantTestsOfAConditionallyResampledWilsonLine4D
