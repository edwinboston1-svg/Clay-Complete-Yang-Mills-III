import Aperanton.ReplicaDecouplingOfSeparatedPatchesUnderTheUnrestrictedWilsonLaw4D

/-!
# How much of the signed comparison is lost by observing part of the first cut

Subtract the product of the two marginals from their joint density.
After integrating the hidden links, the exact loss of absolute mass
is twice the smaller of the positive and negative contributions on
each fibre. This is also the infimum loss for continuous bounded
tests of the observed links. A regularized sign attains any
prescribed positive accuracy.

For two draws at a common retained field, the part that remains
visible is compared with the absolute integral of the retained
covariance. This identifies the two contributions without squaring
the covariance or dividing by a density of rare pins.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Config)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D
  (viewed viewed_cont viewed_total viewed_empty viewed_full known splice splice_joint collapse
    Knows view_test)
open Aperanton.SeparatingConditionalWilsonInformationFromRetainedFieldCovariance4D
  (independent independent_cont mix mix_cont mix_pos washed joint_independent covariance
    posterior reveal)
open Aperanton.ReplicaDecouplingOfSeparatedPatchesUnderTheUnrestrictedWilsonLaw4D
  (difference error)

namespace Aperanton.CancellationOfTheSignedWilsonDensityUnderPartialObservation4D

set_option synthInstance.maxSize 512

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]

local notation "G" => SU2Group
local notation "E" => Finset (Link3D S)
local notation "Ω" => Config S × Config S
local notation "μS" => sliceHaar3D G S
local notation "π₂" => Measure.prod μS μS

section Signs

variable {w : Config S × Config S → ℝ} (hw : Continuous w) (hp : ∀ p, 0 < w p)

def signal (w : Ω → ℝ) (p : Ω) := w p - independent w ∅ ∅ univ univ p

def hidden (w : Ω → ℝ) (a : E) :=
  2 * ∫ p, min (viewed a univ (fun q ↦ max (signal w q) 0) p)
    (viewed a univ (fun q ↦ max (-signal w q) 0) p) ∂π₂

theorem hidden_nonneg (w : Ω → ℝ) (a : E) : 0 ≤ hidden w a :=
  mul_nonneg (by norm_num) (integral_nonneg fun p ↦ le_min
    (integral_nonneg fun _ ↦ le_max_right _ _) (integral_nonneg fun _ ↦ le_max_right _ _))

include hw hp in
theorem signal_cont : Continuous (signal w) :=
  hw.sub (independent_cont hw hp ∅ ∅ univ univ)

include hw in
theorem project_product (a : E) :
    viewed a univ (independent w ∅ ∅ univ univ) = independent w ∅ ∅ a univ := by
  have ht := collapse hw a univ univ ∅
  rw [inter_univ,inter_empty] at ht
  funext p
  have he (q : Ω) : viewed ∅ univ w (splice a univ p q) = viewed ∅ univ w p :=
    known w (empty_subset a) (Subset.rfl : univ ⊆ (univ : E)) p q
  conv_lhs => rw [viewed]
  simp_rw [independent,he,viewed_empty,integral_div,integral_mul_const]
  exact congrArg (fun x ↦ x * viewed ∅ univ w p / (∫ r, w r ∂π₂)) (congrFun ht p)

include hw hp in
theorem project_signal (a : E) (p : Ω) :
    viewed a univ (signal w) p = viewed a univ w p - independent w ∅ ∅ a univ p := by
  have hc : Continuous (splice a univ p) :=
    (splice_joint _ _).comp (continuous_const.prodMk continuous_id)
  rw [← project_product hw a]
  exact integral_sub (cInt (hw.comp hc))
    (cInt ((independent_cont hw hp ∅ ∅ univ univ).comp hc))

private theorem fibre {f : Ω → ℝ} (hf : Continuous f) (a : E) (p : Ω) :
    viewed a univ (fun q ↦ |f q|) p =
      2 * min (viewed a univ (fun q ↦ max (f q) 0) p)
        (viewed a univ (fun q ↦ max (-f q) 0) p) + |viewed a univ f p| := by
  let r := fun q ↦ max (f q) 0
  let s := fun q ↦ max (-f q) 0
  have h₁ : (fun q ↦ |f q|) = fun q ↦ r q + s q := by
    funext q
    dsimp only [r,s]
    rcases le_total (f q) 0 with h|h
    · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add]
    · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
  have h₂ : f = fun q ↦ r q - s q := by
    funext q
    dsimp only [r,s]
    rcases le_total (f q) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  have hc : Continuous (splice a univ p) :=
    (splice_joint _ _).comp (continuous_const.prodMk continuous_id)
  have hr : Integrable (fun q ↦ r (splice a univ p q)) π₂ :=
    cInt ((hf.max continuous_const).comp hc)
  have hs : Integrable (fun q ↦ s (splice a univ p q)) π₂ :=
    cInt ((hf.neg.max continuous_const).comp hc)
  let x := viewed a univ r p
  let y := viewed a univ s p
  have he : viewed a univ f p = x - y := by
    conv_lhs => rw [h₂]
    exact integral_sub hr hs
  rw [h₁,he]
  have ha : viewed a univ (fun q ↦ r q + s q) p = x + y := integral_add hr hs
  rw [ha]
  change x + y = 2 * min x y + |x - y|
  rcases le_total x y with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

include hw hp in
theorem exact_split (a : E) :
    difference univ univ w = hidden w a + difference a univ w := by
  have hf := signal_cont hw hp
  have h₀ : Continuous (fun _ : Ω ↦ (0 : ℝ)) := continuous_const
  have h₁ := viewed_cont (hf.max h₀) a univ
  have h₂ : Continuous (viewed a univ (fun p ↦ max (-signal w p) 0)) :=
    viewed_cont (hf.neg.max h₀) a univ
  have h₃ := viewed_cont hf a univ
  have he := viewed_total (w := fun p ↦ |signal w p|) hf.abs a univ
  have hi := cInt (μ := π₂) (h₁.min h₂)
  have hj := cInt (μ := π₂) h₃.abs
  rw [difference,viewed_full]
  change (∫ p, |signal w p| ∂π₂) = _
  rw [← he]
  simp_rw [fibre hf a]
  rw [integral_add (hi.const_mul _) hj,integral_const_mul]
  simp_rw [project_signal hw hp]
  rfl

def testLoss (w f : Ω → ℝ) := ∫ p, |signal w p| - signal w p * f p ∂π₂

include hw hp in
theorem test_loss_split (a : E) {f : Ω → ℝ} (hf : Continuous f)
    (hk : Knows a univ f) :
    testLoss w f = hidden w a +
      ∫ p, |viewed a univ (signal w) p| - viewed a univ (signal w) p * f p ∂π₂ := by
  have hc := signal_cont hw hp
  have hv := viewed_cont hc a univ
  have hi : Integrable (fun p ↦ signal w p * f p) π₂ := cInt (hc.mul hf)
  have hj : Integrable (fun p ↦ viewed a univ (signal w) p * f p) π₂ := cInt (hv.mul hf)
  have he := exact_split hw hp a
  rw [difference,viewed_full,difference] at he
  simp_rw [← project_signal hw hp] at he
  change (∫ p, |signal w p| ∂π₂) = _ at he
  rw [testLoss,integral_sub (cInt hc.abs) hi,integral_sub (cInt hv.abs) hj,
    view_test hc hf hk,he,add_sub_assoc]

include hw hp in
theorem test_lower (a : E) {f : Ω → ℝ} (hf : Continuous f)
    (hk : Knows a univ f) (hb : ∀ p, |f p| ≤ 1) :
    hidden w a ≤ testLoss w f := by
  rw [test_loss_split hw hp a hf hk]
  refine le_add_of_nonneg_right (integral_nonneg fun p ↦ sub_nonneg.mpr ?_)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb p)

include hw hp in
theorem test_upper (a : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Ω → ℝ, Continuous f ∧ Knows a univ f ∧
      (∀ p, |f p| ≤ 1) ∧ testLoss w f ≤ hidden w a + ε := by
  let g := viewed a univ (signal w)
  let f (p : Ω) := g p / (|g p| + ε)
  have hg : Continuous g := viewed_cont (signal_cont hw hp) _ _
  have hz (p) : 0 < |g p| + ε := by positivity
  have hf : Continuous f := hg.div (hg.abs.add continuous_const) fun p ↦ (hz p).ne'
  have hk : Knows a univ f := by
    intro p q
    have he : g (splice a univ p q) = g p :=
      known _ (Subset.rfl : a ⊆ a) (Subset.rfl : univ ⊆ (univ : E)) p q
    simp only [f,he]
  refine ⟨f,hf,hk,?_,?_⟩
  · intro p
    dsimp only [f]
    rw [abs_div,abs_of_pos (hz p),div_le_iff₀ (hz p),one_mul]
    exact le_add_of_nonneg_right hε.le
  · rw [test_loss_split hw hp a hf hk]
    apply add_le_add_right
    have hi : Integrable (fun p ↦ |g p| - g p * f p) π₂ :=
      cInt (hg.abs.sub (hg.mul hf))
    have he (p : Ω) : |g p| - g p * f p ≤ ε := by
      dsimp only [f]
      rw [← mul_div_assoc,sub_le_comm,le_div_iff₀ (hz p)]
      nlinarith only [sq_abs (g p),sq_nonneg ε]
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hi (integrable_const ε) he

end Signs

section Retained

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
  {w : Y → Config S × Config S → ℝ} (hw : Continuous (Function.uncurry w))
  (hp : ∀ v p, 0 < w v p) (hn : ν ≠ 0)

def visible (w : Y → Ω → ℝ) (a : E) :=
  ∫ p, |washed ν w ∅ ∅ a univ p - independent (mix ν w) ∅ ∅ a univ p| ∂π₂

omit [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [BorelSpace Y] [IsFiniteMeasure ν] in
theorem visible_nonneg (w : Y → Ω → ℝ) (a : E) : 0 ≤ visible ν w a :=
  integral_nonneg fun _ ↦ abs_nonneg _

include hw hp hn

theorem visible_eq (a : E) :
    visible ν w a =
      (∫ p, mix ν w p ∂π₂) * ∫ p, |posterior ν w ∅ ∅ p
        (fun v ↦ reveal w ∅ ∅ a ∅ p v * reveal w ∅ ∅ ∅ univ p v) -
        posterior ν w ∅ ∅ p (reveal w ∅ ∅ a ∅ p) *
          posterior ν w ∅ ∅ p (reveal w ∅ ∅ ∅ univ p)| ∂π₂ := by
  have hz : 0 ≤ ∫ p, mix ν w p ∂π₂ :=
    integral_nonneg fun p ↦ (mix_pos ν hw hp hn p).le
  simp_rw [visible,covariance ν hw hp hn,viewed_empty,abs_mul,abs_of_nonneg hz,
    integral_const_mul]

theorem two_terms (a : E) :
    |difference univ univ (mix ν w) - (hidden (mix ν w) a + visible ν w a)| ≤
      error ν w a univ := by
  let f := viewed a univ (mix ν w)
  let g := washed ν w ∅ ∅ a univ
  let r := independent (mix ν w) ∅ ∅ a univ
  have hc := mix_cont ν hw
  have hm := mix_pos ν hw hp hn
  have hf : Continuous f := viewed_cont hc _ _
  have hg : Continuous g := mix_cont ν (joint_independent hw hp _ _ _ _)
  have hr : Continuous r := independent_cont hc hm _ _ _ _
  have hi : Integrable (fun p ↦ |f p - r p|) π₂ := cInt (hf.sub hr).abs
  have hj : Integrable (fun p ↦ |g p - r p|) π₂ := cInt (hg.sub hr).abs
  have hk : Integrable (fun p ↦ |f p - g p|) π₂ := cInt (hf.sub hg).abs
  rw [exact_split hc hm a,add_sub_add_left_eq_sub,difference,visible,← integral_sub hi hj]
  change |∫ p, |f p - r p| - |g p - r p| ∂π₂| ≤ ∫ p, |f p - g p| ∂π₂
  have hh : |∫ p, |f p - r p| - |g p - r p| ∂π₂| ≤
      ∫ p, abs (|f p - r p| - |g p - r p|) ∂π₂ := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := π₂) (fun p ↦ |f p - r p| - |g p - r p|)
  refine hh.trans (integral_mono (hi.sub' hj).abs hk fun p ↦ ?_)
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le (f p - r p) (g p - r p)

end Retained

end Aperanton.CancellationOfTheSignedWilsonDensityUnderPartialObservation4D
