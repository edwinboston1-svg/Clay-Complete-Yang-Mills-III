import Aperanton.OneIntegratedWilsonCutComparisonControlsTheRetainedTrace4D
import Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D

/-!
# Resolving opposite Wilson cuts one link at a time

Expose arbitrary sets of spatial links on each of the two cuts. The
remaining variables are integrated against Haar probability. The two
conditional projections commute, including when their exposed sets
are not nested. The four densities before and after a pair of reveals
give a conditional likelihood ratio.

Average the sum over pairs of links by the exact integrated Bernoulli
weights. The result is the mutual information of the two full cuts.
Each term is nonnegative and is bounded above by a weighted square
of the corresponding two-link likelihood defect.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Config)
open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D
  (patch patch_cont resample weight weight_nn weighted_edges edgeTotal delta)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D (energy rows_cont rows_total)
open Aperanton.TransferGapFromAnIntegratedDeficitOfTheCutDensity4D
  (Shortfall missing amplitude amplitude_sq radius radius_sq product_integral)
open Aperanton.OneIntegratedWilsonCutComparisonControlsTheRetainedTrace4D (WilsonCut)

namespace Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]
local notation "X" => Config S
local notation "Z" => Link3D S
local notation "E" => Finset (Link3D S)
local notation "Ω" => Config S × Config S
local notation "μS" => sliceHaar3D G S
local notation "π₂" => Measure.prod μS μS

def splice (a b : E) (p q : Ω) : Ω := (patch a p.1 q.1, patch b p.2 q.2)

omit [∀ i, NeZero (S i)] in
theorem splice_joint (a b : E) : Continuous (Function.uncurry (splice a b)) :=
  ((patch_cont a).comp
    ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
    ((patch_cont b).comp
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))

def viewed (a b : E) (w : Ω → ℝ) (p : Ω) := ∫ q, w (splice a b p q) ∂π₂

def Knows (a b : E) (f : Ω → ℝ) : Prop := ∀ p q, f (splice a b p q) = f p

variable {w : Config S × Config S → ℝ} (hw : Continuous w) (hp : ∀ p, 0 < w p)

include hw in
theorem viewed_cont (a b : E) : Continuous (viewed a b w) :=
  continuous_integral_compact π₂ (fun p q ↦ w (splice a b p q)) (hw.comp (splice_joint a b))

include hw hp in
theorem viewed_pos (a b : E) (p : Ω) : 0 < viewed a b w p := by
  let _ : (π₂).IsOpenPosMeasure := by unfold sliceHaar3D; infer_instance
  have hc : Continuous (fun q ↦ w (splice a b p q)) :=
    hw.comp ((splice_joint a b).comp (continuous_const.prodMk continuous_id))
  exact integral_pos_of_integrable_nonneg_nonzero hc (cInt hc) (fun _ ↦ (hp _).le)
    (hp (splice a b p p)).ne'

omit [∀ i, NeZero (S i)] in
theorem twice (a b c d : E) (p q u : Ω) :
    splice c d (splice a b p q) u = splice (a ∩ c) (b ∩ d) p (splice c d q u) := by
  apply Prod.ext
  · funext i
    by_cases ha : i ∈ a <;> by_cases hc : i ∈ c <;> simp [splice,patch,ha,hc]
  · funext i
    by_cases hb : i ∈ b <;> by_cases hd : i ∈ d <;> simp [splice,patch,hb,hd]

theorem known {a b c d : Finset (Link3D S)} (w : Ω → ℝ)
    (ha : c ⊆ a) (hb : d ⊆ b) : Knows a b (viewed c d w) := by
  intro p q
  have he (u : Ω) : splice c d (splice a b p q) u = splice c d p u := by
    apply Prod.ext
    · funext i
      by_cases hc : i ∈ c
      · simp [splice,patch,hc,ha hc]
      · simp [splice,patch,hc]
    · funext i
      by_cases hd : i ∈ d
      · simp [splice,patch,hd,hb hd]
      · simp [splice,patch,hd]
  simp_rw [viewed,he]

include hw in
theorem viewed_total (a b : E) : ∫ p, viewed a b w p ∂π₂ = ∫ p, w p ∂π₂ := by
  let _ : (μS).IsMulLeftInvariant := by unfold sliceHaar3D; infer_instance
  let _ : (μS).IsMulRightInvariant := by unfold sliceHaar3D; infer_instance
  let _ : (π₂).IsMulLeftInvariant := inferInstance
  let _ : (π₂).IsMulRightInvariant := inferInstance
  have he (p : Ω) : viewed a b w p = ∫ q, w (p * splice a b 1 q) ∂π₂ := by
    rw [viewed,← integral_mul_left_eq_self (fun q ↦ w (splice a b p q)) p]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    apply congrArg w
    apply Prod.ext
    · funext i
      by_cases h : i ∈ a <;> simp [splice,patch,h]
    · funext i
      by_cases h : i ∈ b <;> simp [splice,patch,h]
  have hc : Continuous (splice a b (1 : Ω)) :=
    (splice_joint a b).comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (Function.uncurry fun p q : Ω ↦ w (p * splice a b 1 q))
      (Measure.prod π₂ π₂) :=
    cInt (hw.comp (continuous_fst.mul (hc.comp continuous_snd)))
  simp_rw [he]
  rw [integral_integral_swap hi]
  simp_rw [integral_mul_right_eq_self w,integral_const,probReal_univ,one_smul]

include hw in
theorem collapse (a b c d : E) :
    viewed a b (viewed c d w) = viewed (a ∩ c) (b ∩ d) w := by
  funext p
  have h : Continuous (fun q ↦ w (splice (a ∩ c) (b ∩ d) p q)) :=
    hw.comp ((splice_joint _ _).comp (continuous_const.prodMk continuous_id))
  have he := viewed_total h c d
  simp only [viewed,twice] at he ⊢
  exact he

include hw in
theorem view_test {a b : Finset (Link3D S)} {f : Ω → ℝ} (hf : Continuous f)
    (hr : Knows a b f) :
    ∫ p, viewed a b w p * f p ∂π₂ = ∫ p, w p * f p ∂π₂ := by
  have hh := viewed_total (w := fun p ↦ w p * f p) (hw.mul hf) a b
  unfold Knows at hr
  simpa only [viewed,hr,integral_mul_const] using hh

theorem viewed_full (w : Ω → ℝ) : viewed univ univ w = w := by
  funext p
  have he (q : Ω) : splice univ univ p q = p := by
    apply Prod.ext <;> funext i <;> simp [splice,patch]
  simp only [viewed,he,integral_const,probReal_univ,one_smul]

theorem viewed_empty (w : Ω → ℝ) (p : Ω) : viewed ∅ ∅ w p = ∫ q, w q ∂π₂ := by
  have he (q : Ω) : splice ∅ ∅ p q = q := by
    apply Prod.ext <;> funext i <;> simp [splice,patch]
  simp only [viewed,he]

variable {a b c d : Finset (Link3D S)}

def ratio (w : Ω → ℝ) (a b c d : E) (p : Ω) :=
  viewed c d w p * viewed a b w p / (viewed c b w p * viewed a d w p)

include hw hp in
theorem ratio_pos (a b c d : E) (p : Ω) : 0 < ratio w a b c d p :=
  div_pos (mul_pos (viewed_pos hw hp _ _ p) (viewed_pos hw hp _ _ p))
    (mul_pos (viewed_pos hw hp _ _ p) (viewed_pos hw hp _ _ p))

include hw hp in
theorem ratio_cont (a b c d : E) : Continuous (ratio w a b c d) :=
  ((viewed_cont hw c d).mul (viewed_cont hw a b)).div
    ((viewed_cont hw c b).mul (viewed_cont hw a d))
    fun p ↦ (mul_pos (viewed_pos hw hp c b p) (viewed_pos hw hp a d p)).ne'

theorem inter_link {U : Type} [DecidableEq U] (a : Finset U) (i : U) :
    a.erase i ⊆ insert i a := (erase_subset _ _).trans (subset_insert _ _)

include hw hp in
theorem reciprocal (ha : a ⊆ c) (hb : b ⊆ d) :
    (∫ p, w p * (ratio w a b c d p)⁻¹ ∂π₂) = ∫ p, w p ∂π₂ := by
  let g := fun p ↦ viewed a d w p / viewed a b w p
  have hg : Continuous g := (viewed_cont hw a d).div (viewed_cont hw a b)
    (fun p ↦ (viewed_pos hw hp _ _ p).ne')
  have hg' : Knows a univ g := by
    intro p q
    unfold g
    rw [known w (Subset.rfl : a ⊆ a) (subset_univ d),
      known w (Subset.rfl : a ⊆ a) (subset_univ b)]
  have hc' := (ratio_cont hw hp a b c d).inv₀ fun p ↦ (ratio_pos hw hp _ _ _ _ p).ne'
  have hr : Knows c d (fun p ↦ (ratio w a b c d p)⁻¹) := by
    intro p q
    dsimp only [ratio]
    rw [known w (Subset.rfl : c ⊆ c) (Subset.rfl : d ⊆ d),known w ha hb,
      known w (Subset.rfl : c ⊆ c) hb,known w ha (Subset.rfl : d ⊆ d)]
  calc
    _ = ∫ p, viewed c d w p * (ratio w a b c d p)⁻¹ ∂π₂ :=
      (view_test hw hc' hr).symm
    _ = ∫ p, viewed c b w p * g p ∂π₂ := by
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only [ratio,g]
      have h₀ := (viewed_pos hw hp c d p).ne'
      rw [inv_div]
      field_simp
    _ = ∫ p, viewed a univ (viewed c b w) p * g p ∂π₂ :=
      (view_test (viewed_cont hw c b) hg hg').symm
    _ = ∫ p, viewed a d w p ∂π₂ := by
      rw [collapse hw,inter_eq_left.mpr ha,univ_inter]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      exact mul_div_cancel₀ _ (viewed_pos hw hp a b p).ne'
    _ = _ := viewed_total hw a d

def score (w : Ω → ℝ) (a b : E) :=
  ∫ p, w p * Real.log (viewed a b w p) ∂π₂

def increase (u : E → E → ℝ) (a b c d : E) :=
  (u c d - u a d) - (u c b - u a b)

def chi (w : Ω → ℝ) (a b c d : E) :=
  ∫ p, w p * ((ratio w a b c d p - 1) ^ 2 / ratio w a b c d p) ∂π₂

include hw hp in
theorem log_increment (a b c d : E) :
    increase (score w) a b c d = ∫ p, w p * Real.log (ratio w a b c d p) ∂π₂ := by
  have hi (i j : E) : Integrable (fun p ↦ w p * Real.log (viewed i j w p)) π₂ :=
    cInt (hw.mul ((viewed_cont hw i j).log (fun p ↦ (viewed_pos hw hp i j p).ne')))
  unfold increase score
  rw [← integral_sub (hi c d) (hi a d),← integral_sub (hi c b) (hi a b),
    ← integral_sub ((hi c d).sub' (hi a d)) ((hi c b).sub' (hi a b))]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  have he (i j : E) := (viewed_pos hw hp i j p).ne'
  dsimp only [ratio]
  rw [Real.log_div (mul_ne_zero (he c d) (he a b)) (mul_ne_zero (he c b) (he a d)),
    Real.log_mul (he c d) (he a b),Real.log_mul (he c b) (he a d)]
  ring

theorem scalar (x : ℝ) (hx : 0 < x) :
    0 ≤ Real.log x + x⁻¹ - 1 ∧ Real.log x + x⁻¹ - 1 ≤ (x - 1) ^ 2 / x := by
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hl
  have he : (x - 1) ^ 2 / x = x - 1 + x⁻¹ - 1 := by field_simp; ring
  rw [he]
  constructor
  · linarith only [hl]
  · linarith only [Real.log_le_sub_one_of_pos hx]

include hw hp in
theorem information_range (ha : a ⊆ c) (hb : b ⊆ d) :
    0 ≤ increase (score w) a b c d ∧ increase (score w) a b c d ≤ chi w a b c d := by
  let r := ratio w a b c d
  have hr : Continuous r := ratio_cont hw hp _ _ _ _
  have ht (p) : 0 < r p := ratio_pos hw hp _ _ _ _ p
  have hi : Integrable (fun p ↦ w p * Real.log (r p)) π₂ :=
    cInt (hw.mul (hr.log (fun p ↦ (ht p).ne')))
  have hj : Integrable (fun p ↦ w p * (r p)⁻¹) π₂ :=
    cInt (hw.mul (hr.inv₀ (fun p ↦ (ht p).ne')))
  have hk : Integrable (fun p ↦ w p * ((r p - 1) ^ 2 / r p)) π₂ :=
    cInt (hw.mul (((hr.sub continuous_const).pow 2).div hr (fun p ↦ (ht p).ne')))
  let g := fun p ↦ w p * (Real.log (r p) + (r p)⁻¹ - 1)
  have hf : Integrable g π₂ :=
    cInt (hw.mul (((hr.log (fun p ↦ (ht p).ne')).add
      (hr.inv₀ (fun p ↦ (ht p).ne'))).sub continuous_const))
  have he : increase (score w) a b c d = ∫ p, g p ∂π₂ := by
    rw [log_increment hw hp]
    have hu : ∫ p, w p * (r p)⁻¹ ∂π₂ = ∫ p, w p ∂π₂ := reciprocal hw hp ha hb
    unfold g
    simp_rw [mul_sub,mul_add,mul_one]
    have hl : Integrable (fun p ↦ w p * Real.log (r p) + w p * (r p)⁻¹) π₂ := hi.add hj
    rw [integral_sub hl (cInt hw),integral_add hi hj,hu,add_sub_cancel_right]
  rw [he]
  exact ⟨integral_nonneg (fun p ↦ mul_nonneg (hp p).le (scalar _ (ht p)).1),
    integral_mono hf hk (fun p ↦ mul_le_mul_of_nonneg_left (scalar _ (ht p)).2 (hp p).le)⟩

section Sum

variable {I : Type} [Fintype I] [DecidableEq I]

def crossSum (u : Finset I → Finset I → Finset I → Finset I → ℝ) :=
  ∑ s : Finset I, weight s * ∑ i : I, ∑ t : Finset I, weight t *
    ∑ j : I, u (s.erase i) (t.erase j) (insert i s) (insert j t)

theorem decomposition (f : Finset I → Finset I → ℝ) :
    crossSum (fun a b c d ↦ (f c d - f a d) - (f c b - f a b)) =
      (f univ univ - f univ ∅) - (f ∅ univ - f ∅ ∅) := by
  have he (s : Finset I) (i : I) :=
    weighted_edges (fun t ↦ f (insert i s) t - f (s.erase i) t)
  simp only [edgeTotal,delta] at he
  unfold crossSum
  simp_rw [he]
  have hf := weighted_edges (fun s ↦ f s univ - f s ∅)
  simp only [edgeTotal,delta] at hf
  rw [← hf]
  refine sum_congr rfl fun s _ ↦ congrArg (weight s * ·) (sum_congr rfl fun i _ ↦ ?_)
  ring

theorem crossSum_mono {f g : Finset I → Finset I → Finset I → Finset I → ℝ}
    (h : ∀ a b c d, a ⊆ c → b ⊆ d → f a b c d ≤ g a b c d) : crossSum f ≤ crossSum g := by
  refine sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ ↦ sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ ↦ ?_) (weight_nn t)) (weight_nn s)
  exact h _ _ _ _ (inter_link _ _) (inter_link _ _)

end Sum

def information (w : Ω → ℝ) :=
  (score w univ univ - score w univ ∅) - (score w ∅ univ - score w ∅ ∅)

theorem information_eq (w : Ω → ℝ) :
    information w = crossSum (increase (score w)) := (decomposition (score w)).symm

include hw hp in
theorem information_bound : information w ≤ crossSum (chi w) := by
  rw [information_eq]
  exact crossSum_mono fun _ _ _ _ ha hb ↦ (information_range hw hp ha hb).2

/-- The one-sided distance between amplitudes is bounded by
the pointwise relative entropy with its linear correction. -/
theorem root_scalar {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    4 * max (1 / 2 * y - x) 0 ^ 2 ≤ y ^ 2 - x ^ 2 + x ^ 2 * Real.log (x ^ 2 / y ^ 2) := by
  have h₀ : 4 * max (1 / 2 * y - x) 0 ^ 2 ≤ (y - x) ^ 2 := by
    rcases le_total (1 / 2 * y - x) 0 with h|h
    · rw [max_eq_right h]
      nlinarith only [sq_nonneg (y - x)]
    · rw [max_eq_left h]
      nlinarith only [mul_nonneg hx.le h,sq_nonneg x]
  have hu := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at hu
  rw [Real.log_div (pow_pos hx 2).ne' (pow_pos hy 2).ne',Real.log_pow,Real.log_pow]
  push_cast
  refine h₀.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hu hx.le]

section Kernel

variable {F : Config S → Config S → ℝ} (hc : Continuous (Function.uncurry F))
  (hf : ∀ x y, 0 < F x y) (hs : ∀ x y, F x y = F y x)

def density (F : X → X → ℝ) (p : Ω) := F p.1 p.2 ^ 2

local notation "J" => density F
local notation "r" => energy μS
local notation "v" => amplitude μS F
local notation "q" => radius μS F
local notation "B" => mass μS F

omit [∀ i, NeZero (S i)] in
include hc in
theorem density_cont : Continuous J := hc.pow 2

omit [∀ i, NeZero (S i)] in
include hf in
theorem density_pos (p : Ω) : 0 < J p := pow_pos (hf _ _) _

include hc in
theorem first (p : Ω) : viewed univ ∅ J p = r (F p.1) := by
  have he (u : Ω) : splice univ ∅ p u = (p.1,u.2) := by
    apply Prod.ext <;> funext i <;> simp [splice,patch]
  have ht : Continuous (F p.1) := hc.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun u : Ω ↦ F p.1 u.2 ^ 2) π₂ :=
    cInt ((ht.pow 2).comp continuous_snd)
  simp only [viewed,he,density]
  rw [integral_prod _ hi]
  simp only [integral_const,probReal_univ,one_smul,energy]

include hc hs in
theorem second (p : Ω) : viewed ∅ univ J p = r (F p.2) := by
  have he (u : Ω) : splice ∅ univ p u = (u.1,p.2) := by
    apply Prod.ext <;> funext i <;> simp [splice,patch]
  have ht : Continuous (F p.2) := hc.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun u : Ω ↦ F p.2 u.1 ^ 2) π₂ :=
    cInt ((ht.pow 2).comp continuous_fst)
  simp only [viewed,he,density]
  simp_rw [hs _ p.2]
  rw [integral_prod _ hi]
  simp only [integral_const,probReal_univ,one_smul,energy]

include hc hs in
theorem likelihood (p : Ω) :
    ratio J ∅ ∅ univ univ p = (q * F p.1 p.2) ^ 2 / (v p.1 * v p.2) ^ 2 := by
  rw [ratio,viewed_full,viewed_empty,first hc,second hc hs,
    mul_pow,mul_pow,radius_sq,amplitude_sq,amplitude_sq]
  change F p.1 p.2 ^ 2 * B / _ = B * F p.1 p.2 ^ 2 / _
  rw [mul_comm]

include hc hf hs in
theorem missing_le_information :
    4 * mass μS (missing μS F (1 / 2)) ≤ B * information J := by
  let l := ratio J ∅ ∅ univ univ
  let a := fun p : Ω ↦ J p * Real.log (l p)
  let b := fun p : Ω ↦ r (F p.1) * r (F p.2)
  let c := fun p : Ω ↦ missing μS F (1 / 2) p.1 p.2 ^ 2
  have hj := density_cont hc
  have hp' := density_pos hf
  have hl : Continuous l := ratio_cont hj hp' _ _ _ _
  have ha : Integrable a π₂ := cInt (hj.mul (hl.log fun p ↦ (ratio_pos hj hp' _ _ _ _ p).ne'))
  have hb : Integrable b π₂ :=
    cInt (((rows_cont μS hc).comp continuous_fst).mul ((rows_cont μS hc).comp continuous_snd))
  have hd := Aperanton.TransferGapFromAnIntegratedDeficitOfTheCutDensity4D.missing_cont
    μS hc (1 / 2)
  have hi : Integrable c π₂ := cInt (hd.pow 2)
  have hn : Integrable J π₂ := cInt hj
  have hz := mass_pos μS hc hf
  have he : 4 * (∫ p, c p ∂π₂) ≤
      ∫ p, b p - B * J p + B * a p ∂π₂ := by
    rw [← integral_const_mul]
    refine integral_mono (hi.const_mul 4) ((hb.sub' (hn.const_mul B)).add (ha.const_mul B)) ?_
    · intro p
      have hv (x : X) : 0 < v x := Real.sqrt_pos.mpr
        (Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D.energy_pos μS
          (hc.comp (continuous_const.prodMk continuous_id)) (hf x))
      have hu := root_scalar (mul_pos (Real.sqrt_pos.mpr hz) (hf p.1 p.2))
        (mul_pos (hv p.1) (hv p.2))
      change 4 * c p ≤ b p - B * J p + B * (J p * Real.log (ratio J ∅ ∅ univ univ p))
      rw [likelihood hc hs]
      dsimp only [b,c,missing,density]
      have hb' : B * F p.1 p.2 ^ 2 = (q * F p.1 p.2) ^ 2 := by rw [mul_pow,radius_sq]
      rw [← amplitude_sq μS F p.1,← amplitude_sq μS F p.2,← mul_pow,← mul_assoc B,hb']
      exact hu
  have he' : (∫ p, b p ∂π₂) = B ^ 2 := (product_integral μS (rows_cont μS hc)).trans
    (congrArg (· ^ 2) (rows_total μS hc))
  have hm : (∫ p, a p ∂π₂) = information J := by
    refine (log_increment hj hp' ∅ ∅ univ univ).symm.trans ?_
    unfold increase information
    ring
  have hk : (∫ p, J p ∂π₂) = B := rfl
  rw [integral_add (hb.sub' (hn.const_mul B)) (ha.const_mul B),
    integral_sub hb (hn.const_mul B),integral_const_mul,integral_const_mul,he',hk,hm] at he
  change 4 * (∫ p, c p ∂π₂) ≤ B * information J
  linarith only [he]

include hc hf hs in
theorem cut_of_information (h : information J ≤ B / 1024) : Shortfall μS F (1 / 2) (1 / 64) := by
  have hi := missing_le_information hc hf hs
  have hu := mul_le_mul_of_nonneg_left h (mass_pos μS hc hf).le
  unfold Shortfall
  linarith only [hi,hu]

include hc hf hs in
theorem cut_of_chi (h : crossSum (chi J) ≤ B / 1024) : Shortfall μS F (1 / 2) (1 / 64) :=
  cut_of_information hc hf hs ((information_bound (density_cont hc) (density_pos hf)).trans h)

end Kernel

section Wilson

open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D (lowTrace)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space)
open Aperanton.OneIntegratedWilsonCutComparisonControlsTheRetainedTrace4D
  (low_of_cut wall1_of_cut)
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)

def pairSum (M j : ℕ) [NeZero M] (t : ℝ) :=
  let l := 2 ^ j * M
  let s := space l
  let B := wilsonSlab su2GaugeCarrier t s (l / 64 - 1)
  crossSum (chi (density B)) / mass (sliceHaar3D G s) B

theorem cut_of_pairs (M j : ℕ) [NeZero M] {t : ℝ} (h : pairSum M j t ≤ 1 / 1024) :
    WilsonCut M j t := by
  let l := 2 ^ j * M
  let s := space l
  let m := l / 64 - 1
  let μ := sliceHaar3D G s
  have hu := wilsonLayer_continuous su2GaugeCarrier t s
  have hv := continuous_slab μ hu m
  have hp' := slab_pos μ hu (wilsonLayer_pos su2GaugeCarrier t s) m
  refine cut_of_chi hv hp' (slab_symm μ hu (wilsonLayer_symm su2GaugeCarrier t s) m) ?_
  have hh := (div_le_iff₀ (mass_pos μ hv hp')).mp h
  rw [one_div,inv_mul_eq_div] at hh
  exact hh

theorem low_of_pairs (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ t ∈ band j, pairSum M j t ≤ 1 / 1024 →
      lowTrace M j t ≤ 1 + 1 / 94 := by
  filter_upwards [low_of_cut M] with j hj t ht h
  exact hj t ht (cut_of_pairs M j h)

theorem wall1_of_pairs (M : ℕ) [NeZero M]
    (h : ∀ᶠ j in atTop, ∃ t ∈ band j, pairSum M j t ≤ 1 / 1024) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) := by
  apply wall1_of_cut M
  filter_upwards [h] with j hj
  obtain ⟨t,hβ,he⟩ := hj
  exact ⟨t,hβ,cut_of_pairs M j he⟩

end Wilson

end Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D
