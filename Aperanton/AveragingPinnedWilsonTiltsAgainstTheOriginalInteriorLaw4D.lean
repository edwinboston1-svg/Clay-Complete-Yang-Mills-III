import Aperanton.TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D

/-!
# Averaging tilted Wilson pins against the original interior law

Discarded configurations may be specified on the four interior slices
beside the two cuts. For every nonnegative continuous test on those
slices, the conditional average at either direct corner integrates
back to the original Wilson path integral. Every point of the unit
square is within distance one in the sum metric of a direct corner.
One pair of integrable functions therefore dominates all interpolations
at once, even if the point is chosen separately for each pair of pins.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Config)
open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D (patch)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D
  (splice splice_joint viewed viewed_pos viewed_cont viewed_total view_test known Knows inter_link
    density density_cont density_pos)
open Aperanton.ConditionalWilsonInformationByAReplicaLogContrast4D
  (joint joint_cont joint_pos pair_test joint_symm exchange exchange_cont exchange_int)
open Aperanton.TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D

namespace Aperanton.AveragingPinnedWilsonTiltsAgainstTheOriginalInteriorLaw4D

set_option synthInstance.maxSize 512

local notation "tiltAt" => Aperanton.TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D.tilt

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Comparison

variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
  [BorelSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
  {f g u v h : A → ℝ}

theorem mean_nn (hf : Continuous f) (hp : ∀ x, 0 ≤ h x) : 0 ≤ mean μ f h :=
  div_nonneg (integral_nonneg fun x ↦ mul_nonneg (hp x) (Real.exp_pos _).le)
    (normZ_pos μ hf).le

private theorem compare_num (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hp : ∀ x, 0 ≤ h x)
    {K : ℝ} (hs : ∀ x, f x ≤ g x + K) :
    ∫ x, h x * Real.exp (f x) ∂μ ≤ Real.exp K * ∫ x, h x * Real.exp (g x) ∂μ := by
  have hi : Integrable (fun x ↦ h x * Real.exp (f x)) μ :=
    cInt (hh.mul (Real.continuous_exp.comp hf))
  have hj : Integrable (fun x ↦ h x * Real.exp (g x)) μ :=
    cInt (hh.mul (Real.continuous_exp.comp hg))
  rw [← integral_const_mul]
  refine integral_mono hi (hj.const_mul _) fun x ↦ ?_
  have he := Real.exp_le_exp.mpr (hs x)
  rw [Real.exp_add] at he
  exact (mul_le_mul_of_nonneg_left he (hp x)).trans_eq (by ring)

theorem compared_mean (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hp : ∀ x, 0 ≤ h x)
    {K : ℝ} (hs : ∀ x, |f x - g x| ≤ K) :
    mean μ f h ≤ Real.exp (2 * K) * mean μ g h := by
  have hl (x : A) : f x ≤ g x + K := by linarith only [(abs_le.mp (hs x)).2]
  have hu (x : A) : g x ≤ f x + K := by linarith only [(abs_le.mp (hs x)).1]
  have hv := compare_num μ hf hg hh hp hl
  have hz : normZ μ g ≤ Real.exp K * normZ μ f := by
    simpa only [one_mul,normZ] using compare_num μ hg hf (h := fun _ ↦ 1)
      continuous_const (fun _ ↦ zero_le_one) hu
  have hn : 0 ≤ ∫ x, h x * Real.exp (g x) ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (hp x) (Real.exp_pos _).le
  rw [mean,mean,two_mul,Real.exp_add,← mul_div_assoc,
    div_le_div_iff₀ (normZ_pos μ hf) (normZ_pos μ hg)]
  refine (mul_le_mul hv hz (normZ_pos μ hg).le
    (mul_nonneg (Real.exp_pos _).le hn)).trans_eq ?_
  ring

theorem interpolate_left (hf : Continuous f) (hu : Continuous u) (hv : Continuous v)
    (hh : Continuous h) (hp : ∀ x, 0 ≤ h x)
    {K r s : ℝ} (hK : 0 ≤ K) (h₁ : ∀ x, |u x| ≤ K) (h₂ : ∀ x, |v x| ≤ K)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hl : r + s ≤ 1) :
    mean μ (tiltAt (tiltAt f u r) v s) h ≤ Real.exp (2 * K) * mean μ f h := by
  apply compared_mean μ (tilt_cont (tilt_cont hf hu r) hv s) hf hh hp
  intro x
  rw [show tiltAt (tiltAt f u r) v s x - f x = r * u x + s * v x from by
    dsimp [TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D.tilt]
    ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hs]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h₁ x) hr)
    (mul_le_mul_of_nonneg_left (h₂ x) hs)).trans
    (by rw [← add_mul]; exact mul_le_of_le_one_left hK hl)

theorem interpolate_right (hf : Continuous f) (hu : Continuous u) (hv : Continuous v)
    (hh : Continuous h) (hp : ∀ x, 0 ≤ h x)
    {K r s : ℝ} (hK : 0 ≤ K) (h₁ : ∀ x, |u x| ≤ K) (h₂ : ∀ x, |v x| ≤ K)
    (hr : r ≤ 1) (hs : s ≤ 1) (hl : 1 ≤ r + s) :
    mean μ (tiltAt (tiltAt f u r) v s) h ≤
      Real.exp (2 * K) * mean μ (fun x ↦ f x + v x + u x) h := by
  apply compared_mean μ (tilt_cont (tilt_cont hf hu r) hv s) ((hf.add hv).add hu) hh hp
  intro x
  simp only [Pi.add_apply]
  rw [abs_sub_comm,show f x + v x + u x - tiltAt (tiltAt f u r) v s x =
    (1 - r) * u x + (1 - s) * v x from by
    dsimp [TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D.tilt]
    ring]
  refine (abs_add_le _ _).trans ?_
  have hr' := sub_nonneg.mpr hr
  have hs' := sub_nonneg.mpr hs
  rw [abs_mul,abs_mul,abs_of_nonneg hr',abs_of_nonneg hs']
  exact (add_le_add (mul_le_mul_of_nonneg_left (h₁ x) hr')
    (mul_le_mul_of_nonneg_left (h₂ x) hs')).trans (by
      rw [← add_mul]; exact mul_le_of_le_one_left hK (by linarith only [hl]))

end Comparison

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (n : ℕ)

local notation "G" => SU2Group
local notation "C" => su2GaugeCarrier
local notation "X" => Config S
local notation "Z" => Link3D S
local notation "E" => Finset (Link3D S)
local notation "Ω" => Config S × Config S
local notation "Ω₂" => (Config S × Config S) × (Config S × Config S)
local notation "Y" => (Config S × Config S) ×
  ((Config S × Config S) × (Config S × Config S))
local notation "μS" => sliceHaar3D G S
local notation "π₂" => Measure.prod μS μS
local notation "π₄" => Measure.prod π₂ π₂
local notation "π₆" => Measure.prod π₂ π₄
local notation "J" => wilsonSlab C t S (n + 2)
local notation "W" => density J
local notation "D" => joint W
local notation "B" => mass μS J
local notation "P" => TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D.path S t n
local notation "K" => UniformGaugeProjectionOfTheFullWilsonSlab4D.bareLayer S t

def raw (p : Ω) (v : Ω₂) := P p.1 p.2 v.1 * P p.1 p.2 v.2

def tested (h : Ω₂ → ℝ) (p : Ω) := ∫ v, h v * raw S t n p v ∂π₄

def total (h : Ω₂ → ℝ) := ∫ p, tested S t n h p ∂π₂

theorem path_joint : Continuous (fun v : Ω₂ ↦ P v.1.1 v.1.2 v.2) := by
  have hk := UniformGaugeProjectionOfTheFullWilsonSlab4D.bare_cont S t
  have hc := continuous_slab μS (wilsonLayer_continuous C t S) n
  exact (hk.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd))).mul
    ((hk.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))).mul (hc.comp continuous_snd))

theorem raw_cont : Continuous (Function.uncurry (raw S t n)) := by
  have g₁ : Continuous (fun v : Y ↦ (v.1,v.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have g₂ : Continuous (fun v : Y ↦ (v.1,v.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have h₁ := (path_joint S t n).comp g₁
  have h₂ := (path_joint S t n).comp g₂
  have hh := h₁.mul h₂
  exact hh

theorem raw_integral (p : Ω) : ∫ v, raw S t n p v ∂π₄ = W p := by
  unfold raw density
  rw [integral_prod_mul (P p.1 p.2) (P p.1 p.2),path_integral,sq]

theorem total_one : total S t n (fun _ ↦ 1) = B := by
  simp only [total,tested,one_mul,raw_integral]
  rfl

variable {h : ((Config S × Config S) × (Config S × Config S)) → ℝ}

theorem tested_cont (hh : Continuous h) : Continuous (tested S t n h) :=
  continuous_integral_compact π₄ (fun p v ↦ h v * raw S t n p v)
    ((hh.comp continuous_snd).mul (raw_cont S t n))

def atPin (h : Ω₂ → ℝ) (c d : E) (p : Ω) :=
  mean π₆ (field S t n c d p) (fun y ↦ h y.2)

theorem atPin_formula (hh : Continuous h) (c d : E) (p : Ω) :
    atPin S t n h c d p = viewed c d (tested S t n h) p / viewed c d W p := by
  have hi : Integrable (fun y : Y ↦ h y.2 * Real.exp (field S t n c d p y)) π₆ :=
    cInt ((hh.comp continuous_snd).mul (Real.continuous_exp.comp (field_cont S t n c d p)))
  rw [atPin,mean,field_normalization,integral_prod _ hi]
  congr 1
  simp only [field_exp]
  rfl

theorem atPin_cont (hh : Continuous h) (c d : E) : Continuous (atPin S t n h c d) := by
  have hc := continuous_slab μS (wilsonLayer_continuous C t S) (n + 2)
  have hp := slab_pos μS (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) (n + 2)
  rw [funext (atPin_formula S t n hh c d)]
  exact (viewed_cont
      (tested_cont S t n hh) c d).div
    (viewed_cont (density_cont hc) c d)
    (fun p ↦ (viewed_pos
      (density_cont hc) (density_pos hp) c d p).ne')

theorem atPin_known (hh : Continuous h) (c d : E) : Knows c d (atPin S t n h c d) := by
  intro p q
  rw [atPin_formula S t n hh,atPin_formula S t n hh,
    known _ (Subset.rfl : c ⊆ c) (Subset.rfl : d ⊆ d),
    known _ (Subset.rfl : c ⊆ c) (Subset.rfl : d ⊆ d)]

theorem atPin_integral (hh : Continuous h) {a b c d : E} (ha : a ⊆ c) (hb : b ⊆ d) :
    ∫ z, D a b c d z * atPin S t n h c d z.1 ∂π₄ = total S t n h := by
  have hc := continuous_slab μS (wilsonLayer_continuous C t S) (n + 2)
  have hp := slab_pos μS (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) (n + 2)
  have hi := atPin_cont S t n hh c d
  have hk := atPin_known S t n hh c d
  have hw : Continuous W := density_cont hc
  have hw' : ∀ p, 0 < W p := density_pos hp
  rw [pair_test hw hw' ha hb hi hk,← view_test hw hi hk]
  unfold total
  rw [← viewed_total (tested_cont S t n hh) c d]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [atPin_formula S t n hh]
  exact mul_div_cancel₀ _ (viewed_pos
    hw hw' c d p).ne'

theorem directCorners (hh : Continuous h) {a b c d : E} (ha : a ⊆ c) (hb : b ⊆ d) :
    ∫ z, D a b c d z * atPin S t n h c d (exchange a b z).1 ∂π₄ = total S t n h := by
  have hc := continuous_slab μS (wilsonLayer_continuous C t S) (n + 2)
  have hp := slab_pos μS (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) (n + 2)
  have he := exchange_int a b (f := fun z ↦ D a b c d z * atPin S t n h c d z.1)
    ((joint_cont (density_cont hc) (density_pos hp) a b c d).mul
      ((atPin_cont S t n hh c d).comp continuous_fst))
  simp only [joint_symm] at he
  exact he.trans (atPin_integral S t n hh ha hb)

def inside (h : Ω₂ → ℝ) (a b c d : E) (z : Ω₂) (r s : ℝ) :=
  mean π₆ (tiltAt (tiltAt (field S t n c d z.1) (leftChange S t a c z) r)
    (rightChange S t b d z) s) (fun y ↦ h y.2)

def majorant (h : Ω₂ → ℝ) (a b c d : E) (z : Ω₂) :=
  Real.exp (48 * |t|) * (atPin S t n h c d z.1 + atPin S t n h c d (exchange a b z).1)

theorem atPin_nonneg (hp : ∀ v, 0 ≤ h v) (c d : E) (p : Ω) :
    0 ≤ atPin S t n h c d p := mean_nn π₆ (field_cont S t n c d p) (fun y ↦ hp y.2)

theorem majorant_nn (hp : ∀ v, 0 ≤ h v) (a b c d : E) (z : Ω₂) :
    0 ≤ majorant S t n h a b c d z :=
  mul_nonneg (Real.exp_pos _).le
    (add_nonneg (atPin_nonneg S t n hp _ _ _) (atPin_nonneg S t n hp _ _ _))

theorem majorant_cont (hh : Continuous h) (a b c d : E) :
    Continuous (majorant S t n h a b c d) := by
  have hc := atPin_cont S t n hh c d
  exact continuous_const.mul ((hc.comp continuous_fst).add
    (hc.comp (continuous_fst.comp (exchange_cont a b))))

theorem majorant_total (hh : Continuous h) {a b c d : E} (ha : a ⊆ c) (hb : b ⊆ d) :
    (∫ z, D a b c d z * majorant S t n h a b c d z ∂π₄) =
      2 * Real.exp (48 * |t|) * total S t n h := by
  have hc := continuous_slab μS (wilsonLayer_continuous C t S) (n + 2)
  have hp := slab_pos μS (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) (n + 2)
  have hd : Continuous (D a b c d) := joint_cont (density_cont hc) (density_pos hp) a b c d
  have hk := atPin_cont S t n hh c d
  have hi : Integrable (fun z ↦ D a b c d z * atPin S t n h c d z.1) π₄ :=
    cInt (hd.mul (hk.comp continuous_fst))
  have hj : Integrable (fun z ↦ D a b c d z * atPin S t n h c d (exchange a b z).1) π₄ :=
    cInt (hd.mul (hk.comp (continuous_fst.comp (exchange_cont a b))))
  unfold majorant
  simp_rw [mul_left_comm (D a b c d _) (Real.exp _),mul_add (D a b c d _)]
  rw [integral_const_mul,integral_add hi hj,atPin_integral S t n hh ha hb,
    directCorners S t n hh ha hb]
  ring

theorem all_tilts (hh : Continuous h) (hp : ∀ v, 0 ≤ h v)
    (a b : E) (i j : Z) (z : Ω₂) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    inside S t n h (a.erase i) (b.erase j) (insert i a) (insert j b) z r s ≤
      majorant S t n h (a.erase i) (b.erase j) (insert i a) (insert j b) z := by
  let A := a.erase i
  let U := b.erase j
  let c := insert i a
  let d := insert j b
  let u := leftChange S t A c z
  let v := rightChange S t U d z
  let f := field S t n c d
  have hu : Continuous u := (left_cont S t c _).sub (left_cont S t c _)
  have hv : Continuous v := (right_cont S t d _).sub (right_cont S t d _)
  have h₀ : (fun y ↦ f z.1 y + v y + u y) = f (exchange A U z).1 := by
    funext y
    dsimp only [f,v,u,field,leftChange,rightChange,exchange,splice]
    ring
  have hf : Continuous (f z.1) := field_cont S t n c d z.1
  have hw : Continuous (fun y : Y ↦ h y.2) := hh.comp continuous_snd
  have ht : (0 : ℝ) ≤ 24 * |t| := by positivity
  have hx : 48 * |t| = 2 * (24 * |t|) := by ring
  have h₁ : ∀ y, |u y| ≤ 24 * |t| := left_bound S t i a z
  have h₂ : ∀ y, |v y| ≤ 24 * |t| := right_bound S t j b z
  unfold majorant
  rw [hx]
  rcases le_total (r + s) 1 with hl|hl
  · refine (interpolate_left π₆ hf hu hv hw (fun y ↦ hp y.2) ht h₁ h₂ hr.1 hs.1 hl).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (atPin_nonneg S t n hp _ _ _)) (Real.exp_pos _).le
  · have he := interpolate_right π₆ hf hu hv hw (fun y ↦ hp y.2) ht h₁ h₂ hr.2 hs.2 hl
    rw [h₀] at he
    exact he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (atPin_nonneg S t n hp _ _ _)) (Real.exp_pos _).le)

theorem pin_exception (hh : Continuous h) (hp : ∀ v, 0 ≤ h v)
    (a b : E) (i j : Z) {F : Set Ω₂} (hF : MeasurableSet F) (q : ℝ)
    (ht : ∀ z ∈ F, ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc (0 : ℝ) 1,
      q ≤ inside S t n h (a.erase i) (b.erase j) (insert i a) (insert j b) z r s) :
    q * (∫ z in F, D (a.erase i) (b.erase j) (insert i a) (insert j b) z ∂π₄) ≤
      2 * Real.exp (48 * |t|) * total S t n h := by
  let f := D (a.erase i) (b.erase j) (insert i a) (insert j b)
  let g := majorant S t n h (a.erase i) (b.erase j) (insert i a) (insert j b)
  have hc := continuous_slab μS (wilsonLayer_continuous C t S) (n + 2)
  have hj := slab_pos μS (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) (n + 2)
  have hf : Continuous f := joint_cont (density_cont hc) (density_pos hj) _ _ _ _
  have hn (z) : 0 ≤ f z := (joint_pos (density_cont hc) (density_pos hj) _ _ _ _ z).le
  have hg : Continuous g := majorant_cont S t n hh _ _ _ _
  rw [← majorant_total S t n hh (inter_link a i) (inter_link b j),← integral_indicator hF,
    ← integral_const_mul]
  have hl : Integrable (F.indicator f) π₄ := (cInt hf).indicator hF
  refine integral_mono (hl.const_mul q) (cInt (hf.mul hg)) fun z ↦ ?_
  change q * F.indicator f z ≤ f z * g z
  by_cases hz : z ∈ F
  · obtain ⟨r,hr,s,hs,he⟩ := ht z hz
    rw [Set.indicator_of_mem hz,mul_comm q]
    exact mul_le_mul_of_nonneg_left (he.trans (all_tilts S t n hh hp a b i j z hr hs)) (hn z)
  · rw [Set.indicator_of_notMem hz,mul_zero]
    exact mul_nonneg (hn z) (majorant_nn S t n hp _ _ _ _ z)

end Aperanton.AveragingPinnedWilsonTiltsAgainstTheOriginalInteriorLaw4D
