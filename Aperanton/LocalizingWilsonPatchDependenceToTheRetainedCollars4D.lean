import Aperanton.AdditivityOfTheWilsonEffectiveActionAcrossSeparatedRegions4D

/-!
# Localizing the dependence of Wilson patches to the retained collars

Fix only the retained links on the union of the collars. Draw two
conditionally independent fields and exchange their interiors. The
action comparison controls the change of law. The graft comparison
controls the observations of the fine Wilson links. Both copies
have the actual Wilson marginal when the collar is integrated out.

The conditional densities below are normalized explicitly by the
positive pinned mass. The error is integrated against the actual
retained law, including the exceptional fields.

Write C for the collar links. The two independent draws condition on
the same C, so their unconditioned law can have covariance. The first
conclusion, every_interval, bounds the expectation of the L¹ distance
between the joint fine observation law given C and the product of the
two observation laws given C by 7 · 2^(-j²) + 6 · exp(-j²). This holds
for every coupling in each sufficiently late band, on the comparison
boxes, with any dispersed family and any subset of the other cut.

The second conclusion, transfer, compares the full opposite-cut L¹
distance to the sum of the lost sign information and the L¹ norm of
the covariance of the two conditional densities as C varies. The
first conclusion controls the error. The last theorem identifies the
bound on this sum that is equivalent, with an existential choice of
one base multiplier, to the late-interval trace condition.
-/

noncomputable section

open MeasureTheory Filter Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Config)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D (spatial)
open Aperanton.InformationOfSeparatedPatchesAgainstTheOppositeWilsonCut4D (margin decay)
open Aperanton.TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D (card_space)
open Aperanton.SeparatedPatchComparisonOnTheActualHalfAndFullWilsonBoxes4D
  (upper appropriate dispersed patches works every_band)
open Aperanton.NormalizedPinLawsUnderGraftingOfIndependentWilsonFields4D
  (pins pins_cont pins_sees pins_integral cost graft graft_cont distance distance_cont
   distance_le distance_trivial prior prior_cont prior_pos prior_discard prior_total
   mean mean_upper mean_estimate normalized_deficit)
open Aperanton.AdditivityOfTheWilsonEffectiveActionAcrossSeparatedRegions4D
  (pinned pinned_cont pinned_mass_pos mass left assemble assemble_cont exchange_assembled
   assemble_collars integrate_on_collars integrate_mass cross_ratio)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)

namespace Aperanton.LocalizingWilsonPatchDependenceToTheRetainedCollars4D

set_option synthInstance.maxSize 512

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Average

variable {X P : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  [TopologicalSpace P] [CompactSpace P] [SecondCountableTopology P]
  [MeasurableSpace P] [BorelSpace P] (π : Measure P) [IsFiniteMeasure π]

def avg (w f : X → ℝ) := ∫ x, w x * f x ∂μ

variable {w f g : X → ℝ}

omit [SecondCountableTopology X] in
theorem avg_mono (hw : Continuous w) (hp : ∀ x, 0 ≤ w x)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x, f x ≤ g x) :
    avg μ w f ≤ avg μ w g :=
  integral_mono (cInt (hw.mul hf)) (cInt (hw.mul hg))
    (fun x ↦ mul_le_mul_of_nonneg_left (h x) (hp x))

omit [SecondCountableTopology X] [CompactSpace X] [BorelSpace X] [TopologicalSpace X]
  [IsFiniteMeasure μ] in
theorem avg_const (hm : (∫ x, w x ∂μ) = 1) (c : ℝ) :
    avg μ w (fun _ ↦ c) = c := by rw [avg,integral_mul_const,hm,one_mul]

omit [SecondCountableTopology X] in
theorem avg_cont {D : Type} [TopologicalSpace D] [FirstCountableTopology D] [CompactSpace D]
    (hw : Continuous w) {F : X → D → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun p ↦ avg μ w fun x ↦ F x p) :=
  continuous_integral_compact μ (fun p x ↦ w x * F x p)
    ((hw.comp continuous_snd).mul (hF.comp continuous_swap))

theorem avg_dist (hw : Continuous w) (hp : ∀ x, 0 ≤ w x) {F G : X → P → ℝ}
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G)) :
    (∫ p, |avg μ w (fun x ↦ F x p) - avg μ w (fun x ↦ G x p)| ∂π) ≤
      avg μ w (fun x ↦ ∫ p, |F x p - G x p| ∂π) := by
  have hc : Continuous (fun t : X × P ↦ w t.1 * |F t.1 t.2 - G t.1 t.2|) :=
    (hw.comp continuous_fst).mul (hf.sub hg).abs
  have hi : Continuous (fun p ↦ ∫ x, w x * |F x p - G x p| ∂μ) :=
    continuous_integral_compact μ (fun p x ↦ w x * |F x p - G x p|) (hc.comp continuous_swap)
  have hj := ((avg_cont μ hw hf).sub (avg_cont μ hw hg)).abs
  unfold avg
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (by exact cInt hc)]
  refine integral_mono (cInt hj) (cInt hi) fun p ↦ ?_
  have h₁ : Continuous (fun x ↦ F x p) := hf.comp (continuous_id.prodMk continuous_const)
  have h₂ : Continuous (fun x ↦ G x p) := hg.comp (continuous_id.prodMk continuous_const)
  have i₁ : Integrable (fun x ↦ w x * F x p) μ := cInt (hw.mul h₁)
  have i₂ : Integrable (fun x ↦ w x * G x p) μ := cInt (hw.mul h₂)
  rw [← integral_sub i₁ i₂]
  simpa only [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (hp _)] using
    (norm_integral_le_integral_norm (μ := μ) (fun x ↦ w x * F x p - w x * G x p))

theorem avg_mass (hw : Continuous w) (hm : (∫ x, w x ∂μ) = 1)
    {F : X → P → ℝ} (hf : Continuous (Function.uncurry F))
    (h : ∀ x, (∫ p, F x p ∂π) = 1) :
    (∫ p, avg μ w (fun x ↦ F x p) ∂π) = 1 := by
  have hc : Continuous (fun t : P × X ↦ w t.2 * F t.2 t.1) :=
    (hw.comp continuous_snd).mul (hf.comp continuous_swap)
  unfold avg
  rw [integral_integral_swap (by exact cInt hc)]
  simp only [integral_const_mul,h,mul_one,hm]

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem envelope {D : Set X} (hD : Dᶜ.Nonempty)
    {F : X → X → ℝ} (hf : Continuous (Function.uncurry F)) (ht : ∀ x y, F x y ≤ 2)
    {δ : ℝ} (h : ∀ x ∉ D, ∀ y ∉ D, F x y ≤ δ) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ y, g y ≤ 2) ∧ (∀ y ∉ D, g y ≤ δ) ∧
      ∀ x ∉ D, ∀ y, F x y ≤ g y := by
  let T := closure Dᶜ
  let g y := sSup ((fun x ↦ F x y) '' T)
  have hc : IsCompact T := isClosed_closure.isCompact
  have hi : Continuous g := hc.continuous_sSup (f := fun y x ↦ F x y) (hf.comp continuous_swap)
  have ne : T.Nonempty := hD.mono subset_closure
  have hc' (y) : Continuous (fun x ↦ F x y) := hf.comp (continuous_id.prodMk continuous_const)
  refine ⟨g,hi,fun y ↦ csSup_le (ne.image _) ?_,fun y hy ↦ csSup_le (ne.image _) ?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ht x y
  · rintro _ ⟨x,hx,rfl⟩
    exact closure_minimal (fun u hu ↦ h u hu y hy)
      (isClosed_le (hc' y) continuous_const) hx
  · intro x hx y
    exact le_csSup (hc.bddAbove_image (hc' y).continuousOn)
      (Set.mem_image_of_mem _ (subset_closure hx))

end Average

local notation "G" => SU2Group
variable (m j : ℕ) (β : ℝ)
local notation "E" => Finset (Link3D (spatial m))
local notation "Y" => (Link4D (upper m) → SU2Group)
local notation "ν" => linkHaar4D G (upper m)
local notation "B" => (Y × Y)
local notation "λ₂" => (Measure.prod ν ν)
local notation "λ₄" => (Measure.prod λ₂ λ₂)
local notation "Ω" => (Config (spatial m) × Config (spatial m))
local notation "μS" => sliceHaar3D G (spatial m)
local notation "π₂" => Measure.prod μS μS
variable (q : Finset (Link3D (spatial m)))

def field (V : Y) (p : B) : Y := assemble m j q V p.1 p.2

def partition (V : Y) : ℝ := mass ν (pinned m j β q V)

def weight (V : Y) (p : B) : ℝ := prior m β (field m j q V p) / partition m j β q V

/-- Conditional average of a retained observable, given only the collars. -/
def cond (V : Y) (f : Y → ℝ) := avg λ₂ (weight m j β q V) (fun p ↦ f (field m j q V p))

theorem field_cont : Continuous (Function.uncurry (field m j q)) := by
  classical
  refine continuous_pi fun e ↦ ?_
  simp only [field,Function.uncurry,assemble,graft,
    StabilityUnderSimultaneousInteriorAndExteriorWilsonReplacements4D.replaceOn]
  split_ifs
  · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_apply _).comp continuous_fst
  exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)

theorem field_reset (V : Y) (x y : B) :
    field m j q (field m j q V x) y = field m j q V y := by
  funext e
  simp only [field,assemble,graft,
    StabilityUnderSimultaneousInteriorAndExteriorWilsonReplacements4D.replaceOn]
  split_ifs <;> rfl

theorem partition_eq (V : Y) :
    partition m j β q V = ∫ p, prior m β (field m j q V p) ∂λ₂ := by
  have hi : Integrable (fun p ↦ prior m β (field m j q V p)) λ₂ :=
    cInt (pinned_cont m j β q V)
  exact (integral_prod _ hi).symm

theorem partition_pos (V : Y) : 0 < partition m j β q V := pinned_mass_pos m j β q V

theorem partition_cont : Continuous (partition m j β q) := by
  simp_rw [show partition m j β q =
    fun V ↦ ∫ p, prior m β (field m j q V p) ∂λ₂ from funext (partition_eq m j β q)]
  exact continuous_integral_compact λ₂ (fun V p ↦ prior m β (field m j q V p))
    ((prior_cont m β).comp (field_cont m j q))

theorem weight_cont : Continuous (Function.uncurry (weight m j β q)) :=
  ((prior_cont m β).comp (field_cont m j q)).div
    ((partition_cont m j β q).comp continuous_fst) fun _ ↦ (partition_pos m j β q _).ne'

theorem weight_pos (V : Y) (p : B) : 0 < weight m j β q V p :=
  div_pos (prior_pos m β _) (partition_pos m j β q V)

theorem weight_total (V : Y) : (∫ p, weight m j β q V p ∂λ₂) = 1 := by
  simp only [weight,integral_div,← partition_eq,div_self (partition_pos m j β q V).ne']

theorem weight_at (V : Y) : Continuous (weight m j β q V) :=
  ((prior_cont m β).comp (assemble_cont m j q V)).div_const _

theorem cond_reset (f : Y → ℝ) (V : Y) (p : B) :
    cond m j β q (field m j q V p) f = cond m j β q V f := by
  simp only [cond,avg,weight,partition_eq,field_reset]

theorem cond_cont {f : Y → ℝ} (hf : Continuous f) :
    Continuous (fun V ↦ cond m j β q V f) :=
  continuous_integral_compact λ₂ (fun V p ↦ weight m j β q V p * f (field m j q V p))
    ((weight_cont m j β q).mul (hf.comp (field_cont m j q)))

theorem cond_const (V : Y) (c : ℝ) : cond m j β q V (fun _ ↦ c) = c :=
  avg_const λ₂ (weight_total m j β q V) c

theorem cond_mono (V : Y) {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ≤ g x) : cond m j β q V f ≤ cond m j β q V g :=
  avg_mono λ₂ (weight_at m j β q V) (fun _ ↦ (weight_pos m j β q V _).le)
    (hf.comp (assemble_cont m j q V)) (hg.comp (assemble_cont m j q V)) (fun _ ↦ h _)

theorem cond_upper (V : Y) {f : Y → ℝ} (hf : Continuous f) {c : ℝ} (h : ∀ x, f x ≤ c) :
    cond m j β q V f ≤ c :=
  (cond_mono m j β q V hf continuous_const h).trans_eq (cond_const m j β q V c)

theorem cond_integral {f : Y → ℝ} (hf : Continuous f) (V : Y) :
    partition m j β q V * cond m j β q V f =
      mass ν (fun x y ↦ pinned m j β q V x y * f (assemble m j q V x y)) := by
  have hi : Integrable (fun p ↦ partition m j β q V *
      (weight m j β q V p * f (field m j q V p))) λ₂ :=
    cInt (continuous_const.mul ((weight_at m j β q V).mul (hf.comp (assemble_cont m j q V))))
  rw [cond,avg,← integral_const_mul,integral_prod _ hi]
  simp only [weight,← mul_assoc,mul_div_cancel₀ _ (partition_pos m j β q V).ne']
  rfl

theorem mean_cond {f : Y → ℝ} (hf : Continuous f) :
    mean m β (fun V ↦ cond m j β q V f) = mean m β f := by
  have h₁ := integrate_mass m j β q (cond_cont m j β q hf)
    (fun V x y ↦ cond_reset m j β q f V (x,y))
  have h₂ := integrate_on_collars m j β q hf
    (g := fun _ ↦ 1) continuous_const (by intros; rfl)
  simp only [mul_one] at h₂
  unfold mean
  rw [← h₁,← h₂]
  exact integral_congr_ae (ae_of_all _ (cond_integral m j β q hf))

theorem cond_pair_cont {f : Y → Y → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun V ↦ cond m j β q V (f V)) :=
  continuous_integral_compact λ₂ (fun V p ↦ weight m j β q V p * f V (field m j q V p))
    ((weight_cont m j β q).mul (hf.comp (continuous_fst.prodMk (field_cont m j q))))

theorem avg_nonneg (V : Y) {f : Y → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ cond m j β q V f :=
  integral_nonneg fun _ ↦ mul_nonneg (weight_pos m j β q V _).le (h _)

def pairWeight (V : Y) (p : B × B) := weight m j β q V p.1 * weight m j β q V p.2

def twice (V : Y) (f : Y → Y → ℝ) :=
  avg λ₄ (pairWeight m j β q V) fun p ↦ f (field m j q V p.1) (field m j q V p.2)

theorem pairWeight_cont (V : Y) : Continuous (pairWeight m j β q V) :=
  ((weight_at m j β q V).comp continuous_fst).mul ((weight_at m j β q V).comp continuous_snd)

theorem pw_pos (V : Y) (p : B × B) : 0 < pairWeight m j β q V p :=
  mul_pos (weight_pos m j β q V p.1) (weight_pos m j β q V p.2)

theorem pw_total (V : Y) : (∫ p, pairWeight m j β q V p ∂λ₄) = 1 := by
  rw [integral_prod _ (cInt (pairWeight_cont m j β q V))]
  simp only [pairWeight,integral_const_mul,weight_total,mul_one]

theorem twice_cont {f : Y → Y → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun V ↦ twice m j β q V f) := by
  have h₁ : Continuous (fun p : Y × (B × B) ↦ (p.1,p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have h₂ : Continuous (fun p : Y × (B × B) ↦ (p.1,p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  refine continuous_integral_compact λ₄
    (fun V p ↦ pairWeight m j β q V p * f (field m j q V p.1) (field m j q V p.2)) ?_
  exact (((weight_cont m j β q).comp h₁).mul ((weight_cont m j β q).comp h₂)).mul
    (hf.comp (((field_cont m j q).comp h₁).prodMk ((field_cont m j q).comp h₂)))

theorem twice_eq (V : Y) {f : Y → Y → ℝ} (hf : Continuous (Function.uncurry f)) :
    twice m j β q V f = cond m j β q V (fun U ↦ cond m j β q U (f U)) := by
  have hc : Continuous (fun p : B × B ↦
      pairWeight m j β q V p * f (field m j q V p.1) (field m j q V p.2)) :=
    (pairWeight_cont m j β q V).mul (hf.comp (((assemble_cont m j q V).comp continuous_fst).prodMk
      ((assemble_cont m j q V).comp continuous_snd)))
  rw [twice,avg,integral_prod _ (cInt hc)]
  change _ = ∫ p, weight m j β q V p *
    cond m j β q (field m j q V p) (f (field m j q V p)) ∂λ₂
  simp only [cond_reset]
  simp only [cond,avg,← integral_const_mul,pairWeight,mul_assoc]

/-- The two draws can share a collar. Their marginals each charge the exceptional set
by at most τ. -/
theorem twice_mean_bound {f : Y → Y → ℝ} (hf : Continuous (Function.uncurry f))
    (ht : ∀ x y, f x y ≤ 2) {δ τ : ℝ} (hd : 0 ≤ δ) (hs : τ < 1)
    {D : Set Y} (hD : MeasurableSet D) (he : (∫ V in D, prior m β V ∂ν) ≤ τ)
    (h : ∀ x ∉ D, ∀ y ∉ D, f x y ≤ δ) :
    mean m β (fun V ↦ twice m j β q V f) ≤ δ + 4 * τ := by
  have hne : Dᶜ.Nonempty := by
    by_contra h₀
    have h₁ : D = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      by_contra hx
      exact h₀ ⟨x,hx⟩
    rw [h₁,setIntegral_univ,prior_total] at he
    exact hs.not_ge he
  obtain ⟨g,hg,hg₂,hg₁,hg₀⟩ := envelope hne hf ht h
  let G₀ V := max 0 (g V)
  have hc : Continuous G₀ := continuous_const.max hg
  have ha : mean m β G₀ ≤ δ + 2 * τ :=
    mean_estimate m hc (fun V ↦ max_le (by norm_num) (hg₂ V)) hd hD he
      (fun V hV ↦ max_le hd (hg₁ V hV))
  have h₀ (V : Y) : 0 ≤ cond m j β q V G₀ :=
    avg_nonneg m j β q V (fun _ ↦ le_max_left _ _)
  have hv (V : Y) : Continuous (f V) := hf.comp (continuous_const.prodMk continuous_id)
  let d V := cond m j β q V (f V) - cond m j β q V G₀
  have h₁ : Continuous d := (cond_pair_cont m j β q hf).sub (cond_cont m j β q hc)
  have h₂ (V : Y) : d V ≤ 2 :=
    (sub_le_self _ (h₀ V)).trans (cond_upper m j β q V (hv V) (ht V))
  have h₃ (V : Y) (hV : V ∉ D) : d V ≤ 0 :=
    sub_nonpos.mpr (cond_mono m j β q V (hv V) hc
      (fun y ↦ (hg₀ V hV y).trans (le_max_right _ _)))
  have hh := mean_estimate (β := β) m h₁ h₂ le_rfl hD he h₃
  have hi : Integrable (fun V ↦ prior m β V * cond m j β q V (f V)) ν :=
    cInt ((prior_cont m β).mul (cond_pair_cont m j β q hf))
  have hk : Integrable (fun V ↦ prior m β V * cond m j β q V G₀) ν :=
    cInt ((prior_cont m β).mul (cond_cont m j β q hc))
  simp only [mean,d,mul_sub,integral_sub hi hk] at hh
  simp_rw [twice_eq m j β q _ hf]
  rw [mean_cond m j β q (cond_pair_cont m j β q hf)]
  have heq := mean_cond m j β q hc
  unfold mean at heq ha ⊢
  linarith only [ha,hh,heq]

def swapOuter (p : B × B) : B × B := ((p.1.1,p.2.2),(p.2.1,p.1.2))

theorem swap_cont : Continuous (swapOuter m) := by
  unfold swapOuter
  fun_prop

/-- The product Haar measure is preserved by exchanging the exterior coordinates. -/
theorem swap_preserves {f : B × B → ℝ} (hf : Continuous f) :
    (∫ p, f (swapOuter m p) ∂λ₄) = ∫ p, f p ∂λ₄ := by
  let _ : (ν).IsMulLeftInvariant := by unfold linkHaar4D; infer_instance
  let _ : (ν).IsMulRightInvariant := by unfold linkHaar4D; infer_instance
  let _ : (λ₂).IsMulLeftInvariant := inferInstance
  let _ : (λ₂).IsMulRightInvariant := inferInstance
  let _ : (λ₄).IsMulLeftInvariant := inferInstance
  let _ : (λ₄).IsMulRightInvariant := inferInstance
  have he (t : B × B) : (∫ p, f (t * swapOuter m p) ∂λ₄) =
      ∫ p, f (swapOuter m p) ∂λ₄ :=
    integral_mul_left_eq_self (fun p ↦ f (swapOuter m p)) (swapOuter m t)
  have hi : Integrable (fun z : (B × B) × (B × B) ↦ f (z.1 * swapOuter m z.2))
      (Measure.prod λ₄ λ₄) :=
    cInt (hf.comp (continuous_fst.mul ((swap_cont m).comp continuous_snd)))
  have hh := integral_integral_swap (f := fun t p ↦ f (t * swapOuter m p))
    hi
  simp only [he,integral_mul_right_eq_self f,integral_const,probReal_univ,one_smul] at hh
  exact hh

def toll (j : ℕ) (a : ℕ) : ℝ := a * (8 * cost j)

theorem swap_weight (V : Y) (hj : 3 ≤ j) (hv : appropriate m j β V)
    (hd : dispersed m j q) (p : B × B) :
    (1 - toll j q.card) * pairWeight m j β q V p ≤
      pairWeight m j β q V (swapOuter m p) := by
  have h := (cross_ratio m hj hv hd
    (assemble_collars m j q V p.1.1 p.1.2) (assemble_collars m j q V p.2.1 p.2.2)).1
  rw [exchange_assembled,exchange_assembled] at h
  have hh : 1 - toll j q.card ≤ Real.exp (-toll j q.card) := by
    linarith only [Real.add_one_le_exp (-toll j q.card)]
  refine (mul_le_mul_of_nonneg_right hh (pw_pos m j β q V p).le).trans ?_
  unfold pairWeight weight
  rw [div_mul_div_comm,div_mul_div_comm,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (mul_self_nonneg _)

theorem graft_swap (V : Y) (p : B × B) :
    graft m j q (field m j q V p.1) (field m j q V p.2) =
      field m j q V (swapOuter m p).1 :=
  exchange_assembled m j q V p.1.1 p.1.2 p.2.1 p.2.2

theorem twice_graft (V : Y) (hj : 3 ≤ j) (hv : appropriate m j β V)
    (hd : dispersed m j q) {f : Y → ℝ} (hf : Continuous f) (hp : ∀ U, 0 ≤ f U) :
    (1 - toll j q.card) * cond m j β q V f ≤
      twice m j β q V (fun U W ↦ f (graft m j q U W)) := by
  have he : cond m j β q V f = twice m j β q V (fun U _ ↦ f U) := by
    rw [twice_eq m j β q V (f := fun U _ ↦ f U) (hf.comp continuous_fst)]
    simp only [cond_const]
  rw [he]
  let F (p : B × B) := pairWeight m j β q V p * f (field m j q V p.1)
  have hF : Continuous F :=
    (pairWeight_cont m j β q V).mul (hf.comp ((assemble_cont m j q V).comp continuous_fst))
  have hG : Continuous (fun p : B × B ↦ pairWeight m j β q V p *
      f (graft m j q (field m j q V p.1) (field m j q V p.2))) := by
    simp_rw [graft_swap]
    exact (pairWeight_cont m j β q V).mul (hf.comp ((assemble_cont m j q V).comp
      (continuous_fst.comp (swap_cont m))))
  change (1 - toll j q.card) * (∫ p, F p ∂λ₄) ≤ _
  unfold twice avg
  rw [← integral_const_mul,← swap_preserves m hG]
  refine integral_mono ((cInt hF).const_mul _) (cInt (hG.comp (swap_cont m))) ?_
  intro p
  change (1 - toll j q.card) * F p ≤ pairWeight m j β q V (swapOuter m p) *
    f (graft m j q (field m j q V (swapOuter m p).1) (field m j q V (swapOuter m p).2))
  unfold F
  rw [graft_swap,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (swap_weight m j β q V hj hv hd p) (hp _)

/-- A density of fine observations with only the coarse collars fixed. -/
def observed (a b : E) (V : Y) (p : Ω) :=
  cond m j β q V fun U ↦ pins m β U a b p

def separated (b : E) (V : Y) (p : Ω) :=
  observed m j β q (patches m j q) ∅ V p * observed m j β q ∅ b V p

def exchanged (b : E) (V : Y) (p : Ω) :=
  twice m j β q V (fun U W ↦ pins m β (graft m j q U W) (patches m j q) b p)

def errorAt (b : E) (V : Y) :=
  ∫ p, |separated m j β q b V p - observed m j β q (patches m j q) b V p| ∂π₂

def price (b : E) (V : Y) :=
  twice m j β q V (fun U W ↦ distance m β j q U W b)

private theorem apply_pair {X D T : Type} [TopologicalSpace X]
    [TopologicalSpace D] [TopologicalSpace T] (u : D → T → ℝ)
    (h : Continuous (fun p : D × T ↦ u p.1 p.2))
    {f : X → D} {g : X → T} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ u (f x) (g x)) :=
  h.comp (hf.prodMk hg)

private theorem pins_pull {X : Type} [TopologicalSpace X] (a b : E)
    {f : X → Y} {g : X → Ω} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ pins m β (f x) a b (g x)) :=
  apply_pair (fun V p ↦ pins m β V a b p) (pins_cont m β a b) hf hg

theorem observed_cont (a b : E) : Continuous (Function.uncurry (observed m j β q a b)) := by
  refine continuous_integral_compact λ₂
    (fun (x : Y × Ω) y ↦ weight m j β q x.1 y * pins m β (field m j q x.1 y) a b x.2) ?_
  have hc : Continuous (fun p : (Y × Ω) × B ↦ (p.1.1,p.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  exact ((weight_cont m j β q).comp hc).mul (pins_pull m β a b
    (f := fun p : (Y × Ω) × B ↦ field m j q p.1.1 p.2) (g := fun p ↦ p.1.2)
    ((field_cont m j q).comp hc) (continuous_snd.comp continuous_fst))

theorem obs_cont (a b : E) (V : Y) : Continuous (observed m j β q a b V) := by
  refine avg_cont λ₂ (weight_at m j β q V) (F := fun x p ↦ pins m β (field m j q V x) a b p) ?_
  exact pins_pull m β a b (f := fun p : B × Ω ↦ field m j q V p.1)
    ((assemble_cont m j q V).comp continuous_fst) continuous_snd

theorem obs_total (a b : E) (V : Y) :
    (∫ p, observed m j β q a b V p ∂π₂) = 1 := by
  refine avg_mass λ₂ π₂ (weight_at m j β q V) (weight_total m j β q V)
    (F := fun x p ↦ pins m β (field m j q V x) a b p) ?_ (fun x ↦ pins_integral m β _ a b)
  exact pins_pull m β a b (f := fun p : B × Ω ↦ field m j q V p.1)
    ((assemble_cont m j q V).comp continuous_fst) continuous_snd

theorem obs_pos (a b : E) (V : Y) (p : Ω) : 0 ≤ observed m j β q a b V p :=
  avg_nonneg m j β q V (fun U ↦ (pins_sees m β U a b).2.1 p)

theorem separated_eq (b : E) (V : Y) (p : Ω) :
    separated m j β q b V p = twice m j β q V
      (fun U W ↦ pins m β U (patches m j q) ∅ p * pins m β W ∅ b p) := by
  unfold separated observed cond twice avg
  rw [← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ (fun x ↦ ?_))
  exact mul_mul_mul_comm _ _ _ _

theorem error_cont (b : E) : Continuous (errorAt m j β q b) :=
  continuous_integral_compact π₂
    (fun V p ↦ |separated m j β q b V p - observed m j β q (patches m j q) b V p|)
    ((((observed_cont m j β q (patches m j q) ∅).mul (observed_cont m j β q ∅ b)).sub
      (observed_cont m j β q (patches m j q) b)).abs)

theorem price_cont (b : E) : Continuous (price m j β q b) :=
  twice_cont m j β q (f := fun U W ↦ distance m β j q U W b) (distance_cont m β j q b)

def two (V : Y) (x : B × B) :=
  (field m j q V x.1,field m j q V x.2)

theorem two_cont (V : Y) : Continuous (two m j q V) :=
  ((assemble_cont m j q V).comp continuous_fst).prodMk
    ((assemble_cont m j q V).comp continuous_snd)

theorem swapped_pins_cont (b : E) (V : Y) : Continuous (fun x : (B × B) × Ω ↦
    pins m β (graft m j q (two m j q V x.1).1 (two m j q V x.1).2) (patches m j q) b x.2) :=
  pins_pull m β (patches m j q) b (f := fun x : (B × B) × Ω ↦
    graft m j q (two m j q V x.1).1 (two m j q V x.1).2)
    (((graft_cont m j q).comp (two_cont m j q V)).comp continuous_fst) continuous_snd

theorem exch_cont (b : E) (V : Y) : Continuous (exchanged m j β q b V) :=
  avg_cont λ₄ (pairWeight_cont m j β q V)
    (F := fun x p ↦ pins m β (graft m j q (two m j q V x).1
      (two m j q V x).2) (patches m j q) b p) (swapped_pins_cont m j β q b V)

theorem exch_total (b : E) (V : Y) : (∫ p, exchanged m j β q b V p ∂π₂) = 1 :=
  avg_mass λ₄ π₂ (pairWeight_cont m j β q V) (pw_total m j β q V)
    (F := fun x p ↦ pins m β (graft m j q (two m j q V x).1
      (two m j q V x).2) (patches m j q) b p) (swapped_pins_cont m j β q b V)
    (fun _ ↦ pins_integral m β _ _ _)

theorem error_exchanged (b : E) (V : Y) :
    (∫ p, |separated m j β q b V p - exchanged m j β q b V p| ∂π₂) ≤
      price m j β q b V := by
  simp_rw [separated_eq]
  refine avg_dist λ₄ π₂ (pairWeight_cont m j β q V) (fun x ↦ (pw_pos m j β q V x).le)
    (F := fun x p ↦ pins m β (two m j q V x).1 (patches m j q) ∅ p *
      pins m β (two m j q V x).2 ∅ b p)
    («G» := fun x p ↦ pins m β (graft m j q (two m j q V x).1
      (two m j q V x).2) (patches m j q) b p) ?_ (swapped_pins_cont m j β q b V)
  have hc : Continuous (fun p : (B × B) × Ω ↦ two m j q V p.1) :=
    (two_cont m j q V).comp continuous_fst
  exact (pins_pull m β (patches m j q) ∅ (f := fun p : (B × B) × Ω ↦ (two m j q V p.1).1)
    (continuous_fst.comp hc) continuous_snd).mul
    (pins_pull m β ∅ b (f := fun p : (B × B) × Ω ↦ (two m j q V p.1).2)
      (continuous_snd.comp hc) continuous_snd)

theorem subtract_price (b : E) (V : Y) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ p, (1 - δ) * observed m j β q (patches m j q) b V p ≤
      exchanged m j β q b V p) :
    errorAt m j β q b V - price m j β q b V ≤ 2 * δ := by
  have ha := obs_cont m j β q (patches m j q) b V
  have he := exch_cont m j β q b V
  have hs : Continuous (separated m j β q b V) :=
    (obs_cont m j β q (patches m j q) ∅ V).mul (obs_cont m j β q ∅ b V)
  have h₁ := normalized_deficit m ha he (obs_pos m j β q _ b V)
    (obs_total m j β q _ b V) (exch_total m j β q b V) hd h
  have h₂ := error_exchanged m j β q b V
  have hi : Integrable (fun p ↦ |separated m j β q b V p - exchanged m j β q b V p|) π₂ :=
    cInt (hs.sub he).abs
  have hk : Integrable (fun p ↦
      |observed m j β q (patches m j q) b V p - exchanged m j β q b V p|) π₂ :=
    cInt (ha.sub he).abs
  rw [sub_le_iff_le_add',errorAt]
  refine le_trans ?_ (add_le_add h₂ h₁)
  rw [← integral_add hi hk]
  refine integral_mono (cInt (hs.sub ha).abs) (hi.add hk) fun p ↦ ?_
  rw [abs_sub_comm (observed m j β q (patches m j q) b V p)]
  exact abs_sub_le _ _ _

theorem trivial_error (b : E) (V : Y) :
    errorAt m j β q b V - price m j β q b V ≤ 2 := by
  rw [← mul_one (2 : ℝ)]
  refine subtract_price m j β q b V zero_le_one ?_
  intro p
  rw [sub_self,zero_mul]
  exact integral_nonneg fun x ↦ mul_nonneg (pw_pos m j β q V x).le
    ((pins_sees m β _ _ b).2.1 p)

theorem regular_error (b : E) (V : Y) (hj : 3 ≤ j) (hv : appropriate m j β V)
    (hd : dispersed m j q) :
    errorAt m j β q b V - price m j β q b V ≤ 2 * toll j q.card := by
  refine subtract_price m j β q b V (by unfold toll cost; positivity) ?_
  intro p
  refine twice_graft m j β q V hj hv hd (f := fun W ↦ pins m β W (patches m j q) b p)
    ?_ (fun W ↦ (pins_sees m β W _ b).2.1 p)
  exact pins_pull m β (patches m j q) b continuous_id continuous_const

/-- The expected L¹ discrepancy between the joint conditional density of
the two sets of observations and the product of its conditional marginals. -/
def discrepancy (b : E) := mean m β (errorAt m j β q b)

theorem compare (b : E) (hj : 3 ≤ j) (ht : 2 * j ^ 4 < m)
    (hd : dispersed m j q) (hw : works m j β) :
    discrepancy m j β q b ≤ 2 * toll j q.card + 2 * (q.card * (6 * cost j)) +
      6 * Real.exp (- (j : ℝ) ^ 2) := by
  obtain ⟨D,hD,he,hv⟩ := prior_discard m hw
  have hs : Real.exp (- (j : ℝ) ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by
      have : 0 < j := by omega
      positivity))
  have ha := twice_mean_bound m j β q (f := fun U W ↦ distance m β j q U W b)
    (distance_cont m β j q b) (fun U W ↦ distance_trivial m β j q U W b)
    (δ := 2 * (q.card * (6 * cost j))) (by unfold cost; positivity) hs hD.measurableSet he
    (fun U hU W hW ↦ distance_le m hj ht hd (hv U hU) (hv W hW) b)
  change mean m β (price m j β q b) ≤ _ at ha
  have hi := error_cont m j β q b
  have hk := price_cont m j β q b
  have hb := mean_estimate m (f := fun V ↦ errorAt m j β q b V - price m j β q b V)
    (hi.sub hk) (trivial_error m j β q b) (δ := 2 * toll j q.card)
    (by unfold toll cost; positivity) hD.measurableSet he
    (fun V hV ↦ regular_error m j β q b V hj (hv V hV) hd)
  have ie : Integrable (fun V ↦ prior m β V * errorAt m j β q b V) ν :=
    cInt ((prior_cont m β).mul hi)
  have ip : Integrable (fun V ↦ prior m β V * price m j β q b V) ν :=
    cInt ((prior_cont m β).mul hk)
  simp only [mean,mul_sub,integral_sub ie ip] at hb
  unfold discrepancy mean
  unfold mean at ha
  linarith only [ha,hb]

def allowance (j : ℕ) : ℝ := 7 * (1 / 2 : ℝ) ^ (j ^ 2) + 6 * Real.exp (- (j : ℝ) ^ 2)

theorem every_interval (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ β ∈ band j, ∀ m, 2 * (m + 1) = 2 ^ j * M →
      ∀ q, dispersed m j q → ∀ b, discrepancy m j β q b ≤ allowance j := by
  filter_upwards [eventually_ge_atTop 3,every_band M,margin M,decay M]
    with j hj hw ht hc β hβ m hm q hd b
  rw [← hm] at ht
  rw [card_space,← hm,← card_space (2 * (m + 1))] at hc
  have ht' : 2 * j ^ 4 < m := by
    change 2 * j ^ 4 < 2 * (m + 1) / 64 - 1 at ht
    omega
  have hq : (q.card : ℝ) * (4 * cost j) ≤ (1 / 2 : ℝ) ^ (j ^ 2) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ q))
      (by unfold cost; positivity)).trans hc
  refine (compare m j β q b hj ht' hd (hw β hβ m hm)).trans ?_
  unfold toll allowance
  linarith only [hq]

section Original

open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D (wilsonSlab)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D
  (density density_cont density_pos viewed viewed_empty)
open Aperanton.SeparatingConditionalWilsonInformationFromRetainedFieldCovariance4D
  (fixed fixed_cont fixed_pos fixing mix_view independent)
open Aperanton.NormalizedPinLawsUnderGraftingOfIndependentWilsonFields4D (law)
open Aperanton.RetainingWilsonCutInformationAfterDiscardingAnExceptionalSet4D (total total_pos)
open Aperanton.TheRegularRetainedWilsonLawOnEveryLateCutSlab4D (strength)
open Aperanton.ReplicaDecouplingOfSeparatedPatchesUnderTheUnrestrictedWilsonLaw4D
  (original difference)
open Aperanton.AbsoluteDifferenceOfOppositeWilsonCutsAndTheExactColdCriterion4D
  (variation difference_eq)
open Aperanton.ColdPinProbabilityAndTheMeanWilsonBoundaryWave4D
  (normalization_pos slab_cont slab_positive)
open Aperanton.CancellationOfTheSignedWilsonDensityUnderPartialObservation4D (exact_split)
open Aperanton.SeparatedPatchComparisonOnTheActualHalfAndFullWilsonBoxes4D (lower unseen)
open Aperanton.SU2StapledNormalizer4D (chi)

local notation "W" => density (wilsonSlab su2GaugeCarrier β (spatial m) m)
local notation "Z" => NormalizedReplicaIdentityForTheWilsonMeasure4D.mass μS
  (wilsonSlab su2GaugeCarrier β (spatial m) m)
local notation "J" => (fixed (spatial m) m (M := upper m) strength β)

theorem observed_reset (a b : E) (V : Y) (p : B) :
    observed m j β q a b (field m j q V p) = observed m j β q a b V :=
  funext fun _ ↦ cond_reset m j β q _ V p

theorem mean_observed (a b : E) (p : Ω) :
    mean m β (fun V ↦ observed m j β q a b V p) = viewed a b W p / Z := by
  have hc := fixed_cont (spatial m) m (M := upper m) strength β
  have hz : wilsonPartition4D G chi β (lower m) = Z :=
    TwoPinnedWilsonCutsInTheOriginalFourDimensionalHaarIntegral4D.partition (spatial m) m β
  have hp (V : Y) : 0 < total (J V) :=
    total_pos (fixing hc V) (fixed_pos (spatial m) m strength β V)
  have hi : Continuous (fun U ↦ pins m β U a b p) :=
    pins_pull m β a b continuous_id continuous_const
  unfold observed
  rw [mean_cond m j β q hi,mean]
  have he (V : Y) : prior m β V * pins m β V a b p = viewed a b (J V) p / Z := by
    rw [prior,pins,law,hz]
    rw [div_mul_div_comm,mul_comm Z,mul_div_mul_left _ _ (hp V).ne']
  simp_rw [he]
  rw [integral_div,mix_view ν hc,original]

/-- Integrated absolute covariance of the two conditional pin densities over the collars. -/
def residual (b : E) :=
  ∫ p, |mean m β (fun V ↦ separated m j β q b V p) -
    mean m β (fun V ↦ observed m j β q (patches m j q) ∅ V p) *
      mean m β (fun V ↦ observed m j β q ∅ b V p)| ∂π₂

def observedDiff (b : E) :=
  ∫ p, |mean m β (fun V ↦ observed m j β q (patches m j q) b V p) -
    mean m β (fun V ↦ observed m j β q (patches m j q) ∅ V p) *
      mean m β (fun V ↦ observed m j β q ∅ b V p)| ∂π₂

theorem observed_eq (b : E) :
    observedDiff m j β q b = difference (patches m j q) b W / Z := by
  have hz := normalization_pos β m
  have he (p : Ω) : (viewed (patches m j q) b W p / Z -
      viewed (patches m j q) ∅ W p / Z * (viewed ∅ b W p / Z)) =
      (viewed (patches m j q) b W p - independent W ∅ ∅ (patches m j q) b p) / Z := by
    rw [independent,viewed_empty]
    change _ = (_ - _ / Z) / Z
    field_simp
  simp only [observedDiff,difference,mean_observed,he,abs_div,abs_of_pos hz,integral_div]

theorem residual_bound (b : E) :
    |observedDiff m j β q b - residual m j β q b| ≤ discrepancy m j β q b := by
  let a := patches m j q
  let u : Ω → ℝ := fun p ↦ mean m β (fun V ↦ observed m j β q a b V p)
  let v : Ω → ℝ := fun p ↦ mean m β (fun V ↦ separated m j β q b V p)
  let r : Ω → ℝ := fun p ↦ mean m β (fun V ↦ observed m j β q a ∅ V p) *
      mean m β (fun V ↦ observed m j β q ∅ b V p)
  have hx := observed_cont m j β q a ∅
  have hy := observed_cont m j β q ∅ b
  have hc : Continuous (Function.uncurry (separated m j β q b)) := hx.mul hy
  have hu : Continuous u := avg_cont ν (prior_cont m β) (observed_cont m j β q a b)
  have hv : Continuous v := avg_cont ν (prior_cont m β) hc
  have hr : Continuous r :=
    (avg_cont ν (prior_cont m β) hx).mul (avg_cont ν (prior_cont m β) hy)
  have hi : Integrable (fun p ↦ |u p - r p|) π₂ := cInt (hu.sub hr).abs
  have hk : Integrable (fun p ↦ |v p - r p|) π₂ := cInt (hv.sub hr).abs
  have hz : Integrable (fun p ↦ |v p - u p|) π₂ := cInt (hv.sub hu).abs
  have h₁ : (∫ p, |v p - u p| ∂π₂) ≤ discrepancy m j β q b :=
    avg_dist ν π₂ (prior_cont m β) (fun V ↦ (prior_pos m β V).le)
      hc (observed_cont m j β q a b)
  change |(∫ p, |u p - r p| ∂π₂) - ∫ p, |v p - r p| ∂π₂| ≤ _
  rw [abs_sub_comm,← integral_sub hk hi]
  have h₂ : |∫ p, |v p - r p| - |u p - r p| ∂π₂| ≤
      ∫ p, abs (|v p - r p| - |u p - r p|) ∂π₂ := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := π₂) (fun p ↦ |v p - r p| - |u p - r p|)
  refine h₂.trans ((integral_mono (hk.sub' hi).abs hz fun p ↦ ?_).trans h₁)
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le (v p - r p) (u p - r p)

/-- Return from the collar experiment to the two complete cuts of the Wilson measure. -/
theorem transfer :
    |variation β m - (unseen m β (patches m j q) + residual m j β q univ)| ≤
      discrepancy m j β q univ := by
  have hz := normalization_pos β m
  have he := exact_split (density_cont (slab_cont β m)) (density_pos (slab_positive β m))
    (patches m j q)
  rw [difference_eq] at he
  have hv : variation β m = unseen m β (patches m j q) + observedDiff m j β q univ := by
    rw [unseen,observed_eq,← add_div,← he,mul_div_cancel_right₀ _ hz.ne']
  rw [hv,add_sub_add_left_eq_sub]
  exact residual_bound m j β q univ

end Original

open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (lowTrace fixedBoxes_iff_low)
open Aperanton.AbsoluteDifferenceOfOppositeWilsonCutsAndTheExactColdCriterion4D
  (low_of_variation all_precisions)
open Aperanton.SeparatedPatchComparisonOnTheActualHalfAndFullWilsonBoxes4D
  (rate rate_small covers exists_centres unseen)

theorem allowance_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, allowance j < ε := by
  filter_upwards [rate_small (show 0 < ε / 4 by positivity)] with j hj
  unfold rate at hj
  unfold allowance
  linarith only [hj,Real.exp_pos (- (j : ℝ) ^ 2),
    (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j ^ 2) by positivity)]

def criterion (M : ℕ) : Prop :=
  ∀ᶠ j in atTop, ∃ β ∈ band j, ∃ m, 2 * (m + 1) = 2 ^ j * M ∧
    ∃ q, dispersed m j q ∧ covers m j q ∧
      unseen m β (patches m j q) + residual m j β q univ ≤ 1 / 101

theorem low_of_criterion (M : ℕ) [NeZero M] (h : criterion M) :
    ∀ᶠ j in atTop, ∃ t ∈ band j, lowTrace M j t ≤ 1 + 1 / 94 := by
  apply low_of_variation M
  filter_upwards [h,every_interval M,allowance_small
    (show (0 : ℝ) < 1 / 100 - 1 / 101 by norm_num)] with j hj he ha
  obtain ⟨β,hβ,m,hm,q,hq,_,hc⟩ := hj
  refine ⟨β,hβ,m,hm,?_⟩
  have hh := (transfer m j β q).trans (he β hβ m hm q hq univ)
  linarith only [ha,hc,(abs_le.mp hh).2]

theorem exact_criterion :
    (∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop, ∃ t ∈ band j,
      lowTrace M j t ≤ 1 + 1 / 94) ↔ ∃ M : ℕ, ∃ _hM : NeZero M, criterion M := by
  constructor
  · intro h
    obtain ⟨M,hM,hw⟩ := all_precisions (fixedBoxes_iff_low.mpr h)
      (show (0 : ℝ) < 1 / 202 by norm_num)
    refine ⟨M,hM,?_⟩
    filter_upwards [hw,every_interval M,allowance_small
      (show (0 : ℝ) < 1 / 202 by norm_num)] with j hj he ha
    obtain ⟨β,hβ,m,hm,hv⟩ := hj
    obtain ⟨q,hq,hc⟩ := exists_centres m j
    refine ⟨β,hβ,m,hm,q,hq,hc,?_⟩
    have hh := (transfer m j β q).trans (he β hβ m hm q hq univ)
    linarith only [ha,hv,(abs_le.mp hh).1]
  · rintro ⟨M,hM,hh⟩
    exact ⟨M,hM,low_of_criterion M hh⟩

end Aperanton.LocalizingWilsonPatchDependenceToTheRetainedCollars4D
