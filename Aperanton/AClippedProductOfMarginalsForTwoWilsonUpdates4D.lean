import Aperanton.MixedWilsonSweepsOnTheTwoLoopIntervals4D

/-!
# An upper variance bound from two conditional Wilson updates

Two masks cover the bonds of the strip. Thus the sets of variables
they retain are disjoint, and the remaining variables may be integrated
out of both. Compare their joint law with a small multiple of the
product of the two marginals. Only the integrated shortfall matters.

For every bounded test, bound its variance by the two conditional
errors and this shortfall. No pointwise lower bound on rows, no
minimal atom, and no spectral gap hypothesis enter the inequality.
-/

noncomputable section

open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D (History weight cost)
open Aperanton.ConditionalWilsonResamplingOfArbitrarySpacetimeBonds4D
open Aperanton.DistantTestsOfAConditionallyResampledWilsonLine4D (Bounded)

namespace Aperanton.AClippedProductOfMarginalsForTwoWilsonUpdates4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma iAdd {D : Type*} [MeasurableSpace D] {μ : Measure D} {f g : D → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun a ↦ f a + g a) μ := hf.add hg

variable {S : Fin 3 → ℕ} {N : ℕ}
local notation "Ω" => History S N
local notation "Y" => C(Ω, ℝ)
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N
local notation "π₂" => Measure.prod πN πN

def Cover (m n : Mask S) : Prop :=
  (∀ i e, e ∈ m.links i ∨ e ∈ n.links i) ∧
  (∀ i y, y ∈ m.sites i ∨ y ∈ n.sites i)

variable {m n r : Mask S}

theorem splice_identity (m : Mask S) (a : Ω) : splice m a a = a := by
  funext i
  apply Prod.ext
  · funext e
    simp [splice]
  · funext y
    simp [splice]

theorem shrink {f : Ω → ℝ} (h : Fixed m f) (hr : Within r m) : Fixed r f := by
  intro a b
  rw [← h (splice r a b) a, splice_over m hr, splice_identity]

theorem forget (h : Cover m n) (a b c : Ω) :
    splice n (splice m a b) c = splice n b c := by
  funext i
  apply Prod.ext
  · funext e
    rcases h.1 i.val e with he|he <;> simp [splice,he]
  · funext y
    rcases h.2 i.val y with hy|hy <;> simp [splice,hy]

variable [∀ i, NeZero (S i)]
variable {w : History S N → ℝ} (hw : Continuous w) (hp : ∀ a, 0 < w a)
local notation "Z" => weight πN w
local notation "P" => resample hw hp

include hw hp in
theorem positive : 0 < Z := by
  let _ : (πN).IsOpenPosMeasure := by
    unfold product sliceHaar3D siteHaar3D
    infer_instance
  exact integral_pos_of_integrable_nonneg_nonzero hw (cInt hw) (fun b ↦ (hp _).le) (hp 1).ne'

include hw in
theorem preserve (m : Mask S) {f : Ω → ℝ} (hf : Continuous f) (h : Fixed m f) :
    ∫ a, marginal m w a * f a ∂πN = ∫ a, w a * f a ∂πN := by
  have hc : Continuous (fun z : Ω × Ω ↦ w z.1 * f z.1) :=
    (hw.mul hf).comp continuous_fst
  have he := integral_swap m hc
  have hi : Continuous (fun z : Ω × Ω ↦ w (swap m z).1 * f (swap m z).1) :=
    hc.comp (swap_cont m)
  rw [integral_prod _ (cInt hi),integral_prod _ (cInt hc)] at he
  unfold Fixed at h
  simpa only [swap,h,integral_mul_const,integral_const,probReal_univ,one_smul,marginal] using he

include hw in
theorem marginal_mass (m : Mask S) : weight πN (marginal m w) = Z := by
  simpa only [weight, mul_one] using
    preserve hw m (f := fun _ ↦ 1) continuous_const (fun _ _ ↦ rfl)

theorem fresh (h : Cover m n) {p : Ω → ℝ} (hp' : Fixed n p) (a : Ω) :
    marginal m p a = ∫ b, p b ∂πN := by
  refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
  change p (splice m a b) = p b
  rw [← hp' (splice m a b) b, forget h, splice_identity]

def independent (m n : Mask S) (w : Ω → ℝ) (a : Ω) :=
  marginal m w a * marginal n w a

include hw in
theorem independent_cont (m n : Mask S) : Continuous (independent m n w) :=
  (marginal_cont m hw).mul (marginal_cont n hw)

include hw in
theorem product_test (h : Cover m n) {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hm : Fixed m f) (hn : Fixed n g) :
    ∫ a, independent m n w a * (f a * g a) ∂πN =
      (∫ a, w a * f a ∂πN) * ∫ a, w a * g a ∂πN := by
  let u := fun a ↦ marginal m w a * f a
  let v := fun a ↦ marginal n w a * g a
  have hu : Continuous u := (marginal_cont m hw).mul hf
  have hv : Continuous v := (marginal_cont n hw).mul hg
  have hu' : Fixed m u := by
    intro a b
    unfold u
    rw [marginal_fix m (within_self m),hm]
  have hv' : Fixed n v := by
    intro a b
    unfold v
    rw [marginal_fix n (within_self n),hn]
  calc
    _ = ∫ a, v a * u a ∂πN := by
      refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
      unfold independent u v
      ring
    _ = ∫ a, marginal m v a * u a ∂πN := (preserve hv m hu hu').symm
    _ = (∫ a, u a ∂πN) * ∫ a, v a ∂πN := by
      simp_rw [fresh h hv']
      rw [integral_const_mul,mul_comm]
    _ = _ := by rw [← preserve hw m hf hm, ← preserve hw n hg hn]

def mean (w f : Ω → ℝ) := (∫ a, w a * f a ∂πN) / weight πN w

include hw hp in
theorem mean_center {f : Ω → ℝ} (hf : Continuous f) :
    ∫ a, w a * (f a - mean w f) ∂πN = 0 := by
  simp_rw [mul_sub]
  have hi : Integrable (fun a ↦ w a * f a) πN := cInt (hw.mul hf)
  rw [integral_sub hi ((cInt hw).mul_const (mean w f)),integral_mul_const]
  change (∫ a, w a * f a ∂πN) - Z * ((∫ a, w a * f a ∂πN) / Z) = 0
  rw [mul_div_cancel₀ _ (positive hw hp).ne',sub_self]

include hw hp in
theorem independent_lower (h : Cover m n)
    {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hm : Fixed m f) (hn : Fixed n g) :
    Z * cost πN w f (fun _ ↦ mean w g) ≤ cost πN (independent m n w) f g := by
  let c := mean w g
  let u := fun a ↦ f a - c
  let v := fun a ↦ g a - c
  let q := independent m n w
  have hu : Continuous u := hf.sub continuous_const
  have hv : Continuous v := hg.sub continuous_const
  have hu' : Fixed m u := by intro a b; unfold u; rw [hm]
  have hv' : Fixed n v := by intro a b; unfold v; rw [hn]
  have hc : (∫ a, q a * (u a * v a) ∂πN) = 0 := by
    rw [show q = independent m n w by rfl, product_test hw h hu hv hu' hv',
      show (∫ a, w a * v a ∂πN) = 0 from mean_center hw hp hg, mul_zero]
  have hs : (∫ a, q a * u a ^ 2 ∂πN) = Z * cost πN w f (fun _ ↦ c) := by
    have he := product_test hw h (f := fun a ↦ u a ^ 2) (g := fun _ ↦ 1)
      (hu.pow 2) continuous_const (fun a b ↦ congrArg (· ^ 2) (hu' a b)) (fun _ _ ↦ rfl)
    simp only [mul_one] at he
    rw [mul_comm]
    exact he
  have hh := independent_cont hw m n
  have hi : Integrable (fun a ↦ q a * u a ^ 2) πN := cInt (hh.mul (hu.pow 2))
  have hj : Integrable (fun a ↦ q a * (u a * v a)) πN := cInt (hh.mul (hu.mul hv))
  have hk : Integrable (fun a ↦ q a * (f a - g a) ^ 2) πN :=
    cInt (hh.mul ((hf.sub hg).pow 2))
  rw [← hs]
  have H := integral_mono (hi.sub' (hj.const_mul 2)) hk (fun a ↦ by
    have hn' : 0 ≤ q a :=
      (mul_pos (marginal_pos m hw hp a) (marginal_pos n hw hp a)).le
    change q a * u a ^ 2 - 2 * (q a * (u a * v a)) ≤ q a * (f a - g a) ^ 2
    unfold u v
    nlinarith only [mul_nonneg hn' (sq_nonneg (g a - c))])
  rw [integral_sub hi (hj.const_mul 2), integral_const_mul, hc,mul_zero,sub_zero] at H
  exact H

/-- The positive deficit of the joint density below a multiple of the
product density. Both densities carry total mass Z squared. -/
def shortfall (m n r : Mask S) (w : Ω → ℝ) (θ : ℝ) :=
  ∫ a, max (θ * independent m n w a - weight πN w * marginal r w a) 0 ∂πN

theorem shortfall_nonneg (m n r : Mask S) (w : Ω → ℝ) (θ : ℝ) :
    0 ≤ shortfall m n r w θ :=
  integral_nonneg fun _ ↦ le_max_right _ _

include hw in
theorem clipped (hm : Within r m) (hn : Within r n) (θ : ℝ) {f g : Y}
    (hf : Bounded f) (hg : Bounded g) (hf' : Fixed m f) (hg' : Fixed n g) :
    θ * cost πN (independent m n w) f g ≤
      Z * cost πN w f g + 4 * shortfall m n r w θ := by
  let d := fun a ↦ (f a - g a) ^ 2
  let q := independent m n w
  let v := marginal r w
  let e := fun a ↦ max (θ * q a - Z * v a) 0
  have hd : Continuous d := (f.continuous.sub g.continuous).pow 2
  have hq : Continuous q := independent_cont hw m n
  have hv : Continuous v := marginal_cont r hw
  have he : Continuous e :=
    ((continuous_const.mul hq).sub (continuous_const.mul hv)).max continuous_const
  have hd' : Fixed r d := by
    intro a b
    unfold d
    rw [shrink hf' hm,shrink hg' hn]
  change θ * (∫ a, q a * d a ∂πN) ≤ Z * (∫ a, w a * d a ∂πN) + 4 * ∫ a, e a ∂πN
  have hI : Integrable (fun a ↦ Z * (v a * d a)) πN :=
    (cInt (hv.mul hd)).const_mul Z
  have hJ : Integrable (fun a ↦ 4 * e a) πN := (cInt he).const_mul 4
  rw [← preserve hw r hd hd',← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_add hI hJ]
  apply integral_mono ((cInt (hq.mul hd)).const_mul θ) (iAdd hI hJ)
  intro a
  have hi : θ * q a - Z * v a ≤ e a := le_max_left _ _
  have hp' : 0 ≤ e a := le_max_right _ _
  have hb := (abs_sub _ _).trans (add_le_add (hf a) (hg a))
  have h4 : d a ≤ 4 := by
    unfold d
    nlinarith [(abs_le.mp hb).1,(abs_le.mp hb).2]
  change θ * (q a * d a) ≤ Z * (v a * d a) + 4 * e a
  linarith only [mul_le_mul_of_nonneg_right hi (show 0 ≤ d a from sq_nonneg _),
    mul_le_mul_of_nonneg_right h4 hp']

theorem resample_bounded (m : Mask S) {f : Y} (hf : Bounded f) : Bounded (P m f) := by
  intro a
  have hn := marginal_pos m hw hp a
  change |marginal m (fun b ↦ w b * f b) a / marginal m w a| ≤ 1
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, one_mul]
  refine abs_integral_le_integral_abs.trans ?_
  have hb : Continuous (splice m a : Ω → Ω) :=
    (splice_cont m).comp (continuous_const.prodMk continuous_id)
  apply integral_mono (cInt (((hw.mul f.continuous).comp hb).abs)) (cInt (hw.comp hb))
  intro b
  dsimp only [Function.comp_apply, Pi.mul_apply]
  rw [abs_mul, abs_of_pos (hp _)]
  exact mul_le_of_le_one_right (hp _).le (hf _)

include hw hp in
theorem triangle (f g h : Y) :
    cost πN w g h ≤ 2 * cost πN w f g + 2 * cost πN w f h := by
  have hi (p q : Y) : Integrable (fun a ↦ w a * (p a - q a) ^ 2) πN :=
    cInt (hw.mul ((p.continuous.sub q.continuous).pow 2))
  unfold cost
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi f g).const_mul 2) ((hi f h).const_mul 2)]
  refine integral_mono (hi g h) (iAdd ((hi f g).const_mul 2) ((hi f h).const_mul 2)) ?_
  intro a
  dsimp only
  nlinarith only [mul_nonneg (hp a).le (sq_nonneg (2 * f a - g a - h a))]

/-- A two-update variance estimate with additive error determined by
the joint law of the two disjoint retained sets. -/
theorem variance_bound (h : Cover m n) (hm : Within r m) (hn : Within r n)
    {θ : ℝ} (hθ : 0 ≤ θ) {f : Y} (hf : Bounded f) :
    ∃ c : ℝ, θ * Z * cost πN w f (fun _ ↦ c) ≤
      (θ + 2) * Z * cost πN w f (P m f) + 2 * Z * cost πN w f (P n f) +
        4 * shortfall m n r w θ := by
  let g := P m f
  let k := P n f
  let c := mean w k
  have hg : Fixed m g := resample_fixed m hw hp f
  have hk : Fixed n k := resample_fixed n hw hp f
  have he : cost πN w f g + cost πN w g (fun _ ↦ c) = cost πN w f (fun _ ↦ c) :=
    best m hw hp f (ContinuousMap.const _ c) (fun _ _ ↦ rfl)
  have hi : Z * cost πN w g (fun _ ↦ c) ≤ cost πN (independent m n w) g k :=
    independent_lower hw hp h g.continuous k.continuous hg hk
  have hu := clipped hw hm hn θ (resample_bounded hw hp m hf) (resample_bounded hw hp n hf)
    hg hk
  refine ⟨c, ?_⟩
  rw [← he]
  linarith only [hu, mul_le_mul_of_nonneg_left hi hθ,
    mul_le_mul_of_nonneg_left (triangle hw hp f g k) (positive hw hp).le]

include hw hp in
/-- On a fixed compact box a positive multiple always works with zero
deficit. The multiple may depend on the box and on the density. -/
theorem finite_overlap (m n r : Mask S) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ shortfall m n r w θ = 0 := by
  let p := fun a ↦ Z * marginal r w a / independent m n w a
  have hq (a : Ω) : 0 < independent m n w a :=
    mul_pos (marginal_pos m hw hp a) (marginal_pos n hw hp a)
  have hc : Continuous p :=
    (continuous_const.mul (marginal_cont r hw)).div (independent_cont hw m n)
      fun a ↦ (hq a).ne'
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have ha' : 0 < p a :=
    div_pos (mul_pos (positive hw hp) (marginal_pos r hw hp a)) (hq a)
  refine ⟨min (p a) 1,lt_min ha' one_pos,min_le_right _ _,?_⟩
  unfold shortfall
  refine (integral_congr_ae (g := fun _ ↦ 0) (ae_of_all _ fun b ↦ ?_)).trans (integral_zero _ _)
  exact max_eq_right (sub_nonpos.mpr ((le_div_iff₀ (hq b)).mp
    ((min_le_left (p a) 1).trans (ha (Set.mem_univ b)))))

theorem finite_variance_bound (h : Cover m n) (hm : Within r m) (hn : Within r n) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ (f : Y), Bounded f →
      ∃ c : ℝ, θ * cost πN w f (fun _ ↦ c) ≤
        (θ + 2) * cost πN w f (P m f) + 2 * cost πN w f (P n f) := by
  obtain ⟨θ,ht,ho,he⟩ := finite_overlap hw hp m n r
  refine ⟨θ,ht,ho,?_⟩
  intro f hf
  obtain ⟨c,hc⟩ := variance_bound hw hp h hm hn ht.le hf
  rw [he] at hc
  refine ⟨c, (mul_le_mul_iff_right₀ (positive hw hp)).mp ?_⟩
  linarith only [hc]

end Aperanton.AClippedProductOfMarginalsForTwoWilsonUpdates4D
