import Aperanton.ConditionalWilsonInformationByAReplicaLogContrast4D
import Aperanton.LinkForceSchwingerDyson4D
import Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D
import Aperanton.UniformGaugeProjectionOfTheFullWilsonSlab4D
import Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds

/-!
# The conditional replica contrast is an integrated covariance

Leave both cuts of the Wilson slab partly pinned. Resolve the two
outermost layers at each cut. Moving a new pin on one cut changes
only the two adjacent one-step factors. The log contrast between
direct and exchanged pins is the integral over the unit square of
the covariance of these two changes under the interpolated Wilson
weight.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
  (weight_integral_pos hasDerivAt_integral_tilt)

namespace Aperanton.TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D

set_option synthInstance.maxSize 512

section Response

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

def tilt (f g : Y → ℝ) (t : ℝ) (y : Y) := f y + t * g y

def normZ (f : Y → ℝ) := ∫ y, Real.exp (f y) ∂μ

def mean (f u : Y → ℝ) := (∫ y, u y * Real.exp (f y) ∂μ) / normZ μ f

def cov (f u v : Y → ℝ) :=
  mean μ f (fun y ↦ u y * v y) - mean μ f u * mean μ f v

variable {f g u v : Y → ℝ}

omit [MeasurableSpace Y] [BorelSpace Y] in
private lemma bounded (hf : Continuous f) : ∃ C, ∀ y, |f y| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C,fun y ↦ by simpa using hC y (Set.mem_univ _)⟩

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem tilt_cont (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    Continuous (tilt f g t) := hf.add (continuous_const.mul hg)

theorem normZ_pos (hf : Continuous f) : 0 < normZ μ f := by
  obtain ⟨C,hC⟩ := bounded hf
  have h := weight_integral_pos (μ := μ) hf.measurable hf.measurable hC hC 0
  simpa only [normZ,zero_mul,add_zero] using h

theorem numerator_deriv (hf : Continuous f) (hg : Continuous g) (hu : Continuous u) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ y, u y * Real.exp (tilt f g s y) ∂μ)
      (∫ y, u y * g y * Real.exp (tilt f g t y) ∂μ) t := by
  obtain ⟨_,h₁⟩ := bounded hf
  obtain ⟨_,h₂⟩ := bounded hg
  obtain ⟨_,h₃⟩ := bounded hu
  exact hasDerivAt_integral_tilt hf.measurable hg.measurable hu.measurable h₁ h₂ h₃ t

theorem normZ_deriv (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun s ↦ normZ μ (tilt f g s))
      (∫ y, g y * Real.exp (tilt f g t y) ∂μ) t := by
  simpa only [normZ,one_mul] using
    numerator_deriv μ hf hg (continuous_const (y := (1 : ℝ))) t

theorem free_deriv (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (normZ μ (tilt f g s))) (mean μ (tilt f g t) g) t :=
  (normZ_deriv μ hf hg t).log (normZ_pos μ (tilt_cont hf hg t)).ne'

theorem mean_deriv (hf : Continuous f) (hg : Continuous g) (hu : Continuous u) (t : ℝ) :
    HasDerivAt (fun s ↦ mean μ (tilt f g s) u) (cov μ (tilt f g t) u g) t := by
  have h := (normZ_pos μ (tilt_cont hf hg t)).ne'
  refine ((numerator_deriv μ hf hg hu t).div (normZ_deriv μ hf hg t) h).congr_deriv ?_
  dsimp only [cov,mean]
  field_simp

theorem mean_cont (hf : Continuous f) (hg : Continuous g) (hu : Continuous u) :
    Continuous (fun t ↦ mean μ (tilt f g t) u) :=
  continuous_iff_continuousAt.mpr fun t ↦ (mean_deriv μ hf hg hu t).continuousAt

theorem cov_cont (hf : Continuous f) (hg : Continuous g) (hu : Continuous u) :
    Continuous (fun t ↦ cov μ (tilt f g t) u g) :=
  (mean_cont μ hf hg (hu.mul hg)).sub
    ((mean_cont μ hf hg hu).mul (mean_cont μ hf hg hg))

theorem free_rise (hf : Continuous f) (hg : Continuous g) :
    (∫ t in (0 : ℝ)..1, mean μ (tilt f g t) g) =
      Real.log (normZ μ (fun y ↦ f y + g y)) - Real.log (normZ μ f) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ ↦ free_deriv μ hf hg t)
    ((mean_cont μ hf hg hg).intervalIntegrable _ _)
  simpa only [show tilt f g 1 = (fun y ↦ f y + g y) from by funext y; simp [tilt],
    show tilt f g 0 = f from by funext y; simp [tilt]] using he

theorem mean_rise (hf : Continuous f) (hg : Continuous g) (hu : Continuous u) :
    (∫ t in (0 : ℝ)..1, cov μ (tilt f g t) u g) =
      mean μ (fun y ↦ f y + g y) u - mean μ f u := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ ↦ mean_deriv μ hf hg hu t)
    ((cov_cont μ hf hg hu).intervalIntegrable _ _)
  simpa only [show tilt f g 1 = (fun y ↦ f y + g y) from by funext y; simp [tilt],
    show tilt f g 0 = f from by funext y; simp [tilt]] using he

def average (f u v : Y → ℝ) :=
  ∫ r in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, cov μ (tilt (tilt f u r) v s) u v

theorem mixed_log_rect (hf : Continuous f) (hu : Continuous u) (hv : Continuous v) :
    average μ f u v =
      Real.log (normZ μ f) + Real.log (normZ μ (fun y ↦ f y + v y + u y)) -
        (Real.log (normZ μ (fun y ↦ f y + v y)) + Real.log (normZ μ (fun y ↦ f y + u y))) := by
  have hc : Continuous (fun y ↦ f y + v y) := hf.add hv
  have he (r : ℝ) : (∫ s in (0 : ℝ)..1, cov μ (tilt (tilt f u r) v s) u v) =
      mean μ (tilt (fun y ↦ f y + v y) u r) u - mean μ (tilt f u r) u := by
    rw [mean_rise μ (tilt_cont hf hu r) hv hu]
    have hh : (fun y ↦ tilt f u r y + v y) = tilt (fun y ↦ f y + v y) u r := by
      funext y
      dsimp only [tilt]
      ring
    rw [hh]
  unfold average
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((mean_cont μ hc hu hu).intervalIntegrable _ _)
    ((mean_cont μ hf hu hu).intervalIntegrable _ _),free_rise μ hc hu,free_rise μ hf hu]
  ring

end Response

open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.UniformGaugeProjectionOfTheFullWilsonSlab4D
  (bareLayer bare_cont bare_pos gauge_cont gauge_integral projected_left layer_average)
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Config)
open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D (patch patch_cont)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D
  (density viewed splice)

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (n : ℕ)
local notation "G" => SU2Group
local notation "C" => su2GaugeCarrier
local notation "X" => Config S
local notation "Γ" => Site3D S → SU2Group
local notation "E" => Finset (Link3D S)
local notation "Ω" => Config S × Config S
local notation "Ω₂" => (Config S × Config S) × (Config S × Config S)
local notation "Y" => (Config S × Config S) ×
  ((Config S × Config S) × (Config S × Config S))
local notation "μS" => sliceHaar3D G S
local notation "νS" => siteHaar3D G S
local notation "π₂" => Measure.prod μS μS
local notation "π₄" => Measure.prod π₂ π₂
local notation "π₆" => Measure.prod π₂ π₄
local notation "K" => bareLayer S t
local notation "B" => wilsonSlab C t S

theorem expose (x y : X) : B (n + 1) x y = ∫ z, K x z * B n z y ∂μS := by
  have hc := continuous_slab μS (wilsonLayer_continuous C t S) n
  have hg : Continuous (fun p : Γ × X ↦ gauge3D p.1 p.2) :=
    gauge_cont S continuous_fst continuous_snd
  have hi : Integrable (Function.uncurry fun z g ↦
      K x (gauge3D g z) * B n z y) ((μS).prod νS) :=
    cInt (((bare_cont S t).comp (continuous_const.prodMk (hg.comp continuous_swap))).mul
      (hc.comp (continuous_fst.prodMk continuous_const)))
  have he (g : Γ) : (∫ z, K x (gauge3D g z) * B n z y ∂μS) =
      ∫ z, K x z * B n z y ∂μS := by
    rw [← gauge_integral S g (fun z ↦ K x z * B n z y)]
    simp_rw [projected_left]
  change (∫ z, wilsonLayer C t S x z * B n z y ∂μS) = _
  simp_rw [layer_average,← integral_mul_const]
  rw [integral_integral_swap hi]
  simp_rw [he]
  rw [integral_const,probReal_univ,one_smul]

def path (x y : X) (r : Ω) := K x r.1 * (K y r.2 * B n r.1 r.2)

theorem path_cont (x y : X) : Continuous (path S t n x y) :=
  ((bare_cont S t).comp (continuous_const.prodMk continuous_fst)).mul
    (((bare_cont S t).comp (continuous_const.prodMk continuous_snd)).mul
      (continuous_slab μS (wilsonLayer_continuous C t S) n))

theorem path_integral (x y : X) :
    ∫ r, path S t n x y r ∂π₂ = B (n + 2) x y := by
  have hs (i : ℕ) : ∀ v u, B i v u = B i u v :=
    slab_symm μS (wilsonLayer_continuous C t S) (wilsonLayer_symm C t S) i
  rw [integral_prod _ (cInt (path_cont S t n x y)),expose S t (n + 1)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [hs (n + 1) u y,expose S t n,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only [path]
  rw [hs n v u]

/-- Each outer field sees only the adjacent links of the two paths. -/
def leftPart (c : E) (x : X) (y : Y) :=
  Real.log (K (patch c x y.1.1) y.2.1.1) + Real.log (K (patch c x y.1.1) y.2.2.1)

def rightPart (d : E) (z : X) (y : Y) :=
  Real.log (K (patch d z y.1.2) y.2.1.2) + Real.log (K (patch d z y.1.2) y.2.2.2)

def core (y : Y) :=
  Real.log (B n y.2.1.1 y.2.1.2) + Real.log (B n y.2.2.1 y.2.2.2)

def field (c d : E) (p : Ω) (y : Y) :=
  leftPart S t c p.1 y + rightPart S t d p.2 y + core S t n y

theorem left_cont (c : E) (x : X) : Continuous (leftPart S t c x) := by
  have hx : Continuous (fun y : Y ↦ patch c x y.1.1) :=
    (patch_cont c).comp (continuous_const.prodMk (continuous_fst.comp continuous_fst))
  exact (((bare_cont S t).comp (hx.prodMk
    (continuous_fst.comp (continuous_fst.comp continuous_snd)))).log
      (fun _ ↦ (bare_pos S t _ _).ne')).add
        (((bare_cont S t).comp (hx.prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))).log
            (fun _ ↦ (bare_pos S t _ _).ne'))

theorem right_cont (d : E) (z : X) : Continuous (rightPart S t d z) := by
  have hx : Continuous (fun y : Y ↦ patch d z y.1.2) :=
    (patch_cont d).comp (continuous_const.prodMk (continuous_snd.comp continuous_fst))
  exact (((bare_cont S t).comp (hx.prodMk
    (continuous_snd.comp (continuous_fst.comp continuous_snd)))).log
      (fun _ ↦ (bare_pos S t _ _).ne')).add
        (((bare_cont S t).comp (hx.prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))).log
            (fun _ ↦ (bare_pos S t _ _).ne'))

theorem field_cont (c d : E) (p : Ω) : Continuous (field S t n c d p) := by
  have hc := continuous_slab μS (wilsonLayer_continuous C t S) n
  have hp := slab_pos μS (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) n
  have hg := hc.log (fun y ↦ (hp y.1 y.2).ne')
  exact ((left_cont S t c p.1).add (right_cont S t d p.2)).add
    ((hg.comp (continuous_fst.comp continuous_snd)).add
      (hg.comp (continuous_snd.comp continuous_snd)))

theorem field_exp (c d : E) (p : Ω) (y : Y) :
    Real.exp (field S t n c d p y) =
      path S t n (patch c p.1 y.1.1) (patch d p.2 y.1.2) y.2.1 *
        path S t n (patch c p.1 y.1.1) (patch d p.2 y.1.2) y.2.2 := by
  have hp (x z : X) : 0 < B n x z :=
    slab_pos μS (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) n x z
  simp only [field,leftPart,rightPart,core,Real.exp_add,
    Real.exp_log (bare_pos S t _ _),Real.exp_log (hp _ _),path]
  ring

theorem field_normalization (c d : E) (p : Ω) :
    normZ π₆ (field S t n c d p) = viewed c d (density (B (n + 2))) p := by
  have hi : Integrable (fun y ↦ Real.exp (field S t n c d p y)) π₆ :=
    cInt (Real.continuous_exp.comp (field_cont S t n c d p))
  rw [normZ,integral_prod _ hi,viewed]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  let k := path S t n (patch c p.1 y.1) (patch d p.2 y.2)
  simp_rw [field_exp]
  change (∫ z, k z.1 * k z.2 ∂π₄) = (B (n + 2) (patch c p.1 y.1) (patch d p.2 y.2)) ^ 2
  rw [integral_prod_mul k k,sq]
  unfold k
  rw [path_integral]


open Aperanton.ConditionalWilsonInformationByAReplicaLogContrast4D
  (exchange contrast across squareSum joint wall1_of_squares low_of_squares)

def leftChange (a c : E) (z : Ω₂) (y : Y) :=
  leftPart S t c (patch a z.1.1 z.2.1) y - leftPart S t c z.1.1 y

def rightChange (b d : E) (z : Ω₂) (y : Y) :=
  rightPart S t d (patch b z.1.2 z.2.2) y - rightPart S t d z.1.2 y

def response (a b c d : E) (z : Ω₂) :=
  average π₆ (field S t n c d z.1) (leftChange S t a c z) (rightChange S t b d z)

theorem integrated_response (a b c d : E) (z : Ω₂) :
    response S t n a b c d z = contrast (density (B (n + 2))) a b c d z := by
  let u := leftChange S t a c z
  let v := rightChange S t b d z
  let f := field S t n c d
  have hu : Continuous u := (left_cont S t c _).sub (left_cont S t c _)
  have hv : Continuous v := (right_cont S t d _).sub (right_cont S t d _)
  have h₁ : (fun y ↦ f z.1 y + v y + u y) = f (exchange a b z).1 := by
    funext y
    dsimp only [f,v,u,field,leftChange,rightChange,exchange,splice]
    ring
  have h₂ : (fun y ↦ f z.1 y + v y) = f (exchange univ b z).1 := by
    have hh : patch univ z.1.1 z.2.1 = z.1.1 := by funext i; simp [patch]
    funext y
    dsimp only [f,v,field,rightChange,exchange,splice]
    rw [hh]
    ring
  have h₃ : (fun y ↦ f z.1 y + u y) = f (exchange a b (exchange univ b z)).1 := by
    have hh : patch univ z.1.2 z.2.2 = z.1.2 := by funext i; simp [patch]
    rw [across]
    funext y
    dsimp only [f,u,field,leftChange,splice]
    rw [hh]
    ring
  change average π₆ (f z.1) u v = _
  have hc : Continuous (f z.1) := field_cont S t n c d z.1
  rw [mixed_log_rect π₆ hc hu hv,h₁,h₂,h₃]
  unfold f
  simp only [field_normalization,contrast]

theorem response_cont (a b c d : E) : Continuous (response S t n a b c d) := by
  have hc := continuous_slab μS (wilsonLayer_continuous C t S) (n + 2)
  have hp := slab_pos μS (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) (n + 2)
  rw [funext (integrated_response S t n a b c d)]
  exact ConditionalWilsonInformationByAReplicaLogContrast4D.contrast_cont
    (ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D.density_cont hc)
    (ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D.density_pos hp) a b c d

open Aperanton.BondMoveDecimation4D (spatW)
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D (boundary boundary_pos)
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D
  (linkIncidentPlaquettes3D linkIncidentPlaquettes3D_card_and_holonomy_congr)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)

local notation "Z" => Link3D S

def move (e : Z) (x x' u v : X) :=
  t * ((chi (u e * (x' e)⁻¹) - chi (u e * (x e)⁻¹)) +
    (chi (v e * (x' e)⁻¹) - chi (v e * (x e)⁻¹)) +
    ∑ p ∈ linkIncidentPlaquettes3D e,
      (chi (plaquetteHolonomy3D x' p) - chi (plaquetteHolonomy3D x p)))

theorem face_sum (x : X) :
    Real.log (boundary S t x) =
      (∑ p, t * chi (plaquetteHolonomy3D x p)) / 2 := by
  change Real.log (Real.sqrt (∏ p, Real.exp (t * chi (plaquetteHolonomy3D x p)))) = _
  rw [Real.log_sqrt (prod_nonneg fun _ _ ↦ (Real.exp_pos _).le),
    Real.log_prod (fun _ _ ↦ (Real.exp_pos _).ne')]
  simp_rw [Real.log_exp]

theorem bare_log (x u : X) : Real.log (K x u) =
    (∑ e, t * chi (u e * (x e)⁻¹)) +
    (Real.log (boundary S t x) + Real.log (boundary S t u)) := by
  rw [bareLayer,Real.log_mul (prod_ne_zero_iff.mpr fun _ _ ↦ (Real.exp_pos _).ne')
      (mul_ne_zero (boundary_pos S t x).ne' (boundary_pos S t u).ne'),
    Real.log_prod (fun _ _ ↦ (Real.exp_pos _).ne'),
    Real.log_mul (boundary_pos S t x).ne' (boundary_pos S t u).ne']
  simp_rw [Real.log_exp]

theorem move_eq (e : Z) {x x' : X} (h : ∀ i, i ≠ e → x i = x' i) (u v : X) :
    (Real.log (K x' u) + Real.log (K x' v)) - (Real.log (K x u) + Real.log (K x v)) =
      move S t e x x' u v := by
  have hh (y : X) : (∑ i, t * chi (y i * (x' i)⁻¹)) - (∑ i, t * chi (y i * (x i)⁻¹)) =
      t * (chi (y e * (x' e)⁻¹) - chi (y e * (x e)⁻¹)) := by
    rw [← sum_sub_distrib,sum_eq_single e,mul_sub]
    · intro i _ hi
      rw [h i hi,sub_self]
    · simp
  have hv : 2 * (Real.log (boundary S t x') - Real.log (boundary S t x)) =
      t * ∑ p ∈ linkIncidentPlaquettes3D e,
        (chi (plaquetteHolonomy3D x' p) - chi (plaquetteHolonomy3D x p)) := by
    rw [face_sum,face_sum,← sub_div,mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      ← sum_sub_distrib,Finset.mul_sum]
    simp_rw [mul_sub]
    refine (sum_subset (subset_univ (linkIncidentPlaquettes3D e)) ?_).symm
    intro p _ hp
    rw [(linkIncidentPlaquettes3D_card_and_holonomy_congr e).2 x x' h p hp,sub_self]
  rw [bare_log,bare_log,bare_log,bare_log,move,mul_add,mul_add]
  linarith only [hh u,hh v,hv]

omit [∀ i, NeZero (S i)] in
theorem move_bound (e : Z) (x x' u v : X) : |move S t e x x' u v| ≤ 24 * |t| := by
  have hh (a b : G) : |chi a - chi b| ≤ 4 := by
    refine (abs_sub _ _).trans ?_
    have ha : |chi a| ≤ 2 := su2_abs_charPlaq_le_two a
    have hb : |chi b| ≤ 2 := su2_abs_charPlaq_le_two b
    linarith
  have he : |∑ p ∈ linkIncidentPlaquettes3D e,
      (chi (plaquetteHolonomy3D x' p) - chi (plaquetteHolonomy3D x p))| ≤ 16 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun p _ ↦ hh _ _)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    have h₀ := (linkIncidentPlaquettes3D_card_and_holonomy_congr (H := G) e).1
    have h₁ : ((linkIncidentPlaquettes3D e).card : ℝ) ≤ 4 := by exact_mod_cast h₀
    linarith
  rw [move,abs_mul,mul_comm (24 : ℝ)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add (hh _ _) (hh _ _))) he).trans
    (by norm_num)

omit [∀ i, NeZero (S i)] in
theorem other (i : Z) (a : E) (x y r : X) :
    ∀ k, k ≠ i → patch (insert i a) x r k =
      patch (insert i a) (patch (a.erase i) x y) r k := by
  intro k h
  by_cases hk : k ∈ a <;> simp [patch,h,hk]

theorem left_move (i : Z) (a : E) (z : Ω₂) (y : Y) :
    leftChange S t (a.erase i) (insert i a) z y =
      move S t i (patch (insert i a) z.1.1 y.1.1)
        (patch (insert i a) (patch (a.erase i) z.1.1 z.2.1) y.1.1) y.2.1.1 y.2.2.1 :=
  move_eq S t i (other S i a _ _ _) _ _

theorem right_move (j : Z) (b : E) (z : Ω₂) (y : Y) :
    rightChange S t (b.erase j) (insert j b) z y =
      move S t j (patch (insert j b) z.1.2 y.1.2)
        (patch (insert j b) (patch (b.erase j) z.1.2 z.2.2) y.1.2) y.2.1.2 y.2.2.2 :=
  move_eq S t j (other S j b _ _ _) _ _

theorem left_bound (i : Z) (a : E) (z : Ω₂) (y : Y) :
    |leftChange S t (a.erase i) (insert i a) z y| ≤ 24 * |t| := by
  rw [left_move]
  exact move_bound _ _ _ _ _ _ _

theorem right_bound (j : Z) (b : E) (z : Ω₂) (y : Y) :
    |rightChange S t (b.erase j) (insert j b) z y| ≤ 24 * |t| := by
  rw [right_move]
  exact move_bound _ _ _ _ _ _ _

/-- First average the local covariance over its two interpolation
parameters, then square it under the conditional replica law. -/
def price (a b c d : E) :=
  ∫ z, joint (density (B (n + 2))) a b c d z * response S t n a b c d z ^ 2 ∂π₄

theorem price_eq (a b c d : E) :
    price S t n a b c d =
      ConditionalWilsonInformationByAReplicaLogContrast4D.moment (density (B (n + 2))) a b c d := by
  simp only [price,integrated_response,ConditionalWilsonInformationByAReplicaLogContrast4D.moment]

section Wilson

open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D (lowTrace)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space)
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D (crossSum)

theorem card_space (L : ℕ) [NeZero L] :
    (Fintype.card (Link3D (space L)) : ℝ) = 24 * (L : ℝ) ^ 3 := by
  simp only [Link3D,Site3D,space,Fintype.card_prod,Fintype.card_pi,ZMod.card,
    prod_const,card_univ,Fintype.card_fin]
  push_cast
  ring

def meanSquare (L : ℕ) [NeZero L] (t : ℝ) :=
  let s := space L
  let m := L / 64 - 3
  let J := wilsonSlab C t s (m + 2)
  crossSum (price s t m) / mass (sliceHaar3D G s) J /
    (Fintype.card (Link3D s) : ℝ) ^ 2

theorem total_eq (M j : ℕ) [NeZero M] (hj : 8 ≤ j) :
    squareSum M j t =
      (24 * ((2 ^ j * M : ℕ) : ℝ) ^ 3) ^ 2 * meanSquare (2 ^ j * M) t := by
  let L := 2 ^ j * M
  have hL : 256 ≤ L := (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans
    (Nat.le_mul_of_pos_right _ (NeZero.pos M))
  have he : L / 64 - 3 + 2 = L / 64 - 1 := by omega
  have hm : price (space L) t (L / 64 - 3) =
      ConditionalWilsonInformationByAReplicaLogContrast4D.moment
        (density (wilsonSlab C t (space L) (L / 64 - 1))) := by
    funext a b c d
    rw [price_eq,he]
  have hp : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
  change squareSum M j t = (24 * (L : ℝ) ^ 3) ^ 2 * meanSquare L t
  unfold meanSquare
  dsimp only
  rw [hm,he,card_space,mul_div_cancel₀ _ (by positivity)]
  rfl

theorem low_of_covariance (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ t ∈ band j,
      meanSquare (2 ^ j * M) t ≤ (1 / (384 * ((2 ^ j * M : ℕ) : ℝ) ^ 3)) ^ 2 →
      lowTrace M j t ≤ 1 + 1 / 94 := by
  filter_upwards [eventually_ge_atTop 8,low_of_squares M] with j hj h t' ht he
  apply h t' ht
  rw [total_eq t' M j hj]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  rw [← mul_pow,mul_one_div]
  have hp : (0 : ℝ) < ((2 ^ j * M : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (2 ^ j * M)
  field_simp
  norm_num

theorem wall1_of_covariance (M : ℕ) [NeZero M]
    (h : ∀ᶠ j in atTop, ∃ t ∈ band j,
      meanSquare (2 ^ j * M) t ≤ (1 / (384 * ((2 ^ j * M : ℕ) : ℝ) ^ 3)) ^ 2) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) := by
  apply LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D.wall1_of_low M
  filter_upwards [h,low_of_covariance M] with j hj hl
  obtain ⟨t',ht',he⟩ := hj
  exact ⟨t',ht',hl t' ht' he⟩

end Wilson

end Aperanton.TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D
