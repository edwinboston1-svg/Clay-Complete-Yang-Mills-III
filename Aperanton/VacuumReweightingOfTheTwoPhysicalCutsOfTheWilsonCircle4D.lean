import Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D
import Aperanton.TwoPinnedWilsonCutsInTheOriginalFourDimensionalHaarIntegral4D
import Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D

/-!
# Vacuum reweighting on the original Wilson circle

At opposite cuts replace one return arc by the normalized positive
wave. The squared distance of the likelihood from one in the periodic
law equals the entire thermal excess. The signed error estimate holds
on the full field space. For observables involving both arcs the new
law means reweighted endpoints with both conditional bridges retained.
-/

noncomputable section

open Aperanton.BondMoveDecimation4D (integrable_of_continuous_compact)
open MeasureTheory Filter
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D (energy evolve)
open Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TwoPinnedWilsonCutsInTheOriginalFourDimensionalHaarIntegral4D (read_cont)
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D (ymExpect4D_cauchy_schwarz_sq)

namespace Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D

section Kernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {w : X → X → ℝ} {v : X → ℝ} {b : ℝ}

def ratio (w : X → X → ℝ) (v : X → ℝ) (b : ℝ) (p : X × X) : ℝ :=
  mass μ w * (v p.1 * v p.2) / (b * w p.1 p.2)

omit [SecondCountableTopology X] [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem ratio_cont (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hv : Continuous v) (hb : 0 < b) : Continuous (ratio μ w v b) :=
  (continuous_const.mul ((hv.comp continuous_fst).mul (hv.comp continuous_snd))).div
    (continuous_const.mul hw) (fun p ↦ (mul_pos hb (hp p.1 p.2)).ne')

theorem endpoint_integral (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (f : X × X → ℝ) :
    (∫ p, f p ∂endpointLaw μ w) =
      ∫ p : X × X, w p.1 p.2 ^ 2 / mass μ w * f p ∂μ.prod μ := by
  have hm := mass_pos μ hw hp
  have hd : Measurable (fun p : X × X ↦ ENNReal.ofReal (w p.1 p.2 ^ 2 / mass μ w)) :=
    ((hw.pow 2).div_const (mass μ w)).measurable.ennreal_ofReal
  rw [endpointLaw, integral_withDensity_eq_integral_toReal_smul hd
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  change (ENNReal.ofReal (w p.1 p.2 ^ 2 / mass μ w)).toReal • f p = _
  rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hm.le), smul_eq_mul]

/-- One power of the likelihood. Both boundary factors survive. -/
theorem weighted_endpoints (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hb : 0 < b) (v : X → ℝ) (f : X × X → ℝ) :
    (∫ p, ratio μ w v b p * f p ∂endpointLaw μ w) =
      (∫ p : X × X, v p.1 * (w p.1 p.2 * v p.2) * f p ∂μ.prod μ) / b := by
  have hm := mass_pos μ hw hp
  rw [endpoint_integral μ hw hp, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  have h := hp p.1 p.2
  dsimp only [ratio]
  field_simp

theorem ratio_moments (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hv : Continuous v) (hn : energy μ v = 1) (hb : 0 < b)
    (he : ∀ x, evolve μ w v x = b * v x) :
    (∫ p, ratio μ w v b p ∂endpointLaw μ w) = 1 ∧
      (∫ p, ratio μ w v b p ^ 2 ∂endpointLaw μ w) = mass μ w / b ^ 2 := by
  have hm := mass_pos μ hw hp
  constructor
  · have h := weighted_endpoints μ hw hp hb v (fun _ ↦ 1)
    simp only [mul_one] at h
    have hi : Integrable (fun p : X × X ↦ v p.1 * (w p.1 p.2 * v p.2)) (μ.prod μ) :=
      integrable_of_continuous_compact (μ.prod μ)
        ((hv.comp continuous_fst).mul (hw.mul (hv.comp continuous_snd)))
    rw [h, integral_prod _ hi]
    have hh (x) : (∫ y, v x * (w x y * v y) ∂μ) = b * v x ^ 2 := by
      rw [integral_const_mul]
      change v x * evolve μ w v x = _
      rw [he]; ring
    simp_rw [hh, integral_const_mul]
    change b * energy μ v / b = _
    rw [hn, mul_one, div_self hb.ne']
  · have hi : Integrable (fun p : X × X ↦ v p.1 ^ 2 * v p.2 ^ 2) (μ.prod μ) :=
      integrable_of_continuous_compact _ (((hv.pow 2).comp continuous_fst).mul
        ((hv.pow 2).comp continuous_snd))
    have hvv : (∫ p : X × X, v p.1 ^ 2 * v p.2 ^ 2 ∂μ.prod μ) = 1 := by
      rw [integral_prod _ hi]
      simp_rw [integral_const_mul, integral_mul_const]
      change energy μ v * energy μ v = _
      rw [hn, one_mul]
    rw [endpoint_integral μ hw hp]
    calc
      _ = ∫ p : X × X, mass μ w / b ^ 2 * (v p.1 ^ 2 * v p.2 ^ 2) ∂μ.prod μ := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        have h := hp p.1 p.2
        dsimp only [ratio]
        field_simp
      _ = _ := by rw [integral_const_mul, hvv, mul_one]

end Kernel

local notation "G" => SU2Group
set_option synthInstance.maxSize 512
variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (m : ℕ)
local notation "σ" => sliceHaar3D G S
local notation "X" => (Link3D S → G)
local notation "J" => wilsonSlab su2GaugeCarrier t S m
local notation "N" => cons4 (m + m + 1 + 1) S
local notation "Q" => (Link4D N → G)
local notation "P" => ymExpect4D G su2GaugeCarrier.wilsonPlaq t N

def likelihood (v : X → ℝ) (l : ℝ) (U : Q) :=
  ratio σ J v (l ^ (m+1)) (oppositeCuts S m U)

variable {v : (Link3D S → SU2Group) → ℝ} {l : ℝ}

theorem likelihood_cont (hv : Continuous v) (hl : 0 < l) :
    Continuous (likelihood S t m v l) := by
  have hc : Continuous (Function.uncurry (wilsonLayer su2GaugeCarrier t S)) :=
    wilsonLayer_continuous su2GaugeCarrier t S
  exact (ratio_cont σ (continuous_slab σ hc m)
    (slab_pos σ hc (wilsonLayer_pos su2GaugeCarrier t S) m)
    hv (pow_pos hl (m+1))).comp (read_cont S m)

theorem wilson_endpoints (hv : Continuous v) (hl : 0 < l)
    {f : X × X → ℝ} (hf : Continuous f) :
    P (fun U ↦ likelihood S t m v l U * f (oppositeCuts S m U)) =
      (∫ p : X × X, v p.1 * (J p.1 p.2 * v p.2) * f p ∂(σ).prod σ) / l ^ (m+1) := by
  have hc : Continuous (Function.uncurry (wilsonLayer su2GaugeCarrier t S)) :=
    wilsonLayer_continuous su2GaugeCarrier t S
  have hw := continuous_slab σ hc m
  have hp := slab_pos σ hc (wilsonLayer_pos su2GaugeCarrier t S) m
  have hb : 0 < l ^ (m+1) := pow_pos hl _
  exact (ymExpect4D_oppositeCuts su2GaugeCarrier t S m _ ((ratio_cont σ hw hp hv hb).mul hf)).trans
    (weighted_endpoints σ hw hp hb v f)

theorem wilson_moments (hv : Continuous v) (hn : energy σ v = 1) (hl : 0 < l)
    (he : ∀ x, evolve σ (wilsonLayer su2GaugeCarrier t S) v x = l * v x) :
    P (likelihood S t m v l) = 1 ∧
    P (fun U ↦ (likelihood S t m v l U - 1) ^ 2) = normalizedCircle S t l m - 1 := by
  have hc : Continuous (Function.uncurry (wilsonLayer su2GaugeCarrier t S)) :=
    wilsonLayer_continuous su2GaugeCarrier t S
  have hw := continuous_slab σ hc m
  have hp := slab_pos σ hc (wilsonLayer_pos su2GaugeCarrier t S) m
  have hb : 0 < l ^ (m+1) := pow_pos hl _
  have hr : Continuous (ratio σ J v (l ^ (m+1))) := ratio_cont σ hw hp hv hb
  obtain ⟨h₁,h₂⟩ := ratio_moments σ hw hp hv hn hb (slab_wave σ hc hv he m)
  let R := likelihood S t m v l
  have hR : Continuous R := likelihood_cont S t m hv hl
  have h₀ : P R = 1 := (ymExpect4D_oppositeCuts su2GaugeCarrier t S m _ hr).trans h₁
  have hq : P (fun U ↦ R U ^ 2) = normalizedCircle S t l m := by
    rw [circle_eq]
    exact (ymExpect4D_oppositeCuts su2GaugeCarrier t S m _ (hr.pow 2)).trans h₂
  have hs : Continuous su2GaugeCarrier.wilsonPlaq := continuous_charPlaq G su2FundRep
  have hlin : Continuous (fun U ↦ 2 * R U) := continuous_const.mul hR
  have hfun : (fun U ↦ (R U - 1) ^ 2) = fun U ↦ R U ^ 2 - 2 * R U + 1 :=
    funext fun _ ↦ by ring
  refine ⟨h₀, ?_⟩
  change P (fun U ↦ (R U - 1) ^ 2) = _
  erw [hfun, ymExpect4D_add G hs t N ((hR.pow 2).sub hlin) continuous_const,
    ymExpect4D_sub G hs t N (hR.pow 2) hlin, ymExpect4D_const_mul,
    ymExpect4D_one G hs, hq, h₀]
  ring

/-- This holds for any continuous signed insertion in the original Wilson
field. Its second moment is charged under the original periodic law. -/
theorem signed_replacement (hv : Continuous v) (hn : energy σ v = 1) (hl : 0 < l)
    (he : ∀ x, evolve σ (wilsonLayer su2GaugeCarrier t S) v x = l * v x)
    {F : Q → ℝ} (hf : Continuous F) :
    (P (fun U ↦ F U * likelihood S t m v l U) - P F) ^ 2 ≤
      P (fun U ↦ F U ^ 2) * (normalizedCircle S t l m - 1) := by
  have hs : Continuous su2GaugeCarrier.wilsonPlaq := continuous_charPlaq G su2FundRep
  have hr := likelihood_cont S t m hv hl
  have hsub : Continuous (fun U ↦ likelihood S t m v l U - 1) := hr.sub continuous_const
  have h := ymExpect4D_cauchy_schwarz_sq hs t hf hsub
  simp only [mul_sub, mul_one] at h
  erw [ymExpect4D_sub G hs t N (hf.mul hr) hf, (wilson_moments S t m hv hn hl he).2] at h
  exact h

end Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D
