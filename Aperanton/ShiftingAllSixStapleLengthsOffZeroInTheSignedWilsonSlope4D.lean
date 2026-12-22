/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D
import Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D

/-!
# An exact auxiliary Haar integral for the periodic Wilson slope

For a star of length r, add a seventh direction v of fixed strength p.
Integrating over v before the original link multiplies the partition
function by M(tp). Integrating the original link first leaves a length
between p - r and p + r. In particular p > 6 rules out small lengths
for every field. This uses a positive probability density at real t.

The derivative of the common factor cancels when the two periodic boxes
are combined. The signed mean of the new lengths is controlled to a
specified accuracy in the slope, with no exceptional set of configurations.
-/

namespace Aperanton.ShiftingAllSixStapleLengthsOffZeroInTheSignedWilsonSlope4D

open MeasureTheory Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D
  (spin spin_unit spin_onto spin_cont spin_pair)
open Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D
open Aperanton.TheRelativePhaseBetweenTwoRetainedWilsonFieldsAtComplexCoupling4D
  (radius radius_range radius_cont at_real)
open Aperanton.ComplexWilsonBoxesDominatedAfterOneCommonBulkDivision4D
  (cover_count bulk_identity)
open Aperanton.PerfectCoverDecimation4D
open Aperanton.LinkForceSchwingerDyson4D

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "μH" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

def lengthAt (p r : ℝ) (v : G) := ‖r • spin 1 + p • spin v⁻¹‖

theorem length_cont (p : ℝ) :
    Continuous (fun q : ℝ × G ↦ lengthAt p q.1 q.2) :=
  by
    have h₁ : Continuous (fun q : ℝ × G ↦ q.1 • spin 1) :=
      continuous_fst.smul (continuous_const (y := spin 1))
    have h₂ : Continuous (fun q : ℝ × G ↦ spin q.2⁻¹) := spin_cont.comp continuous_snd.inv
    exact (h₁.add ((continuous_const (y := p)).smul h₂)).norm

theorem length_range {p r : ℝ} (hp : 0 ≤ p) (hr : r ∈ Icc (0 : ℝ) 6) (v : G) :
    lengthAt p r v ∈ Icc (p - 6) (p + 6) := by
  have h₁ := norm_add_le (r • spin 1) (p • spin v⁻¹)
  have h₂ := norm_add_le (-(r • spin 1)) (r • spin 1 + p • spin v⁻¹)
  rw [neg_add_cancel_left, norm_neg] at h₂
  simp only [norm_smul, spin_unit, Real.norm_eq_abs, abs_of_nonneg hp,
    abs_of_nonneg hr.1, mul_one] at h₁ h₂
  unfold lengthAt
  exact ⟨by linarith only [h₂,hr.2], by linarith only [h₁,hr.2]⟩

def energy (p r : ℝ) (v g : G) := r * χ g + p * χ (v * g)

theorem energy_pole {p r : ℝ} (hp : 6 < p) (hr : r ∈ Icc (0 : ℝ) 6) (v : G) :
    ∃ x : G, ∀ g : G, energy p r v g = lengthAt p r v * χ (x * g) := by
  let u := r • spin 1 + p • spin v⁻¹
  have hu : 0 < ‖u‖ := lt_of_lt_of_le (sub_pos.mpr hp)
    (length_range (by linarith : 0 ≤ p) hr v).1
  have hn : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), inv_mul_cancel₀ hu.ne']
  obtain ⟨x,hx⟩ := spin_onto _ hn
  refine ⟨x⁻¹,fun g ↦ ?_⟩
  have he (y z : G) : χ (y⁻¹ * z) = 2 * inner ℝ (spin y) (spin z) := spin_pair y z
  have h₁ := he 1 g
  have h₂ := he v⁻¹ g
  rw [inv_one, one_mul] at h₁
  rw [inv_inv] at h₂
  change energy p r v g = ‖u‖ * _
  rw [energy, h₁, h₂, he, hx, real_inner_smul_left]
  have hc : inner ℝ u (spin g) =
      r * inner ℝ (spin 1) (spin g) + p * inner ℝ (spin v⁻¹) (spin g) := by
    unfold u
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [hc]
  field_simp

open Aperanton.Su2OneLinkSharpRow4D (weyl_m0 continuous_chi)
open Aperanton.QuantitativeTuranMarginsForTheActualWilsonCharactersOfSU24D (weyl_zero)

def mass (t r : ℝ) := 2 / Real.pi * J (t * r)

theorem mass_pos (t r : ℝ) : 0 < mass t r :=
  mul_pos (by positivity) (J_pos _)

theorem mass_cont (t : ℝ) : Continuous (mass t) := by
  have hj : Continuous J := continuous_iff_continuousAt.mpr fun x ↦ (J_deriv x).continuousAt
  exact continuous_const.mul (hj.comp (continuous_const.mul continuous_id))

theorem mass_integral (t r : ℝ) :
    (∫ g, Real.exp (t * (r * χ g)) ∂μH) = mass t r := by
  simp_rw [← mul_assoc]
  rw [weyl_m0, mass, J, weyl_zero]

theorem mass_energy (t r : ℝ) :
    (∫ g, Real.exp (t * (r * χ g)) * (r * χ g) ∂μH) = mass t r * value t r := by
  let f := fun g ↦ r * χ g
  have hf : Continuous f := continuous_const.mul continuous_chi
  have hu : ProbabilityTheory.integrableExpSet f μH = univ := by
    refine eq_univ_of_forall fun b ↦ ?_
    exact (Real.continuous_exp.comp (continuous_const.mul hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd := ProbabilityTheory.hasDerivAt_mgf (show t ∈ interior
      (ProbabilityTheory.integrableExpSet f μH) by rw [hu, interior_univ]; trivial)
  have he : ProbabilityTheory.mgf f μH = fun b ↦ mass b r := funext fun b ↦ mass_integral b r
  rw [he] at hd
  have h := (hd.log (mass_pos t r).ne').unique (log_factor_deriv t r)
  rw [mul_comm (mass t r), ← (div_eq_iff (mass_pos t r).ne').mp h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ mul_comm _ _)

theorem energy_swap (p r : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ v, ∫ g, f (energy p r v g) ∂μH ∂μH) =
      ∫ g, ∫ v, f (r * χ g + p * χ v) ∂μH ∂μH := by
  have hc : Continuous (fun q : G × G ↦ f (energy p r q.1 q.2)) := hf.comp
    ((continuous_const.mul (continuous_chi.comp continuous_snd)).add
      (continuous_const.mul (continuous_chi.comp (continuous_fst.mul continuous_snd))))
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦
    integral_mul_right_eq_self (μ := μH) (fun v ↦ f (r * χ g + p * χ v)) g)

theorem product_mass {p r : ℝ} (hp : 6 < p) (hr : r ∈ Icc (0 : ℝ) 6) (t : ℝ) :
    (∫ v, mass t (lengthAt p r v) ∂μH) = mass t r * mass t p := by
  have ha (v : G) : mass t (lengthAt p r v) =
      ∫ g, Real.exp (t * energy p r v g) ∂μH := by
    obtain ⟨x,hx⟩ := energy_pole hp hr v
    simp_rw [hx]
    rw [integral_mul_left_eq_self (μ := μH)
      (fun g ↦ Real.exp (t * (lengthAt p r v * χ g))) x, mass_integral]
  simp_rw [ha]
  rw [energy_swap p r (fun z ↦ Real.exp (t * z))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))]
  simp_rw [mul_add, Real.exp_add, integral_const_mul, mass_integral]
  rw [integral_mul_const, mass_integral]

def density (t r : ℝ) (g : G) := Real.exp (t * (r * χ g))

theorem density_cont (t r : ℝ) : Continuous (density t r) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_chi))

theorem integrate_linear (t p x : ℝ) :
    (∫ v, Real.exp (t * (x + p * χ v)) * (x + p * χ v) ∂μH) =
      Real.exp (t * x) * (x * mass t p + mass t p * value t p) := by
  have hh (v : G) : Real.exp (t * (x + p * χ v)) * (x + p * χ v) =
      Real.exp (t * x) * (x * density t p v + density t p v * (p * χ v)) := by
    rw [mul_add t, Real.exp_add, density]
    ring
  have h₁ := (density_cont t p).integrable_of_hasCompactSupport
    (μ := μH) (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun g ↦ density t p g * (p * χ g)) μH :=
    ((density_cont t p).mul (continuous_const.mul continuous_chi :
    Continuous (fun g ↦ p * χ g))).integrable_of_hasCompactSupport
    (μ := μH) (HasCompactSupport.of_compactSpace _)
  simp_rw [hh]
  rw [integral_const_mul,integral_add (h₁.const_mul x) h₂,integral_const_mul]
  simp only [density, mass_integral, mass_energy]

theorem product_energy {p r : ℝ} (hp : 6 < p) (hr : r ∈ Icc (0 : ℝ) 6) (t : ℝ) :
    (∫ v, mass t (lengthAt p r v) * value t (lengthAt p r v) ∂μH) =
      mass t r * mass t p * (value t r + value t p) := by
  have ha (v : G) : mass t (lengthAt p r v) * value t (lengthAt p r v) =
      ∫ g, Real.exp (t * energy p r v g) * energy p r v g ∂μH := by
    obtain ⟨x,hx⟩ := energy_pole hp hr v
    simp_rw [hx]
    rw [integral_mul_left_eq_self (μ := μH) (fun g ↦
      Real.exp (t * (lengthAt p r v * χ g)) * (lengthAt p r v * χ g)) x, mass_energy]
  simp_rw [ha]
  rw [energy_swap p r (fun z ↦ Real.exp (t * z) * z)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_id)]
  have h₁ := (density_cont t r).integrable_of_hasCompactSupport
    (μ := μH) (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun g ↦ density t r g * (r * χ g)) μH :=
    ((density_cont t r).mul (continuous_const.mul continuous_chi :
    Continuous (fun g ↦ r * χ g))).integrable_of_hasCompactSupport
    (μ := μH) (HasCompactSupport.of_compactSpace _)
  have hx (x : ℝ) : Real.exp (t * x) * (x * mass t p + mass t p * value t p) =
      Real.exp (t * x) * x * mass t p + Real.exp (t * x) * (mass t p * value t p) := by
    ring
  simp_rw [integrate_linear, hx]
  unfold density at h₁ h₂
  rw [integral_add (h₂.mul_const _) (h₁.mul_const _), integral_mul_const, integral_mul_const,
    mass_energy, mass_integral]
  ring

/-- Average over one extra Haar direction, with the original length held fixed. -/
def transfer (p t : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  (∫ v, mass t (lengthAt p r v) * f (lengthAt p r v) ∂μH) / (mass t r * mass t p)

theorem transfer_cont (p t : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (transfer p t f) := by
  have hc := ((mass_cont t).comp (length_cont p)).mul (hf.comp (length_cont p))
  have hh := continuous_parametric_integral_of_continuous (μ := μH)
    (f := fun r v ↦ mass t (lengthAt p r v) * f (lengthAt p r v)) hc isCompact_univ
  rw [Measure.restrict_univ] at hh
  exact hh.div ((mass_cont t).mul continuous_const)
    (fun r ↦ (mul_pos (mass_pos t r) (mass_pos t p)).ne')

theorem transfer_const {p r : ℝ} (hp : 6 < p) (hr : r ∈ Icc (0 : ℝ) 6) (t c : ℝ) :
    transfer p t (fun _ ↦ c) r = c := by
  rw [transfer, integral_mul_const, product_mass hp hr, mul_comm _ c,
    mul_div_cancel_right₀ _ (mul_pos (mass_pos t r) (mass_pos t p)).ne']

theorem transfer_value {p r : ℝ} (hp : 6 < p) (hr : r ∈ Icc (0 : ℝ) 6) (t : ℝ) :
    transfer p t (value t) r = value t r + value t p := by
  rw [transfer, product_energy hp hr, mul_comm _ (_ + _),
    mul_div_cancel_right₀ _ (mul_pos (mass_pos t r) (mass_pos t p)).ne']

theorem length_fixed (p r : ℝ) : Continuous (lengthAt p r) := by
  have h : Continuous (fun v : G ↦ spin v⁻¹) := spin_cont.comp continuous_inv
  have h' : Continuous (fun v : G ↦ p • spin v⁻¹) := (continuous_const (y := p)).smul h
  exact ((continuous_const (y := r • spin 1)).add h').norm

theorem transfer_mono {p r : ℝ} (hp : 6 < p) (hr : r ∈ Icc (0 : ℝ) 6) (t : ℝ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (p - 6) (p + 6), f x ≤ g x) :
    transfer p t f r ≤ transfer p t g r := by
  have hi (u : ℝ → ℝ) (hu : Continuous u) : Integrable
      (fun v ↦ mass t (lengthAt p r v) * u (lengthAt p r v)) μH := by
    have hc : Continuous (lengthAt p r) :=
      length_fixed p r
    exact (((mass_cont t).comp hc).mul (hu.comp hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact div_le_div_of_nonneg_right (integral_mono (hi _ hf) (hi _ hg) (fun v ↦
    mul_le_mul_of_nonneg_left (h _ (length_range (by linarith : 0 ≤ p) hr v))
      (mass_pos _ _).le)) (mul_pos (mass_pos _ _) (mass_pos _ _)).le

def meanLength (p t : ℝ) := transfer p t id

def baseTerm (p t : ℝ) := 2 * (p - 6) - value t (p - 6) + value t p

theorem one_star {p r t : ℝ} (hp : 6 < p) (hr : r ∈ Icc (0 : ℝ) 6)
    (ht : 0 < t) (hw : 1 ≤ t * (p - 6)) :
    0 ≤ 2 * meanLength p t r - value t r - baseTerm p t ∧
    2 * meanLength p t r - value t r - baseTerm p t ≤ 12 / (t * (p - 6)) ^ 2 := by
  let f := fun s ↦ 2 * (s - (p - 6)) - (value t s - value t (p - 6))
  have hf : Continuous f := (continuous_const.mul (continuous_id.sub continuous_const)).sub
    ((value_cont t).sub continuous_const)
  have ha (s : ℝ) (hs : s ∈ Icc (p - 6) (p + 6)) :
      0 ≤ f s ∧ f s ≤ 12 / (t * (p - 6)) ^ 2 := by
    obtain ⟨h₁,h₂⟩ := sharp_increment ht (sub_nonneg.mpr hp.le) hs.1 hw
    refine ⟨h₁,(le_div_iff₀ (pow_pos (by linarith : 0 < t * (p - 6)) 2)).mpr ?_⟩
    rw [mul_comm]
    exact h₂.trans (by linarith only [hs.2])
  have hb := transfer_mono hp hr t (continuous_const (y := (0 : ℝ))) hf
    (fun s hs ↦ (ha s hs).1)
  have hc := transfer_mono hp hr t hf continuous_const (fun s hs ↦ (ha s hs).2)
  rw [transfer_const hp hr] at hb hc
  have he : transfer p t f r = 2 * meanLength p t r - value t r - baseTerm p t := by
    have hd : Continuous (lengthAt p r) :=
      length_fixed p r
    have hi : Integrable (fun v ↦ mass t (lengthAt p r v)) μH :=
      ((mass_cont t).comp hd).integrable_of_hasCompactSupport (μ := μH)
      (HasCompactSupport.of_compactSpace _)
    have hj : Integrable (fun v ↦ mass t (lengthAt p r v) * lengthAt p r v) μH :=
      (((mass_cont t).comp hd).mul hd).integrable_of_hasCompactSupport (μ := μH)
      (HasCompactSupport.of_compactSpace _)
    have hk : Integrable
        (fun v ↦ mass t (lengthAt p r v) * value t (lengthAt p r v)) μH :=
      (((mass_cont t).comp hd).mul ((value_cont t).comp hd))
      |>.integrable_of_hasCompactSupport (μ := μH) (HasCompactSupport.of_compactSpace _)
    have hi' (s : ℝ) : mass t s * f s =
        2 * (mass t s * s) - mass t s * value t s -
          mass t s * (2 * (p - 6) - value t (p - 6)) := by unfold f; ring
    unfold meanLength transfer
    simp_rw [hi', id_eq]
    have hl : Integrable (fun v ↦ 2 * (mass t (lengthAt p r v) * lengthAt p r v) -
        mass t (lengthAt p r v) * value t (lengthAt p r v)) μH :=
      (hj.const_mul _).sub hk
    rw [integral_sub hl (hi.mul_const _),
      integral_sub (hj.const_mul _) hk, integral_const_mul, integral_mul_const,
      product_energy hp hr, product_mass hp hr, baseTerm]
    have h₁ := mass_pos t r
    have h₂ := mass_pos t p
    field_simp
    ring
  rw [← he]
  exact ⟨hb,hc⟩

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

local notation "Y" => (KeptLink N → G)
local notation "σ" => Measure.pi (fun _ : KeptLink N ↦ μH)

def stars (hN : ∀ i, 2 ≤ N i) (t : ℝ) (f : ℝ → ℝ) (U : Y) :=
  decimatedWeight χ t U * ∑ a : CoverLink N, f (radius hN U a)

def box (hN : ∀ i, 2 ≤ N i) (t : ℝ) (f : ℝ → ℝ) :=
  (∫ U : Y, stars hN t f U ∂σ) / wilsonPartition4D G χ t N

theorem stars_integrable (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (t : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable (stars hN t f) σ := by
  have hc : Continuous (stars hN t f) :=
    (continuous_decimatedWeight continuous_chi t).mul
      (continuous_finsetSum _ fun i _ ↦ hf.comp (radius_cont hN hE i))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem box_const (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (t c : ℝ) :
    box hN t (fun _ ↦ c) = (↑(∏ i, N i) : ℝ) * c := by
  simp only [box, stars, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cover_count hN hE]
  rw [integral_mul_const, ← wilsonPartition4D_eq_integral_decimated continuous_chi,
    mul_comm (wilsonPartition4D G χ t N),
    mul_div_cancel_right₀ _ (wilsonPartition4D_pos G continuous_chi t N).ne']

theorem box_congr (hN : ∀ i, 2 ≤ N i) (t : ℝ)
    {f g : ℝ → ℝ} (h : ∀ x ∈ Icc (0 : ℝ) 6, f x = g x) :
    box hN t f = box hN t g := by
  unfold box stars
  exact congrArg (· / _) (integral_congr_ae (Filter.Eventually.of_forall fun U ↦
    congrArg (_ * ·) (Finset.sum_congr rfl fun a _ ↦ h _ (radius_range hN U a))))

theorem box_mono (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (t : ℝ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (0 : ℝ) 6, f x ≤ g x) : box hN t f ≤ box hN t g := by
  refine div_le_div_of_nonneg_right
    (integral_mono (stars_integrable hN hE t hf) (stars_integrable hN hE t hg) ?_)
    (wilsonPartition4D_pos G continuous_chi t N).le
  exact fun U ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun a _ ↦ h _ (radius_range hN U a))) (at_real hN hE U t).le

theorem box_sub (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (t : ℝ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    box hN t (fun r ↦ f r - g r) = box hN t f - box hN t g := by
  have he : stars hN t (fun r ↦ f r - g r) = fun U ↦ stars hN t f U - stars hN t g U := by
    ext U
    rw [stars, Finset.sum_sub_distrib, mul_sub]
    rfl
  unfold box
  rw [he, integral_sub (stars_integrable hN hE t hf) (stars_integrable hN hE t hg), sub_div]

theorem box_mul (hN : ∀ i, 2 ≤ N i) (t c : ℝ) (f : ℝ → ℝ) :
    box hN t (fun r ↦ c * f r) = c * box hN t f := by
  unfold box stars
  simp_rw [← Finset.mul_sum, mul_left_comm (decimatedWeight χ t _) c]
  rw [integral_const_mul, mul_div_assoc]

theorem box_value (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (t : ℝ) :
    box hN t (value t) = ymExpect4D G χ t N (Klitys.plaqSum χ) := by
  have hf := (continuous_wilsonBoltzmann4D G (N := N) continuous_chi t).mul
    (Klitys.continuous_plaqSum continuous_chi)
  have he := integral_linkHaar_eq_iterated hf
  simp only [Pi.mul_apply] at he
  simp_rw [conditional_mean hN hE] at he
  exact congrArg (· / _) he.symm

theorem box_error (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) {p t : ℝ}
    (hp : 6 < p) (ht : 0 < t) (hw : 1 ≤ t * (p - 6)) :
    2 * box hN t (meanLength p t) - ymExpect4D G χ t N (Klitys.plaqSum χ) -
      ↑(∏ i, N i) * baseTerm p t ∈ Icc (0 : ℝ) (↑(∏ i, N i) * (12 / (t * (p - 6)) ^ 2)) := by
  have hh : Continuous (meanLength p t) := transfer_cont p t continuous_id
  have hm : Continuous (fun r ↦ 2 * meanLength p t r) := continuous_const.mul hh
  have he : Continuous (fun r ↦ 2 * meanLength p t r - value t r) := hm.sub (value_cont t)
  have hc : Continuous (fun _ : ℝ ↦ baseTerm p t) := continuous_const
  have hf : Continuous (fun r ↦ 2 * meanLength p t r - value t r - baseTerm p t) := he.sub hc
  have h₁ := box_mono hN hE t continuous_const hf
    (fun _ hr ↦ (one_star hp hr ht hw).1)
  have h₂ := box_mono hN hE t hf continuous_const
    (fun _ hr ↦ (one_star hp hr ht hw).2)
  rw [box_sub hN hE t he hc, box_sub hN hE t hm (value_cont t), box_mul, box_value hN hE,
    box_const hN hE, box_const hN hE] at h₁ h₂
  rw [mul_zero] at h₁
  exact ⟨h₁,h₂⟩

variable (L : ℕ) [NeZero L]

/-- The normalized signed sum of the shifted lengths. -/
def signedLength (p t : ℝ) :=
  2 * box (half_side L) t (meanLength p t) - box (full_side L) t (meanLength p t)

theorem signed_value (t : ℝ) :
    Klitys.defectSlope χ t (2 * L) =
      2 * box (half_side L) t (value t) - box (full_side L) t (value t) := by
  have hL : 0 < 2 * L := by have := NeZero.pos L; omega
  rw [Klitys.defectSlope, Klitys.meanActionHalf_of_pos _ t hL, Klitys.meanActionFull_of_pos _ t hL,
    box_value (half_side L) (half_even L), box_value (full_side L) (full_even L)]

/-- The extra derivative is a single number at every star and cancels exactly. -/
theorem cancel_source {p : ℝ} (hp : 6 < p) (t : ℝ) :
    2 * box (half_side L) t (transfer p t (value t)) -
      box (full_side L) t (transfer p t (value t)) = Klitys.defectSlope χ t (2 * L) := by
  have he (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (h : ∀ i, 2 ≤ N i) (he : ∀ i, Even (N i)) :
      box h t (transfer p t (value t)) = box h t (value t) - ↑(∏ i, N i) * (-value t p) := by
    have hh := box_congr h t (f := transfer p t (value t)) (g := fun r ↦ value t r - -value t p)
      (fun r hr ↦ by rw [transfer_value hp hr, sub_neg_eq_add])
    rw [hh, box_sub h he t (value_cont t) continuous_const, box_const h he]
  rw [he _ (half_side L) (half_even L), he _ (full_side L) (full_even L),
    bulk_identity, signed_value]
  push_cast
  ring

/-- Use one error budget for the two boxes. The errors in the two
    box comparisons have the same sign and their volumes match. -/
theorem signed_error {p t : ℝ} (hp : 6 < p) (ht : 0 < t) (hw : 1 ≤ t * (p - 6)) :
    |Klitys.defectSlope χ t (2 * L) - 2 * signedLength L p t| ≤
      ↑(∏ i, boxFull4D (2 * L) i) * (12 / (t * (p - 6)) ^ 2) := by
  have hL : 0 < 2 * L := by have := NeZero.pos L; omega
  obtain ⟨h₁,h₂⟩ := box_error (half_side L) (half_even L) hp ht hw
  obtain ⟨h₃,h₄⟩ := box_error (full_side L) (full_even L) hp ht hw
  rw [Klitys.defectSlope, Klitys.meanActionHalf_of_pos _ t hL, Klitys.meanActionFull_of_pos _ t hL,
    signedLength, bulk_identity]
  rw [bulk_identity] at h₃ h₄
  push_cast at h₁ h₂ h₃ h₄ ⊢
  exact abs_le.mpr ⟨by linarith only [h₂,h₃], by linarith only [h₁,h₄]⟩

def strength (L : ℕ) (b : ℝ) := 6 + b * (16 * (L : ℝ) ^ 2)

omit [NeZero L] in
theorem strength_sq (b : ℝ) : (strength L b - 6) ^ 2 =
    b ^ 2 * ↑(∏ i, boxFull4D (2 * L) i) := by
  simp [strength, Fin.prod_univ_four, boxFull4D]
  ring

/-- A box-size-independent error for the actual signed derivative, with
    an explicit choice of the auxiliary strength in each pair of boxes. -/
theorem uniform_error {b t : ℝ} (hb : 1 ≤ b) (ht : 1 / 16 ≤ t) :
    |Klitys.defectSlope χ t (2 * L) - 2 * signedLength L (strength L b) t| ≤
      12 / (b * t) ^ 2 := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hc : 1 ≤ (L : ℝ) ^ 2 := by nlinarith
  have hd : 16 ≤ b * (16 * (L : ℝ) ^ 2) :=
    (show (16 : ℝ) ≤ 1 * (16 * (L : ℝ) ^ 2) by linarith).trans
      (mul_le_mul_of_nonneg_right hb (by positivity))
  have hp : 6 < strength L b := by unfold strength; linarith
  have hw : 1 ≤ t * (strength L b - 6) := by
    have hu : 16 ≤ strength L b - 6 := by unfold strength; linarith
    exact le_trans (by norm_num : (1 : ℝ) ≤ 1 / 16 * 16)
      (mul_le_mul ht hu (by norm_num) (by linarith))
  apply le_trans (signed_error L hp (by linarith) hw)
  rw [mul_pow, strength_sq]
  have hv : 0 < (↑(∏ i, boxFull4D (2 * L) i) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i _ ↦ lt_of_lt_of_le (by decide) (full_side L i)
  have hh : 0 < b := by linarith
  have hj : 0 < t := by linarith
  apply le_of_eq
  field_simp

open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D (tangent)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (target target_gt)

theorem tangent_error {b t : ℝ} (hb : 1 ≤ b) (ht : 1 / 16 ≤ t) :
    |tangent L t - 2 * (target t - t) * signedLength L (strength L b) t| ≤
      (target t - t) * (12 / (b * t) ^ 2) := by
  have hu := sub_nonneg.mpr (target_gt (show 0 < t by linarith)).le
  rw [tangent, mul_comm 2 (target t - t), mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hu]
  exact mul_le_mul_of_nonneg_left (uniform_error L hb ht) hu

end
end Aperanton.ShiftingAllSixStapleLengthsOffZeroInTheSignedWilsonSlope4D
