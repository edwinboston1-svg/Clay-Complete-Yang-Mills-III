/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.MeanSquareContractionOfProductsOnArbitrarySetsOfWilsonLinksAtLargeCoupling4D
import Aperanton.OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D
import Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds

/-!
# Signed conditional derivatives of the SU(2) Wilson move

Differentiate under the conditional measure of the actual tilt. Only incident
plaquettes survive the centering. Their coefficients are +3 on the coarse
planes and −1 elsewhere. At zero tilt each term is a mixed Wilson response.
The product expansion retains all its signs. The cut pairing and the large
coupling second moment estimate apply to each fixed choice of incident faces.
-/
set_option autoImplicit false

namespace Aperanton.WilsonTraceDerivative

open MeasureTheory Filter Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Klitys (plaqSum continuous_plaqSum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.BondMoveDecimation4D
open Aperanton.KillingBasisForceIdentity4D (class_shape)
open Aperanton.OneLinkDobrushinColdWindow4D (plaquetteHolonomy4D_update_of_not_mem)
open Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D
open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D
open Aperanton.WilsonConditionalResponse
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
  (hasDerivAt_integral_tilt weight_integral_pos)
open Aperanton.OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D
  (offPlaneSet offPlaneSum plaqSum_eq_coarsePlaneSum_add_offPlaneSum)
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveEnergy continuous_moveEnergy)

noncomputable section

local notation "G" => SU2Group
local notation "μH" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

private lemma bounded {f : G → ℝ} (h : Continuous f) : ∃ c, ∀ g, |f g| ≤ c := by
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨c, fun g ↦ by simpa only [Real.norm_eq_abs] using hc g (Set.mem_univ _)⟩

private def law (f h : G → ℝ) (t : ℝ) (g : G) :=
  Real.exp (f g + t * h g) / ∫ y, Real.exp (f y + t * h y) ∂μH

private lemma law_pos {f h : G → ℝ} (hf : Continuous f) (hh : Continuous h) (t : ℝ) :
    0 < ∫ g, Real.exp (f g + t * h g) ∂μH := by
  obtain ⟨_,hb⟩ := bounded hf
  obtain ⟨_,hc⟩ := bounded hh
  exact weight_integral_pos hf.measurable hh.measurable hb hc t

private lemma law_density {f h : G → ℝ} (hf : Continuous f) (hh : Continuous h) (t : ℝ) :
    Density (law f h t) := by
  have hz := law_pos hf hh t
  refine ⟨(hf.add (continuous_const.mul hh)).rexp.div_const _, fun g ↦
    div_nonneg (Real.exp_pos _).le hz.le, ?_⟩
  unfold law
  rw [integral_div, div_self hz.ne']

private lemma first_law (f h : G → ℝ) (w : G) (t : ℝ) :
    first (law f h t) w =
      (∫ g, χ (w * g) * Real.exp (f g + t * h g) ∂μH) /
      ∫ g, Real.exp (f g + t * h g) ∂μH := by
  unfold first law
  rw [← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun g ↦ by ring)

/-- Conditional covariance of the normalized displaced trace with a local source. -/
def drift (ρ : G → ℝ) (w : G) (h : G → ℝ) :=
  (∫ g, ρ g * centered ρ w g * h g ∂μH) / 2

private lemma quotient_identity {z : ℝ} (hz : 0 < z) (x y b : ℝ) :
    (x * z - y * b) / z ^ 2 / 2 = ((x - y / z * b) / z) / 2 := by
  field_simp

private lemma derivative {f h : G → ℝ} (hf : Continuous f) (hh : Continuous h)
    (w : G) (t : ℝ) :
    HasDerivAt (fun s ↦ first (law f h s) w / 2) (drift (law f h t) w h) t := by
  obtain ⟨_,hb⟩ := bounded hf
  obtain ⟨_,hc⟩ := bounded hh
  have hw : Continuous (fun g ↦ χ (w * g)) := continuous_chi.comp (continuous_const_mul w)
  have hN := hasDerivAt_integral_tilt (μ := μH) hf.measurable hh.measurable hw.measurable
    hb hc (fun g ↦ su2_abs_charPlaq_le_two (w * g)) t
  have hZ := hasDerivAt_integral_tilt (μ := μH) hf.measurable hh.measurable
    (measurable_const (a := (1 : ℝ))) hb hc (Cψ := 1) (fun _ ↦ by norm_num) t
  simp only [one_mul] at hZ
  have hz := law_pos hf hh t
  simp_rw [first_law]
  refine ((hN.div hZ hz.ne').div_const 2).congr_deriv ?_
  let W := fun g ↦ Real.exp (f g + t * h g)
  let a := first (law f h t) w
  have hW : Continuous W := (hf.add (continuous_const.mul hh)).rexp
  have h₁ : Integrable (fun g ↦ χ (w * g) * h g * W g) μH :=
    integrable_haar ((hw.mul hh).mul hW)
  have h₂ : Integrable (fun g ↦ h g * W g) μH := integrable_haar (hh.mul hW)
  have hd (g : G) : law f h t g * centered (law f h t) w g * h g =
      (χ (w * g) * h g * W g - a * (h g * W g)) / (∫ y, W y ∂μH) := by
    unfold centered a law W
    ring
  unfold drift
  simp_rw [hd]
  rw [integral_div, integral_sub h₁ (h₂.const_mul a), integral_const_mul]
  unfold a W
  rw [first_law]
  exact quotient_identity hz _ _ _

private lemma centered_zero {ρ : G → ℝ} (hρ : Density ρ) (w : G) :
    (∫ g, ρ g * centered ρ w g ∂μH) = 0 := by
  have hi : Integrable (fun g ↦ ρ g * χ (w * g)) μH :=
    integrable_haar (hρ.cont.mul (continuous_chi.comp (continuous_const_mul w)))
  simp only [centered, mul_sub]
  rw [integral_sub hi ((integrable_haar hρ.cont).mul_const _), integral_mul_const,
    hρ.one, one_mul]
  exact sub_self _

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => (Link4D N → G)

/-- The genuine one-link conditional law with the full Wilson action and source H. -/
def moving (β : ℝ) (e : Link4D N) (U : X) (H : X → ℝ) (t : ℝ) :=
  Aperanton.Measure.cond μH
    (fun V ↦ Real.exp (t * H V) * wilsonBoltzmann4D χ β V) e U

theorem moving_zero (β : ℝ) (e : Link4D N) (U : X) (H : X → ℝ) :
    moving β e U H 0 = bond β e U := by
  simp only [moving, bond, zero_mul, Real.exp_zero, one_mul]

private lemma moving_eq (β : ℝ) (e : Link4D N) (U : X) (H : X → ℝ) (t : ℝ) :
    moving β e U H t = law (fun g ↦ β * plaqSum χ (Function.update U e g))
      (fun g ↦ H (Function.update U e g)) t := by
  funext g
  simp only [moving, Aperanton.Measure.cond, Aperanton.Measure.zsite, law,
    Aperanton.Klitys.wilsonBoltzmann4D_eq_exp_plaqSum, Real.exp_add,
    mul_comm (Real.exp (t * _))]

theorem derivative_cond (β : ℝ) (e : Link4D N) (U : X) {H : X → ℝ} (hH : Continuous H)
    (w : G) (t : ℝ) :
    HasDerivAt (fun s ↦ first (moving β e U H s) w / 2)
      (drift (moving β e U H t) w (fun g ↦ H (Function.update U e g))) t := by
  have hu : Continuous (fun g : G ↦ Function.update U e g) :=
    continuous_const.update e continuous_id
  simp_rw [moving_eq]
  exact derivative (continuous_const.mul ((continuous_plaqSum continuous_chi).comp hu))
    (hH.comp hu) w t

/-- Each plaquette is charged +3 on a coarse plane and −1 off it. -/
def charge (p : Plaquette4D N) : ℝ := if p ∈ offPlaneSet N then -1 else 3

def face (β : ℝ) (p : Plaquette4D N) (U : X) := β * χ (plaquetteHolonomy4D U p)

omit [∀ i, NeZero (N i)] in
theorem face_cont (β : ℝ) (p : Plaquette4D N) : Continuous (face β p) :=
  continuous_const.mul (continuous_chi.comp (continuous_plaquetteHolonomy4D G p))

variable {M : Fin 4 → ℕ} [∀ i, NeZero (M i)]

theorem move_sum (hn : ∀ i, N i = 2 * M i) (β : ℝ) (U : X) :
    moveEnergy M χ β U = ∑ p, charge p * face β p U := by
  have h (p : Plaquette4D N) : charge p * face β p U =
      β * (3 * χ (plaquetteHolonomy4D U p) -
        (if p ∈ offPlaneSet N then 4 * χ (plaquetteHolonomy4D U p) else 0)) := by
    unfold charge face
    split <;> ring
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.filter_mem_eq_of_subset (Finset.subset_univ _), ← Finset.mul_sum]
  change moveEnergy M χ β U = β * (3 * plaqSum χ U - 4 * offPlaneSum χ U)
  unfold moveEnergy
  rw [plaqSum_eq_coarsePlaneSum_add_offPlaneSum hn]
  ring

/-- The response of one link to the source on a single plaquette. -/
def impact (β : ℝ) (e : Link4D N) (U : X) (w : G) (p : Plaquette4D N) :=
  deriv (fun t ↦ first (moving β e U (face β p) t) w / 2) 0

theorem impact_eq (β : ℝ) (e : Link4D N) (U : X) (w : G) (p : Plaquette4D N) :
    impact β e U w p =
      drift (bond β e U) w (fun g ↦ face β p (Function.update U e g)) := by
  rw [impact, (derivative_cond β e U (face_cont β p) w 0).deriv, moving_zero]

private lemma incident_sum (hn : ∀ i, N i = 2 * M i) (β : ℝ) (e : Link4D N)
    (U : X) (w : G) {ρ : G → ℝ} (hρ : Density ρ) :
    drift ρ w (fun g ↦ moveEnergy M χ β (Function.update U e g)) =
      ∑ p ∈ linkStaplePlaquettes N e, charge p *
        drift ρ w (fun g ↦ face β p (Function.update U e g)) := by
  let d := fun p : Plaquette4D N ↦ charge p *
    drift ρ w (fun g ↦ face β p (Function.update U e g))
  have hz (p : Plaquette4D N) (hp : p ∉ linkStaplePlaquettes N e) : d p = 0 := by
    have ho := mt (mem_linkStaplePlaquettes_iff e p).mpr hp
    simp only [d, drift, face, plaquetteHolonomy4D_update_of_not_mem U ho]
    rw [integral_mul_const, centered_zero hρ w]
    ring
  have hall : (∑ p, d p) = ∑ p ∈ linkStaplePlaquettes N e, d p :=
    (Finset.sum_subset (Finset.subset_univ _) (fun p _ hp ↦ hz p hp)).symm
  change _ = ∑ p ∈ linkStaplePlaquettes N e, d p
  rw [← hall]
  have hu : Continuous (fun g : G ↦ Function.update U e g) :=
    continuous_const.update e continuous_id
  let B := fun g ↦ ρ g * centered ρ w g
  have hB : Continuous B :=
    hρ.cont.mul ((continuous_chi.comp (continuous_const_mul w)).sub continuous_const)
  let L := fun (p : Plaquette4D N) (g : G) ↦
    charge p * (B g * face β p (Function.update U e g))
  have hi (p : Plaquette4D N) : Integrable (L p) μH :=
    integrable_haar (continuous_const.mul (hB.mul ((face_cont β p).comp hu)))
  have hx (g : G) : B g * moveEnergy M χ β (Function.update U e g) = ∑ p, L p g := by
    rw [move_sum hn, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ ↦ mul_left_comm _ _ _)
  change (∫ g, B g * moveEnergy M χ β (Function.update U e g) ∂μH) / 2 = _
  simp_rw [hx]
  rw [integral_finsetSum _ (fun p _ ↦ hi p), Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  unfold L d drift B
  rw [integral_const_mul]
  ring

/-- Exact incidence formula at every point of the move, with the conditional
density at that point. Only the plaquettes of e survive centering. -/
theorem derivative_move (hn : ∀ i, N i = 2 * M i) (β : ℝ) (e : Link4D N)
    (U : X) (w : G) (t : ℝ) :
    HasDerivAt (fun s ↦ first (moving β e U (moveEnergy M χ β) s) w / 2)
      (∑ p ∈ linkStaplePlaquettes N e, charge p *
        drift (moving β e U (moveEnergy M χ β) t) w
          (fun g ↦ face β p (Function.update U e g))) t := by
  have hc : Continuous (moveEnergy M χ β : X → ℝ) := continuous_moveEnergy continuous_chi β
  have hu : Continuous (fun g : G ↦ Function.update U e g) :=
    continuous_const.update e continuous_id
  have hρ : Density (moving β e U (moveEnergy M χ β) t) := by
    rw [moving_eq]
    exact law_density (continuous_const.mul ((continuous_plaqSum continuous_chi).comp hu))
      (hc.comp hu) t
  exact (derivative_cond β e U hc w t).congr_deriv (incident_sum hn β e U w hρ)

/-- The signed sum of the six actual conditional derivatives at Wilson's endpoint. -/
theorem derivative_move_zero (hn : ∀ i, N i = 2 * M i) (β : ℝ)
    (e : Link4D N) (U : X) (w : G) :
    HasDerivAt (fun t ↦ first (moving β e U (moveEnergy M χ β) t) w / 2)
      (∑ p ∈ linkStaplePlaquettes N e, charge p * impact β e U w p) 0 := by
  simp only [impact_eq]
  simpa only [moving_zero] using derivative_move hn β e U w 0


/-- Expand the product of the conditional derivatives without dropping any
sign. The inner product chooses one incident face for each distinct link.
No independence of the exterior fields is used. -/
theorem derivative_expansion (hn : ∀ i, N i = 2 * M i) (β : ℝ) (T : Finset (Link4D N))
    (U : X) (w : Link4D N → G) :
    (∏ e ∈ T, deriv (fun t ↦ first (moving β e U (moveEnergy M χ β) t) (w e) / 2) 0) =
      ∑ p ∈ Finset.pi (β := fun _ : Link4D N ↦ Plaquette4D N) T (linkStaplePlaquettes N),
        ∏ e ∈ T.attach, charge (p e.val e.property) *
          impact β e.val U (w e.val) (p e.val e.property) := by
  have hd (e : Link4D N) := (derivative_move_zero hn β e U (w e)).deriv
  simp_rw [hd]
  exact Finset.prod_sum (κ := fun _ : Link4D N ↦ Plaquette4D N)
    T (linkStaplePlaquettes N) (fun e p ↦ charge p * impact β e U (w e) p)

/-- Continuous closing directions on the entire box give the mixed coefficient
before any averaging. -/
theorem impact_mixed (hN : ∀ i, 2 ≤ N i) (e : Link4D N)
    {p : Plaquette4D N} (hp : p ∈ linkStaplePlaquettes N e) :
    ∃ v : X → G, Continuous v ∧
      ∀ (β : ℝ) (U : X) (w : G), impact β e U w p = mixed β e U w (v U) := by
  obtain ⟨V,hV,hg⟩ := class_shape hN e hp chi_conj_all chi_inv_all
  refine ⟨fun U ↦ (U e)⁻¹ * V U, (continuous_apply e).inv.mul hV, ?_⟩
  intro β U w
  let v := (U e)⁻¹ * V U
  let ρ := bond β e U
  have hd : Density ρ := bond_density β e U
  have ht (g : G) : face β p (Function.update U e g) = β * χ (v * g) := by
    rw [face, update_eq_linkMul, hg, ← mul_assoc]
    rw [class_comm chi_conj_all (V U * g) (U e)⁻¹, ← mul_assoc]
  let B := fun g ↦ ρ g * centered ρ w g
  have hB : Continuous B :=
    hd.cont.mul ((continuous_chi.comp (continuous_const_mul w)).sub continuous_const)
  have hi : Integrable (fun g ↦ B g * χ (v * g)) μH :=
    integrable_haar (hB.mul (continuous_chi.comp (continuous_const_mul v)))
  have he (g : G) : ρ g * (centered ρ w g * centered ρ v g) =
      B g * χ (v * g) - B g * first ρ v := by
    rw [← mul_assoc]
    exact mul_sub (B g) _ _
  rw [impact_eq, drift, mixed]
  change (∫ g, B g * face β p (Function.update U e g) ∂μH) / 2 =
    β / 2 * ∫ g, ρ g * (centered ρ w g * centered ρ v g) ∂μH
  simp_rw [he, ht, mul_left_comm (B _) β]
  rw [integral_const_mul, integral_sub hi ((integrable_haar hB).mul_const _),
    integral_mul_const, show (∫ g, B g ∂μH) = 0 from centered_zero hd w]
  ring


/-- The signed contribution along one choice of an incident plaquette per link. -/
def word (β : ℝ) (T : Finset (Link4D N)) (p : Link4D N → Plaquette4D N)
    (w : Link4D N → X → G) (U : X) :=
  ∏ e ∈ T, charge (p e) * impact β e U (w e U) (p e)

private lemma word_eq (hN : ∀ i, 2 ≤ N i) (p : Link4D N → Plaquette4D N)
    (hp : ∀ e, p e ∈ linkStaplePlaquettes N e) :
    ∃ v : Link4D N → X → G, (∀ e, Continuous (v e)) ∧
      ∀ (β : ℝ) (T : Finset (Link4D N)) (w : Link4D N → X → G) (U : X),
      word β T p w U = (∏ e ∈ T, charge (p e)) *
        ∏ e ∈ T, mixed β e U (w e U) (v e U) := by
  choose v hv hd using fun e ↦ impact_mixed hN e (hp e)
  refine ⟨v, hv, fun β T w U ↦ ?_⟩
  simp only [word, hd, Finset.prod_mul_distrib]

/-- At all nonnegative couplings keep the sign and every incidence weight in a
pairing against an arbitrary continuous observable under the same Wilson law. -/
theorem signed_word (hN : ∀ i, 2 ≤ N i) {μ : Fin 4} {l : ℕ} (hl : N μ = 2 * l)
    (hl' : 2 ≤ l) {β : ℝ} (hβ : 0 ≤ β) (T : Finset (Link4D N))
    (hT : ∀ e ∈ T, normalCut μ l e) (p : Link4D N → Plaquette4D N)
    (hp : ∀ e, p e ∈ linkStaplePlaquettes N e)
    (w : Link4D N → X → G) (hw : ∀ e, Continuous (w e)) {F : X → ℝ} (hF : Continuous F) :
    ymExpect4D G χ β N (fun U ↦ word β T p w U * F U) ^ 2 ≤
      (∏ e ∈ T, charge (p e)) ^ 2 * ((if 72 ≤ β then 49 / 1250 else 3 / 5) ^ T.card *
        ymExpect4D G χ β N (fun U ↦ F U ^ 2)) := by
  obtain ⟨v,hv,he⟩ := word_eq hN p hp
  simp_rw [he, mul_assoc (∏ e ∈ T, charge (p e))]
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left (signed_cut_pairing hN hl hl' hβ T hT w v hw hv hF)
    (sq_nonneg _)

/-- Even after charging +3 or −1 at every chosen face, the square decreases
at large coupling on arbitrary sets of distinct links. -/
theorem word_large :
    ∀ᶠ β : ℝ in atTop, ∀ {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (n : Fin 4 → ℕ),
      (∀ i, N i = 2 * n i) → ∀ (T : Finset (Link4D N)) (p : Link4D N → Plaquette4D N),
      (∀ e, p e ∈ linkStaplePlaquettes N e) →
      ∀ w : Link4D N → (Link4D N → G) → G, (∀ e, Continuous (w e)) →
      ymExpect4D G χ β N (fun U ↦ word β T p w U ^ 2) ≤ (7 / 20) ^ T.card := by
  filter_upwards [arbitrary_link_product] with β H
  intro N _ n hn T p hp w hw
  have hN : ∀ i, 2 ≤ N i := fun i ↦ by
    have := NeZero.pos (N i)
    have := hn i
    omega
  obtain ⟨v,hv,he⟩ := word_eq hN p hp
  simp_rw [he, mul_pow]
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
  have hb : (∏ e ∈ T, charge (p e)) ^ 2 ≤ (9 : ℝ) ^ T.card := by
    rw [← Finset.prod_pow, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _)
      (fun e _ ↦ by unfold charge; split <;> norm_num)
  refine (mul_le_mul_of_nonneg_left (H n hn T w v hw hv) (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ (7 / 180) ^ T.card)).trans_eq ?_
  rw [← mul_pow]
  norm_num

end
end Aperanton.WilsonTraceDerivative
