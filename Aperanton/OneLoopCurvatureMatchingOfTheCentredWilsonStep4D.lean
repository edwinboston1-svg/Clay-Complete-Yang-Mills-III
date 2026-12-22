/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.Section5ToIntegralBridge4D
import Aperanton.F4Spin9DoorOnThe26
import Aperanton.VelocitiesOfWordsAndCharacterSecondDerivativeAtAUnitStart4D
import Aperanton.OneLoopBackgroundDetShift4D
import Aperanton.MonopoleFreeOpenCylinder4D
import Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
import Aperanton.AnalyticHalfOfTheLawOfTheLogarithmOfTheOneLoopChargedPart4D
import Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
import Aperanton.PeriodicComparisonOfTheCentredWilsonFluctuationAtSecondOrder4D

/-!
# One-loop curvature matching of the centred Wilson step

Take the SU(2) coupling y multiplying the unnormalized fundamental character.
Use a cosine background of fundamental angle 4η times the wave and twice
that angle on the charged plane. The classical coefficient is
8 |Λ| (2 − 2 cos (2π/n)) y. In this normalization matching the curvatures
of consecutive quadratic integrals lowers the coupling by 11 log 2 / (6π²)
to leading order. The inverse matching raises it by the same amount.

* `classical_coefficient` bounds the fourth-order remainder of the Wilson
  energy. `charged_quadratic` and `neutral_quadratic` evaluate the two forms
  by differentiating plaquette holonomies and adding the divergence square.
* `orbit_is_gauge_velocity`, `ghost_gram` and `gauge_nondegenerate` identify
  the Jacobian of that gauge condition. `link_density`, `gauge_volume` and
  `chart_difference` treat the Haar and chart factors.
* `gaussian_formula` evaluates the integrals in real coordinates.
  `gaugeFixedWeight_count` pairs complementary neutral momenta. The charged
  plane contributes one complex integral per momentum.
* `measured_split` gives the second derivative of the vacuum-subtracted
  logarithm on the antiperiodic momentum grid in terms of the fluctuation
  and the retained Schur determinant. `fluctuationChange_summable` controls
  the cost of changing the integrated part to either periodic geometry.
* `curvature_matching` and `one_loop_inverse` identify both matched
  couplings uniquely. `matching_errors_summable` sums the finite-side
  errors at arbitrary positive sharpnesses along the dyadic tower.
-/

namespace Aperanton.OneLoopCurvatureMatchingOfTheCentredWilsonStep4D

open Finset Filter Topology Matrix
open scoped ComplexConjugate
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.MonopoleFreeOpenCylinder4D (su2DiagRot su2DiagRot_zero su2DiagRot_inv
  su2DiagRot_mul su2HalfTrace su2HalfTrace_diagRot)
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
  (abs_cos_sub_one_add_half_sq_le)
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.AnalyticHalfOfTheLawOfTheLogarithmOfTheOneLoopChargedPart4D
open Aperanton.Klitys (su2OneLoopStep)

set_option autoImplicit false
noncomputable section

/-! ## The fundamental plaquette on a cosine background -/

def mode (n i : ℕ) : ℝ := cs n (2 * i)

def slope (n i : ℕ) : ℝ := 4 * (mode n (i + 1) - mode n i)

def dispersion (n : ℕ) : ℝ := 2 - 2 * Real.cos (2 * Real.pi / n)

theorem dispersion_pos {n : ℕ} (hn : 2 ≤ n) : 0 < dispersion n := by
  have hd : dispersion n ≠ 0 := by
    intro he
    have ht := phat_ne_zero n hn
    rw [phat_eq, ← show dispersion n = 2 - 2 * Real.cos (2 * Real.pi / n) from rfl] at ht
    exact ht (by rw [he, Complex.ofReal_zero])
  exact lt_of_le_of_ne (by unfold dispersion; linarith [Real.cos_le_one (2 * Real.pi / n)]) hd.symm

theorem mode_link (n i : ℕ) :
    cos2 (complexPhases n) i = 2 * (mode n i : ℂ) := complex_e_add_cj n (2 * i)

theorem mode_shift {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : ZMod n) :
    mode n (x + 1).val = mode n (x.val + 1) := by
  rw [ZMod.val_add, ZMod.val_one'' (by omega)]
  have hx := x.val_lt
  by_cases he : x.val + 1 = n
  · rw [he, Nat.mod_self, mode, mode, Nat.mul_zero, ← zero_add (2 * n), cs_add_two_mul n (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

def background (N : Fin 4 → ℕ) (η : ℝ) : Link4D N → SU2Group :=
  fun e ↦ if e.2 = 1 then su2DiagRot (4 * η * mode (N 0) (e.1 0).val) else 1

abbrev Plane := {p : Fin 4 × Fin 4 // p.1 < p.2}

def active : Plane := ⟨(0, 1), by decide⟩

theorem background_plaquette {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (hn : 2 ≤ N 0) (η : ℝ)
    (x : Site4D N) (p : Plane) :
    plaquetteHolonomy4D (background N η) (x, p) =
      if p = active then su2DiagRot (η * slope (N 0) (x 0).val) else 1 := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  change i < j at hij
  by_cases h : j = 1
  · subst j
    have hi : i = 0 := by omega
    subst i
    rw [ite_eq_left (show (⟨(0, 1), hij⟩ : Plane) = active from rfl)]
    simp only [plaquetteHolonomy4D, background, shiftSite4D, zero_ne_one, ite_false,
      ite_true,
      Function.update_self, one_mul, inv_one, mul_one, mode_shift hn,
      su2DiagRot_inv, su2DiagRot_mul]
    congr 1
    unfold slope
    ring
  · have he : (⟨(i, j), hij⟩ : Plane) ≠ active :=
      fun e ↦ h (congrArg (fun p : Plane ↦ p.val.2) e)
    have hj : (0 : Fin 4) ≠ j := by omega
    rw [ite_eq_right he]
    by_cases hi : i = 1 <;>
      simp [plaquetteHolonomy4D, background, h, hi, shiftSite4D, hj]

theorem fundamental_angle (t : ℝ) :
    su2GaugeCarrier.wilsonPlaq (su2DiagRot t) = 2 * Real.cos t := by
  have h := su2HalfTrace_diagRot t
  change su2GaugeCarrier.wilsonPlaq (su2DiagRot t) / 2 = _ at h
  linarith

/-- Excess of the negative logarithm over the zero background. Both
weights use the normalized fundamental SU(2) carrier in the Wilson integral. -/
def excess (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (y η : ℝ) : ℝ :=
  Real.log (wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq y (background N 0)) -
    Real.log (wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq y (background N η))

theorem excess_eq {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (hn : 2 ≤ N 0) (y η : ℝ) :
    excess N y η =
      y * ∑ x : Site4D N, (2 - 2 * Real.cos (η * slope (N 0) (x 0).val)) := by
  simp only [excess, wilsonBoltzmann4D, Real.log_exp, wilsonAction4D, ← mul_sub,
    ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem active (Finset.mem_univ _)]
  · simp only [background_plaquette hn, ite_true, fundamental_angle, zero_mul, Real.cos_zero,
      mul_one]
  · intro p _ hp
    simp only [background_plaquette hn, ite_eq_right hp, sub_self]

/-! ## Counting the layers of the torus and evaluating their energy -/

theorem site_sum {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (f : ℕ → ℝ) :
    (N 0 : ℝ) * (∑ x : Site4D N, f (x 0).val) =
      (Fintype.card (Site4D N) : ℝ) * ∑ i ∈ range (N 0), f i := by
  let e : Fin (N 0) ≃ ZMod (N 0) :=
    ⟨fun i ↦ (i.val : ZMod (N 0)), fun x ↦ ⟨x.val, x.val_lt⟩,
      fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt), ZMod.natCast_zmod_val⟩
  have he (i : Fin (N 0)) : (e i).val = i.val := ZMod.val_natCast_of_lt i.isLt
  have ha (x : Site4D N) :
      ∑ i : ZMod (N 0), f (x 0 + i).val = ∑ i ∈ range (N 0), f i := by
    refine (Equiv.sum_comp (Equiv.addLeft (x 0)) (fun i ↦ f i.val)).trans ?_
    rw [← Equiv.sum_comp e (fun i ↦ f i.val), ← Fin.sum_univ_eq_sum_range f]
    simp only [he]
  have hb (i : ZMod (N 0)) :
      ∑ x : Site4D N, f (x 0 + i).val = ∑ x : Site4D N, f (x 0).val := by
    let w : Site4D N := Function.update 0 0 i
    have hw : w 0 = i := Function.update_self _ _ _
    simpa only [Equiv.coe_addRight, Pi.add_apply, hw] using
      Equiv.sum_comp (Equiv.addRight w) (fun x ↦ f (x 0).val)
  have h := Finset.sum_comm (s := univ) (t := univ)
    (f := fun (x : Site4D N) (i : ZMod (N 0)) ↦ f (x 0 + i).val)
  simpa only [ha, hb, sum_const, card_univ, ZMod.card, nsmul_eq_mul] using h.symm

theorem slope_sq_sum (n : ℕ) (hn : 3 ≤ n) :
    ∑ i ∈ range n, slope n i ^ 2 = (n : ℝ) * (8 * dispersion n) := by
  let D := complexPhases n
  let c := cos2 D
  have L := complexPhases_law n (by omega)
  have ha : ∑ i ∈ range n, c i * c i = 2 * n := by
    rw [← list_range_sum_eq]
    exact L.sum_cos_sq hn
  have hb : ∑ i ∈ range n, c (i + 1) * c (i + 1) = 2 * n := by
    rw [← list_range_sum_eq]
    exact L.sum_cos_succ_sq hn
  have hc : ∑ i ∈ range n, c i * c (i + 1) = (D.e 2 + D.cj (D.e 2)) * n := by
    rw [← list_range_sum_eq]
    exact L.sum_cos_cos_succ hn
  have h (i : ℕ) : (slope n i : ℂ) ^ 2 =
      4 * (c (i + 1) * c (i + 1) + c i * c i - 2 * (c i * c (i + 1))) := by
    simp only [c, D, mode_link, slope]
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, show (dispersion n : ℂ) = phat n from (phat_eq n).symm]
  simp only [Complex.ofReal_pow, h, ← Finset.mul_sum, sum_sub_distrib, sum_add_distrib, ha, hb, hc]
  unfold D phat
  ring

theorem slope_sq_sites {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (hn : 3 ≤ N 0) :
    (∑ x : Site4D N, slope (N 0) (x 0).val ^ 2) =
      8 * Fintype.card (Site4D N) * dispersion (N 0) := by
  have h := site_sum (N := N) (fun i ↦ slope (N 0) i ^ 2)
  rw [slope_sq_sum _ hn] at h
  apply mul_left_cancel₀ (show (N 0 : ℝ) ≠ 0 by positivity)
  rw [h]
  ring

def normalization (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :=
  8 * (Fintype.card (Site4D N) : ℝ) * dispersion (N 0)

/-- Explicit error of order four for the Wilson background itself. -/
theorem classical_coefficient {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
    (hn : 3 ≤ N 0) (y η : ℝ) :
    |excess N y η - η ^ 2 * normalization N * y| ≤
      |y| * η ^ 4 * ∑ x : Site4D N, slope (N 0) (x 0).val ^ 4 := by
  let s (x : Site4D N) := slope (N 0) (x 0).val
  have hnorm : normalization N = ∑ x, s x ^ 2 := (slope_sq_sites hn).symm
  have ht : η ^ 2 * normalization N * y = y * ∑ x, (η * s x) ^ 2 := by
    simp only [hnorm, mul_pow, ← Finset.mul_sum]
    ring
  rw [excess_eq (by omega), ht, ← mul_sub, abs_mul, ← Finset.sum_sub_distrib, mul_assoc,
    Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  have h := abs_cos_sub_one_add_half_sq_le (η * s x)
  change |2 - 2 * Real.cos (η * s x) - (η * s x) ^ 2| ≤ η ^ 4 * s x ^ 4
  rw [← mul_pow]
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem cube_normalization (n : ℕ) [NeZero n] :
    normalization (fun _ ↦ n) = 8 * (n : ℝ) ^ 4 * dispersion n := by
  rw [normalization, card_site4D, Fin.prod_univ_four]
  push_cast
  ring

/-! ## From the symmetry-reduced sum to the eight aliases of each retained momentum -/

open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.VariableSharpnessOfTheStapledJet4D
open Aperanton.VariableSharpnessStepOfTheCentredMapOnTheInstrument4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D

def boxSum (n : ℕ) (g : ℕ → ℕ → ℕ → ℂ) :=
  ∑ p ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n, g p q r

theorem box_add (n : ℕ) (f g : ℕ → ℕ → ℕ → ℂ) :
    boxSum n (fun p q r ↦ f p q r + g p q r) = boxSum n f + boxSum n g := by
  simp only [boxSum, sum_add_distrib]

def aliases (M : ℕ) (g : ℕ → ℕ → ℕ → ℂ) (p q r : ℕ) :=
  ∑ k : Fin 8,
    let t := aliasTriple M p q r k
    g t.1 t.2.1 t.2.2

theorem aliases_eq (M : ℕ) (g : ℕ → ℕ → ℕ → ℂ) (p q r : ℕ) :
    aliases M g p q r =
      g p q r + g (M + p) q r + g p (M + q) r + g (M + p) (M + q) r +
      g p q (M + r) + g (M + p) q (M + r) + g p (M + q) (M + r) +
      g (M + p) (M + q) (M + r) := by
  unfold aliases
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  norm_num [aliasTriple, Nat.add_comm _ M]
  ring

theorem box_aliases (M : ℕ) (g : ℕ → ℕ → ℕ → ℂ) :
    boxSum (2 * M) g = boxSum M (aliases M g) := by
  simp only [boxSum, aliases_eq, two_mul, Finset.sum_range_add, sum_add_distrib]
  ring

def vector (n : ℕ) (c : Bool) (p q r : ℕ) :=
  logDetJet2 (vecOp (complexPhases n) n c c p q r)

def ghost (n p q r : ℕ) := logDetJet2 (ghOp (complexPhases n) n p q r)

theorem charged_box (M : ℕ) (hM : 2 ≤ M) :
    oneLoopVecSum (2 * M) = boxSum (2 * M) (vector (2 * M) true) := by
  have hn : 3 ≤ 2 * M := by omega
  rw [oneLoopVecSum_closed M hM]
  simp only [boxSum, vector, vecOp_logDetJet2_complex _ hn, momVec_charged _ hn,
    Complex.ofReal_sum]

theorem ghost_box (M : ℕ) (hM : 2 ≤ M) :
    oneLoopGhSum (2 * M) = boxSum (2 * M) (ghost (2 * M)) := by
  have hn : 3 ≤ 2 * M := by omega
  rw [oneLoopGhSum_closed M hM]
  simp only [boxSum, ghost, ghOp_logDetJet2_complex _ hn, momGh_closed _ hn,
    Complex.ofReal_sum]

theorem neutral_box (M : ℕ) (hM : 2 ≤ M) :
    oneLoopNeuSum (2 * M) = boxSum (2 * M) (vector (2 * M) false) := by
  have hn : 3 ≤ 2 * M := by omega
  have h₀ : 0 < 2 * M := by omega
  simp only [oneLoopNeuSum, boxSum, vector, vecOp_logDetJet2_complex _ hn, momVec_neutral]
  exact weightedTriples_sum_box M (neuG (2 * M)) (neuG_symm _)
    (fun _ b c h ↦ neuG_reflect_fst _ h₀ h b c)
    (fun a _ c h ↦ neuG_reflect_snd _ h₀ a h c)
    (fun a b _ h ↦ neuG_reflect_trd _ h₀ a b h)

def determinantReading (n : ℕ) :=
  oneLoopVecSum n - 2 * oneLoopGhSum n + 1 / 2 * oneLoopNeuSum n

theorem determinant_aliases (M : ℕ) (hM : 2 ≤ M) :
    determinantReading (2 * M) =
      boxSum M (fun p q r ↦ aliases M (vector (2 * M) true) p q r -
        2 * aliases M (ghost (2 * M)) p q r + 1 / 2 * aliases M (vector (2 * M) false) p q r) := by
  rw [determinantReading, charged_box M hM, ghost_box M hM, neutral_box M hM, box_aliases,
    box_aliases, box_aliases]
  simp only [boxSum, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]

/-! ## Curvature in the kernel coupling -/

def unitCurvature (n : ℕ) := 8 * (n : ℝ) ^ 4 * dispersion n

theorem unitCurvature_pos {n : ℕ} (hn : 2 ≤ n) : 0 < unitCurvature n := by
  unfold unitCurvature
  have := dispersion_pos hn
  have : 0 < n := by omega
  positivity

theorem unitCurvature_lower {n : ℕ} (hn : 2 ≤ n) :
    128 * (n : ℝ) ^ 2 ≤ unitCurvature n := by
  have hp : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  have h := Real.mul_le_sin (show 0 ≤ Real.pi / n by positivity)
    (show Real.pi / n ≤ Real.pi / 2 from div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hp)
  rw [show 2 / Real.pi * (Real.pi / n) = 2 / n by field_simp] at h
  have hd : dispersion n = 4 * Real.sin (Real.pi / n) ^ 2 := by
    rw [dispersion, mul_div_assoc, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi / n)]
  rw [unitCurvature, hd]
  calc
    128 * (n : ℝ) ^ 2 = 8 * (n : ℝ) ^ 4 * (4 * (2 / (n : ℝ)) ^ 2) := by field_simp; ring
    _ ≤ _ := by gcongr

def matched (n : ℕ) (y : ℝ) :=
  (unitCurvature n * y + (determinantReading n).re) / unitCurvature n

theorem matched_eq {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    matched n y = y + oneLoopBackgroundShift n / 2 := by
  have h := (unitCurvature_pos hn).ne'
  have hu : 4 * (n : ℝ) ^ 4 * dispersion n ≠ 0 := by
    have hp := dispersion_pos hn
    have : 0 < n := by omega
    positivity
  change _ = y + 1 / (4 * (n : ℝ) ^ 4 * dispersion n) * (determinantReading n).re / 2
  rw [matched, add_div, mul_div_cancel_left₀ _ h,
    show unitCurvature n = 2 * (4 * (n : ℝ) ^ 4 * dispersion n) by unfold unitCurvature; ring]
  field_simp

/-- One downward doubling of the regulator length at fixed bare coupling.
The second-order coefficient of the classical weight sets the units. -/
theorem matched_descent (M : ℕ) (hM : 2 ≤ M) (y : ℝ) :
    |matched (4 * M) y - matched (2 * M) y + su2OneLoopStep| ≤
      608522355 / (2 * Real.sqrt M) := by
  have h := abs_oneLoopLine_gain_sub_le 0 M hM
  unfold oneLoopLine at h
  rw [matched_eq (by omega), matched_eq (by omega)]
  rw [show y + oneLoopBackgroundShift (4 * M) / 2 - (y + oneLoopBackgroundShift (2 * M) / 2) +
      su2OneLoopStep = -((0 - oneLoopBackgroundShift (4 * M) -
        (0 - oneLoopBackgroundShift (2 * M)) - 2 * su2OneLoopStep) / 2) by ring,
    abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

theorem matched_gain (M : ℕ) (hM : 2 ≤ M) {y y' : ℝ}
    (he : matched (4 * M) y' = matched (2 * M) y) :
    |y' - y - su2OneLoopStep| ≤ 608522355 / (2 * Real.sqrt M) := by
  have hd := matched_descent M hM y
  rw [matched_eq (by omega), matched_eq (by omega)] at he hd
  rw [show y' - y - su2OneLoopStep =
    -(y + oneLoopBackgroundShift (4 * M) / 2 - (y + oneLoopBackgroundShift (2 * M) / 2) +
      su2OneLoopStep) by linarith, abs_neg]
  exact hd

/-! ## Retained and integrated determinants of the same step -/

open Aperanton.PeriodicComparisonOfTheCentredWilsonFluctuationAtSecondOrder4D

def retainedVector (M : ℕ) (c : Bool) (a : ℝ) (p q r : ℕ) :=
  let D := penalty M a
  let P := centredP M c p q r
  let R := vectorRung M c c a (samples (2 * M) 0 p q r)
  D - D * P * R⁻¹ * (jetAdjoint P * D)

def retainedGhost (M : ℕ) (a : ℝ) (p q r : ℕ) :=
  let P := pathPgh M
  let R := ghostRung M a (samples (2 * M) 0 p q r)
  constHom (a : ℂ) • (1 : Matrix (Fin 1 × Fin M) (Fin 1 × Fin M) (Jet2 ℂ)) -
    constHom ((a : ℂ) ^ 2) • (P * R⁻¹ * jetAdjoint P)

def retained (M : ℕ) (a : ℝ) :=
  boxSum M fun p q r ↦
    logDetJet2 (retainedVector M true a p q r) - 2 * logDetJet2 (retainedGhost M a p q r) +
      1 / 2 * logDetJet2 (retainedVector M false a p q r)

theorem vector_step (M : ℕ) (hM : 2 ≤ M) (c : Bool) {a : ℝ} (ha : 0 < a) (p q r : ℕ) :
    aliases M (vector (2 * M) c) p q r =
      logDetJet2 (vectorRung M c c a (samples (2 * M) 0 p q r)) +
        logDetJet2 (retainedVector M c a p q r) + (correction M : ℂ) := by
  simp only [retainedVector, vectorRung, vector_grid (show 0 < M by omega),
    reading_at_samples (show 0 < M by omega)]
  exact (centred_vector_step M hM c c p q r ha).2.2

theorem ghost_step (M : ℕ) (hM : 2 ≤ M) {a : ℝ} (ha : 0 < a) (p q r : ℕ) :
    aliases M (ghost (2 * M)) p q r =
      logDetJet2 (ghostRung M a (samples (2 * M) 0 p q r)) +
        logDetJet2 (retainedGhost M a p q r) := by
  simp only [retainedGhost, ghostRung, ghost_grid (show 0 < M by omega)]
  exact sum_logDetJet2_ghOp_pathBlock M hM p q r ha

theorem anti_point (n p q r : ℕ) :
    point 1 (grid n p) (grid n q) (grid n r) = samples n 0 p q r := by
  funext i
  fin_cases i <;> simp [point, samples, grid]

theorem retained_plus_fluctuation (M : ℕ) (hM : 2 ≤ M) {a : ℝ} (ha : 0 < a) :
    determinantReading (2 * M) = antiFluctuation M a + retained M a := by
  have hm : 0 < M := by omega
  rw [determinant_aliases M hM, antiFluctuation, sub_eq_add_neg, radius_reps M M ha,
    antiSum, rungSum_reps hm hm, retained, boxSum, boxSum]
  simp only [anti_point, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
    Finset.sum_congr rfl fun r _ ↦ ?_
  rw [vector_step M hM true ha, ghost_step M hM ha, vector_step M hM false ha]
  ring

/-- The terms of the one-loop reading on a doubled box, split at exactly
the block map used for the centred Wilson step. -/
def blocked (M : ℕ) (a y : ℝ) :=
  (unitCurvature (2 * M) * y + (antiFluctuation M a).re + (retained M a).re) /
    unitCurvature (2 * M)

theorem blocked_eq (M : ℕ) (hM : 2 ≤ M) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    blocked M a y = matched (2 * M) y := by
  rw [blocked, matched, retained_plus_fluctuation M hM ha, Complex.add_re, add_assoc]

theorem blocked_sharpness_independent (M : ℕ) (hM : 2 ≤ M) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (y : ℝ) : blocked M a y = blocked M b y := by
  rw [blocked_eq M hM ha, blocked_eq M hM hb]

/-- After integrating the fluctuation, match to the bare coarse determinant
at the same physical background wavelength. The remaining Schur determinant
enters with its own sign and scale. -/
def coarseCoupling (M : ℕ) (a y : ℝ) :=
  blocked (2 * M) a y - (determinantReading (2 * M)).re / unitCurvature (2 * M)

theorem coarse_matches (M : ℕ) (hM : 2 ≤ M) (a y : ℝ) :
    matched (2 * M) (coarseCoupling M a y) = blocked (2 * M) a y := by
  rw [matched, add_div, mul_div_cancel_left₀ _ (unitCurvature_pos (by omega)).ne',
    coarseCoupling, sub_add_cancel]

theorem downward_one_loop (M : ℕ) (hM : 2 ≤ M) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    |coarseCoupling M a y - y + su2OneLoopStep| ≤ 608522355 / (2 * Real.sqrt M) := by
  have h := matched_descent M hM y
  have hu := (unitCurvature_pos (show 2 ≤ 2 * M by omega)).ne'
  have he : coarseCoupling M a y - y = matched (4 * M) y - matched (2 * M) y := by
    rw [coarseCoupling, blocked_eq _ (by omega) ha, show 2 * (2 * M) = 4 * M by ring,
      show matched (2 * M) y = (unitCurvature (2 * M) * y +
        (determinantReading (2 * M)).re) / unitCurvature (2 * M) from rfl,
      add_div, mul_div_cancel_left₀ _ hu]
    ring
  rwa [he]

theorem upward_one_loop (M : ℕ) (hM : 2 ≤ M) {a : ℝ} (ha : 0 < a)
    {y y' : ℝ} (h : blocked (2 * M) a y' = matched (2 * M) y) :
    |y' - y - su2OneLoopStep| ≤ 608522355 / (2 * Real.sqrt M) := by
  rw [blocked_eq _ (by omega) ha, show 2 * (2 * M) = 4 * M by ring] at h
  exact matched_gain M hM h

/-! ## The two geometries with the retained term kept separate

At fixed spatial wavelength the classical coefficient is proportional to
the length of the time axis. Compare the fluctuation in those units. Leave
the entire coefficient of the retained integral visible as a separate term.
-/

def weight (M T : ℕ) := (T : ℝ) / (2 * M : ℝ)

theorem time_normalization (M T : ℕ) [NeZero M]
    [∀ i, NeZero (lengths (2 * M) T i)] :
    normalization (lengths (2 * M) T) = weight M T * unitCurvature (2 * M) := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [normalization, card_site4D, Fin.prod_univ_four]
  simp [lengths, weight, unitCurvature]
  field_simp

theorem weight_lower {M T : ℕ} (hm : 0 < M) (ht : M ≤ T) : 1 / 2 ≤ weight M T := by
  have h : (M : ℝ) ≤ T := by exact_mod_cast ht
  rw [weight, le_div_iff₀ (by positivity)]
  linarith

def fluctuationChange (M T : ℕ) (a : ℝ) (U : Frame) :=
  (periodicFluctuation M T a U).re / (weight M T * unitCurvature (2 * M)) -
    (antiFluctuation M a).re / unitCurvature (2 * M)

theorem fluctuationChange_le {M T : ℕ} (hm : 0 < M) (ht : M ≤ T)
    (a : ℝ) (U : Frame) {C ρ : ℝ} (hc : 0 ≤ C) (hρ : 0 ≤ ρ)
    (h : ‖periodicFluctuation M T a U - ((T : ℂ) / (2 * M : ℂ)) * antiFluctuation M a‖ ≤
      C * (M : ℝ) ^ 4 * ρ ^ M) :
    |fluctuationChange M T a U| ≤ C / 256 * (M : ℝ) ^ 2 * ρ ^ M := by
  let w := weight M T
  let D := unitCurvature (2 * M)
  let x := periodicFluctuation M T a U - (w : ℂ) * antiFluctuation M a
  have hw : 1 / 2 ≤ w := weight_lower hm ht
  have hw₀ : 0 < w := by linarith
  have hD : 0 < D := unitCurvature_pos (by omega)
  have hD' : 256 * (M : ℝ) ^ 2 ≤ w * D := by
    have h₁ : 128 * ((2 * M : ℕ) : ℝ) ^ 2 ≤ D := unitCurvature_lower (by omega)
    push_cast at h₁
    linarith [mul_le_mul hw h₁ (by positivity) hw₀.le]
  have he : fluctuationChange M T a U = x.re / (w * D) := by
    change _ / (w * D) - _ / D = _
    rw [show x.re = _ from Complex.sub_re _ _, Complex.re_ofReal_mul]
    field_simp
  have hx : |x.re| ≤ C * (M : ℝ) ^ 4 * ρ ^ M := by
    refine (Complex.abs_re_le_norm x).trans ?_
    simpa only [x, w, weight, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_ofNat] using h
  rw [he, abs_div, abs_of_pos (mul_pos hw₀ hD), div_le_iff₀ (mul_pos hw₀ hD)]
  refine hx.trans ?_
  convert mul_le_mul_of_nonneg_left hD'
    (show 0 ≤ C / 256 * (M : ℝ) ^ 2 * ρ ^ M by positivity) using 1
  ring

theorem fluctuationChange_bound {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ᶠ M : ℕ in atTop, ∀ a : ℝ, a₀ ≤ a → a ≤ a₁ → ∀ T : ℕ, M ≤ T → T ∣ 2 * M →
        ∀ U : Frame, |fluctuationChange M T a U| ≤ C * (M : ℝ) ^ 2 * ρ ^ M := by
  obtain ⟨C, ρ, hc, hρ, ht, h⟩ := fluctuation_comparison ha₀ ha₁
  refine ⟨C / 256, ρ, by positivity, hρ, ht, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with M hM hm a ha hu T hT hd U
  exact fluctuationChange_le hm hT a U hc hρ (hM a ha hu T hT hd U)

/-! ## Two derivatives in the background amplitude

Carry a function together with its actual two derivatives. The ring
operations permit taking determinants before projecting to coefficients.
The second entry of positive degree is half the second derivative.
-/

def Tracks (f : ℝ → ℂ) (j : Jet2 ℂ) : Prop :=
  f 0 = j.c0 ∧ ∃ g : ℝ → ℂ, (∀ t, HasDerivAt f (g t) t) ∧
    g 0 = j.c1 ∧ HasDerivAt g (2 * j.c2) 0

theorem Tracks.fixed (u : ℂ) : Tracks (fun _ ↦ u) (Jet2.C u) :=
  ⟨rfl, fun _ ↦ 0, fun t ↦ hasDerivAt_const t u, rfl,
    by simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)⟩

section Operations

variable {f g : ℝ → ℂ} {j k : Jet2 ℂ}

theorem Tracks.add (hf : Tracks f j) (hg : Tracks g k) :
    Tracks (fun t ↦ f t + g t) (j + k) := by
  obtain ⟨a, u, hu, b, du⟩ := hf
  obtain ⟨c, v, hv, d, dv⟩ := hg
  refine ⟨by simp [a, c], fun t ↦ u t + v t, fun t ↦ (hu t).add (hv t),
    by simp [b, d], ?_⟩
  exact (du.add dv).congr_deriv (by rw [Jet2.add_c2, mul_add])

theorem Tracks.neg (hf : Tracks f j) : Tracks (fun t ↦ -f t) (-j) := by
  obtain ⟨a, u, hu, b, du⟩ := hf
  refine ⟨by simp [a], fun t ↦ -u t, fun t ↦ (hu t).neg, by simp [b], ?_⟩
  exact du.neg.congr_deriv (by simp)

theorem Tracks.mul (hf : Tracks f j) (hg : Tracks g k) :
    Tracks (fun t ↦ f t * g t) (j * k) := by
  obtain ⟨a, u, hu, b, du⟩ := hf
  obtain ⟨c, v, hv, d, dv⟩ := hg
  refine ⟨by simp [a, c], fun t ↦ u t * g t + f t * v t,
    fun t ↦ (hu t).mul (hv t), by simp [a, b, c, d, add_comm], ?_⟩
  exact ((du.mul (hv 0)).add ((hu 0).mul dv)).congr_deriv (by
    rw [a, b, c, d, Jet2.mul_c2]
    ring)

theorem Tracks.star (hf : Tracks f j) :
    Tracks (fun t ↦ conj (f t)) (Jet2.map (starRingEnd ℂ) j) := by
  obtain ⟨a, u, hu, b, du⟩ := hf
  refine ⟨congrArg (starRingEnd ℂ) a, fun t ↦ conj (u t), fun t ↦ (hu t).star,
    congrArg (starRingEnd ℂ) b, ?_⟩
  exact du.star.congr_deriv (show conj (2 * j.c2) = 2 * conj j.c2 by rw [map_mul, map_ofNat])

end Operations

def curves : Subring ((ℝ → ℂ) × Jet2 ℂ) where
  carrier := {p | Tracks p.1 p.2}
  zero_mem' := Tracks.fixed 0
  one_mem' := Tracks.fixed 1
  add_mem' := fun hf hg ↦ Tracks.add hf hg
  neg_mem' := fun hf ↦ Tracks.neg hf
  mul_mem' := fun hf hg ↦ Tracks.mul hf hg

abbrev Curve := ↥curves

def atAmplitude (t : ℝ) : Curve →+* ℂ where
  toFun f := f.val.1 t
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def series : Curve →+* Jet2 ℂ where
  toFun f := f.val.2
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def scalar : ℂ →+* Curve where
  toFun u := ⟨(fun _ ↦ u, Jet2.C u), Tracks.fixed u⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := Subtype.ext (Prod.ext rfl (by exact map_add (constHom (R := ℂ)) _ _))
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (by exact Jet2.C_mul _ _))

def reflect : Curve →+* Curve where
  toFun f := ⟨(fun t ↦ conj (f.val.1 t), Jet2.map (starRingEnd ℂ) f.val.2), Tracks.star f.property⟩
  map_zero' := Subtype.ext (Prod.ext (funext fun _ ↦ map_zero (starRingEnd ℂ))
    (map_zero (Jet2.map (starRingEnd ℂ))))
  map_one' := Subtype.ext (Prod.ext (funext fun _ ↦ map_one (starRingEnd ℂ))
    (map_one (Jet2.map (starRingEnd ℂ))))
  map_add' _ _ := Subtype.ext (Prod.ext (funext fun _ ↦ map_add (starRingEnd ℂ) _ _)
    (map_add (Jet2.map (starRingEnd ℂ)) _ _))
  map_mul' _ _ := Subtype.ext (Prod.ext (funext fun _ ↦ map_mul (starRingEnd ℂ) _ _)
    (map_mul (Jet2.map (starRingEnd ℂ)) _ _))

theorem tracks_curve (f : Curve) : Tracks (fun t ↦ atAmplitude t f) (series f) := f.property

theorem series_scalar (u : ℂ) : series (scalar u) = Jet2.C u := rfl

theorem series_reflect (f : Curve) :
    series (reflect f) = Jet2.map (starRingEnd ℂ) (series f) := rfl

theorem at_scalar (t : ℝ) (u : ℂ) : atAmplitude t (scalar u) = u := rfl

theorem at_reflect (t : ℝ) (f : Curve) :
    atAmplitude t (reflect f) = conj (atAmplitude t f) := rfl

theorem tracks_exp (z : ℂ) :
    Tracks (fun t : ℝ ↦ Complex.exp (t * z)) ⟨1, z, z ^ 2 / 2⟩ := by
  have he (t : ℝ) : HasDerivAt (fun x : ℝ ↦ Complex.exp (x * z))
      (Complex.exp (t * z) * z) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).cexp
  refine ⟨by simp, fun t : ℝ ↦ Complex.exp (t * z) * z, he, by simp, ?_⟩
  exact ((he 0).mul_const z).congr_deriv (by simp; ring)

def exponential (z : ℂ) : Curve :=
  ⟨(fun t : ℝ ↦ Complex.exp (t * z), ⟨1, z, z ^ 2 / 2⟩), tracks_exp z⟩

theorem at_exp (t : ℝ) (z : ℂ) : atAmplitude t (exponential z) = Complex.exp (t * z) := rfl

theorem series_exp (z : ℂ) : series (exponential z) = ⟨1, z, z ^ 2 / 2⟩ := rfl

/-- A real expansion at zero with zero linear term. A neighbourhood
suffices for the determinant ratios. -/
def QuadraticAt (f : ℝ → ℝ) (d : ℝ) : Prop :=
  f 0 = 0 ∧ ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t) ∧
    g 0 = 0 ∧ HasDerivAt g (2 * d) 0

theorem QuadraticAt.derivatives {f : ℝ → ℝ} {d : ℝ} (h : QuadraticAt f d) :
    f 0 = 0 ∧ deriv f 0 = 0 ∧ deriv (deriv f) 0 = 2 * d := by
  obtain ⟨h₀, g, h₁, hg, h₂⟩ := h
  have he : deriv f =ᶠ[𝓝 0] g := h₁.mono fun _ ht ↦ ht.deriv
  exact ⟨h₀, he.eq_of_nhds.trans hg, (h₂.congr_of_eventuallyEq he).deriv⟩

theorem QuadraticAt.add {f g : ℝ → ℝ} {a b : ℝ} (hf : QuadraticAt f a)
    (hg : QuadraticAt g b) : QuadraticAt (fun t ↦ f t + g t) (a + b) := by
  obtain ⟨hf₀, u, hu, hu₀, hdu⟩ := hf
  obtain ⟨hg₀, v, hv, hv₀, hdv⟩ := hg
  exact ⟨by simp [hf₀, hg₀], fun t ↦ u t + v t, (hu.and hv).mono fun _ h ↦ h.1.add h.2,
    by simp [hu₀, hv₀], (hdu.add hdv).congr_deriv (by rw [mul_add])⟩

theorem QuadraticAt.scale {f : ℝ → ℝ} {a : ℝ} (hf : QuadraticAt f a) (b : ℝ) :
    QuadraticAt (fun t ↦ b * f t) (b * a) := by
  obtain ⟨hf₀, u, hu, hu₀, hdu⟩ := hf
  exact ⟨by simp [hf₀], fun t ↦ b * u t, hu.mono fun _ h ↦ h.const_mul _,
    by simp [hu₀], (hdu.const_mul b).congr_deriv (by ring)⟩

theorem QuadraticAt.sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a : ι → ℝ)
    (h : ∀ i, QuadraticAt (f i) (a i)) :
    QuadraticAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨rfl, fun _ ↦ 0, Eventually.of_forall fun t ↦ hasDerivAt_const t (0 : ℝ), rfl,
      by simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (h i).add ih

theorem re_derivative {f : ℝ → ℂ} {z : ℂ} {t : ℝ} (h : HasDerivAt f z t) :
    HasDerivAt (fun s ↦ (f s).re) z.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem Tracks.relative_log {f : ℝ → ℂ} {j : Jet2 ℂ} (h : Tracks f j)
    (hn : j.c0 ≠ 0) (hz : j.c1 = 0) :
    QuadraticAt (fun t ↦ Real.log ‖f t / f 0‖) (jetLog2 j).re := by
  obtain ⟨h₀, g, hg, h₁, h₂⟩ := h
  have hne : f 0 ≠ 0 := h₀.symm ▸ hn
  have hv : f 0 / f 0 ∈ Complex.slitPlane := by rw [div_self hne]; exact Complex.one_mem_slitPlane
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), f t / f 0 ∈ Complex.slitPlane :=
    ((hg 0).continuousAt.div_const _).eventually (Complex.isOpen_slitPlane.mem_nhds hv)
  refine ⟨by simp [div_self hne], fun t ↦ (g t / f t).re, ?_, by simp [h₁, hz], ?_⟩
  · filter_upwards [hs] with t ht
    have he := re_derivative (((hg t).div_const (f 0)).clog_real ht)
    simpa only [Complex.log_re, div_div_div_cancel_right₀ hne] using he
  · apply (re_derivative (h₂.div (hg 0) hne)).congr_deriv
    have he : (2 * j.c2 * f 0 - g 0 * g 0) / f 0 ^ 2 = 2 * jetLog2 j := by
      rw [h₀, h₁, hz, jetLog2, hz]
      field_simp
    rw [he]
    simp

def logRatio {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I Curve) (t : ℝ) :=
  Real.log ‖(A.map (atAmplitude t)).det / (A.map (atAmplitude 0)).det‖

theorem logRatio_expansion {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I Curve)
    (J : Matrix I I (Jet2 ℂ)) (he : A.map series = J)
    (hn : (J.map Jet2.c0).det ≠ 0) (hz : J.det.c1 = 0) :
    QuadraticAt (logRatio A) (logDetJet2 J).re := by
  have hj : series A.det = J.det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det he
  have h := tracks_curve A.det
  rw [hj] at h
  rw [← jetLog2_det J hn]
  have hd : J.det.c0 ≠ 0 := by rw [det_c0]; exact hn
  have hs := h.relative_log hd hz
  simp only [RingHom.map_det] at hs
  exact hs

/-! ## The exact exponential and trigonometric entries of the matrices -/

def transport (e a : ℂ) (minus : Bool) :=
  scalar e * exponential ((if minus then -4 else 4) * Complex.I * a)

def cosine (d : ℂ) :=
  scalar (1 / 2) * (exponential (2 * Complex.I * d) + exponential (-(2 * Complex.I * d)))

def spin (d : ℂ) :=
  scalar (1 / 2) * (exponential (2 * Complex.I * d) - exponential (-(2 * Complex.I * d)))

theorem at_transport (e : ℂ) (a t : ℝ) (minus : Bool) :
    atAmplitude t (transport e a minus) =
      e * Complex.exp (((if minus then -4 else 4 : ℝ) * t * a : ℝ) * Complex.I) := by
  rw [transport, map_mul, at_scalar, at_exp]
  congr 2
  cases minus <;> simp <;> ring

theorem at_cosine (d t : ℝ) :
    atAmplitude t (cosine d) = (Real.cos (2 * t * d) : ℂ) := by
  rw [cosine, map_mul, at_scalar, map_add, at_exp, at_exp, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

theorem at_spin (d t : ℝ) :
    atAmplitude t (spin d) = Complex.I * Real.sin (2 * t * d) := by
  rw [spin, map_mul, at_scalar, map_sub, at_exp, at_exp, Complex.ofReal_sin, Complex.sin]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem series_transport (n : ℕ) (e a : ℂ) (minus : Bool) :
    series (transport e a minus) = jexp (complexPhases n) e minus a := by
  rw [transport, map_mul, series_scalar, series_exp]
  cases minus <;> ext <;> simp [jexp, dbl, complexPhases]
  all_goals ring_nf
  all_goals rw [Complex.I_sq]; ring

theorem series_cosine (d : ℂ) :
    series (cosine d) = ⟨1, 0, -dbl (d * d)⟩ := by
  rw [cosine, map_mul, series_scalar, map_add, series_exp, series_exp]
  ext <;> simp [dbl]
  all_goals ring_nf
  all_goals rw [Complex.I_sq]; ring

theorem series_spin (d : ℂ) :
    series (spin d) = Jet2.C Complex.I * ⟨0, dbl d, 0⟩ := by
  rw [spin, map_mul, series_scalar, map_sub, series_exp, series_exp]
  ext <;> simp [sub_eq_add_neg, dbl]
  ring

abbrev Row (K : ℕ) := List (Fin K × Shift × Curve)
abbrev Piece (K : ℕ) := Curve × Row K × Row K

def projectRow {K : ℕ} (u : Row K) : Stencil K ℂ :=
  u.map fun e ↦ (e.1, e.2.1, series e.2.2)

def project {K : ℕ} (t : Piece K) : Term K ℂ :=
  (series t.1, projectRow t.2.1, projectRow t.2.2)

def rowSign (n x : ℕ) : Shift → Curve
  | .here => 1
  | .fwd => if x + 1 = n then -1 else 1
  | .back => if x = 0 then -1 else 1

theorem series_rowSign (n x : ℕ) (s : Shift) :
    series (rowSign n x s) = bdSign n x s := by
  cases s with
  | here => exact map_one _
  | fwd => by_cases h : x + 1 = n <;> simp [rowSign, bdSign, h]
  | back => by_cases h : x = 0 <;> simp [rowSign, bdSign, h]

def readEntry {K : ℕ} (n x : ℕ) (r : Row K) (i : Fin K × Fin n) :=
  ((r.filter fun e ↦ e.1 = i.1 ∧ mv n x e.2.1 = i.2.val).map fun e ↦
    rowSign n x e.2.1 * e.2.2).sum

theorem readEntry_cons {K : ℕ} (n x : ℕ) (a : Fin K × Shift × Curve) (r : Row K)
    (i : Fin K × Fin n) :
    readEntry n x (a :: r) i =
      (if a.1 = i.1 ∧ mv n x a.2.1 = i.2.val then rowSign n x a.2.1 * a.2.2 else 0) +
        readEntry n x r i := by
  by_cases h : a.1 = i.1 ∧ mv n x a.2.1 = i.2.val <;>
    simp only [readEntry, List.filter_cons, decide_eq_true_eq, h, true_and, ite_true, ite_false,
      List.map_cons, List.sum_cons, zero_add]

theorem readEntry_nil {K : ℕ} (n x : ℕ) (i : Fin K × Fin n) :
    readEntry n x [] i = 0 := rfl

def form {K : ℕ} (n : ℕ) (F : ℕ → List (Piece K)) :
    Matrix (Fin K × Fin n) (Fin K × Fin n) Curve :=
  Matrix.of fun i j ↦ ((List.range n).map fun x ↦ ((F x).map fun t ↦
    t.1 * reflect (readEntry n x t.2.1 i) * readEntry n x t.2.2 j).sum).sum

theorem series_entry {K : ℕ} (n x : ℕ) (r : Row K) (i : Fin K × Fin n) :
    series (readEntry n x r i) = coefAt n (projectRow r) x i.1 i.2.val := by
  simp [readEntry, coefAt, projectRow, List.filter_map, List.map_map, Function.comp_def,
    map_list_sum, series_rowSign]

theorem series_form {K : ℕ} (n : ℕ) (hk : 0 < K) (F : ℕ → List (Piece K))
    (T : ℕ → List (Term K ℂ)) (he : ∀ x, (F x).map project = T x) :
    (form n F).map series = opMat (complexPhases n) n hk T := by
  ext i j : 1
  rw [opMat_apply]
  simp only [form, Matrix.map_apply, Matrix.of_apply, map_list_sum, List.map_map,
    Function.comp_def, map_mul, series_reflect, series_entry, opEntry, ← he, project, termEntry_eq]
  rfl

/-- Ordered pairs of distinct transported links, polarized with opposite
orientations. The order is the order around the plaquette. -/
def magnetic (d : ℂ) (u v w z : Row 4) : List (Piece 4) :=
  (pairs4 u v w z).flatMap fun p ↦
    [(spin d, p.1, p.2), (-spin d, p.2, p.1)]

def square {K : ℕ} (r : Row K) : Piece K := (1, r, r)

def vectorPieces (n : ℕ) (c : Bool) (e f g a b : ℂ) : List (Piece 4) :=
  let A := if c then a else 0
  let B := if c then b else 0
  let D := if c then b - a else 0
  let u : Row 4 := [(0, .here, 1)]
  let v : Row 4 := [(1, .fwd, 1)]
  let w : Row 4 := [(0, .here, -transport e B true)]
  let z : Row 4 := [(1, .here, -transport 1 D true)]
  let curl := u ++ v ++ w ++ z
  let r (i : Fin 4) (s : ℂ) : Row 4 :=
    [(0, .here, 1 - scalar s), (i, .fwd, 1), (i, .here, -1)]
  let t (i : Fin 4) (s : ℂ) : Row 4 :=
    [(1, .here, 1 - scalar s), (i, .here, transport e A true - 1)]
  let l : Row 4 := [(2, .here, 1 - scalar g), (3, .here, scalar f - 1)]
  let div : Row 4 := [(0, .here, 1), (0, .back, -1),
    (1, .here, 1 - transport ((complexPhases n).cj e) A false),
    (2, .here, 1 - scalar (conj f)), (3, .here, 1 - scalar (conj g))]
  [(cosine (b - a), curl, curl)] ++ (if c then magnetic (b - a) u v w z else []) ++
    [square (r 2 f), square (r 3 g), square (t 2 f), square (t 3 g), square l, square div]

def ghostPieces (e f g a : ℂ) : List (Piece 1) :=
  [square [(0, .fwd, 1), (0, .here, -1)],
   square [(0, .here, transport e a true - 1)],
   square [(0, .here, scalar f - 1)],
   square [(0, .here, scalar g - 1)]]

theorem vector_projection (n : ℕ) (c : Bool) (e f g a b : ℂ) :
    (vectorPieces n c e f g a b).map project =
      vecTerms (complexPhases n) c c e f g a b := by
  cases c <;>
    simp only [vectorPieces, Bool.false_eq_true, ite_false, ite_true, magnetic, pairs4, square,
      List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, project, projectRow, map_one, map_neg, map_sub,
      series_transport n, series_scalar, series_cosine, series_spin]
  all_goals rfl

theorem ghost_projection (n : ℕ) (e f g a : ℂ) :
    (ghostPieces e f g a).map project = ghTerms (complexPhases n) e f g a := by
  simp only [ghostPieces, square, List.map_cons, List.map_nil, project, projectRow, map_one,
    map_neg, map_sub, series_transport n, series_scalar]
  rfl

def frequency (n p : ℕ) := (complexPhases n).e (2 * p + 1)

def vectorFamily (n : ℕ) (c : Bool) (p q r : ℕ) :=
  form n fun x ↦ vectorPieces n c (frequency n p) (frequency n q) (frequency n r)
    (cos2 (complexPhases n) x) (cos2 (complexPhases n) (x + 1))

def ghostFamily (n p q r : ℕ) :=
  form n fun x ↦ ghostPieces (frequency n p) (frequency n q) (frequency n r)
    (cos2 (complexPhases n) x)

theorem vector_series (n : ℕ) (c : Bool) (p q r : ℕ) :
    (vectorFamily n c p q r).map series = vecOp (complexPhases n) n c c p q r :=
  series_form n _ _ _ fun _ ↦ vector_projection n c _ _ _ _ _

theorem ghost_series (n p q r : ℕ) :
    (ghostFamily n p q r).map series = ghOp (complexPhases n) n p q r :=
  series_form n _ _ _ fun _ ↦ ghost_projection n _ _ _ _

theorem vector_log (n : ℕ) (hn : 3 ≤ n) (c : Bool) (p q r : ℕ) :
    QuadraticAt (logRatio (vectorFamily n c p q r)) (vector n c p q r).re :=
  logRatio_expansion _ _ (vector_series n c p q r) (vecOp_det_c0_ne_zero n hn c c p q r)
    (vecOp_det_c1 n hn c c p q r)

theorem ghost_log (n : ℕ) (hn : 3 ≤ n) (p q r : ℕ) :
    QuadraticAt (logRatio (ghostFamily n p q r)) (ghost n p q r).re :=
  logRatio_expansion _ _ (ghost_series n p q r) (ghOp_det_c0_ne_zero n hn p q r)
    (ghOp_det_c1 n hn p q r)

/-! ## The logarithms with their vacuum values subtracted -/

def channel (n p q r : ℕ) (t : ℝ) :=
  logRatio (vectorFamily n true p q r) t + (-2) * logRatio (ghostFamily n p q r) t +
    (1 / 2) * logRatio (vectorFamily n false p q r) t

def exactLogs (n : ℕ) (t : ℝ) :=
  ∑ p ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n, channel n p q r t

theorem channel_expansion (n : ℕ) (hn : 3 ≤ n) (p q r : ℕ) :
    QuadraticAt (channel n p q r)
      ((vector n true p q r).re + (-2) * (ghost n p q r).re +
        1 / 2 * (vector n false p q r).re) :=
  ((vector_log n hn true p q r).add ((ghost_log n hn p q r).scale (-2))).add
    ((vector_log n hn false p q r).scale (1 / 2))

theorem exactLogs_expansion (M : ℕ) (hM : 2 ≤ M) :
    QuadraticAt (exactLogs (2 * M)) (determinantReading (2 * M)).re := by
  let n := 2 * M
  have hn : 3 ≤ n := by unfold n; omega
  let c (p q r : ℕ) := (vector n true p q r).re + (-2) * (ghost n p q r).re +
    1 / 2 * (vector n false p q r).re
  have he : (determinantReading (2 * M)).re =
      ∑ p ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n, c p q r := by
    rw [determinantReading, charged_box M hM, ghost_box M hM, neutral_box M hM]
    simp only [c, n, boxSum, Complex.add_re, Complex.sub_re, Complex.re_sum, sum_add_distrib,
      ← Finset.mul_sum, Complex.mul_re, show (2 : ℂ).re = 2 from rfl,
      show (2 : ℂ).im = 0 from rfl,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
    ring
  rw [he]
  exact QuadraticAt.sum _ _ _ fun p ↦ QuadraticAt.sum _ _ _ fun q ↦
    QuadraticAt.sum _ _ _ fun r ↦ channel_expansion n hn p q r

theorem cosine_cost (s : ℝ) :
    QuadraticAt (fun t ↦ 2 - 2 * Real.cos (t * s)) (s ^ 2) := by
  have h (t : ℝ) : HasDerivAt (fun u ↦ u * s) s t := by
    simpa using (hasDerivAt_id' t).mul_const s
  refine ⟨by simp, fun t ↦ 2 * Real.sin (t * s) * s, Eventually.of_forall fun t ↦ ?_,
    by simp, ?_⟩
  · exact ((hasDerivAt_const t (2 : ℝ)).sub ((h t).cos.const_mul 2)).congr_deriv (by ring)
  · exact (((h 0).sin.const_mul 2).mul_const s).congr_deriv (by simp; ring)

theorem excess_expansion {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (hn : 3 ≤ N 0) (y : ℝ) :
    QuadraticAt (excess N y) (normalization N * y) := by
  have h : excess N y = fun t ↦ y * ∑ x : Site4D N,
      (2 - 2 * Real.cos (t * slope (N 0) (x 0).val)) :=
    funext (excess_eq (by omega) y)
  rw [h, mul_comm, normalization, ← slope_sq_sites hn]
  exact (QuadraticAt.sum (univ : Finset (Site4D N))
    (fun x t ↦ 2 - 2 * Real.cos (t * slope (N 0) (x 0).val))
    (fun x ↦ slope (N 0) (x 0).val ^ 2) (fun _ ↦ cosine_cost _)).scale y

/-- Classical Wilson energy and all fluctuation determinants in the same
curvature units, at finite amplitude. -/
def oneLoopEnergy (n : ℕ) [NeZero n] (y t : ℝ) :=
  (unitCurvature n)⁻¹ * (excess (fun _ ↦ n) y t + exactLogs n t)

theorem oneLoopEnergy_expansion (M : ℕ) [NeZero (2 * M)] (hM : 2 ≤ M) (y : ℝ) :
    QuadraticAt (oneLoopEnergy (2 * M) y) (matched (2 * M) y) := by
  have h := excess_expansion (N := fun _ ↦ 2 * M) (show 3 ≤ 2 * M by omega) y
  rw [cube_normalization] at h
  rw [matched, div_eq_inv_mul]
  exact (h.add (exactLogs_expansion M hM)).scale _

theorem curvature_after_blocking (M : ℕ) [NeZero (2 * M)] (hM : 2 ≤ M)
    {a : ℝ} (ha : 0 < a) (y : ℝ) :
    let f := oneLoopEnergy (2 * M) y
    f 0 = 0 ∧ deriv f 0 = 0 ∧ deriv (deriv f) 0 = 2 * blocked M a y := by
  rw [blocked_eq M hM ha]
  exact (oneLoopEnergy_expansion M hM y).derivatives

/-! ## The charged and neutral coordinates of the SU(2) Hessian

Use the lower off-diagonal entry as the complex coordinate of the charged
plane. This fixes both the sign in the adjoint transport and the order of
the two stencils in the magnetic term.
-/

open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def algebra (u : ℂ) (v : ℝ) : Mat :=
  !![(v : ℂ) * Complex.I, -conj u; u, -(v : ℂ) * Complex.I]

def diagonal (t : ℝ) : Mat := (su2DiagRot t).1.1

theorem algebra_skew (u : ℂ) (v : ℝ) : (algebra u v)ᴴ = -algebra u v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [algebra, Matrix.conjTranspose_apply, ← starRingEnd_apply]

theorem algebra_trace (u : ℂ) (v : ℝ) : (algebra u v).trace = 0 := by
  simp [algebra, Matrix.trace_fin_two]

theorem algebra_coordinates (A : Mat) (ha : Aᴴ = -A) (ht : A.trace = 0) :
    A = algebra (A 1 0) (A 0 0).im := by
  have he (i j : Fin 2) : conj (A j i) = -A i j :=
    congrArg (fun B ↦ B i j) ha
  have hr : (A 0 0).re = 0 := by
    have h := congrArg Complex.re (he 0 0)
    rw [Complex.conj_re, Complex.neg_re] at h
    linarith
  have hz : A 0 0 = ((A 0 0).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hr]
  rw [Matrix.trace_fin_two] at ht
  ext i j : 1
  fin_cases i <;> fin_cases j
  · exact hz
  · change A 0 1 = -conj (A 1 0)
    rw [he 0 1, neg_neg]
  · rfl
  · change A 1 1 = -((A 0 0).im : ℂ) * Complex.I
    rw [neg_mul, ← hz]
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

theorem algebra_add (u w : ℂ) (v s : ℝ) :
    algebra u v + algebra w s = algebra (u + w) (v + s) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [algebra] <;> ring

theorem algebra_neg (u : ℂ) (v : ℝ) : -algebra u v = algebra (-u) (-v) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [algebra]

theorem diagonal_entries (t : ℝ) : diagonal t =
    !![Complex.exp ((t : ℂ) * Complex.I), 0; 0, Complex.exp (-(t : ℂ) * Complex.I)] := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonal, su2DiagRot, Complex.ext_iff, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem transport_algebra (u : ℂ) (v t : ℝ) :
    diagonal t * algebra u v * (diagonal t)ᴴ =
      algebra (Complex.exp (-2 * t * Complex.I) * u) v := by
  have hpos : conj (Complex.exp ((t : ℂ) * Complex.I)) =
      Complex.exp (-(t : ℂ) * Complex.I) := by rw [← Complex.exp_conj]; simp
  have hneg : conj (Complex.exp (-(t : ℂ) * Complex.I)) =
      Complex.exp ((t : ℂ) * Complex.I) := by rw [← hpos, starRingEnd_self_apply]
  have hi : Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have hd : Complex.exp (-2 * t * Complex.I) =
      Complex.exp (-(t : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [diagonal_entries, hd]
  simp only [neg_mul] at hpos hneg hi ⊢
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp only [algebra, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, cons_val', cons_val_fin_one,
      cons_val_zero, cons_val_one, ← starRingEnd_apply, hpos, hneg, map_mul, map_zero,
      zero_mul, mul_zero, zero_add, add_zero, neg_mul, mul_neg, neg_inj] <;>
    first | ring1 | linear_combination (v : ℂ) * Complex.I * hi

def interaction (u w : ℂ) := (Complex.I * (conj u * w - conj w * u)).re

theorem diagonal_square (u : ℂ) (v t : ℝ) :
    -(Matrix.trace (algebra u v * algebra u v * diagonal t)).re =
      2 * Real.cos t * (Complex.normSq u + v ^ 2) := by
  simp [algebra, diagonal, su2DiagRot, Matrix.trace_fin_two,
    Complex.normSq_apply]
  ring

theorem diagonal_commutator (u w : ℂ) (v s t : ℝ) :
    -(Matrix.trace ((algebra u v * algebra w s - algebra w s * algebra u v) * diagonal t)).re =
      2 * Real.sin t * interaction u w := by
  simp [algebra, diagonal, su2DiagRot, interaction, Matrix.trace_fin_two]
  ring

def magneticSum (u : Fin 4 → ℂ) :=
  interaction (u 0) (u 1) + interaction (u 0) (u 2) + interaction (u 0) (u 3) +
  interaction (u 1) (u 2) + interaction (u 1) (u 3) + interaction (u 2) (u 3)

def plaquetteForm (t : ℝ) (u : Fin 4 → ℂ) (v : Fin 4 → ℝ) :=
  Real.cos t * (Complex.normSq (∑ i, u i) + (∑ i, v i) ^ 2) + Real.sin t * magneticSum u

theorem trace_of_square_sum (u : Fin 4 → ℂ) (v : Fin 4 → ℝ) :
    algebra (u 0) (v 0) + algebra (u 1) (v 1) + algebra (u 2) (v 2) + algebra (u 3) (v 3) =
      algebra (∑ i, u i) (∑ i, v i) := by
  simp only [algebra_add, Fin.sum_univ_four, add_assoc]

theorem algebra_plaquette {N : Fin 4 → ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin 2) ℂ)
    (X : Link4D N → Mat) (hX : ∀ e, (X e)ᴴ = -X e)
    (p : Plaquette4D N) (t : ℝ) (u : Fin 4 → ℂ) (v : Fin 4 → ℝ)
    (hP : (plaquetteHolonomy4D U p).1 = diagonal t)
    (hY : ∀ i, plaqBaseTransportedLinks U X p i = algebra (u i) (v i)) :
    wilsonPlaqQuadCurl U X p + wilsonPlaqQuadCos U X p + wilsonPlaqQuadPara U X p =
      2 * plaquetteForm t u v := by
  have hq := neg_trace_re_skewSq_mul_unitary (plaqCovCurlExact_skew U hX p)
    (plaquetteHolonomy4D U p)
  have hc : wilsonPlaqQuadCurl U X p + wilsonPlaqQuadCos U X p =
      -(Matrix.trace (plaqCovCurlExact U X p * plaqCovCurlExact U X p *
        (plaquetteHolonomy4D U p).1)).re := by
    rw [hq, wilsonPlaqQuadCurl, wilsonPlaqQuadCos]
    ring
  have hp := frobInner_skew_unitary_eq_sinPart (plaqCommutatorSumExact_skew U hX p)
    (plaquetteHolonomy4D U p).1
  rw [hc, wilsonPlaqQuadPara, ← hp, hP]
  simp only [plaqCovCurlExact, hY, trace_of_square_sum, diagonal_square, plaqCommutatorSumExact,
    plaqCommutatorBilin, Matrix.add_mul, Matrix.trace_add, Complex.add_re, neg_add,
    diagonal_commutator, plaquetteForm, magneticSum]
  ring

theorem plaquette_second_derivative {N : Fin 4 → ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin 2) ℂ)
    (X : Link4D N → Mat) (hX : ∀ e, (X e)ᴴ = -X e)
    (p : Plaquette4D N) (t : ℝ) (u : Fin 4 → ℂ) (v : Fin 4 → ℝ)
    (hP : (plaquetteHolonomy4D U p).1 = diagonal t)
    (hY : ∀ i, plaqBaseTransportedLinks U X p i = algebra (u i) (v i)) :
    deriv (deriv (wilsonPlaqDeficitCurve U X hX p)) 0 = 2 * plaquetteForm t u v := by
  obtain ⟨h, _, h₂, _⟩ := wilsonPlaqDeficit_hasDerivAt_first_and_second_exact U X hX p
  have he : deriv (wilsonPlaqDeficitCurve U X hX p) = wilsonPlaqDeficitDeriv1Curve U X p :=
    funext fun t ↦ (h t).deriv
  rw [he, h₂.deriv, algebra_plaquette U X hX p t u v hP hY]

/-! ## Left link coordinates on a diagonal field -/

def twist (t : ℝ) (u : ℂ) := Complex.exp (-2 * t * Complex.I) * u

theorem twist_add (a b : ℝ) (u : ℂ) : twist a (twist b u) = twist (a + b) u := by
  rw [twist, twist, twist, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
  congr 2
  ring

theorem twist_zero (u : ℂ) : twist 0 u = u := by simp [twist]

def unit (t : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ := (su2DiagRot t).1

theorem unit_mul (a b : ℝ) : unit a * unit b = unit (a + b) :=
  congrArg (fun g : SU2Group ↦ g.1) (su2DiagRot_mul a b)

theorem unit_inv (a : ℝ) : (unit a)⁻¹ = unit (-a) :=
  congrArg (fun g : SU2Group ↦ g.1) (su2DiagRot_inv a)

theorem to_left (a b : ℝ) (u : ℂ) (v : ℝ) :
    (unit a).1 * algebra (twist (-b) u) v * (unit a).1ᴴ = algebra (twist (a - b) u) v := by
  change diagonal a * _ * (diagonal a)ᴴ = _
  rw [transport_algebra]
  change algebra (twist a (twist (-b) u)) v = _
  rw [twist_add, sub_eq_add_neg]

section LinkCoordinates

variable {N : Fin 4 → ℕ}

def leftCoordinates (θ : Link4D N → ℝ) (u : Link4D N → ℂ) (v : Link4D N → ℝ) :=
  fun e ↦ algebra (twist (-θ e) (u e)) (v e)

theorem left_skew (θ : Link4D N → ℝ) (u : Link4D N → ℂ) (v : Link4D N → ℝ)
    (e : Link4D N) :
    (leftCoordinates θ u v e)ᴴ = -leftCoordinates θ u v e := algebra_skew _ _

def sides (p : Plaquette4D N) : Fin 4 → Link4D N :=
  let x := p.1
  let i := p.2.1.1
  let j := p.2.1.2
  ![(x, i), (shiftSite4D x i, j), (shiftSite4D x j, i), (x, j)]

def flux (θ : Link4D N → ℝ) (p : Plaquette4D N) :=
  θ (sides p 0) + θ (sides p 1) - θ (sides p 2) - θ (sides p 3)

def chargedLinks (θ : Link4D N → ℝ) (u : Link4D N → ℂ) (p : Plaquette4D N) :=
  let e := sides p
  ![u (e 0), twist (θ (e 0)) (u (e 1)),
    -twist (θ (e 0) + θ (e 1) - θ (e 2)) (u (e 2)), -twist (flux θ p) (u (e 3))]

def neutralLinks (v : Link4D N → ℝ) (p : Plaquette4D N) :=
  let e := sides p
  ![v (e 0), v (e 1), -v (e 2), -v (e 3)]

theorem diagonal_flux (θ : Link4D N → ℝ) (p : Plaquette4D N) :
    plaquetteHolonomy4D (unit ∘ θ) p = unit (flux θ p) := by
  simp only [plaquetteHolonomy4D, Function.comp_apply, unit_inv, unit_mul, flux, sub_eq_add_neg]
  rfl

theorem transported_coordinates (θ : Link4D N → ℝ) (u : Link4D N → ℂ) (v : Link4D N → ℝ)
    (p : Plaquette4D N) (i : Fin 4) :
    plaqBaseTransportedLinks (unit ∘ θ) (leftCoordinates θ u v) p i =
      algebra (chargedLinks θ u p i) (neutralLinks v p i) := by
  fin_cases i <;> simp only [plaqBaseTransportedLinks, Function.comp_apply, unit_inv,
    unit_mul, leftCoordinates, to_left, sub_self, twist_zero, add_neg_cancel_right,
    algebra_neg, chargedLinks, neutralLinks, flux, sub_eq_add_neg]
  all_goals rfl

/-- All tangent fields, with a charged plane and one neutral coordinate
on each link. The exact second derivative includes the six ordered pairs. -/
theorem diagonal_hessian (θ : Link4D N → ℝ) (u : Link4D N → ℂ) (v : Link4D N → ℝ)
    (p : Plaquette4D N) :
    deriv (deriv (wilsonPlaqDeficitCurve (unit ∘ θ) (leftCoordinates θ u v)
      (left_skew θ u v) p)) 0 =
        2 * plaquetteForm (flux θ p) (chargedLinks θ u p) (neutralLinks v p) := by
  apply plaquette_second_derivative
  · rw [diagonal_flux]
    rfl
  · exact transported_coordinates θ u v p

end LinkCoordinates

/-! ## The six plaquettes meeting a site, evaluated on local wave data -/

def linkAngle (N : Fin 4 → ℕ) (t : ℝ) : Link4D N → ℝ :=
  fun e ↦ if e.2 = 1 then 4 * t * mode (N 0) (e.1 0).val else 0

theorem angle_background (N : Fin 4 → ℕ) (t : ℝ) (e : Link4D N) :
    background N t e = su2DiagRot (linkAngle N t e) := by
  unfold linkAngle background
  split <;> simp [su2DiagRot_zero]

theorem field_flux {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (hn : 2 ≤ N 0) (t : ℝ)
    (x : Site4D N) (p : Plane) :
    flux (linkAngle N t) (x, p) =
      if p = active then t * slope (N 0) (x 0).val else 0 := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  change i < j at hij
  by_cases h : j = 1
  · subst j
    have hi : i = 0 := by omega
    subst i
    rw [ite_eq_left (show (⟨(0, 1), hij⟩ : Plane) = active from rfl)]
    simp [flux, sides, linkAngle, shiftSite4D, mode_shift hn, slope]
    ring
  · have he : (⟨(i, j), hij⟩ : Plane) ≠ active :=
      fun e ↦ h (congrArg (fun p : Plane ↦ p.val.2) e)
    have hj : (0 : Fin 4) ≠ j := by omega
    rw [ite_eq_right he]
    by_cases hi : i = 1 <;> simp [flux, sides, linkAngle, h, hi, shiftSite4D, hj]

abbrev Amplitudes := Fin 4 → ℂ

def placement {N : Fin 4 → ℕ} (x : Site4D N) (a b : Amplitudes)
    (e f g : ℂ) : Link4D N → ℂ :=
  fun v ↦
    if v.1 0 ≠ x 0 then b v.2 else
    if v.1 1 ≠ x 1 then e * a v.2 else
    if v.1 2 ≠ x 2 then f * a v.2 else
    if v.1 3 ≠ x 3 then g * a v.2 else a v.2

theorem placement_here {N : Fin 4 → ℕ} (x : Site4D N) (a b : Amplitudes) (e f g : ℂ)
    (i : Fin 4) : placement x a b e f g (x, i) = a i := by simp [placement]

theorem placement_step {N : Fin 4 → ℕ} (hn : ∀ i, 2 ≤ N i) (x : Site4D N)
    (a b : Amplitudes) (e f g : ℂ) (i j : Fin 4) :
    placement x a b e f g (shiftSite4D x i, j) = ![b j, e * a j, f * a j, g * a j] i := by
  have hw (k : Fin 4) : x k + 1 ≠ x k := by
    have hk := hn k
    have h : (1 : ZMod (N k)) ≠ 0 := by
      intro hz
      have h' := congrArg ZMod.val hz
      rw [ZMod.val_one'' (by omega), ZMod.val_zero] at h'
      omega
    exact fun he ↦ h (add_left_cancel (he.trans (add_zero (x k)).symm))
  fin_cases i <;> simp [placement, shiftSite4D, hw]

def magneticLinks (t u : ℝ) (e : ℂ) (a b : Amplitudes) : Fin 4 → ℂ :=
  ![a 0, b 1, -twist u (e * a 0), -twist (u - t) (a 1)]

def four (z : Fin 4 → ℂ) := z 0 + z 1 + z 2 + z 3

def transverse (t : ℝ) (e f g : ℂ) (a b : Amplitudes) :=
  Complex.normSq ((1 - f) * a 0 + b 2 - a 2) +
  Complex.normSq ((1 - g) * a 0 + b 3 - a 3) +
  Complex.normSq ((1 - f) * a 1 + twist t (e * a 2) - a 2) +
  Complex.normSq ((1 - g) * a 1 + twist t (e * a 3) - a 3) +
  Complex.normSq ((1 - g) * a 2 + (f - 1) * a 3)

def chargedSite (t u : ℝ) (e f g : ℂ) (a b : Amplitudes) :=
  Real.cos (u - t) * Complex.normSq (four (magneticLinks t u e a b)) +
  Real.sin (u - t) * magneticSum (magneticLinks t u e a b) + transverse t e f g a b

def neutralSite (t u : ℝ) (e f g : ℂ) (a b : Amplitudes) :=
  Real.cos (u - t) * Complex.normSq (four (magneticLinks 0 0 e a b)) + transverse 0 e f g a b

def p02 : Plane := ⟨(0, 2), by decide⟩
def p03 : Plane := ⟨(0, 3), by decide⟩
def p12 : Plane := ⟨(1, 2), by decide⟩
def p13 : Plane := ⟨(1, 3), by decide⟩
def p23 : Plane := ⟨(2, 3), by decide⟩

theorem planes (g : Plane → ℝ) :
    ∑ p, g p = g active + (g p02 + g p03 + g p12 + g p13 + g p23) := by
  have he : (univ : Finset Plane) = {active, p02, p03, p12, p13, p23} := by decide
  rw [he, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

def bareSite {N : Fin 4 → ℕ} (θ : Link4D N → ℝ) (x : Site4D N)
    (u : Link4D N → ℂ) (v : Link4D N → ℝ) :=
  ∑ p : Plane, deriv (deriv (wilsonPlaqDeficitCurve (unit ∘ θ) (leftCoordinates θ u v)
    (left_skew θ u v) (x, p))) 0

def siteAngle {N : Fin 4 → ℕ} (x : Site4D N) (t : ℝ) :=
  4 * t * mode (N 0) (x 0).val

def nextAngle {N : Fin 4 → ℕ} (x : Site4D N) (t : ℝ) :=
  4 * t * mode (N 0) ((x 0).val + 1)

theorem angle_difference {N : Fin 4 → ℕ} (x : Site4D N) (t : ℝ) :
    t * slope (N 0) (x 0).val = nextAngle x t - siteAngle x t := by
  unfold nextAngle siteAngle slope
  ring

theorem active_links {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (hn : ∀ i, 2 ≤ N i)
    (x : Site4D N) (t : ℝ) (a b : Amplitudes) (e f g : ℂ) :
    chargedLinks (linkAngle N t) (placement x a b e f g) (x, active) =
      magneticLinks (siteAngle x t) (nextAngle x t) e a b := by
  rw [chargedLinks, field_flux (hn 0), ite_eq_left rfl, angle_difference]
  simp [sides, active, magneticLinks, placement_here, placement_step hn, linkAngle, twist_zero]
  simp [shiftSite4D, mode_shift (hn 0), nextAngle]

theorem other_curls {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (hn : ∀ i, 2 ≤ N i)
    (x : Site4D N) (t : ℝ) (a b : Amplitudes) (e f g : ℂ) :
    let c (p : Plane) :=
      four (chargedLinks (linkAngle N t) (placement x a b e f g) (x, p))
    c p02 = (1 - f) * a 0 + b 2 - a 2 ∧
    c p03 = (1 - g) * a 0 + b 3 - a 3 ∧
    c p12 = (1 - f) * a 1 + twist (siteAngle x t) (e * a 2) - a 2 ∧
    c p13 = (1 - g) * a 1 + twist (siteAngle x t) (e * a 3) - a 3 ∧
    c p23 = (1 - g) * a 2 + (f - 1) * a 3 := by
  intro c
  simp only [c, chargedLinks, field_flux (hn 0), ite_eq_right (show p02 ≠ active by decide),
    ite_eq_right (show p03 ≠ active by decide), ite_eq_right (show p12 ≠ active by decide),
    ite_eq_right (show p13 ≠ active by decide), ite_eq_right (show p23 ≠ active by decide)]
  simp only [four, Nat.succ_eq_add_one, Nat.reduceAdd, sides, p02, Fin.isValue, cons_val_zero,
    placement_here, linkAngle, zero_ne_one, ↓reduceIte, cons_val_one, placement_step hn,
    twist_zero, Fin.reduceEq, add_zero, Matrix.cons_val, sub_self, p03, p12, siteAngle, p13, p23]
  simp only [Fin.isValue, shiftSite4D, ne_eq, Fin.reduceEq, not_false_eq_true,
    Function.update_of_ne, sub_self, twist_zero]
  repeat' first | constructor | ring1

theorem site_charged {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (hn : ∀ i, 2 ≤ N i)
    (x : Site4D N) (t : ℝ) (a b : Amplitudes) (e f g : ℂ) :
    bareSite (linkAngle N t) x (placement x a b e f g) 0 =
      2 * chargedSite (siteAngle x t) (nextAngle x t) e f g a b := by
  have hl := active_links hn x t a b e f g
  obtain ⟨h02, h03, h12, h13, h23⟩ := other_curls hn x t a b e f g
  have hsum (u : Fin 4 → ℂ) : ∑ i, u i = four u := Fin.sum_univ_four u
  have hne (p : Plane) (hp : p ≠ active) : flux (linkAngle N t) (x, p) = 0 := by
    rw [field_flux (hn 0), ite_eq_right hp]
  have hz (p : Plane) : ∑ i, neutralLinks (0 : Link4D N → ℝ) (x, p) i = 0 := by
    simp [neutralLinks, Fin.sum_univ_four]
  have he : flux (linkAngle N t) (x, active) = nextAngle x t - siteAngle x t := by
    rw [field_flux (hn 0), ite_eq_left rfl, angle_difference]
  simp only [bareSite, diagonal_hessian, planes, plaquetteForm, hz, he, hl, hsum,
    hne p02 (by decide), hne p03 (by decide), hne p12 (by decide), hne p13 (by decide),
    hne p23 (by decide), h02, h03, h12, h13, h23, Real.sin_zero, Real.cos_zero, chargedSite,
    transverse]
  ring

theorem cartan_pair {N : Fin 4 → ℕ} (p : Plaquette4D N) (u : Link4D N → ℂ) (t : ℝ) :
    plaquetteForm t 0 (neutralLinks (fun e ↦ (u e).re) p) +
    plaquetteForm t 0 (neutralLinks (fun e ↦ (u e).im) p) =
    Real.cos t * Complex.normSq (four (chargedLinks 0 u p)) := by
  have he : flux (0 : Link4D N → ℝ) p = 0 := by simp [flux]
  simp [plaquetteForm, chargedLinks, neutralLinks, he, twist_zero, four, Complex.normSq_apply,
    Fin.sum_univ_four, magneticSum, interaction]
  ring

theorem site_neutral {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (hn : ∀ i, 2 ≤ N i)
    (x : Site4D N) (t : ℝ) (a b : Amplitudes) (e f g : ℂ) :
    let u := placement x a b e f g
    bareSite (linkAngle N t) x 0 (fun l ↦ (u l).re) +
      bareSite (linkAngle N t) x 0 (fun l ↦ (u l).im) =
        2 * neutralSite (siteAngle x t) (nextAngle x t) e f g a b := by
  intro u
  have h₀ : linkAngle N 0 = 0 := by funext l; simp [linkAngle]
  have hl := active_links hn x 0 a b e f g
  have ht : siteAngle x 0 = 0 := by simp [siteAngle]
  have hu : nextAngle x 0 = 0 := by simp [nextAngle]
  rw [h₀, ht, hu] at hl
  have h := other_curls hn x 0 a b e f g
  simp only [h₀, ht] at h
  obtain ⟨h02, h03, h12, h13, h23⟩ := h
  have hne (p : Plane) (hp : p ≠ active) : flux (linkAngle N t) (x, p) = 0 := by
    rw [field_flux (hn 0), ite_eq_right hp]
  have he : flux (linkAngle N t) (x, active) = nextAngle x t - siteAngle x t := by
    rw [field_flux (hn 0), ite_eq_left rfl, angle_difference]
  have hz (p : Plane) : chargedLinks (linkAngle N t) 0 (x, p) = 0 := by
    funext i
    fin_cases i <;> simp [chargedLinks, twist]
  simp only [bareSite, diagonal_hessian, hz, ← sum_add_distrib, ← mul_add, cartan_pair]
  simp only [planes, he, hl, u, hne p02 (by decide), hne p03 (by decide), hne p12 (by decide),
    hne p13 (by decide), hne p23 (by decide), h02, h03, h12, h13, h23, Real.cos_zero,
    neutralSite, transverse]
  ring

/-! ## Evaluation of the exact matrix rows -/

abbrev LocalData (K : ℕ) := Fin K → Shift → ℂ

def evaluate {K : ℕ} (t : ℝ) (z : LocalData K) (r : Row K) :=
  (r.map fun e ↦ atAmplitude t e.2.2 * z e.1 e.2.1).sum

def value {K : ℕ} (t : ℝ) (z : LocalData K) (p : Piece K) :=
  (atAmplitude t p.1 * conj (evaluate t z p.2.1) * evaluate t z p.2.2).re

def cost {K : ℕ} (t : ℝ) (z : LocalData K) (l : List (Piece K)) :=
  (l.map (value t z)).sum

theorem cost_append {K : ℕ} (t : ℝ) (z : LocalData K) (l k : List (Piece K)) :
    cost t z (l ++ k) = cost t z l + cost t z k := by simp [cost]

theorem evaluate_append {K : ℕ} (t : ℝ) (z : LocalData K) (r u : Row K) :
    evaluate t z (r ++ u) = evaluate t z r + evaluate t z u := by simp [evaluate]

theorem square_value {K : ℕ} (t : ℝ) (z : LocalData K) (r : Row K) :
    value t z (square r) = Complex.normSq (evaluate t z r) := by
  simp [value, square, Complex.normSq_apply]

theorem cosine_value {K : ℕ} (t : ℝ) (z : LocalData K) (d : ℝ) (r : Row K) :
    value t z (cosine d, r, r) = Real.cos (2 * t * d) * Complex.normSq (evaluate t z r) := by
  rw [value, at_cosine, mul_assoc, Complex.re_ofReal_mul]
  simp [Complex.normSq_apply]

theorem magnetic_pair (t : ℝ) (z : LocalData 4) (d : ℝ) (r s : Row 4) :
    value t z (spin d, r, s) + value t z (-spin d, s, r) =
      Real.sin (2 * t * d) * interaction (evaluate t z r) (evaluate t z s) := by
  simp only [value, map_neg, at_spin, interaction, ← Complex.add_re, ← Complex.re_ofReal_mul]
  congr 1
  ring

theorem magnetic_value (t : ℝ) (z : LocalData 4) (d : ℝ) (u v w y : Row 4) :
    cost t z (magnetic d u v w y) = Real.sin (2 * t * d) *
      magneticSum ![evaluate t z u, evaluate t z v, evaluate t z w, evaluate t z y] := by
  have hp (r s : Row 4) :
      cost t z [(spin d, r, s), (-spin d, s, r)] =
        Real.sin (2 * t * d) * interaction (evaluate t z r) (evaluate t z s) := by
    simpa only [cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
      magnetic_pair t z d r s
  simp only [magnetic, pairs4, List.flatMap_cons, List.flatMap_nil, cost_append, hp]
  simp [magneticSum, cost]
  ring

def data (a b : Amplitudes) (l : ℂ) : LocalData 4 :=
  fun i d ↦ match d with
  | .here => a i
  | .fwd => b i
  | .back => l

def gaugeCost (t : ℝ) (e f g : ℂ) (a : Amplitudes) (l : ℂ) :=
  Complex.normSq (a 0 - l + (1 - conj (twist t e)) * a 1 +
    (1 - conj f) * a 2 + (1 - conj g) * a 3)

theorem at_forward (e : ℂ) (a t : ℝ) :
    atAmplitude t (transport e a true) = twist (2 * t * a) e := by
  rw [at_transport, twist, mul_comm e]
  congr 2
  simp
  ring

theorem at_backward (e : ℂ) (a t : ℝ) :
    atAmplitude t (transport (conj e) a false) = conj (twist (2 * t * a) e) := by
  rw [at_transport, twist, map_mul, ← Complex.exp_conj, mul_comm (conj e)]
  congr 2
  simp [map_ofNat]
  ring

theorem twist_mul (t : ℝ) (e z : ℂ) : twist t e * z = twist t (e * z) := mul_assoc _ _ _

theorem cost_cons {K : ℕ} (t : ℝ) (z : LocalData K) (p : Piece K) (l : List (Piece K)) :
    cost t z (p :: l) = value t z p + cost t z l := by simp [cost]

theorem cost_empty {K : ℕ} (t : ℝ) (z : LocalData K) : cost t z [] = 0 := rfl

theorem energy_rows (n : ℕ) (t A B : ℝ) (c : Bool) (e f g : ℂ) (a b : Amplitudes) (l : ℂ) :
    let s := 2 * t * A
    let u := 2 * t * B
    cost t (data a b l) (vectorPieces n c e f g A B) =
      (if c then chargedSite s u e f g a b else neutralSite s u e f g a b) +
        gaugeCost (if c then s else 0) e f g a l := by
  let d := B - A
  let S := if c then A else 0
  let U := if c then B else 0
  have hs : (if c then (A : ℂ) else 0) = (S : ℂ) := by cases c <;> simp [S]
  have hu : (if c then (B : ℂ) else 0) = (U : ℂ) := by cases c <;> simp [U]
  have hd : (if c then (B : ℂ) - A else 0) = ((U - S : ℝ) : ℂ) := by
    cases c <;> simp [S, U]
  have hx : (B : ℂ) - A = (d : ℂ) := (Complex.ofReal_sub _ _).symm
  have hy : (complexPhases n).cj e = conj e := rfl
  have hm (X : List (Piece 4)) : cost t (data a b l) (if c then X else []) =
      if c then cost t (data a b l) X else 0 := by cases c <;> simp [cost]
  dsimp only
  simp only [vectorPieces, cost_append, hm, cost_cons, cost_empty, cosine_value,
    square_value, hs, hu, ↓hd, hx, hy, magnetic_value, evaluate_append, add_zero]
  have ev (r : ℝ) (v : ℂ) (z : ℂ) : (twist r v - 1) * z = twist r (v * z) - z := by
    rw [sub_mul, twist_mul, one_mul]
  simp only [evaluate, data, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    map_one, map_neg, map_sub, at_scalar, at_forward, at_backward, one_mul, neg_mul,
    add_zero, ev, twist_mul, mul_sub, d, S, U]
  cases c <;> simp [chargedSite, neutralSite, transverse, gaugeCost, four, magneticLinks,
    sub_eq_add_neg, add_assoc]

theorem ghost_rows (t A : ℝ) (e f g a b : ℂ) :
    let d : LocalData 1 := fun _ m ↦ if m = .fwd then b else a
    cost t d (ghostPieces e f g A) =
      Complex.normSq (b - a) + Complex.normSq ((twist (2 * t * A) e - 1) * a) +
      Complex.normSq ((f - 1) * a) + Complex.normSq ((g - 1) * a) := by
  simp only [ghostPieces, cost_cons, cost_empty, square_value]
  simp [evaluate, at_forward, at_scalar, sub_eq_add_neg, add_assoc]

/-! ## Assembly of the local forms -/

abbrev Signal (K : ℕ) := Fin K → ℕ → ℂ

def sample {K : ℕ} (n x : ℕ) (t : ℝ) (u : Signal K) : LocalData K :=
  fun i s ↦ atAmplitude t (rowSign n x s) * u i (mv n x s)

def read {K : ℕ} (n x : ℕ) (t : ℝ) (r : Row K) (u : Signal K) :=
  ∑ i : Fin K × Fin n, atAmplitude t (readEntry n x r i) * u i.1 i.2.val

theorem read_cell {K : ℕ} {n x : ℕ} (hx : x < n) (t : ℝ) (u : Signal K)
    (r : Row K) : read n x t r u = evaluate t (sample n x t u) r := by
  induction r with
  | nil => simp [read, readEntry, evaluate]
  | cons a r ih =>
    let j : Fin K × Fin n := (a.1, ⟨mv n x a.2.1, mv_lt (by omega) hx _⟩)
    have he (i : Fin K × Fin n) :
        readEntry n x (a :: r) i =
          (if j = i then rowSign n x a.2.1 * a.2.2 else 0) + readEntry n x r i := by
      have he' : j = i ↔ a.1 = i.1 ∧ mv n x a.2.1 = i.2.val :=
        Prod.ext_iff.trans (and_congr_right fun _ ↦ Fin.ext_iff)
      simp only [he', readEntry_cons]
    have hh (i : Fin K × Fin n) :
        atAmplitude t (readEntry n x (a :: r) i) * u i.1 i.2.val =
          (if j = i then atAmplitude t (rowSign n x a.2.1 * a.2.2) * u i.1 i.2.val else 0) +
            atAmplitude t (readEntry n x r i) * u i.1 i.2.val := by
      rw [he]
      split <;> simp [add_mul]
    unfold read at ih ⊢
    simp only [hh, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ih]
    simp only [evaluate, List.map_cons, List.sum_cons, sample, j, map_mul]
    ring

def quadratic {K n : ℕ} (t : ℝ) (u : Signal K)
    (A : Matrix (Fin K × Fin n) (Fin K × Fin n) Curve) :=
  (∑ i, ∑ j, conj (u i.1 i.2.val) * atAmplitude t (A i j) * u j.1 j.2.val).re

def summand {K : ℕ} (n x : ℕ) (p : Piece K)
    (i j : Fin K × Fin n) :=
  p.1 * reflect (readEntry n x p.2.1 i) * readEntry n x p.2.2 j

theorem eval_piece {K : ℕ} {n x : ℕ} (hx : x < n) (t : ℝ) (u : Signal K) (p : Piece K) :
    quadratic t u (Matrix.of (summand n x p)) = value t (sample n x t u) p := by
  rw [value, ← read_cell hx, ← read_cell hx]
  simp only [quadratic, read, Matrix.of_apply, summand, map_mul, at_reflect, map_sum,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem eval_list {K n : ℕ} {ι : Type*} (t : ℝ) (u : Signal K) (s : List ι)
    (A : ι → Matrix (Fin K × Fin n) (Fin K × Fin n) Curve) :
    quadratic t u (Matrix.of fun i j ↦ (s.map fun a ↦ A a i j).sum) =
      (s.map fun a ↦ quadratic t u (A a)).sum := by
  induction s with
  | nil => simp [quadratic]
  | cons a s ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [quadratic, Matrix.of_apply, List.map_cons, List.sum_cons, map_add, mul_add,
      add_mul, sum_add_distrib, Complex.add_re]

theorem eval_form {K n : ℕ} (t : ℝ) (u : Signal K) (F : ℕ → List (Piece K)) :
    quadratic t u (form n F) = ∑ x ∈ range n, cost t (sample n x t u) (F x) := by
  let A (x : ℕ) := Matrix.of fun i j ↦ ((F x).map fun p ↦ summand n x p i j).sum
  refine (eval_list t u (List.range n) A).trans ?_
  rw [list_range_sum_eq]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have h := mem_range.mp hx
  exact (eval_list t u (F x) fun p ↦ Matrix.of (summand n x p)).trans
    (congrArg List.sum (List.map_congr_left fun p _ ↦ eval_piece h t u p))

/-- Local equality on arbitrary site and neighbour data. The first term
is the Hessian of the six SU(2) plaquettes and the second is the square
of the backward covariant divergence. -/
theorem charged_action {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (hn : ∀ i, 2 ≤ N i)
    (x : Site4D N) (t : ℝ) (a b : Amplitudes) (l e f g : ℂ) :
    cost t (data a b l) (vectorPieces (N 0) true e f g
      (cos2 (complexPhases (N 0)) (x 0).val) (cos2 (complexPhases (N 0)) ((x 0).val + 1))) =
      bareSite (linkAngle N t) x (placement x a b e f g) 0 / 2 +
        gaugeCost (siteAngle x t) e f g a l := by
  have h (i : ℕ) : cos2 (complexPhases (N 0)) i = ((2 * mode (N 0) i : ℝ) : ℂ) := by
    rw [mode_link]; push_cast; rfl
  rw [h, h, energy_rows, site_charged hn]
  have he (m : ℝ) : 2 * t * (2 * m) = 4 * t * m := by ring
  simp only [he, siteAngle, nextAngle, ite_true]
  ring

theorem neutral_action {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (hn : ∀ i, 2 ≤ N i)
    (x : Site4D N) (t : ℝ) (a b : Amplitudes) (l e f g : ℂ) :
    let u := placement x a b e f g
    cost t (data a b l) (vectorPieces (N 0) false e f g
      (cos2 (complexPhases (N 0)) (x 0).val) (cos2 (complexPhases (N 0)) ((x 0).val + 1))) =
      (bareSite (linkAngle N t) x 0 (fun j ↦ (u j).re) +
        bareSite (linkAngle N t) x 0 (fun j ↦ (u j).im)) / 2 + gaugeCost 0 e f g a l := by
  have h (i : ℕ) : cos2 (complexPhases (N 0)) i = ((2 * mode (N 0) i : ℝ) : ℂ) := by
    rw [mode_link]; push_cast; rfl
  dsimp only
  rw [h, h, energy_rows, site_neutral hn]
  have he (m : ℝ) : 2 * t * (2 * m) = 4 * t * m := by ring
  simp only [he, siteAngle, nextAngle, Bool.false_eq_true, ite_false]
  ring

def site (n x : ℕ) : Site4D (fun _ ↦ n) := fun _ ↦ (x : ZMod n)

def here (z : LocalData 4) : Amplitudes := fun i ↦ z i .here
def forward (z : LocalData 4) : Amplitudes := fun i ↦ z i .fwd

theorem vector_data (n : ℕ) (c : Bool) (x : ℕ) (e f g : ℂ) (t : ℝ) (z : LocalData 4) :
    cost t z (vectorPieces n c e f g (cos2 (complexPhases n) x) (cos2 (complexPhases n) (x + 1))) =
    cost t (data (here z) (forward z) (z 0 .back))
      (vectorPieces n c e f g (cos2 (complexPhases n) x) (cos2 (complexPhases n) (x + 1))) := by
  cases c <;> rfl

theorem vector_quadratic (n : ℕ) (c : Bool) (p q r : ℕ) (t : ℝ) (u : Signal 4) :
    quadratic t u (vectorFamily n c p q r) = ∑ x ∈ range n,
      let z := sample n x t u
      cost t (data (here z) (forward z) (z 0 .back))
        (vectorPieces n c (frequency n p) (frequency n q) (frequency n r)
          (cos2 (complexPhases n) x) (cos2 (complexPhases n) (x + 1))) := by
  rw [vectorFamily, eval_form]
  exact Finset.sum_congr rfl fun _ _ ↦ vector_data _ _ _ _ _ _ _ _

/-! ## The gauge variation and its real determinant

The four covariant differences form a rectangular matrix. Applying its
adjoint to the variation gives the Jacobian of the gauge condition.
Restriction of scalars counts both real coordinates of the charged plane.
-/

def difference (e f g a : ℂ) : Fin 4 → Row 1 :=
  ![[(0, .fwd, 1), (0, .here, -1)], [(0, .here, transport e a true - 1)],
    [(0, .here, scalar f - 1)], [(0, .here, scalar g - 1)]]

def orbit (n p q r : ℕ) (t : ℝ) :
    Matrix (Fin n × Fin 4) (Fin 1 × Fin n) ℂ :=
  Matrix.of fun i j ↦ atAmplitude t (readEntry n i.1.val
    (difference (frequency n p) (frequency n q) (frequency n r)
      (cos2 (complexPhases n) i.1.val) i.2) j)

theorem ghost_gram (n p q r : ℕ) (t : ℝ) :
    (ghostFamily n p q r).map (atAmplitude t) = (orbit n p q r t)ᴴ * orbit n p q r t := by
  ext i j : 1
  rw [Matrix.map_apply, ghostFamily, form, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [map_list_sum, List.map_map, list_range_sum_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Function.comp_def, ghostPieces, square, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, one_mul, map_add, map_mul, at_reflect, Fin.sum_univ_four, orbit,
    Matrix.conjTranspose_apply, Matrix.of_apply, add_assoc]
  rfl

def gaugeJacobian (n p q r : ℕ) (t : ℝ) :=
  LinearMap.det (Matrix.toLin' ((orbit n p q r t)ᴴ * orbit n p q r t) |>.restrictScalars ℝ)

theorem real_determinant {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    LinearMap.det (A.toLin'.restrictScalars ℝ) = ‖A.det‖ ^ 2 := by
  rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_eq]
  exact Complex.normSq_eq_norm_sq A.det

def realDet {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I Curve) (t : ℝ) :=
  LinearMap.det ((A.map (atAmplitude t)).toLin'.restrictScalars ℝ)

theorem gaugeJacobian_eq (n p q r : ℕ) (t : ℝ) :
    gaugeJacobian n p q r t = realDet (ghostFamily n p q r) t := by
  rw [realDet, ghost_gram, gaugeJacobian]

theorem real_log_ratio {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I Curve) (t : ℝ) :
    Real.log (realDet A t / realDet A 0) = 2 * logRatio A t := by
  rw [realDet, realDet, real_determinant, real_determinant, ← div_pow, Real.log_pow,
    logRatio, norm_div]
  norm_num

theorem charged_count (n p q r : ℕ) (t : ℝ) :
    channel n p q r t =
      1 / 2 * Real.log (realDet (vectorFamily n true p q r) t /
        realDet (vectorFamily n true p q r) 0) -
      Real.log (gaugeJacobian n p q r t / gaugeJacobian n p q r 0) +
      1 / 2 * logRatio (vectorFamily n false p q r) t := by
  rw [channel, gaugeJacobian_eq, gaugeJacobian_eq, real_log_ratio, real_log_ratio]
  ring

open Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
  (inx ipv inx_ipv ipv_inx nxt0 prv0 nxt0_prv0)

def forwardPhase (n p q r : ℕ) (t : ℝ) (i : Fin n) : Fin 4 → ℂ :=
  ![atAmplitude t (rowSign n i.val .fwd),
    twist (4 * t * mode n i.val) (frequency n p), frequency n q, frequency n r]

theorem orbit_apply (n p q r : ℕ) (t : ℝ) (x : Fin n) (d : Fin 4) (j : Fin 1 × Fin n) :
    orbit n p q r t (x, d) j =
      (if inx d x = j.2 then forwardPhase n p q r t x d else 0) -
      (if x = j.2 then 1 else 0) := by
  obtain ⟨k, y⟩ := j
  fin_cases k
  have he (i : Fin n) : i.val = y.val ↔ i = y := Fin.ext_iff.symm
  have he' : mv n x.val .fwd = y.val ↔ nxt0 x = y := he (nxt0 x)
  have he'' : mv n x.val .here = y.val ↔ x = y := he x
  have h (u : ℂ) :
      atAmplitude t (transport u (cos2 (complexPhases n) x.val) true) =
        twist (4 * t * mode n x.val) u := by
    rw [show cos2 (complexPhases n) x.val = ((2 * mode n x.val : ℝ) : ℂ) by
      rw [mode_link]; push_cast; rfl, at_forward,
      show 2 * t * (2 * mode n x.val) = 4 * t * mode n x.val by ring]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp [orbit, difference, forwardPhase, inx, readEntry_cons, readEntry_nil, he', he'',
      show rowSign n x.val .here = 1 from rfl, apply_ite (atAmplitude t), h, at_scalar,
      sub_eq_add_neg] <;> split_ifs <;> simp

theorem gauge_variation (n p q r : ℕ) (t : ℝ) (ψ : Fin 1 × Fin n → ℂ) (x : Fin n) (d : Fin 4) :
    (orbit n p q r t *ᵥ ψ) (x, d) =
      forwardPhase n p q r t x d * ψ (0, inx d x) - ψ (0, x) := by
  simp [Matrix.mulVec, dotProduct, orbit_apply, Fintype.sum_prod_type, sub_mul, sum_sub_distrib,
    ite_mul]

theorem gauge_adjoint (n p q r : ℕ) (t : ℝ) (u : Fin n × Fin 4 → ℂ) (x : Fin n) :
    ((orbit n p q r t)ᴴ *ᵥ u) (0, x) =
      ∑ d, (conj (forwardPhase n p q r t (ipv d x) d) * u (ipv d x, d) - u (x, d)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    orbit_apply, ← starRingEnd_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have he (i : Fin n) : inx d i = x ↔ i = ipv d x :=
    ⟨fun h ↦ by rw [← h, ipv_inx], fun h ↦ by rw [h, inx_ipv]⟩
  simp only [he, map_sub, apply_ite (starRingEnd ℂ), map_zero, map_one, sub_mul,
    ite_mul, zero_mul, one_mul, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

theorem reverse_sign {n : ℕ} (t : ℝ) (x : Fin n) :
    conj (atAmplitude t (rowSign n (prv0 x).val .fwd)) = atAmplitude t (rowSign n x.val .back) := by
  have he : (prv0 x).val + 1 = n ↔ x.val = 0 := by
    have hx := forward_index (prv0 x)
    rw [nxt0_prv0] at hx
    omega
  by_cases h : x.val = 0 <;> simp [rowSign, he, h]

theorem gauge_cost_eq (n p q r : ℕ) (t : ℝ) (u : Signal 4) (x : Fin n) :
    let z := sample n x.val t u
    let w (i : Fin n × Fin 4) := u i.2 i.1.val
    gaugeCost (4 * t * mode n x.val) (frequency n p) (frequency n q) (frequency n r)
      (here z) (z 0 .back) = Complex.normSq (((orbit n p q r t)ᴴ *ᵥ w) (0, x)) := by
  intro z w
  rw [gauge_adjoint, Fin.sum_univ_four]
  symm
  rw [← Complex.normSq_neg]
  congr 1
  simp [forwardPhase, ipv, here, z, sample, reverse_sign, w,
    show mv n x.val .back = (prv0 x).val from rfl, show mv n x.val .here = x.val from rfl,
    show rowSign n x.val .here = 1 from rfl]
  ring

theorem charged_quadratic (n p q r : ℕ) [NeZero n] (hn : 2 ≤ n) (t : ℝ) (u : Signal 4) :
    let w (i : Fin n × Fin 4) := u i.2 i.1.val
    quadratic t u (vectorFamily n true p q r) = ∑ i : Fin n,
      let x := site n i.val
      let z := sample n i.val t u
      let v := placement x (here z) (forward z) (frequency n p) (frequency n q) (frequency n r)
      bareSite (linkAngle (fun _ ↦ n) t) x v 0 / 2 +
        Complex.normSq (((orbit n p q r t)ᴴ *ᵥ w) (0, i)) := by
  intro w
  rw [vector_quadratic, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let z := sample n i.val t u
  have hs : ((site n i.val) 0).val = i.val := ZMod.val_natCast_of_lt i.isLt
  have h := charged_action (N := fun _ ↦ n) (fun _ ↦ hn) (site n i.val) t (here z)
    (forward z) (z 0 .back) (frequency n p) (frequency n q) (frequency n r)
  simp only [siteAngle, hs] at h
  exact h.trans (congrArg (_ + ·) (gauge_cost_eq n p q r t u i))

theorem neutral_quadratic (n p q r : ℕ) [NeZero n] (hn : 2 ≤ n) (t : ℝ) (u : Signal 4) :
    let w (i : Fin n × Fin 4) := u i.2 i.1.val
    quadratic t u (vectorFamily n false p q r) = ∑ i : Fin n,
      let x := site n i.val
      let z := sample n i.val t u
      let v := placement x (here z) (forward z) (frequency n p) (frequency n q) (frequency n r)
      (bareSite (linkAngle (fun _ ↦ n) t) x 0 (fun j ↦ (v j).re) +
        bareSite (linkAngle (fun _ ↦ n) t) x 0 (fun j ↦ (v j).im)) / 2 +
        Complex.normSq (((orbit n p q r 0)ᴴ *ᵥ w) (0, i)) := by
  intro w
  rw [vector_quadratic, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let z := sample n i.val t u
  have hs : ((site n i.val) 0).val = i.val := ZMod.val_natCast_of_lt i.isLt
  have h := neutral_action (N := fun _ ↦ n) (fun _ ↦ hn) (site n i.val) t (here z)
    (forward z) (z 0 .back) (frequency n p) (frequency n q) (frequency n r)
  simp only [hs] at h
  have he : sample n i.val 0 u = z := by
    funext d s
    cases s with
    | here => simp [z, sample, rowSign]
    | fwd => by_cases hx : i.val + 1 = n <;> simp [z, sample, rowSign, hx]
    | back => by_cases hx : i.val = 0 <;> simp [z, sample, rowSign, hx]
  have hg := gauge_cost_eq n p q r 0 u i
  simp only [he, mul_zero, zero_mul] at hg
  exact h.trans (congrArg (_ + ·) hg)

/-! ## The differential of the gauge action on SU(2) links -/

open Aperanton.SimpleLieMatrixReduction4D (lieTangent unitOfUnitary)
open Aperanton.LieExpHaarJacobian4D
open Aperanton.VelocitiesOfWordsAndCharacterSecondDerivativeAtAUnitStart4D
  (HasVel hasVel_oneParam)

abbrev Tangent := lieTangent su2Subgroup isClosed_su2Subgroup

def tangent (u : ℂ) (v : ℝ) : Tangent :=
  ⟨algebra u v, algebra_skew u v, fun s ↦ by
    change (NormedSpace.exp (s • algebra u v)).det = 1
    exact ExceptionalCompactLieGroups4D.det_exp_eq_one_of_trace_eq_zero
      (by rw [Matrix.trace_smul, algebra_trace, smul_zero])⟩

def motion (X : Tangent) (s : ℝ) : SU2Group :=
  expLie su2Subgroup isClosed_su2Subgroup (s • X)

theorem motion_velocity (X : Tangent) : HasVel su2FundRep (motion X) X.1 :=
  hasVel_oneParam _ _ _ fun _ ↦ rfl

theorem conjugate_velocity (X : Tangent) (g : SU2Group) :
    HasVel su2FundRep (fun s ↦ g * motion X s * g⁻¹) (g.1.1 * X.1 * g.1.1ᴴ) := by
  apply hasVel_oneParam
  intro s
  change g.1.1 * NormedSpace.exp (s • X.1) * g.1.1ᴴ =
    NormedSpace.exp (s • (g.1.1 * X.1 * g.1.1ᴴ))
  rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]
  exact (Matrix.exp_units_conj (unitOfUnitary g.1) (s • X.1)).symm

def moveGauge {N : Fin 4 → ℕ} (u : Site4D N → ℂ) (v : Site4D N → ℝ)
    (s : ℝ) (x : Site4D N) := (motion (tangent (u x) (v x)) s)⁻¹

theorem relative_gauge {N : Fin 4 → ℕ} (u : Site4D N → ℂ) (v : Site4D N → ℝ)
    (t : ℝ) (e : Link4D N) :
    HasVel su2FundRep
      (fun s ↦ gaugeTransform4D (moveGauge u v s) (background N t) e * (background N t e)⁻¹)
      (algebra (twist (linkAngle N t e) (u (shiftSite4D e.1 e.2)) - u e.1)
        (v (shiftSite4D e.1 e.2) - v e.1)) := by
  let y := shiftSite4D e.1 e.2
  have h := (motion_velocity (tangent (u e.1) (v e.1))).inv.mul
    (conjugate_velocity (tangent (u y) (v y)) (background N t e))
  have hd : (tangent (u e.1) (v e.1)).1ᴴ + (background N t e).1.1 *
      (tangent (u y) (v y)).1 * (background N t e).1.1ᴴ =
      algebra (twist (linkAngle N t e) (u y) - u e.1) (v y - v e.1) := by
    rw [angle_background]
    change (algebra _ _)ᴴ + diagonal _ * algebra _ _ * (diagonal _)ᴴ = _
    rw [algebra_skew, transport_algebra]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [algebra, twist] <;> ring
  rw [hd] at h
  simpa only [moveGauge, gaugeTransform4D, inv_inv, mul_assoc] using h

/-- The same four rows that generate the ghost matrix are the actual
velocities of the four outgoing links under a common site gauge change.
Use the antiperiodic sign in the neighbour data at the seam. -/
theorem orbit_is_gauge_velocity (n p q r : ℕ) [NeZero n] (hn : 2 ≤ n) (t : ℝ)
    (ψ : Fin 1 × Fin n → ℂ) (i : Fin n) :
    ∃ u : Site4D (fun _ ↦ n) → ℂ, ∀ d : Fin 4,
      let e := (site n i.val, d)
      let V := background (fun _ ↦ n) t
      HasVel su2FundRep (fun s ↦ gaugeTransform4D (moveGauge u 0 s) V e * (V e)⁻¹)
        (algebra ((orbit n p q r t *ᵥ ψ) (i, d)) 0) := by
  let x := site n i.val
  let a : Amplitudes := fun _ ↦ ψ (0, i)
  let b : Amplitudes := fun _ ↦ atAmplitude t (rowSign n i.val .fwd) * ψ (0, nxt0 i)
  let u (z : Site4D (fun _ ↦ n)) :=
    placement x a b (frequency n p) (frequency n q) (frequency n r) (z, 0)
  refine ⟨u, fun d ↦ ?_⟩
  have hs : (x 0).val = i.val := ZMod.val_natCast_of_lt i.isLt
  have h := relative_gauge u 0 t (x, d)
  have he : twist (linkAngle (fun _ ↦ n) t (x, d)) (u (shiftSite4D x d)) - u x =
      (orbit n p q r t *ᵥ ψ) (i, d) := by
    rw [gauge_variation]
    simp only [u, placement_here, placement_step (N := fun _ ↦ n) (fun _ ↦ hn)]
    fin_cases d <;> simp [a, b, inx, forwardPhase, linkAngle, hs, twist_zero, twist_mul]
  simp only [he, Pi.zero_apply, sub_zero] at h
  exact h

/-! ## Haar density and normalized gauge volume -/

open MeasureTheory
open Aperanton.OneLoopBackgroundDetShift4D (chartPullback_log_det_cancels_jacobian)

theorem gauge_volume {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (F : (Link4D N → SU2Group) → ℝ) :
    (∫ g : Site4D N → SU2Group, ∫ U, F (gaugeTransform4D g U) ∂linkHaar4D SU2Group N
      ∂Measure.pi (fun _ ↦ probHaar SU2Group)) =
      ∫ U, F U ∂linkHaar4D SU2Group N := by
  have h (g : Site4D N → SU2Group) :
      (∫ U, F (gaugeTransform4D g U) ∂linkHaar4D SU2Group N) =
        ∫ U, F U ∂linkHaar4D SU2Group N := by
    have hp : MeasurePreserving (gaugeHomeomorph4D SU2Group g).toMeasurableEquiv
        (linkHaar4D SU2Group N) (linkHaar4D SU2Group N) :=
      measurePreserving_gaugeTransform4D SU2Group g
    exact hp.integral_comp' F
  simp_rw [h]
  simp

def chartConstant := haarChartConst su2Subgroup isClosed_su2Subgroup

theorem chartConstant_pos : 0 < chartConstant :=
  haarChartConst_pos su2Subgroup isClosed_su2Subgroup

theorem haar_borel_eq (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [m : MeasurableSpace G] [h : BorelSpace G] (s : Set G) (f : G → ℝ) :
    (∫ x in s, f x ∂probHaar G) =
      (letI : MeasurableSpace G := borel G
       letI : BorelSpace G := ⟨rfl⟩
       ∫ x in s, f x ∂probHaar G) := by
  have he := h.measurable_eq
  subst m
  rfl

theorem translated_density {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    [CompactSpace H] (hc : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (v : H) {f : H → ℝ} (hf : Continuous f)
    {r : ℝ} (hr : 0 < r) (hu : r ≤ haarChartRadius H hc) :
    (letI : MeasurableSpace H := borel H
     letI : BorelSpace H := ⟨rfl⟩
     ∫ u in expBall H hc r, f (u * v) ∂probHaar H) =
      haarChartConst H hc * ∫ X in lieBall H hc r,
        f (expLie H hc X * v) * haarExpJacobian X ∂lieLebesgue H hc :=
  (haar_borel_eq H _ _).symm.trans (probHaar_expBall_eq_integral_jacobian H hc
    (f := fun u ↦ f (u * v)) (hf.comp (continuous_id.mul continuous_const)) hr hu)

/-- The constant in the density is independent of the chosen background link. -/
theorem link_density (v : SU2Group) {f : SU2Group → ℝ} (hf : Continuous f)
    {r : ℝ} (hr : 0 < r) (hu : r ≤ haarChartRadius su2Subgroup isClosed_su2Subgroup) :
    (∫ u in expBall su2Subgroup isClosed_su2Subgroup r, f (u * v) ∂probHaar SU2Group) =
      chartConstant * ∫ X in lieBall su2Subgroup isClosed_su2Subgroup r,
        f (expLie su2Subgroup isClosed_su2Subgroup X * v) * haarExpJacobian X
        ∂lieLebesgue su2Subgroup isClosed_su2Subgroup :=
  translated_density su2Subgroup isClosed_su2Subgroup v hf hr hu

/-! ## Nonvanishing on a common neighbourhood of the reference field -/

theorem realDet_eventually {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I Curve)
    (J : Matrix I I (Jet2 ℂ)) (he : A.map series = J) (hn : (J.map Jet2.c0).det ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < realDet A t := by
  obtain ⟨he₀, g, hg, _⟩ := tracks_curve A.det
  change atAmplitude 0 A.det = _ at he₀
  have hj : series A.det = J.det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det he
  have h : atAmplitude 0 A.det ≠ 0 := by
    rw [he₀, hj, det_c0]
    exact hn
  filter_upwards [(hg 0).continuousAt.eventually_ne h] with t ht
  simp only [RingHom.map_det] at ht
  rw [realDet, real_determinant]
  exact pow_pos (norm_pos_iff.mpr ht) _

def Regular (n p q r : ℕ) (t : ℝ) : Prop :=
  0 < realDet (vectorFamily n true p q r) t ∧
  0 < realDet (vectorFamily n false p q r) t ∧ 0 < gaugeJacobian n p q r t

theorem regular (n : ℕ) (hn : 3 ≤ n) (p q r : ℕ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Regular n p q r t := by
  have h (c : Bool) := realDet_eventually _ _ (vector_series n c p q r)
    (vecOp_det_c0_ne_zero n hn c c p q r)
  have hs := realDet_eventually _ _ (ghost_series n p q r) (ghOp_det_c0_ne_zero n hn p q r)
  filter_upwards [h true, h false, hs] with t h₁ h₂ h₃
  exact ⟨h₁, h₂, by rwa [gaugeJacobian_eq]⟩

def RegularBox (n : ℕ) (t : ℝ) :=
  ∀ p ∈ range n, ∀ q ∈ range n, ∀ r ∈ range n, Regular n p q r t

theorem regular_box (n : ℕ) (hn : 3 ≤ n) : ∀ᶠ t in 𝓝 (0 : ℝ), RegularBox n t :=
  (Filter.eventually_all_finset (range n)).mpr fun p _ ↦
    (Filter.eventually_all_finset (range n)).mpr fun q _ ↦
      (Filter.eventually_all_finset (range n)).mpr fun r _ ↦ regular n hn p q r

/-- The real determinant of the derivative of the gauge condition is
strictly positive here. The normal equation has a unique solution. -/
theorem gauge_nondegenerate {n p q r : ℕ} {t : ℝ} (h : Regular n p q r t)
    (b : Fin 1 × Fin n → ℂ) :
    ∃! ψ : Fin 1 × Fin n → ℂ,
      (orbit n p q r t)ᴴ *ᵥ (orbit n p q r t *ᵥ ψ) = b := by
  let A := (orbit n p q r t)ᴴ * orbit n p q r t
  have hd : A.det ≠ 0 := by
    have hg := h.2.2
    rw [gaugeJacobian, real_determinant] at hg
    change 0 < ‖A.det‖ ^ 2 at hg
    exact fun he ↦ by simp [he] at hg
  have hi : IsUnit A.det := isUnit_iff_ne_zero.mpr hd
  simp only [Matrix.mulVec_mulVec]
  refine ⟨A⁻¹ *ᵥ b, ?_, fun ψ hψ ↦ ?_⟩
  · change A *ᵥ (A⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hi, Matrix.one_mulVec]
  · change A *ᵥ ψ = b at hψ
    rw [← hψ, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hi, Matrix.one_mulVec]

/-- The neutral field is real. Its determinant on the complexification
is counted once, while the charged plane already has two real coordinates.
The neutral gauge differential is independent of the background. -/
def vectorDet (n p q r : ℕ) (t : ℝ) :=
  realDet (vectorFamily n true p q r) t * Real.sqrt (realDet (vectorFamily n false p q r) t)

theorem vectorDet_pos {n p q r : ℕ} {t : ℝ} (h : Regular n p q r t) :
    0 < vectorDet n p q r t := mul_pos h.1 (Real.sqrt_pos.mpr h.2.1)

def boxProduct (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  ∏ p ∈ range n, ∏ q ∈ range n, ∏ r ∈ range n, f p q r

def vectorProduct (n : ℕ) (t : ℝ) := boxProduct n (fun p q r ↦ vectorDet n p q r t)

def gaugeProduct (n : ℕ) (t : ℝ) := boxProduct n (fun p q r ↦ gaugeJacobian n p q r t)

theorem vectorProduct_pos {n : ℕ} {t : ℝ} (h : RegularBox n t) : 0 < vectorProduct n t :=
  Finset.prod_pos fun p hp ↦ Finset.prod_pos fun q hq ↦ Finset.prod_pos fun r hr ↦
    vectorDet_pos (h p hp q hq r hr)

theorem gaugeProduct_pos {n : ℕ} {t : ℝ} (h : RegularBox n t) : 0 < gaugeProduct n t :=
  Finset.prod_pos fun p hp ↦ Finset.prod_pos fun q hq ↦ Finset.prod_pos fun r hr ↦
    (h p hp q hq r hr).2.2

theorem log_product (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ p ∈ range n, ∀ q ∈ range n, ∀ r ∈ range n, 0 < f p q r) :
    Real.log (boxProduct n f) =
      ∑ p ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n, Real.log (f p q r) := by
  have h₁ (p : ℕ) (hp : p ∈ range n) (q : ℕ) (hq : q ∈ range n) :=
    Finset.prod_pos (h p hp q hq)
  have h₂ (p : ℕ) (hp : p ∈ range n) := Finset.prod_pos (h₁ p hp)
  rw [boxProduct, Real.log_prod fun p hp ↦ (h₂ p hp).ne']
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Real.log_prod fun q hq ↦ (h₁ p hp q hq).ne']
  exact Finset.sum_congr rfl fun q hq ↦ Real.log_prod fun r hr ↦ (h p hp q hq r hr).ne'

theorem channel_eq {n p q r : ℕ} {t : ℝ} (ht : Regular n p q r t)
    (h₀ : Regular n p q r 0) :
    channel n p q r t =
      (1 / 2 * Real.log (vectorDet n p q r t) - Real.log (gaugeJacobian n p q r t)) -
      (1 / 2 * Real.log (vectorDet n p q r 0) - Real.log (gaugeJacobian n p q r 0)) := by
  have h := real_log_ratio (vectorFamily n false p q r) t
  rw [Real.log_div ht.2.1.ne' h₀.2.1.ne'] at h
  rw [charged_count, Real.log_div ht.1.ne' h₀.1.ne', Real.log_div ht.2.2.ne' h₀.2.2.ne',
    vectorDet, vectorDet, Real.log_mul ht.1.ne' (Real.sqrt_pos.mpr ht.2.1).ne',
    Real.log_mul h₀.1.ne' (Real.sqrt_pos.mpr h₀.2.1).ne',
    Real.log_sqrt ht.2.1.le, Real.log_sqrt h₀.2.1.le]
  linarith

def effective (n : ℕ) (t : ℝ) :=
  1 / 2 * Real.log (vectorProduct n t) - Real.log (gaugeProduct n t)

theorem effective_eq {n : ℕ} {t : ℝ} (h : RegularBox n t) :
    effective n t = ∑ p ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n,
      (1 / 2 * Real.log (vectorDet n p q r t) - Real.log (gaugeJacobian n p q r t)) := by
  rw [effective, vectorProduct, gaugeProduct,
    log_product _ _ fun p hp q hq r hr ↦ vectorDet_pos (h p hp q hq r hr),
    log_product _ _ fun p hp q hq r hr ↦ (h p hp q hq r hr).2.2]
  simp only [sum_sub_distrib, Finset.mul_sum]

theorem vacuum_subtraction {n : ℕ} {t : ℝ} (ht : RegularBox n t) (h₀ : RegularBox n 0) :
    exactLogs n t = effective n t - effective n 0 := by
  rw [effective_eq ht, effective_eq h₀, exactLogs]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦
    Finset.sum_congr rfl fun r hr ↦ channel_eq (ht p hp q hq r hr) (h₀ p hp q hq r hr)

/-! ## Hermiticity of the finite-amplitude fluctuation -/

section Symmetry

variable {K n x : ℕ} {t : ℝ}

def entries (n x : ℕ) (s : List (Piece K)) (i j : Fin K × Fin n) :=
  (s.map fun p ↦ summand n x p i j).sum

def Balanced (n x : ℕ) (t : ℝ) (s : List (Piece K)) :=
  ∀ i j, conj (atAmplitude t (entries n x s j i)) = atAmplitude t (entries n x s i j)

theorem Balanced.append {s u : List (Piece K)} (hs : Balanced n x t s) (hu : Balanced n x t u) :
    Balanced n x t (s ++ u) := by
  intro i j
  have he (i j) : entries n x (s ++ u) i j = entries n x s i j + entries n x u i j := by
    simp only [entries, List.map_append, List.sum_append]
  rw [he, he, map_add, map_add, map_add, hs, hu]

theorem Balanced.empty : Balanced n x t ([] : List (Piece K)) := by
  intro i j
  simp [entries]

theorem Balanced.self (r : Row K) (w : Curve)
    (h : conj (atAmplitude t w) = atAmplitude t w) : Balanced n x t [(w, r, r)] := by
  intro i j
  simp only [entries, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    summand, map_mul, at_reflect, starRingEnd_self_apply, h]
  ring

theorem Balanced.square_cons {s : List (Piece K)} (r : Row K)
    (hs : Balanced n x t s) : Balanced n x t (square r :: s) :=
  (Balanced.self r 1 (by rw [map_one, map_one])).append hs

theorem Balanced.pairs (d : ℝ) (s : List (Row K × Row K)) :
    Balanced n x t (s.flatMap fun p ↦
      [(spin d, p.1, p.2), (-spin d, p.2, p.1)]) := by
  induction s with
  | nil => exact Balanced.empty
  | cons a s ih =>
    rw [List.flatMap_cons]
    apply Balanced.append _ ih
    intro i j
    simp only [entries, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      summand, map_mul, at_reflect, starRingEnd_self_apply, map_neg, map_add, at_spin,
      Complex.conj_I, Complex.conj_ofReal]
    ring

theorem balanced_vector (n x : ℕ) (t : ℝ) (c : Bool) (e f g : ℂ) (a b : ℝ) :
    Balanced n x t (vectorPieces n c e f g a b) := by
  unfold vectorPieces
  dsimp only
  rw [← Complex.ofReal_sub]
  apply Balanced.append
  · apply Balanced.append
    · exact Balanced.self _ _ (by rw [at_cosine, Complex.conj_ofReal])
    · cases c
      · exact Balanced.empty
      · exact Balanced.pairs (b - a) _
  · repeat' apply Balanced.square_cons
    exact Balanced.empty

theorem hermitian_form {F : ℕ → List (Piece K)} (h : ∀ x, Balanced n x t (F x)) :
    ((form n F).map (atAmplitude t)).IsHermitian := by
  change ((form n F).map (atAmplitude t))ᴴ = _
  ext i j : 1
  have he (i j) : form n F i j = ((List.range n).map fun k ↦ entries n k (F k) i j).sum := rfl
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, he, ← starRingEnd_apply,
    map_list_sum, List.map_map, Function.comp_def]
  exact congrArg List.sum (List.map_congr_left fun k _ ↦ h k i j)

theorem hermitian_vector (n : ℕ) (c : Bool) (p q r : ℕ) (t : ℝ) :
    ((vectorFamily n c p q r).map (atAmplitude t)).IsHermitian := by
  apply hermitian_form
  intro x
  have he (k : ℕ) : cos2 (complexPhases n) k = ((2 * mode n k : ℝ) : ℂ) := by
    rw [mode_link]; push_cast; rfl
  simp only [he]
  exact balanced_vector _ _ _ _ _ _ _ _ _

end Symmetry

/-! ## Positivity of the quadratic integral near zero -/

open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
  (PosRe reForm)
open Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D
  (posRe_vecOp_c0)

section Positive

variable {I : Type*} [Fintype I]

theorem continuous_curve (f : Curve) : Continuous (fun t ↦ atAmplitude t f) := by
  obtain ⟨_, g, h, _⟩ := tracks_curve f
  exact continuous_iff_continuousAt.mpr fun t ↦ (h t).continuousAt

theorem form_unit (A : Matrix I I ℂ) (u : I → ℂ) (c : ℝ) :
    reForm A (c • u) = c ^ 2 * reForm A u := by
  rw [reForm, reForm, Matrix.mulVec_smul, star_smul, star_trivial, smul_dotProduct,
    dotProduct_smul, Complex.smul_re, Complex.smul_re]
  ring

theorem open_positivity (A : Matrix I I Curve)
    (h : PosRe (A.map (atAmplitude 0))) :
    ∀ᶠ t in 𝓝 (0 : ℝ), PosRe (A.map (atAmplitude t)) := by
  classical
  let U := {z : ℝ × (I → ℂ) | 0 < reForm (A.map (atAmplitude z.1)) z.2}
  have ho : IsOpen U := by
    refine isOpen_lt continuous_const ?_
    simp only [reForm, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.map_apply]
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_snd).star.mul
        (continuous_finsetSum _ fun j _ ↦
          ((continuous_curve (A i j)).comp continuous_fst).mul
            ((continuous_apply j).comp continuous_snd)))
  have hs : ({0} : Set ℝ) ×ˢ Metric.sphere (0 : I → ℂ) 1 ⊆ U := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    change u = 0 at hu
    subst u
    apply h
    intro he
    change v = 0 at he
    simp [he] at hv
  obtain ⟨V, W, hv, _, h₀, hw, hsub⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) ho hs
  filter_upwards [hv.mem_nhds (h₀ (Set.mem_singleton _))] with t ht u hu
  have hn := norm_pos_iff.mpr hu
  have hh : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : I → ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  have he : 0 < reForm (A.map (atAmplitude t)) (‖u‖⁻¹ • u) :=
    hsub (a := (t, ‖u‖⁻¹ • u)) ⟨ht, hw hh⟩
  rw [form_unit] at he
  exact pos_of_mul_pos_right he (sq_nonneg _)

omit [Fintype I] in
theorem at_reference (A : Matrix I I Curve) :
    A.map (atAmplitude 0) = (A.map series).map Jet2.c0 := by
  ext i j : 1
  exact (tracks_curve (A i j)).1

theorem positive_vector (n : ℕ) (hn : 3 ≤ n) (c : Bool) (p q r : ℕ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), PosRe ((vectorFamily n c p q r).map (atAmplitude t)) := by
  apply open_positivity
  rw [at_reference, vector_series]
  exact posRe_vecOp_c0 n hn c c p q r

end Positive

/-! ## Real Gaussian integration on the charged plane -/

open Aperanton.Section5ToIntegralBridge4D (integral_gaussian_matrix_posDef)
open WithLp

section Gaussian

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Waves (I : Type*) [Fintype I] := EuclideanSpace ℂ I

local instance realWaves : InnerProductSpace ℝ (Waves I) :=
  InnerProductSpace.rclikeToReal ℂ (Waves I)

abbrev coordCount (I : Type*) [Fintype I] := Module.finrank ℝ (Waves I)

def realBasis (I : Type*) [Fintype I] :=
  stdOrthonormalBasis ℝ (Waves I)

def realMatrix (A : Matrix I I ℂ) :=
  LinearMap.toMatrix (realBasis I).toBasis (realBasis I).toBasis
    (A.toEuclideanLin.restrictScalars ℝ)

theorem realMatrix_det (A : Matrix I I ℂ) :
    (realMatrix A).det = LinearMap.det (A.toLin'.restrictScalars ℝ) := by
  rw [realMatrix, LinearMap.det_toMatrix, LinearMap.det_restrictScalars,
    LinearMap.det_restrictScalars, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin, LinearMap.det_toLin']

theorem realMatrix_symm {A : Matrix I I ℂ} (h : A.IsHermitian) :
    (realMatrix A).IsSymm := by
  have he : (realMatrix A).IsHermitian :=
    (LinearMap.isHermitian_toMatrix_iff _).mpr
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).restrictScalars
  exact (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans he.eq

def coords (u : Waves I) := ofLp ((realBasis I).repr u)

omit [DecidableEq I] in
theorem coords_apply (u : Waves I) :
    coords u = ((realBasis I).toBasis.repr u : Fin (coordCount I) → ℝ) :=
  funext fun i ↦ ((realBasis I).coe_toBasis_repr_apply u i).symm

theorem realMatrix_action (A : Matrix I I ℂ) (u : Waves I) :
    realMatrix A *ᵥ coords u = coords (A.toEuclideanLin u) := by
  rw [coords_apply, coords_apply]
  exact LinearMap.toMatrix_mulVec_repr _ _ (A.toEuclideanLin.restrictScalars ℝ) u

theorem realMatrix_form (A : Matrix I I ℂ) (u : Waves I) :
    coords u ⬝ᵥ realMatrix A *ᵥ coords u = reForm A (ofLp u) := by
  rw [realMatrix_action, dotProduct_comm]
  have h := (realBasis I).repr.inner_map_map u (A.toEuclideanLin u)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  refine h.trans ?_
  change (inner ℂ u (A.toEuclideanLin u)).re = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem realMatrix_pos {A : Matrix I I ℂ} (hp : PosRe A)
    (v : Fin (coordCount I) → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ realMatrix A *ᵥ v := by
  let u := (realBasis I).repr.symm (toLp 2 v)
  have he : coords u = v := by simp [coords, u]
  rw [← he, realMatrix_form]
  apply hp
  intro hu
  have hu' : u = 0 := by
    exact (WithLp.linearEquiv 2 ℂ (I → ℂ)).injective hu
  simp [coords, hu', hv.symm] at he

def gaussian (A : Matrix I I ℂ) :=
  ∫ u : Fin (coordCount I) → ℝ,
    Real.exp (-(1 / 2 : ℝ) * (u ⬝ᵥ realMatrix A *ᵥ u))

theorem gaussian_formula {A : Matrix I I ℂ} (hs : A.IsHermitian) (hp : PosRe A) :
    0 < gaussian A ∧ Real.log (gaussian A) =
      ((coordCount I : ℝ) / 2) * Real.log (2 * Real.pi) -
        1 / 2 * Real.log (LinearMap.det (A.toLin'.restrictScalars ℝ)) := by
  obtain ⟨hd, _, he, hl⟩ := integral_gaussian_matrix_posDef (realMatrix_symm hs)
    (realMatrix_pos hp)
  refine ⟨?_, ?_⟩
  · rw [gaussian, he]
    positivity
  · rw [realMatrix_det] at hl
    exact hl

end Gaussian

/-! ## Product of the quadratic integrals and the gauge determinants -/

def waveIntegral (n : ℕ) (c : Bool) (p q r : ℕ) (t : ℝ) :=
  gaussian ((vectorFamily n c p q r).map (atAmplitude t))

def waveConstant (n : ℕ) :=
  ((coordCount (Fin 4 × Fin n) : ℝ) / 2) * Real.log (2 * Real.pi)

def GaussianBox (n : ℕ) (t : ℝ) :=
  RegularBox n t ∧ ∀ p ∈ range n, ∀ q ∈ range n, ∀ r ∈ range n, ∀ c : Bool,
    PosRe ((vectorFamily n c p q r).map (atAmplitude t))

theorem gaussian_box (n : ℕ) (hn : 3 ≤ n) : ∀ᶠ t in 𝓝 (0 : ℝ), GaussianBox n t :=
  (regular_box n hn).and ((Filter.eventually_all_finset (range n)).mpr fun p _ ↦
    (Filter.eventually_all_finset (range n)).mpr fun q _ ↦
      (Filter.eventually_all_finset (range n)).mpr fun r _ ↦
        Filter.eventually_all.mpr fun c ↦ positive_vector n hn c p q r)

section Box

variable {n p q r : ℕ} {t : ℝ}

theorem wave_integral (h : GaussianBox n t) (hp : p ∈ range n)
    (hq : q ∈ range n) (hr : r ∈ range n) (c : Bool) :
    0 < waveIntegral n c p q r t ∧ Real.log (waveIntegral n c p q r t) =
      waveConstant n - 1 / 2 * Real.log (realDet (vectorFamily n c p q r) t) :=
  gaussian_formula (hermitian_vector n c p q r t) (h.2 p hp q hq r hr c)

def waveWeight (n p q r : ℕ) (t : ℝ) :=
  waveIntegral n true p q r t * Real.sqrt (waveIntegral n false p q r t) *
    gaugeJacobian n p q r t

theorem waveWeight_log (h : GaussianBox n t) (hp : p ∈ range n)
    (hq : q ∈ range n) (hr : r ∈ range n) :
    0 < waveWeight n p q r t ∧
    Real.log (waveWeight n p q r t) = 3 / 2 * waveConstant n -
      (1 / 2 * Real.log (vectorDet n p q r t) - Real.log (gaugeJacobian n p q r t)) := by
  obtain ⟨hc, e₁⟩ := wave_integral h hp hq hr true
  obtain ⟨hu, e₂⟩ := wave_integral h hp hq hr false
  obtain ⟨hv, hw, hg⟩ := h.1 p hp q hq r hr
  have hs := Real.sqrt_pos.mpr hu
  have hcu := mul_pos hc hs
  refine ⟨mul_pos hcu hg, ?_⟩
  rw [waveWeight, Real.log_mul hcu.ne' hg.ne', Real.log_mul hc.ne' hs.ne',
    Real.log_sqrt hu.le, e₁, e₂, vectorDet, Real.log_mul hv.ne' (Real.sqrt_pos.mpr hw).ne',
    Real.log_sqrt hw.le]
  ring

def gaugeFixedWeight (n : ℕ) (t : ℝ) :=
  boxProduct n (fun p q r ↦ waveWeight n p q r t)

theorem gaugeFixedWeight_pos (h : GaussianBox n t) : 0 < gaugeFixedWeight n t :=
  Finset.prod_pos fun _ hp ↦ Finset.prod_pos fun _ hq ↦ Finset.prod_pos fun _ hr ↦
    (waveWeight_log h hp hq hr).1

theorem gaugeFixedWeight_log (h : GaussianBox n t) :
    Real.log (gaugeFixedWeight n t) = (n : ℝ) ^ 3 * (3 / 2 * waveConstant n) -
      effective n t := by
  rw [gaugeFixedWeight, log_product _ _ fun _ hp _ hq _ hr ↦ (waveWeight_log h hp hq hr).1,
    effective_eq h.1]
  have he : ∑ p ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n,
      Real.log (waveWeight n p q r t) =
      ∑ p ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n, (3 / 2 * waveConstant n -
        (1 / 2 * Real.log (vectorDet n p q r t) - Real.log (gaugeJacobian n p q r t))) :=
    Finset.sum_congr rfl fun _ hp ↦ Finset.sum_congr rfl fun _ hq ↦
      Finset.sum_congr rfl fun _ hr ↦ (waveWeight_log h hp hq hr).2
  rw [he]
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  ring

end Box

/-! ## Counting real neutral waves once

Pair each odd momentum with its negative. On an even side the first
transverse momentum has no fixed point under this pairing. Each member
of a complementary half of the box is therefore integrated over a single
complex copy of the neutral field.
-/

theorem frequency_reflect {n p : ℕ} (hp : p < n) :
    frequency n (n - 1 - p) = conj (frequency n p) := by
  have L := complexPhases_law n (show 0 < n by omega)
  apply mul_left_cancel₀ (L.e_ne_zero (2 * p + 1))
  change _ * (complexPhases n).e _ =
    _ * (complexPhases n).cj ((complexPhases n).e (2 * p + 1))
  rw [L.e_cj, ← L.e_add, show 2 * p + 1 + (2 * (n - 1 - p) + 1) = 2 * 1 * n by omega,
    L.e_two_mul_N]

section Mirrored

variable {n x : ℕ} {t : ℝ}

def Mirror (n x : ℕ) (t : ℝ) (u v : Row 4) :=
  ∀ i, atAmplitude t (readEntry n x u i) = conj (atAmplitude t (readEntry n x v i))

theorem sign_real (n x : ℕ) (t : ℝ) (s : Shift) :
    conj (atAmplitude t (rowSign n x s)) = atAmplitude t (rowSign n x s) := by
  cases s with
  | here => simp [rowSign]
  | fwd => by_cases h : x + 1 = n <;> simp [rowSign, h]
  | back => by_cases h : x = 0 <;> simp [rowSign, h]

theorem Mirror.empty : Mirror n x t [] [] := by
  intro i
  simp only [readEntry_nil, map_zero]

theorem Mirror.cons {u v : Row 4} {a b : Curve} {k : Fin 4} {s : Shift}
    (h : atAmplitude t a = conj (atAmplitude t b)) (hr : Mirror n x t u v) :
    Mirror n x t ((k, s, a) :: u) ((k, s, b) :: v) := by
  intro i
  rw [readEntry_cons, readEntry_cons, map_add, map_add, map_add, hr]
  dsimp only
  split <;> simp only [map_zero, map_mul, sign_real, h]

def Paired (n x : ℕ) (t : ℝ) (u v : List (Piece 4)) :=
  ∀ i j, atAmplitude t (entries n x u i j) = conj (atAmplitude t (entries n x v i j))

theorem Paired.empty : Paired n x t [] [] := by
  intro i j
  simp [entries]

theorem Paired.cons {u v : Row 4} {a : Curve} {s w : List (Piece 4)}
    (ha : conj (atAmplitude t a) = atAmplitude t a) (hu : Mirror n x t u v)
    (hs : Paired n x t s w) :
    Paired n x t ((a, u, u) :: s) ((a, v, v) :: w) := by
  intro i j
  have he (p : Piece 4) (l : List (Piece 4)) :
      entries n x (p :: l) i j = summand n x p i j + entries n x l i j := rfl
  rw [he, he, map_add, map_add, map_add, hs]
  simp only [summand, map_mul, at_reflect, ha, hu i, hu j]

theorem Paired.square_cons {u v : Row 4} {s w : List (Piece 4)} (hu : Mirror n x t u v)
    (hs : Paired n x t s w) :
    Paired n x t (square u :: s) (square v :: w) :=
  Paired.cons (by simp) hu hs

theorem at_zero_angle (e : ℂ) (c : Bool) :
    atAmplitude t (transport e 0 c) = e := by
  simpa using at_transport e 0 t c

theorem paired_neutral (n x : ℕ) (t : ℝ) (e f g : ℂ) (a b : ℝ) :
    Paired n x t (vectorPieces n false (conj e) (conj f) (conj g) a b)
      (vectorPieces n false e f g a b) := by
  have hc (z : ℂ) : (complexPhases n).cj z = conj z := rfl
  have hr : conj (atAmplitude t (cosine ((b : ℂ) - a))) =
      atAmplitude t (cosine ((b : ℂ) - a)) := by
    rw [← Complex.ofReal_sub, at_cosine, Complex.conj_ofReal]
  unfold vectorPieces
  dsimp only [Bool.false_eq_true, ite_false, List.cons_append, List.nil_append]
  apply Paired.cons hr
  all_goals repeat' apply Paired.square_cons
  all_goals first | exact Paired.empty | repeat' apply Mirror.cons
  all_goals first | exact Mirror.empty | simp [at_zero_angle, at_scalar, hc]

end Mirrored

theorem neutral_reflect {n p q r : ℕ} (hp : p < n) (hq : q < n) (hr : r < n) (t : ℝ) :
    (vectorFamily n false (n - 1 - p) (n - 1 - q) (n - 1 - r)).map (atAmplitude t) =
      ((vectorFamily n false p q r).map (atAmplitude t)).map (starRingEnd ℂ) := by
  ext i j : 1
  have he (F : ℕ → List (Piece 4)) :
      form n F i j = ((List.range n).map fun k ↦ entries n k (F k) i j).sum := rfl
  have hw (k : ℕ) : cos2 (complexPhases n) k = ((2 * mode n k : ℝ) : ℂ) := by
    rw [mode_link]; push_cast; rfl
  simp only [Matrix.map_apply, vectorFamily, he, map_list_sum, List.map_map,
    Function.comp_def, frequency_reflect hp, frequency_reflect hq, frequency_reflect hr, hw]
  exact congrArg List.sum (List.map_congr_left fun k _ ↦ paired_neutral n k t _ _ _ _ _ i j)

theorem neutral_reflect_det {n p q r : ℕ} (hp : p < n) (hq : q < n) (hr : r < n) (t : ℝ) :
    realDet (vectorFamily n false (n - 1 - p) (n - 1 - q) (n - 1 - r)) t =
      realDet (vectorFamily n false p q r) t := by
  rw [realDet, realDet, real_determinant, real_determinant, neutral_reflect hp hq hr]
  have he (A : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℂ) :
      (A.map (starRingEnd ℂ)).det = conj A.det := (RingHom.map_det _ _).symm
  rw [he, Complex.norm_conj]

def neutralLog (n : ℕ) (t : ℝ) (p q r : ℕ) := Real.log (waveIntegral n false p q r t)

theorem neutral_reflect_log {n p q r : ℕ} {t : ℝ} (h : GaussianBox n t)
    (hp : p < n) (hq : q < n) (hr : r < n) :
    neutralLog n t (n - 1 - p) (n - 1 - q) (n - 1 - r) = neutralLog n t p q r := by
  have he (i j k : ℕ) (hi : i < n) (hj : j < n) (hk : k < n) :=
    (wave_integral h (mem_range.mpr hi) (mem_range.mpr hj) (mem_range.mpr hk) false).2
  rw [neutralLog, neutralLog, he _ _ _ (by omega) (by omega) (by omega),
    he _ _ _ hp hq hr, neutral_reflect_det hp hq hr]

theorem neutral_pair_count {M : ℕ} {t : ℝ} (h : GaussianBox (2 * M) t) :
    (∑ p ∈ range (2 * M), ∑ q ∈ range (2 * M), ∑ r ∈ range (2 * M),
      neutralLog (2 * M) t p q r) =
      2 * ∑ p ∈ range M, ∑ q ∈ range (2 * M), ∑ r ∈ range (2 * M),
        neutralLog (2 * M) t p q r := by
  apply sum_range_two_mul_reflect
  intro p hp
  let g := neutralLog (2 * M) t
  rw [← Finset.sum_range_reflect (fun q ↦ ∑ r ∈ range (2 * M),
    g (2 * M - 1 - p) q r) (2 * M)]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [← Finset.sum_range_reflect (g (2 * M - 1 - p) (2 * M - 1 - q)) (2 * M)]
  exact Finset.sum_congr rfl fun _ hr ↦ neutral_reflect_log h hp (mem_range.mp hq)
    (mem_range.mp hr)

/-- The square roots in the full product give one actual Gaussian
integral per pair. The charged and gauge factors use the whole box. -/
theorem gaugeFixedWeight_count {M : ℕ} {t : ℝ} (h : GaussianBox (2 * M) t) :
    gaugeFixedWeight (2 * M) t =
      (∏ p ∈ range (2 * M), ∏ q ∈ range (2 * M), ∏ r ∈ range (2 * M),
        (waveIntegral (2 * M) true p q r t * gaugeJacobian (2 * M) p q r t)) *
      (∏ p ∈ range M, ∏ q ∈ range (2 * M), ∏ r ∈ range (2 * M),
        waveIntegral (2 * M) false p q r t) := by
  let n := 2 * M
  let f (p q r : ℕ) := waveIntegral n false p q r t
  have hf (p : ℕ) (hp : p ∈ range n) (q : ℕ) (hq : q ∈ range n)
      (r : ℕ) (hr : r ∈ range n) : 0 < f p q r := (wave_integral h hp hq hr false).1
  have hg (i : ℕ) (hi : i ≤ n) :
      0 < ∏ p ∈ range i, ∏ q ∈ range n, ∏ r ∈ range n, f p q r :=
    Finset.prod_pos fun p hp ↦ Finset.prod_pos fun q hq ↦
      Finset.prod_pos (hf p (mem_range.mpr ((mem_range.mp hp).trans_le hi)) q hq)
  have hm : M ≤ n := by unfold n; omega
  have h₁ := hg M hm
  have h₂ : 0 < boxProduct n (fun p q r ↦ Real.sqrt (f p q r)) :=
    Finset.prod_pos fun p hp ↦ Finset.prod_pos fun q hq ↦ Finset.prod_pos fun r hr ↦
      Real.sqrt_pos.mpr (hf p hp q hq r hr)
  have he : boxProduct n (fun p q r ↦ Real.sqrt (f p q r)) =
      ∏ p ∈ range M, ∏ q ∈ range n, ∏ r ∈ range n, f p q r := by
    apply Real.log_injOn_pos h₂ h₁
    rw [log_product _ _ (fun p hp q hq r hr ↦ Real.sqrt_pos.mpr (hf p hp q hq r hr)),
      Real.log_prod (fun p hp ↦
        (Finset.prod_pos fun q hq ↦ Finset.prod_pos (hf p (Finset.range_mono hm hp) q hq)).ne')]
    have h₃ : ∑ p ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n,
        Real.log (Real.sqrt (f p q r)) =
        (∑ p ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n, neutralLog n t p q r) / 2 := by
      simp only [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ hp ↦ Finset.sum_congr rfl fun _ hq ↦
        Finset.sum_congr rfl fun _ hr ↦ Real.log_sqrt (hf _ hp _ hq _ hr).le
    rw [h₃, neutral_pair_count h, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.range_mono hm hp
    rw [Real.log_prod (fun q hq ↦ (Finset.prod_pos (hf p hp' q hq)).ne')]
    exact Finset.sum_congr rfl fun q hq ↦
      (Real.log_prod (fun r hr ↦ (hf p hp' q hq r hr).ne')).symm
  change _ = _ * ∏ p ∈ range M, ∏ q ∈ range n, ∏ r ∈ range n, f p q r
  rw [← he]
  simp only [gaugeFixedWeight, boxProduct, waveWeight, f, n, Finset.prod_mul_distrib]
  ring

/-! ## The chart factors in the curvature reading -/

open Aperanton.SimpleLieMatrixReduction4D (frobNorm frobNorm_zero)

def density {I : Type*} [Fintype I] (X : I → Tangent) :=
  chartConstant ^ Fintype.card I * ∏ i, haarExpJacobian (X i)

theorem density_zero (I : Type*) [Fintype I] :
    density (0 : I → Tangent) = chartConstant ^ Fintype.card I := by
  simp [density]

def chartEnergy {I : Type*} [Fintype I] (n : ℕ) (t : ℝ) (X : I → Tangent) :=
  1 / 2 * Real.log ((∏ i, haarExpJacobian (X i)) ^ 2 * vectorProduct n t) -
    Real.log (density X) - Real.log (gaugeProduct n t)

theorem chartEnergy_eq {I : Type*} [Fintype I] {n : ℕ} {t : ℝ} (h : RegularBox n t)
    (X : I → Tangent) (hx : ∀ i, frobNorm (X i).1 ≤ 1 / 10) :
    chartEnergy n t X = effective n t - Real.log (chartConstant ^ Fintype.card I) := by
  have hj (i : I) : 0 < haarExpJacobian (X i) := haarExpJacobian_pos (hx i)
  have hb := chartPullback_log_det_cancels_jacobian (fun i ↦ haarExpJacobian (X i)) hj
    (vectorProduct_pos h)
  rw [chartEnergy, density, Real.log_mul (pow_pos chartConstant_pos _).ne'
    (Finset.prod_pos (fun i _ ↦ hj i)).ne', effective]
  linarith

/-- Two independent systems of exponential coordinates on the same links
give exactly the same difference. -/
theorem chart_difference {I : Type*} [Fintype I] {n : ℕ} {t : ℝ}
    (ht : RegularBox n t) (h₀ : RegularBox n 0)
    (X Y : I → Tangent) (hx : ∀ i, frobNorm (X i).1 ≤ 1 / 10)
    (hy : ∀ i, frobNorm (Y i).1 ≤ 1 / 10) :
    chartEnergy n t X - chartEnergy n 0 Y = exactLogs n t := by
  rw [chartEnergy_eq ht X hx, chartEnergy_eq h₀ Y hy, vacuum_subtraction ht h₀]
  ring

/-- Product of fixed-gauge Gaussian integrals in coordinates based at the
given link field. The density here is its value at the expansion point. -/
def gaussianWeight (n : ℕ) [NeZero n] (t : ℝ) :=
  density (0 : Link4D (fun _ ↦ n) → Tangent) * gaugeFixedWeight n t

theorem gaussianWeight_pos {n : ℕ} [NeZero n] {t : ℝ} (h : GaussianBox n t) :
    0 < gaussianWeight n t := by
  rw [gaussianWeight, density_zero]
  exact mul_pos (pow_pos chartConstant_pos _) (gaugeFixedWeight_pos h)

theorem gaussianWeight_vacuum {n : ℕ} [NeZero n] {t : ℝ}
    (h : GaussianBox n t) (h₀ : GaussianBox n 0) :
    -Real.log (gaussianWeight n t / gaussianWeight n 0) = exactLogs n t := by
  have hd := (pow_pos chartConstant_pos (Fintype.card (Link4D (fun _ ↦ n)))).ne'
  rw [gaussianWeight, gaussianWeight, density_zero, mul_div_mul_left _ _ hd,
    Real.log_div (gaugeFixedWeight_pos h).ne' (gaugeFixedWeight_pos h₀).ne',
    gaugeFixedWeight_log h, gaugeFixedWeight_log h₀, vacuum_subtraction h.1 h₀.1]
  ring

/-! ## Matching the curvatures of the weights -/

def quadraticWeight (n : ℕ) [NeZero n] (y t : ℝ) :=
  wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq y (background (fun _ ↦ n) t) * gaussianWeight n t

def curvatureEnergy (n : ℕ) [NeZero n] (y t : ℝ) :=
  (unitCurvature n)⁻¹ *
    (-Real.log (quadraticWeight n y t / quadraticWeight n y 0))

theorem quadraticWeight_pos {n : ℕ} [NeZero n] {t : ℝ} (h : GaussianBox n t) (y : ℝ) :
    0 < quadraticWeight n y t := mul_pos (Real.exp_pos _) (gaussianWeight_pos h)

theorem curvatureEnergy_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) (y : ℝ) :
    curvatureEnergy n y =ᶠ[𝓝 0] oneLoopEnergy n y := by
  have h₀ := (gaussian_box n hn).self_of_nhds
  have hw (t : ℝ) :
      0 < wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq y (background (fun _ ↦ n) t) :=
    Real.exp_pos _
  filter_upwards [gaussian_box n hn] with t ht
  rw [curvatureEnergy, Real.log_div (quadraticWeight_pos ht y).ne'
    (quadraticWeight_pos h₀ y).ne', quadraticWeight, quadraticWeight,
    Real.log_mul (hw t).ne' (gaussianWeight_pos ht).ne',
    Real.log_mul (hw 0).ne' (gaussianWeight_pos h₀).ne', oneLoopEnergy, excess,
    ← gaussianWeight_vacuum ht h₀,
    Real.log_div (gaussianWeight_pos ht).ne' (gaussianWeight_pos h₀).ne']
  ring

theorem measured_curvature (M : ℕ) [NeZero (2 * M)] (hM : 2 ≤ M) (y : ℝ) :
    let f := curvatureEnergy (2 * M) y
    f 0 = 0 ∧ deriv f 0 = 0 ∧ deriv (deriv f) 0 = 2 * matched (2 * M) y := by
  have he := curvatureEnergy_eq (show 3 ≤ 2 * M by omega) y
  have h := (oneLoopEnergy_expansion M hM y).derivatives
  exact ⟨he.eq_of_nhds.trans h.1, he.deriv_eq.trans h.2.1,
    he.deriv.deriv_eq.trans h.2.2⟩

def reading (M : ℕ) [NeZero (2 * M)] (y : ℝ) :=
  deriv (deriv (curvatureEnergy (2 * M) y)) 0 / 2

theorem reading_eq (M : ℕ) [NeZero (2 * M)] (hM : 2 ≤ M) (y : ℝ) :
    reading M y = matched (2 * M) y := by
  rw [reading, (measured_curvature M hM y).2.2]
  ring

def fineCoupling (M : ℕ) (y : ℝ) :=
  y + (oneLoopBackgroundShift (2 * M) - oneLoopBackgroundShift (4 * M)) / 2

theorem match_fine (M : ℕ) [NeZero M] (hM : 2 ≤ M) (y z : ℝ) :
    reading (2 * M) z = reading M y ↔ z = fineCoupling M y := by
  rw [reading_eq _ (by omega), reading_eq _ hM, show 2 * (2 * M) = 4 * M by ring,
    matched_eq (by omega), matched_eq (by omega), fineCoupling]
  constructor <;> intro h <;> linarith

theorem match_coarse (M : ℕ) [NeZero M] (hM : 2 ≤ M) {a : ℝ} (ha : 0 < a) (y z : ℝ) :
    reading M z = reading (2 * M) y ↔ z = coarseCoupling M a y := by
  rw [reading_eq _ hM, reading_eq _ (by omega), ← blocked_eq (2 * M) (by omega) ha y,
    ← coarse_matches M hM, matched_eq (by omega), matched_eq (by omega)]
  exact add_left_inj _

theorem one_loop_inverse (M : ℕ) [NeZero M] (hM : 2 ≤ M) {a : ℝ} (ha : 0 < a) :
    Function.LeftInverse (coarseCoupling M a) (fineCoupling M) ∧
    Function.RightInverse (coarseCoupling M a) (fineCoupling M) := by
  constructor
  · intro y
    exact ((match_coarse M hM ha _ _).mp ((match_fine M hM y _).mpr rfl).symm).symm
  · intro y
    exact ((match_fine M hM _ _).mp ((match_coarse M hM ha y _).mpr rfl).symm).symm

theorem curvature_matching (M : ℕ) [NeZero M] (hM : 2 ≤ M) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (∃! z, reading M z = reading (2 * M) y) ∧
    (∃! z, reading (2 * M) z = reading M y) ∧
    |coarseCoupling M a y - y + su2OneLoopStep| ≤ 608522355 / (2 * Real.sqrt M) ∧
    |fineCoupling M y - y - su2OneLoopStep| ≤ 608522355 / (2 * Real.sqrt M) := by
  refine ⟨⟨_, (match_coarse M hM ha y _).mpr rfl, fun z ↦ (match_coarse M hM ha y z).mp⟩,
    ⟨_, (match_fine M hM y _).mpr rfl, fun z ↦ (match_fine M hM y z).mp⟩,
    downward_one_loop M hM ha y, ?_⟩
  apply upward_one_loop M hM ha
  rw [blocked_eq _ (by omega) ha, ← reading_eq _ (by omega), ← reading_eq _ hM]
  exact (match_fine M hM _ _).mpr rfl

/-- The log ratio of the actual quadratic integrals splits into the
integrated and retained terms of the centred step at every sharpness. -/
theorem measured_split (M : ℕ) [NeZero M] (hM : 2 ≤ M) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    reading M y =
      (unitCurvature (2 * M) * y + (antiFluctuation M a).re + (retained M a).re) /
        unitCurvature (2 * M) :=
  (reading_eq M hM y).trans (blocked_eq M hM ha y).symm

/-- Change just the integrated part to the momenta of either periodic box.
This price in coupling units is summable even over all integer sides. -/
theorem fluctuationChange_summable {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁)
    (a : ℕ → ℝ) (ha : ∀ᶠ M in atTop, a₀ ≤ a M ∧ a M ≤ a₁)
    (T : ℕ → ℕ) (hT : ∀ᶠ M in atTop, M ≤ T M ∧ T M ∣ 2 * M) (U : ℕ → Frame) :
    Summable (fun M ↦ |fluctuationChange M (T M) (a M) (U M)|) := by
  obtain ⟨C, ρ, _, hρ, ht, h⟩ := fluctuationChange_bound ha₀ ha₁
  have hr : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ]
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 2 hr).mul_left C
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [h, ha, hT] with M hM he hT'
  rw [Real.norm_of_nonneg (abs_nonneg _), ← mul_assoc]
  exact hM (a M) he.1 he.2 (T M) hT'.1 hT'.2 (U M)

/-! ## The error summed over all doublings -/

theorem fine_error (M : ℕ) (hM : 2 ≤ M) (y : ℝ) :
    |fineCoupling M y - y - su2OneLoopStep| ≤ 608522355 / (2 * Real.sqrt M) := by
  apply matched_gain M hM
  rw [matched_eq (by omega), matched_eq (by omega), fineCoupling]
  ring

theorem inverse_error (M : ℕ) (hM : 2 ≤ M) {a : ℝ} (ha : 0 < a) (y z : ℝ) :
    coarseCoupling M a y - y + su2OneLoopStep =
      -(fineCoupling M z - z - su2OneLoopStep) := by
  have he := coarse_matches M hM a y
  rw [blocked_eq _ (by omega) ha, show 2 * (2 * M) = 4 * M by ring,
    matched_eq (by omega), matched_eq (by omega)] at he
  rw [fineCoupling]
  linarith

theorem dyadic_error (M : ℕ) (hM : 1 ≤ M) (j : ℕ) (y : ℝ) :
    |fineCoupling (2 ^ (j + 1) * M) y - y - su2OneLoopStep| ≤
      608522355 / 2 * (3 / 4 : ℝ) ^ j := by
  have h := abs_oneLoopChargedPart_dyadic_base_le M hM j
  have hl (k : ℕ) (hk : 2 ≤ k) :
      oneLoopBackgroundShift (2 ^ k * M) = oneLoopChargedPart (2 ^ k * M) - 1 / 4 := by
    have he := oneLoopLine_dyadic 0 M hM k hk
    unfold oneLoopLine at he
    linarith
  rw [fineCoupling, show 2 * (2 ^ (j + 1) * M) = 2 ^ (j + 2) * M by ring,
    show 4 * (2 ^ (j + 1) * M) = 2 ^ (j + 3) * M by ring,
    hl (j + 2) (by omega), hl (j + 3) (by omega), Klitys.su2OneLoopStep_eq]
  rw [show 11 * Real.log 2 / (6 * Real.pi ^ 2) =
    1 / 2 * (11 / (3 * Real.pi ^ 2) * Real.log 2) by field_simp; norm_num]
  rw [abs_le] at h ⊢
  constructor <;> linarith

/-- The bound is independent of the couplings at which the two sides
are evaluated and of the positive sharpness at every step. -/
theorem matching_errors_summable (M : ℕ) (hM : 1 ≤ M)
    (a y z : ℕ → ℝ) (ha : ∀ j, 0 < a j) :
    Summable (fun j ↦ |fineCoupling (2 ^ (j + 1) * M) (y j) - y j - su2OneLoopStep|) ∧
    Summable (fun j ↦
      |coarseCoupling (2 ^ (j + 1) * M) (a j) (z j) - z j + su2OneLoopStep|) := by
  have he (j : ℕ) : 2 ≤ 2 ^ (j + 1) * M := by
    have h : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using Nat.mul_le_mul h hM
  have hs : Summable fun j : ℕ ↦ 608522355 / 2 * (3 / 4 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hf := Summable.of_nonneg_of_le (fun j ↦ abs_nonneg _)
    (fun j ↦ dyadic_error M hM j (y j)) hs
  exact ⟨hf, hf.congr fun j ↦ by rw [inverse_error _ (he j) (ha j) _ (y j), abs_neg]⟩

end
end Aperanton.OneLoopCurvatureMatchingOfTheCentredWilsonStep4D
