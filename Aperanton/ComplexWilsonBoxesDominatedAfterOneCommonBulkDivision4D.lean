/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheRightHalfPlaneForEveryDecimatedWilsonWeightOfSU24D

/-!
# A complex comparison for the full Wilson integral after one common division

For a real x with x² ≤ Re(z²), compare the trace integral M along
the two rays sz and sx. The Wronskian with the radial weight s³
makes |M(sz)/M(sx)| nondecreasing in s. It follows that the normalized
star at complex coupling z is dominated in norm by the normalized star
at real coupling x. The reference star has all six staples aligned.

Integrate over the kept links to obtain the comparison on the full
Wilson partition function. The normalization agrees for two copies
of the half box and one copy of the full box.
-/

namespace Aperanton.ComplexWilsonBoxesDominatedAfterOneCommonBulkDivision4D

open MeasureTheory Filter Set Topology
open scoped ComplexConjugate
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.ComplexCouplingStripTwoConstants4D
open Aperanton.TheRightHalfPlaneForEveryDecimatedWilsonWeightOfSU24D
open Aperanton.LinkForceSchwingerDyson4D

set_option autoImplicit false
noncomputable section

local notation "haarMoment" =>
  Aperanton.TheRightHalfPlaneForEveryDecimatedWilsonWeightOfSU24D.moment
local notation "G" => SU2Group
local notation "μH" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

def field (z s : ℂ) := ray 0 z s

def velocity (z s : ℂ) := haarMoment 1 (s * z) * z

theorem field_deriv (z s : ℂ) : HasDerivAt (field z) (velocity z s) s := ray_deriv 0 z s

theorem velocity_deriv (z s : ℂ) :
    HasDerivAt (velocity z) (haarMoment 2 (s * z) * z * z) s :=
  (ray_deriv 1 z s).mul_const _

theorem equation (z s : ℂ) :
    s * (haarMoment 2 (s * z) * z * z) + 3 * velocity z s = 4 * z ^ 2 * s * field z s := by
  unfold velocity field ray
  linear_combination z * radial (s * z)

theorem field_real (x s : ℝ) :
    field x s = ((∫ g, Real.exp (s * x * χ g) ∂μH : ℝ) : ℂ) := by
  unfold field ray
  rw [← Complex.ofReal_mul, moment_real]
  simp

theorem field_pos (x s : ℝ) : 0 < (field x s).re := by
  rw [field_real, Complex.ofReal_re]
  exact integral_exp_pos (integrable_haar
    (Real.continuous_exp.comp (continuous_const.mul continuous_chi)))

theorem field_ne (x s : ℝ) : field x s ≠ 0 := by
  have h := field_pos x s
  intro he
  simp [he] at h

def wr (z : ℂ) (x : ℝ) (s : ℂ) :=
  s ^ 3 * (velocity z s * field x s - field z s * velocity x s)

theorem wr_deriv (z : ℂ) (x : ℝ) (s : ℂ) :
    HasDerivAt (wr z x) (4 * s ^ 3 * (z ^ 2 - (x : ℂ) ^ 2) * field z s * field x s) s := by
  have hd := (hasDerivAt_pow 3 s).mul (((velocity_deriv z s).mul (field_deriv x s)).sub
    ((field_deriv z s).mul (velocity_deriv x s)))
  refine hd.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  push_cast
  linear_combination s ^ 2 * field x s * equation z s - s ^ 2 * field z s * equation x s

def quotient (z : ℂ) (x : ℝ) (s : ℂ) := field z s / field x s

def speed (z : ℂ) (x : ℝ) (s : ℂ) :=
  (velocity z s * field x s - field z s * velocity x s) / field x s ^ 2

theorem quotient_deriv (z : ℂ) (x s : ℝ) :
    HasDerivAt (quotient z x) (speed z x s) (s : ℂ) :=
  (field_deriv z s).div (field_deriv x s) (field_ne x s)

theorem wr_speed (z : ℂ) (x s : ℝ) :
    wr z x s = (s : ℂ) ^ 3 * field x s ^ 2 * speed z x s := by
  unfold wr speed
  rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (field_ne x s))]

def current (z : ℂ) (x s : ℝ) :=
  (conj (quotient z x s) * wr z x s).re

theorem current_deriv (z : ℂ) (x s : ℝ) :
    HasDerivAt (current z x)
      (s ^ 3 * (field x s).re ^ 2 * Complex.normSq (speed z x s) +
        4 * s ^ 3 * ((z ^ 2).re - x ^ 2) * Complex.normSq (field z s)) s := by
  have hd := (quotient_deriv z x s).comp_ofReal.star.mul
    (wr_deriv z x s).comp_ofReal
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd
  refine hh.congr_deriv ?_
  change (conj (speed z x s) * wr z x s + conj (quotient z x s) *
    (4 * (s : ℂ) ^ 3 * (z ^ 2 - (x : ℂ) ^ 2) * field z s * field x s)).re = _
  have hr : conj (field x s) = field x s := by rw [field_real, Complex.conj_ofReal]
  have he : conj (quotient z x s) * field x s = conj (field z s) := by
    rw [quotient, map_div₀, hr, div_mul_cancel₀ _ (field_ne x s)]
  rw [wr_speed, show conj (speed z x s) * ((s : ℂ) ^ 3 * field x s ^ 2 * speed z x s) =
    (s : ℂ) ^ 3 * field x s ^ 2 * (speed z x s * conj (speed z x s)) by ring,
    show conj (quotient z x s) *
      (4 * (s : ℂ) ^ 3 * (z ^ 2 - (x : ℂ) ^ 2) * field z s * field x s) =
      4 * (s : ℂ) ^ 3 * (z ^ 2 - (x : ℂ) ^ 2) *
        (field z s * (conj (quotient z x s) * field x s)) by ring,
    he, Complex.mul_conj, Complex.mul_conj, field_real]
  simp [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.mul_re]

theorem current_nonneg {z : ℂ} {x s : ℝ} (hz : x ^ 2 ≤ (z ^ 2).re) (hs : 0 ≤ s) :
    0 ≤ current z x s := by
  have hmono : MonotoneOn (current z x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t _ ↦ (current_deriv z x t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (current_deriv z x t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Ici] at ht
    have ht' : 0 < t := ht
    rw [(current_deriv z x t).deriv]
    have hp := sub_nonneg.mpr hz
    exact add_nonneg (mul_nonneg (by positivity) (Complex.normSq_nonneg _))
      (mul_nonneg (by positivity) (Complex.normSq_nonneg _))
  have h := hmono self_mem_Ici hs hs
  simpa [show current z x 0 = 0 by simp [current, wr]] using h

def size (z : ℂ) (x s : ℝ) := Complex.normSq (quotient z x s)

theorem size_deriv (z : ℂ) (x s : ℝ) :
    HasDerivAt (size z x) (2 * (conj (quotient z x s) * speed z x s).re) s := by
  have h := (quotient_deriv z x s).comp_ofReal
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (h.mul h.star)
  have he : size z x = fun t : ℝ ↦ (quotient z x t * conj (quotient z x t)).re := by
    ext t
    simp [size, Complex.normSq_apply]
  rw [he]
  refine hh.congr_deriv ?_
  change (speed z x s * conj (quotient z x s) +
    quotient z x s * conj (speed z x s)).re = _
  simp [Complex.mul_re]
  ring

theorem size_mono {z : ℂ} {x : ℝ} (hz : x ^ 2 ≤ (z ^ 2).re) :
    MonotoneOn (size z x) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · exact fun t _ ↦ (size_deriv z x t).continuousAt.continuousWithinAt
  · exact fun t _ ↦ (size_deriv z x t).differentiableAt.differentiableWithinAt
  intro t ht
  rw [interior_Ici] at ht
  have ht' : 0 < t := ht
  rw [(size_deriv z x t).deriv]
  have h := current_nonneg hz ht'.le
  have he : current z x t = t ^ 3 * (field x t).re ^ 2 *
      (conj (quotient z x t) * speed z x t).re := by
    rw [current, wr_speed, ← mul_assoc, mul_comm (conj _), mul_assoc, field_real]
    simp [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.mul_re]
  rw [he] at h
  have hp := field_pos x t
  exact mul_nonneg (by norm_num) (nonneg_of_mul_nonneg_right h (by positivity))

theorem magnitude {z : ℂ} {x r R : ℝ} (hz : x ^ 2 ≤ (z ^ 2).re) (hr : 0 ≤ r)
    (hR : r ≤ R) :
    ‖field z r‖ * ‖field x R‖ ≤ ‖field x r‖ * ‖field z R‖ := by
  have h := size_mono hz hr (hr.trans hR) hR
  unfold size at h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  have hn := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  rw [quotient, quotient, norm_div, norm_div, div_le_div_iff₀
    (norm_pos_iff.mpr (field_ne x r)) (norm_pos_iff.mpr (field_ne x R)), mul_comm _ ‖field x r‖]
    at hn
  exact hn

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "Y" => (KeptLink N → G)
local notation "σ" => Measure.pi (fun _ : KeptLink N ↦ μH)
local notation "linkWeight" => Aperanton.TheRightHalfPlaneForEveryDecimatedWilsonWeightOfSU24D.star

theorem star_comparison (hN : ∀ i, 2 ≤ N i) (a : CoverLink N) (U : Y)
    {z : ℂ} {x : ℝ} (hz : x ^ 2 ≤ (z ^ 2).re) :
    ‖linkWeight a U z‖ * ‖field x 6‖ ≤ ‖linkWeight a U x‖ * ‖field z 6‖ := by
  obtain ⟨r,hr,hR,he⟩ := star_radius hN a U
  rw [he, he, mul_comm z, mul_comm (x : ℂ)]
  exact magnitude hz hr hR

theorem cover_count (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) :
    Fintype.card (CoverLink N) = ∏ i, N i := by
  have hc := plaqSum_eq_sum_cover hN hE (fun _ : G ↦ (1 : ℝ)) (fun _ ↦ 1)
  have hp (a : Link4D N) :
      (Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p)).card = 6 := by
    have h : Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p) =
        LatticeStressSliceAndWard4D.linkStaplePlaquettes N a := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mem_linkStaplePlaquettes_iff]
    rw [h, LatticeStressSliceAndWard4D.card_linkStaplePlaquettes hN a]
  have hh := Finset.sum_subtype (F := inferInstanceAs (Fintype (CoverLink N)))
    (Finset.univ.filter (fun a : Link4D N ↦ IsCover a))
    (fun a ↦ by simp : ∀ a : Link4D N, a ∈ Finset.univ.filter
      (fun e : Link4D N ↦ IsCover e) ↔ IsCover a)
    (fun a ↦ ∑ _p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p), (1 : ℝ))
  rw [hh] at hc
  simp only [Klitys.plaqSum, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    card_plaquette4D, hp, Nat.cast_mul, Nat.cast_ofNat] at hc
  exact_mod_cast (show (Fintype.card (CoverLink N) : ℝ) = ↑(∏ i, N i) by linarith)

theorem cover_comparison (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (U : Y)
    {z : ℂ} {x : ℝ} (hz : x ^ 2 ≤ (z ^ 2).re) :
    ‖decimated U z‖ * ‖field x 6‖ ^ (∏ i, N i) ≤
      decimatedWeight χ x U * ‖field z 6‖ ^ (∏ i, N i) := by
  have h := Finset.prod_le_prod₀
    (s := (Finset.univ : Finset (CoverLink N)))
    (fun a _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun a _ ↦ star_comparison hN a U hz)
  have hp : 0 ≤ decimatedWeight χ x U := by
    apply integral_nonneg
    intro V
    exact (wilsonBoltzmann4D_pos (N := N) χ x (merge V U)).le
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    cover_count hN hE, ← norm_prod, ← decimated_eq hN hE U, decimated_real,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp] using h

theorem wilson_comparison (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i))
    {z : ℂ} {x : ℝ} (hz : x ^ 2 ≤ (z ^ 2).re) :
    ‖wilsonPartition4DComplex G χ z N‖ * ‖field x 6‖ ^ (∏ i, N i) ≤
      wilsonPartition4D G χ x N * ‖field z 6‖ ^ (∏ i, N i) := by
  have hi : Integrable (decimatedWeight χ x : Y → ℝ) σ :=
    (continuous_decimatedWeight continuous_chi x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := norm_integral_le_of_norm_le
    (f := fun U : Y ↦ decimated U z * field x 6 ^ (∏ i, N i))
    (hi.mul_const (‖field z 6‖ ^ (∏ i, N i))) (by
      refine Eventually.of_forall fun U ↦ ?_
      rw [norm_mul, norm_pow]
      exact cover_comparison hN hE U hz)
  rw [integral_mul_const, integral_mul_const, norm_mul, norm_pow] at h
  rw [partition, wilsonPartition4D_eq_integral_decimated continuous_chi]
  exact h

def normalized (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (z : ℂ) :=
  wilsonPartition4DComplex G χ z N / field z 6 ^ (∏ i, N i)

theorem base_ne {z : ℂ} (hp : 0 < z.re) : field z 6 ≠ 0 := by
  apply moment_ne_zero
  simpa using (mul_pos (by norm_num : (0 : ℝ) < 6) hp)

theorem normalized_comparison (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i))
    {z : ℂ} {x : ℝ} (hp : 0 < z.re) (hz : x ^ 2 ≤ (z ^ 2).re) :
    ‖normalized N z‖ ≤ ‖normalized N x‖ := by
  have h6 : field x 6 ≠ 0 := by simpa using field_ne x 6
  rw [normalized, normalized, norm_div, norm_div, norm_pow, norm_pow,
    div_le_div_iff₀ (pow_pos (norm_pos_iff.mpr (base_ne hp)) _)
      (pow_pos (norm_pos_iff.mpr h6) _), wilsonPartition4DComplex_ofReal,
    Complex.norm_real, Real.norm_eq_abs]
  exact (wilson_comparison hN hE hz).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

theorem bulk_identity (L : ℕ) :
    ∏ i, boxFull4D L i = (∏ i, boxHalf4D L i) * 2 := by
  simp [Fin.prod_univ_four, boxHalf4D, boxFull4D]
  ring

/-- One common factor cancels identically in the two periodic boxes. -/
theorem ratio (L : ℕ) [NeZero L] {z : ℂ} (hp : 0 < z.re) :
    normalized (boxFull4D L) z / normalized (boxHalf4D L) z ^ 2 =
    wilsonPartition4DComplex G χ z (boxFull4D L) /
      wilsonPartition4DComplex G χ z (boxHalf4D L) ^ 2 := by
  rw [normalized, normalized, bulk_identity, pow_mul, div_pow,
    div_div_div_cancel_right₀ (pow_ne_zero _ (pow_ne_zero _ (base_ne hp)))]

theorem swap (L : ℕ) [NeZero L] {x : ℝ} (hx : 0 < x) :
    normalized (boxFull4D L) x / normalized (boxHalf4D L) x ^ 2 =
      (Real.exp (-swapDefect4D G χ x L) : ℂ) := by
  have hh := wilsonPartition4D_pos G continuous_chi x (boxHalf4D L)
  have hf := wilsonPartition4D_pos G continuous_chi x (boxFull4D L)
  rw [ratio L hx, wilsonPartition4DComplex_ofReal, wilsonPartition4DComplex_ofReal,
    swapDefect4D, dite_eq_left (NeZero.pos L)]
  rw [max_eq_left hx.le, neg_sub, Real.exp_sub, Real.exp_log hf, two_mul,
    Real.exp_add, Real.exp_log hh, Complex.ofReal_div, Complex.ofReal_mul, sq]

end
end Aperanton.ComplexWilsonBoxesDominatedAfterOneCommonBulkDivision4D
