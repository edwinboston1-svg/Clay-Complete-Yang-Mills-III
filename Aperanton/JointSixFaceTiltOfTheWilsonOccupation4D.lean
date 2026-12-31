/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PhysicalWilsonTraceOnTheSignedTwoLoopSchedule4D

/-!
# One joint Laplace estimate at every intermediate star coupling

All six faces of a link cross the SAME reflection plane after one translation.
Keep the other faces at t and change precisely this star to y t. The common
normalizing factor in the moment inequality is the partition of that changed
box divided by the original partition. No product of six marginals occurs.
-/

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LinkForceSchwingerDyson4D Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.OccupiedWilsonStar4D Aperanton.OccupiedStrip4D Aperanton.WardExchange4D
open MeasureTheory Finset
open private wilson_modified_layer_mgf_of_embedding continuous_su2QuatEmbed
  su2QuatEmbed_dist_sq_eq mean_le_of_mgf_inv_pow from
  Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

namespace Aperanton.JointWilsonTilt4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "hχ" => continuous_charPlaq SU2Group su2FundRep
local notation "E" => ymExpect4D SU2Group χ

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {t y θ : ℝ}

/-- Move the whole star, including the three negative-side faces. -/
theorem cross_star {x : Site4D N} {μ : Fin 4} {m : ℕ}
    (hx : (x μ).val = m - 1) {p : Plaquette4D N}
    (hp : p ∈ linkStaplePlaquettes N (x, μ)) : isCrossPlaqPi4D μ m p := by
  rcases p with ⟨a, ⟨⟨i, j⟩, hij⟩⟩
  change i < j at hij
  simp only [linkStaplePlaquettes, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hp
  change (i = μ ∨ j = μ) ∧ (a μ).val = m - 1
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Or.inl rfl, hx⟩
  · exact ⟨Or.inr rfl, by simpa only [shiftSite4D, Function.update_of_ne hij.ne'] using hx⟩
  · exact ⟨Or.inl rfl, by simpa only [shiftSite4D, Function.update_of_ne hij.ne] using hx⟩
  · exact ⟨Or.inr rfl, hx⟩

/-- Original total in the denominator, star at y t in the numerator. -/
def ratio (t : ℝ) (e : Link4D N) (y : ℝ) :=
  E t N (fun U ↦ Real.exp ((y - 1) * arg t e U))

theorem ratio_one (t : ℝ) (e : Link4D N) : ratio t e 1 = 1 := by
  simp only [ratio, sub_self, zero_mul, Real.exp_zero, ymExpect4D_one SU2Group hχ]

theorem ratio_pos (t : ℝ) (e : Link4D N) (y : ℝ) : 0 < ratio t e y := by
  have hc := Real.continuous_exp.comp (continuous_const.mul (cont_arg t e) :
    Continuous (fun U ↦ (y - 1) * arg t e U))
  obtain ⟨V, -, hV⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have h := ymExpect4D_mono SU2Group hχ t N continuous_const hc
    (fun U ↦ hV (Set.mem_univ U))
  rw [ymExpect4D_const SU2Group hχ] at h
  exact (Real.exp_pos _).trans_le h

private theorem on_plane (h : Sides N) (ht : 0 ≤ t) (hy : 0 ≤ y)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (μ : Fin 4) {m : ℕ} (hm : N μ = 2 * m) (hm' : 2 ≤ m)
    (x : Site4D N) (hx : (x μ).val = m - 1) :
    E t N (fun U ↦ Real.exp ((y - 1) * arg t (x, μ) U) *
      Real.exp (θ * (y * (12 * t - arg t (x, μ) U)))) ≤
        ((1 - θ) ^ 12)⁻¹ * ratio t (x, μ) y := by
  let S := linkStaplePlaquettes N (x, μ)
  let c (p : Plaquette4D N) := if p ∈ S then y * t else t
  let d (p : Plaquette4D N) := if p ∈ S then θ else 0
  have hc (p) : 0 ≤ c p := by unfold c; split <;> positivity
  have hgd := wilson_modified_layer_mgf_of_embedding μ hm hm' hχ
    (charPlaq_conj SU2Group su2FundRep) (charPlaq_inv SU2Group su2FundRep)
    (r := 2) su2QuatEmbed continuous_su2QuatEmbed su2QuatEmbed_dist_sq_eq t c hc d
    (fun p _ ↦ by unfold d; split <;> positivity)
    (fun p _ ↦ by unfold d; split <;> first | exact hθ' | exact zero_lt_one)
  have hsub : S ⊆ univ.filter (isCrossPlaqPi4D (N := N) μ m) := by
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _, cross_star hx hp⟩
  have hcard : S.card = 6 := card_linkStaplePlaquettes h.large _
  have hw (U : Link4D N → SU2Group) :
      Real.exp (∑ p : Plaquette4D N,
        (if isCrossPlaqPi4D μ m p ∨ isCrossPlaqPiPrime4D μ m p then c p else t) *
          χ (plaquetteHolonomy4D U p)) =
      wilsonBoltzmann4D χ t U * Real.exp ((y - 1) * arg t (x, μ) U) := by
    rw [wilsonBoltzmann4D, ← Real.exp_add]
    congr 1
    unfold wilsonAction4D arg stapleSum
    rw [mul_sum, mul_sum, mul_sum, linkStaplePlaquettes, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ S
    · have hz : isCrossPlaqPi4D μ m p ∨ isCrossPlaqPiPrime4D μ m p := Or.inl (cross_star hx hp)
      have he := (mem_filter.mp hp).2
      simp only [ite_eq_left hz, c, ite_eq_left hp, ite_eq_left he]
      ring
    · simp only [S, linkStaplePlaquettes, mem_filter, mem_univ, true_and] at hp
      have he := hp
      have hp : p ∉ S := by
        simpa only [S, linkStaplePlaquettes, mem_filter, mem_univ, true_and] using he
      simp only [c, ite_eq_right hp, ite_self, ite_eq_right he, add_zero]
  have h1 : χ 1 = 2 := by
    unfold charPlaq ContUnitaryRep.char su2FundRep
    simp [Matrix.trace, Matrix.diag]
  have hmom (U : Link4D N → SU2Group) :
      (∑ p ∈ univ.filter (isCrossPlaqPi4D (N := N) μ m),
        d p * (c p * (χ 1 - χ (plaquetteHolonomy4D U p)))) =
        θ * (y * (12 * t - arg t (x, μ) U)) := by
    rw [← sum_subset hsub]
    · have he : (∑ p ∈ S, d p * (c p * (χ 1 - χ (plaquetteHolonomy4D U p)))) =
          ∑ p ∈ S, θ * (y * t * (2 - χ (plaquetteHolonomy4D U p))) :=
        sum_congr rfl fun p hp ↦ by simp only [d, c, ite_eq_left hp, h1]
      rw [he, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul]
      change _ = θ * (y * (12 * t - t * ∑ p ∈ S, χ (plaquetteHolonomy4D U p)))
      push_cast
      ring
    · intro p _ hp
      simp [d, hp]
  have hprod : (∏ p ∈ univ.filter (isCrossPlaqPi4D (N := N) μ m), ((1 - d p) ^ 2)⁻¹) =
      ((1 - θ) ^ 12)⁻¹ := by
    rw [← prod_subset hsub]
    · calc
        _ = ∏ _p ∈ S, ((1 - θ) ^ 2)⁻¹ := prod_congr rfl fun p hp ↦ by simp only [d, ite_eq_left hp]
        _ = _ := by rw [prod_const, hcard, inv_pow, ← pow_mul]
    · intro p _ hp
      simp [d, hp]
  have hr := ratio_pos t (x, μ) y
  unfold ratio ymExpect4D at hr ⊢
  have hz := wilsonPartition4D_pos SU2Group hχ t N
  rw [lt_div_iff₀ hz, zero_mul] at hr
  dsimp only at hgd
  simp only [hw, hmom, hprod, mul_assoc (wilsonBoltzmann4D _ _ _)] at hgd
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hz]
  exact (div_le_iff₀ hr).mp hgd

/-- All six couplings change simultaneously. The base action away from the
marked link and the original normalization remain fixed. -/
theorem joint_mgf (h : Sides N) (ht : 0 ≤ t) (hy : 0 ≤ y)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (μ : Fin 4) :
    E t N (fun U ↦ Real.exp ((y - 1) * arg t ((0 : Site4D N), μ) U) *
      Real.exp (θ * (y * (12 * t - arg t ((0 : Site4D N), μ) U)))) ≤
        ((1 - θ) ^ 12)⁻¹ * ratio t ((0 : Site4D N), μ) y := by
  obtain ⟨m, hm, hm'⟩ := h μ
  let x : Site4D N := Function.update 0 μ (↑(m-1) : ZMod (N μ))
  have hx : (x μ).val = m - 1 := by
    simp only [x, Function.update_self, ZMod.val_natCast_of_lt (by omega : m - 1 < N μ)]
  have hs := on_plane h ht hy hθ hθ' μ hm hm' x hx
  unfold ratio at hs ⊢
  rw [← Aperanton.Peristrophe.ymExpect4D_shiftConfig χ t x,
    ← Aperanton.Peristrophe.ymExpect4D_shiftConfig χ t x (fun U ↦
      Real.exp ((y - 1) * arg t (x, μ) U))] at hs
  simpa only [arg, star_shift] using hs


/-- A polynomial prefactor of degree twelve with the full six-trace
exponential, even if the other links of the six faces are strongly correlated. -/
theorem ratio_bound (h : Sides N) (ht : 0 ≤ t) (hy : 0 < y) (hy' : y ≤ 1) (μ : Fin 4) :
    ratio t ((0 : Site4D N), μ) y ≤ (y ^ 12)⁻¹ * Real.exp (-(12 * (1-y) * t)) := by
  have hg := joint_mgf h ht zero_le_one (sub_nonneg.mpr hy')
    (sub_lt_self (1 : ℝ) hy) μ
  let e : Link4D N := (0, μ)
  have he (U : Link4D N → SU2Group) :
      Real.exp ((1 - 1) * arg t e U) * Real.exp ((1-y) * (1 * (12*t - arg t e U))) =
        Real.exp (12 * (1-y) * t) * Real.exp ((y-1) * arg t e U) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  change E t N (fun U ↦ Real.exp ((1-1) * arg t e U) *
    Real.exp ((1-y) * (1 * (12*t - arg t e U)))) ≤ _ at hg
  simp_rw [he] at hg
  rw [ymExpect4D_const_mul, ratio_one, mul_one, sub_sub_cancel] at hg
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hg

/-- Size bias before dividing by the intermediate partition. -/
def bias (t : ℝ) (e : Link4D N) (y : ℝ) :=
  E t N (fun U ↦ Real.exp ((y-1) * arg t e U) * (y * arg t e U / 2))

theorem bias_cap (h : Sides N) (ht : 0 ≤ t) (hy : 0 ≤ y) (e : Link4D N) :
    bias t e y ≤ 6 * y * t * ratio t e y := by
  unfold bias ratio
  rw [← ymExpect4D_const_mul]
  have ha := cont_arg t e
  have hc := Real.continuous_exp.comp (continuous_const.mul ha :
    Continuous (fun U ↦ (y - 1) * arg t e U))
  refine ymExpect4D_mono SU2Group hχ t N (hc.mul ((continuous_const.mul ha).div_const _))
    (continuous_const.mul hc) fun U ↦ ?_
  rw [mul_comm (6 * y * t)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hu := (le_abs_self _).trans (abs_stapleSum_le h.large e U)
  unfold arg
  linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hy ht)]

/-- The leading term 6 y t is common to both boxes. The remainder costs at
most six times the actual changed partition ratio, independently of t. -/
theorem bias_floor (h : Sides N) (ht : 0 ≤ t) (hy : 0 ≤ y) (μ : Fin 4) :
    6 * y * t * ratio t ((0 : Site4D N), μ) y - bias t ((0 : Site4D N), μ) y ≤
      6 * ratio t ((0 : Site4D N), μ) y := by
  let e : Link4D N := (0, μ)
  let W (U : Link4D N → SU2Group) := Real.exp ((y - 1) * arg t e U)
  let D (U : Link4D N → SU2Group) := y * (12 * t - arg t e U)
  have ha := cont_arg t e
  have hw : Continuous W := Real.continuous_exp.comp (continuous_const.mul ha)
  have hd : Continuous D := continuous_const.mul (continuous_const.sub ha)
  have hz := ratio_pos t e y
  have hm : E t N (fun U ↦ W U * D U) / ratio t e y ≤ ((12 : ℕ) : ℝ) := by
    refine mean_le_of_mgf_inv_pow fun a h0 h1 ↦ ?_
    rw [← mul_div_assoc, add_div_eq_mul_add_div _ _ hz.ne', div_le_iff₀ hz]
    have he := joint_mgf h ht hy h0.le h1 μ
    refine le_trans ?_ he
    change 1 * E t N W + a * E t N (fun U ↦ W U * D U) ≤
      E t N (fun U ↦ W U * Real.exp (a * D U))
    rw [one_mul, ← ymExpect4D_const_mul, ← ymExpect4D_add SU2Group hχ t N (F := W)
      (F' := fun U ↦ a * (W U * D U)) hw (continuous_const.mul (hw.mul hd))]
    refine ymExpect4D_mono SU2Group hχ t N (hw.add (continuous_const.mul (hw.mul hd)))
      (hw.mul (Real.continuous_exp.comp (continuous_const.mul hd))) fun U ↦ ?_
    have hg := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a * D U))
      (show 0 ≤ W U from (Real.exp_pos _).le)
    linarith only [hg]
  rw [div_le_iff₀ hz] at hm
  have he : E t N (fun U ↦ W U * D U) =
      (12 * y * t) * ratio t e y - 2 * bias t e y := by
    unfold ratio bias
    rw [← ymExpect4D_const_mul, ← ymExpect4D_const_mul,
      ← ymExpect4D_sub SU2Group hχ t N (F := fun U ↦ 12 * y * t * W U)
        (F' := fun U ↦ 2 * (W U * (y * arg t e U / 2))) (continuous_const.mul hw)
        (continuous_const.mul (hw.mul ((continuous_const.mul ha).div_const _)))]
    congr 1
    funext U
    unfold W D
    ring
  rw [he] at hm
  push_cast at hm
  change 6 * y * t * ratio t e y - bias t e y ≤ 6 * ratio t e y
  linarith only [hm]

end

end Aperanton.JointWilsonTilt4D
