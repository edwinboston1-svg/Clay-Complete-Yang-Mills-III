/-
  Aperanton/SU2HotWitness.lean -- THE SU(2) HOT WITNESS.

  Theorem (`su2_hot_witness`). For every box side `N > 0` and every bound `b` there is a coupling
  `β ≥ b` with
      1/80 ≤ swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N.
  Quantitative form (`exp_swapDefect_ge`): for every `L > 0` there is `c > 0` with
      c * √β ≤ exp (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L)   for all β ≥ 1.
  Corollaries (`su2_hot_above_every_sequence`, `su2_hHot_above`): above every sequence of couplings,
  at every rung, there is a hot coupling; this is the field `hHot_above` of
  `NonAbelian4DCrossoverAndBlockedBridge` on `SU(2)`.  The tree's earlier hot limit,
  `Ekpyrosis.tendsto_swapDefect4D_discrete_flat_limit`, is for finite groups.  On `SU(2)` the defect
  has no finite limit: by `exp_swapDefect_ge` it is unbounded in the coupling at every side.
  Two-sided (`no_hot_witness_at_zero_box`): at box side `0` no coupling is a witness, so the
  positivity of the side cannot be dropped.

  The proof, in eight parts.
   1. `rho g = 2 - Re tr g ≥ 0` is a class function, even under inversion, with
      `rho (g h) ≤ 2 rho g + 2 rho h`; around a flat quadruple the defect of a plaquette is at most
      four times the sum of the defects of its four links (`rho_plaquette_le`).
   2. `J(γ) = ∫ exp(-γ rho)`, `M(γ) = ∫ rho exp(-γ rho)`:
      `1/(72 γ √γ) ≤ J(γ) ≤ 30/(γ √γ)` and `M(γ) ≤ (2/γ) J(γ/2)`.
   3. The circle bound: `∫_0^{2π} exp(-γ rho(g D_a⁻¹)) da ≤ 2 √(π³/(4γ))` for every `g`, where
      `D_a = diag(e^{ia}, e^{-ia})`.
   4. Gauge averaging: a gauge-invariant integrand may be multiplied by a normalised density of
      one link into each site of a rank-ordered family of sites (`smear`).
   5. The tree: one link into every nonzero site, lowering the coordinate sum, never a seam link.
      The flat background `cc α`: `D_{α μ}` on the seam links of direction `μ`, `1` elsewhere.
      Pointwise: `exp(action) ≥ e^{2βP} (1 - 4β Σ_p Σ_{l ∈ ∂p} rho(U_l c_l⁻¹))`.
   6. Product integrals: for every `α`,
      `∫ F · Gw_α ≥ e^{2βP} (J^{#links} - 16 β P M J^{#links - 1})`.
   7. The average over the four angles `α ∈ (0, 2π]⁴`, Fubini, and the circle bound on the four
      seam links at the maximal site:
      `(2π)⁴ e^{2βP} J(γ)^{3V} (J(γ) - 16 β P M(γ)) ≤ B(γ)⁴ Z(β)` on every box (`core_bound`).
   8. With `γ = 552960 · P · β` the error term is at most half of the main term; the Schur bound
      of the tree, `Z_half / (e^{2βP} J(β)^{3V}) ≤ exp(swapDefect4D)`, gives `c √β`.

  Scope.  The technique is the textbook weak-coupling lower bound of a lattice partition function
  around its flat connections (tree gauge, `e^x ≥ 1 + x`, the Weyl integration formula); `W = 0`.
  What is new is the kernel proof on the tree's own definitions.  This module fills ONE field of
  the bridge bundle the crown weld takes.  It constructs no term of `ColdWithARate` and none of
  `BlockedContinuumLimitWitness`, and the four-dimensional continuum gap is not proved here.  What
  those two fields are is measured in two companion modules: `BlockedWitnessTransport` (the blocked
  field does not depend on the gauge group) and `LastColdCoupling` (the cold field is the growth
  rate of one sequence).
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClayYangMillsDefs
import Aperanton.HotDeconfinementAndLinkGap

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.SU2HotWitness

/-! ## Part 1. The defect rho -/

section Part1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs

/-- The defect of an element of SU(2): `2 - Re tr g`. -/
noncomputable def rho (g : SU2Group) : ℝ := 2 - charPlaq SU2Group su2FundRep g

lemma charPlaq_eq (u : SU2Group) :
    charPlaq SU2Group su2FundRep u = 2 * (u.1.1 0 0).re := by
  have h := su2_trace_re_eq_two_halfTrace u
  unfold su2HalfTrace at h
  exact h

lemma rho_eq (u : SU2Group) : rho u = 2 - 2 * (u.1.1 0 0).re := by
  unfold rho
  rw [charPlaq_eq]

lemma su2_entry01 (u : SU2Group) : u.1.1 0 1 = -star (u.1.1 1 0) := by
  have hu := su2_eq_su2OfPair u
  have h : (u.1.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      ((su2OfPair (u.1.1 0 0) (u.1.1 1 0) (su2_col0_normSq_sum u)).1.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
    rw [← hu]
  rw [h, su2OfPair_val]
  rfl

lemma su2_mul_entry00 (g h : SU2Group) :
    (g * h).1.1 0 0 = g.1.1 0 0 * h.1.1 0 0 - star (g.1.1 1 0) * h.1.1 1 0 := by
  rw [su2_coe_mul, Matrix.mul_apply, Fin.sum_univ_two, su2_entry01]
  ring

lemma rho_nonneg (g : SU2Group) : 0 ≤ rho g := by
  rw [rho_eq]
  have hn := su2_col0_normSq_sum g
  rw [Complex.normSq_apply, Complex.normSq_apply] at hn
  nlinarith [sq_nonneg ((g.1.1 0 0).re - 1), sq_nonneg (g.1.1 0 0).im,
    sq_nonneg (g.1.1 1 0).re, sq_nonneg (g.1.1 1 0).im]

/-- The quasi-triangle inequality of the defect. -/
theorem rho_mul_le (g h : SU2Group) : rho (g * h) ≤ 2 * rho g + 2 * rho h := by
  rw [rho_eq, rho_eq, rho_eq, su2_mul_entry00]
  have hg := su2_col0_normSq_sum g
  have hh := su2_col0_normSq_sum h
  rw [Complex.normSq_apply, Complex.normSq_apply] at hg hh
  set a1 := (g.1.1 0 0).re
  set a2 := (g.1.1 0 0).im
  set b1 := (g.1.1 1 0).re
  set b2 := (g.1.1 1 0).im
  set c1 := (h.1.1 0 0).re
  set c2 := (h.1.1 0 0).im
  set d1 := (h.1.1 1 0).re
  set d2 := (h.1.1 1 0).im
  have hre : (g.1.1 0 0 * h.1.1 0 0 - star (g.1.1 1 0) * h.1.1 1 0).re =
      a1 * c1 - a2 * c2 - (b1 * d1 + b2 * d2) := by
    simp [Complex.sub_re, Complex.mul_re, a1, a2, b1, b2, c1, c2, d1, d2]
  rw [hre]
  have h1 : (a1 * a1 + a2 * a2 + (b1 * b1 + b2 * b2) - 1) * (c1 * c1 + c2 * c2 + (d1 * d1 + d2 * d2)) = 0 := by
    rw [hg]; ring
  have h2 : (5 - 4 * a1) * (c1 * c1 + c2 * c2 + (d1 * d1 + d2 * d2) - 1) = 0 := by
    rw [hh]; ring
  nlinarith [sq_nonneg (a1 * c1 - a2 * c2 - (b1 * d1 + b2 * d2) - 2 * c1 + 1),
    sq_nonneg (a1 * c2 + a2 * c1 - (b1 * d2 - b2 * d1) - 2 * c2),
    sq_nonneg (b1 * c1 - b2 * c2 + a1 * d1 + a2 * d2 - 2 * d1),
    sq_nonneg (b1 * c2 + b2 * c1 + a1 * d2 - a2 * d1 - 2 * d2), h1, h2]

lemma rho_inv (g : SU2Group) : rho g⁻¹ = rho g := by
  unfold rho
  rw [charPlaq_inv]

lemma rho_conj (k g : SU2Group) : rho (k * g * k⁻¹) = rho g := by
  unfold rho
  rw [charPlaq_conj]

/-- Four factors: the constant stays 4. -/
theorem rho_mul4_le (x1 x2 x3 x4 : SU2Group) :
    rho (x1 * x2 * x3 * x4) ≤ 4 * (rho x1 + rho x2 + rho x3 + rho x4) := by
  have h : x1 * x2 * x3 * x4 = (x1 * x2) * (x3 * x4) := by group
  rw [h]
  have h0 := rho_mul_le (x1 * x2) (x3 * x4)
  have h12 := rho_mul_le x1 x2
  have h34 := rho_mul_le x3 x4
  linarith

/-- The plaquette bound: around a flat quadruple `c1 c2 c3⁻¹ c4⁻¹ = 1`, the defect of the
    perturbed plaquette is at most four times the sum of the four link defects. -/
theorem rho_plaquette_le (e1 e2 e3 e4 c1 c2 c3 c4 : SU2Group)
    (hflat : c1 * c2 * c3⁻¹ * c4⁻¹ = 1) :
    rho ((e1 * c1) * (e2 * c2) * (e3 * c3)⁻¹ * (e4 * c4)⁻¹) ≤
      4 * (rho e1 + rho e2 + rho e3 + rho e4) := by
  have hc4 : c4 = c1 * c2 * c3⁻¹ := by
    have h := hflat
    calc c4 = (c1 * c2 * c3⁻¹ * c4⁻¹) * c4 := by rw [h, one_mul]
      _ = c1 * c2 * c3⁻¹ := by group
  subst hc4
  have hre : (e1 * c1) * (e2 * c2) * (e3 * c3)⁻¹ * (e4 * (c1 * c2 * c3⁻¹))⁻¹ =
      e1 * (c1 * e2 * c1⁻¹) * ((c1 * c2 * c3⁻¹) * e3⁻¹ * (c1 * c2 * c3⁻¹)⁻¹) * e4⁻¹ := by
    group
  rw [hre]
  have h := rho_mul4_le e1 (c1 * e2 * c1⁻¹) ((c1 * c2 * c3⁻¹) * e3⁻¹ * (c1 * c2 * c3⁻¹)⁻¹) e4⁻¹
  rw [rho_conj, rho_conj, rho_inv, rho_inv] at h
  exact h

end Part1

/-! ## Part 2. The single-link integrals -/

section Part2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open MeasureTheory Real

lemma continuous_rho : Continuous rho :=
  continuous_const.sub (continuous_charPlaq SU2Group su2FundRep)

/-- The single-link integral `J(γ) = ∫ exp(-γ rho(g)) dg`. -/
noncomputable def Jint (γ : ℝ) : ℝ := ∫ g : SU2Group, Real.exp (-γ * rho g) ∂(probHaar SU2Group)

/-- The first moment `M(γ) = ∫ rho(g) exp(-γ rho(g)) dg`. -/
noncomputable def Mint (γ : ℝ) : ℝ :=
  ∫ g : SU2Group, rho g * Real.exp (-γ * rho g) ∂(probHaar SU2Group)

lemma integrable_of_cont {f : SU2Group → ℝ} (hf : Continuous f) :
    Integrable f (probHaar SU2Group) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma Jint_weyl (γ : ℝ) :
    Jint γ = (2 / π) * ∫ θ in (0 : ℝ)..π,
      Real.exp (-γ * (2 - 2 * Real.cos θ)) * Real.sin θ ^ 2 := by
  have h := Aperanton.Ekpyrosis.su2_probHaar_charPlaq_eq_weyl (fun x ↦ Real.exp (-γ * (2 - x)))
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  unfold Jint rho
  exact h

theorem Jint_lower {γ : ℝ} (hγ : 1 ≤ γ) : 1 / (72 * (γ * Real.sqrt γ)) ≤ Jint γ := by
  have hγ0 : 0 < γ := by linarith
  have hsq : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
  have hsq1 : 1 ≤ Real.sqrt γ := by
    have h := Real.sqrt_le_sqrt hγ
    rwa [Real.sqrt_one] at h
  set t₀ : ℝ := 1 / Real.sqrt γ with ht₀
  have ht₀pos : 0 < t₀ := by positivity
  have ht₀le1 : t₀ ≤ 1 := by
    rw [ht₀, div_le_one hsq]; exact hsq1
  have ht₀sq : t₀ ^ 2 = 1 / γ := by
    rw [ht₀, div_pow, one_pow, Real.sq_sqrt hγ0.le]
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hpi4 : π ≤ 4 := Real.pi_le_four
  let F : ℝ → ℝ := fun θ ↦ Real.exp (-γ * (2 - 2 * Real.cos θ)) * Real.sin θ ^ 2
  have hFc : Continuous F :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub (continuous_const.mul Real.continuous_cos)))).mul
      (Real.continuous_sin.pow 2)
  have hF0 : ∀ θ, 0 ≤ F θ := fun θ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hsplit : ∫ θ in (0 : ℝ)..π, F θ = (∫ θ in (0 : ℝ)..t₀, F θ) + ∫ θ in t₀..π, F θ :=
    (intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _)
      (hFc.intervalIntegrable _ _)).symm
  have htail : 0 ≤ ∫ θ in t₀..π, F θ :=
    intervalIntegral.integral_nonneg (by linarith) (fun θ _ ↦ hF0 θ)
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) t₀, Real.exp (-1) / 4 * θ ^ 2 ≤ F θ := by
    intro θ hθ
    obtain ⟨h0, h1⟩ := hθ
    have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
    have hθsq : θ ^ 2 ≤ 1 / γ := by
      rw [← ht₀sq]; exact pow_le_pow_left₀ h0 h1 2
    have hγθ : γ * θ ^ 2 ≤ 1 := by
      calc γ * θ ^ 2 ≤ γ * (1 / γ) := mul_le_mul_of_nonneg_left hθsq hγ0.le
        _ = 1 := by field_simp
    have hexp : Real.exp (-1) ≤ Real.exp (-γ * (2 - 2 * Real.cos θ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hsin : θ / 2 ≤ Real.sin θ := by
      have h := Real.mul_le_sin h0 (by linarith : θ ≤ π / 2)
      have h2 : θ / 2 ≤ 2 / π * θ := by
        have : (1 : ℝ) / 2 ≤ 2 / π := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
        nlinarith
      linarith
    have hsin2 : θ ^ 2 / 4 ≤ Real.sin θ ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ θ / 2) hsin 2
      nlinarith
    calc Real.exp (-1) / 4 * θ ^ 2 = Real.exp (-1) * (θ ^ 2 / 4) := by ring
      _ ≤ Real.exp (-γ * (2 - 2 * Real.cos θ)) * Real.sin θ ^ 2 :=
        mul_le_mul hexp hsin2 (by positivity) (Real.exp_pos _).le
  have hlow : ∫ θ in (0 : ℝ)..t₀, Real.exp (-1) / 4 * θ ^ 2 ≤ ∫ θ in (0 : ℝ)..t₀, F θ :=
    intervalIntegral.integral_mono_on ht₀pos.le
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _)
      (hFc.intervalIntegrable _ _) hpt
  have hcalc : ∫ θ in (0 : ℝ)..t₀, Real.exp (-1) / 4 * θ ^ 2 =
      Real.exp (-1) / 4 * (t₀ ^ 3 / 3) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have he : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    have h3 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    exact inv_anti₀ (Real.exp_pos 1) h3
  have h2pi : (1 : ℝ) / 2 ≤ 2 / π := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
  have ht₀cube : t₀ ^ 3 = 1 / (γ * Real.sqrt γ) := by
    have : t₀ ^ 3 = t₀ ^ 2 * t₀ := by ring
    rw [this, ht₀sq, ht₀]
    field_simp
  have hint : Real.exp (-1) / 4 * (t₀ ^ 3 / 3) ≤ ∫ θ in (0 : ℝ)..π, F θ := by
    rw [hsplit, ← hcalc]
    linarith
  have ht3pos : 0 < t₀ ^ 3 := by positivity
  rw [Jint_weyl]
  change 1 / (72 * (γ * Real.sqrt γ)) ≤ 2 / π * ∫ θ in (0 : ℝ)..π, F θ
  have hstep : 1 / (72 * (γ * Real.sqrt γ)) = (1 / 2) * ((1 / 3) / 4 * (t₀ ^ 3 / 3)) := by
    rw [ht₀cube]; field_simp; ring
  rw [hstep]
  have hinner : (1 / 3 : ℝ) / 4 * (t₀ ^ 3 / 3) ≤ Real.exp (-1) / 4 * (t₀ ^ 3 / 3) := by
    have : 0 ≤ t₀ ^ 3 / 3 := by positivity
    nlinarith
  have hI0 : 0 ≤ ∫ θ in (0 : ℝ)..π, F θ :=
    intervalIntegral.integral_nonneg Real.pi_pos.le (fun θ _ ↦ hF0 θ)
  calc (1 / 2 : ℝ) * ((1 / 3) / 4 * (t₀ ^ 3 / 3))
      ≤ (2 / π) * ((1 / 3) / 4 * (t₀ ^ 3 / 3)) :=
        mul_le_mul_of_nonneg_right h2pi (by positivity)
    _ ≤ (2 / π) * ∫ θ in (0 : ℝ)..π, F θ :=
        mul_le_mul_of_nonneg_left (le_trans hinner hint) (by positivity)

theorem Jint_upper {γ : ℝ} (hγ : 0 < γ) : Jint γ ≤ 30 / (γ * Real.sqrt γ) := by
  obtain ⟨h1, h2⟩ := Aperanton.Ekpyrosis.su2_single_link_boltzmann_haar_bound hγ
  have hrew : Jint γ = Real.exp (-(2 * γ)) *
      ∫ g : SU2Group, Real.exp (γ * charPlaq SU2Group su2FundRep g) ∂(probHaar SU2Group) := by
    unfold Jint rho
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change Real.exp (-γ * (2 - charPlaq SU2Group su2FundRep g)) =
      Real.exp (-(2 * γ)) * Real.exp (γ * charPlaq SU2Group su2FundRep g)
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrew]
  have hpos : 0 < γ * Real.sqrt γ := mul_pos hγ (Real.sqrt_pos.mpr hγ)
  calc Real.exp (-(2 * γ)) *
        ∫ g : SU2Group, Real.exp (γ * charPlaq SU2Group su2FundRep g) ∂(probHaar SU2Group)
      ≤ Real.exp (-(2 * γ)) * (30 * Real.exp (2 * γ) / (γ * Real.sqrt γ)) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2.le) (Real.exp_pos _).le
    _ = 30 / (γ * Real.sqrt γ) := by
        rw [Real.exp_neg]
        field_simp

lemma Jint_pos (γ : ℝ) : 0 < Jint γ := by
  unfold Jint
  have hc : Continuous fun g : SU2Group ↦ Real.exp (-γ * rho g) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_rho)
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hle : ∀ g : SU2Group, Real.exp (-γ * rho u₀) ≤ Real.exp (-γ * rho g) :=
    fun g ↦ hu₀ (Set.mem_univ g)
  have hmono := MeasureTheory.integral_mono (integrable_of_cont continuous_const)
    (integrable_of_cont hc) hle
  rw [MeasureTheory.integral_const] at hmono
  simp only [MeasureTheory.Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul] at hmono
  exact lt_of_lt_of_le (Real.exp_pos _) hmono

theorem Mint_le {γ : ℝ} (hγ : 0 < γ) : Mint γ ≤ 2 / γ * Jint (γ / 2) := by
  unfold Mint Jint
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono
    (integrable_of_cont (continuous_rho.mul (Real.continuous_exp.comp (continuous_const.mul continuous_rho))))
    (integrable_of_cont (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_rho))))
    (fun g ↦ ?_)
  change rho g * Real.exp (-γ * rho g) ≤ 2 / γ * Real.exp (-(γ / 2) * rho g)
  have hx : 0 ≤ rho g := rho_nonneg g
  set x := rho g
  have hy : γ * x / 2 ≤ Real.exp (γ * x / 2) := by
    have := Real.add_one_le_exp (γ * x / 2)
    linarith
  have hsplit : Real.exp (-γ * x) = Real.exp (-(γ / 2) * x) * Real.exp (-(γ * x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have hE : 0 < Real.exp (-(γ / 2) * x) := Real.exp_pos _
  have hkey : x * Real.exp (-(γ * x / 2)) ≤ 2 / γ := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp (γ * x / 2) := Real.exp_pos _
    rw [← div_eq_mul_inv, div_le_div_iff₀ hpos hγ]
    nlinarith
  calc x * (Real.exp (-(γ / 2) * x) * Real.exp (-(γ * x / 2)))
      = (x * Real.exp (-(γ * x / 2))) * Real.exp (-(γ / 2) * x) := by ring
    _ ≤ 2 / γ * Real.exp (-(γ / 2) * x) := mul_le_mul_of_nonneg_right hkey hE.le

lemma Mint_nonneg (γ : ℝ) : 0 ≤ Mint γ := by
  unfold Mint
  exact MeasureTheory.integral_nonneg fun g ↦ mul_nonneg (rho_nonneg g) (Real.exp_pos _).le

end Part2

/-! ## Part 3. The circle bound -/

section Part3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open MeasureTheory Real

/-- The diagonal element `diag(e^{ia}, e^{-ia})` of SU(2). -/
noncomputable def Dmat (a : ℝ) : SU2Group :=
  su2OfPair (Complex.exp (a * Complex.I)) 0 (by
    rw [Complex.normSq_zero, add_zero, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num)

lemma Dmat_inv_entry00 (a : ℝ) :
    ((Dmat a)⁻¹).1.1 0 0 = star (Complex.exp (a * Complex.I)) := by
  unfold Dmat
  rw [su2OfPair_inv]
  simp [su2OfPair_val]

lemma Dmat_inv_entry10 (a : ℝ) : ((Dmat a)⁻¹).1.1 1 0 = 0 := by
  unfold Dmat
  rw [su2OfPair_inv]
  simp [su2OfPair_val]

lemma rho_mul_Dmat_inv (g : SU2Group) (a : ℝ) :
    rho (g * (Dmat a)⁻¹) =
      2 - 2 * ((g.1.1 0 0).re * Real.cos a + (g.1.1 0 0).im * Real.sin a) := by
  rw [rho_eq, su2_mul_entry00, Dmat_inv_entry00, Dmat_inv_entry10, mul_zero, sub_zero]
  have hre : (Complex.exp (a * Complex.I)).re = Real.cos a := Complex.exp_ofReal_mul_I_re a
  have him : (Complex.exp (a * Complex.I)).im = Real.sin a := Complex.exp_ofReal_mul_I_im a
  rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, hre, him]
  ring

lemma rho_mul_Dmat_inv_ge (g : SU2Group) :
    ∃ θ : ℝ, ∀ a : ℝ, Real.sin (a - θ) ^ 2 ≤ rho (g * (Dmat a)⁻¹) := by
  refine ⟨Complex.arg (g.1.1 0 0), fun a ↦ ?_⟩
  rw [rho_mul_Dmat_inv]
  have hx : ‖g.1.1 0 0‖ * Real.cos (Complex.arg (g.1.1 0 0)) = (g.1.1 0 0).re :=
    Complex.norm_mul_cos_arg _
  have hy : ‖g.1.1 0 0‖ * Real.sin (Complex.arg (g.1.1 0 0)) = (g.1.1 0 0).im :=
    Complex.norm_mul_sin_arg _
  have hr0 : 0 ≤ ‖g.1.1 0 0‖ := norm_nonneg _
  have hr1 : ‖g.1.1 0 0‖ * ‖g.1.1 0 0‖ ≤ 1 := by
    have hn := su2_col0_normSq_sum g
    have h2 : Complex.normSq (g.1.1 0 0) ≤ 1 := by
      nlinarith [Complex.normSq_nonneg (g.1.1 1 0)]
    rw [Complex.normSq_eq_norm_sq] at h2
    nlinarith
  rw [← hx, ← hy]
  set r := ‖g.1.1 0 0‖
  set θ := Complex.arg (g.1.1 0 0)
  have hcos : Real.cos (a - θ) = Real.cos a * Real.cos θ + Real.sin a * Real.sin θ :=
    Real.cos_sub a θ
  have hsc : Real.sin (a - θ) ^ 2 + Real.cos (a - θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq (a - θ)
  have hcomb : r * Real.cos θ * Real.cos a + r * Real.sin θ * Real.sin a =
      r * Real.cos (a - θ) := by
    rw [hcos]; ring
  rw [hcomb]
  nlinarith [sq_nonneg (Real.cos (a - θ) - r)]

/-- The Gaussian-type profile on the circle. -/
noncomputable def gs (γ : ℝ) (u : ℝ) : ℝ := Real.exp (-γ * Real.sin u ^ 2)

lemma continuous_gs (γ : ℝ) : Continuous (gs γ) := by
  unfold gs
  exact Real.continuous_exp.comp (continuous_const.mul (Real.continuous_sin.pow 2))

lemma gauss_piece {γ : ℝ} (hγ : 0 < γ) :
    ∫ u in (-(π / 2))..(π / 2), gs γ u ≤ Real.sqrt (π / (4 * γ / π ^ 2)) := by
  have hpi : 0 < π := Real.pi_pos
  set c : ℝ := 4 * γ / π ^ 2 with hc
  have hcpos : 0 < c := by positivity
  have hpt : ∀ u ∈ Set.Icc (-(π / 2)) (π / 2), gs γ u ≤ Real.exp (-c * u ^ 2) := by
    intro u hu
    obtain ⟨h1, h2⟩ := hu
    unfold gs
    apply Real.exp_le_exp.mpr
    have hjordan : (2 / π * u) ^ 2 ≤ Real.sin u ^ 2 := by
      rcases le_total 0 u with hu0 | hu0
      · have h := Real.mul_le_sin hu0 h2
        exact pow_le_pow_left₀ (mul_nonneg (by positivity) hu0) h 2
      · have h := Real.mul_le_sin (by linarith : 0 ≤ -u) (by linarith : -u ≤ π / 2)
        rw [Real.sin_neg] at h
        have hnn : 0 ≤ 2 / π * (-u) := mul_nonneg (by positivity) (by linarith)
        have h3 := pow_le_pow_left₀ hnn h 2
        have e1 : (2 / π * (-u)) ^ 2 = (2 / π * u) ^ 2 := by ring
        have e2 : (-Real.sin u) ^ 2 = Real.sin u ^ 2 := by ring
        rw [e1, e2] at h3
        exact h3
    have hcu : c * u ^ 2 = γ * (2 / π * u) ^ 2 := by
      rw [hc]; field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left hjordan hγ.le
    linarith
  have hgc : Continuous fun u : ℝ ↦ Real.exp (-c * u ^ 2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hle : -(π / 2) ≤ π / 2 := by linarith
  have hmono : ∫ u in (-(π / 2))..(π / 2), gs γ u ≤
      ∫ u in (-(π / 2))..(π / 2), Real.exp (-c * u ^ 2) :=
    intervalIntegral.integral_mono_on hle ((continuous_gs γ).intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _) hpt
  have hfull : ∫ u in (-(π / 2))..(π / 2), Real.exp (-c * u ^ 2) ≤
      ∫ u : ℝ, Real.exp (-c * u ^ 2) := by
    rw [intervalIntegral.integral_of_le hle]
    exact MeasureTheory.setIntegral_le_integral (integrable_exp_neg_mul_sq hcpos)
      (Filter.Eventually.of_forall fun u ↦ (Real.exp_pos _).le)
  rw [integral_gaussian] at hfull
  exact le_trans hmono hfull

/-- The bound of the circle integral. -/
noncomputable def Bbound (γ : ℝ) : ℝ := 2 * Real.sqrt (π / (4 * γ / π ^ 2))

theorem circle_bound {γ : ℝ} (hγ : 0 < γ) (g : SU2Group) :
    ∫ a in (0 : ℝ)..(2 * π), Real.exp (-γ * rho (g * (Dmat a)⁻¹)) ≤ Bbound γ := by
  obtain ⟨θ, hθ⟩ := rho_mul_Dmat_inv_ge g
  have hpi : 0 < π := Real.pi_pos
  have hfc := continuous_gs γ
  have hper : Function.Periodic (gs γ) (2 * π) := by
    intro u
    unfold gs
    rw [Real.sin_add_two_pi]
  have hLeq : (fun a : ℝ ↦ Real.exp (-γ * rho (g * (Dmat a)⁻¹))) =
      fun a ↦ Real.exp (-γ * (2 - 2 * ((g.1.1 0 0).re * Real.cos a +
        (g.1.1 0 0).im * Real.sin a))) := by
    funext a
    rw [rho_mul_Dmat_inv]
  have hcontL : Continuous fun a : ℝ ↦ Real.exp (-γ * rho (g * (Dmat a)⁻¹)) := by
    rw [hLeq]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      (continuous_const.mul ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin)))))
  have h1 : ∫ a in (0 : ℝ)..(2 * π), Real.exp (-γ * rho (g * (Dmat a)⁻¹)) ≤
      ∫ a in (0 : ℝ)..(2 * π), gs γ (a - θ) := by
    refine intervalIntegral.integral_mono_on (by positivity) (hcontL.intervalIntegrable _ _)
      ((hfc.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _) (fun a _ ↦ ?_)
    unfold gs
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left (hθ a) hγ.le
    linarith
  have h2 : ∫ a in (0 : ℝ)..(2 * π), gs γ (a - θ) = ∫ u in (0 - θ)..(2 * π - θ), gs γ u :=
    intervalIntegral.integral_comp_sub_right (gs γ) θ
  have h3 : ∫ u in (0 - θ)..(2 * π - θ), gs γ u =
      ∫ u in (-(π / 2))..(-(π / 2) + 2 * π), gs γ u := by
    have h := hper.intervalIntegral_add_eq (0 - θ) (-(π / 2))
    rw [show (0 - θ) + 2 * π = 2 * π - θ by ring] at h
    exact h
  have h4 : ∫ u in (-(π / 2))..(-(π / 2) + 2 * π), gs γ u =
      (∫ u in (-(π / 2))..(π / 2), gs γ u) + ∫ u in (π / 2)..(-(π / 2) + 2 * π), gs γ u :=
    (intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable _ _)
      (hfc.intervalIntegrable _ _)).symm
  have h5 : ∫ u in (π / 2)..(-(π / 2) + 2 * π), gs γ u = ∫ u in (-(π / 2))..(π / 2), gs γ u := by
    have h := intervalIntegral.integral_comp_add_right (a := -(π / 2)) (b := π / 2) (gs γ) π
    have e : ∀ u, gs γ (u + π) = gs γ u := by
      intro u
      unfold gs
      rw [Real.sin_add_pi]
      congr 1
      ring
    simp only [e] at h
    have hb1 : -(π / 2) + π = π / 2 := by ring
    have hb2 : π / 2 + π = -(π / 2) + 2 * π := by ring
    rw [hb1, hb2] at h
    exact h.symm
  have hg := gauss_piece hγ
  unfold Bbound
  calc ∫ a in (0 : ℝ)..(2 * π), Real.exp (-γ * rho (g * (Dmat a)⁻¹))
      ≤ ∫ a in (0 : ℝ)..(2 * π), gs γ (a - θ) := h1
    _ = (∫ u in (-(π / 2))..(π / 2), gs γ u) + ∫ u in (-(π / 2))..(π / 2), gs γ u := by
        rw [h2, h3, h4, h5]
    _ ≤ 2 * Real.sqrt (π / (4 * γ / π ^ 2)) := by linarith

end Part3

/-! ## Part 4. Gauge averaging -/

section Part4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open MeasureTheory Real

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Every gauge transformation preserves the product Haar measure on links. -/
lemma gauge_measurePreserving (g : Site4D N → SU2Group) :
    MeasurePreserving (gaugeTransform4D g) (linkHaar4D SU2Group N) (linkHaar4D SU2Group N) := by
  unfold linkHaar4D
  have h : ∀ e : Link4D N, MeasurePreserving
      (fun u : SU2Group ↦ g e.1 * u * (g (shiftSite4D e.1 e.2))⁻¹)
      (probHaar SU2Group) (probHaar SU2Group) := fun e ↦
    (measurePreserving_mul_right (probHaar SU2Group) (g (shiftSite4D e.1 e.2))⁻¹).comp
      (measurePreserving_mul_left (probHaar SU2Group) (g e.1))
  exact MeasureTheory.measurePreserving_pi (fun _ : Link4D N ↦ probHaar SU2Group)
    (fun _ : Link4D N ↦ probHaar SU2Group) h

lemma continuous_gaugeTransform (g : Site4D N → SU2Group) :
    Continuous (gaugeTransform4D (N := N) g) := by
  unfold gaugeTransform4D
  exact continuous_pi fun e ↦ (continuous_const.mul (continuous_apply e)).mul continuous_const

lemma gauge_single_other (y : Site4D N) (h : SU2Group) (U : Link4D N → SU2Group) (e : Link4D N)
    (h1 : e.1 ≠ y) (h2 : shiftSite4D e.1 e.2 ≠ y) :
    gaugeTransform4D (Function.update (1 : Site4D N → SU2Group) y h) U e = U e := by
  simp [gaugeTransform4D, Function.update_of_ne h1, Function.update_of_ne h2]

lemma gauge_single_into (y : Site4D N) (h : SU2Group) (U : Link4D N → SU2Group) (e : Link4D N)
    (h1 : e.1 ≠ y) (h2 : shiftSite4D e.1 e.2 = y) :
    gaugeTransform4D (Function.update (1 : Site4D N → SU2Group) y h) U e = U e * h⁻¹ := by
  simp [gaugeTransform4D, Function.update_of_ne h1, h2]

/-- One-site smearing. -/
theorem one_site_smear (y : Site4D N) (l : Link4D N) (hsrc : l.1 ≠ y)
    (htgt : shiftSite4D l.1 l.2 = y)
    (Φ : (Link4D N → SU2Group) → ℝ) (hΦ : Continuous Φ)
    (hinv : ∀ (h : SU2Group) (U : Link4D N → SU2Group),
      Φ (gaugeTransform4D (Function.update (1 : Site4D N → SU2Group) y h) U) = Φ U)
    (κ : SU2Group → ℝ) (hκ : Continuous κ)
    (hκ1 : ∫ g : SU2Group, κ g ∂(probHaar SU2Group) = 1) :
    ∫ U, Φ U * κ (U l) ∂(linkHaar4D SU2Group N) = ∫ U, Φ U ∂(linkHaar4D SU2Group N) := by
  have key : ∀ h : SU2Group, ∫ U, Φ U * κ (U l) ∂(linkHaar4D SU2Group N) =
      ∫ U, Φ U * κ (U l * h⁻¹) ∂(linkHaar4D SU2Group N) := by
    intro h
    have mp := gauge_measurePreserving (N := N) (Function.update (1 : Site4D N → SU2Group) y h)
    have hc : Continuous fun U : Link4D N → SU2Group ↦ Φ U * κ (U l) :=
      hΦ.mul (hκ.comp (continuous_apply l))
    calc ∫ U, Φ U * κ (U l) ∂(linkHaar4D SU2Group N)
        = ∫ U, Φ U * κ (U l) ∂(Measure.map
            (gaugeTransform4D (Function.update (1 : Site4D N → SU2Group) y h))
            (linkHaar4D SU2Group N)) := by rw [mp.map_eq]
      _ = ∫ U, Φ (gaugeTransform4D (Function.update (1 : Site4D N → SU2Group) y h) U) *
            κ (gaugeTransform4D (Function.update (1 : Site4D N → SU2Group) y h) U l)
            ∂(linkHaar4D SU2Group N) :=
          MeasureTheory.integral_map mp.measurable.aemeasurable hc.aestronglyMeasurable
      _ = ∫ U, Φ U * κ (U l * h⁻¹) ∂(linkHaar4D SU2Group N) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
          change Φ (gaugeTransform4D (Function.update (1 : Site4D N → SU2Group) y h) U) *
            κ (gaugeTransform4D (Function.update (1 : Site4D N → SU2Group) y h) U l) =
            Φ U * κ (U l * h⁻¹)
          rw [hinv, gauge_single_into y h U l hsrc htgt]
  have hinner : ∀ a : SU2Group, ∫ h : SU2Group, κ (a * h⁻¹) ∂(probHaar SU2Group) = 1 := by
    intro a
    have e1 : ∫ h : SU2Group, κ (a * h⁻¹) ∂(probHaar SU2Group) =
        ∫ h : SU2Group, κ (a * h) ∂(probHaar SU2Group) :=
      MeasureTheory.integral_inv_eq_self (fun h : SU2Group ↦ κ (a * h)) (probHaar SU2Group)
    rw [e1, MeasureTheory.integral_mul_left_eq_self (fun h : SU2Group ↦ κ h) a, hκ1]
  have hjoint : Continuous (Function.uncurry fun (h : SU2Group) (U : Link4D N → SU2Group) ↦
      Φ U * κ (U l * h⁻¹)) := by
    refine (hΦ.comp continuous_snd).mul (hκ.comp ?_)
    exact ((continuous_apply l).comp continuous_snd).mul continuous_fst.inv
  have hint : Integrable (Function.uncurry fun (h : SU2Group) (U : Link4D N → SU2Group) ↦
      Φ U * κ (U l * h⁻¹)) ((probHaar SU2Group).prod (linkHaar4D SU2Group N)) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ U, Φ U * κ (U l) ∂(linkHaar4D SU2Group N)
      = ∫ h : SU2Group, (∫ U, Φ U * κ (U l) ∂(linkHaar4D SU2Group N)) ∂(probHaar SU2Group) := by
        rw [MeasureTheory.integral_const]
        simp
    _ = ∫ h : SU2Group, (∫ U, Φ U * κ (U l * h⁻¹) ∂(linkHaar4D SU2Group N))
          ∂(probHaar SU2Group) := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
        exact key h
    _ = ∫ U, (∫ h : SU2Group, Φ U * κ (U l * h⁻¹) ∂(probHaar SU2Group))
          ∂(linkHaar4D SU2Group N) := MeasureTheory.integral_integral_swap hint
    _ = ∫ U, Φ U ∂(linkHaar4D SU2Group N) := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        change ∫ h : SU2Group, Φ U * κ (U l * h⁻¹) ∂(probHaar SU2Group) = Φ U
        rw [MeasureTheory.integral_const_mul, hinner, mul_one]

/-- Smearing along a ranked family of links: one normalised density for each site of `A`,
    on a link into that site from a site of smaller rank. -/
theorem smear (lk : Site4D N → Link4D N) (rk : Site4D N → ℕ)
    (F : (Link4D N → SU2Group) → ℝ) (hF : Continuous F)
    (hFinv : ∀ (g : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      F (gaugeTransform4D g U) = F U)
    (κ : SU2Group → ℝ) (hκ : Continuous κ)
    (hκ1 : ∫ g : SU2Group, κ g ∂(probHaar SU2Group) = 1) :
    ∀ (n : ℕ) (A : Finset (Site4D N)), A.card = n →
      (∀ y ∈ A, shiftSite4D (lk y).1 (lk y).2 = y ∧ rk (lk y).1 < rk y) →
      ∫ U, F U * ∏ y ∈ A, κ (U (lk y)) ∂(linkHaar4D SU2Group N) =
        ∫ U, F U ∂(linkHaar4D SU2Group N) := by
  intro n
  induction n with
  | zero =>
    intro A hA _
    have hA0 : A = ∅ := Finset.card_eq_zero.mp hA
    subst hA0
    simp
  | succ n ih =>
    intro A hA hprop
    have hne : A.Nonempty := by
      rw [← Finset.card_pos, hA]; exact Nat.succ_pos n
    obtain ⟨y, hyA, hymax⟩ := Finset.exists_max_image A rk hne
    obtain ⟨hytgt, hyrk⟩ := hprop y hyA
    have hysrc : (lk y).1 ≠ y := by
      intro h
      rw [h] at hyrk
      exact lt_irrefl _ hyrk
    have hsplit : ∀ U : Link4D N → SU2Group,
        F U * ∏ z ∈ A, κ (U (lk z)) =
          (F U * ∏ z ∈ A.erase y, κ (U (lk z))) * κ (U (lk y)) := by
      intro U
      rw [← Finset.mul_prod_erase A (fun z ↦ κ (U (lk z))) hyA]
      ring
    have hΦc : Continuous fun U : Link4D N → SU2Group ↦
        F U * ∏ z ∈ A.erase y, κ (U (lk z)) :=
      hF.mul (continuous_finsetProd _ fun z _ ↦ hκ.comp (continuous_apply (lk z)))
    have hΦinv : ∀ (h : SU2Group) (U : Link4D N → SU2Group),
        F (gaugeTransform4D (Function.update (1 : Site4D N → SU2Group) y h) U) *
          ∏ z ∈ A.erase y,
            κ (gaugeTransform4D (Function.update (1 : Site4D N → SU2Group) y h) U (lk z)) =
        F U * ∏ z ∈ A.erase y, κ (U (lk z)) := by
      intro h U
      rw [hFinv]
      congr 1
      refine Finset.prod_congr rfl fun z hz ↦ ?_
      have hzA : z ∈ A := Finset.mem_of_mem_erase hz
      have hzy : z ≠ y := Finset.ne_of_mem_erase hz
      obtain ⟨hztgt, hzrk⟩ := hprop z hzA
      have h1 : (lk z).1 ≠ y := by
        intro hh
        have := hymax z hzA
        rw [hh] at hzrk
        omega
      have h2 : shiftSite4D (lk z).1 (lk z).2 ≠ y := by
        rw [hztgt]; exact hzy
      rw [gauge_single_other y h U (lk z) h1 h2]
    have hstep := one_site_smear y (lk y) hysrc hytgt
      (fun U ↦ F U * ∏ z ∈ A.erase y, κ (U (lk z))) hΦc hΦinv κ hκ hκ1
    have hcard : (A.erase y).card = n := by
      rw [Finset.card_erase_of_mem hyA, hA]; rfl
    have hprop' : ∀ z ∈ A.erase y,
        shiftSite4D (lk z).1 (lk z).2 = z ∧ rk (lk z).1 < rk z :=
      fun z hz ↦ hprop z (Finset.mem_of_mem_erase hz)
    calc ∫ U, F U * ∏ z ∈ A, κ (U (lk z)) ∂(linkHaar4D SU2Group N)
        = ∫ U, (F U * ∏ z ∈ A.erase y, κ (U (lk z))) * κ (U (lk y))
            ∂(linkHaar4D SU2Group N) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
          exact hsplit U
      _ = ∫ U, F U * ∏ z ∈ A.erase y, κ (U (lk z)) ∂(linkHaar4D SU2Group N) := hstep
      _ = ∫ U, F U ∂(linkHaar4D SU2Group N) := ih (A.erase y) hcard hprop'

end Part4

/-! ## Part 5. Lattice geometry and the pointwise bound -/

section Part5

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Ekpyrosis
open MeasureTheory Real

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma zmod_pred_val {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) : (a - 1).val + 1 = a.val := by
  rcases zmod_add_one_val_cases (a - 1) with ⟨_, h⟩ | ⟨_, h⟩
  · rw [sub_add_cancel] at h
    exact h.symm
  · rw [sub_add_cancel] at h
    exact absurd ((ZMod.val_eq_zero a).mp h) ha

/-- The rank of a site: the sum of its coordinates. -/
def rk (y : Site4D N) : ℕ := ∑ μ : Fin 4, (y μ).val

/-- A direction in which the site has a nonzero coordinate (junk at the origin). -/
noncomputable def dirOf (y : Site4D N) : Fin 4 :=
  if h : ∃ μ, y μ ≠ 0 then Classical.choose h else 0

lemma dirOf_spec {y : Site4D N} (hy : y ≠ 0) : y (dirOf y) ≠ 0 := by
  have h : ∃ μ, y μ ≠ 0 := by
    by_contra hcon
    exact hy (funext fun μ ↦ by
      by_contra hμ
      exact hcon ⟨μ, hμ⟩)
  unfold dirOf
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- The tree link into `y`: from the site one step below `y` in the direction `dirOf y`. -/
noncomputable def lk (y : Site4D N) : Link4D N :=
  (Function.update y (dirOf y) (y (dirOf y) - 1), dirOf y)

lemma lk_fst_dir (y : Site4D N) : (lk y).1 (dirOf y) = y (dirOf y) - 1 := by
  unfold lk
  simp

lemma lk_fst_other (y : Site4D N) {ν : Fin 4} (h : ν ≠ dirOf y) : (lk y).1 ν = y ν := by
  unfold lk
  simp [Function.update_of_ne h]

lemma lk_target (y : Site4D N) : shiftSite4D (lk y).1 (lk y).2 = y := by
  unfold lk shiftSite4D
  simp

lemma rk_lk_lt {y : Site4D N} (hy : y ≠ 0) : rk (lk y).1 < rk y := by
  have hpred := zmod_pred_val (dirOf_spec hy)
  unfold rk
  apply Finset.sum_lt_sum
  · intro ν _
    by_cases h : ν = dirOf y
    · subst h
      rw [lk_fst_dir]
      omega
    · rw [lk_fst_other y h]
  · refine ⟨dirOf y, Finset.mem_univ _, ?_⟩
    rw [lk_fst_dir]
    omega

/-- A link wraps around the torus in its own direction (a seam link). -/
def wraps (e : Link4D N) : Prop := (e.1 e.2).val + 1 = N e.2

lemma not_wraps_lk {y : Site4D N} (hy : y ≠ 0) : ¬ wraps (lk y) := by
  have hpred := zmod_pred_val (dirOf_spec hy)
  have hlt : (y (dirOf y)).val < N (dirOf y) := ZMod.val_lt _
  have hfst := lk_fst_dir y
  intro hw
  have hw' : ((lk y).1 (dirOf y)).val + 1 = N (dirOf y) := hw
  rw [hfst] at hw'
  omega

/-- The site all of whose coordinates are maximal. -/
def wsite : Site4D N := fun ν ↦ ((N ν - 1 : ℕ) : ZMod (N ν))

lemma wraps_wsite (μ : Fin 4) : wraps ((wsite : Site4D N), μ) := by
  have hpos : 0 < N μ := Nat.pos_of_ne_zero (NeZero.ne (N μ))
  have hval : ((wsite : Site4D N) μ).val = N μ - 1 := by
    unfold wsite
    exact ZMod.val_natCast_of_lt (by omega)
  change ((wsite : Site4D N) μ).val + 1 = N μ
  omega

/-- The set of sites carrying a tree link: all sites but the origin. -/
noncomputable def treeSites : Finset (Site4D N) := Finset.univ.erase 0

lemma ne_zero_of_mem_treeSites {y : Site4D N} (hy : y ∈ treeSites) : y ≠ 0 := by
  unfold treeSites at hy
  exact Finset.ne_of_mem_erase hy

lemma card_treeSites :
    (treeSites : Finset (Site4D N)).card = Fintype.card (Site4D N) - 1 := by
  unfold treeSites
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

lemma lk_injOn : ∀ y ∈ (treeSites : Finset (Site4D N)), ∀ z ∈ (treeSites : Finset (Site4D N)),
    lk y = lk z → y = z := by
  intro y _ z _ h
  rw [← lk_target y, ← lk_target z, h]

/-! ### The flat diagonal background -/

lemma Dmat_entry00 (a : ℝ) : (Dmat a).1.1 0 0 = Complex.exp (a * Complex.I) := by
  unfold Dmat
  simp [su2OfPair_val]

lemma Dmat_entry10 (a : ℝ) : (Dmat a).1.1 1 0 = 0 := by
  unfold Dmat
  simp [su2OfPair_val]

lemma su2_mul_entry10 (g h : SU2Group) :
    (g * h).1.1 1 0 = g.1.1 1 0 * h.1.1 0 0 + g.1.1 1 1 * h.1.1 1 0 := by
  rw [su2_coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma Dmat_comm (a b : ℝ) : Dmat a * Dmat b = Dmat b * Dmat a := by
  rw [su2_eq_iff_col0]
  refine ⟨?_, ?_⟩
  · simp only [su2_mul_entry00, Dmat_entry00, Dmat_entry10]
    ring
  · simp only [su2_mul_entry10, Dmat_entry10]
    ring

/-- The commuting quadruple of diagonal elements with angles `α`. -/
noncomputable def Om (α : Fin 4 → ℝ) : CommQuad4D SU2Group :=
  ⟨fun μ ↦ Dmat (α μ), fun μ ν ↦ Dmat_comm (α μ) (α ν)⟩

/-- The flat background connection: `Dmat (α μ)` on the seam links of direction `μ`, `1` elsewhere. -/
noncomputable def cc (α : Fin 4 → ℝ) : Link4D N → SU2Group := cutConn (Om α)

lemma cc_wraps (α : Fin 4 → ℝ) {e : Link4D N} (h : wraps e) : cc α e = Dmat (α e.2) := by
  have h' : (e.1 e.2).val + 1 = N e.2 := h
  unfold cc cutConn
  rw [ite_eq_left h']
  rfl

lemma cc_not_wraps (α : Fin 4 → ℝ) {e : Link4D N} (h : ¬ wraps e) : cc α e = 1 := by
  have h' : ¬ (e.1 e.2).val + 1 = N e.2 := h
  unfold cc cutConn
  rw [ite_eq_right h']

lemma cc_flat (α : Fin 4 → ℝ) (p : Plaquette4D N) :
    plaquetteHolonomy4D (cc (N := N) α) p = 1 :=
  (mem_flatConfig4D_iff_plaquetteHolonomy_one (cc (N := N) α)).mp
    (fun x μ ν ↦ cutConn_is_flat (Om α) x μ ν) p

/-- The four links of a plaquette, in the order of its holonomy. -/
def pl (p : Plaquette4D N) : Fin 4 → Link4D N :=
  ![(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2),
    (shiftSite4D p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)]

/-- The plaquette bound around the flat background. -/
theorem rho_hol_le (α : Fin 4 → ℝ) (U : Link4D N → SU2Group) (p : Plaquette4D N) :
    rho (plaquetteHolonomy4D U p) ≤
      4 * ∑ i : Fin 4, rho (U (pl p i) * (cc α (pl p i))⁻¹) := by
  have hflat : cc α (p.1, p.2.1.1) * cc α (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
      (cc α (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (cc α (p.1, p.2.1.2))⁻¹ = 1 := cc_flat α p
  have h := rho_plaquette_le
    (U (p.1, p.2.1.1) * (cc α (p.1, p.2.1.1))⁻¹)
    (U (shiftSite4D p.1 p.2.1.1, p.2.1.2) * (cc α (shiftSite4D p.1 p.2.1.1, p.2.1.2))⁻¹)
    (U (shiftSite4D p.1 p.2.1.2, p.2.1.1) * (cc α (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
    (U (p.1, p.2.1.2) * (cc α (p.1, p.2.1.2))⁻¹)
    (cc α (p.1, p.2.1.1)) (cc α (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    (cc α (shiftSite4D p.1 p.2.1.2, p.2.1.1)) (cc α (p.1, p.2.1.2)) hflat
  simp only [inv_mul_cancel_right] at h
  rw [Fin.sum_univ_four]
  exact h

/-- The sum of the link defects around all plaquettes. -/
noncomputable def Rsum (α : Fin 4 → ℝ) (U : Link4D N → SU2Group) : ℝ :=
  ∑ p : Plaquette4D N, ∑ i : Fin 4, rho (U (pl p i) * (cc α (pl p i))⁻¹)

lemma charPlaq_eq_two_sub_rho (g : SU2Group) :
    charPlaq SU2Group su2FundRep g = 2 - rho g := by
  unfold rho
  ring

lemma action_eq (β : ℝ) (U : Link4D N → SU2Group) :
    wilsonAction4D (charPlaq SU2Group su2FundRep) β U =
      β * (2 * (Fintype.card (Plaquette4D N) : ℝ) -
        ∑ p : Plaquette4D N, rho (plaquetteHolonomy4D U p)) := by
  unfold wilsonAction4D
  congr 1
  rw [Finset.sum_congr rfl (fun p _ ↦ charPlaq_eq_two_sub_rho (plaquetteHolonomy4D U p)),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The Boltzmann weight from below, around the flat background of angles `α`. -/
theorem boltzmann_lower {β : ℝ} (hβ : 0 ≤ β) (α : Fin 4 → ℝ) (U : Link4D N → SU2Group) :
    Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) * (1 - 4 * β * Rsum α U) ≤
      wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U := by
  unfold wilsonBoltzmann4D
  rw [action_eq]
  have hR : ∑ p : Plaquette4D N, rho (plaquetteHolonomy4D U p) ≤ 4 * Rsum α U := by
    unfold Rsum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ ↦ rho_hol_le α U p
  set R := ∑ p : Plaquette4D N, rho (plaquetteHolonomy4D U p) with hRdef
  set P : ℝ := (Fintype.card (Plaquette4D N) : ℝ) with hPdef
  have hexp : Real.exp (β * (2 * P - R)) = Real.exp (2 * β * P) * Real.exp (-(β * R)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  have h1 : 1 - β * R ≤ Real.exp (-(β * R)) := by
    have := Real.add_one_le_exp (-(β * R))
    linarith
  have h2 : 1 - 4 * β * Rsum α U ≤ 1 - β * R := by
    have := mul_le_mul_of_nonneg_left hR hβ
    linarith
  exact mul_le_mul_of_nonneg_left (le_trans h2 h1) (Real.exp_pos _).le

/-- The Boltzmann weight from above. -/
theorem boltzmann_upper {β : ℝ} (hβ : 0 ≤ β) (U : Link4D N → SU2Group) :
    wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U ≤
      Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) := by
  unfold wilsonBoltzmann4D
  rw [action_eq]
  apply Real.exp_le_exp.mpr
  have hR : 0 ≤ ∑ p : Plaquette4D N, rho (plaquetteHolonomy4D U p) :=
    Finset.sum_nonneg fun p _ ↦ rho_nonneg _
  have := mul_le_mul_of_nonneg_left hR hβ
  nlinarith

end Part5

/-! ## Part 6. The product integrals -/

section Part6

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Ekpyrosis
open MeasureTheory Real

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The single-link weight around the background element `c`. -/
noncomputable def kw (γ : ℝ) (c g : SU2Group) : ℝ := Real.exp (-γ * rho (g * c⁻¹))

/-- The single-link weight times the defect. -/
noncomputable def mw (γ : ℝ) (c g : SU2Group) : ℝ := rho (g * c⁻¹) * kw γ c g

lemma kw_pos (γ : ℝ) (c g : SU2Group) : 0 < kw γ c g := Real.exp_pos _

lemma kw_le_one {γ : ℝ} (hγ : 0 ≤ γ) (c g : SU2Group) : kw γ c g ≤ 1 := by
  unfold kw
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  have := mul_nonneg hγ (rho_nonneg (g * c⁻¹))
  linarith

lemma continuous_kw (γ : ℝ) (c : SU2Group) : Continuous (kw γ c) := by
  unfold kw
  exact Real.continuous_exp.comp (continuous_const.mul
    (continuous_rho.comp (continuous_id.mul continuous_const)))

lemma int_kw (γ : ℝ) (c : SU2Group) :
    ∫ g : SU2Group, kw γ c g ∂(probHaar SU2Group) = Jint γ := by
  unfold kw Jint
  exact MeasureTheory.integral_mul_right_eq_self
    (fun g : SU2Group ↦ Real.exp (-γ * rho g)) c⁻¹

lemma int_mw (γ : ℝ) (c : SU2Group) :
    ∫ g : SU2Group, mw γ c g ∂(probHaar SU2Group) = Mint γ := by
  unfold mw kw Mint
  exact MeasureTheory.integral_mul_right_eq_self
    (fun g : SU2Group ↦ rho g * Real.exp (-γ * rho g)) c⁻¹

/-- The weight of all links around the flat background of angles `α`. -/
noncomputable def Gw (γ : ℝ) (α : Fin 4 → ℝ) (U : Link4D N → SU2Group) : ℝ :=
  ∏ l : Link4D N, kw γ (cc α l) (U l)

lemma Gw_nonneg (γ : ℝ) (α : Fin 4 → ℝ) (U : Link4D N → SU2Group) : 0 ≤ Gw γ α U :=
  Finset.prod_nonneg fun l _ ↦ (kw_pos γ _ _).le

lemma Gw_le_one {γ : ℝ} (hγ : 0 ≤ γ) (α : Fin 4 → ℝ) (U : Link4D N → SU2Group) :
    Gw γ α U ≤ 1 :=
  Finset.prod_le_one₀ (fun l _ ↦ (kw_pos γ _ _).le) (fun l _ ↦ kw_le_one hγ _ _)

lemma continuous_Gw (γ : ℝ) (α : Fin 4 → ℝ) : Continuous (Gw (N := N) γ α) := by
  unfold Gw
  exact continuous_finsetProd _ fun l _ ↦ (continuous_kw γ (cc α l)).comp (continuous_apply l)

lemma continuous_rterm (α : Fin 4 → ℝ) (l : Link4D N) :
    Continuous fun U : Link4D N → SU2Group ↦ rho (U l * (cc α l)⁻¹) :=
  continuous_rho.comp ((continuous_apply l).mul continuous_const)

lemma continuous_Rsum (α : Fin 4 → ℝ) : Continuous (Rsum (N := N) α) := by
  unfold Rsum
  exact continuous_finsetSum _ fun p _ ↦
    continuous_finsetSum _ fun i _ ↦ continuous_rterm α (pl p i)

theorem integral_Gw (γ : ℝ) (α : Fin 4 → ℝ) :
    ∫ U, Gw γ α U ∂(linkHaar4D SU2Group N) = Jint γ ^ Fintype.card (Link4D N) := by
  unfold Gw linkHaar4D
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun (l : Link4D N) (g : SU2Group) ↦ kw γ (cc α l) g)]
  simp only [int_kw]
  rw [Finset.prod_const, Finset.card_univ]

theorem integral_rho_Gw (γ : ℝ) (α : Fin 4 → ℝ) (l0 : Link4D N) :
    ∫ U, rho (U l0 * (cc α l0)⁻¹) * Gw γ α U ∂(linkHaar4D SU2Group N) =
      Mint γ * Jint γ ^ (Fintype.card (Link4D N) - 1) := by
  have hpt : ∀ U : Link4D N → SU2Group, rho (U l0 * (cc α l0)⁻¹) * Gw γ α U =
      ∏ l : Link4D N,
        Function.update (fun l ↦ kw γ (cc α l)) l0 (mw γ (cc α l0)) l (U l) := by
    intro U
    unfold Gw
    rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ kw γ (cc α l) (U l)) (Finset.mem_univ l0),
      ← Finset.mul_prod_erase Finset.univ
        (fun l ↦ Function.update (fun l ↦ kw γ (cc α l)) l0 (mw γ (cc α l0)) l (U l))
        (Finset.mem_univ l0)]
    have hrest : ∏ l ∈ Finset.univ.erase l0,
        Function.update (fun l ↦ kw γ (cc α l)) l0 (mw γ (cc α l0)) l (U l) =
        ∏ l ∈ Finset.univ.erase l0, kw γ (cc α l) (U l) := by
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [hrest, Function.update_self]
    have hm : mw γ (cc α l0) (U l0) = rho (U l0 * (cc α l0)⁻¹) * kw γ (cc α l0) (U l0) := rfl
    rw [hm]
    ring
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
  unfold linkHaar4D
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (Function.update (fun l ↦ kw γ (cc α l)) l0 (mw γ (cc α l0)))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l0), Function.update_self, int_mw]
  have hrest : ∏ l ∈ Finset.univ.erase l0, ∫ g : SU2Group,
      Function.update (fun l ↦ kw γ (cc α l)) l0 (mw γ (cc α l0)) l g ∂(probHaar SU2Group) =
      ∏ l ∈ Finset.univ.erase l0, Jint γ := by
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    exact int_kw γ (cc α l)
  rw [hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l0), Finset.card_univ]

theorem integral_Rsum_Gw (γ : ℝ) (α : Fin 4 → ℝ) :
    ∫ U, Rsum α U * Gw γ α U ∂(linkHaar4D SU2Group N) =
      (Fintype.card (Plaquette4D N) : ℝ) *
        (4 * (Mint γ * Jint γ ^ (Fintype.card (Link4D N) - 1))) := by
  have hI : ∀ l : Link4D N, Integrable
      (fun U : Link4D N → SU2Group ↦ rho (U l * (cc α l)⁻¹) * Gw γ α U)
      (linkHaar4D SU2Group N) := fun l ↦
    integrable_continuous_linkHaar4D SU2Group ((continuous_rterm α l).mul (continuous_Gw γ α))
  have hexp : ∀ U : Link4D N → SU2Group, Rsum α U * Gw γ α U =
      ∑ p : Plaquette4D N, ∑ i : Fin 4,
        rho (U (pl p i) * (cc α (pl p i))⁻¹) * Gw γ α U := by
    intro U
    unfold Rsum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hexp)]
  rw [MeasureTheory.integral_finsetSum (Finset.univ : Finset (Plaquette4D N))
    (fun p _ ↦ MeasureTheory.integrable_finsetSum (Finset.univ : Finset (Fin 4))
      (fun i _ ↦ hI (pl p i)))]
  have hp : ∀ p : Plaquette4D N,
      ∫ U, ∑ i : Fin 4, rho (U (pl p i) * (cc α (pl p i))⁻¹) * Gw γ α U
        ∂(linkHaar4D SU2Group N) =
      4 * (Mint γ * Jint γ ^ (Fintype.card (Link4D N) - 1)) := by
    intro p
    rw [MeasureTheory.integral_finsetSum (Finset.univ : Finset (Fin 4))
      (fun i _ ↦ hI (pl p i))]
    rw [Finset.sum_congr rfl (fun i _ ↦ integral_rho_Gw γ α (pl p i)), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [Finset.sum_congr rfl (fun p _ ↦ hp p), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The lower bound for every fixed set of angles. -/
theorem per_alpha_lower {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) (α : Fin 4 → ℝ) :
    Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) *
      (Jint γ ^ Fintype.card (Link4D N) -
        16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
          (Mint γ * Jint γ ^ (Fintype.card (Link4D N) - 1))) ≤
    ∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ α U
      ∂(linkHaar4D SU2Group N) := by
  have hGc := continuous_Gw (N := N) γ α
  have hRc := continuous_Rsum (N := N) α
  have hFc : Continuous
      (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β : (Link4D N → SU2Group) → ℝ) :=
    continuous_wilsonBoltzmann4D SU2Group (continuous_charPlaq SU2Group su2FundRep) β
  have hGI : Integrable (fun U : Link4D N → SU2Group ↦ Gw γ α U) (linkHaar4D SU2Group N) :=
    integrable_continuous_linkHaar4D SU2Group hGc
  have hRGI : Integrable (fun U : Link4D N → SU2Group ↦ Rsum α U * Gw γ α U)
      (linkHaar4D SU2Group N) :=
    integrable_continuous_linkHaar4D SU2Group (hRc.mul hGc)
  set P : ℝ := (Fintype.card (Plaquette4D N) : ℝ) with hPdef
  have hpt : ∀ U : Link4D N → SU2Group,
      Real.exp (2 * β * P) * (Gw γ α U - 4 * β * (Rsum α U * Gw γ α U)) ≤
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ α U := by
    intro U
    have h := mul_le_mul_of_nonneg_right (boltzmann_lower hβ α U) (Gw_nonneg γ α U)
    calc Real.exp (2 * β * P) * (Gw γ α U - 4 * β * (Rsum α U * Gw γ α U))
        = Real.exp (2 * β * P) * (1 - 4 * β * Rsum α U) * Gw γ α U := by ring
      _ ≤ wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ α U := h
  have hLc : Continuous fun U : Link4D N → SU2Group ↦
      Real.exp (2 * β * P) * (Gw γ α U - 4 * β * (Rsum α U * Gw γ α U)) :=
    continuous_const.mul (hGc.sub (continuous_const.mul (hRc.mul hGc)))
  calc Real.exp (2 * β * P) * (Jint γ ^ Fintype.card (Link4D N) -
        16 * β * P * (Mint γ * Jint γ ^ (Fintype.card (Link4D N) - 1)))
      = Real.exp (2 * β * P) * ((∫ U, Gw γ α U ∂(linkHaar4D SU2Group N)) -
          4 * β * ∫ U, Rsum α U * Gw γ α U ∂(linkHaar4D SU2Group N)) := by
        rw [integral_Gw, integral_Rsum_Gw]
        ring
    _ = ∫ U, Real.exp (2 * β * P) * (Gw γ α U - 4 * β * (Rsum α U * Gw γ α U))
          ∂(linkHaar4D SU2Group N) := by
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub hGI (hRGI.const_mul (4 * β)),
          MeasureTheory.integral_const_mul]
    _ ≤ ∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ α U
          ∂(linkHaar4D SU2Group N) :=
        MeasureTheory.integral_mono (integrable_continuous_linkHaar4D SU2Group hLc)
          (integrable_continuous_linkHaar4D SU2Group (hFc.mul hGc)) hpt

end Part6

/-! ## Part 7. The average over the four angles -/

section Part7

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Ekpyrosis
open MeasureTheory Real

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma continuous_entry (i j : Fin 2) : Continuous fun g : SU2Group ↦ g.1.1 i j := by
  have h : Continuous fun g : SU2Group ↦ (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact h.matrix_elem i j

lemma kw_cc_wraps (γ : ℝ) (α : Fin 4 → ℝ) {l : Link4D N} (h : wraps l) (g : SU2Group) :
    kw γ (cc α l) g = Real.exp (-γ * (2 - 2 * ((g.1.1 0 0).re * Real.cos (α l.2) +
      (g.1.1 0 0).im * Real.sin (α l.2)))) := by
  unfold kw
  rw [cc_wraps α h, rho_mul_Dmat_inv]

lemma kw_cc_not_wraps (γ : ℝ) (α : Fin 4 → ℝ) {l : Link4D N} (h : ¬ wraps l) (g : SU2Group) :
    kw γ (cc α l) g = Real.exp (-γ * rho g) := by
  unfold kw
  rw [cc_not_wraps α h, inv_one, mul_one]

lemma continuous_circle_weight (γ : ℝ) (g : SU2Group) :
    Continuous fun a : ℝ ↦ Real.exp (-γ * rho (g * (Dmat a)⁻¹)) := by
  have hc : Continuous fun a : ℝ ↦ Real.exp (-γ * (2 - 2 * ((g.1.1 0 0).re * Real.cos a +
      (g.1.1 0 0).im * Real.sin a))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      (continuous_const.mul ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin)))))
  exact hc.congr fun a ↦ by rw [rho_mul_Dmat_inv]

/-- The weight is jointly continuous in the angles and the configuration. -/
lemma continuous_Gw_joint (γ : ℝ) :
    Continuous fun q : (Fin 4 → ℝ) × (Link4D N → SU2Group) ↦ Gw γ q.1 q.2 := by
  unfold Gw
  refine continuous_finsetProd _ fun l _ ↦ ?_
  by_cases h : wraps l
  · have hg : Continuous fun q : (Fin 4 → ℝ) × (Link4D N → SU2Group) ↦ ((q.2 l).1.1 0 0) :=
      (continuous_entry 0 0).comp ((continuous_apply l).comp continuous_snd)
    have ha : Continuous fun q : (Fin 4 → ℝ) × (Link4D N → SU2Group) ↦ q.1 l.2 :=
      (continuous_apply l.2).comp continuous_fst
    have hc : Continuous fun q : (Fin 4 → ℝ) × (Link4D N → SU2Group) ↦
        Real.exp (-γ * (2 - 2 * (((q.2 l).1.1 0 0).re * Real.cos (q.1 l.2) +
          ((q.2 l).1.1 0 0).im * Real.sin (q.1 l.2)))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (continuous_const.mul
        (((Complex.continuous_re.comp hg).mul (Real.continuous_cos.comp ha)).add
          ((Complex.continuous_im.comp hg).mul (Real.continuous_sin.comp ha))))))
    exact hc.congr fun q ↦ (kw_cc_wraps γ q.1 h (q.2 l)).symm
  · have hc : Continuous fun q : (Fin 4 → ℝ) × (Link4D N → SU2Group) ↦
        Real.exp (-γ * rho (q.2 l)) :=
      Real.continuous_exp.comp (continuous_const.mul
        (continuous_rho.comp ((continuous_apply l).comp continuous_snd)))
    exact hc.congr fun q ↦ (kw_cc_not_wraps γ q.1 h (q.2 l)).symm

/-- The measure of the four angles: Lebesgue measure on `(0, 2π]⁴`. -/
noncomputable def nuA : Measure (Fin 4 → ℝ) :=
  Measure.pi (fun _ : Fin 4 ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * π)))

instance instIsFiniteMeasureNuA : IsFiniteMeasure nuA := by
  unfold nuA
  infer_instance

lemma nuA_real_univ : nuA.real Set.univ = (2 * π) ^ 4 := by
  unfold nuA
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_univ]
  simp only [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- Pointwise in the angles: the weight is at most the tree part times the four seam factors. -/
theorem Gw_le {γ : ℝ} (hγ : 0 ≤ γ) (α : Fin 4 → ℝ) (U : Link4D N → SU2Group) :
    Gw γ α U ≤ (∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
      ∏ μ : Fin 4, Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat (α μ))⁻¹)) := by
  have hdisj : Disjoint ((treeSites : Finset (Site4D N)).image lk)
      ((Finset.univ : Finset (Fin 4)).image (fun μ : Fin 4 ↦ ((wsite : Site4D N), μ))) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨μ, _, hμ⟩ := Finset.mem_image.mp h2
    have hw : wraps (lk y) := by
      rw [← hμ]
      exact wraps_wsite μ
    exact not_wraps_lk (ne_zero_of_mem_treeSites hy) hw
  have hinj2 : ∀ μ ∈ (Finset.univ : Finset (Fin 4)), ∀ ν ∈ (Finset.univ : Finset (Fin 4)),
      ((wsite : Site4D N), μ) = ((wsite : Site4D N), ν) → μ = ν := by
    intro μ _ ν _ h
    exact (Prod.mk.inj h).2
  have hsplit : Gw γ α U =
      (∏ l ∈ Finset.univ \ ((treeSites : Finset (Site4D N)).image lk ∪
          (Finset.univ : Finset (Fin 4)).image (fun μ : Fin 4 ↦ ((wsite : Site4D N), μ))),
        kw γ (cc α l) (U l)) *
      ((∏ y ∈ (treeSites : Finset (Site4D N)), kw γ (cc α (lk y)) (U (lk y))) *
        ∏ μ : Fin 4, kw γ (cc α ((wsite : Site4D N), μ)) (U ((wsite : Site4D N), μ))) := by
    unfold Gw
    rw [← Finset.prod_sdiff (Finset.subset_univ
        ((treeSites : Finset (Site4D N)).image lk ∪
          (Finset.univ : Finset (Fin 4)).image (fun μ : Fin 4 ↦ ((wsite : Site4D N), μ)))),
      Finset.prod_union hdisj, Finset.prod_image lk_injOn, Finset.prod_image hinj2]
  have h1 : ∏ y ∈ (treeSites : Finset (Site4D N)), kw γ (cc α (lk y)) (U (lk y)) =
      ∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y))) :=
    Finset.prod_congr rfl fun y hy ↦
      kw_cc_not_wraps γ α (not_wraps_lk (ne_zero_of_mem_treeSites hy)) (U (lk y))
  have h2 : ∏ μ : Fin 4, kw γ (cc α ((wsite : Site4D N), μ)) (U ((wsite : Site4D N), μ)) =
      ∏ μ : Fin 4, Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat (α μ))⁻¹)) := by
    refine Finset.prod_congr rfl fun μ _ ↦ ?_
    unfold kw
    rw [cc_wraps α (wraps_wsite μ)]
  rw [hsplit, h1, h2]
  have hle1 : ∏ l ∈ Finset.univ \ ((treeSites : Finset (Site4D N)).image lk ∪
          (Finset.univ : Finset (Fin 4)).image (fun μ : Fin 4 ↦ ((wsite : Site4D N), μ))),
        kw γ (cc α l) (U l) ≤ 1 :=
    Finset.prod_le_one₀ (fun l _ ↦ (kw_pos γ _ _).le) (fun l _ ↦ kw_le_one hγ _ _)
  have hnn : 0 ≤ (∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
      ∏ μ : Fin 4, Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat (α μ))⁻¹)) :=
    mul_nonneg (Finset.prod_nonneg fun y _ ↦ (Real.exp_pos _).le)
      (Finset.prod_nonneg fun μ _ ↦ (Real.exp_pos _).le)
  calc (∏ l ∈ Finset.univ \ ((treeSites : Finset (Site4D N)).image lk ∪
          (Finset.univ : Finset (Fin 4)).image (fun μ : Fin 4 ↦ ((wsite : Site4D N), μ))),
        kw γ (cc α l) (U l)) *
      ((∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
        ∏ μ : Fin 4, Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat (α μ))⁻¹)))
      ≤ 1 * ((∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
        ∏ μ : Fin 4, Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat (α μ))⁻¹))) :=
        mul_le_mul_of_nonneg_right hle1 hnn
    _ = (∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
        ∏ μ : Fin 4, Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat (α μ))⁻¹)) :=
        one_mul _

/-- The average of the weight over the angles is at most the tree part times `B(γ)⁴`. -/
theorem int_alpha_Gw_le {γ : ℝ} (hγ : 0 < γ) (U : Link4D N → SU2Group) :
    ∫ α, Gw γ α U ∂nuA ≤
      (∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
        Bbound γ ^ 4 := by
  have hprod : ∫ α : Fin 4 → ℝ, ∏ μ : Fin 4,
      Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat (α μ))⁻¹)) ∂nuA =
      ∏ μ : Fin 4, ∫ a : ℝ, Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat a)⁻¹))
        ∂((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * π))) := by
    unfold nuA
    exact MeasureTheory.integral_fintype_prod_eq_prod
      (fun (μ : Fin 4) (a : ℝ) ↦
        Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat a)⁻¹)))
  have hfac : ∀ μ : Fin 4,
      ∫ a : ℝ, Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat a)⁻¹))
        ∂((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * π))) ≤ Bbound γ := by
    intro μ
    have h := circle_bound hγ (U ((wsite : Site4D N), μ))
    rw [intervalIntegral.integral_of_le (by positivity)] at h
    exact h
  have hfac0 : ∀ μ : Fin 4,
      0 ≤ ∫ a : ℝ, Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat a)⁻¹))
        ∂((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * π))) :=
    fun μ ↦ MeasureTheory.integral_nonneg fun a ↦ (Real.exp_pos _).le
  have hB : ∏ μ : Fin 4, ∫ a : ℝ, Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat a)⁻¹))
        ∂((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * π))) ≤ Bbound γ ^ 4 := by
    calc ∏ μ : Fin 4, ∫ a : ℝ, Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat a)⁻¹))
          ∂((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * π)))
        ≤ ∏ μ : Fin 4, Bbound γ :=
          Finset.prod_le_prod₀ (fun μ _ ↦ hfac0 μ) (fun μ _ ↦ hfac μ)
      _ = Bbound γ ^ 4 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hC0 : 0 ≤ ∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y))) :=
    Finset.prod_nonneg fun y _ ↦ (Real.exp_pos _).le
  have hInt : Integrable (fun α : Fin 4 → ℝ ↦ ∏ μ : Fin 4,
      Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat (α μ))⁻¹))) nuA := by
    unfold nuA
    exact MeasureTheory.Integrable.fintype_prod
      (f := fun (μ : Fin 4) (a : ℝ) ↦
        Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat a)⁻¹)))
      (fun μ ↦ (continuous_circle_weight γ (U ((wsite : Site4D N), μ))).integrableOn_Ioc)
  calc ∫ α, Gw γ α U ∂nuA
      ≤ ∫ α, (∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
          ∏ μ : Fin 4, Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat (α μ))⁻¹)) ∂nuA :=
        MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun α ↦ Gw_nonneg γ α U)
          (hInt.const_mul _)
          (Filter.Eventually.of_forall fun α ↦ Gw_le hγ.le α U)
    _ = (∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
          ∏ μ : Fin 4, ∫ a : ℝ, Real.exp (-γ * rho (U ((wsite : Site4D N), μ) * (Dmat a)⁻¹))
            ∂((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * π))) := by
        rw [MeasureTheory.integral_const_mul, hprod]
    _ ≤ (∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
          Bbound γ ^ 4 := mul_le_mul_of_nonneg_left hB hC0

/-- The lower bound of the per-angle integral. -/
noncomputable def LBc (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (β γ : ℝ) : ℝ :=
  Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) *
    (Jint γ ^ Fintype.card (Link4D N) -
      16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
        (Mint γ * Jint γ ^ (Fintype.card (Link4D N) - 1)))

/-- The main inequality: the angle average, Fubini, and the smearing over the tree. -/
theorem main_ineq {β : ℝ} (hβ : 0 ≤ β) {γ : ℝ} (hγ : 0 < γ) :
    (2 * π) ^ 4 * LBc N β γ ≤
      Bbound γ ^ 4 * (Jint γ ^ (treeSites : Finset (Site4D N)).card *
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N) := by
  classical
  have hFc : Continuous
      (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β : (Link4D N → SU2Group) → ℝ) :=
    continuous_wilsonBoltzmann4D SU2Group (continuous_charPlaq SU2Group su2FundRep) β
  have hF0 : ∀ U : Link4D N → SU2Group,
      0 ≤ wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U :=
    fun U ↦ (Real.exp_pos _).le
  have hJ := Jint_pos γ
  have hJc : Jint γ ^ (treeSites : Finset (Site4D N)).card ≠ 0 := pow_ne_zero _ hJ.ne'
  -- joint integrability
  have hΦc : Continuous fun q : (Fin 4 → ℝ) × (Link4D N → SU2Group) ↦
      wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β q.2 * Gw γ q.1 q.2 :=
    (hFc.comp continuous_snd).mul (continuous_Gw_joint γ)
  have hΦb : ∀ q : (Fin 4 → ℝ) × (Link4D N → SU2Group),
      ‖wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β q.2 * Gw γ q.1 q.2‖ ≤
        Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) := by
    intro q
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF0 q.2) (Gw_nonneg γ q.1 q.2))]
    calc wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β q.2 * Gw γ q.1 q.2
        ≤ Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) * 1 :=
          mul_le_mul (boltzmann_upper hβ q.2) (Gw_le_one hγ.le q.1 q.2)
            (Gw_nonneg γ q.1 q.2) (Real.exp_pos _).le
      _ = Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) := mul_one _
  have hΦi : Integrable (fun q : (Fin 4 → ℝ) × (Link4D N → SU2Group) ↦
      wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β q.2 * Gw γ q.1 q.2)
      (nuA.prod (linkHaar4D SU2Group N)) :=
    Integrable.mono' (integrable_const (Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ))))
      hΦc.aestronglyMeasurable (Filter.Eventually.of_forall hΦb)
  -- the constant under the angle integral
  have h12 : (2 * π) ^ 4 * LBc N β γ ≤
      ∫ α, (∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ α U
        ∂(linkHaar4D SU2Group N)) ∂nuA := by
    have hconst : ∫ α : Fin 4 → ℝ, LBc N β γ ∂nuA = (2 * π) ^ 4 * LBc N β γ := by
      rw [MeasureTheory.integral_const, nuA_real_univ, smul_eq_mul]
    rw [← hconst]
    exact MeasureTheory.integral_mono (integrable_const (LBc N β γ)) hΦi.integral_prod_left
      (fun α ↦ per_alpha_lower hβ γ α)
  -- Fubini
  have h3 : ∫ α, (∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ α U
        ∂(linkHaar4D SU2Group N)) ∂nuA =
      ∫ U, (∫ α, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ α U ∂nuA)
        ∂(linkHaar4D SU2Group N) :=
    MeasureTheory.integral_integral_swap
      (f := fun (α : Fin 4 → ℝ) (U : Link4D N → SU2Group) ↦
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ α U) hΦi
  -- the angle average
  have hTc : Continuous fun U : Link4D N → SU2Group ↦
      wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
        ((∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
          Bbound γ ^ 4) :=
    hFc.mul ((continuous_finsetProd _ fun y _ ↦ Real.continuous_exp.comp
      (continuous_const.mul (continuous_rho.comp (continuous_apply (lk y))))).mul
        continuous_const)
  have h4 : ∫ U, (∫ α, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ α U ∂nuA)
        ∂(linkHaar4D SU2Group N) ≤
      ∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
        ((∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
          Bbound γ ^ 4) ∂(linkHaar4D SU2Group N) := by
    refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun U ↦ ?_)
      (integrable_continuous_linkHaar4D SU2Group hTc) (Filter.Eventually.of_forall fun U ↦ ?_)
    · exact MeasureTheory.integral_nonneg fun α ↦ mul_nonneg (hF0 U) (Gw_nonneg γ α U)
    · change ∫ α, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ α U ∂nuA ≤
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          ((∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
            Bbound γ ^ 4)
      rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (int_alpha_Gw_le hγ U) (hF0 U)
  -- the smearing over the tree
  have hκc : Continuous fun g : SU2Group ↦ Real.exp (-γ * rho g) / Jint γ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_rho)).div_const _
  have hκ1 : ∫ g : SU2Group, Real.exp (-γ * rho g) / Jint γ ∂(probHaar SU2Group) = 1 := by
    rw [MeasureTheory.integral_div]
    exact div_self hJ.ne'
  have hsm := smear (N := N) lk rk
    (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β) hFc
    (fun g U ↦ wilsonBoltzmann4D_gauge_invariant (charPlaq SU2Group su2FundRep)
      (fun h u ↦ charPlaq_conj SU2Group su2FundRep h u) β g U)
    (fun g : SU2Group ↦ Real.exp (-γ * rho g) / Jint γ) hκc hκ1
    (treeSites : Finset (Site4D N)).card treeSites rfl
    (fun y hy ↦ ⟨lk_target y, rk_lk_lt (ne_zero_of_mem_treeSites hy)⟩)
  have h56 : ∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
        ((∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
          Bbound γ ^ 4) ∂(linkHaar4D SU2Group N) =
      Bbound γ ^ 4 * (Jint γ ^ (treeSites : Finset (Site4D N)).card *
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N) := by
    have hpt : ∀ U : Link4D N → SU2Group,
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          ((∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
            Bbound γ ^ 4) =
        (Bbound γ ^ 4 * Jint γ ^ (treeSites : Finset (Site4D N)).card) *
          (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
            ∏ y ∈ (treeSites : Finset (Site4D N)),
              (Real.exp (-γ * rho (U (lk y))) / Jint γ)) := by
      intro U
      rw [Finset.prod_div_distrib, Finset.prod_const]
      have hcancel := div_mul_cancel₀
        (∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) hJc
      linear_combination
        (-(wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Bbound γ ^ 4)) * hcancel
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      MeasureTheory.integral_const_mul, hsm]
    unfold wilsonPartition4D
    ring
  calc (2 * π) ^ 4 * LBc N β γ
      ≤ ∫ α, (∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ α U
        ∂(linkHaar4D SU2Group N)) ∂nuA := h12
    _ = ∫ U, (∫ α, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ α U ∂nuA)
        ∂(linkHaar4D SU2Group N) := h3
    _ ≤ ∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
        ((∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
          Bbound γ ^ 4) ∂(linkHaar4D SU2Group N) := h4
    _ = Bbound γ ^ 4 * (Jint γ ^ (treeSites : Finset (Site4D N)).card *
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N) := h56

/-- The count of links: tree links, three per site, and one more. -/
lemma card_link_eq :
    Fintype.card (Link4D N) =
      (treeSites : Finset (Site4D N)).card + 3 * Fintype.card (Site4D N) + 1 := by
  have hpos : 0 < Fintype.card (Site4D N) := Fintype.card_pos
  have h1 : Fintype.card (Link4D N) = 4 * Fintype.card (Site4D N) := by
    rw [card_link4D, card_site4D]
  rw [card_treeSites, h1]
  omega

/-- The lower bound of the partition function on any box. -/
theorem core_bound {β : ℝ} (hβ : 0 ≤ β) {γ : ℝ} (hγ : 0 < γ) :
    (2 * π) ^ 4 * (Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) *
      (Jint γ ^ (3 * Fintype.card (Site4D N)) *
        (Jint γ - 16 * β * (Fintype.card (Plaquette4D N) : ℝ) * Mint γ))) ≤
    Bbound γ ^ 4 * wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N := by
  have h := main_ineq (N := N) hβ hγ
  unfold LBc at h
  have hJ := Jint_pos γ
  have hc1 : Fintype.card (Link4D N) =
      (treeSites : Finset (Site4D N)).card + 3 * Fintype.card (Site4D N) + 1 := card_link_eq
  have hc2 : Fintype.card (Link4D N) - 1 =
      (treeSites : Finset (Site4D N)).card + 3 * Fintype.card (Site4D N) := by omega
  rw [hc2, hc1] at h
  have hJt : 0 < Jint γ ^ (treeSites : Finset (Site4D N)).card := pow_pos hJ _
  refine le_of_mul_le_mul_left ?_ hJt
  calc Jint γ ^ (treeSites : Finset (Site4D N)).card *
        ((2 * π) ^ 4 * (Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) *
          (Jint γ ^ (3 * Fintype.card (Site4D N)) *
            (Jint γ - 16 * β * (Fintype.card (Plaquette4D N) : ℝ) * Mint γ))))
      = (2 * π) ^ 4 * (Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) *
          (Jint γ ^ ((treeSites : Finset (Site4D N)).card + 3 * Fintype.card (Site4D N) + 1) -
            16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
              (Mint γ * Jint γ ^ ((treeSites : Finset (Site4D N)).card +
                3 * Fintype.card (Site4D N))))) := by ring
    _ ≤ Bbound γ ^ 4 * (Jint γ ^ (treeSites : Finset (Site4D N)).card *
          wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N) := h
    _ = Jint γ ^ (treeSites : Finset (Site4D N)).card *
          (Bbound γ ^ 4 * wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N) := by
        ring

end Part7

/-! ## Part 8. The numerics and the theorem -/

section Part8

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Ekpyrosis
open MeasureTheory Real

/-- Close a field identity: clear denominators, then normalise if anything is left. -/
local macro "fsr" : tactic => `(tactic| first | (field_simp; ring) | field_simp)

lemma Jint_eq (γ : ℝ) : Jint γ = Real.exp (-(2 * γ)) *
    ∫ g : SU2Group, Real.exp (γ * charPlaq SU2Group su2FundRep g) ∂(probHaar SU2Group) := by
  unfold Jint rho
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  change Real.exp (-γ * (2 - charPlaq SU2Group su2FundRep g)) =
    Real.exp (-(2 * γ)) * Real.exp (γ * charPlaq SU2Group su2FundRep g)
  rw [← Real.exp_add]
  congr 1
  ring

/-- The error term is at most half of the main term once `γ ≥ 552960 β P`. -/
theorem half_bound {γ β P : ℝ} (hγ : 1 ≤ γ) (hβ : 0 ≤ β) (hP : 0 ≤ P)
    (hK : 552960 * β * P ≤ γ) :
    1 / (144 * (γ * Real.sqrt γ)) ≤ Jint γ - 16 * β * P * Mint γ := by
  have hγ0 : 0 < γ := by linarith
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
  have hss : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0.le
  have hgs : 0 < γ * Real.sqrt γ := mul_pos hγ0 hs
  have hJ := Jint_lower hγ
  have hhalf0 : 0 < γ / 2 := by linarith
  have hJh := Jint_upper hhalf0
  have hsq : Real.sqrt γ / 2 ≤ Real.sqrt (γ / 2) := by
    rw [Real.le_sqrt' (by positivity)]
    nlinarith
  have hJh' : Jint (γ / 2) ≤ 120 / (γ * Real.sqrt γ) := by
    refine le_trans hJh ?_
    rw [div_le_div_iff₀ (by positivity) hgs]
    have := mul_le_mul_of_nonneg_left hsq hγ0.le
    linarith
  have hM := Mint_le hγ0
  have hM' : Mint γ ≤ 240 / (γ * (γ * Real.sqrt γ)) := by
    refine le_trans hM ?_
    have h2γ : 0 ≤ 2 / γ := by positivity
    calc 2 / γ * Jint (γ / 2) ≤ 2 / γ * (120 / (γ * Real.sqrt γ)) :=
          mul_le_mul_of_nonneg_left hJh' h2γ
      _ = 240 / (γ * (γ * Real.sqrt γ)) := by ring
  have hβP : 0 ≤ 16 * β * P := by positivity
  have hterm : 16 * β * P * Mint γ ≤ 1 / (144 * (γ * Real.sqrt γ)) := by
    calc 16 * β * P * Mint γ ≤ 16 * β * P * (240 / (γ * (γ * Real.sqrt γ))) :=
          mul_le_mul_of_nonneg_left hM' hβP
      _ = (3840 * β * P) / γ * (1 / (γ * Real.sqrt γ)) := by ring
      _ ≤ (1 / 144) * (1 / (γ * Real.sqrt γ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ hγ0]
          linarith
      _ = 1 / (144 * (γ * Real.sqrt γ)) := by ring
  have hJ2 : 2 * (1 / (144 * (γ * Real.sqrt γ))) = 1 / (72 * (γ * Real.sqrt γ)) := by ring
  linarith

lemma Bbound_pow_four {γ : ℝ} (hγ : 0 < γ) : Bbound γ ^ 4 = π ^ 6 / γ ^ 2 := by
  unfold Bbound
  have hpi := Real.pi_pos
  have hx : π / (4 * γ / π ^ 2) = π ^ 3 / (4 * γ) := by
    rw [div_div_eq_mul_div]
    ring
  have hx0 : 0 ≤ π ^ 3 / (4 * γ) := by positivity
  rw [hx]
  have h2 : Real.sqrt (π ^ 3 / (4 * γ)) ^ 2 = π ^ 3 / (4 * γ) := Real.sq_sqrt hx0
  calc (2 * Real.sqrt (π ^ 3 / (4 * γ))) ^ 4
      = 16 * (Real.sqrt (π ^ 3 / (4 * γ)) ^ 2) ^ 2 := by ring
    _ = 16 * (π ^ 3 / (4 * γ)) ^ 2 := by rw [h2]
    _ = π ^ 6 / γ ^ 2 := by ring

lemma card_site_half (L : ℕ) [NeZero L] :
    Fintype.card (Site4D (boxHalf4D L)) = 8 * L ^ 4 := by
  rw [card_site4D]
  simp [Fin.prod_univ_four, boxHalf4D]
  ring

/-- The Schur bound of the tree in the normalisation of `Jint`. -/
theorem schur_form (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) :
    wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) /
      (Real.exp (2 * β * (48 * (L : ℝ) ^ 4)) * Jint β ^ (24 * L ^ 4)) ≤
    Real.exp (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h := wilsonPartition4D_div_schur_le_exp_swapDefect4D (G := SU2Group) su2FundRep hβ hL
  have hI : ∫ g : SU2Group, Real.exp (β * charPlaq SU2Group su2FundRep g)
      ∂(probHaar SU2Group) = Real.exp (2 * β) * Jint β := by
    rw [Jint_eq, ← mul_assoc, ← Real.exp_add]
    simp
  have hpow : (Real.exp (2 * β) * Jint β) ^ (24 * L ^ 4) =
      Real.exp (((24 * L ^ 4 : ℕ) : ℝ) * (2 * β)) * Jint β ^ (24 * L ^ 4) := by
    rw [mul_pow, Real.exp_nat_mul]
  have hexp : Real.exp (24 * ((2 : ℕ) : ℝ) * (L : ℝ) ^ 4 * β) *
      Real.exp (((24 * L ^ 4 : ℕ) : ℝ) * (2 * β)) = Real.exp (2 * β * (48 * (L : ℝ) ^ 4)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hden : Real.exp (24 * ((2 : ℕ) : ℝ) * (L : ℝ) ^ 4 * β) *
      (∫ g : SU2Group, Real.exp (β * charPlaq SU2Group su2FundRep g)
        ∂(probHaar SU2Group)) ^ (24 * L ^ 4) =
      Real.exp (2 * β * (48 * (L : ℝ) ^ 4)) * Jint β ^ (24 * L ^ 4) := by
    rw [hI, hpow, ← hexp]
    ring
  rw [hden] at h
  exact h

/-- The swap defect grows at least like `log √β`: `exp(A(β, L)) ≥ c_L √β` for `β ≥ 1`. -/
theorem exp_swapDefect_ge {L : ℕ} (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 1 ≤ β →
      c * Real.sqrt β ≤
        Real.exp (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L) := by
  have : NeZero L := ⟨hL.ne'⟩
  have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL4 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hLr
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = 48 * (L : ℝ) ^ 4 := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hPdef]; linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 552960 * P := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hKdef]; linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨sK, hsKdef⟩ : ∃ sK : ℝ, sK = Real.sqrt K := ⟨_, rfl⟩
  have hsK : 0 < sK := by rw [hsKdef]; exact Real.sqrt_pos.mpr hK0
  obtain ⟨n, hndef⟩ : ∃ n : ℕ, n = 24 * L ^ 4 := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = 1 / (2160 * (K * sK)) := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hqdef]; positivity
  refine ⟨q ^ n * sK / 144, by positivity, ?_⟩
  intro β hβ1
  have hβ0 : 0 < β := by linarith
  obtain ⟨sβ, hsβdef⟩ : ∃ sβ : ℝ, sβ = Real.sqrt β := ⟨_, rfl⟩
  have hsβ : 0 < sβ := by rw [hsβdef]; exact Real.sqrt_pos.mpr hβ0
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = K * β := ⟨_, rfl⟩
  have hγ1 : 1 ≤ γ := by rw [hγdef]; exact one_le_mul_of_one_le_of_one_le hK1 hβ1
  have hγ0 : 0 < γ := by linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt γ := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.mpr hγ0
  have hs2 : s ^ 2 = γ := by rw [hsdef]; exact Real.sq_sqrt hγ0.le
  have hssK : s = sK * sβ := by
    rw [hsdef, hγdef, hsKdef, hsβdef]
    exact Real.sqrt_mul hK0.le β
  -- the two inputs: the lower bound of the partition function and the Schur bound
  have hcore := core_bound (N := boxHalf4D L) hβ0.le hγ0
  rw [card_plaquette4D_half L, card_site_half L] at hcore
  have h3V : 3 * (8 * L ^ 4) = n := by rw [hndef]; ring
  have hcastP : ((48 * L ^ 4 : ℕ) : ℝ) = P := by rw [hPdef]; push_cast; ring
  rw [h3V, hcastP] at hcore
  have hsch := schur_form L hβ0.le
  rw [← hPdef, ← hndef] at hsch
  -- the single-link bounds
  have hJγ : 1 / (72 * (γ * s)) ≤ Jint γ := by
    have h := Jint_lower hγ1
    rwa [← hsdef] at h
  have hJβ : Jint β ≤ 30 / (β * sβ) := by
    have h := Jint_upper hβ0
    rwa [← hsβdef] at h
  have hδ : 1 / (144 * (γ * s)) ≤ Jint γ - 16 * β * P * Mint γ := by
    have h := half_bound hγ1 hβ0.le (by linarith : (0 : ℝ) ≤ P)
      (by rw [hγdef, hKdef]; exact le_of_eq (by ring) : 552960 * β * P ≤ γ)
    rwa [← hsdef] at h
  have hB : Bbound γ ^ 4 = π ^ 6 / γ ^ 2 := Bbound_pow_four hγ0
  have hB0 : 0 < Bbound γ ^ 4 := by rw [hB]; positivity
  have hJβ0 : 0 < Jint β := Jint_pos β
  have hJγ0 : 0 < Jint γ := Jint_pos γ
  have hE : 0 < Real.exp (2 * β * P) := Real.exp_pos _
  -- the ratio of the single-link integrals
  have hqJ : q * Jint β ≤ Jint γ := by
    calc q * Jint β ≤ q * (30 / (β * sβ)) := mul_le_mul_of_nonneg_left hJβ hq.le
      _ = 1 / (72 * (γ * s)) := by rw [hqdef, hγdef, hssK]; ring
      _ ≤ Jint γ := hJγ
  have hpow : q ^ n * Jint β ^ n ≤ Jint γ ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hqJ n
  have h1 : (q ^ n * Jint β ^ n) * (1 / (144 * (γ * s))) ≤
      Jint γ ^ n * (Jint γ - 16 * β * P * Mint γ) :=
    mul_le_mul hpow hδ (by positivity) (by positivity)
  have hW : (2 * π) ^ 4 * (Real.exp (2 * β * P) *
        ((q ^ n * Jint β ^ n) * (1 / (144 * (γ * s))))) ≤
      (2 * π) ^ 4 * (Real.exp (2 * β * P) *
        (Jint γ ^ n * (Jint γ - 16 * β * P * Mint γ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hE.le) (by positivity)
  -- (2π)⁴ against B⁴
  have hπ : γ ^ 2 * Bbound γ ^ 4 ≤ (2 * π) ^ 4 := by
    have hcancel : γ ^ 2 * (π ^ 6 / γ ^ 2) = π ^ 6 := by fsr
    rw [hB, hcancel]
    have hpi4 : (0 : ℝ) ≤ π ^ 4 := by positivity
    have hpi2 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
    have := mul_le_mul_of_nonneg_left hpi2 hpi4
    nlinarith
  have hγs : γ ^ 2 * (1 / (144 * (γ * s))) = s / 144 := by
    rw [← hs2]
    fsr
  have hnn : 0 ≤ Real.exp (2 * β * P) *
      ((q ^ n * Jint β ^ n) * (1 / (144 * (γ * s)))) := by positivity
  have hmain : Bbound γ ^ 4 * (q ^ n * s / 144 * (Real.exp (2 * β * P) * Jint β ^ n)) ≤
      Bbound γ ^ 4 *
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) := by
    calc Bbound γ ^ 4 * (q ^ n * s / 144 * (Real.exp (2 * β * P) * Jint β ^ n))
        = Bbound γ ^ 4 * (Real.exp (2 * β * P) * ((q ^ n * Jint β ^ n) * (s / 144))) := by ring
      _ = Bbound γ ^ 4 * (Real.exp (2 * β * P) *
            ((q ^ n * Jint β ^ n) * (γ ^ 2 * (1 / (144 * (γ * s)))))) := by rw [hγs]
      _ = γ ^ 2 * Bbound γ ^ 4 * (Real.exp (2 * β * P) *
            ((q ^ n * Jint β ^ n) * (1 / (144 * (γ * s))))) := by ring
      _ ≤ (2 * π) ^ 4 * (Real.exp (2 * β * P) *
            ((q ^ n * Jint β ^ n) * (1 / (144 * (γ * s))))) :=
          mul_le_mul_of_nonneg_right hπ hnn
      _ ≤ (2 * π) ^ 4 * (Real.exp (2 * β * P) *
            (Jint γ ^ n * (Jint γ - 16 * β * P * Mint γ))) := hW
      _ ≤ Bbound γ ^ 4 *
            wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) := hcore
  have hfin : q ^ n * s / 144 ≤
      wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) /
        (Real.exp (2 * β * P) * Jint β ^ n) := by
    rw [le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_left hmain hB0
  calc q ^ n * sK / 144 * Real.sqrt β = q ^ n * s / 144 := by
        rw [← hsβdef, hssK]
        ring
    _ ≤ wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) /
        (Real.exp (2 * β * P) * Jint β ^ n) := hfin
    _ ≤ Real.exp (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L) := hsch

/-- **The SU(2) hot witness.** For every box side `L > 0` and every bound `b` there is a coupling
    `β ≥ b` at which the 4D swap defect of the fundamental Wilson action is at least `1/80`. -/
theorem su2_hot_witness_charPlaq (L : ℕ) (hL : 0 < L) (b : ℝ) :
    ∃ β : ℝ, b ≤ β ∧
      1 / 80 ≤ swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L := by
  obtain ⟨c, hc, hbound⟩ := exp_swapDefect_ge hL
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = Real.exp (1 / 80) / c := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; positivity
  refine ⟨max (max b 1) (t ^ 2), le_trans (le_max_left b 1) (le_max_left _ _), ?_⟩
  have hβ1 : 1 ≤ max (max b 1) (t ^ 2) := le_trans (le_max_right b 1) (le_max_left _ _)
  have hsq : t ≤ Real.sqrt (max (max b 1) (t ^ 2)) :=
    (Real.le_sqrt' ht0).mpr (le_max_right _ _)
  have h1 := hbound _ hβ1
  have hct : c * t = Real.exp (1 / 80) := by
    rw [htdef]
    fsr
  have h2 : Real.exp (1 / 80) ≤ c * Real.sqrt (max (max b 1) (t ^ 2)) := by
    rw [← hct]
    exact mul_le_mul_of_nonneg_left hsq hc.le
  exact Real.exp_le_exp.mp (le_trans h2 h1)

/-- The hot witness in the form of the bridge's field, on the SU(2) carrier of the crown. -/
theorem su2_hot_witness :
    ∀ N : ℕ, 0 < N → ∀ b : ℝ, ∃ β : ℝ, b ≤ β ∧
      1 / 80 ≤ swapDefect4D SU2Group
        su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N :=
  fun N hN b ↦ su2_hot_witness_charPlaq N hN b

end Part8

/-! ## The hot field of the bridge -/

section BridgeField

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs

/-- Above every sequence of couplings, at every rung of every base side, there is a hot coupling:
    the witness needs nothing of the sequence. -/
theorem su2_hot_above_every_sequence (M : ℕ) (hM : 0 < M) (b : ℕ → ℝ) :
    ∀ m : ℕ, ∃ β_hot : ℝ, b m ≤ β_hot ∧
      1 / 80 ≤ swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        β_hot (Aperanton.rungN M m) :=
  fun m ↦ su2_hot_witness (Aperanton.rungN M m)
    (Nat.mul_pos (pow_pos (by norm_num) m) hM) (b m)

/-- The field `hHot_above` of `NonAbelian4DCrossoverAndBlockedBridge` on `SU(2)`, in the field's own
    shape: it holds for every cold schedule, with no hypothesis on the schedule. -/
theorem su2_hHot_above
    (cold : Aperanton.ContinuumRungBridge4D.ColdWithARate
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)) :
    ∀ m : ℕ, ∃ β_hot : ℝ, cold.β_cold m ≤ β_hot ∧
      1 / 80 ≤ swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        β_hot (Aperanton.rungN cold.M m) :=
  su2_hot_above_every_sequence cold.M cold.hM cold.β_cold

/-- The two-sided reading: at box side `0` the swap defect is `0` by definition, so the positivity
    of the side in `su2_hot_witness` cannot be dropped. -/
theorem swapDefect4D_zero_box (β : ℝ) :
    swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 0 = 0 := by
  unfold swapDefect4D
  exact dite_eq_right (lt_irrefl 0)

theorem no_hot_witness_at_zero_box :
    ¬ ∃ β : ℝ, 1 / 80 ≤
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 0 := by
  rintro ⟨β, hβ⟩
  rw [swapDefect4D_zero_box] at hβ
  norm_num at hβ

end BridgeField

end Aperanton.SU2HotWitness

#print axioms Aperanton.SU2HotWitness.rho_plaquette_le
#print axioms Aperanton.SU2HotWitness.circle_bound
#print axioms Aperanton.SU2HotWitness.smear
#print axioms Aperanton.SU2HotWitness.core_bound
#print axioms Aperanton.SU2HotWitness.exp_swapDefect_ge
#print axioms Aperanton.SU2HotWitness.su2_hot_witness
#print axioms Aperanton.SU2HotWitness.su2_hot_above_every_sequence
#print axioms Aperanton.SU2HotWitness.su2_hHot_above
#print axioms Aperanton.SU2HotWitness.no_hot_witness_at_zero_box
