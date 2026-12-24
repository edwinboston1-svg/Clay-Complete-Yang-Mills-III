/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D

/-!
# The two-point clause of SU(2) at the scale of the lattice, with the constant of the clause

Namespace `Aperanton.TwoPointClauseOfSU2AtTheScaleOfTheLatticeWithTheConstantOfTheClause4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's law of SU(2) (`ymExpect4D`) through the connected covariance `cubeCubeCov` of two cube
fields, the law `su2_cube_pair_law` at the scale of the lattice, the model
`twoPointRadialAF c r = c / (r⁸ (1 + log² (1 / r)))` and the constant `cAFCube` of the two-point
clause of `CoverSpanningCutSetLayer2AHyp` (root 626).

## What it proves

* `clause_form_bound`: the arithmetic of the comparison, with the relation
  `cA c_1² = L / 16` between the constant `cA` of the clause, the one-loop coefficient `c_1`
  and the constant `L` of the law.
* `su2_clause_form_at_the_lattice_scale`: THE CLAUSE AT THE SCALE OF THE LATTICE. Along any
  sequence of spacings `a k > 0`, couplings `β k`, window sizes `t k → ∞` and even sides
  `M k = 2 m k ≥ 16 (t k)³⁶` with `β k ≥ (t k)³⁰⁰` and the one-loop relation
  `log (1 / a k) / β k → 1 / c_1`, `c_1 = (11 / (24 π²)) · 4`: for every `ε > 0`, at all but
  finitely many `k`, for every site `z` and every displacement `x` with
  `t k ≤ infNormZ4 x ≤ 8 t k - 1`, with the distance `r = a k |x|` and the scale
  `Z = 4⁻¹ (a k)⁻⁴`,

      r⁸ log² (1 / r) | Z² cubeCubeCov z (z + x) - twoPointRadialAF (cAFCube 2 4 3) r | ≤ ε.

  This is the inequality of the two-point clause, with the constant `cAFCube 2 4 3 = 9 / 7744`
  of the clause for SU(2) in the fundamental representation, at pairs of sites whose distance
  is between `t k` and `8 t k` lattice units.

## The constant at the values the hypotheses force

`cAFCube 2 4 3 = 9 / 7744 = 1.16 · 10⁻³`; the two terms of the difference are each of the size
`cAFCube / (r⁸ log² (1 / r))`, and the statement holds their difference below every `ε` times
that size. The distances of the statement are at most `8 t k ≤ 8 (β k) ^ (1/300)` lattice units;
a fixed distance of the clause is of the order `exp (β k / c_1)` lattice units.

## The controls

With another constant in the place of `cAFCube 2 4 3` the statement fails: the left side then
tends to the distance of the two constants (the first term of the difference, times
`r⁸ log² (1 / r)`, tends to `9 / 7744` by this statement). The hypothesis
`log (1 / a k) / β k → 1 / c_1` is the one-loop relation of the spacing and the coupling; with
the limit `1 / c` for another `c` the constant would be `(c_1 / c)² 9 / 7744`.

## The field it works towards

The coarse two-point law of `CoverSpanningCutSetLayer2AHyp` (root 626; the premise `h2A` of the
end theorem of root 1594): its inequality with its constant, at the scale of the lattice.
-/

namespace Aperanton.TwoPointClauseOfSU2AtTheScaleOfTheLatticeWithTheConstantOfTheClause4D

open Filter
open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D (cubeCubeCov)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq normSq_le normSq_nonneg sq_infNorm_le_normSq)
open Aperanton.UVShortDistanceAFAndAnnulus4D (cAFCube twoPointRadialAF)
open Aperanton.TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D
open scoped Real Topology

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-- The arithmetic of the comparison of the law with the model of the clause. -/
theorem clause_form_bound {u ρ ℓ L c₁ cA η δ : ℝ} (hc₁ : 0 < c₁) (hL : 0 ≤ L) (hcA : 0 ≤ cA)
    (hrel : cA * c₁ ^ 2 = L / 16) (hu : |u - L| ≤ η) (hρ : |ρ - 1 / c₁| ≤ δ)
    (hδ : δ ≤ 1 / c₁) :
    |ρ ^ 2 * u / 16 - cA * (ℓ ^ 2 / (1 + ℓ ^ 2))| ≤
      (4 / c₁ ^ 2 * η + L * (3 / c₁ * δ)) / 16 + cA / (1 + ℓ ^ 2) := by
  have hc0 : (0 : ℝ) < 1 / c₁ := by positivity
  have hρ' := abs_le.mp hρ
  have hρ0 : 0 ≤ ρ := by linarith [hρ'.1]
  have hρ2 : ρ ≤ 2 / c₁ := by
    have e : 2 / c₁ = 1 / c₁ + 1 / c₁ := by ring
    rw [e]
    linarith [hρ'.2]
  have hρsq : ρ ^ 2 ≤ 4 / c₁ ^ 2 := by
    have h := pow_le_pow_left₀ hρ0 hρ2 2
    have e : (2 / c₁) ^ 2 = 4 / c₁ ^ 2 := by ring
    rwa [e] at h
  have h4c : (0 : ℝ) ≤ 4 / c₁ ^ 2 := by positivity
  have h3c : (0 : ℝ) ≤ 3 / c₁ := by positivity
  have h1 : |ρ ^ 2 * (u - L)| ≤ 4 / c₁ ^ 2 * η := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    exact mul_le_mul hρsq hu (abs_nonneg _) h4c
  have h2 : |ρ ^ 2 - 1 / c₁ ^ 2| ≤ 3 / c₁ * δ := by
    have e : ρ ^ 2 - 1 / c₁ ^ 2 = (ρ + 1 / c₁) * (ρ - 1 / c₁) := by ring
    have hsum : 0 ≤ ρ + 1 / c₁ := by linarith
    have h3 : ρ + 1 / c₁ ≤ 3 / c₁ := by
      have e3 : 3 / c₁ = 2 / c₁ + 1 / c₁ := by ring
      rw [e3]
      linarith
    rw [e, abs_mul, abs_of_nonneg hsum]
    exact mul_le_mul h3 hρ (abs_nonneg _) h3c
  have h4 : |L * (ρ ^ 2 - 1 / c₁ ^ 2)| ≤ L * (3 / c₁ * δ) := by
    rw [abs_mul, abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left h2 hL
  have hpos : 0 < 1 + ℓ ^ 2 := by positivity
  have hc16 : (16 * c₁ ^ 2 : ℝ) ≠ 0 := by positivity
  have hcAeq : cA = L / (16 * c₁ ^ 2) := by
    rw [eq_div_iff hc16]
    linarith
  have e5 : ℓ ^ 2 / (1 + ℓ ^ 2) = 1 - 1 / (1 + ℓ ^ 2) := by
    rw [eq_sub_iff_add_eq, ← add_div, add_comm (ℓ ^ 2) 1, div_self hpos.ne']
  have e : ρ ^ 2 * u / 16 - cA * (ℓ ^ 2 / (1 + ℓ ^ 2)) =
      (ρ ^ 2 * (u - L) + L * (ρ ^ 2 - 1 / c₁ ^ 2)) / 16 + cA / (1 + ℓ ^ 2) := by
    rw [e5, hcAeq]
    ring
  rw [e]
  have h5 := abs_add_le ((ρ ^ 2 * (u - L) + L * (ρ ^ 2 - 1 / c₁ ^ 2)) / 16) (cA / (1 + ℓ ^ 2))
  have h6 := abs_add_le (ρ ^ 2 * (u - L)) (L * (ρ ^ 2 - 1 / c₁ ^ 2))
  have h7 : |(ρ ^ 2 * (u - L) + L * (ρ ^ 2 - 1 / c₁ ^ 2)) / 16| =
      |ρ ^ 2 * (u - L) + L * (ρ ^ 2 - 1 / c₁ ^ 2)| / 16 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  have h8 : |cA / (1 + ℓ ^ 2)| = cA / (1 + ℓ ^ 2) := abs_of_nonneg (div_nonneg hcA hpos.le)
  linarith

/-- The eighth power of the scaled radius and the logarithm of its inverse. -/
theorem scaled_radius {a Q : ℝ} (ha : 0 < a) (hQ : 0 < Q) :
    (a * Real.sqrt Q) ^ 8 = a ^ 8 * Q ^ 4 ∧
      Real.log (1 / (a * Real.sqrt Q)) = Real.log (1 / a) - Real.log Q / 2 := by
  have hsq0 : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  refine ⟨?_, ?_⟩
  · have h : Real.sqrt Q ^ 8 = (Real.sqrt Q ^ 2) ^ 4 := by ring
    rw [mul_pow, h, Real.sq_sqrt hQ.le]
  · rw [one_div (a * Real.sqrt Q), Real.log_inv, Real.log_mul ha.ne' hsq0.ne',
      Real.log_sqrt hQ.le, one_div a, Real.log_inv]
    ring

/-- The expression of the clause in the variables of the law. -/
theorem clause_expression {a b Q C cA r ℓ : ℝ} (ha : 0 < a) (hb : 0 < b) (hr0 : 0 < r)
    (hr8 : r ^ 8 = a ^ 8 * Q ^ 4) (hℓ : ℓ = Real.log (1 / r)) :
    r ^ 8 * ℓ ^ 2 * |(4⁻¹ * a⁻¹ ^ 4) ^ 2 * C - twoPointRadialAF cA r| =
      |(ℓ / b) ^ 2 * (Q ^ 4 * (b ^ 2 * C)) / 16 - cA * (ℓ ^ 2 / (1 + ℓ ^ 2))| := by
  have hnn : 0 ≤ r ^ 8 * ℓ ^ 2 := by positivity
  have haa : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
  have hr8ne : r ^ 8 ≠ 0 := pow_ne_zero 8 hr0.ne'
  have e1 : r ^ 8 * ℓ ^ 2 * ((4⁻¹ * a⁻¹ ^ 4) ^ 2 * C) = ℓ ^ 2 * (Q ^ 4 * C) / 16 := by
    rw [hr8]
    calc a ^ 8 * Q ^ 4 * ℓ ^ 2 * ((4⁻¹ * a⁻¹ ^ 4) ^ 2 * C)
        = ℓ ^ 2 * (Q ^ 4 * C) / 16 * (a * a⁻¹) ^ 8 := by ring
      _ = ℓ ^ 2 * (Q ^ 4 * C) / 16 := by rw [haa, one_pow, mul_one]
  have e2 : r ^ 8 * ℓ ^ 2 * twoPointRadialAF cA r = cA * (ℓ ^ 2 / (1 + ℓ ^ 2)) := by
    unfold twoPointRadialAF
    rw [← hℓ]
    have h : r ^ 8 * ℓ ^ 2 * (cA / (r ^ 8 * (1 + ℓ ^ 2))) =
        r ^ 8 * (ℓ ^ 2 * cA) / (r ^ 8 * (1 + ℓ ^ 2)) := by ring
    rw [h, mul_div_mul_left _ _ hr8ne]
    ring
  have e3 : (ℓ / b) ^ 2 * (Q ^ 4 * (b ^ 2 * C)) / 16 = ℓ ^ 2 * (Q ^ 4 * C) / 16 := by
    calc (ℓ / b) ^ 2 * (Q ^ 4 * (b ^ 2 * C)) / 16
        = ℓ ^ 2 * (Q ^ 4 * C) / 16 * (b * b⁻¹) ^ 2 := by ring
      _ = ℓ ^ 2 * (Q ^ 4 * C) / 16 := by rw [hbb, one_pow, mul_one]
  rw [e3, ← e1, ← e2, ← mul_sub, abs_mul, abs_of_nonneg hnn]

/-- The ratio of the logarithm of the inverse distance to the coupling, on the window. -/
theorem ratio_near {la lQ b c₁ δ tk : ℝ} (hδ : 0 < δ) (htk : 0 < tk) (hb3 : tk ^ 3 ≤ b)
    (hT : 256 / δ < tk) (hlQ0 : 0 ≤ lQ) (hlQ1 : lQ ≤ 256 * tk ^ 2)
    (hAF : |la / b - 1 / c₁| < δ / 2) :
    |(la - lQ / 2) / b - 1 / c₁| ≤ δ := by
  have hb0 : 0 < b := lt_of_lt_of_le (pow_pos htk 3) hb3
  have hsmall : lQ / 2 / b ≤ δ / 2 := by
    rw [div_le_iff₀ hb0]
    have h1 := hT
    rw [div_lt_iff₀ hδ] at h1
    have h4 : δ * tk ^ 3 ≤ δ * b := mul_le_mul_of_nonneg_left hb3 hδ.le
    have h6 : 256 * tk ^ 2 ≤ tk * δ * tk ^ 2 :=
      mul_le_mul_of_nonneg_right h1.le (sq_nonneg tk)
    have e6 : tk * δ * tk ^ 2 = δ * tk ^ 3 := by ring
    rw [e6] at h6
    linarith
  have h2 : 0 ≤ lQ / 2 / b := div_nonneg (div_nonneg hlQ0 (by norm_num)) hb0.le
  have e : (la - lQ / 2) / b - 1 / c₁ = (la / b - 1 / c₁) - lQ / 2 / b := by
    rw [sub_div]
    ring
  have h3 := abs_lt.mp hAF
  rw [e, abs_le]
  constructor <;> linarith [h3.1, h3.2]

/-- The part of the model beyond its leading term. -/
theorem tail_le {cA ε ℓ : ℝ} (hε : 0 < ε) (h1 : 2 * cA / ε ≤ ℓ) (h2 : 1 ≤ ℓ) :
    cA / (1 + ℓ ^ 2) ≤ ε / 2 := by
  have hpos : 0 < 1 + ℓ ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ hε] at h1
  have h3 : 0 ≤ ε * ℓ * (ℓ - 1) :=
    mul_nonneg (mul_nonneg hε.le (by linarith)) (sub_nonneg.mpr h2)
  nlinarith

/-- The squared norm of a displacement of the window. -/
theorem window_bounds {tk : ℝ} (htk1 : 1 ≤ tk) {x : SiteZ4} (hN1 : tk ≤ (infNormZ4 x : ℝ))
    (hN2 : (infNormZ4 x : ℝ) ≤ 8 * tk) :
    0 < normSq x ∧ 0 ≤ Real.log (normSq x) ∧ Real.log (normSq x) ≤ 256 * tk ^ 2 := by
  have htk0 : 0 < tk := by linarith
  have hQ1 : tk ^ 2 ≤ normSq x :=
    (pow_le_pow_left₀ htk0.le hN1 2).trans (sq_infNorm_le_normSq x)
  have h4 := normSq_le x
  have h5 := pow_le_pow_left₀ (Nat.cast_nonneg (infNormZ4 x)) hN2 2
  have hQ2 : normSq x ≤ 256 * tk ^ 2 := by nlinarith
  have htk2 : (1 : ℝ) ≤ tk ^ 2 := one_le_pow₀ htk1
  have hQ1' : 1 ≤ normSq x := by linarith
  have hQ0 : 0 < normSq x := by linarith
  have h := Real.log_le_sub_one_of_pos hQ0
  exact ⟨hQ0, Real.log_nonneg hQ1', by linarith⟩

/-- THE CLAUSE AT THE SCALE OF THE LATTICE: the inequality of the two-point clause for SU(2) in
the fundamental representation, with the constant `cAFCube 2 4 3` of the clause, at pairs of
sites between `t k` and `8 t k` lattice units apart, along any sequence of spacings and
couplings with the one-loop relation. -/
theorem su2_clause_form_at_the_lattice_scale
    {a β : ℕ → ℝ} {t M m : ℕ → ℕ} [∀ k, NeZero (M k)]
    (ha : ∀ k, 0 < a k) (ht : Tendsto t atTop atTop)
    (hM : ∀ k, M k = 2 * m k) (hm : ∀ k, 2 ≤ m k) (hside : ∀ k, 16 * t k ^ 36 ≤ M k)
    (hβ : ∀ k, (t k : ℝ) ^ 300 ≤ β k)
    (hAF : Tendsto (fun k => Real.log (1 / a k) / β k) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (z : Site4D (cube4 (M k))) (x : SiteZ4),
      t k ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t k →
        (a k * Real.sqrt (normSq x)) ^ 8 *
            Real.log (1 / (a k * Real.sqrt (normSq x))) ^ 2 *
          |(4⁻¹ * (a k)⁻¹ ^ 4) ^ 2 * cubeCubeCov G₂ χ (β k) z (atSite z x) -
            twoPointRadialAF (cAFCube 2 4 3) (a k * Real.sqrt (normSq x))| ≤ ε := by
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁ : ℝ, c₁ = 11 / (24 * π ^ 2) * 4 := ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := by
    rw [hc₁def]
    positivity
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 1 / (16 * π ^ 4) := ⟨_, rfl⟩
  have hL : 0 < L := by
    rw [hLdef]
    positivity
  obtain ⟨cA, hcAdef⟩ : ∃ cA : ℝ, cA = cAFCube 2 4 3 := ⟨_, rfl⟩
  have hcA : 0 ≤ cA := by
    rw [hcAdef, cAFCube_su2_value]
    norm_num
  have hrel : cA * c₁ ^ 2 = L / 16 := by
    rw [hcAdef, hc₁def, hLdef, cAFCube_su2]
    norm_num
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε * c₁ ^ 2 := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    positivity
  have h2c : (0 : ℝ) < 1 / (2 * c₁) := by positivity
  have hεL : (0 : ℝ) < ε * c₁ / L := by positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (1 / (2 * c₁)) (ε * c₁ / L) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact lt_min h2c hεL
  have hδ1 : δ ≤ 1 / (2 * c₁) := by
    rw [hδdef]
    exact min_le_left _ _
  have hδ2 : δ ≤ ε * c₁ / L := by
    rw [hδdef]
    exact min_le_right _ _
  have hδc : δ ≤ 1 / c₁ :=
    hδ1.trans (one_div_le_one_div_of_le hc₁ (by linarith))
  have e4eta : 4 / c₁ ^ 2 * η = 4 * ε := by
    rw [hηdef, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hc₁.ne')]
    ring
  have hLδ : L * (3 / c₁ * δ) ≤ 3 * ε := by
    have h1 : δ * L ≤ ε * c₁ := (le_div_iff₀ hL).mp hδ2
    have e : L * (3 / c₁ * δ) = 3 * (δ * L) / c₁ := by ring
    rw [e, div_le_iff₀ hc₁]
    linarith
  obtain ⟨T₀, hT₀⟩ := su2_cube_pair_law hη
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max 1 (2 * cA / ε) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    rw [hBdef]
    exact le_max_left _ _
  have hB2 : 2 * cA / ε ≤ B := by
    rw [hBdef]
    exact le_max_right _ _
  obtain ⟨T₁, hT₁⟩ := exists_nat_gt (max (256 / δ) (2 * c₁ * B))
  have hT1a : 256 / δ < (T₁ : ℝ) := (le_max_left _ _).trans_lt hT₁
  have hT1b : 2 * c₁ * B < (T₁ : ℝ) := (le_max_right _ _).trans_lt hT₁
  have hAF' := (Metric.tendsto_nhds.mp hAF) (δ / 2) (half_pos hδ0)
  filter_upwards [ht.eventually_ge_atTop T₀, ht.eventually_ge_atTop T₁,
    ht.eventually_ge_atTop 1, hAF'] with k hk0 hk1 hk2 hkAF
  intro z x hxt hx8
  have htk1 : (1 : ℝ) ≤ (t k : ℝ) := by exact_mod_cast hk2
  have htk0 : (0 : ℝ) < (t k : ℝ) := lt_of_lt_of_le one_pos htk1
  have htkT : (T₁ : ℝ) ≤ (t k : ℝ) := by exact_mod_cast hk1
  have hβ3 : (t k : ℝ) ^ 3 ≤ β k :=
    (pow_le_pow_right₀ htk1 (by norm_num : 3 ≤ 300)).trans (hβ k)
  have hβ1 : (t k : ℝ) ≤ β k :=
    (le_self_pow₀ htk1 (by norm_num : (3 : ℕ) ≠ 0)).trans hβ3
  have hβ0 : 0 < β k := lt_of_lt_of_le htk0 hβ1
  have hN1 : (t k : ℝ) ≤ (infNormZ4 x : ℝ) := by exact_mod_cast hxt
  have hN2 : (infNormZ4 x : ℝ) ≤ 8 * (t k : ℝ) := by
    have h : infNormZ4 x ≤ 8 * t k := by omega
    exact_mod_cast h
  obtain ⟨hQ0, hlogQ0, hlogQ1⟩ := window_bounds htk1 hN1 hN2
  obtain ⟨hr8, hℓ⟩ := scaled_radius (ha k) hQ0
  have hr0 : 0 < a k * Real.sqrt (normSq x) := mul_pos (ha k) (Real.sqrt_pos.mpr hQ0)
  have hρ : |Real.log (1 / (a k * Real.sqrt (normSq x))) / β k - 1 / c₁| ≤ δ := by
    rw [hℓ]
    refine ratio_near hδ0 htk0 hβ3 (hT1a.trans_le htkT) hlogQ0 hlogQ1 ?_
    have h := hkAF
    rw [Real.dist_eq, ← hc₁def] at h
    exact h
  have hu := hT₀ (hM k) (hm k) hk0 (hside k) (hβ k) z hxt hx8
  rw [← hLdef] at hu
  have hρlow : 1 / (2 * c₁) ≤ Real.log (1 / (a k * Real.sqrt (normSq x))) / β k := by
    have h3 := (abs_le.mp hρ).1
    have e : 1 / c₁ = 1 / (2 * c₁) + 1 / (2 * c₁) := by ring
    linarith only [h3, e, hδ1]
  have hℓB : B ≤ Real.log (1 / (a k * Real.sqrt (normSq x))) := by
    have h1 : 1 / (2 * c₁) * (t k : ℝ) ≤
        Real.log (1 / (a k * Real.sqrt (normSq x))) / β k * β k :=
      mul_le_mul hρlow hβ1 htk0.le (h2c.le.trans hρlow)
    rw [div_mul_cancel₀ _ hβ0.ne'] at h1
    have h3 : 2 * c₁ * B < (t k : ℝ) := hT1b.trans_le htkT
    have h2 : B ≤ 1 / (2 * c₁) * (t k : ℝ) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (mul_pos two_pos hc₁)]
      linarith only [h3]
    exact h2.trans h1
  have hbound := clause_form_bound (ℓ := Real.log (1 / (a k * Real.sqrt (normSq x))))
    hc₁ hL.le hcA hrel hu hρ hδc
  have htail := tail_le hε (hB2.trans hℓB) (hB1.trans hℓB)
  rw [← hcAdef, clause_expression (ha k) hβ0 hr0 hr8 rfl]
  refine hbound.trans ?_
  rw [e4eta]
  linarith only [hLδ, htail, hε]

end

end Aperanton.TwoPointClauseOfSU2AtTheScaleOfTheLatticeWithTheConstantOfTheClause4D
