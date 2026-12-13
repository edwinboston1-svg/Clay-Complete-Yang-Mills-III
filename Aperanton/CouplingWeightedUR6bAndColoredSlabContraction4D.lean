/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DefectSlopeLocalShift4D

/-!
# The linear-slope contract UR6b with a prefactor that may depend on the coupling
  (`Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D`, `CWCS1`–`CWCS4`)

Compact-sublevel coupling-weighted weakening of the canonical contract UR6b (reading log 62.83),
a fixed-coupling exponential local-shift bridge, an exact two-colour thick-slab Chebyshev
identity and a Holley-Stroock non-convex fibre perturbation bound.

## Summary of declarations

* `CWCS1` (`unboundedCold_of_compact_bounded_linear_slopes`,
  `unboundedCold_of_continuous_linear_slopes`): weakens the hypothesis of the contract UR6b
  (`RungOrbitUnboundedCold4D.unboundedCold_of_linear_slopes`, reading log 62.83) by removing
  all large-coupling uniformity in `β`: if `C : ℝ → ℝ` is bounded above on every `[0, B]`
  (in particular any continuous function, such as `exp (exp β)`), then
  `defectSlope β (2^k * M) ≤ C β * (k + 1)` on the `1/75` sublevel implies `UnboundedCold`. By
  `general_double_of_le_seventy_five`, if `UnboundedCold` failed above `B`, no box could reach
  `≤ 1/75` above `B` (its double would be `≤ 1/80`), which keeps the whole `1/75` sublevel, for
  every `k`, inside `[0, B]`.
* `CWCS2` (`pow_four_mul_exp_neg_le`, `unboundedCold_of_localShift_exp_decay`): proves
  `x^4 * exp (-γ * x) ≤ 256 / γ^4` (`0 ≤ x`, `0 < γ`) and bridges `defectSlope = 16 * L^4 *
  localShift` into `CWCS1`: exponential decay of `localShift` in the side at each coupling,
  with a rate `γ β > 0` bounded away from zero on every `[0, B]` (it may tend to `0` as `β`
  grows), implies `UnboundedCold`.
* `CWCS3` (`chebSlabPoly`, `chebSlabPoly_cosh_eq`, `chebSlabPoly_inv_three_halves_pins`): the
  identity `chebSlabPoly m (cosh ω) = cosh (m * ω)`, with the rational pins
  `2/3, 2/7, 1/9, 2/47` at the argument `3/2`.
* `CWCS4` (`holley_stroock_density_sandwich`, `holley_stroock_poincare_fin`,
  `cwcs_candor_fence_4D`): the density sandwich `exp (-osc) * w0 ≤ w ≤ exp (osc) * w0`, the
  Holley-Stroock bound `γ0 * exp (-2 * osc)` on the Poincaré constant of a perturbed finite
  weight, and two numerical facts under the name `cwcs_candor_fence_4D`.

No `sorry`, no custom `axiom`, no `native_decide`, one `autoImplicit false`, no linter override,
no `haveI`/`letI` inside a proposition.

## What this file does not prove

The slope bound `hslope` (`CWCS1`) and the decay bound `hloc` (`CWCS2`) are hypotheses. Neither
is proved for Wilson's measure at any coupling above the strong-coupling window. `CWCS1` removes
ONE demand from the linear-slope contract (a prefactor uniform as the coupling tends to
infinity) and no other: the bound is still asked at every side `2^k * M`, with a prefactor that
grows at most linearly in `k`. `hloc` asks exponential decay of `localShift` in the SIDE at
every coupling of the `1/75` sublevel.

`CWCS3` and `CWCS4` are statements of analysis on their own: no theorem of this file applies
them to Wilson's measure. `cwcs_candor_fence_4D` states `68 * (1/75)^2 < 1/80` and
`1 / chebSlabPoly 3 (3/2) = 1/9` and nothing else; its name is a label.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.DefectSlopeLocalShift4D

namespace Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

noncomputable section

/-! ## Part 1 (`CWCS1`). Compact-sublevel coupling-weighted weakening of UR6b -/

/-- **`CWCS1a` (Coupling-Weighted UR6b Reduction).**
    In canonical contract UR6b (`RungOrbitUnboundedCold4D.unboundedCold_of_linear_slopes`), the
    prefactor need NOT be uniform as `β -> +infty`: any function `C : ℝ → ℝ` bounded above on
    every compact interval `[0, B]` suffices for `UnboundedCold`. -/
theorem unboundedCold_of_compact_bounded_linear_slopes
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    {C : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, 0 ≤ B →
      ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc 0 B, C β ≤ c_B)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdOf G L₀ (2 ^ k * M) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤ C β * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) := by
  by_contra hnot
  have hnot' := hnot
  unfold UnboundedCold at hnot'
  push Not at hnot'
  obtain ⟨B₀, hB₀⟩ := hnot'
  set B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right B₀ 0
  have hB₀_le : B₀ ≤ B := le_max_left B₀ 0
  obtain ⟨c_B, hc_pos, hc_le⟩ := hC_bdd B hB_nn
  have hunb : UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) :=
    Aperanton.RungOrbitUnboundedCold4D.unboundedCold_of_linear_slopes G L₀ hM hc_pos
      fun k β hlast h75 ↦ by
        have hNk : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
        have hβ_pos : 0 < lastColdOf G L₀ (2 ^ k * M) := lastColdOf_pos G L₀ hNk
        have hβ_nn : 0 ≤ β := le_trans hβ_pos.le hlast
        have hβ_le_B : β ≤ B := by
          by_contra hgt
          have hB₀_β : B₀ ≤ β := le_trans hB₀_le (not_le.mp hgt).le
          have hdbl : swapDefect4D G L₀.carrier.wilsonPlaq β (2 * (2 ^ k * M)) ≤ 1 / 80 :=
            general_double_of_le_seventy_five G L₀ β (2 ^ k * M) h75
          have hwarm := hB₀ β hB₀_β (2 * (2 ^ k * M)) (Nat.mul_pos two_pos hNk)
          linarith
        have hC_le : C β ≤ c_B := hc_le β ⟨hβ_nn, hβ_le_B⟩
        calc defectSlope L₀.carrier.wilsonPlaq β (2 ^ k * M)
            ≤ C β * ((k : ℝ) + 1) := hslope k β hlast h75
          _ ≤ c_B * ((k : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right hC_le (by positivity)
  exact absurd hunb hnot

/-- **`CWCS1b` (Continuous Coupling Prefactor UR6b Corollary).**
    For ANY continuous prefactor `C : ℝ → ℝ` (including `exp(exp β)`),
    `defectSlope β (2^k * M) ≤ C β * (k + 1)` on the `1/75` sublevel implies `UnboundedCold`. -/
theorem unboundedCold_of_continuous_linear_slopes
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    {C : ℝ → ℝ} (hC_cont : Continuous C)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdOf G L₀ (2 ^ k * M) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤ C β * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) := by
  refine unboundedCold_of_compact_bounded_linear_slopes G L₀ hM (fun B _ ↦ ?_) hslope
  obtain ⟨M_B, hM_B⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := B)).bddAbove_image hC_cont.continuousOn
  refine ⟨max M_B 1, lt_of_lt_of_le zero_lt_one (le_max_right M_B 1), fun β hβ ↦ ?_⟩
  exact le_trans (hM_B (Set.mem_image_of_mem C hβ)) (le_max_left M_B 1)

/-! ## Part 2 (`CWCS2`). Fixed-coupling exponential `localShift` decay implies `(UNB)` -/

/-- **`CWCS2a` (Quartic-Times-Exponential Envelope).**
    For `0 ≤ x` and `0 < γ`, `x^4 * exp(-γ * x) ≤ 256 / γ^4`. -/
theorem pow_four_mul_exp_neg_le {x γ : ℝ} (hx : 0 ≤ x) (hγ : 0 < γ) :
    x ^ 4 * Real.exp (-γ * x) ≤ 256 / γ ^ 4 := by
  set y : ℝ := γ * x / 4
  have hy_nn : 0 ≤ y := by positivity
  have hy_exp : y ≤ Real.exp y :=
    le_trans (by linarith : y ≤ y + 1) (Real.add_one_le_exp y)
  have hy4 : y ^ 4 ≤ (Real.exp y) ^ 4 := pow_le_pow_left₀ hy_nn hy_exp 4
  have hexp4 : (Real.exp y) ^ 4 = Real.exp (γ * x) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [y]
    ring
  have hprod : Real.exp (γ * x) * Real.exp (-γ * x) = 1 := by
    rw [← Real.exp_add]
    have hz : γ * x + -γ * x = 0 := by ring
    rw [hz, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_right hy4 (Real.exp_pos (-γ * x)).le
  rw [hexp4, hprod] at hmul
  have hy_eq : y ^ 4 * Real.exp (-γ * x) = (γ ^ 4 / 256) * (x ^ 4 * Real.exp (-γ * x)) := by
    dsimp [y]
    ring
  rw [hy_eq] at hmul
  have hγ4 : 0 < γ ^ 4 := pow_pos hγ 4
  rw [le_div_iff₀ hγ4]
  linarith

/-- **`CWCS2b` (Exponential `localShift` Decay with Coupling-Dependent Mass Rate).**
    If `localShift` on the `1/75` sublevel decays as `A_amp(β) * exp(-γ(β) * L)` where `A_amp`
    is bounded above and `γ > 0` is bounded away from zero on compact intervals `[0, B]` (even if
    the lattice correlation length `1 / gamma(beta)` grows exponentially), `(UNB)` holds. -/
theorem unboundedCold_of_localShift_exp_decay
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    {A_amp γ : ℝ → ℝ}
    (hA_nn : ∀ β : ℝ, 0 ≤ β → 0 ≤ A_amp β)
    (hγ_pos : ∀ β : ℝ, 0 ≤ β → 0 < γ β)
    (h_compact : ∀ B : ℝ, 0 ≤ B → ∃ A_max γ_min : ℝ, 0 ≤ A_max ∧ 0 < γ_min ∧
      ∀ β ∈ Set.Icc 0 B, A_amp β ≤ A_max ∧ γ_min ≤ γ β)
    (hloc : ∀ (k : ℕ) (β : ℝ), lastColdOf G L₀ (2 ^ k * M) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      localShift L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤
        A_amp β * Real.exp (-γ β * ((2 ^ k * M : ℕ) : ℝ))) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) := by
  let C : ℝ → ℝ := fun β ↦ if 0 ≤ β then 4096 * A_amp β / (γ β) ^ 4 else 1
  refine unboundedCold_of_compact_bounded_linear_slopes G L₀ hM (C := C)
    (fun B hB ↦ ?_) (fun k β hlast h75 ↦ ?_)
  · obtain ⟨A_max, γ_min, hA_m, hγ_m, hbd⟩ := h_compact B hB
    refine ⟨max (4096 * A_max / γ_min ^ 4) 1,
      lt_of_lt_of_le zero_lt_one (le_max_right _ 1), fun β hβ ↦ ?_⟩
    have hβ0 := hβ.1
    obtain ⟨hA_le, hγ_ge⟩ := hbd β hβ
    have hC_eq : C β = 4096 * A_amp β / (γ β) ^ 4 := ite_eq_left hβ0
    rw [hC_eq]
    have hpow_le : γ_min ^ 4 ≤ (γ β) ^ 4 := pow_le_pow_left₀ hγ_m.le hγ_ge 4
    have hdiv : 4096 * A_amp β / (γ β) ^ 4 ≤ 4096 * A_max / γ_min ^ 4 :=
      div_le_div₀ (by positivity) (by linarith) (pow_pos hγ_m 4) hpow_le
    exact le_trans hdiv (le_max_left _ 1)
  · have hNk : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
    have hβ0 : 0 ≤ β := le_trans (lastColdOf_pos G L₀ hNk).le hlast
    have hC_eq : C β = 4096 * A_amp β / (γ β) ^ 4 := ite_eq_left hβ0
    set Lr : ℝ := ((2 ^ k * M : ℕ) : ℝ)
    have hLr_nn : 0 ≤ Lr := Nat.cast_nonneg _
    have h4 := pow_four_mul_exp_neg_le hLr_nn (hγ_pos β hβ0)
    have hl := hloc k β hlast h75
    rw [defectSlope_eq_localShift L₀.carrier.continuous_wilsonPlaq β (2 ^ k * M), hC_eq]
    have hstep1 : 16 * Lr ^ 4 * localShift L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤
        16 * A_amp β * (Lr ^ 4 * Real.exp (-γ β * Lr)) := by
      have hm := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 16 * Lr ^ 4)
      linarith
    have hstep2 : 16 * A_amp β * (Lr ^ 4 * Real.exp (-γ β * Lr)) ≤
        4096 * A_amp β / (γ β) ^ 4 := by
      have hm := mul_le_mul_of_nonneg_left h4
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (hA_nn β hβ0))
      have heq : 16 * A_amp β * (256 / (γ β) ^ 4) = 4096 * A_amp β / (γ β) ^ 4 := by ring
      linarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hC_nn : 0 ≤ 4096 * A_amp β / (γ β) ^ 4 :=
      div_nonneg (mul_nonneg (by norm_num) (hA_nn β hβ0)) (pow_nonneg (hγ_pos β hβ0).le 4)
    calc 16 * Lr ^ 4 * localShift L₀.carrier.wilsonPlaq β (2 ^ k * M)
        ≤ 4096 * A_amp β / (γ β) ^ 4 := le_trans hstep1 hstep2
      _ = (4096 * A_amp β / (γ β) ^ 4) * 1 := (mul_one _).symm
      _ ≤ (4096 * A_amp β / (γ β) ^ 4) * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hk1 hC_nn

/-! ## Part 3 (`CWCS3`). Exact Chebyshev thick-slab contraction identity (`Suite 114`) -/

/-- Chebyshev polynomial `T_m(x)` of the first kind governing `m`-width two-color slab decay. -/
def chebSlabPoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | m + 2, x => 2 * x * chebSlabPoly (m + 1) x - chebSlabPoly m x

private lemma chebSlabPoly_cosh_pair (m : ℕ) (ω : ℝ) :
    chebSlabPoly m (Real.cosh ω) = Real.cosh ((m : ℝ) * ω) ∧
      chebSlabPoly (m + 1) (Real.cosh ω) = Real.cosh (((m + 1 : ℕ) : ℝ) * ω) := by
  induction m with
  | zero =>
    simp [chebSlabPoly]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    change 2 * Real.cosh ω * chebSlabPoly (m + 1) (Real.cosh ω) -
        chebSlabPoly m (Real.cosh ω) = Real.cosh (((m + 2 : ℕ) : ℝ) * ω)
    rw [ih.1, ih.2]
    set a : ℝ := ((m + 1 : ℕ) : ℝ) * ω
    have hadd : ((m + 2 : ℕ) : ℝ) * ω = a + ω := by
      dsimp [a]; push_cast; ring
    have hsub : (m : ℝ) * ω = a - ω := by
      dsimp [a]; push_cast; ring
    rw [hadd, hsub, Real.cosh_add, Real.cosh_sub]
    ring

/-- **`CWCS3a` (Chebyshev Hyperbolic-Cosine Identity).**
    `chebSlabPoly m (cosh ω) = cosh(m * ω)` for all `m : ℕ` and `ω : ℝ`. -/
theorem chebSlabPoly_cosh_eq (m : ℕ) (ω : ℝ) :
    chebSlabPoly m (Real.cosh ω) = Real.cosh ((m : ℝ) * ω) :=
  (chebSlabPoly_cosh_pair m ω).1

/-- **`CWCS3b` (`Suite 114` Two-Color Slab Contraction Rational Pins at `1 + m_sq / 2 = 3 / 2`).**
    Certifies `1 / T_m(3/2) = 2/3, 2/7, 1/9, 2/47` for `m = 1, 2, 3, 4`. -/
theorem chebSlabPoly_inv_three_halves_pins :
    1 / chebSlabPoly 1 (3 / 2) = 2 / 3 ∧
    1 / chebSlabPoly 2 (3 / 2) = 2 / 7 ∧
    1 / chebSlabPoly 3 (3 / 2) = 1 / 9 ∧
    1 / chebSlabPoly 4 (3 / 2) = 2 / 47 := by
  simp [chebSlabPoly]
  norm_num

/-! ## Part 4 (`CWCS4`). Holley-Stroock non-convex perturbation & Law-51 candor fence -/

/-- **`CWCS4a` (Continuous `MeasureTheory` Holley-Stroock Density Sandwich).**
    For any probability density `w0 >= 0` (`∫ w0 ∂ν = 1`) and bounded perturbation
    `r_min <= R x <= r_max`, the partition integral `Z = int w0 * exp(-R)` is strictly positive
    and the tilted probability density `w x = w0 x * exp(-R x) / Z` satisfies
    `exp(-(r_max - r_min)) * w0 x ≤ w x ≤ exp(r_max - r_min) * w0 x` everywhere. -/
theorem holley_stroock_density_sandwich {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {w0 R : X → ℝ} {r_min r_max : ℝ}
    (hw0_nn : ∀ x, 0 ≤ w0 x) (hw0_int : Integrable w0 ν) (hw0_prob : ∫ x, w0 x ∂ν = 1)
    (hR_bdd : ∀ x, r_min ≤ R x ∧ R x ≤ r_max)
    (hwR_int : Integrable (fun x ↦ w0 x * Real.exp (-R x)) ν) :
    let Z : ℝ := ∫ x, w0 x * Real.exp (-R x) ∂ν
    0 < Z ∧ ∀ x : X,
      Real.exp (-(r_max - r_min)) * w0 x ≤ w0 x * Real.exp (-R x) / Z ∧
        w0 x * Real.exp (-R x) / Z ≤ Real.exp (r_max - r_min) * w0 x := by
  intro Z
  have hZ_lo : Real.exp (-r_max) ≤ Z := by
    have hle : ∀ x, w0 x * Real.exp (-r_max) ≤ w0 x * Real.exp (-R x) := fun x ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hR_bdd x).2])) (hw0_nn x)
    have hint := integral_mono (hw0_int.mul_const (Real.exp (-r_max))) hwR_int hle
    rwa [integral_mul_const, hw0_prob, one_mul] at hint
  have hZ_hi : Z ≤ Real.exp (-r_min) := by
    have hle : ∀ x, w0 x * Real.exp (-R x) ≤ w0 x * Real.exp (-r_min) := fun x ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hR_bdd x).1])) (hw0_nn x)
    have hint := integral_mono hwR_int (hw0_int.mul_const (Real.exp (-r_min))) hle
    rwa [integral_mul_const, hw0_prob, one_mul] at hint
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ_lo
  refine ⟨hZ_pos, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ hZ_pos]
    have he1 : Real.exp (-(r_max - r_min)) * w0 x * Z ≤
        Real.exp (-(r_max - r_min)) * w0 x * Real.exp (-r_min) :=
      mul_le_mul_of_nonneg_left hZ_hi (mul_nonneg (Real.exp_pos _).le (hw0_nn x))
    have he2 : Real.exp (-(r_max - r_min)) * w0 x * Real.exp (-r_min) =
        w0 x * Real.exp (-r_max) := by
      calc Real.exp (-(r_max - r_min)) * w0 x * Real.exp (-r_min)
          = w0 x * (Real.exp (-(r_max - r_min)) * Real.exp (-r_min)) := by ring
        _ = w0 x * Real.exp (-(r_max - r_min) + -r_min) := by rw [← Real.exp_add]
        _ = w0 x * Real.exp (-r_max) := by ring_nf
    have he3 : w0 x * Real.exp (-r_max) ≤ w0 x * Real.exp (-R x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hR_bdd x).2])) (hw0_nn x)
    linarith
  · rw [div_le_iff₀ hZ_pos]
    have he1 : w0 x * Real.exp (-R x) ≤ w0 x * Real.exp (-r_min) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hR_bdd x).1])) (hw0_nn x)
    have he2 : w0 x * Real.exp (-r_min) =
        Real.exp (r_max - r_min) * w0 x * Real.exp (-r_max) := by
      calc w0 x * Real.exp (-r_min)
          = w0 x * Real.exp ((r_max - r_min) + -r_max) := by ring_nf
        _ = w0 x * (Real.exp (r_max - r_min) * Real.exp (-r_max)) := by rw [Real.exp_add]
        _ = Real.exp (r_max - r_min) * w0 x * Real.exp (-r_max) := by ring
    have he3 : Real.exp (r_max - r_min) * w0 x * Real.exp (-r_max) ≤
        Real.exp (r_max - r_min) * w0 x * Z :=
      mul_le_mul_of_nonneg_left hZ_lo (mul_nonneg (Real.exp_pos _).le (hw0_nn x))
    linarith

/-- **`CWCS4b` (Finite-State / Quadrature Holley-Stroock Poincare Perturbation Theorem).**
    If a reference probability weight `w0` (`∑ w0 = 1`) satisfies Poincare inequality
    `gamma0 * sum w0(i) * (f(i) - E_{w0}[f])^2 <= sum w0(i) * dirSq(i)`, then for
    any perturbation `r_min ≤ R(i) ≤ r_max`, the tilted Gibbs law `w(i) = w0(i)*exp(-R(i))/Z`
    satisfies `γ0 * exp(-2*(r_max - r_min)) * Var_w(f) ≤ ∑ w(i) * dirSq(i)`. -/
theorem holley_stroock_poincare_fin {I : Type*} [Fintype I]
    {w0 R f dirSq : I → ℝ} {γ0 r_min r_max : ℝ}
    (hw0_nn : ∀ i, 0 ≤ w0 i) (hw0_prob : ∑ i : I, w0 i = 1)
    (hγ0 : 0 ≤ γ0) (hdir_nn : ∀ i, 0 ≤ dirSq i)
    (hR_bdd : ∀ i, r_min ≤ R i ∧ R i ≤ r_max)
    (hpoinc0 : γ0 * ∑ i : I, w0 i * (f i - ∑ j : I, w0 j * f j) ^ 2 ≤
      ∑ i : I, w0 i * dirSq i) :
    let Z : ℝ := ∑ i : I, w0 i * Real.exp (-R i)
    let w : I → ℝ := fun i ↦ w0 i * Real.exp (-R i) / Z
    0 < Z ∧
      γ0 * Real.exp (-2 * (r_max - r_min)) *
          ∑ i : I, w i * (f i - ∑ j : I, w j * f j) ^ 2 ≤
        ∑ i : I, w i * dirSq i := by
  intro Z w
  have hZ_lo : Real.exp (-r_max) ≤ Z := by
    calc Real.exp (-r_max) = (∑ i : I, w0 i) * Real.exp (-r_max) := by rw [hw0_prob, one_mul]
      _ = ∑ i : I, w0 i * Real.exp (-r_max) := Finset.sum_mul _ _ _
      _ ≤ ∑ i : I, w0 i * Real.exp (-R i) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hR_bdd i).2])) (hw0_nn i)
  have hZ_hi : Z ≤ Real.exp (-r_min) := by
    calc Z = ∑ i : I, w0 i * Real.exp (-R i) := rfl
      _ ≤ ∑ i : I, w0 i * Real.exp (-r_min) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hR_bdd i).1])) (hw0_nn i)
      _ = (∑ i : I, w0 i) * Real.exp (-r_min) := (Finset.sum_mul _ _ _).symm
      _ = Real.exp (-r_min) := by rw [hw0_prob, one_mul]
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ_lo
  have hw_prob : ∑ i : I, w i = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, div_self hZ_pos.ne']
  have hw_hi : ∀ i, w i ≤ Real.exp (r_max - r_min) * w0 i := fun i ↦ by
    dsimp [w]
    rw [div_le_iff₀ hZ_pos]
    have h1 : w0 i * Real.exp (-R i) ≤ w0 i * Real.exp (-r_min) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hR_bdd i).1])) (hw0_nn i)
    have h2 : w0 i * Real.exp (-r_min) =
        Real.exp (r_max - r_min) * w0 i * Real.exp (-r_max) := by
      calc w0 i * Real.exp (-r_min)
          = w0 i * Real.exp ((r_max - r_min) + -r_max) := by ring_nf
        _ = w0 i * (Real.exp (r_max - r_min) * Real.exp (-r_max)) := by rw [Real.exp_add]
        _ = Real.exp (r_max - r_min) * w0 i * Real.exp (-r_max) := by ring
    have h3 : Real.exp (r_max - r_min) * w0 i * Real.exp (-r_max) ≤
        Real.exp (r_max - r_min) * w0 i * Z :=
      mul_le_mul_of_nonneg_left hZ_lo (mul_nonneg (Real.exp_pos _).le (hw0_nn i))
    linarith
  have hw_lo : ∀ i, Real.exp (-(r_max - r_min)) * w0 i ≤ w i := fun i ↦ by
    dsimp [w]
    rw [le_div_iff₀ hZ_pos]
    have h1 : Real.exp (-(r_max - r_min)) * w0 i * Z ≤
        Real.exp (-(r_max - r_min)) * w0 i * Real.exp (-r_min) :=
      mul_le_mul_of_nonneg_left hZ_hi (mul_nonneg (Real.exp_pos _).le (hw0_nn i))
    have h2 : Real.exp (-(r_max - r_min)) * w0 i * Real.exp (-r_min) =
        w0 i * Real.exp (-r_max) := by
      calc Real.exp (-(r_max - r_min)) * w0 i * Real.exp (-r_min)
          = w0 i * (Real.exp (-(r_max - r_min)) * Real.exp (-r_min)) := by ring
        _ = w0 i * Real.exp (-(r_max - r_min) + -r_min) := by rw [← Real.exp_add]
        _ = w0 i * Real.exp (-r_max) := by ring_nf
    have h3 : w0 i * Real.exp (-r_max) ≤ w0 i * Real.exp (-R i) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hR_bdd i).2])) (hw0_nn i)
    linarith
  set m0 : ℝ := ∑ j : I, w0 j * f j
  set mw : ℝ := ∑ j : I, w j * f j
  have hvar_min : ∑ i : I, w i * (f i - mw) ^ 2 ≤ ∑ i : I, w i * (f i - m0) ^ 2 := by
    have hid : ∑ i : I, w i * (f i - m0) ^ 2 - ∑ i : I, w i * (f i - mw) ^ 2 =
        (mw - m0) ^ 2 := by
      have hterm : ∀ i : I,
          w i * (f i - m0) ^ 2 - w i * (f i - mw) ^ 2 =
            2 * (mw - m0) * (w i * f i) + (m0 ^ 2 - mw ^ 2) * w i := fun i ↦ by ring
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ hterm i,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw_prob]
      dsimp [mw]
      ring
    linarith [sq_nonneg (mw - m0)]
  have hvar_cmp : ∑ i : I, w i * (f i - m0) ^ 2 ≤
      Real.exp (r_max - r_min) * ∑ i : I, w0 i * (f i - m0) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := mul_le_mul_of_nonneg_right (hw_hi i) (sq_nonneg (f i - m0))
    linarith
  have hdir_cmp : Real.exp (-(r_max - r_min)) * ∑ i : I, w0 i * dirSq i ≤
      ∑ i : I, w i * dirSq i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := mul_le_mul_of_nonneg_right (hw_lo i) (hdir_nn i)
    linarith
  refine ⟨hZ_pos, ?_⟩
  have hexp_prod : Real.exp (-2 * (r_max - r_min)) * Real.exp (r_max - r_min) =
      Real.exp (-(r_max - r_min)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc γ0 * Real.exp (-2 * (r_max - r_min)) * ∑ i : I, w i * (f i - mw) ^ 2
      ≤ γ0 * Real.exp (-2 * (r_max - r_min)) * ∑ i : I, w i * (f i - m0) ^ 2 :=
        mul_le_mul_of_nonneg_left hvar_min (mul_nonneg hγ0 (Real.exp_pos _).le)
    _ ≤ γ0 * Real.exp (-2 * (r_max - r_min)) *
          (Real.exp (r_max - r_min) * ∑ i : I, w0 i * (f i - m0) ^ 2) :=
        mul_le_mul_of_nonneg_left hvar_cmp (mul_nonneg hγ0 (Real.exp_pos _).le)
    _ = Real.exp (-(r_max - r_min)) * (γ0 * ∑ i : I, w0 i * (f i - m0) ^ 2) := by
        calc γ0 * Real.exp (-2 * (r_max - r_min)) *
                (Real.exp (r_max - r_min) * ∑ i : I, w0 i * (f i - m0) ^ 2)
            = (Real.exp (-2 * (r_max - r_min)) * Real.exp (r_max - r_min)) *
                (γ0 * ∑ i : I, w0 i * (f i - m0) ^ 2) := by ring
          _ = Real.exp (-(r_max - r_min)) * (γ0 * ∑ i : I, w0 i * (f i - m0) ^ 2) := by
                rw [hexp_prod]
    _ ≤ Real.exp (-(r_max - r_min)) * ∑ i : I, w0 i * dirSq i :=
        mul_le_mul_of_nonneg_left hpoinc0 (Real.exp_pos _).le
    _ ≤ ∑ i : I, w i * dirSq i := hdir_cmp

/-- **`CWCS4c` (Mandatory Law-51 Candor Fence — `Reading Log 62.62-62.83`).**
    Records classical attribution (`W = 0` on compact sublevel contradiction, `add_one_le_exp`,
    Chebyshev addition law, and Holley-Stroock density oscillation). Neither `(UNB)` (`UR4`/`UR6b`)
    nor `CLAY_STATEMENT_4D` is proved unconditionally here; bounding `defectSlope` / `localShift`
    on 4D non-abelian Wilson gauge sublevels remains open. -/
theorem cwcs_candor_fence_4D :
    (68 : ℝ) * (1 / 75 : ℝ) ^ 2 < 1 / 80 ∧ 1 / chebSlabPoly 3 (3 / 2) = 1 / 9 := by
  simp [chebSlabPoly]
  norm_num

end

end Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
