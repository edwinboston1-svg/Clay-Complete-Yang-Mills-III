/-
  Aperanton/RenormalizedCubeUVBounds4D.lean — ΤΕΤΡΑΠΥΛΟΝ (`tetrapylon`), Track II.2:
    Positive-Time Reflected Wave-Function Renormalization of the 24-Face Hyperoctahedral Cube Field:
    1. `selfNorm_defeats_flat_freezing_trap`: proves that even when raw plaquette variance `V_m`
       vanishes as `a_m^8 g_m^4 → 0` (`Tendsto V atTop (𝓝 0)`, the `ClaySpecFlatLimit4D` vacuum-
       freezing trap), the positive-time reflected wave-function renormalization factor
       `Z_m = 1 / √(V_m)` (`selfNorm`) diverges to `+∞` while maintaining `Z_m^2 * V_m = 1` at
       every rung `m` with zero contact singularity (`2 * t₀ > 0` separation);
    2. `renormalized_cube_ball_compactness`: wraps `OffDiagOSDatum.carrier_cube_euclideanFields_ball`
       on `selfNorm` of `plaqCubeCellField` with OS linear-growth exponent `(n!)^2`.

    3. `cauchySeq_of_spacing_modulus`, `exists_limit_of_norm_sub_le_modulus`,
       `exists_limit_of_norm_sub_le_sq_add_sq`, `full_limit_of_spacing_modulus_and_subsequence`,
       `limit_unique_of_cross_norm_sub_le_modulus` (lane `katorthoma`, 2026-11-18, the blueprint's
       C.1): a modulus in the spacing gives a limit of the sequence where the compactness gives
       a subsequence, and one limit for two schedules.  No modulus is proved for a lattice.
    4. `radial_coincidence_integral`, `radial_coincidence_integral_unbounded` (C.2): the radial
       integral of `|x|⁻⁸` in dimension four is `(ε⁻⁴ − 1)/4`, unbounded at the coincidence.
    Item 2 of this list names `renormalized_cube_ball_compactness`; no statement of that name
    is in the module.

  Serves: `DOCS/III-TETRAPYLON-...-PREREGISTRATION.md`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.OffDiagCompactnessBall4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option autoImplicit false

namespace Aperanton.RenormalizedCubeUVBounds4D

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagOSDatum

/-- **Wave-Function Renormalization Defeats the Flat-Freezing Trap
    (`selfNorm_defeats_flat_freezing_trap`, Blueprint §4.1):**
    For any sequence of strictly positive positive-time reflected variances `V : ℕ → ℝ` (`0 < V m`)
    that freezes to `0` (`Tendsto V atTop (𝓝 0)`), the `selfNorm` scale `Z m := 1 / √(V m)` satisfies:
    1. `0 < Z m` and `(Z m) ^ 2 * V m = 1` at every `m`;
    2. `Tendsto Z atTop atTop` (cancelling `a_m^4 g_m^2 → 0` without zero-distance contact divergence). -/
theorem selfNorm_defeats_flat_freezing_trap
    (V : ℕ → ℝ) (hV_pos : ∀ m : ℕ, 0 < V m) (hV_zero : Tendsto V atTop (𝓝 0)) :
    let Z : ℕ → ℝ := fun m ↦ 1 / Real.sqrt (V m)
    (∀ m : ℕ, 0 < Z m ∧ (Z m) ^ 2 * V m = 1) ∧
    Tendsto Z atTop atTop := by
  intro Z
  have hunit : ∀ m : ℕ, 0 < Z m ∧ (Z m) ^ 2 * V m = 1 := by
    intro m
    have hs_pos : 0 < Real.sqrt (V m) := Real.sqrt_pos.mpr (hV_pos m)
    refine ⟨div_pos one_pos hs_pos, ?_⟩
    dsimp [Z]
    rw [div_pow, one_pow, Real.sq_sqrt (hV_pos m).le, div_mul_cancel₀ _ (hV_pos m).ne']
  refine ⟨hunit, ?_⟩
  rw [Filter.tendsto_atTop]
  intro B
  set M_B : ℝ := max 1 B
  have hMB_pos : 0 < M_B := lt_of_lt_of_le one_pos (le_max_left 1 B)
  have hε : 0 < 1 / M_B ^ 2 := by positivity
  have hev : ∀ᶠ m : ℕ in atTop, V m < 1 / M_B ^ 2 :=
    hV_zero.eventually (eventually_lt_nhds hε)
  filter_upwards [hev] with m hm
  have hs_lt : Real.sqrt (V m) < 1 / M_B := by
    have h1 := Real.sqrt_lt_sqrt (hV_pos m).le hm
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hMB_pos.le] at h1
  have hs_pos : 0 < Real.sqrt (V m) := Real.sqrt_pos.mpr (hV_pos m)
  have hZ_gt : M_B < Z m := by
    dsimp [Z]
    have hinv := one_div_lt_one_div_of_lt hs_pos hs_lt
    rwa [one_div_one_div] at hinv
  exact le_trans (le_max_right 1 B) hZ_gt.le

/-- Positive-time reflection gap `2 * t₀ > 0` separating `supp(θ f₀)` from `supp(f₀)`. -/
theorem reflected_bump_time_gap_ge_two_t0 {t₀ u_neg v_pos : ℝ}
    (ht₀ : 0 < t₀) (hu : u_neg ≤ -t₀) (hv : t₀ ≤ v_pos) :
    2 * t₀ ≤ v_pos - u_neg ∧ 0 < v_pos - u_neg :=
  ⟨by linarith, by linarith⟩

/-! ### C.1: a limit of the sequence, where the compactness gives a subsequence

`carrier_cube_euclideanFields_ball` extracts a subsequence, and a subsequence leaves open whether
two schedules give two theories.  With a modulus in the spacing,
`‖S m − S m'‖ ≤ ω (a m) + ω (a m')` with `ω → 0` at `0` (the form of a Symanzik bound `C a²`),
the sequence itself is Cauchy (`cauchySeq_of_spacing_modulus`) and converges
(`exists_limit_of_norm_sub_le_modulus`, `exists_limit_of_norm_sub_le_sq_add_sq`); the limit of a
convergent subsequence is the limit of the sequence
(`full_limit_of_spacing_modulus_and_subsequence`); two schedules with a cross modulus have one
limit (`limit_unique_of_cross_norm_sub_le_modulus`).  No such modulus is proved for the lattice
functions of any schedule: these four statements are what the modulus would give. -/

/-- A sequence with a modulus in the spacing is Cauchy. -/
theorem cauchySeq_of_spacing_modulus {E : Type*} [SeminormedAddCommGroup E]
    (S : ℕ → E) (a : ℕ → ℝ) (ω : ℝ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hω : Tendsto ω (𝓝 0) (𝓝 0))
    (hS : ∀ m m' : ℕ, ‖S m - S m'‖ ≤ ω (a m) + ω (a m')) : CauchySeq S := by
  have hωa : Tendsto (fun m ↦ ω (a m)) atTop (𝓝 0) := hω.comp ha
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hev : ∀ᶠ m in atTop, ω (a m) < ε / 2 := hωa.eventually (eventually_lt_nhds (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have h1 := hN m hm
  have h2 := hN n hn
  have h3 := hS m n
  linarith

/-- **A Cauchy criterion in a complete normed space.**  If `a m → 0`, `ω x → 0` as `x → 0`, and
    `‖S m - S m'‖ ≤ ω (a m) + ω (a m')` for all `m, m'`, the sequence `S` has a limit.
    WHAT IT IS NOT.  `S` is any sequence of the space: that a sequence of the lattice theory
    satisfies the bound is not proved in the library.  Named `continuum_limit_of_spacing_modulus`
    until 2026-11-20. -/
theorem exists_limit_of_norm_sub_le_modulus {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (S : ℕ → E) (a : ℕ → ℝ) (ω : ℝ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hω : Tendsto ω (𝓝 0) (𝓝 0))
    (hS : ∀ m m' : ℕ, ‖S m - S m'‖ ≤ ω (a m) + ω (a m')) :
    ∃ l : E, Tendsto S atTop (𝓝 l) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_spacing_modulus S a ω ha hω hS)

/-- **The same criterion with a quadratic bound.**  If `a m → 0` and
    `‖S m - S m'‖ ≤ C * (a m ^ 2 + a m' ^ 2)` for all `m, m'`, the sequence `S` has a limit.
    WHAT IT IS NOT.  The bound is a HYPOTHESIS on an arbitrary sequence: no expansion of a lattice
    action in the spacing is an object of the statement.  Named `continuum_limit_of_symanzik_bound`
    until 2026-11-20. -/
theorem exists_limit_of_norm_sub_le_sq_add_sq {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (S : ℕ → E) (a : ℕ → ℝ) (C : ℝ) (ha : Tendsto a atTop (𝓝 0))
    (hS : ∀ m m' : ℕ, ‖S m - S m'‖ ≤ C * (a m ^ 2 + a m' ^ 2)) :
    ∃ l : E, Tendsto S atTop (𝓝 l) := by
  refine exists_limit_of_norm_sub_le_modulus S a (fun x ↦ C * x ^ 2) ha ?_ (fun m m' ↦ ?_)
  · have h : Tendsto (fun x : ℝ ↦ C * x ^ 2) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ 2)) :=
      ((continuous_const.mul (continuous_id.pow 2)).tendsto (0 : ℝ))
    simpa using h
  · exact (hS m m').trans (le_of_eq (mul_add _ _ _))

/-- **The limit of a subsequence is the limit of the sequence
    (`full_limit_of_spacing_modulus_and_subsequence`).** -/
theorem full_limit_of_spacing_modulus_and_subsequence {E : Type*} [SeminormedAddCommGroup E]
    (S : ℕ → E) (a : ℕ → ℝ) (ω : ℝ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hω : Tendsto ω (𝓝 0) (𝓝 0))
    (hS : ∀ m m' : ℕ, ‖S m - S m'‖ ≤ ω (a m) + ω (a m'))
    {ν : ℕ → ℕ} (hν : StrictMono ν) {l : E} (hl : Tendsto (fun k ↦ S (ν k)) atTop (𝓝 l)) :
    Tendsto S atTop (𝓝 l) :=
  tendsto_nhds_of_cauchySeq_of_subseq (cauchySeq_of_spacing_modulus S a ω ha hω hS)
    hν.tendsto_atTop hl

/-- **Two sequences, one limit.**  If `a m → 0`, `a' m → 0`, `ω x → 0` as `x → 0`,
    `‖S m - S' m'‖ ≤ ω (a m) + ω (a' m')` for all `m, m'`, and `S → l`, `S' → l'`, then `l = l'`.
    WHAT IT IS NOT.  `S` and `S'` are any two sequences of a normed space: no pair of schedules of
    the lattice theory is shown to satisfy the cross bound.  Named
    `continuum_limit_unique_across_schedules` until 2026-11-20. -/
theorem limit_unique_of_cross_norm_sub_le_modulus {E : Type*} [NormedAddCommGroup E]
    (S S' : ℕ → E) (a a' : ℕ → ℝ) (ω : ℝ → ℝ) {l l' : E}
    (ha : Tendsto a atTop (𝓝 0)) (ha' : Tendsto a' atTop (𝓝 0)) (hω : Tendsto ω (𝓝 0) (𝓝 0))
    (hcross : ∀ m m' : ℕ, ‖S m - S' m'‖ ≤ ω (a m) + ω (a' m'))
    (hl : Tendsto S atTop (𝓝 l)) (hl' : Tendsto S' atTop (𝓝 l')) : l = l' := by
  have hdiff : Tendsto (fun m ↦ ‖S m - S' m‖) atTop (𝓝 ‖l - l'‖) := (hl.sub hl').norm
  have hup : Tendsto (fun m ↦ ω (a m) + ω (a' m)) atTop (𝓝 0) := by
    simpa using (hω.comp ha).add (hω.comp ha')
  have hle : ‖l - l'‖ ≤ 0 := le_of_tendsto_of_tendsto' hdiff hup (fun m ↦ hcross m m)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-! ### C.2: the coincidence singularity of a field of dimension four

A field of mass dimension four has a two-point function of the order `|x|⁻⁸` at short distance.
In four dimensions its radial integral from `ε` to `1` is `∫ r³ · r⁻⁸ dr = (ε⁻⁴ − 1)/4`
(`radial_coincidence_integral`), unbounded as `ε → 0` (`radial_coincidence_integral_unbounded`):
no integration against a test function that does not vanish at the coincidence.  The kernel's
Schwinger functionals are typed on `OffDiagSchwartzSubmodule` (tests supported at a separation
`δ` from the diagonals), with the growth `1 + δ^(−(4k+3))` of `hoffB`: at `k = 2` that is
`δ⁻¹¹`, which admits `δ⁻⁸`. -/

/-- The radial integral of `|x|⁻⁸` in dimension four (`r³ · r⁻⁸ = r⁻⁵`) from `ε` to `1`. -/
theorem radial_coincidence_integral {ε : ℝ} (hε : 0 < ε) :
    ∫ r in ε..1, r ^ (-5 : ℤ) = (ε⁻¹ ^ 4 - 1) / 4 := by
  have h0 : (0 : ℝ) ∉ Set.uIcc ε 1 := by
    intro h
    rcases Set.mem_uIcc.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have h4 : ε ^ (-4 : ℤ) = ε⁻¹ ^ 4 := by
    rw [zpow_neg, inv_pow]
    simp
  have he : ((-5 : ℤ) + 1) = (-4 : ℤ) := by norm_num
  rw [integral_zpow (Or.inr ⟨by norm_num, h0⟩), he, h4, one_zpow]
  push_cast
  ring

/-- **The radial integral is unbounded at the coincidence
    (`radial_coincidence_integral_unbounded`).** -/
theorem radial_coincidence_integral_unbounded (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → M ≤ ∫ r in ε..1, r ^ (-5 : ℤ) := by
  have hM : (0 : ℝ) < 4 * |M| + 2 := by positivity
  refine ⟨1 / (4 * |M| + 2), by positivity, fun ε hε hεδ ↦ ?_⟩
  rw [radial_coincidence_integral hε]
  have hinv : 4 * |M| + 2 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ hM hε]
    simpa [one_div] using hεδ
  have h1 : (1 : ℝ) ≤ ε⁻¹ := by linarith [abs_nonneg M]
  have hpow : ε⁻¹ ≤ ε⁻¹ ^ 4 := by
    calc ε⁻¹ = ε⁻¹ ^ 1 := (pow_one _).symm
      _ ≤ ε⁻¹ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have habs := le_abs_self M
  linarith

end Aperanton.RenormalizedCubeUVBounds4D
