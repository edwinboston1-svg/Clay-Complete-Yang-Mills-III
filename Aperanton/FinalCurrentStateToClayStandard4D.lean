/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# A family of symmetric contractions with a gap, three statements on limits, a cold chain from a
# transfer step, three criteria for cold values at unbounded couplings, and their assembly

Namespace `Aperanton.FinalCurrentStateToClayStandard4D`. The module is proved from Mathlib alone.
In it `A` is any function of a real number (a coupling) and a natural number (a side).

## What it proves
* `CS1` (`SO4Group`, `so4Act`, `ursell4Diag`, `ClayStandardYangMills4D`,
  `clay_norm_gap_iff_quad_gap`, `clay_vacuum_unique_and_ergodic_of_mass_gap`,
  `clay_excited_gap_upper_bound`). `SO4Group` is the set of the real `4 × 4` matrices `R` with
  `Rᵀ R = 1` and `det R = 1`; `so4Act R x = R x`; `ursell4Diag S₂ S₄ x = S₄ x x x x - 3 (S₂ x x)²`.
  `ClayStandardYangMills4D c_R ℓ` is a structure: a real Hilbert space `H`; a vector `Ω` of norm
  `1`; continuous linear maps `P t` with `P 0 = 1`, `P (s + t) = P s ∘ P t`, `⟨P t x, y⟩ =
  ⟨x, P t y⟩`, `P t Ω = Ω` and `‖P t x‖ ≤ ‖x‖` for `s, t ≥ 0`; a number `Δ > 0` with
  `Δ = log (20 / 17) / ℓ`; `‖P t ψ‖ ≤ e ^ (-Δ t) ‖ψ‖` and `⟨ψ, P t ψ⟩ ≤ e ^ (-Δ t) ‖ψ‖²` for
  `t ≥ 0` and `ψ ⊥ Ω`; `P t ψ = ψ` for every `t > 0` exactly when `ψ` is a multiple of `Ω`;
  `P t ψ → ⟨Ω, ψ⟩ Ω` as `t → ∞`; a vector `ψ_exc ⊥ Ω`, `ψ_exc ≠ 0`, with `t₀ > 0`, `ε > 0`,
  `‖ψ_exc‖² ≤ B`, `ε ≤ ⟨ψ_exc, P t₀ ψ_exc⟩` and `Δ ≤ log (B / ε) / t₀`; a function `S₂` of two
  points of `ℝ⁴` and a function `S₄` of four, each unchanged when all its points are moved by one
  element of `SO4Group`; a point `x_ng` with `ursell4Diag S₂ S₄ x_ng ≠ 0`. For maps `P t` with
  `P (s + t) = P s ∘ P t` and `⟨P t x, y⟩ = ⟨x, P t y⟩` (`s, t ≥ 0`): the bound
  `‖P t ψ‖ ≤ e ^ (-Δ t) ‖ψ‖` for all `t ≥ 0`, `ψ ⊥ Ω` is equivalent to the bound
  `⟨ψ, P t ψ⟩ ≤ e ^ (-Δ t) ‖ψ‖²` for all `t ≥ 0`, `ψ ⊥ Ω`. If `‖Ω‖ = 1`, `Δ > 0`, `P t Ω = Ω`
  and the first bound holds, then `P t ψ = ψ` for every `t > 0` exactly when `ψ` is a multiple
  of `Ω`, and `P t ψ → ⟨Ω, ψ⟩ Ω` as `t → ∞`. If `t₀, ε > 0`, `ε ≤ ⟨ψ, φ⟩ ≤ e ^ (-Δ t₀) ‖ψ‖²`
  and `‖ψ‖² ≤ B`, then `ψ ≠ 0`, `B > 0` and `Δ ≤ log (B / ε) / t₀`.
* `CS2` (`continuum_mass_gap_of_lattice_cold_ladder`,
  `continuum_so4_invariance_of_dim6_suppression`,
  `continuum_nongaussian_of_uniform_ursell4_floor`). For `ℓ > 0`, numbers `a m > 0` with
  `a m → 0`, natural numbers `N m` with `N m * a m = ℓ`, and numbers `C_lat m k` with
  `C_lat m 0 ≥ 0`, `C_lat m k ≤ e ^ (-(log (20 / 17) / N m) k) C_lat m 0`, `C_lat m 0 → C_cont 0`
  and `C_lat m ⌊t / a m⌋ → C_cont t` for every `t ≥ 0`: `C_cont t ≤ e ^ (-(log (20 / 17) / ℓ) t)
  C_cont 0` for every `t ≥ 0`. For a map `act` of `SO4Group` on a type `X`, numbers `a m → 0` and
  functions `S_lat m → S_cont` pointwise such that every `R`, `x` have a constant `C` with
  `|S_lat m (act R x) - S_lat m x| ≤ C (a m)²` for every `m`: `S_cont (act R x) = S_cont x`. For
  real sequences `S₂_lat → S₂`, `S₄_lat → S₄` with `c₄ ≤ |S₄_lat m - 3 (S₂_lat m)²|` for all
  large `m`, `c₄ > 0`: `c₄ ≤ |S₄ - 3 S₂²|` and `S₄ - 3 S₂² ≠ 0`.
* `CS3` (`twoLoopStep`, `BalabanUVTransferStep4D`, `uv_cold_chain_of_balaban_transfer`).
  `twoLoopStep c₁ y = y + c₁ log 2 + (51 / 121) c₁² log 2 / y`.
  `BalabanUVTransferStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP` is the statement: `c₁, β_uv₀, κ_KP > 0`,
  `C_β, C₂, C_bd ≥ 0`, `A ≥ 0`, and every side `N ≥ 1` and coupling `y ≥ β_uv₀` with
  `A y N ≤ 1 / 80` have a coupling `y'` with `|y' - twoLoopStep c₁ y| ≤ C_β / y²` and
  `A y' (2 N) ≤ 68 (A y N)² + C_bd (2 C₂ / y ^ (3 / 2))`. FROM that statement and values
  `A y M ≤ 1 / 80`, `M ≥ 1`, at unbounded couplings `y`: there are `M ≥ 1` and sequences `y`,
  `err` with `err m ≥ 0`, `err` summable, `c₁ ≤ y m`, `A (y m) (2 ^ m M) ≤ 1 / 80`,
  `|y (m + 1) - twoLoopStep c₁ (y m)| ≤ err m`, `2 C₂ / (y m) ^ (3 / 2) < κ_KP` and `y m → ∞`.
* `CS4` (`coldSetOf`, `IsTerminalHot`, `not_unboundedCold_iff_exists_terminal_hot`,
  `CrossoverToUnboundedCold4D`, `unboundedCold_of_crossover`). `coldSetOf A` is the set of the
  couplings `β` with `A β N ≤ 1 / 80` at some side `N ≥ 1`; `IsTerminalHot A x` says that `x > 0`
  and no `y ≥ x` is in that set. If the set is open and holds a positive number, then values
  `A y M ≤ 1 / 80` at unbounded couplings fail exactly when some `x` has `IsTerminalHot A x`.
  `CrossoverToUnboundedCold4D A` is one of three statements. The first: every `B` has `y ≥ B`,
  `M ≥ 1`, `H, F > 0` and `C` with `(161 / 162) H ≤ C²`, `C⁴ ≤ F` and
  `A y M ≤ 2 log H - log F`. The second: every `B` has `y ≥ B`, `M ≥ 1`, numbers
  `Z_h, Z_f, Z_f0 > 0`, `Z_h_eff` and `gap` with `Z_h ≤ Z_h_eff`, `log Z_f0 - gap ≤ log Z_f`,
  `(2 log Z_h_eff - log Z_f0) + gap ≤ 1 / 80` and `A y M ≤ 2 log Z_h - log Z_f`. The third: the
  set `coldSetOf A` is open, holds a positive number, and no `x` has `IsTerminalHot A x`. Each
  of the three gives values `A y M ≤ 1 / 80`, `M ≥ 1`, at unbounded couplings `y`.
* `CS5` (`FinalCurrentStateLedger4D`, `finalCurrentStateLedger4D_proved`,
  `ContinuumSchwingerLimitData4D`, `FinalClayFrontierPremises4D`,
  `final_current_state_to_clay_standard_4D`). `FinalCurrentStateLedger4D` is six statements on
  numbers, and they hold: `∫ k in (Λ / b)..Λ, k⁻¹ = log b` for `Λ > 0`, `b > 1`;
  `(-4 c + c / 3) (log 2 / (8 π²)) = -(11 / (24 π²)) c log 2`; `68 (1 / 80)² + 3 / 1600 = 1 / 80`;
  `323 / 25921 < 1 / 80`; `0 < log (20 / 17)`; `(1 / 4) ^ m → 0`.
  `ContinuumSchwingerLimitData4D ℓ M y` is a structure: `H`, `Ω`, `P` as above; numbers
  `C_lat ψ m k` with, for `ψ ⊥ Ω`, `C_lat ψ m 0 ≥ 0`, `C_lat ψ m 0 → ‖ψ‖²`,
  `C_lat ψ m ⌊t / (ℓ / (2 ^ m M))⌋ → ⟨ψ, P t ψ⟩` for `t ≥ 0`, and
  `C_lat ψ m k ≤ e ^ (-(log (20 / 17) / (2 ^ m M)) k) C_lat ψ m 0`; a vector `ψ_exc ⊥ Ω` with
  `t₀, ε > 0`, `‖ψ_exc‖² ≤ B` and `ε ≤ ⟨ψ_exc, P t₀ ψ_exc⟩`; functions `S₂_lat m → S₂` and
  `S₄_lat m → S₄` pointwise, whose change under each element of `SO4Group` at each set of points
  is at most a constant times `(ℓ / (2 ^ m M))²`; a point `x_ng` and `c₄ > 0` with
  `c₄ ≤ |ursell4Diag (S₂_lat m) (S₄_lat m) x_ng|` for all large `m`.
  `FinalClayFrontierPremises4D A c_R ℓ` is a structure of three parts: `crossover`, a
  `CrossoverToUnboundedCold4D A`; `uv_step`, a `BalabanUVTransferStep4D A c₁ …` at
  `c₁ = (11 / (24 π²)) c_R`; and `continuum_limit`, which gives a
  `ContinuumSchwingerLimitData4D ℓ M y` for every `M ≥ 1` and every sequence `y` with `c₁ ≤ y m`,
  `A (y m) (2 ^ m M) ≤ 1 / 80`, steps within a summable `err m ≥ 0` of `twoLoopStep c₁`, and
  `y m → ∞`. THE ASSEMBLY (`final_current_state_to_clay_standard_4D`): for `ℓ > 0`, FROM a
  `FinalClayFrontierPremises4D A c_R ℓ` there are a `ClayStandardYangMills4D c_R ℓ` named `𝒯`,
  `M ≥ 1` and sequences `y`, `err` with `0 < 𝒯.Δ`, `𝒯.Δ = log (20 / 17) / ℓ`, `err` summable,
  `A (y m) (2 ^ m M) ≤ 1 / 80` for every `m` and `y m → ∞`. The space, the vector, the maps and
  the functions `S₂`, `S₄` of `𝒯` are those of the part `continuum_limit` at that `M` and `y`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.induction false
set_option linter.unusedDecidableInType false

namespace Aperanton.FinalCurrentStateToClayStandard4D
open Filter Set Topology Finset
open scoped BigOperators Matrix

noncomputable section

/-! ## Section 1 (`CS1`). A family of symmetric contractions with a gap -/

section ClayStandardSpec

/-- The real `4 × 4` matrices `R` with `Rᵀ * R = 1` and `R.det = 1`. -/
def SO4Group : Type := { R : Matrix (Fin 4) (Fin 4) ℝ // Rᵀ * R = 1 ∧ R.det = 1 }

/-- The point `R *ᵥ x`, for `R` in `SO4Group` and `x : Fin 4 → ℝ`. -/
def so4Act (R : SO4Group) (x : Fin 4 → ℝ) : Fin 4 → ℝ := R.1.mulVec x

/-- The number `S₄ x x x x - 3 * (S₂ x x) ^ 2`. -/
def ursell4Diag (S₂ : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (S₄ : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  S₄ x x x x - 3 * (S₂ x x) ^ 2

/-- **`ClayStandardYangMills4D c_R ℓ`.** A real Hilbert space `H` with a vector `Ω` of norm `1`;
    continuous linear maps `P t`, symmetric contractions for `t ≥ 0` with `P 0 = 1`,
    `P (s + t) = (P s).comp (P t)` and `P t Ω = Ω`; a number `Δ > 0`, equal to
    `log (20 / 17) / ℓ`, with `‖P t ψ‖ ≤ exp (-Δ * t) * ‖ψ‖` and
    `⟪ψ, P t ψ⟫ ≤ exp (-Δ * t) * ‖ψ‖ ^ 2` for `t ≥ 0` and `⟪Ω, ψ⟫ = 0`; the vectors fixed by
    every `P t`, `t > 0`, are the multiples of `Ω`; `P t ψ` tends to `⟪Ω, ψ⟫ • Ω`; a vector
    `ψ_exc ≠ 0` with `⟪Ω, ψ_exc⟫ = 0`, `‖ψ_exc‖ ^ 2 ≤ B_exc`, `ε_exc ≤ ⟪ψ_exc, P t₀ ψ_exc⟫` and
    `Δ ≤ log (B_exc / ε_exc) / t₀`; functions `S₂` of two points and `S₄` of four points of
    `Fin 4 → ℝ`, unchanged when all points are moved by one element of `SO4Group`; a point
    `x_ng` with `ursell4Diag S₂ S₄ x_ng ≠ 0`. -/
structure ClayStandardYangMills4D (c_R ℓ : ℝ) where
  /-- The space. -/
  H : Type
  [instNormed : NormedAddCommGroup H]
  [instInner : InnerProductSpace ℝ H]
  [instComplete : CompleteSpace H]
  /-- The vector of norm `1`. -/
  Ω : H
  hΩ_norm : ‖Ω‖ = 1
  /-- The family of maps. -/
  P : ℝ → (H →L[ℝ] H)
  hP_zero : P 0 = ContinuousLinearMap.id ℝ H
  hP_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t)
  hP_symm : ∀ t : ℝ, 0 ≤ t → ∀ x y : H, inner ℝ (P t x) y = inner ℝ x (P t y)
  hP_vac : ∀ t : ℝ, 0 ≤ t → P t Ω = Ω
  hP_contr : ∀ t : ℝ, 0 ≤ t → ∀ x : H, ‖P t x‖ ≤ ‖x‖
  /-- The rate. -/
  Δ : ℝ
  hΔ_pos : 0 < Δ
  hΔ_eq : Δ = Real.log (20 / 17) / ℓ
  hgap_norm : ∀ t : ℝ, 0 ≤ t → ∀ ψ : H, inner ℝ Ω ψ = 0 →
    ‖P t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖
  hgap_quad : ∀ t : ℝ, 0 ≤ t → ∀ ψ : H, inner ℝ Ω ψ = 0 →
    inner ℝ ψ (P t ψ) ≤ Real.exp (-Δ * t) * ‖ψ‖ ^ 2
  hvac_unique : ∀ ψ : H, (∀ t : ℝ, 0 < t → P t ψ = ψ) ↔ ∃ c : ℝ, ψ = c • Ω
  hvac_ergodic : ∀ ψ : H, Tendsto (fun t : ℝ ↦ P t ψ) atTop (nhds (inner ℝ Ω ψ • Ω))
  /-- A vector orthogonal to `Ω`, not zero. -/
  ψ_exc : H
  t₀ : ℝ
  B_exc : ℝ
  ε_exc : ℝ
  ht₀_pos : 0 < t₀
  hε_pos : 0 < ε_exc
  hψ_orth : inner ℝ Ω ψ_exc = 0
  hψ_ne : ψ_exc ≠ 0
  hψ_norm_le : ‖ψ_exc‖ ^ 2 ≤ B_exc
  hψ_surv : ε_exc ≤ inner ℝ ψ_exc (P t₀ ψ_exc)
  hΔ_upper : Δ ≤ Real.log (B_exc / ε_exc) / t₀
  /-- The function of two points. -/
  S₂ : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ
  /-- The function of four points. -/
  S₄ : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ
  hS₂_so4 : ∀ (R : SO4Group) (x y : Fin 4 → ℝ), S₂ (so4Act R x) (so4Act R y) = S₂ x y
  hS₄_so4 : ∀ (R : SO4Group) (x₁ x₂ x₃ x₄ : Fin 4 → ℝ),
    S₄ (so4Act R x₁) (so4Act R x₂) (so4Act R x₃) (so4Act R x₄) = S₄ x₁ x₂ x₃ x₄
  /-- A point at which `ursell4Diag S₂ S₄` is not zero. -/
  x_ng : Fin 4 → ℝ
  hnon_gauss : ursell4Diag S₂ S₄ x_ng ≠ 0

attribute [instance] ClayStandardYangMills4D.instNormed
attribute [instance] ClayStandardYangMills4D.instInner
attribute [instance] ClayStandardYangMills4D.instComplete

/-- **`CS1a` (`clay_norm_gap_iff_quad_gap`).** For continuous linear maps `P t` of a real inner
    product space with `P (s + t) = (P s).comp (P t)` and `⟪P t x, y⟫ = ⟪x, P t y⟫` for
    `s, t ≥ 0`: the bound `‖P t ψ‖ ≤ exp (-Δ * t) * ‖ψ‖` for all `t ≥ 0` and all `ψ` with
    `⟪Ω, ψ⟫ = 0` holds if and only if the bound `⟪ψ, P t ψ⟫ ≤ exp (-Δ * t) * ‖ψ‖ ^ 2` holds for
    all such `t` and `ψ`. -/
theorem clay_norm_gap_iff_quad_gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : H} {P : ℝ → (H →L[ℝ] H)} {Δ : ℝ}
    (hP_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t))
    (hP_symm : ∀ t : ℝ, 0 ≤ t → ∀ x y : H, inner ℝ (P t x) y = inner ℝ x (P t y)) :
    (∀ t : ℝ, 0 ≤ t → ∀ ψ : H, inner ℝ Ω ψ = 0 → ‖P t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖) ↔
      (∀ t : ℝ, 0 ≤ t → ∀ ψ : H, inner ℝ Ω ψ = 0 →
        inner ℝ ψ (P t ψ) ≤ Real.exp (-Δ * t) * ‖ψ‖ ^ 2) := by
  constructor
  · intro hnorm t ht ψ hψ
    have hcs : inner ℝ ψ (P t ψ) ≤ ‖ψ‖ * ‖P t ψ‖ := real_inner_le_norm ψ (P t ψ)
    have h1 := hnorm t ht ψ hψ
    calc inner ℝ ψ (P t ψ) ≤ ‖ψ‖ * ‖P t ψ‖ := hcs
      _ ≤ ‖ψ‖ * (Real.exp (-Δ * t) * ‖ψ‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg ψ)
      _ = Real.exp (-Δ * t) * ‖ψ‖ ^ 2 := by ring
  · intro hquad t ht ψ hψ
    have h2t : 0 ≤ t + t := by linarith
    have hcomp : P t (P t ψ) = P (t + t) ψ := by
      rw [hP_add t t ht ht, ContinuousLinearMap.comp_apply]
    have hsq : ‖P t ψ‖ ^ 2 = inner ℝ ψ (P (t + t) ψ) := by
      rw [← real_inner_self_eq_norm_sq, hP_symm t ht ψ (P t ψ), hcomp]
    have hq := hquad (t + t) h2t ψ hψ
    have hexp : Real.exp (-Δ * (t + t)) * ‖ψ‖ ^ 2 = (Real.exp (-Δ * t) * ‖ψ‖) ^ 2 := by
      rw [mul_pow, sq (Real.exp (-Δ * t)), ← Real.exp_add]
      congr 2
      ring
    rw [← hsq, hexp] at hq
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg ψ)) two_ne_zero).mp hq

/-- **`CS1b` (`clay_vacuum_unique_and_ergodic_of_mass_gap`).** For a vector `Ω` of norm `1`, a
    number `Δ > 0` and continuous linear maps `P t` with `P t Ω = Ω` and
    `‖P t φ‖ ≤ exp (-Δ * t) * ‖φ‖` for `t ≥ 0` and `⟪Ω, φ⟫ = 0`: a vector `ψ` has `P t ψ = ψ`
    for every `t > 0` if and only if it is a multiple of `Ω`; and `P t ψ` tends to `⟪Ω, ψ⟫ • Ω`
    as `t → ∞`, for every `ψ`. -/
theorem clay_vacuum_unique_and_ergodic_of_mass_gap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : H} (hΩ : ‖Ω‖ = 1) {P : ℝ → (H →L[ℝ] H)} {Δ : ℝ} (hΔ : 0 < Δ)
    (hP_vac : ∀ t : ℝ, 0 ≤ t → P t Ω = Ω)
    (hgap_norm : ∀ t : ℝ, 0 ≤ t → ∀ φ : H, inner ℝ Ω φ = 0 →
      ‖P t φ‖ ≤ Real.exp (-Δ * t) * ‖φ‖) :
    (∀ ψ : H, (∀ t : ℝ, 0 < t → P t ψ = ψ) ↔ ∃ c : ℝ, ψ = c • Ω) ∧
      (∀ ψ : H, Tendsto (fun t : ℝ ↦ P t ψ) atTop (nhds (inner ℝ Ω ψ • Ω))) := by
  have hΩ_inner : inner ℝ Ω Ω = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hΩ, one_pow]
  have hdecomp : ∀ (ψ : H) (t : ℝ), 0 ≤ t →
      ‖P t ψ - inner ℝ Ω ψ • Ω‖ ≤ Real.exp (-Δ * t) * ‖ψ - inner ℝ Ω ψ • Ω‖ := by
    intro ψ t ht
    have hφ_orth : inner ℝ Ω (ψ - inner ℝ Ω ψ • Ω) = (0 : ℝ) := by
      rw [inner_sub_right, real_inner_smul_right, hΩ_inner, mul_one, sub_self]
    have hP_sub : P t ψ - inner ℝ Ω ψ • Ω = P t (ψ - inner ℝ Ω ψ • Ω) := by
      rw [map_sub, map_smul, hP_vac t ht]
    rw [hP_sub]
    exact hgap_norm t ht _ hφ_orth
  constructor
  · intro ψ
    constructor
    · intro hfix
      refine ⟨inner ℝ Ω ψ, ?_⟩
      have h1 := hdecomp ψ 1 zero_le_one
      rw [hfix 1 zero_lt_one, mul_one] at h1
      have hexp_lt : Real.exp (-Δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hn := norm_nonneg (ψ - inner ℝ Ω ψ • Ω)
      have hnorm0 : ‖ψ - inner ℝ Ω ψ • Ω‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖ψ - inner ℝ Ω ψ • Ω‖ := lt_of_le_of_ne hn (Ne.symm hne)
        have hlt := mul_lt_mul_of_pos_right hexp_lt hpos
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    · rintro ⟨c, rfl⟩ t ht
      rw [map_smul, hP_vac t ht.le]
  · intro ψ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlin : Tendsto (fun t : ℝ ↦ -Δ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hΔ)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-Δ * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    have hdom : Tendsto (fun t : ℝ ↦ Real.exp (-Δ * t) * ‖ψ - inner ℝ Ω ψ • Ω‖) atTop
        (nhds 0) := by
      have h := hexp.mul_const ‖ψ - inner ℝ Ω ψ • Ω‖
      rwa [zero_mul] at h
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hdecomp ψ t ht⟩) hdom

/-- **`CS1c` (`clay_excited_gap_upper_bound`).** In a real inner product space: if `t₀ > 0`,
    `ε > 0`, `ε ≤ ⟪ψ, Pψ⟫ ≤ exp (-Δ * t₀) * ‖ψ‖ ^ 2` and `‖ψ‖ ^ 2 ≤ B`, then `ψ ≠ 0`, `0 < B`
    and `Δ ≤ log (B / ε) / t₀`. -/
theorem clay_excited_gap_upper_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Δ t₀ B ε : ℝ} (ht₀ : 0 < t₀) (hε : 0 < ε) {ψ Pψ : H}
    (hdecay : inner ℝ ψ Pψ ≤ Real.exp (-Δ * t₀) * ‖ψ‖ ^ 2) (hB : ‖ψ‖ ^ 2 ≤ B)
    (hsurv : ε ≤ inner ℝ ψ Pψ) : ψ ≠ 0 ∧ 0 < B ∧ Δ ≤ Real.log (B / ε) / t₀ := by
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hsurv
    linarith
  have hB_pos : 0 < B := lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hψ_ne) 2) hB
  have h1 : ε ≤ Real.exp (-Δ * t₀) * B :=
    hsurv.trans (hdecay.trans (mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le))
  have h2 : Real.exp (Δ * t₀) ≤ B / ε := by
    rw [le_div_iff₀ hε]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (Δ * t₀)).le
    rw [← mul_assoc, ← Real.exp_add, show Δ * t₀ + -Δ * t₀ = 0 by ring, Real.exp_zero,
      one_mul] at hmul
    linarith
  have h3 : Δ * t₀ ≤ Real.log (B / ε) := by
    have h := Real.log_le_log (Real.exp_pos (Δ * t₀)) h2
    rwa [Real.log_exp] at h
  exact ⟨hψ_ne, hB_pos, (le_div_iff₀ ht₀).mpr h3⟩

end ClayStandardSpec

/-! ## Section 2 (`CS2`). Three statements on limits -/

section ContinuumLimitBridges

/-- **`CS2a` (`continuum_mass_gap_of_lattice_cold_ladder`).** For `ℓ > 0`, numbers `a m > 0`
    with `a m → 0`, natural numbers `N m` with `N m * a m = ℓ`, and numbers `C_lat m k` with
    `C_lat m 0 ≥ 0`, `C_lat m k ≤ exp (-(log (20 / 17) / N m) * k) * C_lat m 0`,
    `C_lat m 0 → C_cont 0` and `C_lat m ⌊t / a m⌋₊ → C_cont t` for every `t ≥ 0`: for every
    `t ≥ 0`, `C_cont t ≤ exp (-(log (20 / 17) / ℓ) * t) * C_cont 0`. -/
theorem continuum_mass_gap_of_lattice_cold_ladder {ℓ : ℝ} (hℓ : 0 < ℓ) {a : ℕ → ℝ}
    (ha_pos : ∀ m, 0 < a m) (ha_zero : Tendsto a atTop (nhds 0)) {N : ℕ → ℕ}
    (hscale : ∀ m, (N m : ℝ) * a m = ℓ) {C_lat : ℕ → ℕ → ℝ} {C_cont : ℝ → ℝ}
    (hC0_lim : Tendsto (fun m : ℕ ↦ C_lat m 0) atTop (nhds (C_cont 0)))
    (hC_lim : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun m : ℕ ↦ C_lat m (Nat.floor (t / a m))) atTop (nhds (C_cont t)))
    (hlattice_gap : ∀ (m k : ℕ), C_lat m k ≤
      Real.exp (-(Real.log (20 / 17) / (N m : ℝ)) * (k : ℝ)) * C_lat m 0)
    (hC0_lat_nn : ∀ m, 0 ≤ C_lat m 0) :
    ∀ t : ℝ, 0 ≤ t → C_cont t ≤ Real.exp (-(Real.log (20 / 17) / ℓ) * t) * C_cont 0 := by
  intro t ht
  have hlog_pos : 0 < Real.log (20 / 17) := Real.log_pos (by norm_num)
  have hbound : ∀ m : ℕ, C_lat m (Nat.floor (t / a m)) ≤
      Real.exp (-(Real.log (20 / 17) / ℓ) * (t - a m)) * C_lat m 0 := by
    intro m
    have hN_pos : (0 : ℝ) < (N m : ℝ) := by
      have h1 := hscale m
      by_contra hle
      have h0 : (N m : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
      rw [h0, zero_mul] at h1
      linarith
    have hfl : t - a m < ((Nat.floor (t / a m) : ℕ) : ℝ) * a m := by
      have h1 := Nat.lt_floor_add_one (t / a m)
      have h2 := mul_lt_mul_of_pos_right h1 (ha_pos m)
      rw [div_mul_cancel₀ t (ha_pos m).ne', add_mul, one_mul] at h2
      linarith
    have hratio : (t - a m) / ℓ < ((Nat.floor (t / a m) : ℕ) : ℝ) / (N m : ℝ) := by
      rw [← hscale m, div_lt_div_iff₀ (mul_pos hN_pos (ha_pos m)) hN_pos]
      have hmul := mul_lt_mul_of_pos_right hfl hN_pos
      linarith
    have hexp_le : Real.exp (-(Real.log (20 / 17) / (N m : ℝ)) *
        ((Nat.floor (t / a m) : ℕ) : ℝ)) ≤
        Real.exp (-(Real.log (20 / 17) / ℓ) * (t - a m)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : Real.log (20 / 17) / ℓ * (t - a m) =
          Real.log (20 / 17) * ((t - a m) / ℓ) := by ring
      have h2 : (Real.log (20 / 17) / (N m : ℝ)) * ((Nat.floor (t / a m) : ℕ) : ℝ) =
          Real.log (20 / 17) * (((Nat.floor (t / a m) : ℕ) : ℝ) / (N m : ℝ)) := by ring
      have h3 := mul_lt_mul_of_pos_left hratio hlog_pos
      linarith
    exact (hlattice_gap m (Nat.floor (t / a m))).trans
      (mul_le_mul_of_nonneg_right hexp_le (hC0_lat_nn m))
  have harg : Tendsto (fun m : ℕ ↦ -(Real.log (20 / 17) / ℓ) * (t - a m)) atTop
      (nhds (-(Real.log (20 / 17) / ℓ) * t)) := by
    have h0 : Tendsto (fun m : ℕ ↦ t - a m) atTop (nhds (t - 0)) :=
      tendsto_const_nhds.sub ha_zero
    rw [sub_zero] at h0
    exact h0.const_mul _
  have hrhs_lim : Tendsto (fun m : ℕ ↦
      Real.exp (-(Real.log (20 / 17) / ℓ) * (t - a m)) * C_lat m 0) atTop
      (nhds (Real.exp (-(Real.log (20 / 17) / ℓ) * t) * C_cont 0)) :=
    ((Real.continuous_exp.tendsto _).comp harg).mul hC0_lim
  exact le_of_tendsto_of_tendsto (hC_lim t ht) hrhs_lim (Filter.Eventually.of_forall hbound)

/-- **`CS2b` (`continuum_so4_invariance_of_dim6_suppression`).** For a map `act` of `SO4Group`
    on a type `X`, numbers `a m → 0` and functions `S_lat m` on `X` with `S_lat m x → S_cont x`
    at every `x`: if every `R` and `x` have a constant `C` with
    `|S_lat m (act R x) - S_lat m x| ≤ C * (a m) ^ 2` for every `m`, then
    `S_cont (act R x) = S_cont x` for every `R` and `x`. -/
theorem continuum_so4_invariance_of_dim6_suppression {X : Type*} (act : SO4Group → X → X)
    {a : ℕ → ℝ} (ha_zero : Tendsto a atTop (nhds 0)) {S_lat : ℕ → X → ℝ} {S_cont : X → ℝ}
    (hlim : ∀ x : X, Tendsto (fun m ↦ S_lat m x) atTop (nhds (S_cont x)))
    (hdim6 : ∀ (R : SO4Group) (x : X), ∃ C : ℝ, ∀ m : ℕ,
      |S_lat m (act R x) - S_lat m x| ≤ C * (a m) ^ 2) :
    ∀ (R : SO4Group) (x : X), S_cont (act R x) = S_cont x := by
  intro R x
  obtain ⟨C, hC⟩ := hdim6 R x
  have h1 : Tendsto (fun m ↦ |S_lat m (act R x) - S_lat m x|) atTop
      (nhds |S_cont (act R x) - S_cont x|) := ((hlim (act R x)).sub (hlim x)).abs
  have h2 : Tendsto (fun m ↦ C * (a m) ^ 2) atTop (nhds 0) := by
    have hsq : Tendsto (fun m ↦ (a m) ^ 2) atTop (nhds (0 ^ 2)) := ha_zero.pow 2
    have h := hsq.const_mul C
    rwa [zero_pow two_ne_zero, mul_zero] at h
  have hle : |S_cont (act R x) - S_cont x| ≤ 0 :=
    le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall hC)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

/-- **`CS2c` (`continuum_nongaussian_of_uniform_ursell4_floor`).** For real sequences
    `S₂_lat → S₂` and `S₄_lat → S₄` and a number `c₄ > 0` with
    `c₄ ≤ |S₄_lat m - 3 * (S₂_lat m) ^ 2|` for all large `m`: `c₄ ≤ |S₄ - 3 * S₂ ^ 2|` and
    `S₄ - 3 * S₂ ^ 2 ≠ 0`. -/
theorem continuum_nongaussian_of_uniform_ursell4_floor {S₂_lat S₄_lat : ℕ → ℝ} {S₂ S₄ c₄ : ℝ}
    (hc₄ : 0 < c₄) (h2 : Tendsto S₂_lat atTop (nhds S₂)) (h4 : Tendsto S₄_lat atTop (nhds S₄))
    (hfloor : ∀ᶠ m : ℕ in atTop, c₄ ≤ |S₄_lat m - 3 * (S₂_lat m) ^ 2|) :
    c₄ ≤ |S₄ - 3 * S₂ ^ 2| ∧ S₄ - 3 * S₂ ^ 2 ≠ 0 := by
  have ht : Tendsto (fun m ↦ |S₄_lat m - 3 * (S₂_lat m) ^ 2|) atTop
      (nhds |S₄ - 3 * S₂ ^ 2|) := (h4.sub ((h2.pow 2).const_mul 3)).abs
  have hle : c₄ ≤ |S₄ - 3 * S₂ ^ 2| := ge_of_tendsto ht hfloor
  refine ⟨hle, ?_⟩
  intro h0
  rw [h0, abs_zero] at hle
  linarith

end ContinuumLimitBridges

/-! ## Section 3 (`CS3`). A cold chain from a transfer step -/

section BalabanUVToColdChain

/-- The number `y + c₁ * log 2 + (51 / 121) * c₁ ^ 2 * log 2 / y`. -/
def twoLoopStep (c₁ y : ℝ) : ℝ := y + c₁ * Real.log 2 + (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y

/-- **`BalabanUVTransferStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP`.** The statement on a function `A`
    of a coupling and a side: `c₁`, `β_uv₀`, `κ_KP` are positive, `C_β`, `C₂`, `C_bd` and `A` are
    non-negative, and every side `N ≥ 1` and coupling `y ≥ β_uv₀` with `A y N ≤ 1 / 80` have a
    coupling `y'` with `|y' - twoLoopStep c₁ y| ≤ C_β / y ^ 2` and
    `A y' (2 * N) ≤ 68 * (A y N) ^ 2 + C_bd * (2 * C₂ / y ^ (3 / 2))`. -/
structure BalabanUVTransferStep4D (A : ℝ → ℕ → ℝ) (c₁ β_uv₀ C_β C₂ C_bd κ_KP : ℝ) : Prop where
  hc₁ : 0 < c₁
  hβ₀ : 0 < β_uv₀
  hCβ : 0 ≤ C_β
  hC₂ : 0 ≤ C₂
  hCbd : 0 ≤ C_bd
  hκ : 0 < κ_KP
  hA_nn : ∀ y N, 0 ≤ A y N
  hstep : ∀ (N : ℕ) (y : ℝ), 1 ≤ N → β_uv₀ ≤ y → A y N ≤ 1 / 80 →
    ∃ y' : ℝ, |y' - twoLoopStep c₁ y| ≤ C_β / y ^ 2 ∧
      A y' (2 * N) ≤ 68 * (A y N) ^ 2 + C_bd * ((2 * C₂) / y ^ (3 / 2 : ℝ))

/-- A sequence of reals built one step at a time from a statement that passes from each index
    to the next. -/
theorem exists_seq_of_step {P : ℕ → ℝ → Prop} {Q : ℕ → ℝ → ℝ → Prop}
    (h0 : ∃ y, P 0 y) (hs : ∀ m y, P m y → ∃ y', P (m + 1) y' ∧ Q m y y') :
    ∃ f : ℕ → ℝ, (∀ m, P m (f m)) ∧ ∀ m, Q m (f m) (f (m + 1)) := by
  obtain ⟨y₀, hy₀⟩ := h0
  let nxt : ∀ m : ℕ, {y : ℝ // P m y} → {y : ℝ // P (m + 1) y} := fun m st ↦
    ⟨Classical.choose (hs m st.1 st.2), (Classical.choose_spec (hs m st.1 st.2)).1⟩
  let g : ∀ m : ℕ, {y : ℝ // P m y} := fun m ↦
    Nat.rec (motive := fun m ↦ {y : ℝ // P m y}) ⟨y₀, hy₀⟩ (fun m st ↦ nxt m st) m
  exact ⟨fun m ↦ (g m).1, fun m ↦ (g m).2,
    fun m ↦ (Classical.choose_spec (hs m (g m).1 (g m).2)).2⟩

/-- **`CS3` (`uv_cold_chain_of_balaban_transfer`).** FROM a `BalabanUVTransferStep4D` of `A` and
    values `A y M ≤ 1 / 80` with `M ≥ 1` at unbounded couplings `y`: there are `M ≥ 1` and
    sequences `y`, `err` with `err m ≥ 0`, `err` summable, `c₁ ≤ y m`,
    `A (y m) (2 ^ m * M) ≤ 1 / 80`, `|y (m + 1) - twoLoopStep c₁ (y m)| ≤ err m`,
    `2 * C₂ / (y m) ^ (3 / 2) < κ_KP` for every `m`, and `y m → ∞`. The bound of the doubled
    side is `68 * (1 / 80) ^ 2 + 3 / 1600 = 1 / 80`. -/
theorem uv_cold_chain_of_balaban_transfer {A : ℝ → ℕ → ℝ} {c₁ β_uv₀ C_β C₂ C_bd κ_KP : ℝ}
    (hUV : BalabanUVTransferStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP)
    (hunb : ∀ B : ℝ, ∃ y : ℝ, B ≤ y ∧ ∃ M : ℕ, 1 ≤ M ∧ A y M ≤ 1 / 80) :
    ∃ (M : ℕ) (y err : ℕ → ℝ), 1 ≤ M ∧ (∀ m, 0 ≤ err m) ∧ Summable err ∧ (∀ m, c₁ ≤ y m) ∧
      (∀ m, A (y m) (2 ^ m * M) ≤ 1 / 80) ∧
      (∀ m, |y (m + 1) - twoLoopStep c₁ (y m)| ≤ err m) ∧
      (∀ m, (2 * C₂) / (y m) ^ (3 / 2 : ℝ) < κ_KP) ∧ Tendsto y atTop atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₁ : 0 < c₁ := hUV.hc₁
  have ha : 0 < c₁ * Real.log 2 := mul_pos hc₁ hlog2
  have hb : 0 < (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 := by positivity
  have hT : ∀ y : ℝ, twoLoopStep c₁ y =
      y + c₁ * Real.log 2 + (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y := fun _ ↦ rfl
  obtain ⟨B₀, hB_uv, hB_c, hB_one, hB_a, hB_sq, hB_KP, hB_bd⟩ : ∃ B₀ : ℝ, β_uv₀ ≤ B₀ ∧
      c₁ ≤ B₀ ∧ 1 ≤ B₀ ∧ c₁ * Real.log 2 / 2 ≤ B₀ ∧
      Real.sqrt (2 * C_β / (c₁ * Real.log 2)) < B₀ ∧ 2 * C₂ / κ_KP < B₀ ∧
      3200 * C_bd * C₂ / 3 < B₀ := by
    refine ⟨max (max (max β_uv₀ c₁) (max 1 (c₁ * Real.log 2 / 2)))
      (max (Real.sqrt (2 * C_β / (c₁ * Real.log 2)) + 1)
        (max (2 * C₂ / κ_KP + 1) (3200 * C_bd * C₂ / 3 + 1))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    · exact lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _))
    · exact lt_of_lt_of_le (lt_add_one _)
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · exact lt_of_lt_of_le (lt_add_one _)
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hB_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB_one
  have hy_le_rpow : ∀ y : ℝ, B₀ ≤ y → y ≤ y ^ (3 / 2 : ℝ) := by
    intro y hy
    have hy1 : 1 ≤ y := hB_one.trans hy
    have h1 := Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    rwa [Real.rpow_one] at h1
  have hrem_half : ∀ y : ℝ, B₀ ≤ y → C_β / y ^ 2 ≤ c₁ * Real.log 2 / 2 := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hB_pos hy
    have h1 : 2 * C_β / (c₁ * Real.log 2) < y ^ 2 :=
      (Real.sqrt_lt' hy_pos).mp (lt_of_lt_of_le hB_sq hy)
    have h2 : 2 * C_β < y ^ 2 * (c₁ * Real.log 2) := (div_lt_iff₀ ha).mp h1
    rw [div_le_iff₀ (pow_pos hy_pos 2)]
    linarith
  have hKP_ok : ∀ y : ℝ, B₀ ≤ y → (2 * C₂) / y ^ (3 / 2 : ℝ) < κ_KP := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hB_pos hy
    have h1 : (2 * C₂) / y ^ (3 / 2 : ℝ) ≤ (2 * C₂) / y :=
      div_le_div_of_nonneg_left (by linarith [hUV.hC₂]) hy_pos (hy_le_rpow y hy)
    have h2 : (2 * C₂) / y < κ_KP := by
      rw [div_lt_iff₀ hy_pos]
      have h3 := (div_lt_iff₀ hUV.hκ).mp (lt_of_lt_of_le hB_KP hy)
      linarith
    exact h1.trans_lt h2
  have hbd_ok : ∀ y : ℝ, B₀ ≤ y → C_bd * ((2 * C₂) / y ^ (3 / 2 : ℝ)) ≤ 3 / 1600 := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hB_pos hy
    have h1 : (2 * C₂) / y ^ (3 / 2 : ℝ) ≤ (2 * C₂) / y :=
      div_le_div_of_nonneg_left (by linarith [hUV.hC₂]) hy_pos (hy_le_rpow y hy)
    have h2 : C_bd * ((2 * C₂) / y) ≤ 3 / 1600 := by
      rw [mul_div_assoc', div_le_iff₀ hy_pos]
      have h3 : 3200 * C_bd * C₂ / 3 ≤ y := (lt_of_lt_of_le hB_bd hy).le
      linarith
    exact (mul_le_mul_of_nonneg_left h1 hUV.hCbd).trans h2
  obtain ⟨y₀, hy₀, M, hM, hcold₀⟩ := hunb B₀
  have hs : ∀ (m : ℕ) (y : ℝ),
      (B₀ + (m : ℝ) * (c₁ * Real.log 2 / 2) ≤ y ∧ A y (2 ^ m * M) ≤ 1 / 80) →
      ∃ y' : ℝ, (B₀ + ((m + 1 : ℕ) : ℝ) * (c₁ * Real.log 2 / 2) ≤ y' ∧
        A y' (2 ^ (m + 1) * M) ≤ 1 / 80) ∧ |y' - twoLoopStep c₁ y| ≤ C_β / y ^ 2 := by
    rintro m y ⟨hy, hcold⟩
    have hmnn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2 / 2) :=
      mul_nonneg (Nat.cast_nonneg m) (by linarith)
    have hyB : B₀ ≤ y := by linarith
    have hy0 : 0 < y := lt_of_lt_of_le hB_pos hyB
    obtain ⟨y', hy', hc'⟩ := hUV.hstep (2 ^ m * M) y
      (Nat.mul_pos (pow_pos two_pos m) hM) (hB_uv.trans hyB) hcold
    refine ⟨y', ⟨?_, ?_⟩, hy'⟩
    · have h1 := (abs_le.mp hy').1
      have h2 := hrem_half y hyB
      have h3 : 0 < ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / y := div_pos hb hy0
      rw [hT] at h1
      push_cast
      linarith
    · have e : 2 ^ (m + 1) * M = 2 * (2 ^ m * M) := by ring
      rw [e]
      have hsq : (A y (2 ^ m * M)) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (hUV.hA_nn y (2 ^ m * M)) hcold 2
      have hbd := hbd_ok y hyB
      linarith
  obtain ⟨f, hP, hQ⟩ := exists_seq_of_step
    (P := fun m y ↦ B₀ + (m : ℝ) * (c₁ * Real.log 2 / 2) ≤ y ∧ A y (2 ^ m * M) ≤ 1 / 80)
    (Q := fun _ y y' ↦ |y' - twoLoopStep c₁ y| ≤ C_β / y ^ 2)
    ⟨y₀, by simpa using hy₀, by simpa using hcold₀⟩ hs
  have hgrow : ∀ m : ℕ, B₀ + (m : ℝ) * (c₁ * Real.log 2 / 2) ≤ f m := fun m ↦ (hP m).1
  have hfB : ∀ m : ℕ, B₀ ≤ f m := by
    intro m
    have h1 := hgrow m
    have h2 : 0 ≤ (m : ℝ) * (c₁ * Real.log 2 / 2) :=
      mul_nonneg (Nat.cast_nonneg m) (by linarith)
    linarith
  have hsum : Summable (fun m : ℕ ↦ C_β / f m ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hp1 : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr hp
    have hp2 := hp1.mul_left (C_β / (c₁ * Real.log 2 / 2) ^ 2)
    refine Summable.of_nonneg_of_le (fun m ↦ div_nonneg hUV.hCβ (sq_nonneg _)) (fun m ↦ ?_) hp2
    have hpos : 0 < c₁ * Real.log 2 / 2 * ((m + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      positivity
    have hlin : c₁ * Real.log 2 / 2 * ((m + 1 : ℕ) : ℝ) ≤ f m := by
      have h1 := hgrow m
      push_cast
      linarith
    have hsq : (c₁ * Real.log 2 / 2 * ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ f m ^ 2 :=
      pow_le_pow_left₀ hpos.le hlin 2
    calc C_β / f m ^ 2
        ≤ C_β / (c₁ * Real.log 2 / 2 * ((m + 1 : ℕ) : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left hUV.hCβ (pow_pos hpos 2) hsq
      _ = C_β / (c₁ * Real.log 2 / 2) ^ 2 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by ring
  have htend : Tendsto f atTop atTop :=
    tendsto_atTop_mono hgrow (tendsto_atTop_add_const_left atTop B₀
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)))
  exact ⟨M, f, fun m ↦ C_β / f m ^ 2, hM, fun m ↦ div_nonneg hUV.hCβ (sq_nonneg _), hsum,
    fun m ↦ hB_c.trans (hfB m), fun m ↦ (hP m).2, hQ, fun m ↦ hKP_ok _ (hfB m), htend⟩

end BalabanUVToColdChain

/-! ## Section 4 (`CS4`). Three criteria for cold values at unbounded couplings -/

section CrossoverBridges

/-- The set of the couplings `β` with `A β N ≤ 1 / 80` at some side `N ≥ 1`. -/
def coldSetOf (A : ℝ → ℕ → ℝ) : Set ℝ := { β : ℝ | ∃ N : ℕ, 1 ≤ N ∧ A β N ≤ 1 / 80 }

/-- The statement that `x > 0` and no `y ≥ x` lies in `coldSetOf A`. -/
def IsTerminalHot (A : ℝ → ℕ → ℝ) (x : ℝ) : Prop := 0 < x ∧ ∀ y : ℝ, x ≤ y → y ∉ coldSetOf A

/-- If `coldSetOf A` is open and holds a positive number, then values `A y M ≤ 1 / 80` with
    `M ≥ 1` at unbounded couplings `y` fail if and only if some `x` has `IsTerminalHot A x`. -/
theorem not_unboundedCold_iff_exists_terminal_hot {A : ℝ → ℕ → ℝ} (hopen : IsOpen (coldSetOf A))
    {β_low : ℝ} (hβ_low : 0 < β_low) (hlow_mem : β_low ∈ coldSetOf A) :
    (¬ ∀ B : ℝ, ∃ y : ℝ, B ≤ y ∧ ∃ M : ℕ, 1 ≤ M ∧ A y M ≤ 1 / 80) ↔
      ∃ x : ℝ, IsTerminalHot A x := by
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨B, hB⟩ := hnot
    have hbdd : BddAbove (coldSetOf A) := by
      refine ⟨B, fun β hβ ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      rcases hβ with ⟨M, hM, hcold⟩
      exact not_le.mpr (hB β hgt.le M hM) hcold
    have hpos : 0 < sSup (coldSetOf A) := lt_of_lt_of_le hβ_low (le_csSup hbdd hlow_mem)
    have hnot_mem : sSup (coldSetOf A) ∉ coldSetOf A := by
      intro hmem
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
      have hr : sSup (coldSetOf A) + δ / 2 ∈ coldSetOf A := by
        refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      have hle := le_csSup hbdd hr
      linarith [half_pos hδ]
    refine ⟨sSup (coldSetOf A), hpos, fun y hy ↦ ?_⟩
    rcases hy.eq_or_lt with hye | hlt
    · rw [← hye]
      exact hnot_mem
    · intro hym
      exact not_le.mpr hlt (le_csSup hbdd hym)
  · rintro ⟨x, _, hhot⟩ hunb
    obtain ⟨y, hyx, M, hM, hcold⟩ := hunb x
    exact hhot y hyx ⟨M, hM, hcold⟩

/-- **`CrossoverToUnboundedCold4D A`.** One of three statements on a function `A` of a coupling
    and a side. The first: every `B` has a coupling `y ≥ B`, a side `M ≥ 1` and numbers
    `H, F > 0` and `C` with `(161 / 162) * H ≤ C ^ 2`, `C ^ 4 ≤ F` and
    `A y M ≤ 2 * log H - log F`. The second: every `B` has `y ≥ B`, `M ≥ 1`, positive numbers
    `Z_h`, `Z_f`, `Z_f0` and numbers `Z_h_eff`, `gap` with `Z_h ≤ Z_h_eff`,
    `log Z_f0 - gap ≤ log Z_f`, `(2 * log Z_h_eff - log Z_f0) + gap ≤ 1 / 80` and
    `A y M ≤ 2 * log Z_h - log Z_f`. The third: `coldSetOf A` is open, holds a positive number,
    and no `x` has `IsTerminalHot A x`. -/
inductive CrossoverToUnboundedCold4D (A : ℝ → ℕ → ℝ) : Prop where
  | via_replica_coalescence
      (h : ∀ B : ℝ, ∃ (y : ℝ) (M : ℕ) (H F C : ℝ), B ≤ y ∧ 1 ≤ M ∧ 0 < H ∧ 0 < F ∧
        (161 / 162 : ℝ) * H ≤ C ^ 2 ∧ C ^ 4 ≤ F ∧ A y M ≤ 2 * Real.log H - Real.log F)
  | via_bulk_cancelled_decimation
      (h : ∀ B : ℝ, ∃ (y : ℝ) (M : ℕ) (Z_h Z_f Z_h_eff Z_f0 gap : ℝ), B ≤ y ∧ 1 ≤ M ∧
        0 < Z_h ∧ 0 < Z_f ∧ 0 < Z_f0 ∧ Z_h ≤ Z_h_eff ∧
        Real.log Z_f0 - gap ≤ Real.log Z_f ∧
        (2 * Real.log Z_h_eff - Real.log Z_f0) + gap ≤ 1 / 80 ∧
        A y M ≤ 2 * Real.log Z_h - Real.log Z_f)
  | via_no_terminal_hot_boundary (hopen : IsOpen (coldSetOf A)) (β_low : ℝ)
      (hβ_low : 0 < β_low) (hlow_mem : β_low ∈ coldSetOf A)
      (hno_term : ∀ x : ℝ, ¬ IsTerminalHot A x)

/-- **`CS4` (`unboundedCold_of_crossover`).** Each of the three statements of
    `CrossoverToUnboundedCold4D A` gives, for every `B`, a coupling `y ≥ B` and a side `M ≥ 1`
    with `A y M ≤ 1 / 80`. -/
theorem unboundedCold_of_crossover {A : ℝ → ℕ → ℝ} (hcross : CrossoverToUnboundedCold4D A) :
    ∀ B : ℝ, ∃ y : ℝ, B ≤ y ∧ ∃ M : ℕ, 1 ≤ M ∧ A y M ≤ 1 / 80 := by
  rcases hcross with hcoal | hdec | ⟨hopen, β_low, hβ_low, hlow_mem, hno_term⟩
  · intro B
    obtain ⟨y, M, H, F, C, hyB, hM, hH, hF, hC2, hC4, hA⟩ := hcoal B
    have hF_ge : ((161 / 162 : ℝ) * H) ^ 2 ≤ F := by
      have h1 : ((161 / 162 : ℝ) * H) ^ 2 ≤ (C ^ 2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by norm_num) hH.le) hC2 2
      have h2 : (C ^ 2) ^ 2 = C ^ 4 := by ring
      rw [h2] at h1
      exact h1.trans hC4
    have hrat : H ^ 2 / F ≤ (162 / 161 : ℝ) ^ 2 := by
      rw [div_le_iff₀ hF]
      have h1 : (161 / 162 : ℝ) ^ 2 * H ^ 2 ≤ F := by
        rw [← mul_pow]
        exact hF_ge
      linarith
    have hlog_eq : 2 * Real.log H - Real.log F = Real.log (H ^ 2 / F) := by
      rw [Real.log_div (pow_pos hH 2).ne' hF.ne', Real.log_pow]
      norm_num
    have hlog_le : Real.log (H ^ 2 / F) ≤ H ^ 2 / F - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (pow_pos hH 2) hF)
    have hnum : (162 / 161 : ℝ) ^ 2 - 1 ≤ 1 / 80 := by norm_num
    exact ⟨y, hyB, M, hM, by linarith⟩
  · intro B
    obtain ⟨y, M, Z_h, Z_f, Z_h_eff, Z_f0, gap, hyB, hM, hZh, _, _, hZle, hBj, hbd, hA⟩ :=
      hdec B
    have hlog_h : Real.log Z_h ≤ Real.log Z_h_eff := Real.log_le_log hZh hZle
    exact ⟨y, hyB, M, hM, by linarith⟩
  · by_contra hnot
    obtain ⟨x, hx⟩ :=
      (not_unboundedCold_iff_exists_terminal_hot hopen hβ_low hlow_mem).mp hnot
    exact hno_term x hx

end CrossoverBridges

/-! ## Section 5 (`CS5`). Six statements on numbers, and the assembly -/

section FinalMasterAssembly

/-- **`FinalCurrentStateLedger4D`.** Six statements on numbers: `∫ k in (Λ / b)..Λ, k⁻¹ = log b`
    for `Λ > 0` and `b > 1`; `(-4 * c + c / 3) * (log 2 / (8 * π ^ 2))` is
    `-(11 / (24 * π ^ 2)) * c * log 2`; `68 * (1 / 80) ^ 2 + 3 / 1600 = 1 / 80`;
    `323 / 25921 < 1 / 80`; `0 < log (20 / 17)`; `(1 / 4) ^ m → 0`. -/
structure FinalCurrentStateLedger4D : Prop where
  shell_4D_exact : ∀ Λ b : ℝ, 0 < Λ → 1 < b → (∫ k in (Λ / b)..Λ, k⁻¹) = Real.log b
  oneLoop_balance : ∀ c_R : ℝ, (-(4 : ℝ) * c_R + (1 / 3 : ℝ) * c_R) *
    (Real.log 2 / (8 * Real.pi ^ 2)) = -(11 / (24 * Real.pi ^ 2)) * c_R * Real.log 2
  doubling_margin_exact : (68 : ℝ) * (1 / 80) ^ 2 + 3 / 1600 = 1 / 80
  replica_cold_margin : (323 / 25921 : ℝ) < 1 / 80
  gap_numerator_pos : 0 < Real.log (20 / 17)
  so4_dim6_decay : Tendsto (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m) atTop (nhds 0)

/-- The six statements of `FinalCurrentStateLedger4D` hold. -/
theorem finalCurrentStateLedger4D_proved : FinalCurrentStateLedger4D where
  shell_4D_exact Λ b hΛ hb := by
    have hb0 : 0 < b := lt_trans zero_lt_one hb
    have hlo : 0 < Λ / b := div_pos hΛ hb0
    have hle : Λ / b ≤ Λ := by
      rw [div_le_iff₀ hb0]
      nlinarith [mul_pos hΛ (sub_pos.mpr hb)]
    have hderiv : ∀ x ∈ Set.uIcc (Λ / b) Λ, HasDerivAt Real.log x⁻¹ x := by
      intro x hx
      rw [Set.uIcc_of_le hle] at hx
      exact Real.hasDerivAt_log (lt_of_lt_of_le hlo hx.1).ne'
    have hint : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) MeasureTheory.volume (Λ / b) Λ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle]
      exact continuousOn_inv₀.mono fun x hx ↦ (lt_of_lt_of_le hlo hx.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      Real.log_div hΛ.ne' hb0.ne']
    ring
  oneLoop_balance c_R := by ring
  doubling_margin_exact := by norm_num
  replica_cold_margin := by norm_num
  gap_numerator_pos := Real.log_pos (by norm_num)
  so4_dim6_decay := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- **`ContinuumSchwingerLimitData4D ℓ M y`.** A real Hilbert space `H` with a vector `Ω` of
    norm `1` and continuous linear maps `P t`, symmetric contractions for `t ≥ 0` with
    `P 0 = 1`, `P (s + t) = (P s).comp (P t)` and `P t Ω = Ω`; numbers `C_lat ψ m k` with, for
    `⟪Ω, ψ⟫ = 0`: `C_lat ψ m 0 ≥ 0`, `C_lat ψ m 0 → ‖ψ‖ ^ 2`,
    `C_lat ψ m ⌊t / (ℓ / (2 ^ m * M))⌋₊ → ⟪ψ, P t ψ⟫` for `t ≥ 0`, and
    `C_lat ψ m k ≤ exp (-(log (20 / 17) / (2 ^ m * M)) * k) * C_lat ψ m 0`; a vector `ψ_exc`
    with `⟪Ω, ψ_exc⟫ = 0`, `‖ψ_exc‖ ^ 2 ≤ B_exc` and `ε_exc ≤ ⟪ψ_exc, P t₀ ψ_exc⟫`, with
    `t₀, ε_exc > 0`; functions `S₂_lat m → S₂` and `S₄_lat m → S₄` pointwise, whose change under
    an element of `SO4Group` at given points is at most a constant times
    `(ℓ / (2 ^ m * M)) ^ 2`; a point `x_ng` and a number `c₄ > 0` with
    `c₄ ≤ |ursell4Diag (S₂_lat m) (S₄_lat m) x_ng|` for all large `m`. -/
structure ContinuumSchwingerLimitData4D (ℓ : ℝ) (M : ℕ) (y : ℕ → ℝ) where
  /-- The space. -/
  H : Type
  [instNormed : NormedAddCommGroup H]
  [instInner : InnerProductSpace ℝ H]
  [instComplete : CompleteSpace H]
  /-- The vector of norm `1`. -/
  Ω : H
  hΩ_norm : ‖Ω‖ = 1
  /-- The family of maps. -/
  P : ℝ → (H →L[ℝ] H)
  hP_zero : P 0 = ContinuousLinearMap.id ℝ H
  hP_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t)
  hP_symm : ∀ t : ℝ, 0 ≤ t → ∀ x y : H, inner ℝ (P t x) y = inner ℝ x (P t y)
  hP_vac : ∀ t : ℝ, 0 ≤ t → P t Ω = Ω
  hP_contr : ∀ t : ℝ, 0 ≤ t → ∀ x : H, ‖P t x‖ ≤ ‖x‖
  /-- The numbers at the index `m` and the step `k`. -/
  C_lat : H → ℕ → ℕ → ℝ
  hC0_lat_nn : ∀ ψ : H, inner ℝ Ω ψ = 0 → ∀ m, 0 ≤ C_lat ψ m 0
  hC0_lim : ∀ ψ : H, inner ℝ Ω ψ = 0 →
    Tendsto (fun m ↦ C_lat ψ m 0) atTop (nhds (‖ψ‖ ^ 2))
  hC_lim : ∀ ψ : H, inner ℝ Ω ψ = 0 → ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun m ↦ C_lat ψ m (Nat.floor (t / (ℓ / ((2 ^ m * M : ℕ) : ℝ))))) atTop
      (nhds (inner ℝ ψ (P t ψ)))
  hlattice_gap : ∀ ψ : H, inner ℝ Ω ψ = 0 → ∀ m k : ℕ, C_lat ψ m k ≤
    Real.exp (-(Real.log (20 / 17) / ((2 ^ m * M : ℕ) : ℝ)) * (k : ℝ)) * C_lat ψ m 0
  /-- A vector orthogonal to `Ω`. -/
  ψ_exc : H
  t₀ : ℝ
  B_exc : ℝ
  ε_exc : ℝ
  ht₀_pos : 0 < t₀
  hε_pos : 0 < ε_exc
  hψ_orth : inner ℝ Ω ψ_exc = 0
  hψ_norm_le : ‖ψ_exc‖ ^ 2 ≤ B_exc
  hψ_surv : ε_exc ≤ inner ℝ ψ_exc (P t₀ ψ_exc)
  /-- The functions of two points at the index `m`. -/
  S₂_lat : ℕ → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ
  /-- The functions of four points at the index `m`. -/
  S₄_lat : ℕ → (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ
  /-- The limit of the functions of two points. -/
  S₂ : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ
  /-- The limit of the functions of four points. -/
  S₄ : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ
  hS₂_lim : ∀ x y, Tendsto (fun m ↦ S₂_lat m x y) atTop (nhds (S₂ x y))
  hS₄_lim : ∀ x₁ x₂ x₃ x₄, Tendsto (fun m ↦ S₄_lat m x₁ x₂ x₃ x₄) atTop
    (nhds (S₄ x₁ x₂ x₃ x₄))
  hS₂_dim6 : ∀ (R : SO4Group) (x y : Fin 4 → ℝ), ∃ C : ℝ, ∀ m : ℕ,
    |S₂_lat m (so4Act R x) (so4Act R y) - S₂_lat m x y| ≤
      C * (ℓ / ((2 ^ m * M : ℕ) : ℝ)) ^ 2
  hS₄_dim6 : ∀ (R : SO4Group) (x₁ x₂ x₃ x₄ : Fin 4 → ℝ), ∃ C : ℝ, ∀ m : ℕ,
    |S₄_lat m (so4Act R x₁) (so4Act R x₂) (so4Act R x₃) (so4Act R x₄) -
      S₄_lat m x₁ x₂ x₃ x₄| ≤ C * (ℓ / ((2 ^ m * M : ℕ) : ℝ)) ^ 2
  /-- A point at which the numbers `ursell4Diag (S₂_lat m) (S₄_lat m)` stay away from zero. -/
  x_ng : Fin 4 → ℝ
  c₄ : ℝ
  hc₄_pos : 0 < c₄
  hursell_floor : ∀ᶠ m : ℕ in atTop, c₄ ≤ |ursell4Diag (S₂_lat m) (S₄_lat m) x_ng|

attribute [instance] ContinuumSchwingerLimitData4D.instNormed
attribute [instance] ContinuumSchwingerLimitData4D.instInner
attribute [instance] ContinuumSchwingerLimitData4D.instComplete

/-- **`FinalClayFrontierPremises4D A c_R ℓ`.** Three parts, with `c₁ = (11 / (24 * π ^ 2)) * c_R`:
    `crossover`, a `CrossoverToUnboundedCold4D A`; `uv_step`, a
    `BalabanUVTransferStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP` for five numbers; and
    `continuum_limit`, which gives a `ContinuumSchwingerLimitData4D ℓ M y` for every side
    `M ≥ 1` and every sequence `y` with `c₁ ≤ y m`, `A (y m) (2 ^ m * M) ≤ 1 / 80`,
    `|y (m + 1) - twoLoopStep c₁ (y m)| ≤ err m` for a summable `err ≥ 0`, and `y m → ∞`. -/
structure FinalClayFrontierPremises4D (A : ℝ → ℕ → ℝ) (c_R ℓ : ℝ) where
  crossover : CrossoverToUnboundedCold4D A
  /-- The threshold of the transfer step. -/
  β_uv₀ : ℝ
  /-- The constant of the error of the step. -/
  C_β : ℝ
  /-- The first constant of the second term of the transfer step. -/
  C₂ : ℝ
  /-- The second constant of the second term of the transfer step. -/
  C_bd : ℝ
  /-- The radius. -/
  κ_KP : ℝ
  uv_step : BalabanUVTransferStep4D A ((11 / (24 * Real.pi ^ 2)) * c_R) β_uv₀ C_β C₂ C_bd κ_KP
  /-- The data of the limit along a sequence of couplings. -/
  continuum_limit : ∀ (M : ℕ) (y err : ℕ → ℝ), 1 ≤ M → (∀ m, 0 ≤ err m) → Summable err →
    (∀ m, (11 / (24 * Real.pi ^ 2)) * c_R ≤ y m) → (∀ m, A (y m) (2 ^ m * M) ≤ 1 / 80) →
    (∀ m, |y (m + 1) - twoLoopStep ((11 / (24 * Real.pi ^ 2)) * c_R) (y m)| ≤ err m) →
    Tendsto y atTop atTop → ContinuumSchwingerLimitData4D ℓ M y

/-- **THE ASSEMBLY (`final_current_state_to_clay_standard_4D`).** For a function `A` of a
    coupling and a side, a number `c_R` and `ℓ > 0`: FROM a `FinalClayFrontierPremises4D A c_R ℓ`
    there are a `ClayStandardYangMills4D c_R ℓ` named `𝒯`, a side `M ≥ 1` and sequences `y`,
    `err` with `0 < 𝒯.Δ`, `𝒯.Δ = log (20 / 17) / ℓ`, `err` summable,
    `A (y m) (2 ^ m * M) ≤ 1 / 80` for every `m`, and `y m → ∞`. The space, the vector, the maps
    and the functions `S₂`, `S₄` of `𝒯` are those of the part `continuum_limit` at `M` and `y`. -/
theorem final_current_state_to_clay_standard_4D {A : ℝ → ℕ → ℝ} {c_R ℓ : ℝ} (hℓ : 0 < ℓ)
    (_hledger : FinalCurrentStateLedger4D) (hprem : FinalClayFrontierPremises4D A c_R ℓ) :
    ∃ (𝒯 : ClayStandardYangMills4D c_R ℓ) (M : ℕ) (y err : ℕ → ℝ),
      0 < 𝒯.Δ ∧ 𝒯.Δ = Real.log (20 / 17) / ℓ ∧ 1 ≤ M ∧ Summable err ∧
      (∀ m, A (y m) (2 ^ m * M) ≤ 1 / 80) ∧ Tendsto y atTop atTop := by
  have hunb := unboundedCold_of_crossover hprem.crossover
  obtain ⟨M, y, err, hM1, herr_nn, herr_sum, hy_ge, hcold, hstep, _, hy_top⟩ :=
    uv_cold_chain_of_balaban_transfer hprem.uv_step hunb
  let D := hprem.continuum_limit M y err hM1 herr_nn herr_sum hy_ge hcold hstep hy_top
  let a : ℕ → ℝ := fun m ↦ ℓ / ((2 ^ m * M : ℕ) : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hN_pos : ∀ m : ℕ, (0 : ℝ) < ((2 ^ m * M : ℕ) : ℝ) := fun m ↦
    Nat.cast_pos.mpr (Nat.mul_pos (pow_pos two_pos m) hM1)
  have ha_pos : ∀ m : ℕ, 0 < a m := fun m ↦ div_pos hℓ (hN_pos m)
  have ha_scale : ∀ m : ℕ, ((2 ^ m * M : ℕ) : ℝ) * a m = ℓ := fun m ↦
    mul_div_cancel₀ ℓ (hN_pos m).ne'
  have ha_zero : Tendsto a atTop (nhds 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hden : Tendsto (fun m : ℕ ↦ ((2 ^ m * M : ℕ) : ℝ)) atTop atTop := by
      refine (hpow.atTop_mul_const hM_pos).congr fun m ↦ ?_
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact tendsto_const_nhds.div_atTop hden
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ := div_pos (Real.log_pos (by norm_num)) hℓ
  have hgap_quad : ∀ t : ℝ, 0 ≤ t → ∀ ψ : D.H, inner ℝ D.Ω ψ = 0 →
      inner ℝ ψ (D.P t ψ) ≤ Real.exp (-(Real.log (20 / 17) / ℓ) * t) * ‖ψ‖ ^ 2 := by
    intro t ht ψ hψ
    have h00 : inner ℝ ψ (D.P 0 ψ) = ‖ψ‖ ^ 2 := by
      rw [D.hP_zero, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    have hlim0 : Tendsto (fun m : ℕ ↦ D.C_lat ψ m 0) atTop
        (nhds (inner ℝ ψ (D.P 0 ψ))) := by
      rw [h00]
      exact D.hC0_lim ψ hψ
    have h := continuum_mass_gap_of_lattice_cold_ladder hℓ ha_pos ha_zero ha_scale
      (C_lat := D.C_lat ψ) (C_cont := fun s ↦ inner ℝ ψ (D.P s ψ)) hlim0 (D.hC_lim ψ hψ)
      (D.hlattice_gap ψ hψ) (D.hC0_lat_nn ψ hψ) t ht
    have h' : inner ℝ ψ (D.P t ψ) ≤ Real.exp (-(Real.log (20 / 17) / ℓ) * t) *
        inner ℝ ψ (D.P 0 ψ) := h
    rw [h00] at h'
    exact h'
  have hgap_norm : ∀ t : ℝ, 0 ≤ t → ∀ ψ : D.H, inner ℝ D.Ω ψ = 0 →
      ‖D.P t ψ‖ ≤ Real.exp (-(Real.log (20 / 17) / ℓ) * t) * ‖ψ‖ :=
    (clay_norm_gap_iff_quad_gap D.hP_add D.hP_symm).mpr hgap_quad
  obtain ⟨hvac_unique, hvac_ergodic⟩ :=
    clay_vacuum_unique_and_ergodic_of_mass_gap D.hΩ_norm hΔ_pos D.hP_vac hgap_norm
  obtain ⟨hψ_ne, _, hΔ_upper⟩ := clay_excited_gap_upper_bound D.ht₀_pos D.hε_pos
    (hgap_quad D.t₀ D.ht₀_pos.le D.ψ_exc D.hψ_orth) D.hψ_norm_le D.hψ_surv
  have hS₂_so4 : ∀ (R : SO4Group) (x y : Fin 4 → ℝ),
      D.S₂ (so4Act R x) (so4Act R y) = D.S₂ x y := by
    intro R x y
    exact continuum_so4_invariance_of_dim6_suppression
      (X := (Fin 4 → ℝ) × (Fin 4 → ℝ)) (act := fun g p ↦ (so4Act g p.1, so4Act g p.2))
      ha_zero (S_lat := fun m p ↦ D.S₂_lat m p.1 p.2) (S_cont := fun p ↦ D.S₂ p.1 p.2)
      (fun p ↦ D.hS₂_lim p.1 p.2) (fun g p ↦ D.hS₂_dim6 g p.1 p.2) R (x, y)
  have hS₄_so4 : ∀ (R : SO4Group) (x₁ x₂ x₃ x₄ : Fin 4 → ℝ),
      D.S₄ (so4Act R x₁) (so4Act R x₂) (so4Act R x₃) (so4Act R x₄) = D.S₄ x₁ x₂ x₃ x₄ := by
    intro R x₁ x₂ x₃ x₄
    exact continuum_so4_invariance_of_dim6_suppression
      (X := (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ))
      (act := fun g p ↦ (so4Act g p.1, so4Act g p.2.1, so4Act g p.2.2.1, so4Act g p.2.2.2))
      ha_zero (S_lat := fun m p ↦ D.S₄_lat m p.1 p.2.1 p.2.2.1 p.2.2.2)
      (S_cont := fun p ↦ D.S₄ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun p ↦ D.hS₄_lim p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun g p ↦ D.hS₄_dim6 g p.1 p.2.1 p.2.2.1 p.2.2.2) R (x₁, x₂, x₃, x₄)
  have hng : ursell4Diag D.S₂ D.S₄ D.x_ng ≠ 0 :=
    (continuum_nongaussian_of_uniform_ursell4_floor D.hc₄_pos (D.hS₂_lim D.x_ng D.x_ng)
      (D.hS₄_lim D.x_ng D.x_ng D.x_ng D.x_ng) D.hursell_floor).2
  let 𝒯 : ClayStandardYangMills4D c_R ℓ :=
    { H := D.H
      Ω := D.Ω
      hΩ_norm := D.hΩ_norm
      P := D.P
      hP_zero := D.hP_zero
      hP_add := D.hP_add
      hP_symm := D.hP_symm
      hP_vac := D.hP_vac
      hP_contr := D.hP_contr
      Δ := Real.log (20 / 17) / ℓ
      hΔ_pos := hΔ_pos
      hΔ_eq := rfl
      hgap_norm := hgap_norm
      hgap_quad := hgap_quad
      hvac_unique := hvac_unique
      hvac_ergodic := hvac_ergodic
      ψ_exc := D.ψ_exc
      t₀ := D.t₀
      B_exc := D.B_exc
      ε_exc := D.ε_exc
      ht₀_pos := D.ht₀_pos
      hε_pos := D.hε_pos
      hψ_orth := D.hψ_orth
      hψ_ne := hψ_ne
      hψ_norm_le := D.hψ_norm_le
      hψ_surv := D.hψ_surv
      hΔ_upper := hΔ_upper
      S₂ := D.S₂
      S₄ := D.S₄
      hS₂_so4 := hS₂_so4
      hS₄_so4 := hS₄_so4
      x_ng := D.x_ng
      hnon_gauss := hng }
  exact ⟨𝒯, M, y, err, hΔ_pos, rfl, hM1, herr_sum, hcold, hy_top⟩

end FinalMasterAssembly

end

end Aperanton.FinalCurrentStateToClayStandard4D
