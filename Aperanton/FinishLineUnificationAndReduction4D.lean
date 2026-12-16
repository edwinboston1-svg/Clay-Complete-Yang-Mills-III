/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.HardPartsProved4D
import Aperanton.FinalCurrentStateToClayStandard4D
import Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D

/-!
# Five statements that give a cold chain with summable two-loop steps, the length of the boxes
# along such a chain, two statements on symmetric matrices, two sector totals, and an assembly
# from a cold route and four structures of limit data

Namespace `Aperanton.FinishLineUnificationAndReduction4D`. In it `A` is any function of a real
number (a coupling) and a natural number (a side). The step `twoLoopStep`, the orbit
`twoLoopOrbit` and the spacing `twoLoopSpacing` are those of
`ColdBoxesAlongTheOrbitAtEverySize4D`; `SO4Group`, `so4Act`, `ursell4Diag` and
`ClayStandardYangMills4D` are those of `FinalCurrentStateToClayStandard4D`.

## What it proves
* `FL1` (`ColdAlong`, `ColdScale`, `TunedWithin`, `ColdOrbit`, `UVColdTiltTwoLoopSandwich`,
  `LastColdTwoLoopStep`, `UnboundedColdSeq`, `SummableTwoLoopColdChain`, `UnifiedColdRoute4D`,
  `summableTwoLoopColdChain_of_anchor_and_sandwich`,
  `summableTwoLoopColdChain_of_unified_cold_route`, `length_tendsto_of_schedule`,
  `chain_length_tendsto`, `coldAlong_coldScale_tunedWithin_of_coldChain`).
  `ColdAlong A β N`: `A (β m) (N m) ≤ 1 / 80` for every `m`. `ColdScale A β N`: that, `β m → ∞`,
  `N m ≥ 1` and `N m → ∞`. `TunedWithin c₁ β N ℓ ε`: `ℓ, ε > 0` and
  `|N m * twoLoopSpacing c₁ (β m) / ℓ - 1| ≤ ε` for every `m`. `ColdOrbit A c₁ M x`: `M ≥ 1`,
  `x > 0` and `A (twoLoopOrbit c₁ x j) (2 ^ j M) ≤ 1 / 80` for every `j`.
  `UVColdTiltTwoLoopSandwich A c₁ β_uv C_rem`: `C_rem ≥ 0`, and every side `N ≥ 1` and coupling
  `y ≥ β_uv` with `A y N ≤ 1 / 80` have a coupling `y'` with
  `|y' - twoLoopStep c₁ y| ≤ C_rem / y²` and `A y' (2 N) ≤ 1 / 80`.
  `LastColdTwoLoopStep A lastCold c₁ β_uv C_rem`: `C_rem ≥ 0`, `A (lastCold N) N ≤ 1 / 80` for
  `N ≥ 1`, `lastCold N → ∞`, and
  `|lastCold (2 N) - twoLoopStep c₁ (lastCold N)| ≤ C_rem / (lastCold N)²` for `N ≥ 1` with
  `lastCold N ≥ β_uv`. `UnboundedColdSeq A`: every `B` has `y ≥ B` and `M ≥ 1` with
  `A y M ≤ 1 / 80`. `SummableTwoLoopColdChain A c₁`: a side `M ≥ 1`, couplings `y m ≥ c₁` and
  summable numbers `err m ≥ 0` with `A (y m) (2 ^ m M) ≤ 1 / 80`,
  `|y (m + 1) - twoLoopStep c₁ (y m)| ≤ err m` and `y m → ∞`. `UnifiedColdRoute4D A c₁` is one
  of five statements: a `ColdOrbit`; an `UnboundedColdSeq` with a sandwich; a sandwich with one
  box `A y₀ M ≤ 1 / 80`, `M ≥ 1`, at a coupling `y₀ ≥ β_uv`, `y₀ ≥ c₁`, `y₀ ≥ c₁ log 2 / 2`,
  `C_rem / y₀² ≤ c₁ log 2 / 2`; a `LastColdTwoLoopStep`; a chain. For `c₁ > 0`: FROM an
  `UnifiedColdRoute4D A c₁` there is a `SummableTwoLoopColdChain A c₁`. For `c₁ > 0`,
  `β₀ ≥ 2 c₁`, `δ k → 0` and positive numbers
  `w k = β₀ + k (c₁ log 2) + (51 / 121) c₁ log (β₀ / c₁ + k log 2) + δ k`:
  `2 ^ k * twoLoopSpacing c₁ (w k) → exp (-β₀ / c₁)`. For `c₁ > 0`, couplings `y m ≥ c₁` and
  summable `err m ≥ 0` with `|y (m + 1) - twoLoopStep c₁ (y m)| ≤ err m`:
  `2 ^ m * twoLoopSpacing c₁ (y m)` tends to a positive number. For `c₁ > 0` and a chain `ch`:
  `(2 ^ m * ch.M) * twoLoopSpacing c₁ (ch.y m)` tends to a number `ℓ_star > 0`, and for every
  `ε > 0` there is `m₁` such that the couplings `ch.y (m₁ + k)` and the sides
  `2 ^ (m₁ + k) * ch.M` satisfy `ColdAlong`, `ColdScale` and `TunedWithin c₁ … ℓ_star ε`.
* `FL2` (`root1325_rank1_wave_share_gives_cold`, `root1325_full_slice_isometry_spectral_trap`).
  For a real symmetric matrix `P` with `tr P > 0`, a vector `ψ` with `ψ ⬝ᵥ ψ = 1` and `s > 0`
  with `s tr P ≤ ψ ⬝ᵥ P ψ`: `tr (P P) > 0`, `(s tr P)² ≤ tr (P P)`,
  `2 log (tr P) - log (tr (P P)) ≤ 1 / s² - 1`, and for `s ≥ 161 / 162` that number is at most
  `323 / 25921` and below `1 / 80`. For `P = U_P diag(p) U_Pᵀ` and `Q = U_Q diag(q) U_Qᵀ` with
  `U_Pᵀ U_P = 1`, `U_Qᵀ U_Q = 1`, `p` and `q` antitone, `V` with `Vᵀ V = 1` and `κ > 0` with
  `κ (v ⬝ᵥ Q v) ≤ V v ⬝ᵥ P (V v)` for every `v`: `κ q k ≤ p k` at every index `k` of both, and
  for `q k, p k, tr P, tr Q > 0`:
  `2 log ((q k / tr Q) / (p k / tr P)) ≤ 2 (log (tr P) - log (κ tr Q))`.
* `FL3` (`root1326_twist_ratio_sector_bounds`). For `Z_p > Z_m ≥ 0`, `Z2_p > 0`, `Z2_m ≥ 0` with
  `Z2_p ≤ Z_p²` and `Z2_m ≤ Z_m²`, with `Z₀ = Z_p + Z_m`, `Z₂ = Z2_p + Z2_m` and
  `R = (Z_p - Z_m) / Z₀`: `0 < R ≤ 1`, `log (2 / (1 + R²)) ≤ 2 log Z₀ - log Z₂`, and
  `2 log Z₀ - log Z₂ ≤ (2 log Z_p - log Z2_p) + 2 log (2 / (1 + R))`.
* `FL4` (`root1305_window_ends_below_threshold`). For `β_win < β_thresh`: no `β` of
  `[0, β_win]` has `β_thresh ≤ β`, and `0 < β_thresh - β_win`.
* `FL5` (`SignProductsClause4D`, `WilsonTwoPointMatchClause4D`, `TestFreeMidpointClause4D`,
  `FourPointFloorClause4D`, `FourCorrelatorClauses4D`, `item1_and_item2_imply_clay_standard_4D`).
  `SignProductsClause4D`: a real Hilbert space `H`, a vector `Ω` of norm `1` and continuous
  linear maps `P t`, symmetric contractions for `t ≥ 0` with `P 0 = 1`,
  `P (s + t) = P s ∘ P t` and `P t Ω = Ω`. `WilsonTwoPointMatchClause4D SP ℓ M`: numbers
  `C_lat ψ m k` with, for `ψ ⊥ Ω`, `C_lat ψ m 0 ≥ 0`, `C_lat ψ m 0 → ‖ψ‖²`,
  `C_lat ψ m ⌊t / (ℓ / (2 ^ m M))⌋ → ⟨ψ, P t ψ⟩` for `t ≥ 0` and
  `C_lat ψ m k ≤ e ^ (-(log (20 / 17) / (2 ^ m M)) k) C_lat ψ m 0`; functions `S₂_lat m → S₂`
  and `S₄_lat m → S₄` pointwise, whose change under each element of `SO4Group` at each set of
  points is at most a constant times `(ℓ / (2 ^ m M))²`. `TestFreeMidpointClause4D SP`: a
  vector `ψ_exc ⊥ Ω` with `t₀, ε > 0`, `‖ψ_exc‖² ≤ B` and `ε ≤ ⟨ψ_exc, P t₀ ψ_exc⟩`.
  `FourPointFloorClause4D WM`: a point `x_ng` and `c₄ > 0` with
  `c₄ ≤ |ursell4Diag (S₂_lat m) (S₄_lat m) x_ng|` for all large `m`.
  `FourCorrelatorClauses4D A c₁`: for every `SummableTwoLoopColdChain A c₁` named `ch` and every
  `ℓ > 0`, the four structures at `ℓ` and `ch.M`. THE ASSEMBLY
  (`item1_and_item2_imply_clay_standard_4D`): for `c₁ > 0`, FROM an `UnifiedColdRoute4D A c₁`
  and a `FourCorrelatorClauses4D A c₁` there are `ℓ_star > 0`, a
  `ClayStandardYangMills4D c₁ ℓ_star` named `𝒯` and a chain `ch` with `0 < 𝒯.Δ`,
  `𝒯.Δ = log (20 / 17) / ℓ_star`, and for every `ε > 0` an index `m₁` such that the couplings
  `ch.y (m₁ + k)` and the sides `2 ^ (m₁ + k) * ch.M` satisfy `ColdAlong`, `ColdScale` and
  `TunedWithin c₁ … ℓ_star ε`. The number `ℓ_star` is the limit of
  `(2 ^ m * ch.M) * twoLoopSpacing c₁ (ch.y m)`; the space, the vector, the maps and the
  functions `S₂`, `S₄` of `𝒯` are those of the four structures at `ch` and `ℓ_star`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.induction false
set_option linter.unusedDecidableInType false

namespace Aperanton.FinishLineUnificationAndReduction4D
open Filter Set Topology Finset
open scoped BigOperators Matrix
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D (twoLoopStep twoLoopOrbit twoLoopSpacing
  twoLoopOrbit_succ twoLoopOrbit_pos twoLoopOrbit_ge_linear)
open Aperanton.FinalCurrentStateToClayStandard4D (SO4Group so4Act ursell4Diag
  ClayStandardYangMills4D exists_seq_of_step clay_norm_gap_iff_quad_gap
  clay_vacuum_unique_and_ergodic_of_mass_gap clay_excited_gap_upper_bound
  continuum_mass_gap_of_lattice_cold_ladder continuum_so4_invariance_of_dim6_suppression
  continuum_nongaussian_of_uniform_ursell4_floor)

noncomputable section

/-! ## Section 1 (`FL1`). Five statements that give a cold chain with summable two-loop steps -/

section ColdRouteUnification

/-- `A (β m) (N m) ≤ 1 / 80` for every `m`. -/
def ColdAlong (A : ℝ → ℕ → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, A (β m) (N m) ≤ 1 / 80

/-- `ColdAlong A β N`, `β m → ∞`, `N m ≥ 1` for every `m`, and `N m → ∞`. -/
def ColdScale (A : ℝ → ℕ → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ) : Prop :=
  ColdAlong A β N ∧ Tendsto β atTop atTop ∧ (∀ m, 1 ≤ N m) ∧
    Tendsto (fun m : ℕ ↦ (N m : ℝ)) atTop atTop

/-- `ℓ > 0`, `ε > 0`, and `|N m * twoLoopSpacing c₁ (β m) / ℓ - 1| ≤ ε` for every `m`. -/
def TunedWithin (c₁ : ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ) (ℓ ε : ℝ) : Prop :=
  0 < ℓ ∧ 0 < ε ∧ ∀ m : ℕ, |((N m : ℝ) * twoLoopSpacing c₁ (β m)) / ℓ - 1| ≤ ε

/-- `M ≥ 1`, `x > 0`, and `A (twoLoopOrbit c₁ x j) (2 ^ j * M) ≤ 1 / 80` for every `j`. -/
def ColdOrbit (A : ℝ → ℕ → ℝ) (c₁ : ℝ) (M : ℕ) (x : ℝ) : Prop :=
  1 ≤ M ∧ 0 < x ∧ ∀ j : ℕ, A (twoLoopOrbit c₁ x j) (2 ^ j * M) ≤ 1 / 80

/-- `C_rem ≥ 0`, and every side `N ≥ 1` and coupling `y ≥ β_uv` with `A y N ≤ 1 / 80` have a
    coupling `y'` with `|y' - twoLoopStep c₁ y| ≤ C_rem / y ^ 2` and `A y' (2 * N) ≤ 1 / 80`. -/
def UVColdTiltTwoLoopSandwich (A : ℝ → ℕ → ℝ) (c₁ β_uv C_rem : ℝ) : Prop :=
  0 ≤ C_rem ∧ ∀ (N : ℕ) (y : ℝ), 1 ≤ N → β_uv ≤ y → A y N ≤ 1 / 80 →
    ∃ y' : ℝ, |y' - twoLoopStep c₁ y| ≤ C_rem / y ^ 2 ∧ A y' (2 * N) ≤ 1 / 80

/-- `C_rem ≥ 0`; `A (lastCold N) N ≤ 1 / 80` for every `N ≥ 1`; `lastCold N → ∞`; and
    `|lastCold (2 * N) - twoLoopStep c₁ (lastCold N)| ≤ C_rem / (lastCold N) ^ 2` for every
    `N ≥ 1` with `lastCold N ≥ β_uv`. -/
def LastColdTwoLoopStep (A : ℝ → ℕ → ℝ) (lastCold : ℕ → ℝ) (c₁ β_uv C_rem : ℝ) : Prop :=
  0 ≤ C_rem ∧ (∀ N : ℕ, 1 ≤ N → A (lastCold N) N ≤ 1 / 80) ∧ Tendsto lastCold atTop atTop ∧
    ∀ N : ℕ, 1 ≤ N → β_uv ≤ lastCold N →
      |lastCold (2 * N) - twoLoopStep c₁ (lastCold N)| ≤ C_rem / (lastCold N) ^ 2

/-- Every `B` has a coupling `y ≥ B` and a side `M ≥ 1` with `A y M ≤ 1 / 80`. -/
def UnboundedColdSeq (A : ℝ → ℕ → ℝ) : Prop :=
  ∀ B : ℝ, ∃ y : ℝ, B ≤ y ∧ ∃ M : ℕ, 1 ≤ M ∧ A y M ≤ 1 / 80

/-- **`SummableTwoLoopColdChain A c₁`.** A side `M ≥ 1`, couplings `y m ≥ c₁` and numbers
    `err m ≥ 0` with `err` summable, `A (y m) (2 ^ m * M) ≤ 1 / 80`,
    `|y (m + 1) - twoLoopStep c₁ (y m)| ≤ err m` for every `m`, and `y m → ∞`. -/
structure SummableTwoLoopColdChain (A : ℝ → ℕ → ℝ) (c₁ : ℝ) where
  /-- The base side. -/
  M : ℕ
  hM : 1 ≤ M
  /-- The couplings. -/
  y : ℕ → ℝ
  /-- The bounds of the steps. -/
  err : ℕ → ℝ
  herr_nn : ∀ m, 0 ≤ err m
  herr_sum : Summable err
  hy_ge : ∀ m, c₁ ≤ y m
  hcold : ∀ m, A (y m) (2 ^ m * M) ≤ 1 / 80
  hstep : ∀ m, |y (m + 1) - twoLoopStep c₁ (y m)| ≤ err m
  hy_top : Tendsto y atTop atTop

/-- **`UnifiedColdRoute4D A c₁`.** One of five statements: a `ColdOrbit A c₁ M x`; an
    `UnboundedColdSeq A` with an `UVColdTiltTwoLoopSandwich A c₁ β_uv C_rem`; such a sandwich with
    one coupling `y₀ ≥ β_uv`, `y₀ ≥ c₁`, `y₀ ≥ c₁ log 2 / 2`, `C_rem / y₀ ^ 2 ≤ c₁ log 2 / 2` and a
    side `M ≥ 1` with `A y₀ M ≤ 1 / 80`; a `LastColdTwoLoopStep A lastCold c₁ β_uv C_rem`; a
    `SummableTwoLoopColdChain A c₁`. -/
inductive UnifiedColdRoute4D (A : ℝ → ℕ → ℝ) (c₁ : ℝ) : Prop where
  | from_cold_orbit (M : ℕ) (x : ℝ) (h : ColdOrbit A c₁ M x)
  | from_unboundedCold_and_sandwich (β_uv C_rem : ℝ) (hunb : UnboundedColdSeq A)
      (hsand : UVColdTiltTwoLoopSandwich A c₁ β_uv C_rem)
  | from_anchor_and_sandwich (β_uv C_rem y₀ : ℝ) (M : ℕ)
      (hsand : UVColdTiltTwoLoopSandwich A c₁ β_uv C_rem) (hM : 1 ≤ M) (hy₀_uv : β_uv ≤ y₀)
      (hy₀_c₁ : c₁ ≤ y₀) (hy₀_a2 : c₁ * Real.log 2 / 2 ≤ y₀)
      (hy₀_rem : C_rem / y₀ ^ 2 ≤ c₁ * Real.log 2 / 2) (hcold₀ : A y₀ M ≤ 1 / 80)
  | from_lastCold_twoLoop_step (lastCold : ℕ → ℝ) (β_uv C_rem : ℝ)
      (hlc : LastColdTwoLoopStep A lastCold c₁ β_uv C_rem)
  | from_summable_cold_chain (h : Nonempty (SummableTwoLoopColdChain A c₁))

/-- `2 ^ m * M ≥ 1` for `M ≥ 1`. -/
lemma one_le_two_pow_mul {M : ℕ} (hM : 1 ≤ M) (m : ℕ) : 1 ≤ 2 ^ m * M :=
  Nat.mul_pos (pow_pos two_pos m) hM

/-- A coupling at or above `max (max β_uv c₁) (max (c₁ log 2 / 2) (√(2 C_rem / (c₁ log 2)) + 1))`
    is at least `β_uv`, `c₁` and `c₁ log 2 / 2`, and has `C_rem / y₀ ^ 2 ≤ c₁ log 2 / 2`. -/
lemma anchor_bounds {c₁ β_uv C_rem y₀ : ℝ} (hc₁ : 0 < c₁)
    (hge : max (max β_uv c₁) (max (c₁ * Real.log 2 / 2)
      (Real.sqrt (2 * C_rem / (c₁ * Real.log 2)) + 1)) ≤ y₀) :
    β_uv ≤ y₀ ∧ c₁ ≤ y₀ ∧ c₁ * Real.log 2 / 2 ≤ y₀ ∧
      C_rem / y₀ ^ 2 ≤ c₁ * Real.log 2 / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < c₁ * Real.log 2 := mul_pos hc₁ hlog2
  have h1 : β_uv ≤ y₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hge
  have h2 : c₁ ≤ y₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hge
  have h3 : c₁ * Real.log 2 / 2 ≤ y₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hge
  have h4 : Real.sqrt (2 * C_rem / (c₁ * Real.log 2)) < y₀ :=
    lt_of_lt_of_le (lt_add_one _) (((le_max_right _ _).trans (le_max_right _ _)).trans hge)
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le hc₁ h2
  refine ⟨h1, h2, h3, ?_⟩
  have h5 : 2 * C_rem / (c₁ * Real.log 2) < y₀ ^ 2 := (Real.sqrt_lt' hy₀_pos).mp h4
  have h6 : 2 * C_rem < y₀ ^ 2 * (c₁ * Real.log 2) := (div_lt_iff₀ ha).mp h5
  rw [div_le_iff₀ (pow_pos hy₀_pos 2)]
  linarith

/-- For `C ≥ 0`, `s > 0`, `y₀ ≥ s` and `f m ≥ y₀ + m * s`: the numbers `C / (f m) ^ 2` are
    summable. -/
lemma summable_div_sq_of_linear {C s y₀ : ℝ} (hC : 0 ≤ C) (hs : 0 < s) (hy₀ : s ≤ y₀)
    {f : ℕ → ℝ} (hgrow : ∀ m : ℕ, y₀ + (m : ℝ) * s ≤ f m) :
    Summable (fun m : ℕ ↦ C / f m ^ 2) := by
  have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hp1 : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr hp
  have hp2 := hp1.mul_left (C / s ^ 2)
  refine Summable.of_nonneg_of_le (fun m ↦ div_nonneg hC (sq_nonneg _)) (fun m ↦ ?_) hp2
  have hpos : 0 < s * ((m + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    positivity
  have hlin : s * ((m + 1 : ℕ) : ℝ) ≤ f m := by
    have h1 := hgrow m
    push_cast
    linarith
  have hsq : (s * ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ f m ^ 2 := pow_le_pow_left₀ hpos.le hlin 2
  calc C / f m ^ 2
      ≤ C / (s * ((m + 1 : ℕ) : ℝ)) ^ 2 := div_le_div_of_nonneg_left hC (pow_pos hpos 2) hsq
    _ = C / s ^ 2 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by ring

/-- For `s > 0` and `f m ≥ y₀ + m * s`: `f m → ∞`. -/
lemma tendsto_atTop_of_linear {s y₀ : ℝ} (hs : 0 < s) {f : ℕ → ℝ}
    (hgrow : ∀ m : ℕ, y₀ + (m : ℝ) * s ≤ f m) : Tendsto f atTop atTop :=
  tendsto_atTop_mono hgrow (tendsto_atTop_add_const_left atTop y₀
    (tendsto_natCast_atTop_atTop.atTop_mul_const hs))

/-- **`FL1a` (`summableTwoLoopColdChain_of_anchor_and_sandwich`).** For `c₁ > 0`: FROM an
    `UVColdTiltTwoLoopSandwich A c₁ β_uv C_rem` and one coupling `y₀` with `y₀ ≥ β_uv`,
    `y₀ ≥ c₁`, `y₀ ≥ c₁ log 2 / 2`, `C_rem / y₀ ^ 2 ≤ c₁ log 2 / 2` and a side `M ≥ 1` with
    `A y₀ M ≤ 1 / 80`, there is a `SummableTwoLoopColdChain A c₁`. Its couplings `y m` satisfy
    `y m ≥ y₀ + m (c₁ log 2 / 2)` and its bounds are `C_rem / (y m) ^ 2`. -/
theorem summableTwoLoopColdChain_of_anchor_and_sandwich
    {A : ℝ → ℕ → ℝ} {c₁ β_uv C_rem y₀ : ℝ} {M : ℕ}
    (hc₁ : 0 < c₁) (hsand : UVColdTiltTwoLoopSandwich A c₁ β_uv C_rem)
    (hM : 1 ≤ M) (hy₀_uv : β_uv ≤ y₀) (hy₀_c₁ : c₁ ≤ y₀)
    (hy₀_a2 : c₁ * Real.log 2 / 2 ≤ y₀)
    (hy₀_rem : C_rem / y₀ ^ 2 ≤ c₁ * Real.log 2 / 2)
    (hcold₀ : A y₀ M ≤ 1 / 80) :
    Nonempty (SummableTwoLoopColdChain A c₁) := by
  obtain ⟨hC_nn, hstep_uv⟩ := hsand
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < c₁ * Real.log 2 := mul_pos hc₁ hlog2
  have hb : 0 < (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 := by positivity
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le hc₁ hy₀_c₁
  have hT : ∀ y : ℝ, twoLoopStep c₁ y =
      y + c₁ * Real.log 2 + (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y := fun _ ↦ rfl
  have hs : ∀ (m : ℕ) (y : ℝ),
      (y₀ + (m : ℝ) * (c₁ * Real.log 2 / 2) ≤ y ∧ A y (2 ^ m * M) ≤ 1 / 80) →
      ∃ y' : ℝ, (y₀ + ((m + 1 : ℕ) : ℝ) * (c₁ * Real.log 2 / 2) ≤ y' ∧
        A y' (2 ^ (m + 1) * M) ≤ 1 / 80) ∧ |y' - twoLoopStep c₁ y| ≤ C_rem / y ^ 2 := by
    rintro m y ⟨hy, hcold⟩
    have hmnn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2 / 2) :=
      mul_nonneg (Nat.cast_nonneg m) (by linarith)
    have hyy₀ : y₀ ≤ y := by linarith
    have hy0 : 0 < y := lt_of_lt_of_le hy₀_pos hyy₀
    obtain ⟨y', hy', hc'⟩ := hstep_uv (2 ^ m * M) y (one_le_two_pow_mul hM m)
      (hy₀_uv.trans hyy₀) hcold
    have hrem : C_rem / y ^ 2 ≤ c₁ * Real.log 2 / 2 :=
      (div_le_div_of_nonneg_left hC_nn (pow_pos hy₀_pos 2)
        (pow_le_pow_left₀ hy₀_pos.le hyy₀ 2)).trans hy₀_rem
    refine ⟨y', ⟨?_, ?_⟩, hy'⟩
    · have h1 := (abs_le.mp hy').1
      have h3 : 0 < ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / y := div_pos hb hy0
      rw [hT] at h1
      push_cast
      linarith
    · have e : 2 ^ (m + 1) * M = 2 * (2 ^ m * M) := by ring
      rw [e]
      exact hc'
  obtain ⟨f, hP, hQ⟩ := exists_seq_of_step
    (P := fun m y ↦ y₀ + (m : ℝ) * (c₁ * Real.log 2 / 2) ≤ y ∧ A y (2 ^ m * M) ≤ 1 / 80)
    (Q := fun _ y y' ↦ |y' - twoLoopStep c₁ y| ≤ C_rem / y ^ 2)
    ⟨y₀, by simp, by simpa using hcold₀⟩ hs
  have hgrow : ∀ m : ℕ, y₀ + (m : ℝ) * (c₁ * Real.log 2 / 2) ≤ f m := fun m ↦ (hP m).1
  have hfy₀ : ∀ m : ℕ, y₀ ≤ f m := by
    intro m
    have h1 := hgrow m
    have h2 : 0 ≤ (m : ℝ) * (c₁ * Real.log 2 / 2) :=
      mul_nonneg (Nat.cast_nonneg m) (by linarith)
    linarith
  exact ⟨
    { M := M
      hM := hM
      y := f
      err := fun m ↦ C_rem / f m ^ 2
      herr_nn := fun m ↦ div_nonneg hC_nn (sq_nonneg _)
      herr_sum := summable_div_sq_of_linear hC_nn (half_pos ha) hy₀_a2 hgrow
      hy_ge := fun m ↦ hy₀_c₁.trans (hfy₀ m)
      hcold := fun m ↦ (hP m).2
      hstep := hQ
      hy_top := tendsto_atTop_of_linear (half_pos ha) hgrow }⟩

/-- **`FL1b` (`summableTwoLoopColdChain_of_unified_cold_route`).** For `c₁ > 0`: FROM an
    `UnifiedColdRoute4D A c₁` there is a `SummableTwoLoopColdChain A c₁`. From a cold orbit the
    chain is the orbit from a rung at which it is at least `c₁`, with bounds `0`; from cold
    values at unbounded couplings and a sandwich it is the chain of `FL1a` from a coupling above
    the four bounds of `anchor_bounds`; from a `LastColdTwoLoopStep` it is `lastCold (2 ^ m * M)`
    from a side `M` at which `lastCold M` is above those bounds. -/
theorem summableTwoLoopColdChain_of_unified_cold_route
    {A : ℝ → ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁) (hroute : UnifiedColdRoute4D A c₁) :
    Nonempty (SummableTwoLoopColdChain A c₁) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < c₁ * Real.log 2 := mul_pos hc₁ hlog2
  have hb : 0 < (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 := by positivity
  have hT : ∀ y : ℝ, twoLoopStep c₁ y =
      y + c₁ * Real.log 2 + (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y := fun _ ↦ rfl
  rcases hroute with ⟨M, x, hM, hx, horb⟩ | ⟨β_uv, C_rem, hunb, hsand⟩ |
    ⟨β_uv, C_rem, y₀, M, hsand, hM, hy₀_uv, hy₀_c₁, hy₀_a2, hy₀_rem, hcold₀⟩ |
    ⟨lastCold, β_uv, C_rem, hC_nn, hlc_cold, hlc_top, hlc_step⟩ | hch
  · -- a cold orbit
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt (c₁ / (c₁ * Real.log 2))
    have hj₀' : c₁ < (j₀ : ℝ) * (c₁ * Real.log 2) := (div_lt_iff₀ ha).mp hj₀
    have hge : ∀ m : ℕ, x + (m : ℝ) * (c₁ * Real.log 2) ≤ twoLoopOrbit c₁ x (j₀ + m) := by
      intro m
      have h1 := twoLoopOrbit_ge_linear hc₁ hx (j₀ + m)
      have h2 : (0 : ℝ) ≤ (j₀ : ℝ) * (c₁ * Real.log 2) :=
        mul_nonneg (Nat.cast_nonneg j₀) ha.le
      push_cast at h1
      linarith
    have hmono : ∀ m : ℕ, c₁ ≤ twoLoopOrbit c₁ x (j₀ + m) := by
      intro m
      have h1 := twoLoopOrbit_ge_linear hc₁ hx (j₀ + m)
      have h2 : (0 : ℝ) ≤ (m : ℝ) * (c₁ * Real.log 2) :=
        mul_nonneg (Nat.cast_nonneg m) ha.le
      push_cast at h1
      linarith
    have hcold : ∀ m : ℕ,
        A (twoLoopOrbit c₁ x (j₀ + m)) (2 ^ m * (2 ^ j₀ * M)) ≤ 1 / 80 := by
      intro m
      have hpow : 2 ^ m * (2 ^ j₀ * M) = 2 ^ (j₀ + m) * M := by ring
      rw [hpow]
      exact horb (j₀ + m)
    have hstep : ∀ m : ℕ, |twoLoopOrbit c₁ x (j₀ + (m + 1)) -
        twoLoopStep c₁ (twoLoopOrbit c₁ x (j₀ + m))| ≤ 0 := by
      intro m
      have h1 : twoLoopOrbit c₁ x (j₀ + (m + 1)) =
          twoLoopStep c₁ (twoLoopOrbit c₁ x (j₀ + m)) := by
        rw [← Nat.add_assoc, twoLoopOrbit_succ]
      exact le_of_eq (by rw [h1, sub_self, abs_zero])
    exact ⟨
      { M := 2 ^ j₀ * M
        hM := one_le_two_pow_mul hM j₀
        y := fun m ↦ twoLoopOrbit c₁ x (j₀ + m)
        err := fun _ ↦ 0
        herr_nn := fun _ ↦ le_rfl
        herr_sum := summable_zero
        hy_ge := hmono
        hcold := hcold
        hstep := hstep
        hy_top := tendsto_atTop_of_linear ha hge }⟩
  · -- cold values at unbounded couplings, and a sandwich
    obtain ⟨y₀, hy₀_ge, M, hM, hcold₀⟩ := hunb (max (max β_uv c₁) (max (c₁ * Real.log 2 / 2)
      (Real.sqrt (2 * C_rem / (c₁ * Real.log 2)) + 1)))
    obtain ⟨h1, h2, h3, h4⟩ := anchor_bounds hc₁ hy₀_ge
    exact summableTwoLoopColdChain_of_anchor_and_sandwich hc₁ hsand hM h1 h2 h3 h4 hcold₀
  · -- one cold box above the bounds, and a sandwich
    exact summableTwoLoopColdChain_of_anchor_and_sandwich hc₁ hsand hM hy₀_uv hy₀_c₁ hy₀_a2
      hy₀_rem hcold₀
  · -- the step law of a last cold coupling
    obtain ⟨M', hM', hy₀_uv, hy₀_c₁, hy₀_a2, hy₀_rem⟩ : ∃ M' : ℕ, 1 ≤ M' ∧
        β_uv ≤ lastCold M' ∧ c₁ ≤ lastCold M' ∧ c₁ * Real.log 2 / 2 ≤ lastCold M' ∧
        C_rem / (lastCold M') ^ 2 ≤ c₁ * Real.log 2 / 2 := by
      obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hlc_top.eventually
        (Filter.eventually_ge_atTop (max (max β_uv c₁) (max (c₁ * Real.log 2 / 2)
          (Real.sqrt (2 * C_rem / (c₁ * Real.log 2)) + 1)))))
      obtain ⟨h1, h2, h3, h4⟩ := anchor_bounds hc₁ (hM₁ (max 1 M₁) (le_max_right 1 M₁))
      exact ⟨max 1 M₁, le_max_left 1 M₁, h1, h2, h3, h4⟩
    have hy₀_pos : 0 < lastCold M' := lt_of_lt_of_le hc₁ hy₀_c₁
    have hlin : ∀ m : ℕ,
        lastCold M' + (m : ℝ) * (c₁ * Real.log 2 / 2) ≤ lastCold (2 ^ m * M') := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hm_nn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2 / 2) :=
          mul_nonneg (Nat.cast_nonneg m) (by linarith)
        have hge : lastCold M' ≤ lastCold (2 ^ m * M') := by linarith
        have hst := hlc_step (2 ^ m * M') (one_le_two_pow_mul hM' m) (hy₀_uv.trans hge)
        have hpow : 2 ^ (m + 1) * M' = 2 * (2 ^ m * M') := by ring
        have hrem : C_rem / (lastCold (2 ^ m * M')) ^ 2 ≤ c₁ * Real.log 2 / 2 :=
          (div_le_div_of_nonneg_left hC_nn (pow_pos hy₀_pos 2)
            (pow_le_pow_left₀ hy₀_pos.le hge 2)).trans hy₀_rem
        have hpos_m : 0 < lastCold (2 ^ m * M') := lt_of_lt_of_le hy₀_pos hge
        have hb_pos : 0 < (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / lastCold (2 ^ m * M') :=
          div_pos hb hpos_m
        have h1 := (abs_le.mp hst).1
        rw [hT] at h1
        rw [hpow]
        push_cast
        linarith
    have hge_all : ∀ m : ℕ, lastCold M' ≤ lastCold (2 ^ m * M') := by
      intro m
      have h1 := hlin m
      have h2 : 0 ≤ (m : ℝ) * (c₁ * Real.log 2 / 2) :=
        mul_nonneg (Nat.cast_nonneg m) (by linarith)
      linarith
    have hstep4 : ∀ m : ℕ, |lastCold (2 ^ (m + 1) * M') -
        twoLoopStep c₁ (lastCold (2 ^ m * M'))| ≤ C_rem / (lastCold (2 ^ m * M')) ^ 2 := by
      intro m
      have hpow : 2 ^ (m + 1) * M' = 2 * (2 ^ m * M') := by ring
      rw [hpow]
      exact hlc_step (2 ^ m * M') (one_le_two_pow_mul hM' m) (hy₀_uv.trans (hge_all m))
    exact ⟨
      { M := M'
        hM := hM'
        y := fun m ↦ lastCold (2 ^ m * M')
        err := fun m ↦ C_rem / (lastCold (2 ^ m * M')) ^ 2
        herr_nn := fun m ↦ div_nonneg hC_nn (sq_nonneg _)
        herr_sum := summable_div_sq_of_linear hC_nn (half_pos ha) hy₀_a2 hlin
        hy_ge := fun m ↦ hy₀_c₁.trans (hge_all m)
        hcold := fun m ↦ hlc_cold (2 ^ m * M') (one_le_two_pow_mul hM' m)
        hstep := hstep4
        hy_top := tendsto_atTop_of_linear (half_pos ha) hlin }⟩
  · -- a chain
    exact hch

/-- For `c ≠ 0`: `-(β₀ + κ (c L) + (51 / 121) c G + d) / c` is
    `-β₀ / c + (-(κ L) + (G * (-(51 / 121)) + -d / c))`. -/
private lemma sched_exponent {c β₀ κ L G d : ℝ} (hc : c ≠ 0) :
    -(β₀ + κ * (c * L) + (51 / 121 : ℝ) * c * G + d) / c =
      -β₀ / c + (-(κ * L) + (G * (-(51 / 121 : ℝ)) + -d / c)) := by
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination (-(κ * L + (51 / 121 : ℝ) * G)) * hcc

/-- For `c ≠ 0`, `S ≠ 0` and `S = β₀ / c + κ L`:
    `(β₀ + κ (c L) + (51 / 121) c G + d) / c / S = 1 + (51 / 121) (G / S) + d / c / S`. -/
private lemma sched_ratio {c β₀ κ L G d S : ℝ} (hc : c ≠ 0) (hS : S ≠ 0)
    (hSdef : S = β₀ / c + κ * L) :
    (β₀ + κ * (c * L) + (51 / 121 : ℝ) * c * G + d) / c / S =
      1 + (51 / 121 : ℝ) * (G / S) + d / c / S := by
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  have hss : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
  linear_combination (κ * L * S⁻¹ + (51 / 121 : ℝ) * G * S⁻¹) * hcc - S⁻¹ * hSdef + hss

/-- **`FL1c` (`length_tendsto_of_schedule`).** For `c₁ > 0`, `β₀ ≥ 2 c₁`, numbers `δ k → 0` and
    positive numbers `w k = β₀ + k (c₁ log 2) + (51 / 121) c₁ log (β₀ / c₁ + k log 2) + δ k`:
    `2 ^ k * twoLoopSpacing c₁ (w k)` tends to `exp (-β₀ / c₁)`. -/
theorem length_tendsto_of_schedule {c₁ : ℝ} (hc₁ : 0 < c₁) {w δ : ℕ → ℝ} {β₀ : ℝ}
    (hβ₀ : 2 * c₁ ≤ β₀) (hδ0 : Tendsto δ atTop (nhds 0)) (hw_pos : ∀ k, 0 < w k)
    (hsched : ∀ k : ℕ, w k = β₀ + (k : ℝ) * (c₁ * Real.log 2) +
      (51 / 121 : ℝ) * c₁ * Real.log (β₀ / c₁ + (k : ℝ) * Real.log 2) + δ k) :
    Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * twoLoopSpacing c₁ (w k)) atTop
      (nhds (Real.exp (-β₀ / c₁))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hs_pos : ∀ k : ℕ, 0 < β₀ / c₁ + (k : ℝ) * Real.log 2 := by
    intro k
    have h1 : 0 < β₀ / c₁ := div_pos (by linarith) hc₁
    have h2 : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg k) hlog2.le
    linarith
  have hs_top : Tendsto (fun k : ℕ ↦ β₀ / c₁ + (k : ℝ) * Real.log 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop (β₀ / c₁)
      (tendsto_natCast_atTop_atTop.atTop_mul_const hlog2)
  have hrew : ∀ k : ℕ, (2 : ℝ) ^ k * twoLoopSpacing c₁ (w k) =
      Real.exp (-β₀ / c₁) *
        (((w k / c₁) / (β₀ / c₁ + (k : ℝ) * Real.log 2)) ^ (51 / 121 : ℝ) *
          Real.exp (-δ k / c₁)) := by
    intro k
    have hsk := hs_pos k
    have hwk : 0 < w k / c₁ := div_pos (hw_pos k) hc₁
    have h2k : Real.exp (-((k : ℝ) * Real.log 2)) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hsr : Real.exp (Real.log (β₀ / c₁ + (k : ℝ) * Real.log 2) * (-(51 / 121 : ℝ))) =
        (β₀ / c₁ + (k : ℝ) * Real.log 2) ^ (-(51 / 121 : ℝ)) :=
      (Real.rpow_def_of_pos hsk _).symm
    have harg : -(w k) / c₁ = -β₀ / c₁ + (-((k : ℝ) * Real.log 2) +
        (Real.log (β₀ / c₁ + (k : ℝ) * Real.log 2) * (-(51 / 121 : ℝ)) + -δ k / c₁)) := by
      rw [hsched k]
      exact sched_exponent hc₁.ne'
    have hexp : Real.exp (-(w k) / c₁) = Real.exp (-β₀ / c₁) * (((2 : ℝ) ^ k)⁻¹ *
        ((β₀ / c₁ + (k : ℝ) * Real.log 2) ^ (-(51 / 121 : ℝ)) * Real.exp (-δ k / c₁))) := by
      rw [harg, Real.exp_add, Real.exp_add, Real.exp_add, h2k, hsr]
    have hdivr : ((w k / c₁) / (β₀ / c₁ + (k : ℝ) * Real.log 2)) ^ (51 / 121 : ℝ) =
        (w k / c₁) ^ (51 / 121 : ℝ) *
          (β₀ / c₁ + (k : ℝ) * Real.log 2) ^ (-(51 / 121 : ℝ)) := by
      rw [Real.div_rpow hwk.le hsk.le, Real.rpow_neg hsk.le, div_eq_mul_inv]
    have hcc2 : (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero k two_ne_zero)
    have hsp : twoLoopSpacing c₁ (w k) =
        (w k / c₁) ^ (51 / 121 : ℝ) * Real.exp (-(w k) / c₁) := rfl
    rw [hsp, hexp, hdivr]
    linear_combination (Real.exp (-β₀ / c₁) * (w k / c₁) ^ (51 / 121 : ℝ) *
      (β₀ / c₁ + (k : ℝ) * Real.log 2) ^ (-(51 / 121 : ℝ)) * Real.exp (-δ k / c₁)) * hcc2
  have hw : ∀ k : ℕ, (w k / c₁) / (β₀ / c₁ + (k : ℝ) * Real.log 2) =
      1 + (51 / 121 : ℝ) * (Real.log (β₀ / c₁ + (k : ℝ) * Real.log 2) /
        (β₀ / c₁ + (k : ℝ) * Real.log 2)) +
        δ k / c₁ / (β₀ / c₁ + (k : ℝ) * Real.log 2) := by
    intro k
    rw [hsched k]
    exact sched_ratio hc₁.ne' (hs_pos k).ne' rfl
  have hlog_div : Tendsto (fun k : ℕ ↦ Real.log (β₀ / c₁ + (k : ℝ) * Real.log 2) /
      (β₀ / c₁ + (k : ℝ) * Real.log 2)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hs_top
  have hδ_c : Tendsto (fun k : ℕ ↦ δ k / c₁) atTop (nhds (0 / c₁)) := hδ0.div_const c₁
  rw [zero_div] at hδ_c
  have hδ_div : Tendsto (fun k : ℕ ↦ δ k / c₁ / (β₀ / c₁ + (k : ℝ) * Real.log 2)) atTop
      (nhds 0) := hδ_c.div_atTop hs_top
  have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hsum : Tendsto (fun k : ℕ ↦ 1 + (51 / 121 : ℝ) *
      (Real.log (β₀ / c₁ + (k : ℝ) * Real.log 2) / (β₀ / c₁ + (k : ℝ) * Real.log 2)) +
      δ k / c₁ / (β₀ / c₁ + (k : ℝ) * Real.log 2)) atTop
      (nhds (1 + (51 / 121 : ℝ) * 0 + 0)) :=
    (hc1.add (hlog_div.const_mul (51 / 121 : ℝ))).add hδ_div
  rw [mul_zero, add_zero, add_zero] at hsum
  have hrat_lim : Tendsto (fun k : ℕ ↦ (w k / c₁) / (β₀ / c₁ + (k : ℝ) * Real.log 2)) atTop
      (nhds 1) := hsum.congr fun k ↦ (hw k).symm
  have hrpow_lim : Tendsto (fun k : ℕ ↦
      ((w k / c₁) / (β₀ / c₁ + (k : ℝ) * Real.log 2)) ^ (51 / 121 : ℝ)) atTop
      (nhds ((1 : ℝ) ^ (51 / 121 : ℝ))) :=
    (Real.continuousAt_rpow_const 1 (51 / 121 : ℝ) (Or.inl one_ne_zero)).tendsto.comp hrat_lim
  rw [Real.one_rpow] at hrpow_lim
  have hneg : Tendsto (fun k : ℕ ↦ -δ k / c₁) atTop (nhds (-0 / c₁)) := hδ0.neg.div_const c₁
  rw [neg_zero, zero_div] at hneg
  have hexp_lim : Tendsto (fun k : ℕ ↦ Real.exp (-δ k / c₁)) atTop (nhds (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hneg
  rw [Real.exp_zero] at hexp_lim
  have hprod : Tendsto (fun k : ℕ ↦ Real.exp (-β₀ / c₁) *
      (((w k / c₁) / (β₀ / c₁ + (k : ℝ) * Real.log 2)) ^ (51 / 121 : ℝ) *
        Real.exp (-δ k / c₁))) atTop (nhds (Real.exp (-β₀ / c₁) * (1 * 1))) :=
    (hrpow_lim.mul hexp_lim).const_mul (Real.exp (-β₀ / c₁))
  rw [mul_one, mul_one] at hprod
  exact hprod.congr fun k ↦ (hrew k).symm

/-- **`FL1d` (`chain_length_tendsto`).** For `c₁ > 0`, couplings `y m ≥ c₁` and summable numbers
    `err m ≥ 0` with `|y (m + 1) - twoLoopStep c₁ (y m)| ≤ err m` for every `m`:
    `2 ^ m * twoLoopSpacing c₁ (y m)` tends to a positive number. -/
theorem chain_length_tendsto {c₁ : ℝ} (hc₁ : 0 < c₁) {y err : ℕ → ℝ}
    (herr_nn : ∀ m, 0 ≤ err m) (herr_sum : Summable err) (hy_ge : ∀ m, c₁ ≤ y m)
    (hstep : ∀ m, |y (m + 1) - twoLoopStep c₁ (y m)| ≤ err m) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m * twoLoopSpacing c₁ (y m)) atTop (nhds L) := by
  have hstep' : ∀ m, |y (m + 1) - (y m + c₁ * Real.log 2 +
      (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y m)| ≤ err m := hstep
  obtain ⟨m₀, β₀, δ, hβ₀, _, hδ0, hsched⟩ :=
    Aperanton.HardPartsProved4D.twoLoop_summable_to_explicit_schedule hc₁ herr_nn herr_sum
      hy_ge hstep'
  have hlim := length_tendsto_of_schedule hc₁ (w := fun k ↦ y (m₀ + k)) hβ₀ hδ0
    (fun k ↦ lt_of_lt_of_le hc₁ (hy_ge (m₀ + k))) hsched
  refine ⟨(2 : ℝ) ^ m₀ * Real.exp (-β₀ / c₁),
    mul_pos (pow_pos two_pos m₀) (Real.exp_pos _), ?_⟩
  refine (tendsto_add_atTop_iff_nat m₀).mp ?_
  refine (hlim.const_mul ((2 : ℝ) ^ m₀)).congr fun k ↦ ?_
  rw [Nat.add_comm k m₀, pow_add, mul_assoc]

/-- **`FL1e` (`coldAlong_coldScale_tunedWithin_of_coldChain`).** For `c₁ > 0` and a
    `SummableTwoLoopColdChain A c₁` named `ch`: the numbers
    `(2 ^ m * ch.M) * twoLoopSpacing c₁ (ch.y m)` tend to a number `ℓ_star > 0`, and for every
    `ε > 0` there is `m₁` such that the couplings `ch.y (m₁ + k)` and the sides
    `2 ^ (m₁ + k) * ch.M` satisfy `ColdAlong`, `ColdScale` and `TunedWithin c₁ … ℓ_star ε`. -/
theorem coldAlong_coldScale_tunedWithin_of_coldChain
    {A : ℝ → ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁) (ch : SummableTwoLoopColdChain A c₁) :
    ∃ ℓ_star : ℝ, 0 < ℓ_star ∧
      Tendsto (fun m : ℕ ↦ ((2 ^ m * ch.M : ℕ) : ℝ) * twoLoopSpacing c₁ (ch.y m))
        atTop (nhds ℓ_star) ∧
      ∀ ε : ℝ, 0 < ε → ∃ m₁ : ℕ,
        let βs : ℕ → ℝ := fun k ↦ ch.y (m₁ + k)
        let Ns : ℕ → ℕ := fun k ↦ 2 ^ (m₁ + k) * ch.M
        ColdAlong A βs Ns ∧ ColdScale A βs Ns ∧ TunedWithin c₁ βs Ns ℓ_star ε := by
  have hM_pos : (0 : ℝ) < (ch.M : ℝ) := Nat.cast_pos.mpr ch.hM
  obtain ⟨ℓ, hℓ_pos, hlen⟩ : ∃ ℓ : ℝ, 0 < ℓ ∧ Tendsto (fun m : ℕ ↦
      ((2 ^ m * ch.M : ℕ) : ℝ) * twoLoopSpacing c₁ (ch.y m)) atTop (nhds ℓ) := by
    obtain ⟨L, hL_pos, hL⟩ := chain_length_tendsto hc₁ ch.herr_nn ch.herr_sum ch.hy_ge ch.hstep
    refine ⟨(ch.M : ℝ) * L, mul_pos hM_pos hL_pos, ?_⟩
    refine (hL.const_mul (ch.M : ℝ)).congr fun m ↦ ?_
    push_cast
    ring
  refine ⟨ℓ, hℓ_pos, hlen, fun ε hε ↦ ?_⟩
  have hrel : Tendsto (fun m : ℕ ↦
      |(((2 ^ m * ch.M : ℕ) : ℝ) * twoLoopSpacing c₁ (ch.y m)) / ℓ - 1|) atTop
      (nhds |ℓ / ℓ - 1|) := ((hlen.div_const ℓ).sub tendsto_const_nhds).abs
  rw [div_self hℓ_pos.ne', sub_self, abs_zero] at hrel
  obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp (hrel.eventually (gt_mem_nhds hε))
  have hshift : Tendsto (fun k : ℕ ↦ m₂ + k) atTop atTop :=
    (tendsto_add_atTop_nat m₂).congr fun k ↦ Nat.add_comm k m₂
  have hcoldAlong : ColdAlong A (fun k ↦ ch.y (m₂ + k)) (fun k ↦ 2 ^ (m₂ + k) * ch.M) :=
    fun k ↦ ch.hcold (m₂ + k)
  have htop : Tendsto (fun k : ℕ ↦ ch.y (m₂ + k)) atTop atTop := ch.hy_top.comp hshift
  have hNtop : Tendsto (fun k : ℕ ↦ ((2 ^ (m₂ + k) * ch.M : ℕ) : ℝ)) atTop atTop := by
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (m₂ + k)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hshift
    refine (hpow.atTop_mul_const hM_pos).congr fun k ↦ ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hscale : ColdScale A (fun k ↦ ch.y (m₂ + k)) (fun k ↦ 2 ^ (m₂ + k) * ch.M) :=
    ⟨hcoldAlong, htop, fun k ↦ one_le_two_pow_mul ch.hM (m₂ + k), hNtop⟩
  have htuned : TunedWithin c₁ (fun k ↦ ch.y (m₂ + k)) (fun k ↦ 2 ^ (m₂ + k) * ch.M) ℓ ε :=
    ⟨hℓ_pos, hε, fun k ↦ (hm₂ (m₂ + k) (Nat.le_add_right m₂ k)).le⟩
  refine ⟨m₂, ?_⟩
  change ColdAlong A (fun k ↦ ch.y (m₂ + k)) (fun k ↦ 2 ^ (m₂ + k) * ch.M) ∧
    ColdScale A (fun k ↦ ch.y (m₂ + k)) (fun k ↦ 2 ^ (m₂ + k) * ch.M) ∧
    TunedWithin c₁ (fun k ↦ ch.y (m₂ + k)) (fun k ↦ 2 ^ (m₂ + k) * ch.M) ℓ ε
  exact ⟨hcoldAlong, hscale, htuned⟩

end ColdRouteUnification

/-! ## Section 2 (`FL2`). Two statements on real symmetric matrices -/

section Root1325Analysis

/-- For `W` with `Wᵀ * W = 1`: `W x ⬝ᵥ W x = x ⬝ᵥ x`. -/
lemma dotProduct_mulVec_of_isometry {n n' : Type*} [Fintype n] [Fintype n'] [DecidableEq n']
    {W : Matrix n n' ℝ} (hW : Wᵀ * W = 1) (x : n' → ℝ) :
    dotProduct (W.mulVec x) (W.mulVec x) = dotProduct x x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hW,
    Matrix.one_mulVec]

/-- `y ⬝ᵥ (U * diagonal d * Uᵀ) y = ∑ i, d i * (Uᵀ y) i ^ 2`. -/
lemma quadForm_spectral {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℝ)
    (d : n → ℝ) (y : n → ℝ) :
    dotProduct y ((U * Matrix.diagonal d * Uᵀ).mulVec y) =
      ∑ i : n, d i * (Uᵀ.mulVec y i) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- The square matrix whose rows of index below `k` are the rows of `G`, whose rows of index
    above `k` are the rows of the identity, and whose row `k` is zero. -/
private def trapMatrix {M m : ℕ} (G : Matrix (Fin M) (Fin m) ℝ) (k : ℕ) (hkM : k < M) :
    Matrix (Fin m) (Fin m) ℝ := fun j j' ↦
  if h : j.val < k then G ⟨j.val, lt_trans h hkM⟩ j'
  else if k < j.val then (if j = j' then 1 else 0) else 0

private lemma trapMatrix_lt {M m : ℕ} (G : Matrix (Fin M) (Fin m) ℝ) {k : ℕ} (hkM : k < M)
    (j j' : Fin m) (h : j.val < k) :
    trapMatrix G k hkM j j' = G ⟨j.val, lt_trans h hkM⟩ j' := by
  unfold trapMatrix
  simp only [h, ↓reduceDIte]

private lemma trapMatrix_mid {M m : ℕ} (G : Matrix (Fin M) (Fin m) ℝ) {k : ℕ} (hkM : k < M)
    (j j' : Fin m) (h : j.val = k) : trapMatrix G k hkM j j' = 0 := by
  have h1 : ¬ j.val < k := by omega
  have h2 : ¬ k < j.val := by omega
  unfold trapMatrix
  simp only [h1, h2, ↓reduceDIte, ↓reduceIte]

private lemma trapMatrix_gt {M m : ℕ} (G : Matrix (Fin M) (Fin m) ℝ) {k : ℕ} (hkM : k < M)
    (j j' : Fin m) (h : k < j.val) :
    trapMatrix G k hkM j j' = if j = j' then 1 else 0 := by
  have h1 : ¬ j.val < k := by omega
  unfold trapMatrix
  simp only [h1, h, ↓reduceDIte, ↓reduceIte]

/-- For `G : Matrix (Fin M) (Fin m) ℝ` and `k < m`, `k < M` there is a vector `a ≠ 0` with
    `a j = 0` for every `j` of index above `k` and `(G a) i = 0` for every `i` of index below
    `k`. -/
lemma exists_trap_vector {M m : ℕ} (G : Matrix (Fin M) (Fin m) ℝ) {k : ℕ} (hkm : k < m)
    (hkM : k < M) :
    ∃ a : Fin m → ℝ, a ≠ 0 ∧ (∀ j : Fin m, k < j.val → a j = 0) ∧
      ∀ i : Fin M, i.val < k → G.mulVec a i = 0 := by
  have hdet : (trapMatrix G k hkM).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero ⟨k, hkm⟩ fun j' ↦ trapMatrix_mid G hkM ⟨k, hkm⟩ j' rfl
  obtain ⟨a, ha_ne, haT⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨a, ha_ne, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · have h1 : ∑ j' : Fin m, trapMatrix G k hkM j j' * a j' = 0 := congrFun haT j
    have hrow : ∀ j' : Fin m, trapMatrix G k hkM j j' * a j' = if j = j' then a j' else 0 := by
      intro j'
      rw [trapMatrix_gt G hkM j j' hj, ite_mul, one_mul, zero_mul]
    simp only [hrow, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    exact h1
  · have h1 : ∑ j' : Fin m, trapMatrix G k hkM ⟨i.val, lt_trans hi hkm⟩ j' * a j' = 0 :=
      congrFun haT ⟨i.val, lt_trans hi hkm⟩
    have hrow : ∀ j' : Fin m, trapMatrix G k hkM ⟨i.val, lt_trans hi hkm⟩ j' = G i j' :=
      fun j' ↦ trapMatrix_lt G hkM ⟨i.val, lt_trans hi hkm⟩ j' hi
    simp only [hrow] at h1
    exact h1

/-- **`FL2a` (`root1325_rank1_wave_share_gives_cold`).** For a real symmetric matrix `P` with
    `tr P > 0`, a vector `ψ` with `ψ ⬝ᵥ ψ = 1` and a number `s > 0` with `s * tr P ≤ ψ ⬝ᵥ P ψ`:
    `tr (P * P) > 0`, `(s * tr P) ^ 2 ≤ tr (P * P)`,
    `2 * log (tr P) - log (tr (P * P)) ≤ 1 / s ^ 2 - 1`, and for `s ≥ 161 / 162` that number is
    at most `323 / 25921` and below `1 / 80`. -/
theorem root1325_rank1_wave_share_gives_cold {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    (_hP_psd : ∀ v : ι → ℝ, 0 ≤ dotProduct v (P.mulVec v))
    (hZ_pos : 0 < P.trace)
    {ψ : ι → ℝ} (hψ_norm : dotProduct ψ ψ = 1)
    {s : ℝ} (hs : 0 < s) (hshare : s * P.trace ≤ dotProduct ψ (P.mulVec ψ)) :
    0 < (P * P).trace ∧
    (s * P.trace) ^ 2 ≤ (P * P).trace ∧
    2 * Real.log P.trace - Real.log (P * P).trace ≤ 1 / s ^ 2 - 1 ∧
    (161 / 162 ≤ s → 2 * Real.log P.trace - Real.log (P * P).trace ≤ 323 / 25921 ∧
      2 * Real.log P.trace - Real.log (P * P).trace < 1 / 80) := by
  have htr : (P * P).trace = ∑ i : ι, ∑ j : ι, (P i j) ^ 2 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : P j i = P i j := by
      have h := congrFun (congrFun hP.eq i) j
      rwa [Matrix.transpose_apply] at h
    rw [hji, sq]
  have hψ1 : ∑ j : ι, (ψ j) ^ 2 = 1 := by
    have h0 : ∑ j : ι, (ψ j) ^ 2 = dotProduct ψ ψ :=
      Finset.sum_congr rfl fun j _ ↦ sq (ψ j)
    rw [h0, hψ_norm]
  have hrow : ∀ i : ι, (P.mulVec ψ i) ^ 2 ≤ ∑ j : ι, (P i j) ^ 2 := by
    intro i
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun j ↦ P i j) ψ
    rw [hψ1, mul_one] at h
    exact h
  have hPψ : dotProduct (P.mulVec ψ) (P.mulVec ψ) ≤ (P * P).trace := by
    have h0 : dotProduct (P.mulVec ψ) (P.mulVec ψ) = ∑ i : ι, (P.mulVec ψ i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq (P.mulVec ψ i)).symm
    rw [htr, h0]
    exact Finset.sum_le_sum fun i _ ↦ hrow i
  have hCS : (dotProduct ψ (P.mulVec ψ)) ^ 2 ≤ dotProduct (P.mulVec ψ) (P.mulVec ψ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) ψ (P.mulVec ψ)
    have h0 : ∑ i : ι, (P.mulVec ψ i) ^ 2 = dotProduct (P.mulVec ψ) (P.mulVec ψ) :=
      Finset.sum_congr rfl fun i _ ↦ sq (P.mulVec ψ i)
    rw [hψ1, one_mul, h0] at h
    exact h
  have hsZ_pos : 0 < s * P.trace := mul_pos hs hZ_pos
  have hsZ_sq : (s * P.trace) ^ 2 ≤ (P * P).trace :=
    ((pow_le_pow_left₀ hsZ_pos.le hshare 2).trans hCS).trans hPψ
  have htr2_pos : 0 < (P * P).trace := lt_of_lt_of_le (pow_pos hsZ_pos 2) hsZ_sq
  have hdef : 2 * Real.log P.trace - Real.log (P * P).trace ≤ 1 / s ^ 2 - 1 := by
    have hlog_eq : 2 * Real.log P.trace - Real.log (P * P).trace =
        Real.log (P.trace ^ 2 / (P * P).trace) := by
      rw [Real.log_div (pow_pos hZ_pos 2).ne' htr2_pos.ne', Real.log_pow]
      norm_num
    have h2 : s ^ 2 * P.trace ^ 2 ≤ (P * P).trace := by
      rw [← mul_pow]
      exact hsZ_sq
    have hrat : P.trace ^ 2 / (P * P).trace ≤ 1 / s ^ 2 := by
      rw [div_le_div_iff₀ htr2_pos (pow_pos hs 2), one_mul]
      linarith
    have hle := Real.log_le_sub_one_of_pos (div_pos (pow_pos hZ_pos 2) htr2_pos)
    rw [hlog_eq]
    linarith
  refine ⟨htr2_pos, hsZ_sq, hdef, fun hs161 ↦ ?_⟩
  have hinv_le : 1 / s ^ 2 ≤ (162 / 161 : ℝ) ^ 2 := by
    rw [div_le_iff₀ (pow_pos hs 2)]
    have hsq : (161 / 162 : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hs161 2
    nlinarith
  have hnum : (162 / 161 : ℝ) ^ 2 - 1 = 323 / 25921 := by norm_num
  have h323 : 2 * Real.log P.trace - Real.log (P * P).trace ≤ 323 / 25921 := by linarith
  exact ⟨h323, by linarith⟩

/-- **`FL2b` (`root1325_full_slice_isometry_spectral_trap`).** For `P = U_P diag(p) U_Pᵀ` and
    `Q = U_Q diag(q) U_Qᵀ` with `U_Pᵀ U_P = 1`, `U_Qᵀ U_Q = 1`, `p` and `q` antitone, a matrix `V`
    with `Vᵀ V = 1` and a number `κ > 0` with `κ (v ⬝ᵥ Q v) ≤ V v ⬝ᵥ P (V v)` for every `v`:
    `κ * q k ≤ p k` at every index `k` of both, and for `q k, p k, tr P, tr Q > 0`,
    `2 log ((q k / tr Q) / (p k / tr P)) ≤ 2 (log (tr P) - log (κ * tr Q))`. -/
theorem root1325_full_slice_isometry_spectral_trap {M m : ℕ}
    {P : Matrix (Fin M) (Fin M) ℝ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {U_P : Matrix (Fin M) (Fin M) ℝ} {U_Q : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin M → ℝ} {q : Fin m → ℝ}
    (hUp_L : U_Pᵀ * U_P = 1) (hUq_L : U_Qᵀ * U_Q = 1)
    (hP_spec : P = U_P * Matrix.diagonal p * U_Pᵀ)
    (hQ_spec : Q = U_Q * Matrix.diagonal q * U_Qᵀ)
    (hp_anti : Antitone p) (hq_anti : Antitone q)
    {V : Matrix (Fin M) (Fin m) ℝ} (hV_iso : Vᵀ * V = 1)
    {κ : ℝ} (hκ : 0 < κ)
    (hdom : ∀ v : Fin m → ℝ, κ * dotProduct v (Q.mulVec v) ≤
      dotProduct (V.mulVec v) (P.mulVec (V.mulVec v)))
    {k : ℕ} (hkm : k < m) (hkM : k < M) :
    κ * q ⟨k, hkm⟩ ≤ p ⟨k, hkM⟩ ∧
    (0 < q ⟨k, hkm⟩ → 0 < p ⟨k, hkM⟩ → 0 < P.trace → 0 < Q.trace →
      2 * Real.log ((q ⟨k, hkm⟩ / Q.trace) / (p ⟨k, hkM⟩ / P.trace)) ≤
        2 * (Real.log P.trace - Real.log (κ * Q.trace))) := by
  obtain ⟨a, ha_ne, ha_hi, ha_lo⟩ := exists_trap_vector (U_Pᵀ * V * U_Q) hkm hkM
  have hUp_R : U_P * U_Pᵀ = 1 := mul_eq_one_comm.mp hUp_L
  have ha_pos : 0 < dotProduct a a := by
    obtain ⟨j₀, hj₀⟩ : ∃ j, a j ≠ 0 := by
      by_contra h
      push Not at h
      exact ha_ne (funext h)
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ a j * a j :=
      fun j _ ↦ mul_self_nonneg (a j)
    have hle : a j₀ * a j₀ ≤ ∑ j : Fin m, a j * a j :=
      Finset.single_le_sum hnn (Finset.mem_univ j₀)
    have hpos : 0 < a j₀ * a j₀ := mul_self_pos.mpr hj₀
    exact lt_of_lt_of_le hpos hle
  have hnorm : dotProduct ((U_Pᵀ * V * U_Q).mulVec a) ((U_Pᵀ * V * U_Q).mulVec a) =
      dotProduct a a := by
    have hW : (U_Pᵀ * V * U_Q)ᵀ * (U_Pᵀ * V * U_Q) = 1 := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc U_Qᵀ * (Vᵀ * U_P) * (U_Pᵀ * V * U_Q)
          = U_Qᵀ * (Vᵀ * ((U_P * U_Pᵀ) * V)) * U_Q := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUp_R, Matrix.one_mul, hV_iso, Matrix.mul_one, hUq_L]
    exact dotProduct_mulVec_of_isometry hW a
  have hlam_Q : dotProduct (U_Q.mulVec a) (Q.mulVec (U_Q.mulVec a)) =
      ∑ j : Fin m, q j * (a j) ^ 2 := by
    have hUa : U_Qᵀ.mulVec (U_Q.mulVec a) = a := by
      rw [Matrix.mulVec_mulVec, hUq_L, Matrix.one_mulVec]
    rw [hQ_spec, quadForm_spectral, hUa]
  have hlam_P : dotProduct (V.mulVec (U_Q.mulVec a)) (P.mulVec (V.mulVec (U_Q.mulVec a))) =
      ∑ i : Fin M, p i * ((U_Pᵀ * V * U_Q).mulVec a i) ^ 2 := by
    have hb : U_Pᵀ.mulVec (V.mulVec (U_Q.mulVec a)) = (U_Pᵀ * V * U_Q).mulVec a := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hP_spec, quadForm_spectral, hb]
  have hQ_ge : q ⟨k, hkm⟩ * dotProduct a a ≤ ∑ j : Fin m, q j * (a j) ^ 2 := by
    have h0 : q ⟨k, hkm⟩ * dotProduct a a = ∑ j : Fin m, q ⟨k, hkm⟩ * (a j * a j) := by
      unfold dotProduct
      rw [Finset.mul_sum]
    rw [h0]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : k < j.val
    · rw [ha_hi j hj]
      simp
    · have hle : j ≤ (⟨k, hkm⟩ : Fin m) := by
        change j.val ≤ k
        omega
      have hq : q ⟨k, hkm⟩ ≤ q j := hq_anti hle
      rw [sq]
      exact mul_le_mul_of_nonneg_right hq (mul_self_nonneg (a j))
  have hP_le : ∑ i : Fin M, p i * ((U_Pᵀ * V * U_Q).mulVec a i) ^ 2 ≤
      p ⟨k, hkM⟩ * dotProduct a a := by
    have h0 : p ⟨k, hkM⟩ *
        dotProduct ((U_Pᵀ * V * U_Q).mulVec a) ((U_Pᵀ * V * U_Q).mulVec a) =
        ∑ i : Fin M, p ⟨k, hkM⟩ *
          ((U_Pᵀ * V * U_Q).mulVec a i * (U_Pᵀ * V * U_Q).mulVec a i) := by
      unfold dotProduct
      rw [Finset.mul_sum]
    rw [← hnorm, h0]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i.val < k
    · rw [ha_lo i hi]
      simp
    · have hle : (⟨k, hkM⟩ : Fin M) ≤ i := by
        change k ≤ i.val
        omega
      have hp : p i ≤ p ⟨k, hkM⟩ := hp_anti hle
      rw [sq]
      exact mul_le_mul_of_nonneg_right hp (mul_self_nonneg _)
  have hκq_le_p : κ * q ⟨k, hkm⟩ ≤ p ⟨k, hkM⟩ := by
    have h1 := hdom (U_Q.mulVec a)
    rw [hlam_Q, hlam_P] at h1
    have h2 : κ * (q ⟨k, hkm⟩ * dotProduct a a) ≤ p ⟨k, hkM⟩ * dotProduct a a :=
      ((mul_le_mul_of_nonneg_left hQ_ge hκ.le).trans h1).trans hP_le
    have h3 : (κ * q ⟨k, hkm⟩) * dotProduct a a ≤ p ⟨k, hkM⟩ * dotProduct a a := by
      rw [mul_assoc]
      exact h2
    exact le_of_mul_le_mul_right h3 ha_pos
  refine ⟨hκq_le_p, fun hqk hpk hZ hZ' ↦ ?_⟩
  have hlog1 : Real.log ((q ⟨k, hkm⟩ / Q.trace) / (p ⟨k, hkM⟩ / P.trace)) =
      Real.log (q ⟨k, hkm⟩) - Real.log Q.trace -
        (Real.log (p ⟨k, hkM⟩) - Real.log P.trace) := by
    rw [Real.log_div (div_pos hqk hZ').ne' (div_pos hpk hZ).ne', Real.log_div hqk.ne' hZ'.ne',
      Real.log_div hpk.ne' hZ.ne']
  have hlog2 : Real.log (κ * Q.trace) = Real.log κ + Real.log Q.trace :=
    Real.log_mul hκ.ne' hZ'.ne'
  have hlog3 : Real.log κ + Real.log (q ⟨k, hkm⟩) ≤ Real.log (p ⟨k, hkM⟩) := by
    rw [← Real.log_mul hκ.ne' hqk.ne']
    exact Real.log_le_log (mul_pos hκ hqk) hκq_le_p
  rw [hlog1, hlog2]
  linarith

end Root1325Analysis

/-! ## Section 3 (`FL3`). Two sector totals and their ratio -/

section Root1326TwistRatio

/-- **`FL3` (`root1326_twist_ratio_sector_bounds`).** For numbers `Z_p > Z_m ≥ 0`, `Z2_p > 0`,
    `Z2_m ≥ 0` with `Z2_p ≤ Z_p ^ 2` and `Z2_m ≤ Z_m ^ 2`, put `Z₀ = Z_p + Z_m`,
    `Z₂ = Z2_p + Z2_m` and `R = (Z_p - Z_m) / Z₀`. Then `0 < R ≤ 1`,
    `log (2 / (1 + R ^ 2)) ≤ 2 log Z₀ - log Z₂`, and
    `2 log Z₀ - log Z₂ ≤ (2 log Z_p - log Z2_p) + 2 log (2 / (1 + R))`. -/
theorem root1326_twist_ratio_sector_bounds
    {Z_p Z_m Z2_p Z2_m : ℝ}
    (hZp : 0 < Z_p) (hZm : 0 ≤ Z_m) (hZm_lt : Z_m < Z_p)
    (hZ2p : 0 < Z2_p) (hZ2m : 0 ≤ Z2_m)
    (hpos_p : Z2_p ≤ Z_p ^ 2) (hpos_m : Z2_m ≤ Z_m ^ 2) :
    let Z₀ : ℝ := Z_p + Z_m
    let Z₂ : ℝ := Z2_p + Z2_m
    let R : ℝ := (Z_p - Z_m) / Z₀
    0 < R ∧ R ≤ 1 ∧
    Real.log (2 / (1 + R ^ 2)) ≤ 2 * Real.log Z₀ - Real.log Z₂ ∧
    2 * Real.log Z₀ - Real.log Z₂ ≤
      (2 * Real.log Z_p - Real.log Z2_p) + 2 * Real.log (2 / (1 + R)) := by
  have key : ∀ Z₀ Z₂ R : ℝ, Z₀ = Z_p + Z_m → Z₂ = Z2_p + Z2_m → R = (Z_p - Z_m) / Z₀ →
      0 < R ∧ R ≤ 1 ∧ Real.log (2 / (1 + R ^ 2)) ≤ 2 * Real.log Z₀ - Real.log Z₂ ∧
      2 * Real.log Z₀ - Real.log Z₂ ≤
        (2 * Real.log Z_p - Real.log Z2_p) + 2 * Real.log (2 / (1 + R)) := by
    intro Z₀ Z₂ R hZ₀_def hZ₂_def hR
    have hZ₀_pos : 0 < Z₀ := by
      rw [hZ₀_def]
      exact add_pos_of_pos_of_nonneg hZp hZm
    have hZ₂_pos : 0 < Z₂ := by
      rw [hZ₂_def]
      exact add_pos_of_pos_of_nonneg hZ2p hZ2m
    have hR_pos : 0 < R := by
      rw [hR]
      exact div_pos (sub_pos.mpr hZm_lt) hZ₀_pos
    have hR_def : R * Z₀ = Z_p - Z_m := by
      rw [hR]
      exact div_mul_cancel₀ (Z_p - Z_m) hZ₀_pos.ne'
    have hR_le : R ≤ 1 := by
      rw [hR]
      exact (div_le_one hZ₀_pos).mpr (by linarith)
    have h1pR_pos : 0 < 1 + R := by linarith
    have hZp_eq : 2 * Z_p = Z₀ * (1 + R) := by
      linear_combination (-1 : ℝ) * hZ₀_def - hR_def
    have hZm_eq : 2 * Z_m = Z₀ * (1 - R) := by
      linear_combination (-1 : ℝ) * hZ₀_def + hR_def
    have hsum_sq : 2 * (Z_p ^ 2 + Z_m ^ 2) = Z₀ ^ 2 * (1 + R ^ 2) := by
      linear_combination (1 / 2 : ℝ) * (2 * Z_p + Z₀ * (1 + R)) * hZp_eq +
        (1 / 2 : ℝ) * (2 * Z_m + Z₀ * (1 - R)) * hZm_eq
    have hlow : Real.log (2 / (1 + R ^ 2)) ≤ 2 * Real.log Z₀ - Real.log Z₂ := by
      have h1R2 : 0 < 1 + R ^ 2 := by positivity
      have hle : 2 * Z₂ ≤ Z₀ ^ 2 * (1 + R ^ 2) := by linarith
      have hrat : 2 / (1 + R ^ 2) ≤ Z₀ ^ 2 / Z₂ := by
        rw [div_le_div_iff₀ h1R2 hZ₂_pos]
        exact hle
      have hlog := Real.log_le_log (div_pos two_pos h1R2) hrat
      rw [Real.log_div (pow_pos hZ₀_pos 2).ne' hZ₂_pos.ne', Real.log_pow,
        Nat.cast_ofNat] at hlog
      exact hlog
    have hhi : 2 * Real.log Z₀ - Real.log Z₂ ≤
        (2 * Real.log Z_p - Real.log Z2_p) + 2 * Real.log (2 / (1 + R)) := by
      have hZ₀_eq : Z₀ = Z_p * (2 / (1 + R)) := by
        rw [mul_div_assoc', eq_div_iff h1pR_pos.ne']
        linarith
      have hlog_Z₀ : Real.log Z₀ = Real.log Z_p + Real.log (2 / (1 + R)) := by
        have h := Real.log_mul hZp.ne' (div_pos two_pos h1pR_pos).ne'
        rw [← hZ₀_eq] at h
        exact h
      have hlog_Z₂ : Real.log Z2_p ≤ Real.log Z₂ := Real.log_le_log hZ2p (by linarith)
      linarith
    exact ⟨hR_pos, hR_le, hlow, hhi⟩
  intro Z₀ Z₂ R
  exact key Z₀ Z₂ R rfl rfl rfl

end Root1326TwistRatio

/-! ## Section 4 (`FL4`). An interval that ends below a number -/

section Root1305Window

/-- **`FL4` (`root1305_window_ends_below_threshold`).** For `β_win < β_thresh`: no `β` of
    `[0, β_win]` has `β_thresh ≤ β`, and `0 < β_thresh - β_win`. -/
theorem root1305_window_ends_below_threshold {β_win β_thresh : ℝ} (hlt : β_win < β_thresh) :
    (∀ β ∈ Set.Icc (0 : ℝ) β_win, ¬ (β_thresh ≤ β)) ∧ 0 < β_thresh - β_win :=
  ⟨fun _ hβ hge ↦ not_lt.mpr (hge.trans hβ.2) hlt, sub_pos.mpr hlt⟩

end Root1305Window

/-! ## Section 5 (`FL5`). Four structures of limit data, and the assembly -/

section Item1AndItem2ToClayStandard

/-- **`SignProductsClause4D`.** A real Hilbert space `H` with a vector `Ω` of norm `1` and
    continuous linear maps `P t`, symmetric contractions for `t ≥ 0` with `P 0 = 1`,
    `P (s + t) = (P s).comp (P t)` and `P t Ω = Ω`. -/
structure SignProductsClause4D where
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

attribute [instance] SignProductsClause4D.instNormed
attribute [instance] SignProductsClause4D.instInner
attribute [instance] SignProductsClause4D.instComplete

/-- **`WilsonTwoPointMatchClause4D SP ℓ M`.** Numbers `C_lat ψ m k` with, for `⟪Ω, ψ⟫ = 0`:
    `C_lat ψ m 0 ≥ 0`, `C_lat ψ m 0 → ‖ψ‖ ^ 2`,
    `C_lat ψ m ⌊t / (ℓ / (2 ^ m * M))⌋₊ → ⟪ψ, P t ψ⟫` for `t ≥ 0`, and
    `C_lat ψ m k ≤ exp (-(log (20 / 17) / (2 ^ m * M)) * k) * C_lat ψ m 0`; functions
    `S₂_lat m → S₂` and `S₄_lat m → S₄` pointwise, whose change under an element of `SO4Group` at
    given points is at most a constant times `(ℓ / (2 ^ m * M)) ^ 2`. -/
structure WilsonTwoPointMatchClause4D (SP : SignProductsClause4D) (ℓ : ℝ) (M : ℕ) where
  /-- The numbers at the index `m` and the step `k`. -/
  C_lat : SP.H → ℕ → ℕ → ℝ
  hC0_nn : ∀ ψ : SP.H, inner ℝ SP.Ω ψ = 0 → ∀ m, 0 ≤ C_lat ψ m 0
  hC0_lim : ∀ ψ : SP.H, inner ℝ SP.Ω ψ = 0 →
    Tendsto (fun m ↦ C_lat ψ m 0) atTop (nhds (‖ψ‖ ^ 2))
  hC_lim : ∀ ψ : SP.H, inner ℝ SP.Ω ψ = 0 → ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun m ↦ C_lat ψ m (Nat.floor (t / (ℓ / ((2 ^ m * M : ℕ) : ℝ))))) atTop
      (nhds (inner ℝ ψ (SP.P t ψ)))
  hlattice_gap : ∀ ψ : SP.H, inner ℝ SP.Ω ψ = 0 → ∀ m k : ℕ, C_lat ψ m k ≤
    Real.exp (-(Real.log (20 / 17) / ((2 ^ m * M : ℕ) : ℝ)) * (k : ℝ)) * C_lat ψ m 0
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

/-- **`TestFreeMidpointClause4D SP`.** A vector `ψ_exc` with `⟪Ω, ψ_exc⟫ = 0`,
    `‖ψ_exc‖ ^ 2 ≤ B_exc` and `ε_exc ≤ ⟪ψ_exc, P t₀ ψ_exc⟫`, with `t₀, ε_exc > 0`. -/
structure TestFreeMidpointClause4D (SP : SignProductsClause4D) where
  /-- A vector orthogonal to `Ω`. -/
  ψ_exc : SP.H
  /-- The time. -/
  t₀ : ℝ
  /-- The bound of the square of the norm. -/
  B_exc : ℝ
  /-- The lower bound. -/
  ε_exc : ℝ
  ht₀_pos : 0 < t₀
  hε_pos : 0 < ε_exc
  hψ_orth : inner ℝ SP.Ω ψ_exc = 0
  hψ_norm_le : ‖ψ_exc‖ ^ 2 ≤ B_exc
  hψ_surv : ε_exc ≤ inner ℝ ψ_exc (SP.P t₀ ψ_exc)

/-- **`FourPointFloorClause4D WM`.** A point `x_ng` and a number `c₄ > 0` with
    `c₄ ≤ |ursell4Diag (WM.S₂_lat m) (WM.S₄_lat m) x_ng|` for all large `m`. -/
structure FourPointFloorClause4D {SP : SignProductsClause4D} {ℓ : ℝ} {M : ℕ}
    (WM : WilsonTwoPointMatchClause4D SP ℓ M) where
  /-- The point. -/
  x_ng : Fin 4 → ℝ
  /-- The lower bound. -/
  c₄ : ℝ
  hc₄_pos : 0 < c₄
  hfloor : ∀ᶠ m : ℕ in atTop, c₄ ≤ |ursell4Diag (WM.S₂_lat m) (WM.S₄_lat m) x_ng|

/-- **`FourCorrelatorClauses4D A c₁`.** For every `SummableTwoLoopColdChain A c₁` named `ch` and
    every `ℓ > 0`: a `SignProductsClause4D`, a `WilsonTwoPointMatchClause4D` of it at `ℓ` and
    `ch.M`, a `TestFreeMidpointClause4D` and a `FourPointFloorClause4D`. -/
structure FourCorrelatorClauses4D (A : ℝ → ℕ → ℝ) (c₁ : ℝ) where
  /-- The four structures at a chain and a length. -/
  build : ∀ (ch : SummableTwoLoopColdChain A c₁) (ℓ : ℝ), 0 < ℓ →
    Σ (SP : SignProductsClause4D) (WM : WilsonTwoPointMatchClause4D SP ℓ ch.M),
      TestFreeMidpointClause4D SP × FourPointFloorClause4D WM

/-- **THE ASSEMBLY (`item1_and_item2_imply_clay_standard_4D`).** For `c₁ > 0`: FROM an
    `UnifiedColdRoute4D A c₁` and a `FourCorrelatorClauses4D A c₁` there are a number
    `ℓ_star > 0`, a `ClayStandardYangMills4D c₁ ℓ_star` named `𝒯` and a
    `SummableTwoLoopColdChain A c₁` named `ch` with `0 < 𝒯.Δ`, `𝒯.Δ = log (20 / 17) / ℓ_star`,
    and for every `ε > 0` an index `m₁` such that the couplings `ch.y (m₁ + k)` and the sides
    `2 ^ (m₁ + k) * ch.M` satisfy `ColdAlong`, `ColdScale` and `TunedWithin c₁ … ℓ_star ε`. The
    number `ℓ_star` is the limit of `(2 ^ m * ch.M) * twoLoopSpacing c₁ (ch.y m)`; the space,
    the vector, the maps and the functions `S₂`, `S₄` of `𝒯` are those of the four structures
    at `ch` and `ℓ_star`. -/
theorem item1_and_item2_imply_clay_standard_4D
    {A : ℝ → ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hItem1 : UnifiedColdRoute4D A c₁)
    (hItem2 : FourCorrelatorClauses4D A c₁) :
    ∃ (ℓ_star : ℝ) (𝒯 : ClayStandardYangMills4D c₁ ℓ_star)
      (ch : SummableTwoLoopColdChain A c₁),
      0 < ℓ_star ∧ 0 < 𝒯.Δ ∧ 𝒯.Δ = Real.log (20 / 17) / ℓ_star ∧
      (∀ ε : ℝ, 0 < ε → ∃ m₁ : ℕ,
        let βs : ℕ → ℝ := fun k ↦ ch.y (m₁ + k)
        let Ns : ℕ → ℕ := fun k ↦ 2 ^ (m₁ + k) * ch.M
        ColdAlong A βs Ns ∧ ColdScale A βs Ns ∧ TunedWithin c₁ βs Ns ℓ_star ε) := by
  obtain ⟨ch⟩ := summableTwoLoopColdChain_of_unified_cold_route hc₁ hItem1
  obtain ⟨ℓ, hℓ, _, htuned⟩ := coldAlong_coldScale_tunedWithin_of_coldChain hc₁ ch
  obtain ⟨SP, WM, TF, FP⟩ := hItem2.build ch ℓ hℓ
  let a : ℕ → ℝ := fun m ↦ ℓ / ((2 ^ m * ch.M : ℕ) : ℝ)
  have hM_pos : (0 : ℝ) < (ch.M : ℝ) := Nat.cast_pos.mpr ch.hM
  have hN_pos : ∀ m : ℕ, (0 : ℝ) < ((2 ^ m * ch.M : ℕ) : ℝ) := fun m ↦
    Nat.cast_pos.mpr (Nat.mul_pos (pow_pos two_pos m) ch.hM)
  have ha_pos : ∀ m : ℕ, 0 < a m := fun m ↦ div_pos hℓ (hN_pos m)
  have ha_scale : ∀ m : ℕ, ((2 ^ m * ch.M : ℕ) : ℝ) * a m = ℓ := fun m ↦
    mul_div_cancel₀ ℓ (hN_pos m).ne'
  have ha_zero : Tendsto a atTop (nhds 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hden : Tendsto (fun m : ℕ ↦ ((2 ^ m * ch.M : ℕ) : ℝ)) atTop atTop := by
      refine (hpow.atTop_mul_const hM_pos).congr fun m ↦ ?_
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact tendsto_const_nhds.div_atTop hden
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ := div_pos (Real.log_pos (by norm_num)) hℓ
  have hgap_quad : ∀ t : ℝ, 0 ≤ t → ∀ ψ : SP.H, inner ℝ SP.Ω ψ = 0 →
      inner ℝ ψ (SP.P t ψ) ≤ Real.exp (-(Real.log (20 / 17) / ℓ) * t) * ‖ψ‖ ^ 2 := by
    intro t ht ψ hψ
    have h00 : inner ℝ ψ (SP.P 0 ψ) = ‖ψ‖ ^ 2 := by
      rw [SP.hP_zero, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    have hlim0 : Tendsto (fun m : ℕ ↦ WM.C_lat ψ m 0) atTop
        (nhds (inner ℝ ψ (SP.P 0 ψ))) := by
      rw [h00]
      exact WM.hC0_lim ψ hψ
    have h := continuum_mass_gap_of_lattice_cold_ladder hℓ ha_pos ha_zero ha_scale
      (C_lat := WM.C_lat ψ) (C_cont := fun s ↦ inner ℝ ψ (SP.P s ψ)) hlim0 (WM.hC_lim ψ hψ)
      (WM.hlattice_gap ψ hψ) (WM.hC0_nn ψ hψ) t ht
    have h' : inner ℝ ψ (SP.P t ψ) ≤ Real.exp (-(Real.log (20 / 17) / ℓ) * t) *
        inner ℝ ψ (SP.P 0 ψ) := h
    rw [h00] at h'
    exact h'
  have hgap_norm : ∀ t : ℝ, 0 ≤ t → ∀ ψ : SP.H, inner ℝ SP.Ω ψ = 0 →
      ‖SP.P t ψ‖ ≤ Real.exp (-(Real.log (20 / 17) / ℓ) * t) * ‖ψ‖ :=
    (clay_norm_gap_iff_quad_gap SP.hP_add SP.hP_symm).mpr hgap_quad
  obtain ⟨hvac_unique, hvac_ergodic⟩ :=
    clay_vacuum_unique_and_ergodic_of_mass_gap SP.hΩ_norm hΔ_pos SP.hP_vac hgap_norm
  obtain ⟨hψ_ne, _, hΔ_upper⟩ := clay_excited_gap_upper_bound TF.ht₀_pos TF.hε_pos
    (hgap_quad TF.t₀ TF.ht₀_pos.le TF.ψ_exc TF.hψ_orth) TF.hψ_norm_le TF.hψ_surv
  have hS₂_so4 : ∀ (R : SO4Group) (x y : Fin 4 → ℝ),
      WM.S₂ (so4Act R x) (so4Act R y) = WM.S₂ x y := by
    intro R x y
    exact continuum_so4_invariance_of_dim6_suppression
      (X := (Fin 4 → ℝ) × (Fin 4 → ℝ)) (act := fun g p ↦ (so4Act g p.1, so4Act g p.2))
      ha_zero (S_lat := fun m p ↦ WM.S₂_lat m p.1 p.2) (S_cont := fun p ↦ WM.S₂ p.1 p.2)
      (fun p ↦ WM.hS₂_lim p.1 p.2) (fun g p ↦ WM.hS₂_dim6 g p.1 p.2) R (x, y)
  have hS₄_so4 : ∀ (R : SO4Group) (x₁ x₂ x₃ x₄ : Fin 4 → ℝ),
      WM.S₄ (so4Act R x₁) (so4Act R x₂) (so4Act R x₃) (so4Act R x₄) = WM.S₄ x₁ x₂ x₃ x₄ := by
    intro R x₁ x₂ x₃ x₄
    exact continuum_so4_invariance_of_dim6_suppression
      (X := (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ))
      (act := fun g p ↦ (so4Act g p.1, so4Act g p.2.1, so4Act g p.2.2.1, so4Act g p.2.2.2))
      ha_zero (S_lat := fun m p ↦ WM.S₄_lat m p.1 p.2.1 p.2.2.1 p.2.2.2)
      (S_cont := fun p ↦ WM.S₄ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun p ↦ WM.hS₄_lim p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun g p ↦ WM.hS₄_dim6 g p.1 p.2.1 p.2.2.1 p.2.2.2) R (x₁, x₂, x₃, x₄)
  have hng : ursell4Diag WM.S₂ WM.S₄ FP.x_ng ≠ 0 :=
    (continuum_nongaussian_of_uniform_ursell4_floor FP.hc₄_pos (WM.hS₂_lim FP.x_ng FP.x_ng)
      (WM.hS₄_lim FP.x_ng FP.x_ng FP.x_ng FP.x_ng) FP.hfloor).2
  let 𝒯 : ClayStandardYangMills4D c₁ ℓ :=
    { H := SP.H
      Ω := SP.Ω
      hΩ_norm := SP.hΩ_norm
      P := SP.P
      hP_zero := SP.hP_zero
      hP_add := SP.hP_add
      hP_symm := SP.hP_symm
      hP_vac := SP.hP_vac
      hP_contr := SP.hP_contr
      Δ := Real.log (20 / 17) / ℓ
      hΔ_pos := hΔ_pos
      hΔ_eq := rfl
      hgap_norm := hgap_norm
      hgap_quad := hgap_quad
      hvac_unique := hvac_unique
      hvac_ergodic := hvac_ergodic
      ψ_exc := TF.ψ_exc
      t₀ := TF.t₀
      B_exc := TF.B_exc
      ε_exc := TF.ε_exc
      ht₀_pos := TF.ht₀_pos
      hε_pos := TF.hε_pos
      hψ_orth := TF.hψ_orth
      hψ_ne := hψ_ne
      hψ_norm_le := TF.hψ_norm_le
      hψ_surv := TF.hψ_surv
      hΔ_upper := hΔ_upper
      S₂ := WM.S₂
      S₄ := WM.S₄
      hS₂_so4 := hS₂_so4
      hS₄_so4 := hS₄_so4
      x_ng := FP.x_ng
      hnon_gauss := hng }
  exact ⟨ℓ, 𝒯, ch, hℓ, hΔ_pos, rfl, htuned⟩

end Item1AndItem2ToClayStandard

end

end Aperanton.FinishLineUnificationAndReduction4D
