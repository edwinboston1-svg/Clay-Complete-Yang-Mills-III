/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.HardPartsProved4D
import Aperanton.FinalCurrentStateToClayStandard4D
import Aperanton.ColdOrbitOfTheWilsonComparison4D

/-!
# From one hypothesis on cold boxes and one on the correlators to a limit structure with a gap

Namespace `Aperanton.TwoWallsToClayStandard4D`. `A` is any function of a coupling and a side and
`c₁ > 0`. `twoLoopStep c₁ y = y + c₁ log 2 + (51 / 121) c₁² log 2 / y` (written `T y`),
`twoLoopOrbit c₁ x j` is the `j`-th iterate of `T` from `x`, and
`twoLoopSpacing c₁ y = (y / c₁) ^ (51 / 121) * exp (-y / c₁)`. The module imports roots 1340
(`HardPartsProved4D`), 1364 (`FinalCurrentStateToClayStandard4D`) and 1367
(`ColdOrbitOfTheWilsonComparison4D`) and uses their statements by name.

## The objects
* `ColdAlong A β N`: `A (β m) (N m) ≤ 1 / 80` at every `m`. `ColdScale A β N`: cold along, with
  `β m → ∞`, `N m ≥ 1` and `N m → ∞`. `TunedWithin c₁ β N ℓ ε`: `ℓ > 0`, `ε > 0` and
  `|N m * twoLoopSpacing c₁ (β m) / ℓ - 1| ≤ ε` at every `m`.
* `SummableTwoLoopColdChain A c₁`: a base side `M ≥ 1`, couplings `y m ≥ c₁` with `y m → ∞`,
  `A (y m) (2 ^ m * M) ≤ 1 / 80`, and `|y (m + 1) - T (y m)| ≤ err m` with `err` nonnegative and
  summable.
* `Section5PolymerTransferStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP`: `A ≥ 0`, and every cold box
  `(y, N)` with `y ≥ β_uv₀` and `N ≥ 1` has a coupling `y'` with `|y' - T y| ≤ C_β / y²` and
  `A y' (2 N) ≤ 68 (A y N)² + C_bd (2 C₂ / y ^ (3 / 2))`.
* `PowerTolerantOrbitStep4D A c₁ x θ P M₀ ρ K`: `A ≥ 0`, a cold box `(x, M₀)`, the doubling
  `A y (2 N) ≤ 68 (A y N)²` on cold boxes, `0 < ρ j ≤ 1`, `K j ≥ 1`, every product of the `ρ j`
  at least `θ > 0`, every product of the `K j` at most `P`, and on every base side `2 ^ r * M₀`,
  at every rung `j` of the orbit of `x`, a cold reading gives at the next rung a reading at most
  `K j` times the `ρ j`-th power of it.
* `Wall1WeakCouplingColdRoute4D A c₁`: one of five hypotheses. (1) A
  `PowerTolerantOrbitStep4D`. (2) Cold boxes at couplings beyond every bound and a
  `Section5PolymerTransferStep4D`. (3) A cold box `(x₀, M₀)`, the doubling
  `A y (2 N) ≤ 40 (A y N)²` on cold boxes, increments
  `|A (T^(j+1) x₀) (2^(j+1) M₀) - A (T^j x₀) (2^(j+1) M₀)| ≤ 1 / 160` at the rungs `j < k`, a
  `Section5PolymerTransferStep4D`, and `T^k x₀` at least the threshold
  `max (max (max β_uv₀ c₁) (max 1 (c₁ log 2 / 2))) (max (√(2 C_β / (c₁ log 2)) + 1)
  (max (2 C₂ / κ_KP + 1) (3200 C_bd C₂ / 3 + 1)))`. (4) An orbit that is cold on a base side
  `M ≥ 1` from a seed `x > 0`. (5) A `SummableTwoLoopColdChain`.
* `SO4Group`: the real `4 × 4` matrices `R` with `Rᵀ R = 1` and `det R = 1`; `so4Act R x = R x`;
  `ursell4Diag S₂ S₄ x = S₄ x x x x - 3 (S₂ x x)²`; `rgLimit f = f 0 + ∑' m, (f (m + 1) - f m)`.
* `Wall2WeakCouplingCorrelatorControl4D A c₁`: for every cold chain `ch` and every `ℓ > 0`, with
  `a m = ℓ / (2 ^ m * ch.M)`: a real Hilbert space `H`, a unit vector `Ω`, maps `P t` with
  `P 0 = 1`, `P (s + t) = P s ∘ P t`, `P t` symmetric, `P t Ω = Ω` and bounded orbits; numbers
  `C_lat ψ m k` for `ψ ⟂ Ω`, nonnegative at `k = 0`, with `C_lat ψ m 0 → ‖ψ‖²`,
  `C_lat ψ m ⌊t / a m⌋ → ⟨ψ, P t ψ⟩` and
  `C_lat ψ m k ≤ exp (-(log (20 / 17) / (2 ^ m * ch.M)) k) * C_lat ψ m 0`; a vector `ψ_exc ⟂ Ω`
  and numbers `t₀ > 0`, `B_exc`, `ε_exc > 0` with `C_lat ψ_exc m 0 ≤ B_exc` and
  `ε_exc ≤ C_lat ψ_exc m ⌊t₀ / a m⌋` for all large `m`; functions `S₂_lat m`, `S₄_lat m` of two
  and of four points of `Fin 4 → ℝ` whose increments in `m` are at most a constant times `a m`,
  whose change under `SO4Group` is at most a constant times `(a m)²`, and with
  `c_pert g_eff⁴ - C_rem a m ≤ |ursell4Diag (S₂_lat m) (S₄_lat m) x_ng|` for all large `m`, where
  `c_pert, g_eff > 0`. The binder of `CompleteSpace H` in the field `build` is a `Σ'`.
* `ClayStandardYangMills4D c₁ ℓ`: a real Hilbert space `H`, a unit vector `Ω`, symmetric
  contractions `P t` with `P 0 = 1`, `P (s + t) = P s ∘ P t` and `P t Ω = Ω`; the number
  `Δ = log (20 / 17) / ℓ > 0` with `‖P t ψ‖ ≤ exp (-Δ t) ‖ψ‖` and
  `⟨ψ, P t ψ⟩ ≤ exp (-Δ t) ‖ψ‖²` for `ψ ⟂ Ω`; the vectors fixed by every `P t`, `t > 0`, are the
  multiples of `Ω`, and `P t ψ → ⟨Ω, ψ⟩ Ω` as `t → ∞`; a vector `ψ_exc ≠ 0`, `ψ_exc ⟂ Ω`, with
  `‖ψ_exc‖² ≤ B_exc`, `ε_exc ≤ ⟨ψ_exc, P t₀ ψ_exc⟩` and `Δ ≤ log (B_exc / ε_exc) / t₀`; functions
  `S₂`, `S₄` unchanged under `SO4Group`, and a point `x_ng` with `ursell4Diag S₂ S₄ x_ng ≠ 0`.

## What it proves
* `coldOrbit_of_power_tolerant_step` (`W1a`): a `PowerTolerantOrbitStep4D` gives `r` with
  `A (T^j x) (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80` at every `j`. `coldChain_of_coldOrbit`: a cold orbit
  on `M ≥ 1` from `x > 0` gives a `SummableTwoLoopColdChain`. `coldChain_of_section5_anchor`: a
  `Section5PolymerTransferStep4D` and one cold box `(y₀, M)`, `M ≥ 1`, with `y₀` at least the
  threshold above give a `SummableTwoLoopColdChain`.
* `coldChain_of_wall1` (`W1b`): each of the five hypotheses gives a
  `SummableTwoLoopColdChain A c₁`.
* `tendsto_length_of_explicit_schedule`: for a positive sequence `y` with
  `y (m₀ + k) = β₀ + k c₁ log 2 + (51 / 121) c₁ log (β₀ / c₁ + k log 2) + δ k`, `β₀ ≥ 2 c₁`,
  `δ k → 0`: `2 ^ j * twoLoopSpacing c₁ (y j) → 2 ^ m₀ * exp (-β₀ / c₁)`.
* `wall1_gives_coldChain_and_physical_length` (`W1c`): each of the five hypotheses gives a cold
  chain `ch` and a number `ℓ_* > 0` with `2 ^ m * ch.M * twoLoopSpacing c₁ (ch.y m) → ℓ_*`, and
  for every `ε > 0` a rung `m₁` from which the chain is `ColdAlong`, `ColdScale` and
  `TunedWithin c₁ · · ℓ_* ε`.
* `os_contraction_of_symm_bounded` (`W2a`): symmetric maps `P t`, `t ≥ 0`, with
  `P (s + t) = P s ∘ P t` and bounded orbits have `‖P t x‖ ≤ ‖x‖`.
* `tendsto_rgLimit_of_dyadic_step`: `|f (m + 1) - f m| ≤ C (ℓ / (2 ^ m * M))` gives
  `f m → rgLimit f`. `so4_invariance_of_rgLimit_dim6`: a change of at most `C (a m)²` under
  `SO4Group`, with `a m → 0`, leaves the limits unchanged.
* `excited_state_of_lattice_short_distance_floor` (`W2c`): from `c0 m → ‖ψ‖²`,
  `ct m → ⟨ψ, Pψ⟩`, `c0 m ≤ B_exc` and `ε_exc ≤ ct m` for all large `m`, `ε_exc > 0`, `t₀ > 0`
  and `⟨ψ, Pψ⟩ ≤ exp (-Δ t₀) ‖ψ‖²`: `‖ψ‖² ≤ B_exc`, `ε_exc ≤ ⟨ψ, Pψ⟩`, `ψ ≠ 0` and
  `Δ ≤ log (B_exc / ε_exc) / t₀`.
* `nongaussian_of_short_distance_ursell_expansion` (`W2d`): from
  `c_pert g_eff⁴ - C_rem a m ≤ |S₄_lat m - 3 (S₂_lat m)²|` for all large `m`, `a m → 0`,
  `S₂_lat m → S₂`, `S₄_lat m → S₄`, `c_pert, g_eff > 0`: `c_pert g_eff⁴ ≤ |S₄ - 3 S₂²|` and
  `S₄ - 3 S₂² ≠ 0`.
* `two_walls_imply_clay_standard_yang_mills_4D` (`W3`): FROM a `Wall1WeakCouplingColdRoute4D A c₁`
  and a `Wall2WeakCouplingCorrelatorControl4D A c₁`, with `c₁ > 0`: a number `ℓ_* > 0`, a
  `ClayStandardYangMills4D c₁ ℓ_*` whose `Δ` is `log (20 / 17) / ℓ_* > 0`, and a cold chain that
  for every `ε > 0` is, from some rung on, `ColdAlong`, `ColdScale` and
  `TunedWithin c₁ · · ℓ_* ε`. The space, the vector `Ω`, the maps `P t` and the lattice numbers
  are those of the second hypothesis at the chain and the length `ℓ_*` of the first; `S₂` and
  `S₄` are the `rgLimit`s of its lattice functions.
* `kill_switch_terminal_hot_refutes_wall1` (`W4a`): if `1 / 80 < A β N` for every `β ≥ β_c` and
  every `N ≥ 1`, no one of the five hypotheses holds.
* `kill_switch_gaussian_refutes_wall2` (`W4b`): lattice functions with
  `ursell4Diag (S₂_lat m) (S₄_lat m) x = 0` at every `m` have no floor
  `c_pert g_eff⁴ - C_rem a m` with `c_pert, g_eff > 0` and `a m → 0`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.multiGoal false

namespace Aperanton.TwoWallsToClayStandard4D

open Filter Set Topology Finset
open scoped BigOperators Matrix

noncomputable section

/-! ## Section 1 (`W1`). From a cold seed and a step to a cold chain, and its length -/

section Wall1WeakCouplingToColdChain

/-- The two-loop step `y + c₁ log 2 + (51 / 121) c₁² log 2 / y`. -/
def twoLoopStep (c₁ y : ℝ) : ℝ :=
  y + c₁ * Real.log 2 + (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y

/-- The `j`-th iterate of the two-loop step from `x`. -/
def twoLoopOrbit (c₁ x : ℝ) (j : ℕ) : ℝ := (twoLoopStep c₁)^[j] x

/-- The two-loop spacing `(y / c₁) ^ (51 / 121) * exp (-y / c₁)`. -/
def twoLoopSpacing (c₁ y : ℝ) : ℝ := (y / c₁) ^ (51 / 121 : ℝ) * Real.exp (-y / c₁)

/-- Every box `(β m, N m)` of the schedule reads at most `1 / 80`. -/
def ColdAlong (A : ℝ → ℕ → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, A (β m) (N m) ≤ 1 / 80

/-- Cold along the schedule, with couplings and sides that tend to infinity. -/
def ColdScale (A : ℝ → ℕ → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ) : Prop :=
  ColdAlong A β N ∧ Tendsto β atTop atTop ∧ (∀ m, 1 ≤ N m) ∧
    Tendsto (fun m : ℕ ↦ (N m : ℝ)) atTop atTop

/-- The side times the two-loop spacing stays within the relative tolerance `ε` of `ℓ`. -/
def TunedWithin (c₁ : ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ) (ℓ ε : ℝ) : Prop :=
  0 < ℓ ∧ 0 < ε ∧ ∀ m : ℕ, |((N m : ℝ) * twoLoopSpacing c₁ (β m)) / ℓ - 1| ≤ ε

/-- A cold chain with summable two-loop steps: a base side `M ≥ 1`, couplings `y m ≥ c₁` that
    tend to infinity, cold boxes of the sides `2 ^ m * M`, and steps within a summable error of
    the two-loop step. -/
structure SummableTwoLoopColdChain (A : ℝ → ℕ → ℝ) (c₁ : ℝ) where
  M : ℕ
  hM : 1 ≤ M
  y : ℕ → ℝ
  err : ℕ → ℝ
  herr_nn : ∀ m, 0 ≤ err m
  herr_sum : Summable err
  hy_ge : ∀ m, c₁ ≤ y m
  hcold : ∀ m, A (y m) (2 ^ m * M) ≤ 1 / 80
  hstep : ∀ m, |y (m + 1) - twoLoopStep c₁ (y m)| ≤ err m
  hy_top : Tendsto y atTop atTop

/-- The transfer step above `β_uv₀`: a cold box of the side `N` at `y ≥ β_uv₀` has a coupling
    `y'` within `C_β / y²` of the two-loop step at which the box of the side `2 N` reads at most
    `68 (A y N)² + C_bd (2 C₂ / y ^ (3 / 2))`. -/
structure Section5PolymerTransferStep4D (A : ℝ → ℕ → ℝ) (c₁ β_uv₀ C_β C₂ C_bd κ_KP : ℝ) :
    Prop where
  hβ₀ : 0 < β_uv₀
  hCβ : 0 ≤ C_β
  hC₂ : 0 ≤ C₂
  hCbd : 0 ≤ C_bd
  hκ : 0 < κ_KP
  hA_nn : ∀ y N, 0 ≤ A y N
  hstep : ∀ (N : ℕ) (y : ℝ), 1 ≤ N → β_uv₀ ≤ y → A y N ≤ 1 / 80 →
    ∃ y' : ℝ, |y' - twoLoopStep c₁ y| ≤ C_β / y ^ 2 ∧
      A y' (2 * N) ≤ 68 * (A y N) ^ 2 + C_bd * ((2 * C₂) / y ^ (3 / 2 : ℝ))

/-- The power step along one orbit: a cold seed `(x, M₀)`, the doubling `68`, and on every base
    side `2 ^ r * M₀` a step that loses at most the power `ρ j` and the factor `K j`, with the
    products of the `ρ j` at least `θ > 0` and the products of the `K j` at most `P`. -/
structure PowerTolerantOrbitStep4D (A : ℝ → ℕ → ℝ) (c₁ x θ P : ℝ) (M₀ : ℕ) (ρ K : ℕ → ℝ) :
    Prop where
  hx : 0 < x
  hM₀ : 1 ≤ M₀
  hcold₀ : A x M₀ ≤ 1 / 80
  hA_nn : ∀ y N, 0 ≤ A y N
  hA_doub68 : ∀ y N, A y N ≤ 1 / 80 → A y (2 * N) ≤ 68 * (A y N) ^ 2
  hθ : 0 < θ
  hρ_bounds : ∀ j, 0 < ρ j ∧ ρ j ≤ 1
  hK_ge_one : ∀ j, 1 ≤ K j
  hprod_ρ : ∀ n, θ ≤ ∏ j ∈ Finset.range n, ρ j
  hprod_K : ∀ n, (∏ j ∈ Finset.range n, K j) ≤ P
  hstep : ∀ (r j : ℕ), A (twoLoopOrbit c₁ x j) (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80 →
    A (twoLoopOrbit c₁ x (j + 1)) (2 ^ (j + 1) * (2 ^ r * M₀)) ≤
      K j * (A (twoLoopOrbit c₁ x j) (2 ^ j * (2 ^ r * M₀))) ^ (ρ j)

/-- Five hypotheses, each of which gives a cold chain: the power step along an orbit; cold boxes
    at unbounded couplings with the transfer step; a walk of finitely many rungs with the
    doubling `40` and increments at most `1 / 160`, ending above the threshold of the transfer
    step; a cold orbit; a cold chain. -/
inductive Wall1WeakCouplingColdRoute4D (A : ℝ → ℕ → ℝ) (c₁ : ℝ) : Prop where
  | from_power_tolerant_step (x θ P : ℝ) (M₀ : ℕ) (ρ K : ℕ → ℝ)
      (h : PowerTolerantOrbitStep4D A c₁ x θ P M₀ ρ K)
  | from_section5_polymer_transfer (β_uv₀ C_β C₂ C_bd κ_KP : ℝ)
      (hunb : ∀ B : ℝ, ∃ y : ℝ, B ≤ y ∧ ∃ M : ℕ, 1 ≤ M ∧ A y M ≤ 1 / 80)
      (hsec5 : Section5PolymerTransferStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP)
  | from_window_handoff_and_section5 (β_uv₀ C_β C₂ C_bd κ_KP x₀ : ℝ) (M₀ k_cross : ℕ)
      (hx₀ : 0 < x₀) (hM₀ : 1 ≤ M₀) (hcold₀ : A x₀ M₀ ≤ 1 / 80)
      (hA_doub40 : ∀ y N, A y N ≤ 1 / 80 → A y (2 * N) ≤ 40 * (A y N) ^ 2)
      (hwin : ∀ j < k_cross,
        |A (twoLoopOrbit c₁ x₀ (j + 1)) (2 ^ (j + 1) * M₀) -
          A (twoLoopOrbit c₁ x₀ j) (2 ^ (j + 1) * M₀)| ≤ 1 / 160)
      (hsec5 : Section5PolymerTransferStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP)
      (hcross : max (max (max β_uv₀ c₁) (max 1 (c₁ * Real.log 2 / 2)))
          (max (Real.sqrt (2 * C_β / (c₁ * Real.log 2)) + 1)
            (max (2 * C₂ / κ_KP + 1) (3200 * C_bd * C₂ / 3 + 1))) ≤
        twoLoopOrbit c₁ x₀ k_cross)
  | from_cold_orbit (M : ℕ) (x : ℝ) (hM : 1 ≤ M) (hx : 0 < x)
      (horb : ∀ j : ℕ, A (twoLoopOrbit c₁ x j) (2 ^ j * M) ≤ 1 / 80)
  | from_summable_cold_chain (h : Nonempty (SummableTwoLoopColdChain A c₁))

lemma twoLoopOrbit_succ_w1 (c₁ x : ℝ) (j : ℕ) :
    twoLoopOrbit c₁ x (j + 1) = twoLoopStep c₁ (twoLoopOrbit c₁ x j) :=
  Function.iterate_succ_apply' (twoLoopStep c₁) j x

lemma twoLoopOrbit_pos_w1 {c₁ x : ℝ} (hc₁ : 0 < c₁) (hx : 0 < x) (j : ℕ) :
    0 < twoLoopOrbit c₁ x j := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [twoLoopOrbit_succ_w1]
    unfold twoLoopStep
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity

lemma twoLoopOrbit_ge_linear_w1 {c₁ x : ℝ} (hc₁ : 0 < c₁) (hx : 0 < x) (j : ℕ) :
    x + (j : ℝ) * (c₁ * Real.log 2) ≤ twoLoopOrbit c₁ x j := by
  induction j with
  | zero => simp [twoLoopOrbit]
  | succ j ih =>
    rw [twoLoopOrbit_succ_w1]
    unfold twoLoopStep
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hpos : 0 < twoLoopOrbit c₁ x j := twoLoopOrbit_pos_w1 hc₁ hx j
    have hb : 0 < (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / twoLoopOrbit c₁ x j := by positivity
    push_cast
    linarith

/-- **`W1a` (`coldOrbit_of_power_tolerant_step`).** The power step along an orbit gives an orbit
    that is cold on some base side `2 ^ r * M₀`. -/
theorem coldOrbit_of_power_tolerant_step {A : ℝ → ℕ → ℝ} {c₁ x θ P : ℝ} {M₀ : ℕ}
    {ρ K : ℕ → ℝ} (hpt : PowerTolerantOrbitStep4D A c₁ x θ P M₀ ρ K) :
    ∃ r : ℕ, ∀ j : ℕ, A (twoLoopOrbit c₁ x j) (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80 := by
  have hdoub_r : ∀ r : ℕ, A x (2 ^ r * M₀) ≤ (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r) := by
    intro r
    induction r with
    | zero =>
      have h : A x (2 ^ 0 * M₀) = A x M₀ := by rw [pow_zero, one_mul]
      have h2 : (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ 0) = 1 / 80 := by norm_num
      rw [h, h2]
      exact hpt.hcold₀
    | succ r ih =>
      have hle1 : (17 / 20 : ℝ) ^ (2 ^ r) ≤ 17 / 20 := by
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 two_pos
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 17 / 20)
          (by norm_num : (17 / 20 : ℝ) ≤ 1) h1
      have hcold_r : A x (2 ^ r * M₀) ≤ 1 / 80 := by linarith
      have hd := hpt.hA_doub68 x (2 ^ r * M₀) hcold_r
      have hpow : 2 ^ (r + 1) * M₀ = 2 * (2 ^ r * M₀) := by ring
      rw [hpow]
      have hsq := pow_le_pow_left₀ (hpt.hA_nn x (2 ^ r * M₀)) ih 2
      calc A x (2 * (2 ^ r * M₀)) ≤ 68 * (A x (2 ^ r * M₀)) ^ 2 := hd
        _ ≤ 68 * ((1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ (r + 1)) := by
            rw [mul_pow, ← pow_mul, pow_succ]; ring
  have hP1 : 1 ≤ P := by simpa using hpt.hprod_K 0
  have hPpos : 0 < P := lt_of_lt_of_le one_pos hP1
  have hbase_pos : 0 < 1 / (80 * P) := by positivity
  have hε_pos : 0 < (1 / (80 * P)) ^ (1 / θ) := Real.rpow_pos_of_pos hbase_pos _
  have hεθ : ((1 / (80 * P)) ^ (1 / θ)) ^ θ = 1 / (80 * P) := by
    rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hpt.hθ.ne', Real.rpow_one]
  have hlim : Tendsto (fun r : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ r)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 17 / 20)
      (by norm_num : (17 / 20 : ℝ) < 1)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))
  obtain ⟨r, hr⟩ := (hlim.eventually (gt_mem_nhds hε_pos)).exists
  have hr' : (17 / 20 : ℝ) ^ (2 ^ r) < (1 / (80 * P)) ^ (1 / θ) := hr
  refine ⟨r, ?_⟩
  have ht_nn : (0 : ℝ) ≤ (17 / 20 : ℝ) ^ (2 ^ r) := by positivity
  have ht_le : (17 / 20 : ℝ) ^ (2 ^ r) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hd := hdoub_r r
  have ha0 : A (twoLoopOrbit c₁ x 0) (2 ^ 0 * (2 ^ r * M₀)) = A x (2 ^ r * M₀) := by
    simp [twoLoopOrbit]
  have ha0_le : A (twoLoopOrbit c₁ x 0) (2 ^ 0 * (2 ^ r * M₀)) ≤ (1 / (80 * P)) ^ (1 / θ) := by
    rw [ha0]; linarith
  have ha0_one : A (twoLoopOrbit c₁ x 0) (2 ^ 0 * (2 ^ r * M₀)) ≤ 1 := by
    rw [ha0]; linarith
  have ha0_nn : 0 ≤ A (twoLoopOrbit c₁ x 0) (2 ^ 0 * (2 ^ r * M₀)) := hpt.hA_nn _ _
  have hstart : P * (A (twoLoopOrbit c₁ x 0) (2 ^ 0 * (2 ^ r * M₀))) ^ θ ≤ 1 / 80 := by
    have h1 : (A (twoLoopOrbit c₁ x 0) (2 ^ 0 * (2 ^ r * M₀))) ^ θ ≤
        ((1 / (80 * P)) ^ (1 / θ)) ^ θ := Real.rpow_le_rpow ha0_nn ha0_le hpt.hθ.le
    rw [hεθ] at h1
    have hP0 : P ≠ 0 := hPpos.ne'
    calc P * (A (twoLoopOrbit c₁ x 0) (2 ^ 0 * (2 ^ r * M₀))) ^ θ ≤ P * (1 / (80 * P)) :=
          mul_le_mul_of_nonneg_left h1 hPpos.le
      _ = 1 / 80 := by field_simp
  exact Aperanton.ColdOrbitOfTheWilsonComparison4D.seq_le_of_powerTolerantStep
    (a := fun j ↦ A (twoLoopOrbit c₁ x j) (2 ^ j * (2 ^ r * M₀))) hpt.hθ
    (fun j ↦ hpt.hA_nn _ _) ha0_one (fun j ↦ (hpt.hρ_bounds j).1)
    (fun j ↦ (hpt.hρ_bounds j).2) hpt.hK_ge_one hpt.hprod_ρ hpt.hprod_K hstart (hpt.hstep r)

/-- A cold orbit gives a cold chain: the orbit from a rung at which it is at least `c₁`, with
    every error zero. -/
theorem coldChain_of_coldOrbit {A : ℝ → ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁) {M : ℕ} {x : ℝ}
    (hM : 1 ≤ M) (hx : 0 < x)
    (horb : ∀ j : ℕ, A (twoLoopOrbit c₁ x j) (2 ^ j * M) ≤ 1 / 80) :
    Nonempty (SummableTwoLoopColdChain A c₁) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ha : 0 < c₁ * Real.log 2 := mul_pos hc₁ hlog2
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (c₁ / (c₁ * Real.log 2))
  have hj₀' : c₁ < (j₀ : ℝ) * (c₁ * Real.log 2) := (div_lt_iff₀ ha).mp hj₀
  have hlin : ∀ m : ℕ, x + (m : ℝ) * (c₁ * Real.log 2) + (j₀ : ℝ) * (c₁ * Real.log 2) ≤
      twoLoopOrbit c₁ x (j₀ + m) := by
    intro m
    have h1 := twoLoopOrbit_ge_linear_w1 hc₁ hx (j₀ + m)
    push_cast at h1
    linarith
  have hM' : 1 ≤ 2 ^ j₀ * M :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos j₀) (by omega)).ne'
  have hy_ge : ∀ m : ℕ, c₁ ≤ twoLoopOrbit c₁ x (j₀ + m) := by
    intro m
    have h1 := hlin m
    have h2 : 0 ≤ (m : ℝ) * (c₁ * Real.log 2) := mul_nonneg (Nat.cast_nonneg m) ha.le
    linarith
  have hcold : ∀ m : ℕ, A (twoLoopOrbit c₁ x (j₀ + m)) (2 ^ m * (2 ^ j₀ * M)) ≤ 1 / 80 := by
    intro m
    have hpow : 2 ^ m * (2 ^ j₀ * M) = 2 ^ (j₀ + m) * M := by rw [pow_add]; ring
    rw [hpow]
    exact horb (j₀ + m)
  have hstep : ∀ m : ℕ, |twoLoopOrbit c₁ x (j₀ + (m + 1)) -
      twoLoopStep c₁ (twoLoopOrbit c₁ x (j₀ + m))| ≤ (0 : ℝ) := by
    intro m
    have h1 : twoLoopOrbit c₁ x (j₀ + (m + 1)) =
        twoLoopStep c₁ (twoLoopOrbit c₁ x (j₀ + m)) := twoLoopOrbit_succ_w1 c₁ x (j₀ + m)
    rw [h1, sub_self, abs_zero]
  have hy_top : Tendsto (fun m : ℕ ↦ twoLoopOrbit c₁ x (j₀ + m)) atTop atTop := by
    refine tendsto_atTop_mono (fun m ↦ ?_)
      (Filter.tendsto_atTop_add_const_left _ x
        (tendsto_natCast_atTop_atTop.atTop_mul_const ha))
    have h1 := hlin m
    have h2 : 0 ≤ (j₀ : ℝ) * (c₁ * Real.log 2) := mul_nonneg (Nat.cast_nonneg j₀) ha.le
    linarith
  exact ⟨⟨2 ^ j₀ * M, hM', fun m ↦ twoLoopOrbit c₁ x (j₀ + m), fun _ ↦ 0, fun _ ↦ le_rfl,
    summable_zero, hy_ge, hcold, hstep, hy_top⟩⟩

/-- A cold box above the threshold of the transfer step gives a cold chain: the couplings are
    chosen one rung at a time, each at least `a / 2` above the last, with `a = c₁ log 2`. -/
theorem coldChain_of_section5_anchor {A : ℝ → ℕ → ℝ} {c₁ β_uv₀ C_β C₂ C_bd κ_KP y₀ : ℝ}
    {M : ℕ} (hc₁ : 0 < c₁)
    (hsec5 : Section5PolymerTransferStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP)
    (hM1 : 1 ≤ M) (hcold₀ : A y₀ M ≤ 1 / 80)
    (hy₀_ge : max (max (max β_uv₀ c₁) (max 1 (c₁ * Real.log 2 / 2)))
        (max (Real.sqrt (2 * C_β / (c₁ * Real.log 2)) + 1)
          (max (2 * C₂ / κ_KP + 1) (3200 * C_bd * C₂ / 3 + 1))) ≤ y₀) :
    Nonempty (SummableTwoLoopColdChain A c₁) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ha : 0 < c₁ * Real.log 2 := mul_pos hc₁ hlog2
  have ha2 : 0 < c₁ * Real.log 2 / 2 := by linarith
  have hb : 0 < (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 := by positivity
  have hB_uv : β_uv₀ ≤ y₀ :=
    le_trans (((le_max_left β_uv₀ c₁).trans (le_max_left _ _)).trans (le_max_left _ _)) hy₀_ge
  have hB_c₁ : c₁ ≤ y₀ :=
    le_trans (((le_max_right β_uv₀ c₁).trans (le_max_left _ _)).trans (le_max_left _ _)) hy₀_ge
  have hB_one : 1 ≤ y₀ :=
    le_trans (((le_max_left 1 (c₁ * Real.log 2 / 2)).trans (le_max_right _ _)).trans
      (le_max_left _ _)) hy₀_ge
  have hB_a2 : c₁ * Real.log 2 / 2 ≤ y₀ :=
    le_trans (((le_max_right 1 (c₁ * Real.log 2 / 2)).trans (le_max_right _ _)).trans
      (le_max_left _ _)) hy₀_ge
  have hB_sq : Real.sqrt (2 * C_β / (c₁ * Real.log 2)) + 1 ≤ y₀ :=
    le_trans ((le_max_left _ _).trans (le_max_right _ _)) hy₀_ge
  have hB_bd : 3200 * C_bd * C₂ / 3 + 1 ≤ y₀ :=
    le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hy₀_ge
  -- above `y₀` the error of the step is at most `a / 2`
  have hrem_half : ∀ y : ℝ, y₀ ≤ y → C_β / y ^ 2 ≤ c₁ * Real.log 2 / 2 := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (hB_one.trans hy)
    have hs_lt : Real.sqrt (2 * C_β / (c₁ * Real.log 2)) < y := by linarith
    have hsq_lt : 2 * C_β / (c₁ * Real.log 2) < y ^ 2 := (Real.sqrt_lt' hy_pos).mp hs_lt
    have hmul : 2 * C_β < y ^ 2 * (c₁ * Real.log 2) := (div_lt_iff₀ ha).mp hsq_lt
    rw [div_le_div_iff₀ (sq_pos_of_pos hy_pos) (by norm_num : (0 : ℝ) < 2)]
    linarith
  -- above `y₀` the boundary term is at most `3 / 1600`
  have hbd_ok : ∀ y : ℝ, y₀ ≤ y → C_bd * ((2 * C₂) / y ^ (3 / 2 : ℝ)) ≤ 3 / 1600 := by
    intro y hy
    have hy1 : 1 ≤ y := hB_one.trans hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    have hrp : y ≤ y ^ (3 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
      rwa [Real.rpow_one] at h1
    have h1 : (2 * C₂) / y ^ (3 / 2 : ℝ) ≤ (2 * C₂) / y :=
      div_le_div_of_nonneg_left (by linarith [hsec5.hC₂]) hy_pos hrp
    have h2 : C_bd * ((2 * C₂) / y) ≤ 3 / 1600 := by
      rw [mul_div_assoc', div_le_iff₀ hy_pos]
      have h3 : 3200 * C_bd * C₂ / 3 ≤ y := by linarith
      linarith
    exact (mul_le_mul_of_nonneg_left h1 hsec5.hCbd).trans h2
  -- the couplings, one rung at a time
  obtain ⟨f, hf, hQ⟩ := Aperanton.FinalCurrentStateToClayStandard4D.exists_seq_of_step
    (P := fun m y ↦ y₀ + (m : ℝ) * (c₁ * Real.log 2 / 2) ≤ y ∧ A y (2 ^ m * M) ≤ 1 / 80)
    (Q := fun _ y y' ↦ |y' - twoLoopStep c₁ y| ≤ C_β / y ^ 2)
    ⟨y₀, by simp, by simpa using hcold₀⟩
    (by
      intro m y hP
      obtain ⟨hy_lo, hy_cold⟩ := hP
      have hm_nn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2 / 2) :=
        mul_nonneg (Nat.cast_nonneg m) ha2.le
      have hy0 : y₀ ≤ y := by linarith
      have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (hB_one.trans hy0)
      have hside : 1 ≤ 2 ^ m * M :=
        Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos m) (by omega)).ne'
      obtain ⟨y', hy'1, hy'2⟩ := hsec5.hstep (2 ^ m * M) y hside (hB_uv.trans hy0) hy_cold
      have hlo : twoLoopStep c₁ y - C_β / y ^ 2 ≤ y' := by linarith [(abs_le.mp hy'1).1]
      have hT : twoLoopStep c₁ y =
          y + c₁ * Real.log 2 + (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y := rfl
      have hbpos : 0 < (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y := div_pos hb hy_pos
      have hrem := hrem_half y hy0
      refine ⟨y', ⟨?_, ?_⟩, hy'1⟩
      · push_cast
        linarith
      · have hpow : 2 ^ (m + 1) * M = 2 * (2 ^ m * M) := by ring
        rw [hpow]
        have hsq : (A y (2 ^ m * M)) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (hsec5.hA_nn y (2 ^ m * M)) hy_cold 2
        have hbd := hbd_ok y hy0
        nlinarith [hy'2, hsq, hbd])
  have hfB : ∀ m : ℕ, y₀ ≤ f m := by
    intro m
    have h1 := (hf m).1
    have h2 : 0 ≤ (m : ℝ) * (c₁ * Real.log 2 / 2) := mul_nonneg (Nat.cast_nonneg m) ha2.le
    linarith
  have herr_sum : Summable (fun m : ℕ ↦ C_β / (f m) ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 2)
    have hp_sh : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hp
    refine Summable.of_nonneg_of_le (fun m ↦ div_nonneg hsec5.hCβ (sq_nonneg _))
      (fun m ↦ ?_) (hp_sh.mul_left (C_β / (c₁ * Real.log 2 / 2) ^ 2))
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlin_pos : (0 : ℝ) < (c₁ * Real.log 2 / 2) * ((m : ℝ) + 1) := mul_pos ha2 hm1_pos
    have hlin_le : (c₁ * Real.log 2 / 2) * ((m : ℝ) + 1) ≤ f m := by
      have h1 := (hf m).1
      linarith
    have hdiv := div_le_div_of_nonneg_left hsec5.hCβ (sq_pos_of_pos hlin_pos)
      (pow_le_pow_left₀ hlin_pos.le hlin_le 2)
    have heq : C_β / ((c₁ * Real.log 2 / 2) * ((m : ℝ) + 1)) ^ 2 =
        (C_β / (c₁ * Real.log 2 / 2) ^ 2) * (1 / ((m : ℝ) + 1) ^ 2) := by
      rw [mul_pow, div_mul_div_comm, mul_one]
    rwa [heq] at hdiv
  have hy_top : Tendsto f atTop atTop := by
    refine tendsto_atTop_mono (fun m ↦ (hf m).1)
      (Filter.tendsto_atTop_add_const_left _ y₀
        (tendsto_natCast_atTop_atTop.atTop_mul_const ha2))
  exact ⟨⟨M, hM1, f, fun m ↦ C_β / (f m) ^ 2,
    fun m ↦ div_nonneg hsec5.hCβ (sq_nonneg _), herr_sum,
    fun m ↦ hB_c₁.trans (hfB m), fun m ↦ (hf m).2, fun m ↦ hQ m, hy_top⟩⟩

/-- **`W1b` (`coldChain_of_wall1`).** Each of the five hypotheses of
    `Wall1WeakCouplingColdRoute4D` gives a cold chain with summable two-loop steps. -/
theorem coldChain_of_wall1 {A : ℝ → ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hW1 : Wall1WeakCouplingColdRoute4D A c₁) :
    Nonempty (SummableTwoLoopColdChain A c₁) := by
  rcases hW1 with ⟨x, θ, P, M₀, ρ, K, hpt⟩ | ⟨β_uv₀, C_β, C₂, C_bd, κ_KP, hunb, hsec5⟩ |
    ⟨β_uv₀, C_β, C₂, C_bd, κ_KP, x₀, M₀, k_cross, hx₀, hM₀, hcold₀, hdoub40, hwin, hsec5,
      hcross⟩ | ⟨M, x, hM, hx, horb⟩ | ⟨hch⟩
  · -- the power step along an orbit
    obtain ⟨r, hr⟩ := coldOrbit_of_power_tolerant_step hpt
    have hMr : 1 ≤ 2 ^ r * M₀ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos r)
        (lt_of_lt_of_le Nat.zero_lt_one hpt.hM₀)).ne'
    exact coldChain_of_coldOrbit hc₁ hMr hpt.hx hr
  · -- cold boxes at unbounded couplings and the transfer step
    obtain ⟨y₀, hy₀, M, hM1, hcold₀⟩ := hunb
      (max (max (max β_uv₀ c₁) (max 1 (c₁ * Real.log 2 / 2)))
        (max (Real.sqrt (2 * C_β / (c₁ * Real.log 2)) + 1)
          (max (2 * C₂ / κ_KP + 1) (3200 * C_bd * C₂ / 3 + 1))))
    exact coldChain_of_section5_anchor hc₁ hsec5 hM1 hcold₀ hy₀
  · -- a finite walk, then the transfer step
    have hwalk : ∀ j : ℕ, j ≤ k_cross →
        A (twoLoopOrbit c₁ x₀ j) (2 ^ j * M₀) ≤ 1 / 80 := by
      intro j
      induction j with
      | zero =>
        intro _
        have h : A (twoLoopOrbit c₁ x₀ 0) (2 ^ 0 * M₀) = A x₀ M₀ := by simp [twoLoopOrbit]
        rw [h]
        exact hcold₀
      | succ j ih =>
        intro hj
        have hprev := ih (Nat.le_of_succ_le hj)
        have hdoub := hdoub40 (twoLoopOrbit c₁ x₀ j) (2 ^ j * M₀) hprev
        have hsq : (A (twoLoopOrbit c₁ x₀ j) (2 ^ j * M₀)) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (hsec5.hA_nn _ _) hprev 2
        have hpow : 2 ^ (j + 1) * M₀ = 2 * (2 ^ j * M₀) := by ring
        have hhalf : A (twoLoopOrbit c₁ x₀ j) (2 ^ (j + 1) * M₀) ≤ 1 / 160 := by
          rw [hpow]
          nlinarith [hdoub, hsq]
        have hinc := (abs_le.mp (hwin j (Nat.lt_of_succ_le hj))).2
        linarith
    have hMk : 1 ≤ 2 ^ k_cross * M₀ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos k_cross)
        (lt_of_lt_of_le Nat.zero_lt_one hM₀)).ne'
    exact coldChain_of_section5_anchor hc₁ hsec5 hMk (hwalk k_cross le_rfl) hcross
  · -- a cold orbit
    exact coldChain_of_coldOrbit hc₁ hM hx horb
  · -- a cold chain
    exact hch

/-- For a sequence with the explicit two-loop form from the rung `m₀` on, `2 ^ j` times the
    two-loop spacing of its `j`-th member tends to `2 ^ m₀ * exp (-β₀ / c₁)`. -/
theorem tendsto_length_of_explicit_schedule {c₁ : ℝ} (hc₁ : 0 < c₁) {y : ℕ → ℝ}
    (hy_pos : ∀ j, 0 < y j) {m₀ : ℕ} {β₀ : ℝ} {δ : ℕ → ℝ} (hβ₀ : 2 * c₁ ≤ β₀)
    (hδ_zero : Tendsto δ atTop (nhds 0))
    (hsched : ∀ k : ℕ, y (m₀ + k) = β₀ + (k : ℝ) * (c₁ * Real.log 2) +
      (51 / 121 : ℝ) * c₁ * Real.log (β₀ / c₁ + (k : ℝ) * Real.log 2) + δ k) :
    Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ j * twoLoopSpacing c₁ (y j)) atTop
      (nhds ((2 : ℝ) ^ m₀ * Real.exp (-β₀ / c₁))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set ℓ_star : ℝ := (2 : ℝ) ^ m₀ * Real.exp (-β₀ / c₁)
  rw [← tendsto_add_atTop_iff_nat m₀]
  let s : ℕ → ℝ := fun k ↦ β₀ / c₁ + (k : ℝ) * Real.log 2
  have hs_pos : ∀ k : ℕ, 0 < s k
  intro k
  dsimp [s]
  have : 0 < β₀ / c₁ := div_pos (by linarith) hc₁
  have : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg k) hlog2.le
  linarith
  have hs_top : Tendsto s atTop atTop := Filter.tendsto_atTop_add_const_left _ (β₀ / c₁) (tendsto_natCast_atTop_atTop.atTop_mul_const hlog2)
  have hrewrite : ∀ k : ℕ, (2 : ℝ) ^ (m₀ + k) * twoLoopSpacing c₁ (y (m₀ + k)) = ℓ_star * ((y (m₀ + k) / c₁) / s k) ^ (51 / 121 : ℝ) * Real.exp (-δ k / c₁)
  intro k
  unfold twoLoopSpacing
  have hyk_pos : 0 < y (m₀ + k) / c₁ := div_pos (hy_pos (m₀ + k)) hc₁
  have hexp_split : Real.exp (-(y (m₀ + k)) / c₁) = Real.exp (-β₀ / c₁) * ((2 : ℝ) ^ k)⁻¹ * (s k) ^ (-(51 / 121 : ℝ)) * Real.exp (-δ k / c₁)
  rw [hsched k]
  have harg : -(β₀ + (k : ℝ) * (c₁ * Real.log 2) + (51 / 121 : ℝ) * c₁ * Real.log (s k) + δ k) / c₁ = (-β₀ / c₁) + (-((k : ℝ) * Real.log 2)) + (-(51 / 121 : ℝ) * Real.log (s k)) + (-δ k / c₁)
  field_simp [hc₁.ne']
  ring
  rw [harg, Real.exp_add, Real.exp_add, Real.exp_add]
  have h2k : Real.exp (-((k : ℝ) * Real.log 2)) = ((2 : ℝ) ^ k)⁻¹
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hsr : Real.exp (-(51 / 121 : ℝ) * Real.log (s k)) = (s k) ^ (-(51 / 121 : ℝ))
  rw [Real.rpow_def_of_pos (hs_pos k), mul_comm]
  rw [h2k, hsr]
  rw [hexp_split, pow_add, Real.div_rpow hyk_pos.le (hs_pos k).le, Real.rpow_neg (hs_pos k).le, div_eq_mul_inv]
  have h2k_ne : (2 : ℝ) ^ k ≠ 0
  positivity
  dsimp [ℓ_star]
  field_simp [h2k_ne]
  have hw : ∀ k : ℕ, y (m₀ + k) / c₁ = s k + (51 / 121 : ℝ) * Real.log (s k) + δ k / c₁
  intro k
  rw [hsched k]
  have hgen : ∀ X d : ℝ, (β₀ + (k : ℝ) * (c₁ * Real.log 2) + (51 / 121 : ℝ) * c₁ * X + d) / c₁ = (β₀ / c₁ + (k : ℝ) * Real.log 2) + (51 / 121 : ℝ) * X + d / c₁
  intro X d
  field_simp [hc₁.ne']
  exact hgen (Real.log (s k)) (δ k)
  have hrat_eq : ∀ k : ℕ, (y (m₀ + k) / c₁) / s k = 1 + (51 / 121 : ℝ) * (Real.log (s k) / s k) + (δ k / c₁) / s k
  intro k
  rw [hw k]
  have hgen : ∀ S X e : ℝ, S ≠ 0 → (S + (51 / 121 : ℝ) * X + e) / S = 1 + (51 / 121 : ℝ) * (X / S) + e / S
  intro S X e hS
  rw [add_div, add_div, div_self hS, mul_div_assoc]
  exact hgen (s k) (Real.log (s k)) (δ k / c₁) (hs_pos k).ne'
  have hlog_div : Tendsto (fun k : ℕ ↦ Real.log (s k) / s k) atTop (nhds 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hs_top
  have hδ_c : Tendsto (fun k : ℕ ↦ δ k / c₁) atTop (nhds (0 / c₁)) := hδ_zero.div_const c₁
  rw [zero_div] at hδ_c
  have hδ_div : Tendsto (fun k : ℕ ↦ (δ k / c₁) / s k) atTop (nhds 0) := hδ_c.div_atTop hs_top
  have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hsum : Tendsto (fun k : ℕ ↦ 1 + (51 / 121 : ℝ) * (Real.log (s k) / s k) + (δ k / c₁) / s k) atTop (nhds (1 + (51 / 121 : ℝ) * 0 + 0)) := (hc1.add (hlog_div.const_mul (51 / 121 : ℝ))).add hδ_div
  rw [mul_zero, add_zero, add_zero] at hsum
  have hrat_lim : Tendsto (fun k : ℕ ↦ (y (m₀ + k) / c₁) / s k) atTop (nhds 1)
  refine hsum.congr fun k ↦ ?_
  exact (hrat_eq k).symm
  have hrpow_lim : Tendsto (fun k : ℕ ↦ ((y (m₀ + k) / c₁) / s k) ^ (51 / 121 : ℝ)) atTop (nhds ((1 : ℝ) ^ (51 / 121 : ℝ))) := (Real.continuousAt_rpow_const 1 (51 / 121 : ℝ) (Or.inl one_ne_zero)).tendsto.comp hrat_lim
  rw [Real.one_rpow] at hrpow_lim
  have hneg : Tendsto (fun k : ℕ ↦ -δ k / c₁) atTop (nhds (-0 / c₁)) := hδ_zero.neg.div_const c₁
  rw [neg_zero, zero_div] at hneg
  have hexp_lim : Tendsto (fun k : ℕ ↦ Real.exp (-δ k / c₁)) atTop (nhds (Real.exp 0)) := (Real.continuous_exp.tendsto 0).comp hneg
  rw [Real.exp_zero] at hexp_lim
  have hconst : Tendsto (fun _ : ℕ ↦ ℓ_star) atTop (nhds ℓ_star) := tendsto_const_nhds
  have hprod : Tendsto (fun k : ℕ ↦ ℓ_star * ((y (m₀ + k) / c₁) / s k) ^ (51 / 121 : ℝ) * Real.exp (-δ k / c₁)) atTop (nhds (ℓ_star * 1 * 1)) := (hconst.mul hrpow_lim).mul hexp_lim
  rw [mul_one, mul_one] at hprod
  refine hprod.congr fun k ↦ ?_
  rw [Nat.add_comm k m₀]
  exact (hrewrite k).symm

/-- **`W1c` (`wall1_gives_coldChain_and_physical_length`).** Each of the five hypotheses gives a
    cold chain whose sides times the two-loop spacing of its couplings tend to a positive
    length `ℓ_*`; and for every `ε > 0` a tail of the chain is cold, has couplings and sides
    that tend to infinity, and is tuned within `ε` of `ℓ_*`. -/
theorem wall1_gives_coldChain_and_physical_length {A : ℝ → ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hW1 : Wall1WeakCouplingColdRoute4D A c₁) :
    ∃ (ch : SummableTwoLoopColdChain A c₁) (ℓ_star : ℝ), 0 < ℓ_star ∧
      Tendsto (fun m : ℕ ↦ ((2 ^ m * ch.M : ℕ) : ℝ) * twoLoopSpacing c₁ (ch.y m)) atTop
        (nhds ℓ_star) ∧
      ∀ ε : ℝ, 0 < ε → ∃ m₁ : ℕ,
        let βs : ℕ → ℝ := fun k ↦ ch.y (m₁ + k)
        let Ns : ℕ → ℕ := fun k ↦ 2 ^ (m₁ + k) * ch.M
        ColdAlong A βs Ns ∧ ColdScale A βs Ns ∧ TunedWithin c₁ βs Ns ℓ_star ε := by
  obtain ⟨ch⟩ := coldChain_of_wall1 hc₁ hW1
  have hM_pos : (0 : ℝ) < (ch.M : ℝ) := Nat.cast_pos.mpr ch.hM
  have hy_pos : ∀ j, 0 < ch.y j := fun j ↦ lt_of_lt_of_le hc₁ (ch.hy_ge j)
  obtain ⟨m₀, β₀, δ, hβ₀, _, hδ_zero, hsched⟩ :=
    Aperanton.HardPartsProved4D.twoLoop_summable_to_explicit_schedule hc₁ ch.herr_nn
      ch.herr_sum ch.hy_ge ch.hstep
  have hlen0 := tendsto_length_of_explicit_schedule hc₁ hy_pos hβ₀ hδ_zero hsched
  have hL0_pos : 0 < (2 : ℝ) ^ m₀ * Real.exp (-β₀ / c₁) := by positivity
  have hℓ_pos : 0 < (ch.M : ℝ) * ((2 : ℝ) ^ m₀ * Real.exp (-β₀ / c₁)) := mul_pos hM_pos hL0_pos
  have hlen_all : Tendsto (fun m : ℕ ↦ ((2 ^ m * ch.M : ℕ) : ℝ) * twoLoopSpacing c₁ (ch.y m))
      atTop (nhds ((ch.M : ℝ) * ((2 : ℝ) ^ m₀ * Real.exp (-β₀ / c₁)))) := by
    refine (hlen0.const_mul (ch.M : ℝ)).congr fun m ↦ ?_
    push_cast
    ring
  refine ⟨ch, (ch.M : ℝ) * ((2 : ℝ) ^ m₀ * Real.exp (-β₀ / c₁)), hℓ_pos, hlen_all,
    fun ε hε ↦ ?_⟩
  have hrel : Tendsto (fun m : ℕ ↦ |(((2 ^ m * ch.M : ℕ) : ℝ) * twoLoopSpacing c₁ (ch.y m)) /
      ((ch.M : ℝ) * ((2 : ℝ) ^ m₀ * Real.exp (-β₀ / c₁))) - 1|) atTop (nhds 0) := by
    have h1 := ((hlen_all.div_const
      ((ch.M : ℝ) * ((2 : ℝ) ^ m₀ * Real.exp (-β₀ / c₁)))).sub
      (tendsto_const_nhds (x := (1 : ℝ)))).abs
    rw [div_self hℓ_pos.ne', sub_self, abs_zero] at h1
    exact h1
  obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp (hrel.eventually (gt_mem_nhds hε))
  have hshift : Tendsto (fun k : ℕ ↦ m₂ + k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_left k m₂) tendsto_id
  refine ⟨m₂, ?_⟩
  intro βs Ns
  have hcoldAlong : ColdAlong A βs Ns := fun k ↦ ch.hcold (m₂ + k)
  refine ⟨hcoldAlong, ⟨hcoldAlong, ch.hy_top.comp hshift, fun k ↦ ?_, ?_⟩, hℓ_pos, hε,
    fun k ↦ ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos _)
      (lt_of_lt_of_le Nat.zero_lt_one ch.hM)).ne'
  · have h2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (m₂ + k) * (ch.M : ℝ)) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        hshift).atTop_mul_const hM_pos
    refine h2.congr fun k ↦ ?_
    simp [Ns]
  · exact (hm₂ (m₂ + k) (Nat.le_add_right m₂ k)).le

end Wall1WeakCouplingToColdChain

/-! ## Section 2 (`W2`). The four statements on the correlators -/

section Wall2CorrelatorDerivation

/-- The real `4 × 4` matrices `R` with `Rᵀ R = 1` and `det R = 1`. -/
def SO4Group : Type := { R : Matrix (Fin 4) (Fin 4) ℝ // Rᵀ * R = 1 ∧ R.det = 1 }

/-- The action of `SO4Group` on `Fin 4 → ℝ`. -/
def so4Act (R : SO4Group) (x : Fin 4 → ℝ) : Fin 4 → ℝ := R.1.mulVec x

/-- The connected four-point number on the diagonal, `S₄ x x x x - 3 (S₂ x x)²`. -/
def ursell4Diag (S₂ : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (S₄ : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  S₄ x x x x - 3 * (S₂ x x) ^ 2

/-- **`W2a` (`os_contraction_of_symm_bounded`).** A symmetric semigroup `P t`, `t ≥ 0`, on a
    real inner product space whose orbits are bounded is a contraction: `‖P t x‖ ≤ ‖x‖`. -/
theorem os_contraction_of_symm_bounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P : ℝ → (H →L[ℝ] H)}
    (hP_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t))
    (hP_symm : ∀ t : ℝ, 0 ≤ t → ∀ x y : H, inner ℝ (P t x) y = inner ℝ x (P t y))
    (hP_bdd : ∀ x : H, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖P t x‖ ≤ M) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : H, ‖P t x‖ ≤ ‖x‖ := by
  intro t ht x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hstep : ∀ s : ℝ, 0 ≤ s → ‖P s x‖ ^ 2 ≤ ‖x‖ * ‖P (2 * s) x‖ := by
    intro s hs
    have h2s : P s (P s x) = P (2 * s) x := by
      have h := hP_add s s hs hs
      rw [show s + s = 2 * s by ring] at h
      rw [h]
      rfl
    have hsq : ‖P s x‖ ^ 2 = inner ℝ x (P (2 * s) x) := by
      rw [← real_inner_self_eq_norm_sq, hP_symm s hs x (P s x), h2s]
    rw [hsq]
    exact real_inner_le_norm x (P (2 * s) x)
  have hind : ∀ k : ℕ, (‖P t x‖ / ‖x‖) ^ (2 ^ k) ≤ ‖P ((2 : ℝ) ^ k * t) x‖ / ‖x‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h0 : 0 ≤ ‖P t x‖ / ‖x‖ := by positivity
      have hsq := pow_le_pow_left₀ (pow_nonneg h0 _) ih 2
      have h2s := hstep ((2 : ℝ) ^ k * t) (mul_nonneg (by positivity) ht)
      have he3 : 2 * ((2 : ℝ) ^ k * t) = (2 : ℝ) ^ (k + 1) * t := by rw [pow_succ]; ring
      rw [he3] at h2s
      have hxsq : 0 ≤ ‖x‖ ^ 2 := by positivity
      calc (‖P t x‖ / ‖x‖) ^ (2 ^ (k + 1)) = ((‖P t x‖ / ‖x‖) ^ (2 ^ k)) ^ 2 := by
            rw [← pow_mul, pow_succ]
        _ ≤ (‖P ((2 : ℝ) ^ k * t) x‖ / ‖x‖) ^ 2 := hsq
        _ = ‖P ((2 : ℝ) ^ k * t) x‖ ^ 2 / ‖x‖ ^ 2 := by rw [div_pow]
        _ ≤ (‖x‖ * ‖P ((2 : ℝ) ^ (k + 1) * t) x‖) / ‖x‖ ^ 2 :=
            div_le_div_of_nonneg_right h2s hxsq
        _ = ‖P ((2 : ℝ) ^ (k + 1) * t) x‖ / ‖x‖ := by
            rw [pow_two, mul_div_mul_left _ _ hx_pos.ne']
  by_contra hgt
  push Not at hgt
  have hr : 1 < ‖P t x‖ / ‖x‖ := (one_lt_div hx_pos).mpr hgt
  obtain ⟨Mx, _, hMx⟩ := hP_bdd x
  have hbd : ∀ k : ℕ, (‖P t x‖ / ‖x‖) ^ (2 ^ k) ≤ Mx / ‖x‖ := fun k ↦
    (hind k).trans (div_le_div_of_nonneg_right
      (hMx _ (mul_nonneg (by positivity) ht)) hx_pos.le)
  have htop : Tendsto (fun k : ℕ ↦ (‖P t x‖ / ‖x‖) ^ (2 ^ k)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))
  obtain ⟨K, hK⟩ := (Filter.tendsto_atTop.mp htop (Mx / ‖x‖ + 1)).exists
  have hK' : Mx / ‖x‖ + 1 ≤ (‖P t x‖ / ‖x‖) ^ (2 ^ K) := hK
  linarith [hbd K]

/-- The limit built from the increments of a sequence: `f 0 + ∑' m, (f (m + 1) - f m)`. -/
def rgLimit (f : ℕ → ℝ) : ℝ := f 0 + ∑' m : ℕ, (f (m + 1) - f m)

/-- **`W2b₁` (`tendsto_rgLimit_of_dyadic_step`).** A sequence whose increments are at most
    `C * (ℓ / (2 ^ m * M))` tends to `rgLimit f`. -/
theorem tendsto_rgLimit_of_dyadic_step {f : ℕ → ℝ} {C ℓ : ℝ} {M : ℕ} (_hC : 0 ≤ C)
    (_hℓ : 0 < ℓ) (_hM : 1 ≤ M)
    (hstep : ∀ m : ℕ, |f (m + 1) - f m| ≤ C * (ℓ / ((2 ^ m * M : ℕ) : ℝ))) :
    Tendsto f atTop (nhds (rgLimit f)) := by
  have hgeo : Summable (fun m : ℕ ↦ (C * ℓ / (M : ℝ)) * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_abs : Summable (fun m : ℕ ↦ |f (m + 1) - f m|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hgeo
    have heq : C * (ℓ / ((2 ^ m * M : ℕ) : ℝ)) = (C * ℓ / (M : ℝ)) * (1 / 2 : ℝ) ^ m := by
      rw [one_div_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc',
        div_mul_div_comm, mul_one, mul_comm (M : ℝ) ((2 : ℝ) ^ m)]
    rw [← heq]
    exact hstep m
  have hsum : Summable (fun m : ℕ ↦ f (m + 1) - f m) := summable_abs_iff.mp hsum_abs
  have ht : Tendsto (fun n : ℕ ↦ f 0 + ∑ k ∈ Finset.range n, (f (k + 1) - f k)) atTop
      (nhds (rgLimit f)) := tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat
  refine ht.congr fun n ↦ ?_
  rw [Finset.sum_range_sub]
  ring

/-- **`W2b₂` (`so4_invariance_of_rgLimit_dim6`).** If the members of a convergent family change
    under an element of `SO4Group` by at most a constant times `(a m)²` with `a m → 0`, the
    limits do not change. -/
theorem so4_invariance_of_rgLimit_dim6 {X : Type*} (act : SO4Group → X → X) {a : ℕ → ℝ}
    (ha_zero : Tendsto a atTop (nhds 0)) {S_lat : ℕ → X → ℝ}
    (hlim : ∀ x : X, Tendsto (fun m ↦ S_lat m x) atTop (nhds (rgLimit (fun m ↦ S_lat m x))))
    (hdim6 : ∀ (R : SO4Group) (x : X), ∃ C : ℝ, ∀ m : ℕ,
      |S_lat m (act R x) - S_lat m x| ≤ C * (a m) ^ 2) :
    ∀ (R : SO4Group) (x : X),
      rgLimit (fun m ↦ S_lat m (act R x)) = rgLimit (fun m ↦ S_lat m x) := by
  intro R x
  obtain ⟨C, hC⟩ := hdim6 R x
  have h1 := ((hlim (act R x)).sub (hlim x)).abs
  have h2 : Tendsto (fun m ↦ C * (a m) ^ 2) atTop (nhds (C * (0 : ℝ) ^ 2)) :=
    (ha_zero.pow 2).const_mul C
  rw [zero_pow two_ne_zero, mul_zero] at h2
  have hle : |rgLimit (fun m ↦ S_lat m (act R x)) - rgLimit (fun m ↦ S_lat m x)| ≤ 0 :=
    le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall hC)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

/-- **`W2c` (`excited_state_of_lattice_short_distance_floor`).** From lattice numbers that tend
    to `‖ψ‖²` and to `⟨ψ, Pψ⟩`, a ceiling `B_exc` on the first and a floor `ε_exc > 0` on the
    second, and the decay `⟨ψ, Pψ⟩ ≤ exp (-Δ t₀) ‖ψ‖²`: `ψ ≠ 0` and
    `Δ ≤ log (B_exc / ε_exc) / t₀`. -/
theorem excited_state_of_lattice_short_distance_floor {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ψ Pψ : H} {Δ t₀ B_exc ε_exc : ℝ} (ht₀ : 0 < t₀) (hε : 0 < ε_exc)
    {c0 ct : ℕ → ℝ} (hc0_lim : Tendsto c0 atTop (nhds (‖ψ‖ ^ 2)))
    (hct_lim : Tendsto ct atTop (nhds (inner ℝ ψ Pψ)))
    (hc0_le : ∀ᶠ m in atTop, c0 m ≤ B_exc) (hct_ge : ∀ᶠ m in atTop, ε_exc ≤ ct m)
    (hdecay : inner ℝ ψ Pψ ≤ Real.exp (-Δ * t₀) * ‖ψ‖ ^ 2) :
    ‖ψ‖ ^ 2 ≤ B_exc ∧ ε_exc ≤ inner ℝ ψ Pψ ∧ ψ ≠ 0 ∧ Δ ≤ Real.log (B_exc / ε_exc) / t₀ := by
  have hnorm_le : ‖ψ‖ ^ 2 ≤ B_exc := le_of_tendsto hc0_lim hc0_le
  have hsurv : ε_exc ≤ inner ℝ ψ Pψ := ge_of_tendsto hct_lim hct_ge
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hz : inner ℝ ψ Pψ = (0 : ℝ) := by rw [h0, inner_zero_left]
    linarith
  have h1 : ε_exc ≤ Real.exp (-Δ * t₀) * B_exc :=
    hsurv.trans (hdecay.trans (mul_le_mul_of_nonneg_left hnorm_le (Real.exp_pos _).le))
  have h2 : Real.exp (Δ * t₀) ≤ B_exc / ε_exc := by
    rw [le_div_iff₀ hε]
    have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (Δ * t₀)).le
    have hone : Real.exp (Δ * t₀) * Real.exp (-Δ * t₀) = 1 := by
      rw [← Real.exp_add, show Δ * t₀ + -Δ * t₀ = 0 by ring, Real.exp_zero]
    have hre : Real.exp (Δ * t₀) * (Real.exp (-Δ * t₀) * B_exc) = B_exc := by
      rw [← mul_assoc, hone, one_mul]
    linarith
  have h3 := Real.log_le_log (Real.exp_pos (Δ * t₀)) h2
  rw [Real.log_exp] at h3
  exact ⟨hnorm_le, hsurv, hψ_ne, (le_div_iff₀ ht₀).mpr h3⟩

/-- **`W2d` (`nongaussian_of_short_distance_ursell_expansion`).** If
    `c_pert g_eff⁴ - C_rem a m ≤ |S₄_lat m - 3 (S₂_lat m)²|` for all large `m`, with
    `c_pert, g_eff > 0` and `a m → 0`, then `c_pert g_eff⁴ ≤ |S₄ - 3 S₂²|` at the limits, and
    `S₄ - 3 S₂² ≠ 0`. -/
theorem nongaussian_of_short_distance_ursell_expansion {S₂_lat S₄_lat a : ℕ → ℝ}
    {S₂ S₄ c_pert g_eff C_rem : ℝ} (hc : 0 < c_pert) (hg : 0 < g_eff)
    (ha_zero : Tendsto a atTop (nhds 0)) (h2 : Tendsto S₂_lat atTop (nhds S₂))
    (h4 : Tendsto S₄_lat atTop (nhds S₄))
    (hursell : ∀ᶠ m : ℕ in atTop,
      c_pert * g_eff ^ 4 - C_rem * a m ≤ |S₄_lat m - 3 * (S₂_lat m) ^ 2|) :
    c_pert * g_eff ^ 4 ≤ |S₄ - 3 * S₂ ^ 2| ∧ S₄ - 3 * S₂ ^ 2 ≠ 0 := by
  have hc0 : Tendsto (fun _ : ℕ ↦ c_pert * g_eff ^ 4) atTop (nhds (c_pert * g_eff ^ 4)) :=
    tendsto_const_nhds
  have hlhs : Tendsto (fun m ↦ c_pert * g_eff ^ 4 - C_rem * a m) atTop
      (nhds (c_pert * g_eff ^ 4 - C_rem * 0)) := hc0.sub (ha_zero.const_mul C_rem)
  rw [mul_zero, sub_zero] at hlhs
  have hrhs : Tendsto (fun m ↦ |S₄_lat m - 3 * (S₂_lat m) ^ 2|) atTop
      (nhds |S₄ - 3 * S₂ ^ 2|) := (h4.sub ((h2.pow 2).const_mul 3)).abs
  have hle : c_pert * g_eff ^ 4 ≤ |S₄ - 3 * S₂ ^ 2| :=
    le_of_tendsto_of_tendsto hlhs hrhs hursell
  refine ⟨hle, fun h0 ↦ ?_⟩
  rw [h0, abs_zero] at hle
  have hpos : 0 < c_pert * g_eff ^ 4 := by positivity
  linarith

/-- The control of the correlators along a cold chain `ch` at a length `ℓ > 0`, with
    `a m = ℓ / (2 ^ m * ch.M)`: a real Hilbert space `H` with a unit vector `Ω`, a symmetric
    semigroup `P` with bounded orbits that fixes `Ω`; lattice numbers `C_lat ψ m k` for `ψ`
    orthogonal to `Ω` that are nonnegative at `k = 0`, tend to `‖ψ‖²` and to `⟨ψ, P t ψ⟩`, and
    decay at the rate `log (20 / 17) / (2 ^ m * ch.M)`; a vector `ψ_exc` orthogonal to `Ω` with
    a ceiling and a positive floor; lattice two-point and four-point functions whose increments
    are at most a constant times `a m`, whose change under `SO4Group` is at most a constant
    times `(a m)²`, and whose diagonal four-point number at one point `x_ng` is at least
    `c_pert g_eff⁴ - C_rem a m` in size for all large `m`. -/
structure Wall2WeakCouplingCorrelatorControl4D (A : ℝ → ℕ → ℝ) (c₁ : ℝ) where
  build : ∀ (ch : SummableTwoLoopColdChain A c₁) (ℓ : ℝ), 0 < ℓ →
    Σ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
      Σ' (_ : CompleteSpace H),
      let a : ℕ → ℝ := fun m ↦ ℓ / ((2 ^ m * ch.M : ℕ) : ℝ)
      { data :
          H × (ℝ → (H →L[ℝ] H)) × (H → ℕ → ℕ → ℝ) × (H × ℝ × ℝ × ℝ) ×
          ((ℕ → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) ×
           (ℕ → (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) ×
           ((Fin 4 → ℝ) × ℝ × ℝ × ℝ)) //
        let Ω := data.1
        let P := data.2.1
        let C_lat := data.2.2.1
        let ψ_exc := data.2.2.2.1.1
        let t₀ := data.2.2.2.1.2.1
        let B_exc := data.2.2.2.1.2.2.1
        let ε_exc := data.2.2.2.1.2.2.2
        let S₂_lat := data.2.2.2.2.1
        let S₄_lat := data.2.2.2.2.2.1
        let x_ng := data.2.2.2.2.2.2.1
        let c_pert := data.2.2.2.2.2.2.2.1
        let g_eff := data.2.2.2.2.2.2.2.2.1
        let C_rem := data.2.2.2.2.2.2.2.2.2
        ‖Ω‖ = 1 ∧
        P 0 = ContinuousLinearMap.id ℝ H ∧
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x y : H, inner ℝ (P t x) y = inner ℝ x (P t y)) ∧
        (∀ t : ℝ, 0 ≤ t → P t Ω = Ω) ∧
        (∀ x : H, ∃ Mx : ℝ, 0 ≤ Mx ∧ ∀ t : ℝ, 0 ≤ t → ‖P t x‖ ≤ Mx) ∧
        (∀ ψ : H, inner ℝ Ω ψ = 0 → ∀ m, 0 ≤ C_lat ψ m 0) ∧
        (∀ ψ : H, inner ℝ Ω ψ = 0 →
          Tendsto (fun m ↦ C_lat ψ m 0) atTop (nhds (‖ψ‖ ^ 2))) ∧
        (∀ ψ : H, inner ℝ Ω ψ = 0 → ∀ t : ℝ, 0 ≤ t →
          Tendsto (fun m ↦ C_lat ψ m (Nat.floor (t / a m))) atTop
            (nhds (inner ℝ ψ (P t ψ)))) ∧
        (∀ ψ : H, inner ℝ Ω ψ = 0 → ∀ m k : ℕ, C_lat ψ m k ≤
          Real.exp (-(Real.log (20 / 17) / ((2 ^ m * ch.M : ℕ) : ℝ)) * (k : ℝ)) *
            C_lat ψ m 0) ∧
        (∀ x y : Fin 4 → ℝ, ∃ C ≥ 0, ∀ m : ℕ,
          |S₂_lat (m + 1) x y - S₂_lat m x y| ≤ C * a m) ∧
        (∀ x₁ x₂ x₃ x₄ : Fin 4 → ℝ, ∃ C ≥ 0, ∀ m : ℕ,
          |S₄_lat (m + 1) x₁ x₂ x₃ x₄ - S₄_lat m x₁ x₂ x₃ x₄| ≤ C * a m) ∧
        (∀ (R : SO4Group) (x y : Fin 4 → ℝ), ∃ C : ℝ, ∀ m : ℕ,
          |S₂_lat m (so4Act R x) (so4Act R y) - S₂_lat m x y| ≤ C * (a m) ^ 2) ∧
        (∀ (R : SO4Group) (x₁ x₂ x₃ x₄ : Fin 4 → ℝ), ∃ C : ℝ, ∀ m : ℕ,
          |S₄_lat m (so4Act R x₁) (so4Act R x₂) (so4Act R x₃) (so4Act R x₄) -
            S₄_lat m x₁ x₂ x₃ x₄| ≤ C * (a m) ^ 2) ∧
        0 < t₀ ∧ 0 < ε_exc ∧ inner ℝ Ω ψ_exc = 0 ∧
        (∀ᶠ m in atTop, C_lat ψ_exc m 0 ≤ B_exc) ∧
        (∀ᶠ m in atTop, ε_exc ≤ C_lat ψ_exc m (Nat.floor (t₀ / a m))) ∧
        0 < c_pert ∧ 0 < g_eff ∧
        (∀ᶠ m in atTop, c_pert * g_eff ^ 4 - C_rem * a m ≤
          |ursell4Diag (S₂_lat m) (S₄_lat m) x_ng|) }

end Wall2CorrelatorDerivation

/-! ## Section 3 (`W3`). From the two hypotheses to the structure -/

section TwoWallsMasterAssembly

/-- A real Hilbert space with a unit vector `Ω`, a symmetric contraction semigroup `P` that
    fixes `Ω`, the gap `Δ = log (20 / 17) / ℓ > 0` in the norm and in the quadratic form on the
    vectors orthogonal to `Ω`, `Ω` the only fixed direction and the limit of every orbit, a
    vector `ψ_exc ≠ 0` orthogonal to `Ω` with `Δ ≤ log (B_exc / ε_exc) / t₀`, and two functions
    `S₂`, `S₄` unchanged under `SO4Group` with a nonzero diagonal four-point number at one
    point. -/
structure ClayStandardYangMills4D (c₁ ℓ : ℝ) where
  H : Type
  [instNormed : NormedAddCommGroup H]
  [instInner : InnerProductSpace ℝ H]
  [instComplete : CompleteSpace H]
  Ω : H
  hΩ_norm : ‖Ω‖ = 1
  P : ℝ → (H →L[ℝ] H)
  hP_zero : P 0 = ContinuousLinearMap.id ℝ H
  hP_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t)
  hP_symm : ∀ t : ℝ, 0 ≤ t → ∀ x y : H, inner ℝ (P t x) y = inner ℝ x (P t y)
  hP_vac : ∀ t : ℝ, 0 ≤ t → P t Ω = Ω
  hP_contr : ∀ t : ℝ, 0 ≤ t → ∀ x : H, ‖P t x‖ ≤ ‖x‖
  Δ : ℝ
  hΔ_pos : 0 < Δ
  hΔ_eq : Δ = Real.log (20 / 17) / ℓ
  hgap_norm : ∀ t : ℝ, 0 ≤ t → ∀ ψ : H, inner ℝ Ω ψ = 0 →
    ‖P t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖
  hgap_quad : ∀ t : ℝ, 0 ≤ t → ∀ ψ : H, inner ℝ Ω ψ = 0 →
    inner ℝ ψ (P t ψ) ≤ Real.exp (-Δ * t) * ‖ψ‖ ^ 2
  hvac_unique : ∀ ψ : H, (∀ t : ℝ, 0 < t → P t ψ = ψ) ↔ ∃ c : ℝ, ψ = c • Ω
  hvac_ergodic : ∀ ψ : H, Tendsto (fun t : ℝ ↦ P t ψ) atTop (nhds (inner ℝ Ω ψ • Ω))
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
  S₂ : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ
  S₄ : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ
  hS₂_so4 : ∀ (R : SO4Group) (x y : Fin 4 → ℝ), S₂ (so4Act R x) (so4Act R y) = S₂ x y
  hS₄_so4 : ∀ (R : SO4Group) (x₁ x₂ x₃ x₄ : Fin 4 → ℝ),
    S₄ (so4Act R x₁) (so4Act R x₂) (so4Act R x₃) (so4Act R x₄) = S₄ x₁ x₂ x₃ x₄
  x_ng : Fin 4 → ℝ
  hnon_gauss : ursell4Diag S₂ S₄ x_ng ≠ 0

attribute [instance] ClayStandardYangMills4D.instNormed
attribute [instance] ClayStandardYangMills4D.instInner
attribute [instance] ClayStandardYangMills4D.instComplete

/-- **`W3` (`two_walls_imply_clay_standard_yang_mills_4D`).** FROM one of the five hypotheses of
    `Wall1WeakCouplingColdRoute4D A c₁` and a `Wall2WeakCouplingCorrelatorControl4D A c₁`: there
    are a length `ℓ_* > 0`, a `ClayStandardYangMills4D c₁ ℓ_*` with the gap
    `log (20 / 17) / ℓ_*`, and a cold chain whose tails are cold, have couplings and sides that
    tend to infinity, and are tuned within every `ε > 0` of `ℓ_*`. -/
theorem two_walls_imply_clay_standard_yang_mills_4D {A : ℝ → ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hWall1 : Wall1WeakCouplingColdRoute4D A c₁)
    (hWall2 : Wall2WeakCouplingCorrelatorControl4D A c₁) :
    ∃ (ℓ_star : ℝ) (𝒯 : ClayStandardYangMills4D c₁ ℓ_star)
      (ch : SummableTwoLoopColdChain A c₁),
      0 < ℓ_star ∧ 0 < 𝒯.Δ ∧ 𝒯.Δ = Real.log (20 / 17) / ℓ_star ∧
      (∀ ε : ℝ, 0 < ε → ∃ m₁ : ℕ,
        let βs : ℕ → ℝ := fun k ↦ ch.y (m₁ + k)
        let Ns : ℕ → ℕ := fun k ↦ 2 ^ (m₁ + k) * ch.M
        ColdAlong A βs Ns ∧ ColdScale A βs Ns ∧ TunedWithin c₁ βs Ns ℓ_star ε) := by
  obtain ⟨ch, ℓ_star, hℓ_pos, _, htuned⟩ :=
    wall1_gives_coldChain_and_physical_length hc₁ hWall1
  obtain ⟨H, instN, instI, instC, data, hdata⟩ := hWall2.build ch ℓ_star hℓ_pos
  obtain ⟨hΩ_norm, hP_zero, hP_add, hP_symm, hP_vac, hP_bdd, hC0_nn, hC0_lim, hC_lim,
    hlattice_gap, hS₂_rg, hS₄_rg, hS₂_dim6, hS₄_dim6, ht₀_pos, hε_pos, hψ_orth, hB_ev, hε_ev,
    hc_pert, hg_eff, hursell_ev⟩ := hdata
  have hM_pos : (0 : ℝ) < (ch.M : ℝ) := Nat.cast_pos.mpr ch.hM
  have hN_pos : ∀ m : ℕ, (0 : ℝ) < ((2 ^ m * ch.M : ℕ) : ℝ) := fun m ↦ by
    push_cast
    positivity
  have ha_pos : ∀ m : ℕ, 0 < ℓ_star / ((2 ^ m * ch.M : ℕ) : ℝ) := fun m ↦
    div_pos hℓ_pos (hN_pos m)
  have ha_zero : Tendsto (fun m : ℕ ↦ ℓ_star / ((2 ^ m * ch.M : ℕ) : ℝ)) atTop (nhds 0) := by
    have hden : Tendsto (fun m : ℕ ↦ ((2 ^ m * ch.M : ℕ) : ℝ)) atTop atTop := by
      have h2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m * (ch.M : ℝ)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hM_pos
      refine h2.congr fun m ↦ ?_
      simp
    exact tendsto_const_nhds.div_atTop hden
  have hscale : ∀ m : ℕ,
      ((2 ^ m * ch.M : ℕ) : ℝ) * (ℓ_star / ((2 ^ m * ch.M : ℕ) : ℝ)) = ℓ_star := fun m ↦
    mul_div_cancel₀ ℓ_star (hN_pos m).ne'
  -- the contraction
  have hP_contr : ∀ t : ℝ, 0 ≤ t → ∀ x : H, ‖data.2.1 t x‖ ≤ ‖x‖ :=
    os_contraction_of_symm_bounded hP_add hP_symm hP_bdd
  -- the gap in the quadratic form
  have hlog_pos : 0 < Real.log (20 / 17) := Real.log_pos (by norm_num : (1 : ℝ) < 20 / 17)
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ_star := div_pos hlog_pos hℓ_pos
  have hgap_quad : ∀ t : ℝ, 0 ≤ t → ∀ ψ : H, inner ℝ data.1 ψ = 0 →
      inner ℝ ψ (data.2.1 t ψ) ≤ Real.exp (-(Real.log (20 / 17) / ℓ_star) * t) * ‖ψ‖ ^ 2 := by
    intro t ht ψ hψ
    have hP0 : inner ℝ ψ (data.2.1 0 ψ) = ‖ψ‖ ^ 2 := by
      rw [hP_zero, ContinuousLinearMap.id_apply]
      exact real_inner_self_eq_norm_sq ψ
    have h0 := hC0_lim ψ hψ
    rw [← hP0] at h0
    have h := Aperanton.FinalCurrentStateToClayStandard4D.continuum_mass_gap_of_lattice_cold_ladder
      hℓ_pos (a := fun m ↦ ℓ_star / ((2 ^ m * ch.M : ℕ) : ℝ)) ha_pos ha_zero
      (N := fun m ↦ 2 ^ m * ch.M) hscale (C_lat := fun m k ↦ data.2.2.1 ψ m k)
      (C_cont := fun s ↦ inner ℝ ψ (data.2.1 s ψ)) h0 (hC_lim ψ hψ) (hlattice_gap ψ hψ)
      (hC0_nn ψ hψ) t ht
    have h' : inner ℝ ψ (data.2.1 t ψ) ≤
        Real.exp (-(Real.log (20 / 17) / ℓ_star) * t) * inner ℝ ψ (data.2.1 0 ψ) := h
    rw [hP0] at h'
    exact h'
  -- the gap in the norm
  have hgap_norm : ∀ t : ℝ, 0 ≤ t → ∀ ψ : H, inner ℝ data.1 ψ = 0 →
      ‖data.2.1 t ψ‖ ≤ Real.exp (-(Real.log (20 / 17) / ℓ_star) * t) * ‖ψ‖ :=
    (Aperanton.FinalCurrentStateToClayStandard4D.clay_norm_gap_iff_quad_gap
      (Ω := data.1) (Δ := Real.log (20 / 17) / ℓ_star) hP_add hP_symm).mpr hgap_quad
  -- the fixed vectors and the limit of the orbits
  obtain ⟨hvac_unique, hvac_ergodic⟩ :=
    Aperanton.FinalCurrentStateToClayStandard4D.clay_vacuum_unique_and_ergodic_of_mass_gap
      hΩ_norm hΔ_pos hP_vac hgap_norm
  -- the excited vector
  obtain ⟨hψ_norm_le, hψ_surv, hψ_ne, hΔ_upper⟩ :=
    excited_state_of_lattice_short_distance_floor ht₀_pos hε_pos
      (hC0_lim data.2.2.2.1.1 hψ_orth) (hC_lim data.2.2.2.1.1 hψ_orth _ ht₀_pos.le) hB_ev hε_ev
      (hgap_quad _ ht₀_pos.le data.2.2.2.1.1 hψ_orth)
  -- the limits of the two-point and four-point functions
  have hS₂_lim : ∀ x y : Fin 4 → ℝ, Tendsto (fun m ↦ data.2.2.2.2.1 m x y) atTop
      (nhds (rgLimit (fun m ↦ data.2.2.2.2.1 m x y))) := by
    intro x y
    obtain ⟨C, hC, hst⟩ := hS₂_rg x y
    exact tendsto_rgLimit_of_dyadic_step hC hℓ_pos ch.hM hst
  have hS₄_lim : ∀ x₁ x₂ x₃ x₄ : Fin 4 → ℝ,
      Tendsto (fun m ↦ data.2.2.2.2.2.1 m x₁ x₂ x₃ x₄) atTop
        (nhds (rgLimit (fun m ↦ data.2.2.2.2.2.1 m x₁ x₂ x₃ x₄))) := by
    intro x₁ x₂ x₃ x₄
    obtain ⟨C, hC, hst⟩ := hS₄_rg x₁ x₂ x₃ x₄
    exact tendsto_rgLimit_of_dyadic_step hC hℓ_pos ch.hM hst
  have hS₂_so4 : ∀ (R : SO4Group) (x y : Fin 4 → ℝ),
      rgLimit (fun m ↦ data.2.2.2.2.1 m (so4Act R x) (so4Act R y)) =
        rgLimit (fun m ↦ data.2.2.2.2.1 m x y) := by
    intro R x y
    exact so4_invariance_of_rgLimit_dim6 (X := (Fin 4 → ℝ) × (Fin 4 → ℝ))
      (fun g p ↦ (so4Act g p.1, so4Act g p.2)) ha_zero
      (S_lat := fun m p ↦ data.2.2.2.2.1 m p.1 p.2)
      (fun p ↦ hS₂_lim p.1 p.2) (fun g p ↦ hS₂_dim6 g p.1 p.2) R (x, y)
  have hS₄_so4 : ∀ (R : SO4Group) (x₁ x₂ x₃ x₄ : Fin 4 → ℝ),
      rgLimit (fun m ↦ data.2.2.2.2.2.1 m (so4Act R x₁) (so4Act R x₂) (so4Act R x₃)
        (so4Act R x₄)) = rgLimit (fun m ↦ data.2.2.2.2.2.1 m x₁ x₂ x₃ x₄) := by
    intro R x₁ x₂ x₃ x₄
    exact so4_invariance_of_rgLimit_dim6
      (X := (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ))
      (fun g p ↦ (so4Act g p.1, so4Act g p.2.1, so4Act g p.2.2.1, so4Act g p.2.2.2)) ha_zero
      (S_lat := fun m p ↦ data.2.2.2.2.2.1 m p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun p ↦ hS₄_lim p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun g p ↦ hS₄_dim6 g p.1 p.2.1 p.2.2.1 p.2.2.2) R (x₁, x₂, x₃, x₄)
  -- the four-point number at the point `x_ng`
  have hnon_gauss : rgLimit (fun m ↦ data.2.2.2.2.2.1 m data.2.2.2.2.2.2.1
        data.2.2.2.2.2.2.1 data.2.2.2.2.2.2.1 data.2.2.2.2.2.2.1) -
      3 * (rgLimit (fun m ↦ data.2.2.2.2.1 m data.2.2.2.2.2.2.1 data.2.2.2.2.2.2.1)) ^ 2 ≠ 0 :=
    (nongaussian_of_short_distance_ursell_expansion hc_pert hg_eff ha_zero
      (hS₂_lim data.2.2.2.2.2.2.1 data.2.2.2.2.2.2.1)
      (hS₄_lim data.2.2.2.2.2.2.1 data.2.2.2.2.2.2.1 data.2.2.2.2.2.2.1 data.2.2.2.2.2.2.1)
      hursell_ev).2
  exact ⟨ℓ_star,
    { H := H
      instNormed := instN
      instInner := instI
      instComplete := instC
      Ω := data.1
      hΩ_norm := hΩ_norm
      P := data.2.1
      hP_zero := hP_zero
      hP_add := hP_add
      hP_symm := hP_symm
      hP_vac := hP_vac
      hP_contr := hP_contr
      Δ := Real.log (20 / 17) / ℓ_star
      hΔ_pos := hΔ_pos
      hΔ_eq := rfl
      hgap_norm := hgap_norm
      hgap_quad := hgap_quad
      hvac_unique := hvac_unique
      hvac_ergodic := hvac_ergodic
      ψ_exc := data.2.2.2.1.1
      t₀ := data.2.2.2.1.2.1
      B_exc := data.2.2.2.1.2.2.1
      ε_exc := data.2.2.2.1.2.2.2
      ht₀_pos := ht₀_pos
      hε_pos := hε_pos
      hψ_orth := hψ_orth
      hψ_ne := hψ_ne
      hψ_norm_le := hψ_norm_le
      hψ_surv := hψ_surv
      hΔ_upper := hΔ_upper
      S₂ := fun x y ↦ rgLimit (fun m ↦ data.2.2.2.2.1 m x y)
      S₄ := fun x₁ x₂ x₃ x₄ ↦ rgLimit (fun m ↦ data.2.2.2.2.2.1 m x₁ x₂ x₃ x₄)
      hS₂_so4 := hS₂_so4
      hS₄_so4 := hS₄_so4
      x_ng := data.2.2.2.2.2.2.1
      hnon_gauss := hnon_gauss },
    ch, hℓ_pos, hΔ_pos, rfl, htuned⟩

end TwoWallsMasterAssembly

/-! ## Section 4 (`W4`). Two controls -/

section KillSwitchControls

/-- **`W4a` (`kill_switch_terminal_hot_refutes_wall1`).** If `1 / 80 < A β N` for every
    `β ≥ β_c` and every `N ≥ 1`, none of the five hypotheses of
    `Wall1WeakCouplingColdRoute4D A c₁` holds. -/
theorem kill_switch_terminal_hot_refutes_wall1 {A : ℝ → ℕ → ℝ} {c₁ β_c : ℝ} (hc₁ : 0 < c₁)
    (hhot : ∀ β : ℝ, β_c ≤ β → ∀ N : ℕ, 1 ≤ N → 1 / 80 < A β N) :
    ¬ Wall1WeakCouplingColdRoute4D A c₁ := by
  intro hW1
  obtain ⟨ch⟩ := coldChain_of_wall1 hc₁ hW1
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp ch.hy_top β_c).exists
  have hN : 1 ≤ 2 ^ m * ch.M :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos m)
      (lt_of_lt_of_le Nat.zero_lt_one ch.hM)).ne'
  exact not_le.mpr (hhot (ch.y m) hm (2 ^ m * ch.M) hN) (ch.hcold m)

/-- **`W4b` (`kill_switch_gaussian_refutes_wall2`).** A lattice family whose diagonal four-point
    number at `x` is zero at every `m` has no floor `c_pert g_eff⁴ - C_rem a m` with
    `c_pert, g_eff > 0` and `a m → 0`. -/
theorem kill_switch_gaussian_refutes_wall2
    {S₂_lat : ℕ → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    {S₄_lat : ℕ → (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    {a : ℕ → ℝ} {x : Fin 4 → ℝ} {c_pert g_eff C_rem : ℝ} (hc : 0 < c_pert) (hg : 0 < g_eff)
    (ha_zero : Tendsto a atTop (nhds 0))
    (hgauss : ∀ m : ℕ, ursell4Diag (S₂_lat m) (S₄_lat m) x = 0) :
    ¬ (∀ᶠ m : ℕ in atTop, c_pert * g_eff ^ 4 - C_rem * a m ≤
      |ursell4Diag (S₂_lat m) (S₄_lat m) x|) := by
  intro hfloor
  have hc0 : Tendsto (fun _ : ℕ ↦ c_pert * g_eff ^ 4) atTop (nhds (c_pert * g_eff ^ 4)) :=
    tendsto_const_nhds
  have hlhs : Tendsto (fun m ↦ c_pert * g_eff ^ 4 - C_rem * a m) atTop
      (nhds (c_pert * g_eff ^ 4 - C_rem * 0)) := hc0.sub (ha_zero.const_mul C_rem)
  rw [mul_zero, sub_zero] at hlhs
  have hfun : (fun m ↦ |ursell4Diag (S₂_lat m) (S₄_lat m) x|) = fun _ : ℕ ↦ (0 : ℝ) :=
    funext fun m ↦ by rw [hgauss m, abs_zero]
  have hrhs : Tendsto (fun m ↦ |ursell4Diag (S₂_lat m) (S₄_lat m) x|) atTop (nhds 0) := by
    rw [hfun]
    exact tendsto_const_nhds
  have hle : c_pert * g_eff ^ 4 ≤ 0 := le_of_tendsto_of_tendsto hlhs hrhs hfloor
  have hpos : 0 < c_pert * g_eff ^ 4 := by positivity
  linarith

end KillSwitchControls

end

end Aperanton.TwoWallsToClayStandard4D
