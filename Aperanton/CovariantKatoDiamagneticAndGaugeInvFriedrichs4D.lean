/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

/-!
# Covariant Kato Diamagnetic Green Walk and Gauge-Invariant Friedrichs Doubling (`CKDF1`–`CKDF4`)

Implements two `HEAD`-only bridges for the `hoffB` (`G1`) and `(UNB)` (`G2`) routes:

1. **`CKDF1` (`covWalkStep`, `covLapZ4`, `covGreenTrunc`,
   `covLapZ4_covGreenTrunc_eq_sub_iter`, `kato_covWalk_iter_norm_le_scalarWalk_iter`,
   `kato_covGreenTrunc_norm_le_scalarGreenTrunc`, `covLapZ4_smul_tent_commutator`,
   `stokes_constant_plaquette_circulation_lower_bound`):**
   Gauge-covariant parallel-transport nearest-neighbor walk and adjoint Laplacian on `ℤ⁴` with
   zero bare gauge potential `A`, exact telescoping Green identity, lattice Kato diamagnetic
   inequality `‖G_{U, K}(Φ)(x)‖ ≤ G_{scalar, K}(‖Φ‖)(x)` valid for **every** contractive/isometric
   connection `(U_f, U_b)` with zero small-field or gauge-fixing premise, exact bare-`A`-free tent
   cutoff commutator supported strictly in the tent gradient annulus, and an explicit 2D Stokes
   circulation lower bound `(R : ℝ) * |θ_M| / 4 ≤ B` refuting uniform `L^∞` bounds on bare `A`
   under constant magnetic curvature `θ_M ≠ 0` (`U_const`).
2. **`CKDF2` / `MO-GI1` (`IsInteriorPatchSite4D`, `IsInteriorPatchGaugeInvariant`,
   `isGaugeInvariantObs_condExpSub`, `condExpSub_preserves_isInteriorPatchGaugeInvariant`,
   `slice_isSubpatchInteriorGaugeInvariant`):**
   Exact Haar bi-invariance closure of subset conditional expectation `condExpSub (probHaar G)`
   both globally (`IsGaugeInvariantObs`) and on `IsInteriorPatchGaugeInvariant m x₀` for **every**
   sub-patch `A : Finset (dressedCubePatch4D m x₀)` with **zero interface leakage at
   `∂A ∩ int(B)`**, plus sub-patch interior gauge-invariance of frozen-complement slices.
3. **`CKDF3` / `MO-GI2` (`gibbsVar_eq_condFluct_add_gibbsVar_condExpSub`,
   `gibbsCov_condExpSub_self_right`, `asymmetric_friedrichs_condExpSub_var_le`):**
   Entropy-free pure-`L²` Law of Total Variance for `condExpSub` and the asymmetric
   Friedrichs-angle two-block conditional-variance bound
   `gibbsVar μ W f ≤ E[(f - E₁ f)^2] + (1 / (1 - ε^2)) * E[(E₁ f - E₂ (E₁ f))^2]`.
4. **`CKDF4` / `MO-GI3` & `MO-GI4` (`gibbsFluctProj_condExpSub_eq_zero_of_mem`,
   `disjoint_slab_dirichlet_partition_le`, `kSlab_averaged_poincare_doubling_step`,
   `weierstrass_dyadic_gap_lower_bound`, `geometric_dyadic_gap_lower_bound`,
   `exists_patch_side_satisfying_lemm_margin`):**
   Overlap-vanishing of `gibbsFluctProj s (condExpSub μ W A f)` on `s ∈ A`, disjoint `A` vs
   `A' \ A` Dirichlet sum partition with **unit bulk factor `1 / (1 - ε^2)`** (no factor-of-2
   doubling loss), `K`-slab averaged Martinelli–Olivieri Poincaré recursion, Weierstrass
   infinite-product uniform lower bound `(1 / 2) * Γ₀ ≤ Γ k`, and explicit `4 * r₀ * Δ_r / m`
   4D Lemm margin threshold.

## What this file does not prove

* `CKDF1` proves Kato's pointwise diamagnetic walk/Green domination, the bare-`A`-free covariant
  tent commutator, and the Stokes obstruction on bare `A`; it does not by itself integrate the
  non-abelian curvature commutator `[F, F]` against `ymExpect4D` or discharge `SCHF4a.hmgf`.
* `CKDF2`–`CKDF4` prove exact `condExpSub` interior gauge-invariance closure and the pure-`L²`
  Friedrichs / `K`-slab doubling reduction from gauge-invariant spatial mixing `ε < 1` and
  averaged collar commutator control to uniform positive `Γ_k ≥ Γ₀ / 2`; they do not prove that
  exponential spatial mixing holds unconditionally on Wilson's measure at `H_exit`.
* `(UNB)` is not proved; `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
  is not proved.
-/

set_option autoImplicit false

namespace Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

noncomputable section

/-! ## Section 1 (`CKDF1`): Covariant Walk, Kato Diamagnetic Green Bound, & Stokes Obstruction -/

/-- Unit coordinate basis vector `e_μ : Fin 4 → ℤ` on `ℤ⁴`. -/
def eZ4 (μ : Fin 4) : Fin 4 → ℤ :=
  Pi.single μ 1

/-- Nearest-neighbor gauge-covariant parallel-transport walk operator on `ℤ⁴` with zero bare
    connection `A`: averages forward transport `U_f x μ (Φ (x + e_μ))` and backward transport
    `U_b (x - e_μ) μ (Φ (x - e_μ))` over the `8` oriented lattice neighbors. -/
def covWalkStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_f U_b : (Fin 4 → ℤ) → Fin 4 → (E →ₗ[ℝ] E))
    (Φ : (Fin 4 → ℤ) → E) (x : Fin 4 → ℤ) : E :=
  (1 / 8 : ℝ) • ∑ μ : Fin 4,
    (U_f x μ (Φ (x + eZ4 μ)) + U_b (x - eZ4 μ) μ (Φ (x - eZ4 μ)))

/-- Nearest-neighbor scalar random-walk averaging operator on `ℤ⁴`. -/
def scalarWalkStep (φ : (Fin 4 → ℤ) → ℝ) (x : Fin 4 → ℤ) : ℝ :=
  (1 / 8 : ℝ) * ∑ μ : Fin 4, (φ (x + eZ4 μ) + φ (x - eZ4 μ))

/-- Gauge-covariant positive lattice Laplacian `-Δ_U` on `(Fin 4 → ℤ) → E`. -/
def covLapZ4 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_f U_b : (Fin 4 → ℤ) → Fin 4 → (E →ₗ[ℝ] E))
    (Φ : (Fin 4 → ℤ) → E) (x : Fin 4 → ℤ) : E :=
  ∑ μ : Fin 4,
    ((2 : ℝ) • Φ x - U_f x μ (Φ (x + eZ4 μ)) - U_b (x - eZ4 μ) μ (Φ (x - eZ4 μ)))

/-- Scalar positive lattice Laplacian `-Δ_{ℤ⁴}` on `(Fin 4 → ℤ) → ℝ`. -/
def scalarLapZ4 (χ : (Fin 4 → ℤ) → ℝ) (x : Fin 4 → ℤ) : ℝ :=
  ∑ μ : Fin 4, (2 * χ x - χ (x + eZ4 μ) - χ (x - eZ4 μ))

/-- `K`-step truncated covariant Green operator `(1 / 8) • ∑_{n < K} (covWalkStep^[n] Φ)`. -/
def covGreenTrunc {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_f U_b : (Fin 4 → ℤ) → Fin 4 → (E →ₗ[ℝ] E))
    (K : ℕ) (Φ : (Fin 4 → ℤ) → E) (x : Fin 4 → ℤ) : E :=
  (1 / 8 : ℝ) • ∑ n ∈ Finset.range K, ((covWalkStep U_f U_b)^[n] Φ) x

/-- `K`-step truncated scalar Green operator `(1 / 8) * ∑_{n < K} (scalarWalkStep^[n] φ)`. -/
def scalarGreenTrunc (K : ℕ) (φ : (Fin 4 → ℤ) → ℝ) (x : Fin 4 → ℤ) : ℝ :=
  (1 / 8 : ℝ) * ∑ n ∈ Finset.range K, (scalarWalkStep^[n] φ) x

/-- Exact operator relation `covLapZ4 Φ x = 8 • (Φ x - covWalkStep Φ x)`. -/
theorem covLapZ4_eq_eight_smul_sub_walk {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_f U_b : (Fin 4 → ℤ) → Fin 4 → (E →ₗ[ℝ] E))
    (Φ : (Fin 4 → ℤ) → E) (x : Fin 4 → ℤ) :
    covLapZ4 U_f U_b Φ x = (8 : ℝ) • (Φ x - covWalkStep U_f U_b Φ x) := by
  unfold covLapZ4 covWalkStep
  have hsum : (∑ μ : Fin 4,
      ((2 : ℝ) • Φ x - U_f x μ (Φ (x + eZ4 μ)) - U_b (x - eZ4 μ) μ (Φ (x - eZ4 μ)))) =
      (∑ _μ : Fin 4, (2 : ℝ) • Φ x) -
        ∑ μ : Fin 4, (U_f x μ (Φ (x + eZ4 μ)) + U_b (x - eZ4 μ) μ (Φ (x - eZ4 μ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [sub_sub]
  have hconst : (∑ _μ : Fin 4, (2 : ℝ) • Φ x) = (8 : ℝ) • Φ x := by
    rw [Fin.sum_univ_four]
    module
  rw [hsum, hconst, smul_sub, smul_smul]
  norm_num

private lemma covLapZ4_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_f U_b : (Fin 4 → ℤ) → Fin 4 → (E →ₗ[ℝ] E)) (x : Fin 4 → ℤ) :
    covLapZ4 U_f U_b (fun _ ↦ (0 : E)) x = 0 := by
  unfold covLapZ4
  simp

private lemma covLapZ4_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_f U_b : (Fin 4 → ℤ) → Fin 4 → (E →ₗ[ℝ] E))
    (Φ Ψ : (Fin 4 → ℤ) → E) (x : Fin 4 → ℤ) :
    covLapZ4 U_f U_b (fun y ↦ Φ y + Ψ y) x =
      covLapZ4 U_f U_b Φ x + covLapZ4 U_f U_b Ψ x := by
  unfold covLapZ4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [smul_add, map_add]
  abel

private lemma covLapZ4_smul_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_f U_b : (Fin 4 → ℤ) → Fin 4 → (E →ₗ[ℝ] E))
    (c : ℝ) (Φ : (Fin 4 → ℤ) → E) (x : Fin 4 → ℤ) :
    covLapZ4 U_f U_b (fun y ↦ c • Φ y) x = c • covLapZ4 U_f U_b Φ x := by
  unfold covLapZ4
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [map_smul, smul_sub, smul_comm (2 : ℝ) c]

/-- **`CKDF1` (`covLapZ4_covGreenTrunc_eq_sub_iter`).** Exact telescoping resolvent identity:
    `(-Δ_U)(G_{U, K} Φ)(x) = Φ(x) - (W_U^[K] Φ)(x)`. -/
theorem covLapZ4_covGreenTrunc_eq_sub_iter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_f U_b : (Fin 4 → ℤ) → Fin 4 → (E →ₗ[ℝ] E))
    (K : ℕ) (Φ : (Fin 4 → ℤ) → E) (x : Fin 4 → ℤ) :
    covLapZ4 U_f U_b (covGreenTrunc U_f U_b K Φ) x =
      Φ x - ((covWalkStep U_f U_b)^[K] Φ) x := by
  induction K generalizing x with
  | zero =>
    have h0 : covGreenTrunc U_f U_b 0 Φ = fun _ ↦ (0 : E) := by
      funext y; simp [covGreenTrunc]
    rw [h0, covLapZ4_zero]
    simp
  | succ n ih =>
    have hsplit : covGreenTrunc U_f U_b (n + 1) Φ =
        fun y ↦ covGreenTrunc U_f U_b n Φ y +
          (1 / 8 : ℝ) • ((covWalkStep U_f U_b)^[n] Φ) y := by
      funext y
      unfold covGreenTrunc
      rw [Finset.sum_range_succ, smul_add]
    rw [hsplit, covLapZ4_add, ih x, covLapZ4_smul_const,
      covLapZ4_eq_eight_smul_sub_walk, smul_smul]
    have h18 : (1 / 8 : ℝ) * 8 = 1 := by norm_num
    rw [h18, one_smul, ← Function.iterate_succ_apply' (covWalkStep U_f U_b) n Φ]
    abel

private lemma scalarWalkStep_mono {φ₁ φ₂ : (Fin 4 → ℤ) → ℝ}
    (h : ∀ y : Fin 4 → ℤ, φ₁ y ≤ φ₂ y) (x : Fin 4 → ℤ) :
    scalarWalkStep φ₁ x ≤ scalarWalkStep φ₂ x := by
  unfold scalarWalkStep
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Finset.sum_le_sum fun μ _ ↦ add_le_add (h (x + eZ4 μ)) (h (x - eZ4 μ))

private lemma kato_covWalk_one_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U_f U_b : (Fin 4 → ℤ) → Fin 4 → (E →ₗ[ℝ] E)}
    (hUf : ∀ (x : Fin 4 → ℤ) (μ : Fin 4) (v : E), ‖U_f x μ v‖ ≤ ‖v‖)
    (hUb : ∀ (x : Fin 4 → ℤ) (μ : Fin 4) (v : E), ‖U_b x μ v‖ ≤ ‖v‖)
    (Φ : (Fin 4 → ℤ) → E) (x : Fin 4 → ℤ) :
    ‖covWalkStep U_f U_b Φ x‖ ≤ scalarWalkStep (fun y ↦ ‖Φ y‖) x := by
  unfold covWalkStep scalarWalkStep
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
  exact (norm_add_le _ _).trans (add_le_add (hUf x μ _) (hUb (x - eZ4 μ) μ _))

/-- **`CKDF1a` (`kato_covWalk_iter_norm_le_scalarWalk_iter`).** Lattice Kato diamagnetic walk
    inequality: for every contractive/isometric connection `(U_f, U_b)` (`‖U_f x μ v‖ ≤ ‖v‖`,
    `‖U_b x μ v‖ ≤ ‖v‖`), every walk length `n : ℕ`, and every field `Φ`,
    `‖(W_U^[n] Φ)(x)‖ ≤ (W_scalar^[n] ‖Φ‖)(x)` with zero small-field or gauge-fixing premise. -/
theorem kato_covWalk_iter_norm_le_scalarWalk_iter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U_f U_b : (Fin 4 → ℤ) → Fin 4 → (E →ₗ[ℝ] E)}
    (hUf : ∀ (x : Fin 4 → ℤ) (μ : Fin 4) (v : E), ‖U_f x μ v‖ ≤ ‖v‖)
    (hUb : ∀ (x : Fin 4 → ℤ) (μ : Fin 4) (v : E), ‖U_b x μ v‖ ≤ ‖v‖)
    (n : ℕ) (Φ : (Fin 4 → ℤ) → E) (x : Fin 4 → ℤ) :
    ‖((covWalkStep U_f U_b)^[n] Φ) x‖ ≤ (scalarWalkStep^[n] (fun y ↦ ‖Φ y‖)) x := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (kato_covWalk_one_step hUf hUb ((covWalkStep U_f U_b)^[m] Φ) x).trans
      (scalarWalkStep_mono ih x)

/-- **`CKDF1a` (`kato_covGreenTrunc_norm_le_scalarGreenTrunc`).** Pointwise lattice Kato
    diamagnetic Green inequality: `‖G_{U, K}(Φ)(x)‖ ≤ G_{scalar, K}(‖Φ‖)(x)` for all `K : ℕ` and
    all contractive/isometric parallel transports `(U_f, U_b)`. -/
theorem kato_covGreenTrunc_norm_le_scalarGreenTrunc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U_f U_b : (Fin 4 → ℤ) → Fin 4 → (E →ₗ[ℝ] E)}
    (hUf : ∀ (x : Fin 4 → ℤ) (μ : Fin 4) (v : E), ‖U_f x μ v‖ ≤ ‖v‖)
    (hUb : ∀ (x : Fin 4 → ℤ) (μ : Fin 4) (v : E), ‖U_b x μ v‖ ≤ ‖v‖)
    (K : ℕ) (Φ : (Fin 4 → ℤ) → E) (x : Fin 4 → ℤ) :
    ‖covGreenTrunc U_f U_b K Φ x‖ ≤ scalarGreenTrunc K (fun y ↦ ‖Φ y‖) x := by
  unfold covGreenTrunc scalarGreenTrunc
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun n _ ↦ kato_covWalk_iter_norm_le_scalarWalk_iter hUf hUb n Φ x)

/-- Gauge-covariant tent gradient inner product `(∇χ) · (∇_U Φ)` using zero bare `A`. -/
def covTentGradCoupling {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_f U_b : (Fin 4 → ℤ) → Fin 4 → (E →ₗ[ℝ] E))
    (χ : (Fin 4 → ℤ) → ℝ) (Φ : (Fin 4 → ℤ) → E) (x : Fin 4 → ℤ) : E :=
  ∑ μ : Fin 4,
    ((χ x - χ (x + eZ4 μ)) • (U_f x μ (Φ (x + eZ4 μ)) - Φ x) +
      (χ x - χ (x - eZ4 μ)) • (U_b (x - eZ4 μ) μ (Φ (x - eZ4 μ)) - Φ x))

/-- **`CKDF1b` (`covLapZ4_smul_tent_commutator`).** Exact bare-`A`-free covariant tent commutator:
    `(-Δ_U)(χ • Φ)(x) = χ(x) • (-Δ_U Φ)(x) + (-Δ_{ℤ⁴} χ)(x) • Φ(x) + covTentGradCoupling χ Φ x`,
    and the commutator vanishes wherever `χ` is locally constant across nearest neighbors. -/
theorem covLapZ4_smul_tent_commutator {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_f U_b : (Fin 4 → ℤ) → Fin 4 → (E →ₗ[ℝ] E))
    (χ : (Fin 4 → ℤ) → ℝ) (Φ : (Fin 4 → ℤ) → E) (x : Fin 4 → ℤ) :
    covLapZ4 U_f U_b (fun y ↦ χ y • Φ y) x =
      χ x • covLapZ4 U_f U_b Φ x + scalarLapZ4 χ x • Φ x +
        covTentGradCoupling U_f U_b χ Φ x ∧
    ((∀ μ : Fin 4, χ (x + eZ4 μ) = χ x ∧ χ (x - eZ4 μ) = χ x) →
      covLapZ4 U_f U_b (fun y ↦ χ y • Φ y) x = χ x • covLapZ4 U_f U_b Φ x) := by
  have hid : covLapZ4 U_f U_b (fun y ↦ χ y • Φ y) x =
      χ x • covLapZ4 U_f U_b Φ x + scalarLapZ4 χ x • Φ x +
        covTentGradCoupling U_f U_b χ Φ x := by
    unfold covLapZ4 scalarLapZ4 covTentGradCoupling
    rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [map_smul]
    module
  refine ⟨hid, fun hloc ↦ ?_⟩
  rw [hid]
  have hlap0 : scalarLapZ4 χ x = 0 := by
    unfold scalarLapZ4
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [(hloc μ).1, (hloc μ).2]
    ring
  have hgrad0 : covTentGradCoupling U_f U_b χ Φ x = 0 := by
    unfold covTentGradCoupling
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [(hloc μ).1, (hloc μ).2, sub_self, zero_smul, zero_smul, add_zero]
  rw [hlap0, zero_smul, add_zero, hgrad0, add_zero]

private lemma sum_range_sub_left (g : ℕ → ℝ) (R : ℕ) :
    ∑ k ∈ Finset.range R, (g k - g (k + 1)) = g 0 - g R := by
  induction R with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_range_sub_right (g : ℕ → ℝ) (R : ℕ) :
    ∑ k ∈ Finset.range R, (g (k + 1) - g k) = g R - g 0 := by
  induction R with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **`CKDF1c` (`stokes_constant_plaquette_circulation_lower_bound`).** 2D discrete Stokes
    obstruction on bare `A` (`DOSSIER_I` §3.1): if a 1-form `(A₀, A₁)` has constant plaquette curl
    `θ_M` across `{0..R-1}²` (`R ≥ 1`) and `|A|` is bounded by `B` along the four boundary edges,
    then `(R : ℝ) * |θ_M| / 4 ≤ B`. In particular, as `R → ∞` at fixed `θ_M ≠ 0`, no gauge can
    keep bare `‖A‖_∞ = O(1)`. -/
theorem stokes_constant_plaquette_circulation_lower_bound
    (A₀ A₁ : ℕ → ℕ → ℝ) {R : ℕ} (hR : 1 ≤ R) (θ_M B : ℝ)
    (hcurl : ∀ i ∈ Finset.range R, ∀ j ∈ Finset.range R,
      A₀ i j + A₁ (i + 1) j - A₀ i (j + 1) - A₁ i j = θ_M)
    (hbd₀ : ∀ i ∈ Finset.range R, |A₀ i 0| ≤ B ∧ |A₀ i R| ≤ B)
    (hbd₁ : ∀ j ∈ Finset.range R, |A₁ 0 j| ≤ B ∧ |A₁ R j| ≤ B) :
    (R : ℝ) * |θ_M| / 4 ≤ B := by
  have hflux : (∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R,
      (A₀ i j + A₁ (i + 1) j - A₀ i (j + 1) - A₁ i j)) = (R : ℝ) ^ 2 * θ_M := by
    have hinner : ∀ i ∈ Finset.range R,
        (∑ j ∈ Finset.range R, (A₀ i j + A₁ (i + 1) j - A₀ i (j + 1) - A₁ i j)) =
          (R : ℝ) * θ_M := by
      intro i hi
      rw [Finset.sum_congr rfl fun j hj ↦ hcurl i hi j hj, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have htel : (∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R,
      (A₀ i j + A₁ (i + 1) j - A₀ i (j + 1) - A₁ i j)) =
      (∑ i ∈ Finset.range R, (A₀ i 0 - A₀ i R)) +
        ∑ j ∈ Finset.range R, (A₁ R j - A₁ 0 j) := by
    have hsplit : ∀ i j : ℕ,
        A₀ i j + A₁ (i + 1) j - A₀ i (j + 1) - A₁ i j =
          (A₀ i j - A₀ i (j + 1)) + (A₁ (i + 1) j - A₁ i j) := fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ sum_range_sub_left (fun j ↦ A₀ i j) R
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ sum_range_sub_right (fun i ↦ A₁ i j) R
  have habs_circ : |(R : ℝ) ^ 2 * θ_M| ≤ 4 * (R : ℝ) * B := by
    rw [← hflux, htel]
    have h1 : |∑ i ∈ Finset.range R, (A₀ i 0 - A₀ i R)| ≤ (R : ℝ) * (2 * B) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : (∑ i ∈ Finset.range R, |A₀ i 0 - A₀ i R|) ≤
          ∑ _i ∈ Finset.range R, (2 * B) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have htri := abs_sub (A₀ i 0) (A₀ i R)
        linarith [(hbd₀ i hi).1, (hbd₀ i hi).2]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
      exact hle
    have h2 : |∑ j ∈ Finset.range R, (A₁ R j - A₁ 0 j)| ≤ (R : ℝ) * (2 * B) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : (∑ j ∈ Finset.range R, |A₁ R j - A₁ 0 j|) ≤
          ∑ _j ∈ Finset.range R, (2 * B) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have htri := abs_sub (A₁ R j) (A₁ 0 j)
        linarith [(hbd₁ j hj).1, (hbd₁ j hj).2]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
      exact hle
    have htri := abs_add_le
      (∑ i ∈ Finset.range R, (A₀ i 0 - A₀ i R))
      (∑ j ∈ Finset.range R, (A₁ R j - A₁ 0 j))
    linarith
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [abs_mul, abs_pow, abs_of_pos hR_pos] at habs_circ
  nlinarith

/-! ## Section 2 (`CKDF2` / `MO-GI1`): Subset `condExpSub` Interior Gauge-Invariance Closure -/

/-- Site `z : Site4D N` lies strictly in the interior of `B : Finset (Link4D N)` when all `8`
    forward and backward links incident to `z` belong to `B`. -/
def IsSubpatchInteriorSite4D {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    (B : Finset (Link4D N)) (z : Site4D N) : Prop :=
  ∀ μ : Fin 4, ((z, μ) : Link4D N) ∈ B ∧
    ((z - Function.update (0 : Site4D N) μ 1, μ) : Link4D N) ∈ B

/-- Specialization of `IsSubpatchInteriorSite4D` to `dressedCubePatch4D m x₀` (matching `GIKL1`). -/
def IsInteriorPatchSite4D {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    (m : ℕ) (x₀ z : Site4D N) : Prop :=
  IsSubpatchInteriorSite4D (dressedCubePatch4D m x₀) z

/-- Observable `g : (B → G) → ℝ` is invariant under every gauge transformation supported on
    `IsSubpatchInteriorSite4D B`. -/
def IsSubpatchInteriorGaugeInvariant {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] {G : Type*} [Group G]
    (B : Finset (Link4D N)) (g : (B → G) → ℝ) : Prop :=
  ∀ (γ : Site4D N → G), (∀ z : Site4D N, ¬ IsSubpatchInteriorSite4D B z → γ z = 1) →
    ∀ (ω : Link4D N → G) (τ : B → G),
      g (fun b ↦ (gaugeTransform4D γ (patchUpdate ω τ)) b.1) = g τ

/-- Specialization of `IsSubpatchInteriorGaugeInvariant` to `dressedCubePatch4D m x₀`
    (matching `GIKL1` byte-for-byte in semantics). -/
def IsInteriorPatchGaugeInvariant {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] {G : Type*} [Group G]
    (m : ℕ) (x₀ : Site4D N) (g : (dressedCubePatch4D m x₀ → G) → ℝ) : Prop :=
  IsSubpatchInteriorGaugeInvariant (dressedCubePatch4D m x₀) g

private def mulLeftRightEquiv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (a b : G) : G ≃ᵐ G where
  toFun g := a * g * b
  invFun g := a⁻¹ * g * b⁻¹
  left_inv g := by group
  right_inv g := by group
  measurable_toFun := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  measurable_invFun := ((continuous_const.mul continuous_id).mul continuous_const).measurable

private lemma measurePreserving_mulLeftRight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (a b : G) :
    MeasurePreserving (mulLeftRightEquiv a b) (probHaar G) (probHaar G) := by
  have hL : MeasurePreserving (fun g : G ↦ a * g) (probHaar G) (probHaar G) :=
    ⟨(continuous_const.mul continuous_id).measurable, probHaar_mul_left G a⟩
  have hR : MeasurePreserving (fun g : G ↦ g * b) (probHaar G) (probHaar G) :=
    ⟨(continuous_id.mul continuous_const).measurable, probHaar_mul_right G b⟩
  exact hR.comp hL

private def piMulLeftRightEquiv {I : Type*}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (L R : I → G) : (I → G) ≃ᵐ (I → G) :=
  MeasurableEquiv.piCongrRight fun i ↦ mulLeftRightEquiv (L i) (R i)

private lemma measurePreserving_piMulLeftRight {I : Type*} [Fintype I]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (L R : I → G) :
    MeasurePreserving (piMulLeftRightEquiv L R)
      (Measure.conf (probHaar G)) (Measure.conf (probHaar G)) := by
  have hmp := MeasureTheory.measurePreserving_pi
    (fun _ : I ↦ probHaar G) (fun _ : I ↦ probHaar G)
    (fun i ↦ measurePreserving_mulLeftRight (L i) (R i))
  convert hmp using 1
  ext a i
  rfl

/-- **`MO-GI1a` (`isGaugeInvariantObs_condExpSub`).** Subset conditional expectation
    `condExpSub (probHaar G) W A f` preserves global `IsGaugeInvariantObs` for **every** finite
    link subset `A : Finset (Link4D N)` (even when plaquettes cross `∂A`). -/
theorem isGaugeInvariantObs_condExpSub {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {W : (Link4D N → G) → ℝ} (hW : IsGaugeInvariantObs W)
    (A : Finset (Link4D N)) {f : (Link4D N → G) → ℝ} (hf : IsGaugeInvariantObs f) :
    IsGaugeInvariantObs (condExpSub (probHaar G) W A f) := by
  intro γ U
  let L : A → G := fun a ↦ γ a.1.1
  let R : A → G := fun a ↦ (γ (shiftSite4D a.1.1 a.1.2))⁻¹
  let eA := piMulLeftRightEquiv L R
  have hmp := measurePreserving_piMulLeftRight L R
  have hpu : ∀ σ : A → G,
      patchUpdate (gaugeTransform4D γ U) (eA σ) = gaugeTransform4D γ (patchUpdate U σ) := by
    intro σ
    funext e
    by_cases he : e ∈ A
    · simp only [patchUpdate, he, ↓reduceDIte, gaugeTransform4D]
      rfl
    · simp [patchUpdate, he, gaugeTransform4D]
  unfold condExpSub
  rw [← hmp.integral_comp' (fun τ : A → G ↦
        W (patchUpdate (gaugeTransform4D γ U) τ) * f (patchUpdate (gaugeTransform4D γ U) τ)),
      ← hmp.integral_comp' (fun τ : A → G ↦ W (patchUpdate (gaugeTransform4D γ U) τ))]
  congr 1
  · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
    change W (patchUpdate (gaugeTransform4D γ U) (eA σ)) *
        f (patchUpdate (gaugeTransform4D γ U) (eA σ)) =
      W (patchUpdate U σ) * f (patchUpdate U σ)
    rw [hpu σ, hW γ, hf γ]
  · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
    change W (patchUpdate (gaugeTransform4D γ U) (eA σ)) = W (patchUpdate U σ)
    rw [hpu σ, hW γ]

/-- **`MO-GI1b` (`condExpSub_preserves_isInteriorPatchGaugeInvariant`).** Zero-interface-leakage
    subset closure (`DOSSIER_I` §4.2): for `B = dressedCubePatch4D m x₀` and **every** sub-patch
    `A : Finset B` (including interface sites `z ∈ ∂A ∩ int(B)`), if `W_B` and `g` satisfy
    `IsInteriorPatchGaugeInvariant m x₀`, then `condExpSub (probHaar G) W_B A g` also satisfies
    `IsInteriorPatchGaugeInvariant m x₀`. -/
theorem condExpSub_preserves_isInteriorPatchGaugeInvariant
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (m : ℕ) (x₀ : Site4D N)
    {W_B : (dressedCubePatch4D m x₀ → G) → ℝ} (hW : IsInteriorPatchGaugeInvariant m x₀ W_B)
    (A : Finset (dressedCubePatch4D m x₀))
    {g : (dressedCubePatch4D m x₀ → G) → ℝ} (hg : IsInteriorPatchGaugeInvariant m x₀ g) :
    IsInteriorPatchGaugeInvariant m x₀ (condExpSub (probHaar G) W_B A g) := by
  intro γ hγ ω τ
  let L : A → G := fun a ↦ γ a.1.1.1
  let R : A → G := fun a ↦ (γ (shiftSite4D a.1.1.1 a.1.1.2))⁻¹
  let eA := piMulLeftRightEquiv L R
  have hmp := measurePreserving_piMulLeftRight L R
  let τ' : dressedCubePatch4D m x₀ → G :=
    fun b ↦ (gaugeTransform4D γ (patchUpdate ω τ)) b.1
  have hpu : ∀ σ : A → G,
      patchUpdate τ' (eA σ) =
        fun b : dressedCubePatch4D m x₀ ↦
          (gaugeTransform4D γ (patchUpdate ω (patchUpdate τ σ))) b.1 := by
    intro σ
    funext b
    by_cases hb : b ∈ A
    · simp only [patchUpdate, hb, ↓reduceDIte, gaugeTransform4D, b.2]
      rfl
    · simp only [patchUpdate, hb, ↓reduceDIte, τ', gaugeTransform4D, b.2]
  change condExpSub (probHaar G) W_B A g τ' = condExpSub (probHaar G) W_B A g τ
  unfold condExpSub
  rw [← hmp.integral_comp' (fun σ : A → G ↦ W_B (patchUpdate τ' σ) * g (patchUpdate τ' σ)),
      ← hmp.integral_comp' (fun σ : A → G ↦ W_B (patchUpdate τ' σ))]
  have hW_eq : ∀ σ : A → G, W_B (patchUpdate τ' (eA σ)) = W_B (patchUpdate τ σ) := by
    intro σ
    rw [hpu σ, hW γ hγ ω (patchUpdate τ σ)]
  have hg_eq : ∀ σ : A → G, g (patchUpdate τ' (eA σ)) = g (patchUpdate τ σ) := by
    intro σ
    rw [hpu σ, hg γ hγ ω (patchUpdate τ σ)]
  congr 1
  · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
    change W_B (patchUpdate τ' (eA σ)) * g (patchUpdate τ' (eA σ)) =
      W_B (patchUpdate τ σ) * g (patchUpdate τ σ)
    rw [hW_eq σ, hg_eq σ]
  · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
    change W_B (patchUpdate τ' (eA σ)) = W_B (patchUpdate τ σ)
    rw [hW_eq σ]

private lemma shiftSite4D_sub_single_eq_local {N : Fin 4 → ℕ} (y : Site4D N) (μ : Fin 4) :
    shiftSite4D y μ - Function.update (0 : Site4D N) μ 1 = y := by
  funext ρ
  by_cases hρ : ρ = μ
  · subst hρ; simp [shiftSite4D]
  · simp [shiftSite4D, hρ]

/-- **`MO-GI1c` (`slice_isSubpatchInteriorGaugeInvariant`).** Whenever `A ⊆ B` (`hAB : A ⊆ B`) and
    `g : (B → G) → ℝ` satisfies `IsSubpatchInteriorGaugeInvariant B g`, freezing `B \ A` at any
    `τ : B → G` produces a sub-patch observable on `A → G` satisfying
    `IsSubpatchInteriorGaugeInvariant A`. Together with `MO-GI1b`, this keeps both `g` and
    `E_{A_j} g` strictly inside the interior-gauge-invariant subspace on every sub-slab! -/
theorem slice_isSubpatchInteriorGaugeInvariant {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {G : Type*} [Group G] {A B : Finset (Link4D N)} (hAB : A ⊆ B)
    {g : (B → G) → ℝ} (hg : IsSubpatchInteriorGaugeInvariant B g) (τ : B → G) :
    IsSubpatchInteriorGaugeInvariant A
      (fun σ : A → G ↦ g (fun b : B ↦ if ha : b.1 ∈ A then σ ⟨b.1, ha⟩ else τ b)) := by
  intro γ hγA ω σ
  have hγB : ∀ z : Site4D N, ¬ IsSubpatchInteriorSite4D B z → γ z = 1 := by
    intro z hzB
    refine hγA z fun hzA ↦ hzB fun μ ↦ ?_
    exact ⟨hAB (hzA μ).1, hAB (hzA μ).2⟩
  let τ_lift : B → G := fun b ↦ if ha : b.1 ∈ A then σ ⟨b.1, ha⟩ else τ b
  have hmatch : (fun b : B ↦
      if ha : b.1 ∈ A then (gaugeTransform4D γ (patchUpdate ω σ)) b.1 else τ b) =
      fun b : B ↦ (gaugeTransform4D γ (patchUpdate ω τ_lift)) b.1 := by
    funext b
    by_cases ha : b.1 ∈ A
    · have hpu_b : patchUpdate ω σ b.1 = σ ⟨b.1, ha⟩ := by simp [patchUpdate, ha]
      have htl_b : patchUpdate ω τ_lift b.1 = σ ⟨b.1, ha⟩ := by
        simp [patchUpdate, b.2, τ_lift, ha]
      simp only [ha, ↓reduceDIte, gaugeTransform4D]
      rw [hpu_b, htl_b]
    · simp only [ha, ↓reduceDIte, gaugeTransform4D, patchUpdate, b.2, τ_lift]
      have hy_not : ¬ IsSubpatchInteriorSite4D A b.1.1 := fun hint ↦ ha (hint b.1.2).1
      have hsh_not : ¬ IsSubpatchInteriorSite4D A (shiftSite4D b.1.1 b.1.2) := by
        intro hint
        have hback := (hint b.1.2).2
        rw [shiftSite4D_sub_single_eq_local b.1.1 b.1.2] at hback
        exact ha hback
      rw [hγA b.1.1 hy_not, hγA _ hsh_not, inv_one, one_mul, mul_one]
  dsimp only
  rw [hmatch, hg γ hγB ω τ_lift]

/-! ## Section 3 (`CKDF3` / `MO-GI2`): Pure-`L²` Law of Total Variance & Friedrichs Bound -/

private lemma measurable_patchUpdate_local {S G : Type*} [DecidableEq S] [MeasurableSpace G]
    {B : Finset S} (ω : S → G) :
    Measurable (fun τ : B → G ↦ patchUpdate ω τ) := by
  rw [measurable_pi_iff]
  intro s
  unfold patchUpdate
  by_cases hs : s ∈ B
  · simp only [hs, ↓reduceDIte]
    exact measurable_pi_apply (⟨s, hs⟩ : B)
  · simp only [hs, ↓reduceDIte]
    exact measurable_const

private lemma measurable_patchUpdate_joint_local {S G : Type*} [DecidableEq S] [MeasurableSpace G]
    (B : Finset S) :
    Measurable (fun p : (S → G) × (B → G) ↦ patchUpdate p.1 p.2) := by
  rw [measurable_pi_iff]
  intro s
  unfold patchUpdate
  by_cases hs : s ∈ B
  · simp only [hs, ↓reduceDIte]
    exact (measurable_pi_apply (⟨s, hs⟩ : B)).comp measurable_snd
  · simp only [hs, ↓reduceDIte]
    exact (measurable_pi_apply s).comp measurable_fst

private lemma patchUpdate_idem_local {S G : Type*} [DecidableEq S] {B : Finset S}
    (ω : S → G) (τ₁ τ₂ : B → G) :
    patchUpdate (patchUpdate ω τ₁) τ₂ = patchUpdate ω τ₂ := by
  funext s
  unfold patchUpdate
  by_cases hs : s ∈ B <;> simp [hs]

private lemma weight_patchUpdate_local {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) (ω : S → G) :
    Measure.Weight (fun τ : B → G ↦ W (patchUpdate ω τ)) m M :=
  ⟨hW.meas.comp (measurable_patchUpdate_local ω), hW.mpos, fun _ ↦ hW.lo _, fun _ ↦ hW.hi _⟩

private lemma obs_patchUpdate_local {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf)
    (B : Finset S) (ω : S → G) :
    Measure.Obs (fun τ : B → G ↦ f (patchUpdate ω τ)) Kf :=
  ⟨hf.meas.comp (measurable_patchUpdate_local ω), fun _ ↦ hf.bd _⟩

/-- Bounded-observable preservation of `condExpSub`. -/
theorem obs_condExpSub_export {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.Obs (condExpSub μ W B f) Kf := by
  have hjW : Measurable (fun p : (S → G) × (B → G) ↦ W (patchUpdate p.1 p.2)) :=
    hW.meas.comp (measurable_patchUpdate_joint_local B)
  have hjf : Measurable (fun p : (S → G) × (B → G) ↦ f (patchUpdate p.1 p.2)) :=
    hf.meas.comp (measurable_patchUpdate_joint_local B)
  have hnum_m : Measurable (fun ω : S → G ↦
      ∫ τ : B → G, W (patchUpdate ω τ) * f (patchUpdate ω τ) ∂(Measure.conf μ)) :=
    ((hjW.mul hjf).stronglyMeasurable.integral_prod_right').measurable
  have hden_m : Measurable (fun ω : S → G ↦
      ∫ τ : B → G, W (patchUpdate ω τ) ∂(Measure.conf μ)) :=
    (hjW.stronglyMeasurable.integral_prod_right').measurable
  refine ⟨hnum_m.div hden_m, fun ω ↦ ?_⟩
  change |Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
      (fun τ : B → G ↦ f (patchUpdate ω τ))| ≤ Kf
  exact Measure.abs_gibbs_le (μ := μ) (weight_patchUpdate_local hW B ω)
    (obs_patchUpdate_local hf B ω) Kf (fun _ ↦ hf.bd _)

private lemma gibbs_condExpSub_local {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.gibbs μ W (condExpSub μ W B f) = Measure.gibbs μ W f := by
  obtain ⟨g₀⟩ : Nonempty G := inferInstance
  unfold Measure.gibbs
  congr 1
  let P : S → Prop := fun s ↦ s ∈ B
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S ↦ G) P
  let μB : Measure (Subtype P → G) := Measure.conf μ
  let μBc : Measure (Subtype (fun s ↦ ¬ P s) → G) :=
    @Measure.pi (Subtype (fun s ↦ ¬ P s)) (fun _ ↦ G)
      (Subtype.fintype (fun s ↦ ¬ P s)) _ (fun _ ↦ μ)
  have : IsProbabilityMeasure μBc :=
    @Measure.pi.instIsProbabilityMeasure (Subtype (fun s ↦ ¬ P s)) (fun _ ↦ G)
      (Subtype.fintype (fun s ↦ ¬ P s)) _ (fun _ ↦ μ) _
  have hμB_eq : (@Measure.pi (Subtype P) (fun _ ↦ G)
      (Subtype.fintype P) _ (fun _ ↦ μ)) = μB := by
    unfold μB Measure.conf
    congr 1
    exact Subsingleton.elim _ _
  have hmp : MeasurePreserving me.symm (μB.prod μBc) (Measure.conf μ) := by
    rw [← hμB_eq]
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : S ↦ μ) P).symm
  let baseCfg : (Subtype (fun s ↦ ¬ P s) → G) → (S → G) :=
    fun η s ↦ if hs : s ∈ B then g₀ else η ⟨s, hs⟩
  have hsymm_eq : ∀ p : (B → G) × (Subtype (fun s ↦ ¬ P s) → G),
      me.symm p = patchUpdate (baseCfg p.2) p.1 := by
    rintro ⟨τ, η⟩
    funext s
    by_cases hs : s ∈ B
    · simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchUpdate, P, hs]
    · simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchUpdate, baseCfg, P, hs]
  have hces := obs_condExpSub_export μ hW B hf
  have hintL : Integrable (fun ω ↦ W ω * condExpSub μ W B f ω) (Measure.conf μ) :=
    Measure.integrable_W_mul (μ := μ) hW hces
  have hintR : Integrable (fun ω ↦ W ω * f ω) (Measure.conf μ) :=
    Measure.integrable_W_mul (μ := μ) hW hf
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map]
  have hintL_p : Integrable (fun p : (B → G) × (Subtype (fun s ↦ ¬ P s) → G) ↦
      W (me.symm p) * condExpSub μ W B f (me.symm p)) (μB.prod μBc) := by
    change Integrable ((fun ω ↦ W ω * condExpSub μ W B f ω) ∘ me.symm) (μB.prod μBc)
    rwa [← me.symm.measurableEmbedding.integrable_map_iff, hmp.map_eq]
  have hintR_p : Integrable (fun p : (B → G) × (Subtype (fun s ↦ ¬ P s) → G) ↦
      W (me.symm p) * f (me.symm p)) (μB.prod μBc) := by
    change Integrable ((fun ω ↦ W ω * f ω) ∘ me.symm) (μB.prod μBc)
    rwa [← me.symm.measurableEmbedding.integrable_map_iff, hmp.map_eq]
  rw [MeasureTheory.integral_prod_symm _ hintL_p, MeasureTheory.integral_prod_symm _ hintR_p]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  have hces_const : ∀ τ : B → G,
      condExpSub μ W B f (me.symm (τ, η)) = condExpSub μ W B f (baseCfg η) := by
    intro τ
    rw [hsymm_eq (τ, η)]
    unfold condExpSub
    simp_rw [patchUpdate_idem_local (baseCfg η) τ]
  simp_rw [hces_const, hsymm_eq]
  rw [MeasureTheory.integral_mul_const]
  unfold condExpSub
  have hZpos : 0 < ∫ τ : B → G, W (patchUpdate (baseCfg η) τ) ∂(Measure.conf μ) :=
    Measure.integral_W_pos (μ := μ) (weight_patchUpdate_local hW B (baseCfg η))
  exact mul_div_cancel₀ _ hZpos.ne'

private lemma condExpSub_mul_of_patchUpdate_inv {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    (W : (S → G) → ℝ) (B : Finset S) (g h : (S → G) → ℝ)
    (hinv : ∀ (ω : S → G) (τ : B → G), h (patchUpdate ω τ) = h ω) (ω : S → G) :
    condExpSub μ W B (fun ω' ↦ g ω' * h ω') ω = condExpSub μ W B g ω * h ω := by
  unfold condExpSub
  have hpt : (fun τ : B → G ↦
      W (patchUpdate ω τ) * (g (patchUpdate ω τ) * h (patchUpdate ω τ))) =
      fun τ : B → G ↦ (W (patchUpdate ω τ) * g (patchUpdate ω τ)) * h ω := by
    funext τ
    rw [hinv ω τ]
    ring
  rw [hpt, MeasureTheory.integral_mul_const, mul_div_right_comm]

private lemma gibbs_fluctSub_mul_inv_eq_zero {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) {f h : (S → G) → ℝ} {Kf Kh : ℝ}
    (hf : Measure.Obs f Kf) (hh : Measure.Obs h Kh)
    (hinv : ∀ (ω : S → G) (τ : B → G), h (patchUpdate ω τ) = h ω) :
    Measure.gibbs μ W (fun ω ↦ (f ω - condExpSub μ W B f ω) * h ω) = 0 := by
  have hces := obs_condExpSub_export μ hW B hf
  have hsplit : (fun ω ↦ (f ω - condExpSub μ W B f ω) * h ω) =
      fun ω ↦ f ω * h ω - condExpSub μ W B f ω * h ω := by
    funext ω; ring
  have hpull : (fun ω ↦ condExpSub μ W B f ω * h ω) =
      condExpSub μ W B (fun ω' ↦ f ω' * h ω') := by
    funext ω
    exact (condExpSub_mul_of_patchUpdate_inv μ W B f h hinv ω).symm
  rw [hsplit, Measure.gibbs_sub (μ := μ) hW (obs_mul hf hh) (obs_mul hces hh),
    hpull, gibbs_condExpSub_local μ hW B (obs_mul hf hh), sub_self]

private lemma gibbs_add_local {S : Type*} [Fintype S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) :
    Measure.gibbs μ W (fun ω ↦ f ω + g ω) = Measure.gibbs μ W f + Measure.gibbs μ W g := by
  classical
  have hng : Measure.Obs (fun ω ↦ -g ω) Kg :=
    ⟨hg.meas.neg, fun ω ↦ by rw [abs_neg]; exact hg.bd ω⟩
  have h1 := Measure.gibbs_sub (μ := μ) hW hf hng
  have h2 := Measure.gibbs_sub (μ := μ) hW (obs_const (S := S) (G := G) 0) hg
  have h0 : Measure.gibbs μ W (fun _ ↦ (0 : ℝ)) = 0 := by unfold Measure.gibbs; simp
  rw [h0] at h2
  simp only [sub_neg_eq_add, zero_sub] at h1 h2
  linarith

private lemma gibbs_smul_local {S : Type*} [Fintype S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    (W : (S → G) → ℝ) (c : ℝ) (f : (S → G) → ℝ) :
    Measure.gibbs μ W (fun ω ↦ c * f ω) = c * Measure.gibbs μ W f := by
  unfold Measure.gibbs
  have hpt : (fun ω : S → G ↦ W ω * (c * f ω)) = fun ω ↦ c * (W ω * f ω) := by
    funext ω; ring
  rw [hpt, MeasureTheory.integral_const_mul, mul_div_assoc]

private lemma gibbsVar_nonneg_local {S : Type*} [Fintype S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    0 ≤ gibbsVar μ W f := by
  classical
  unfold gibbsVar
  have hdf := obs_sub hf (obs_const (Measure.gibbs μ W f))
  have hsq : (fun ω : S → G ↦ (f ω - Measure.gibbs μ W f) ^ 2) =
      fun ω ↦ (f ω - Measure.gibbs μ W f) * (f ω - Measure.gibbs μ W f) := by
    funext ω; ring
  rw [hsq]
  exact Measure.le_gibbs_of_le (μ := μ) hW (obs_mul hdf hdf) 0 fun ω ↦ mul_self_nonneg _

/-- **`CKDF3` (`gibbsVar_eq_condFluct_add_gibbsVar_condExpSub`).** Exact Law of Total Variance for
    `condExpSub`: `Var_W(f) = E_W[(f - E_B f)^2] + Var_W(E_B f)`. -/
theorem gibbsVar_eq_condFluct_add_gibbsVar_condExpSub
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    gibbsVar μ W f =
      Measure.gibbs μ W (fun ω ↦ (f ω - condExpSub μ W B f ω) ^ 2) +
        gibbsVar μ W (condExpSub μ W B f) := by
  set c := Measure.gibbs μ W f
  have hces := obs_condExpSub_export μ hW B hf
  have hmean : Measure.gibbs μ W (condExpSub μ W B f) = c :=
    gibbs_condExpSub_local μ hW B hf
  set u := fun ω : S → G ↦ f ω - condExpSub μ W B f ω
  set v := fun ω : S → G ↦ condExpSub μ W B f ω - c
  have hu : Measure.Obs u (Kf + Kf) := obs_sub hf hces
  have hv : Measure.Obs v (Kf + |c|) := obs_sub hces (obs_const c)
  have hvinv : ∀ (ω : S → G) (τ : B → G), v (patchUpdate ω τ) = v ω := by
    intro ω τ
    dsimp only [v]
    congr 1
    unfold condExpSub
    simp_rw [patchUpdate_idem_local ω τ]
  have horth : Measure.gibbs μ W (fun ω ↦ u ω * v ω) = 0 :=
    gibbs_fluctSub_mul_inv_eq_zero μ hW B hf hv hvinv
  have hpt : (fun ω : S → G ↦ (f ω - c) ^ 2) =
      fun ω ↦ (u ω * u ω + v ω * v ω) + 2 * (u ω * v ω) := by
    funext ω
    dsimp only [u, v]
    ring
  unfold gibbsVar
  rw [hmean]
  have hu2 : (fun ω : S → G ↦ u ω ^ 2) = fun ω ↦ u ω * u ω := by funext ω; ring
  have hv2 : (fun ω : S → G ↦ v ω ^ 2) = fun ω ↦ v ω * v ω := by funext ω; ring
  change Measure.gibbs μ W (fun ω ↦ (f ω - c) ^ 2) =
    Measure.gibbs μ W (fun ω ↦ u ω ^ 2) + Measure.gibbs μ W (fun ω ↦ v ω ^ 2)
  rw [hpt, hu2, hv2,
    gibbs_add_local μ hW (obs_add (obs_mul hu hu) (obs_mul hv hv))
      (obs_smul 2 (obs_mul hu hv)),
    gibbs_add_local μ hW (obs_mul hu hu) (obs_mul hv hv),
    gibbs_smul_local μ W 2, horth, mul_zero, add_zero]

/-- **`CKDF3` (`gibbsCov_condExpSub_self_right`).** Exact `L²` projection covariance identity:
    `Cov_W(E₁ f, E₂ (E₁ f)) = Var_W(E₂ (E₁ f))`. -/
theorem gibbsCov_condExpSub_self_right
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (A₁ A₂ : Finset S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    gibbsCov μ W (condExpSub μ W A₁ f) (condExpSub μ W A₂ (condExpSub μ W A₁ f)) =
      gibbsVar μ W (condExpSub μ W A₂ (condExpSub μ W A₁ f)) := by
  set u₁ := condExpSub μ W A₁ f
  set u₂ := condExpSub μ W A₂ u₁
  have hu₁ : Measure.Obs u₁ Kf := obs_condExpSub_export μ hW A₁ hf
  have hu₂ : Measure.Obs u₂ Kf := obs_condExpSub_export μ hW A₂ hu₁
  have hmean : Measure.gibbs μ W u₂ = Measure.gibbs μ W u₁ :=
    gibbs_condExpSub_local μ hW A₂ hu₁
  set c := Measure.gibbs μ W u₁
  set d := fun ω : S → G ↦ u₁ ω - u₂ ω
  set v := fun ω : S → G ↦ u₂ ω - c
  have hd : Measure.Obs d (Kf + Kf) := obs_sub hu₁ hu₂
  have hv : Measure.Obs v (Kf + |c|) := obs_sub hu₂ (obs_const c)
  have hvinv : ∀ (ω : S → G) (τ : A₂ → G), v (patchUpdate ω τ) = v ω := by
    intro ω τ
    dsimp only [v, u₂]
    congr 1
    unfold condExpSub
    simp_rw [patchUpdate_idem_local ω τ]
  have horth : Measure.gibbs μ W (fun ω ↦ d ω * v ω) = 0 :=
    gibbs_fluctSub_mul_inv_eq_zero μ hW A₂ hu₁ hv hvinv
  unfold gibbsCov gibbsVar
  rw [hmean]
  have hpt : (fun ω : S → G ↦ (u₁ ω - c) * (u₂ ω - c)) =
      fun ω ↦ v ω * v ω + d ω * v ω := by
    funext ω; dsimp only [d, v]; ring
  have hv2 : (fun ω : S → G ↦ (u₂ ω - c) ^ 2) = fun ω ↦ v ω * v ω := by
    funext ω; dsimp only [v]; ring
  change Measure.gibbs μ W (fun ω ↦ (u₁ ω - c) * (u₂ ω - c)) =
    Measure.gibbs μ W (fun ω ↦ (u₂ ω - c) ^ 2)
  rw [hpt, hv2, gibbs_add_local μ hW (obs_mul hv hv) (obs_mul hd hv), horth, add_zero]

/-- **`MO-GI2` (`asymmetric_friedrichs_condExpSub_var_le`).** Pure-`L²` asymmetric Friedrichs-angle
    conditional-variance bound (`W = 0`, zero Log-Sobolev entropy): whenever the correlation
    between `E₁ f` and `E₂ (E₁ f)` has cosine `≤ ε < 1`,
    `Var_W(f) ≤ E_W[(f - E₁ f)^2] + (1 / (1 - ε^2)) * E_W[(E₁ f - E₂ (E₁ f))^2]`. -/
theorem asymmetric_friedrichs_condExpSub_var_le
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (A₁ A₂ : Finset S) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf)
    (hmix : |gibbsCov μ W (condExpSub μ W A₁ f) (condExpSub μ W A₂ (condExpSub μ W A₁ f))| ≤
      ε * Real.sqrt (gibbsVar μ W (condExpSub μ W A₁ f) *
        gibbsVar μ W (condExpSub μ W A₂ (condExpSub μ W A₁ f)))) :
    gibbsVar μ W f ≤
      Measure.gibbs μ W (fun ω ↦ (f ω - condExpSub μ W A₁ f ω) ^ 2) +
        (1 / (1 - ε ^ 2)) * Measure.gibbs μ W (fun ω ↦
          (condExpSub μ W A₁ f ω - condExpSub μ W A₂ (condExpSub μ W A₁ f) ω) ^ 2) := by
  set u₁ := condExpSub μ W A₁ f
  set u₂ := condExpSub μ W A₂ u₁
  have hu₁ : Measure.Obs u₁ Kf := obs_condExpSub_export μ hW A₁ hf
  have hu₂ : Measure.Obs u₂ Kf := obs_condExpSub_export μ hW A₂ hu₁
  have hV₁ : 0 ≤ gibbsVar μ W u₁ := gibbsVar_nonneg_local μ hW hu₁
  have hV₂ : 0 ≤ gibbsVar μ W u₂ := gibbsVar_nonneg_local μ hW hu₂
  have hcov_eq := gibbsCov_condExpSub_self_right μ hW A₁ A₂ hf
  have hV₂_le_sqrt : gibbsVar μ W u₂ ≤
      ε * Real.sqrt (gibbsVar μ W u₁ * gibbsVar μ W u₂) :=
    calc gibbsVar μ W u₂
        = gibbsCov μ W u₁ u₂ := hcov_eq.symm
      _ ≤ |gibbsCov μ W u₁ u₂| := le_abs_self _
      _ ≤ ε * Real.sqrt (gibbsVar μ W u₁ * gibbsVar μ W u₂) := hmix
  have hV₂_le : gibbsVar μ W u₂ ≤ ε ^ 2 * gibbsVar μ W u₁ := by
    rcases eq_or_lt_of_le hV₂ with hzero | hpos
    · rw [← hzero]
      exact mul_nonneg (sq_nonneg ε) hV₁
    · have hsq := mul_self_le_mul_self hV₂ hV₂_le_sqrt
      have hprod_nn : 0 ≤ gibbsVar μ W u₁ * gibbsVar μ W u₂ := mul_nonneg hV₁ hV₂
      have hrhs : (ε * Real.sqrt (gibbsVar μ W u₁ * gibbsVar μ W u₂)) *
          (ε * Real.sqrt (gibbsVar μ W u₁ * gibbsVar μ W u₂)) =
          ε ^ 2 * gibbsVar μ W u₁ * gibbsVar μ W u₂ := by
        calc (ε * Real.sqrt (gibbsVar μ W u₁ * gibbsVar μ W u₂)) *
              (ε * Real.sqrt (gibbsVar μ W u₁ * gibbsVar μ W u₂))
            = ε ^ 2 * (Real.sqrt (gibbsVar μ W u₁ * gibbsVar μ W u₂) *
                Real.sqrt (gibbsVar μ W u₁ * gibbsVar μ W u₂)) := by ring
          _ = ε ^ 2 * (gibbsVar μ W u₁ * gibbsVar μ W u₂) := by
                rw [Real.mul_self_sqrt hprod_nn]
          _ = ε ^ 2 * gibbsVar μ W u₁ * gibbsVar μ W u₂ := by ring
      rw [hrhs] at hsq
      exact le_of_mul_le_mul_right hsq hpos
  have htot₁ := gibbsVar_eq_condFluct_add_gibbsVar_condExpSub μ hW A₁ hf
  have htot₂ := gibbsVar_eq_condFluct_add_gibbsVar_condExpSub μ hW A₂ hu₁
  have hden_pos : 0 < 1 - ε ^ 2 := by nlinarith
  have hsub_le : (1 - ε ^ 2) * gibbsVar μ W u₁ ≤
      Measure.gibbs μ W (fun ω ↦ (u₁ ω - u₂ ω) ^ 2) := by
    linarith
  have hdiv_le : gibbsVar μ W u₁ ≤
      (1 / (1 - ε ^ 2)) * Measure.gibbs μ W (fun ω ↦ (u₁ ω - u₂ ω) ^ 2) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hden_pos, mul_comm]
    exact hsub_le
  linarith

/-! ## Section 4 (`CKDF4` / `MO-GI3` & `MO-GI4`): `K`-Slab Doubling & Uniform Cube Gap -/

private lemma patchUpdate_update_left_mem_local {S G : Type*} [DecidableEq S] {B : Finset S}
    (ω : S → G) (τ : B → G) {s : S} (hs : s ∈ B) (x : G) :
    patchUpdate (Function.update ω s x) τ = patchUpdate ω τ := by
  funext r
  unfold patchUpdate
  by_cases hr : r ∈ B
  · simp [hr]
  · simp only [hr, ↓reduceDIte]
    have hrs : r ≠ s := fun h ↦ hr (h ▸ hs)
    rw [Function.update_of_ne hrs]

/-- **`MO-GI3a` (`gibbsFluctProj_condExpSub_eq_zero_of_mem`).** Overlap vanishing: for every
    `s ∈ A`, `E_A f` is already independent of coordinate `s`, so `(I - E_s)(E_A f) ≡ 0`. -/
theorem gibbsFluctProj_condExpSub_eq_zero_of_mem
    {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (A : Finset S) (f : (S → G) → ℝ) {s : S} (hs : s ∈ A) (ω : S → G) :
    gibbsFluctProj μ W s (condExpSub μ W A f) ω = 0 := by
  unfold gibbsFluctProj Measure.condExp
  have hconst : ∀ x : G, condExpSub μ W A f (Function.update ω s x) = condExpSub μ W A f ω := by
    intro x
    unfold condExpSub
    simp_rw [patchUpdate_update_left_mem_local ω _ hs x]
  simp_rw [hconst]
  have hupd_meas : Measurable (fun g : G ↦ Function.update ω s g) := by
    rw [measurable_pi_iff]
    intro r
    by_cases hrs : r = s
    · subst hrs
      have hid_eq : (fun g : G ↦ Function.update ω r g r) = fun g ↦ g := by
        funext g; exact Function.update_self r g ω
      rw [hid_eq]
      exact measurable_id'
    · simp [Function.update_of_ne hrs, measurable_const]
  have hint_W : MeasureTheory.Integrable (fun g : G ↦ W (Function.update ω s g)) μ :=
    (MeasureTheory.integrable_const M).mono'
      (hW.meas.comp hupd_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g ↦ by
        rw [Real.norm_eq_abs,
          abs_of_pos (lt_of_lt_of_le hW.mpos (hW.lo (Function.update ω s g)))]
        exact hW.hi (Function.update ω s g))
  have hz_pos : 0 < Measure.zsite μ W s ω := by
    unfold Measure.zsite
    have hm := MeasureTheory.integral_mono (MeasureTheory.integrable_const (μ := μ) m) hint_W
      (fun _ ↦ hW.lo _)
    simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hm
    exact lt_of_lt_of_le hW.mpos hm
  have hcond_one : ∫ a : G, Measure.cond μ W s ω a ∂μ = 1 := by
    unfold Measure.cond
    rw [MeasureTheory.integral_div]
    exact div_self hz_pos.ne'
  rw [MeasureTheory.integral_mul_const, hcond_one, one_mul, sub_self]

/-- **`MO-GI3b` (`disjoint_slab_dirichlet_partition_le`).** Because `(I - E_s)(E_A f) = 0` on
    `s ∈ A`, combining the `A`-Dirichlet sum of `f` with `(1 / (1 - ε^2))` times the `S \ A`
    Dirichlet sum of `f` bounds the sum by `(1 / (1 - ε^2)) * heatBathDirichlet μ W f` with
    **unit bulk factor** (zero factor-of-2 doubling loss). -/
theorem disjoint_slab_dirichlet_partition_le
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (A : Finset S) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    (∑ s ∈ A, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)) +
      (1 / (1 - ε ^ 2)) *
        (∑ s ∈ Finset.univ \ A, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)) ≤
      (1 / (1 - ε ^ 2)) * heatBathDirichlet μ W f := by
  have hd_nn : ∀ s : S, 0 ≤ Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2) := by
    intro s
    have hfp : Measure.Obs (gibbsFluctProj μ W s f) (Kf + Kf) :=
      obs_sub hf (Measure.condExp_obs (μ := μ) hW s hf)
    have hsq : (fun ω : S → G ↦ (gibbsFluctProj μ W s f ω) ^ 2) =
        fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W s f ω := by
      funext ω; ring
    rw [hsq]
    exact Measure.le_gibbs_of_le (μ := μ) hW (obs_mul hfp hfp) 0 fun ω ↦ mul_self_nonneg _
  have hsumA_nn : 0 ≤ ∑ s ∈ A, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2) :=
    Finset.sum_nonneg fun s _ ↦ hd_nn s
  have hden_pos : 0 < 1 - ε ^ 2 := by nlinarith
  have hge1 : 1 ≤ 1 / (1 - ε ^ 2) := by
    rw [le_div_iff₀ hden_pos, one_mul]
    nlinarith [sq_nonneg ε]
  have hpart : (∑ s ∈ A, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)) +
      (∑ s ∈ Finset.univ \ A, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)) =
      heatBathDirichlet μ W f := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ A)]
    rfl
  calc (∑ s ∈ A, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)) +
        (1 / (1 - ε ^ 2)) *
          (∑ s ∈ Finset.univ \ A, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2))
      ≤ (1 / (1 - ε ^ 2)) *
          (∑ s ∈ A, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)) +
        (1 / (1 - ε ^ 2)) *
          (∑ s ∈ Finset.univ \ A, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)) := by
          nlinarith
    _ = (1 / (1 - ε ^ 2)) * heatBathDirichlet μ W f := by
          rw [← mul_add, hpart]

/-- **`MO-GI3c` (`kSlab_averaged_poincare_doubling_step`).** `K`-slab averaged Martinelli–Olivieri
    doubling step without Log-Sobolev entropy: averaging `MO-GI2` + `MO-GI3b` across `K ≥ 1`
    overlapping slab splits `(A j, A' j)` yields
    `(((1 - ε^2) * Γ_sub - δ_mix) / (1 + C_collar / K)) * Var_W(f) ≤ heatBathDirichlet μ W f`. -/
theorem kSlab_averaged_poincare_doubling_step
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {K : ℕ} (hK : 1 ≤ K) (A A' : Fin K → Finset S)
    {Γ_sub ε C_collar δ_mix : ℝ} (hΓ : 0 < Γ_sub) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hC : 0 ≤ C_collar)
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf)
    (R_comm : Fin K → ℝ)
    (hpoinc₁ : ∀ j : Fin K,
      Γ_sub * Measure.gibbs μ W (fun ω ↦ (f ω - condExpSub μ W (A j) f ω) ^ 2) ≤
        ∑ s ∈ A j, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2))
    (hpoinc₂ : ∀ j : Fin K,
      Γ_sub * Measure.gibbs μ W (fun ω ↦
          (condExpSub μ W (A j) f ω -
            condExpSub μ W (A' j) (condExpSub μ W (A j) f) ω) ^ 2) ≤
        (∑ s ∈ Finset.univ \ A j, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)) +
          R_comm j)
    (hmix : ∀ j : Fin K,
      |gibbsCov μ W (condExpSub μ W (A j) f)
        (condExpSub μ W (A' j) (condExpSub μ W (A j) f))| ≤
      ε * Real.sqrt (gibbsVar μ W (condExpSub μ W (A j) f) *
        gibbsVar μ W (condExpSub μ W (A' j) (condExpSub μ W (A j) f))))
    (hcollar_avg : (∑ j : Fin K, R_comm j) ≤
      C_collar * heatBathDirichlet μ W f + (K : ℝ) * δ_mix * gibbsVar μ W f) :
    (((1 - ε ^ 2) * Γ_sub - δ_mix) / (1 + C_collar / (K : ℝ))) * gibbsVar μ W f ≤
      heatBathDirichlet μ W f := by
  have hden_pos : 0 < 1 - ε ^ 2 := by nlinarith
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hper_j : ∀ j : Fin K,
      (1 - ε ^ 2) * Γ_sub * gibbsVar μ W f ≤ heatBathDirichlet μ W f + R_comm j := by
    intro j
    have hfr := asymmetric_friedrichs_condExpSub_var_le μ hW (A j) (A' j) hε0 hε1 hf (hmix j)
    have hmul := mul_le_mul_of_nonneg_left hfr hΓ.le
    rw [mul_add, mul_left_comm Γ_sub (1 / (1 - ε ^ 2))] at hmul
    have hp1 := hpoinc₁ j
    have hp2 := mul_le_mul_of_nonneg_left (hpoinc₂ j) (one_div_nonneg.mpr hden_pos.le)
    rw [mul_add] at hp2
    have hpart := disjoint_slab_dirichlet_partition_le μ hW (A j) hε0 hε1 hf
    have hstep : Γ_sub * gibbsVar μ W f ≤
        (1 / (1 - ε ^ 2)) * heatBathDirichlet μ W f + (1 / (1 - ε ^ 2)) * R_comm j := by
      linarith
    have hscale := mul_le_mul_of_nonneg_left hstep hden_pos.le
    have hcancel : (1 - ε ^ 2) * (1 / (1 - ε ^ 2)) = 1 := mul_one_div_cancel hden_pos.ne'
    calc (1 - ε ^ 2) * Γ_sub * gibbsVar μ W f
        = (1 - ε ^ 2) * (Γ_sub * gibbsVar μ W f) := by ring
      _ ≤ (1 - ε ^ 2) *
            ((1 / (1 - ε ^ 2)) * heatBathDirichlet μ W f + (1 / (1 - ε ^ 2)) * R_comm j) := hscale
      _ = ((1 - ε ^ 2) * (1 / (1 - ε ^ 2))) * heatBathDirichlet μ W f +
            ((1 - ε ^ 2) * (1 / (1 - ε ^ 2))) * R_comm j := by ring
      _ = heatBathDirichlet μ W f + R_comm j := by rw [hcancel, one_mul, one_mul]
  have hsum_j : (K : ℝ) * ((1 - ε ^ 2) * Γ_sub * gibbsVar μ W f) ≤
      (K : ℝ) * heatBathDirichlet μ W f + ∑ j : Fin K, R_comm j := by
    have hs := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin K))) ↦ hper_j j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
    exact hs
  have hcomb : (K : ℝ) * (((1 - ε ^ 2) * Γ_sub - δ_mix) * gibbsVar μ W f) ≤
      ((K : ℝ) + C_collar) * heatBathDirichlet μ W f := by
    linarith
  have hdivK : ((1 - ε ^ 2) * Γ_sub - δ_mix) * gibbsVar μ W f ≤
      (1 + C_collar / (K : ℝ)) * heatBathDirichlet μ W f := by
    have h1 : (K : ℝ) * ((1 + C_collar / (K : ℝ)) * heatBathDirichlet μ W f) =
        ((K : ℝ) + C_collar) * heatBathDirichlet μ W f := by
      have hc : (K : ℝ) * (C_collar / (K : ℝ)) = C_collar := mul_div_cancel₀ C_collar hK_pos.ne'
      calc (K : ℝ) * ((1 + C_collar / (K : ℝ)) * heatBathDirichlet μ W f)
          = ((K : ℝ) + (K : ℝ) * (C_collar / (K : ℝ))) * heatBathDirichlet μ W f := by ring
        _ = ((K : ℝ) + C_collar) * heatBathDirichlet μ W f := by rw [hc]
    rw [← h1] at hcomb
    exact le_of_mul_le_mul_left hcomb hK_pos
  have hdenom1_pos : 0 < 1 + C_collar / (K : ℝ) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg hC hK_pos.le)
  rw [div_mul_eq_mul_div, div_le_iff₀ hdenom1_pos, mul_comm (heatBathDirichlet μ W f)]
  exact hdivK

private lemma weierstrass_partial_lower_bound {Γ η : ℕ → ℝ} {Γ₀ : ℝ}
    (hΓ₀ : 0 < Γ₀) (hbase : Γ₀ ≤ Γ 0)
    (hη_nn : ∀ k : ℕ, 0 ≤ η k)
    (hη_sum : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), η j) ≤ 1 / 2)
    (hstep : ∀ k : ℕ, (1 - η k) * Γ k ≤ Γ (k + 1)) (k : ℕ) :
    (1 - ∑ j ∈ Finset.range k, η j) * Γ₀ ≤ Γ k := by
  induction k with
  | zero => simpa using hbase
  | succ n ih =>
    have hS_nn : 0 ≤ ∑ j ∈ Finset.range n, η j := Finset.sum_nonneg fun j _ ↦ hη_nn j
    have hSn1 : (∑ j ∈ Finset.range (n + 1), η j) ≤ 1 / 2 := hη_sum n
    rw [Finset.sum_range_succ] at hSn1 ⊢
    have hηn_le1 : η n ≤ 1 := by linarith [hη_nn n]
    have hmul := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hηn_le1)
    have hweier : (1 - (∑ j ∈ Finset.range n, η j + η n)) * Γ₀ ≤
        (1 - η n) * ((1 - ∑ j ∈ Finset.range n, η j) * Γ₀) := by
      have hprod_nn : 0 ≤ (∑ j ∈ Finset.range n, η j) * η n * Γ₀ :=
        mul_nonneg (mul_nonneg hS_nn (hη_nn n)) hΓ₀.le
      nlinarith
    exact (hweier.trans hmul).trans (hstep n)

/-- **`MO-GI4a` (`weierstrass_dyadic_gap_lower_bound`).** Weierstrass infinite-product uniform
    spectral-gap lower bound: whenever `Γ₀ ≤ Γ 0`, `(1 - η k) * Γ k ≤ Γ (k + 1)`, `0 ≤ η k`, and
    `∑_{j ≤ k} η j ≤ 1 / 2`, every dyadic scale `k : ℕ` satisfies `(1 / 2) * Γ₀ ≤ Γ k`. -/
theorem weierstrass_dyadic_gap_lower_bound {Γ η : ℕ → ℝ} {Γ₀ : ℝ}
    (hΓ₀ : 0 < Γ₀) (hbase : Γ₀ ≤ Γ 0)
    (hη_nn : ∀ k : ℕ, 0 ≤ η k)
    (hη_sum : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), η j) ≤ 1 / 2)
    (hstep : ∀ k : ℕ, (1 - η k) * Γ k ≤ Γ (k + 1)) (k : ℕ) :
    (1 / 2 : ℝ) * Γ₀ ≤ Γ k := by
  have hpart := weierstrass_partial_lower_bound hΓ₀ hbase hη_nn hη_sum hstep k
  rcases k with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty, sub_zero, one_mul] at hpart
    linarith
  · have hSm := hη_sum m
    nlinarith

private lemma sum_geometric_quarter_half_le_half (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j) ≤ 1 / 2 := by
  have hident : (∑ j ∈ Finset.range n, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j) =
      (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
  linarith

/-- **`MO-GI4b` (`geometric_dyadic_gap_lower_bound`).** Geometric-defect specialization of
    `MO-GI4a`: if `0 ≤ η k ≤ (1 / 4) * (1 / 2)^k` at each dyadic doubling step `m_k = 2^k m₀`,
    then `(1 / 2) * Γ₀ ≤ Γ k` for all `k : ℕ`. -/
theorem geometric_dyadic_gap_lower_bound {Γ η : ℕ → ℝ} {Γ₀ : ℝ}
    (hΓ₀ : 0 < Γ₀) (hbase : Γ₀ ≤ Γ 0)
    (hη_nn : ∀ k : ℕ, 0 ≤ η k)
    (hη_geom : ∀ k : ℕ, η k ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k)
    (hstep : ∀ k : ℕ, (1 - η k) * Γ k ≤ Γ (k + 1)) (k : ℕ) :
    (1 / 2 : ℝ) * Γ₀ ≤ Γ k := by
  refine weierstrass_dyadic_gap_lower_bound hΓ₀ hbase hη_nn (fun m ↦ ?_) hstep k
  exact (Finset.sum_le_sum fun j _ ↦ hη_geom j).trans
    (sum_geometric_quarter_half_le_half (m + 1))

/-- **`MO-GI4c` (`exists_patch_side_satisfying_lemm_margin`).** Concrete 4D Lemm finite-size margin
    threshold matching `KHIC4c` / `GIKL3`: for any positive uniform patch gap `0 < Γ_inf` and any
    interaction range `r₀ : ℕ`, there exists `m_min ≥ 2` such that every `m ≥ m_min` with
    `Γ_inf ≤ Γ_patch m` satisfies `Γ_inf / 2 ≤ Γ_patch m - 4 * r₀ * (4 * (r₀ + 1)^8) / m`. -/
theorem exists_patch_side_satisfying_lemm_margin {Γ_inf : ℝ} (hΓ_inf : 0 < Γ_inf)
    (r₀ : ℕ) (Γ_patch : ℕ → ℝ) (hunif : ∀ m : ℕ, 2 ≤ m → Γ_inf ≤ Γ_patch m) :
    ∃ m_min : ℕ, 2 ≤ m_min ∧ ∀ m : ℕ, m_min ≤ m →
      Γ_inf / 2 ≤
        Γ_patch m - 4 * (r₀ : ℝ) * (4 * ((r₀ : ℝ) + 1) ^ 8) / (m : ℝ) := by
  let num : ℝ := 8 * (r₀ : ℝ) * (4 * ((r₀ : ℝ) + 1) ^ 8)
  let m_min : ℕ := Nat.ceil (num / Γ_inf) + 2
  refine ⟨m_min, by omega, fun m hm ↦ ?_⟩
  have hm2 : 2 ≤ m := le_trans (by omega : 2 ≤ m_min) hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hceil : num / Γ_inf ≤ (m : ℝ) := by
    calc num / Γ_inf ≤ (Nat.ceil (num / Γ_inf) : ℝ) := Nat.le_ceil _
      _ ≤ (m_min : ℝ) := by exact_mod_cast Nat.le_add_right _ 2
      _ ≤ (m : ℝ) := by exact_mod_cast hm
  have hnum_le : num ≤ (m : ℝ) * Γ_inf := (div_le_iff₀ hΓ_inf).mp hceil
  have htap : 4 * (r₀ : ℝ) * (4 * ((r₀ : ℝ) + 1) ^ 8) / (m : ℝ) ≤ Γ_inf / 2 := by
    rw [div_le_iff₀ hm_pos]
    dsimp only [num] at hnum_le
    linarith
  linarith [hunif m hm2]

end

end Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D
