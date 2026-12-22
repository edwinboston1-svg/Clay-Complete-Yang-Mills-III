/-
  Aperanton.Su2ToronEaterAdjointRigidityAndAntiperiodicGap4D
  The adjoint rigidity of the SU(2) toron eater, the sharp antiperiodic Poincare floor on a
  cycle and on the four-dimensional torus, and the coercivity of the covariant gradient around
  the twisted eater fields at every finite volume.
-/
import Aperanton.CentreFluxEater4D
import Aperanton.Su2OneLinkSharpRow4D
import Aperanton.Su2SharpEquipartition4D

set_option linter.style.header false

/-!
# Non-Abelian `SU(2)` Toron-Eater Adjoint Rigidity, Antiperiodic Cycle Poincare Floor,
  and 4D Covariant Gradient Coercivity
(`Aperanton.Su2ToronEaterAdjointRigidityAndAntiperiodicGap4D`, `TEAR1`–`TEAR4`)

Concrete `SU2Group` theorems with no hypothesis on the weight: the lifting of the zero modes
around the non-Abelian torons that the instrument of `Suite 142` read numerically (imports
`Aperanton.CentreFluxEater4D`, `Aperanton.Su2OneLinkSharpRow4D` and
`Aperanton.Su2SharpEquipartition4D`). The text is the draft of 2026-11-25 with its proofs
repaired against the library of 2026-12-12; no statement is changed.

1. **`TEAR1` (`su2_traceless_qn_eq_sum_lieCoord_sq`, `su2Ad_su2EaterP_coords`,
   `su2Ad_su2Swap_coords`):**
   Decomposes every traceless `QShape` matrix `M` (`(M 0 0).re = 0`) into three real
   orthonormal Lie-algebra coordinates `lieCoord1`, `lieCoord2`, `lieCoord3` with
   `qn M = lieCoord1 M ^ 2 + lieCoord2 M ^ 2 + lieCoord3 M ^ 2`, and proves that adjoint
   conjugation `su2Ad` by `(su2EaterP, su2Swap)` acts diagonally with signs
   `(+1, -1, -1)` and `(-1, +1, -1)` — leaving no `(+1, +1)` invariant channel.
2. **`TEAR2` (`su2_ad_eater_simultaneous_fixed_eq_zero`):**
   Simultaneous adjoint invariance under `su2EaterP` and `su2Swap` forces `M = 0` on the
   entire traceless `QShape` Lie algebra.
3. **`TEAR3` (`zmod_antiperiodic_pointwise_sq_le`, `zmod_antiperiodic_dirichlet_floor`):**
   For every `L >= 1` (`[NeZero L]`) and `f : ZMod L -> R`, the `0`-twisted antiperiodic
   difference `zmodAntiDiff f` obeys the sharp Poincare floor
   `4 * ∑ z, f z ^ 2 ≤ (L : ℝ) ^ 2 * ∑ z, zmodAntiDiff f z ^ 2` (with equality at `L = 1`).
4. **`TEAR4` (`su2_eater_covariant_grad_coercive_4D`, `su2_eater_covariant_grad_eq_zero_iff`,
   `su2_untwisted_eater_has_nonzero_cartan_zero_mode`):**
   On every 4D torus `Site4D N` (`∀ μ, NeZero (N μ)`), for every non-trivial center twist
   `a ≠ 0` in `SU2Twists` (`7` of `8` twists), `su2CovGrad` around
   `eaterField su2EaterP (su2EaterQ a)` satisfies explicit `4 / max_N^2` coercivity on all
   traceless `QShape` 0-forms `α`, hence `su2CovGrad ... α = 0 ↔ α = 0`, whereas at `a = 0`
   the constant Cartan mode `su2FundRep.ρ su2EaterP ≠ 0` lies in the kernel.

ITS STRENGTH. The coercivity of the covariant gradient on the adjoint 0-forms and the lifting
of the zero modes around the non-Abelian torons of `CentreFluxEater4D`, at every finite volume.
The antiperiodic floors `zmod_antiperiodic_dirichlet_floor` and
`site4D_axis_antiperiodic_floor` bound from below the antiperiodic difference operator of a
cycle and of an axis of the torus, the operator whose plane waves root 1247 uses.
-/

set_option autoImplicit false

namespace Aperanton.Su2ToronEaterAdjointRigidityAndAntiperiodicGap4D

open Finset Matrix
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSU2Sectors4D Aperanton.CentreFluxEater4D
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.Su2SharpEquipartition4D

noncomputable section

/-! ## Section 1 (`TEAR1`–`TEAR2`). Adjoint Sign Action and Lie-Algebra Rigidity -/

/-- Adjoint conjugation `M ↦ ρ(g) M ρ(g⁻¹)` on `2 × 2` complex matrices. -/
def su2Ad (g : SU2Group) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2FundRep.ρ g * M * su2FundRep.ρ g⁻¹

/-- First real coordinate `(M 0 0).im` on traceless `QShape` matrices. -/
def lieCoord1 (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (M 0 0).im

/-- Second real coordinate `(M 1 0).re` on traceless `QShape` matrices. -/
def lieCoord2 (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (M 1 0).re

/-- Third real coordinate `(M 1 0).im` on traceless `QShape` matrices. -/
def lieCoord3 (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (M 1 0).im

theorem qShape_su2Ad (g : SU2Group) {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : QShape M) :
    QShape (su2Ad g M) :=
  qShape_mul (qShape_mul (qShape_rho g) hM) (qShape_rho g⁻¹)

theorem qn_su2Ad (g : SU2Group) {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : QShape M) :
    qn (su2Ad g M) = qn M := by
  unfold su2Ad
  rw [qn_mul (qShape_mul (qShape_rho g) hM) (qShape_rho g⁻¹),
    qn_mul (qShape_rho g) hM, qn_rho g, qn_rho g⁻¹]
  ring

lemma su2Ad_one (M : Matrix (Fin 2) (Fin 2) ℂ) : su2Ad 1 M = M := by
  unfold su2Ad
  rw [inv_one, su2FundRep.ρ_one, Matrix.one_mul, Matrix.mul_one]

/-- Nonnegativity of `qn M - (lieCoord2 M ^ 2 + lieCoord3 M ^ 2)` on all matrices. -/
lemma lieCoord23_sq_le_qn (M : Matrix (Fin 2) (Fin 2) ℂ) :
    lieCoord2 M ^ 2 + lieCoord3 M ^ 2 ≤ qn M := by
  unfold qn lieCoord2 lieCoord3
  have h0 : 0 ≤ Complex.normSq (M 0 0) := Complex.normSq_nonneg (M 0 0)
  rw [Complex.normSq_apply (M 1 0)]
  nlinarith

/-- Nonnegativity of `qn M - lieCoord1 M ^ 2` on all matrices. -/
lemma lieCoord1_sq_le_qn (M : Matrix (Fin 2) (Fin 2) ℂ) :
    lieCoord1 M ^ 2 ≤ qn M := by
  unfold qn lieCoord1
  have h1 : 0 ≤ Complex.normSq (M 1 0) := Complex.normSq_nonneg (M 1 0)
  rw [Complex.normSq_apply (M 0 0)]
  nlinarith [sq_nonneg (M 0 0).re]

/-- **`TEAR1a`**: On traceless matrices `(M 0 0).re = 0`, `qn M` is the sum of squares of the
three real Lie-algebra coordinates. -/
theorem su2_traceless_qn_eq_sum_lieCoord_sq {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h0 : (M 0 0).re = 0) :
    qn M = lieCoord1 M ^ 2 + lieCoord2 M ^ 2 + lieCoord3 M ^ 2 := by
  unfold qn lieCoord1 lieCoord2 lieCoord3
  rw [Complex.normSq_apply (M 0 0), Complex.normSq_apply (M 1 0), h0]
  ring

private lemma rho_diagI_01 : su2FundRep.ρ su2EaterP 0 1 = 0 := rfl
private lemma rho_diagI_11 : su2FundRep.ρ su2EaterP 1 1 = -Complex.I := rfl
private lemma rho_swap_01 : su2FundRep.ρ su2Swap 0 1 = -1 := rfl
private lemma rho_swap_11 : su2FundRep.ρ su2Swap 1 1 = 0 := rfl

/-- **`TEAR1b`**: Adjoint conjugation by `su2EaterP` (`i sigma_3`) acts on `(lieCoord1, 2, 3)`
with signs `(+1, -1, -1)`. -/
theorem su2Ad_su2EaterP_coords (M : Matrix (Fin 2) (Fin 2) ℂ) :
    lieCoord1 (su2Ad su2EaterP M) = lieCoord1 M ∧
    lieCoord2 (su2Ad su2EaterP M) = -lieCoord2 M ∧
    lieCoord3 (su2Ad su2EaterP M) = -lieCoord3 M := by
  have h00 : su2Ad su2EaterP M 0 0 = M 0 0 := by
    unfold su2Ad
    rw [rho_inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.conjTranspose_apply, Complex.star_def, rho_su2DiagI_00, rho_diagI_01,
      Complex.conj_I]
    apply Complex.ext <;> simp
  have h10 : su2Ad su2EaterP M 1 0 = -M 1 0 := by
    unfold su2Ad
    rw [rho_inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.conjTranspose_apply, Complex.star_def, rho_su2DiagI_00, rho_diagI_01,
      rho_su2DiagI_10, rho_diagI_11, Complex.conj_I]
    apply Complex.ext <;> simp
  unfold lieCoord1 lieCoord2 lieCoord3
  rw [h00, h10, Complex.neg_re, Complex.neg_im]
  exact ⟨rfl, rfl, rfl⟩

/-- **`TEAR1c`**: On `QShape` matrices, adjoint conjugation by `su2Swap` (`i sigma_2`) acts on
`(lieCoord1, 2, 3)` with signs `(-1, +1, -1)`. -/
theorem su2Ad_su2Swap_coords {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : QShape M) :
    lieCoord1 (su2Ad su2Swap M) = -lieCoord1 M ∧
    lieCoord2 (su2Ad su2Swap M) = lieCoord2 M ∧
    lieCoord3 (su2Ad su2Swap M) = -lieCoord3 M := by
  have h00 : su2Ad su2Swap M 0 0 = starRingEnd ℂ (M 0 0) := by
    unfold su2Ad
    rw [rho_inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.conjTranspose_apply, Complex.star_def, rho_su2Swap_00, rho_swap_01,
      map_zero, map_neg, map_one, hM.1]
    ring
  have h10 : su2Ad su2Swap M 1 0 = starRingEnd ℂ (M 1 0) := by
    unfold su2Ad
    rw [rho_inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.conjTranspose_apply, Complex.star_def, rho_su2Swap_00, rho_swap_01,
      rho_su2Swap_10, rho_swap_11, map_zero, map_neg, map_one, hM.2]
    ring
  unfold lieCoord1 lieCoord2 lieCoord3
  rw [h00, h10, Complex.conj_im, Complex.conj_re, Complex.conj_im]
  exact ⟨rfl, rfl, rfl⟩

/-- **`TEAR2` (Adjoint Zero-Mode Rigidity)**:
Any traceless `QShape` matrix simultaneously fixed by `su2Ad su2EaterP` and `su2Ad su2Swap`
is identically zero. -/
theorem su2_ad_eater_simultaneous_fixed_eq_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : QShape M) (h0 : (M 0 0).re = 0)
    (hP : su2Ad su2EaterP M = M) (hQ : su2Ad su2Swap M = M) : M = 0 := by
  have cP := su2Ad_su2EaterP_coords M
  have cQ := su2Ad_su2Swap_coords hM
  rw [hP] at cP
  rw [hQ] at cQ
  have hc1 : lieCoord1 M = 0 := by linarith [cQ.1]
  have hc2 : lieCoord2 M = 0 := by linarith [cP.2.1]
  have hc3 : lieCoord3 M = 0 := by linarith [cP.2.2]
  have hqn0 : qn M = 0 := by
    rw [su2_traceless_qn_eq_sum_lieCoord_sq h0, hc1, hc2, hc3]
    ring
  exact eq_zero_of_qn_eq_zero hM hqn0

/-! ## Section 2 (`TEAR3`). Sharp Antiperiodic Poincare Floor on `ZMod L -> R` -/

/-- The discrete covariant difference on `ZMod L` with a `-1` holonomy sign at `z = 0`. -/
def zmodAntiDiff {L : ℕ} (f : ZMod L → ℝ) (z : ZMod L) : ℝ :=
  if z = 0 then -f (z + 1) - f z else f (z + 1) - f z

/-- **`TEAR3a` (Pointwise Antiperiodic Telescoping Bound)**:
For every `L >= 1` (`[NeZero L]`), `f : ZMod L -> R`, and `z : ZMod L`,
`4 * f z ^ 2 ≤ (L : ℝ) * ∑ w : ZMod L, zmodAntiDiff f w ^ 2`. -/
theorem zmod_antiperiodic_pointwise_sq_le {L : ℕ} [NeZero L] (f : ZMod L → ℝ) (z : ZMod L) :
    4 * f z ^ 2 ≤ (L : ℝ) * ∑ w : ZMod L, zmodAntiDiff f w ^ 2 := by
  have hLne : L ≠ 0 := NeZero.ne L
  let g : ℕ → ℝ := fun j ↦ if j = 0 then -f 0 else f (j : ZMod L)
  have hg0 : g 0 = -f 0 := rfl
  have hgL : g L = f 0 := by
    dsimp only [g]
    rw [ite_eq_right hLne, ZMod.natCast_self]
  have hstep_sq : ∀ j ∈ range L,
      (g (j + 1) - g j) ^ 2 = zmodAntiDiff f (j : ZMod L) ^ 2 := by
    intro j hj
    have hjlt : j < L := mem_range.mp hj
    have hg1 : g (j + 1) = f ((j : ZMod L) + 1) := by
      simp [g]
    by_cases hj0 : j = 0
    · subst hj0
      have hg0' : g 0 = -f ((0 : ℕ) : ZMod L) := by
        simp [g]
      have hz : zmodAntiDiff f ((0 : ℕ) : ZMod L)
          = -f (((0 : ℕ) : ZMod L) + 1) - f ((0 : ℕ) : ZMod L) := by
        simp [zmodAntiDiff]
      rw [hg1, hg0', hz]
      ring
    · have hjz_ne : ((j : ℕ) : ZMod L) ≠ 0 := by
        intro hcast
        have hv := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt hjlt, ZMod.val_zero] at hv
        exact hj0 hv
      have hgj : g j = f (j : ZMod L) := by
        simp [g, hj0]
      have hz : zmodAntiDiff f (j : ZMod L) = f ((j : ZMod L) + 1) - f (j : ZMod L) := by
        simp [zmodAntiDiff, hjz_ne]
      rw [hg1, hgj, hz]
  have hsum_range : (∑ j ∈ range L, (g (j + 1) - g j) ^ 2) =
      ∑ w : ZMod L, zmodAntiDiff f w ^ 2 := by
    rw [sum_congr rfl hstep_sq]
    refine sum_bij (fun j _ ↦ (j : ZMod L)) (fun _ _ ↦ mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun w _ ↦ ?_) (fun _ _ ↦ rfl)
    · have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (mem_range.mp hj₁),
        ZMod.val_natCast_of_lt (mem_range.mp hj₂)] at hv
    · exact ⟨ZMod.val w, mem_range.mpr (ZMod.val_lt w), ZMod.natCast_zmod_val w⟩
  let r : ℕ := ZMod.val z
  have hrlt : r < L := ZMod.val_lt z
  let σ : ℕ → ℝ := fun j ↦ if j < r then 1 else -1
  have htele_r : ∑ j ∈ range r, (g (j + 1) - g j) = g r - g 0 := sum_range_sub g r
  have htele_L : ∑ j ∈ range L, (g (j + 1) - g j) = g L - g 0 := sum_range_sub g L
  have hsplit : ∑ j ∈ range L, σ j * (g (j + 1) - g j) = 2 * g r - g 0 - g L := by
    have hsub_r : range r ⊆ range L := range_mono hrlt.le
    have h1 : ∀ j ∈ range L,
        σ j * (g (j + 1) - g j) =
          (if j ∈ range r then (2 : ℝ) * (g (j + 1) - g j) else 0) -
            (g (j + 1) - g j) := by
      intro j _
      dsimp only [σ]
      by_cases hjr : j < r
      · rw [ite_eq_left hjr, ite_eq_left (mem_range.mpr hjr)]
        ring
      · rw [ite_eq_right hjr, ite_eq_right (by intro hm; exact hjr (mem_range.mp hm))]
        ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← sum_filter,
      filter_mem_eq_inter, inter_eq_right.mpr hsub_r, ← mul_sum, htele_r, htele_L]
    ring
  have hval_sq : (2 * g r - g 0 - g L) ^ 2 = 4 * f z ^ 2 := by
    rw [hg0, hgL]
    by_cases hr0 : r = 0
    · have hz0 : z = 0 := by
        rw [← ZMod.natCast_zmod_val z]
        dsimp only [r] at hr0
        rw [hr0, Nat.cast_zero]
      dsimp only [g]
      rw [hr0, ite_eq_left rfl, hz0]
      ring
    · have hgr : g r = f z := by
        dsimp only [g]
        rw [ite_eq_right hr0]
        exact congrArg f (ZMod.natCast_zmod_val z)
      rw [hgr]
      ring
  have hcs := sum_mul_sq_le_sq_mul_sq (range L) σ (fun j ↦ g (j + 1) - g j)
  have hσ_sq : ∑ j ∈ range L, σ j ^ 2 = (L : ℝ) := by
    have h1 : ∀ j ∈ range L, σ j ^ 2 = 1 := by
      intro j _
      dsimp only [σ]
      split_ifs <;> norm_num
    rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [hsplit, hval_sq, hσ_sq, hsum_range] at hcs
  exact hcs

/-- **`TEAR3b` (Sharp Antiperiodic Cycle Poincare Inequality)**:
For every `L >= 1` (`[NeZero L]`) and `f : ZMod L -> R`,
`4 * ∑ z, f z ^ 2 ≤ (L : ℝ) ^ 2 * ∑ z, zmodAntiDiff f z ^ 2`. -/
theorem zmod_antiperiodic_dirichlet_floor {L : ℕ} [NeZero L] (f : ZMod L → ℝ) :
    4 * ∑ z : ZMod L, f z ^ 2 ≤ (L : ℝ) ^ 2 * ∑ z : ZMod L, zmodAntiDiff f z ^ 2 := by
  calc 4 * ∑ z : ZMod L, f z ^ 2
      = ∑ z : ZMod L, 4 * f z ^ 2 := by rw [mul_sum]
    _ ≤ ∑ _z : ZMod L, (L : ℝ) * ∑ w : ZMod L, zmodAntiDiff f w ^ 2 :=
        sum_le_sum fun z _ ↦ zmod_antiperiodic_pointwise_sq_le f z
    _ = (L : ℝ) ^ 2 * ∑ w : ZMod L, zmodAntiDiff f w ^ 2 := by
        rw [sum_const, card_univ, ZMod.card L, nsmul_eq_mul]
        ring

/-! ## Section 3 (`TEAR4`). 4D Torus Covariant Gradient Coercivity Around `eaterField` -/

/-- The 4D lattice covariant Lie-algebra forward difference `(Ad(E(e)) α(x + e_μ) - α(x))`. -/
def su2CovGrad {N : Fin 4 → ℕ} (E : Link4D N → SU2Group)
    (α : Site4D N → Matrix (Fin 2) (Fin 2) ℂ) (e : Link4D N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  su2Ad (E e) (α (shiftSite4D e.1 e.2)) - α e.1

private def shiftCoordEquiv {N : Fin 4 → ℕ} (μ : Fin 4) (d : ZMod (N μ)) :
    Site4D N ≃ Site4D N where
  toFun x := Function.update x μ (x μ + d)
  invFun x := Function.update x μ (x μ - d)
  left_inv x := by simp
  right_inv x := by simp

/-- Lifting the 1D `ZMod (N μ)` antiperiodic Poincare floor to `Site4D N` along axis `μ`. -/
lemma site4D_axis_antiperiodic_floor {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (μ : Fin 4) (u : Site4D N → ℝ) :
    4 * ∑ x : Site4D N, u x ^ 2 ≤
      (N μ : ℝ) ^ 2 *
        ∑ x : Site4D N,
          (if x μ = 0 then -u (shiftSite4D x μ) - u x
            else u (shiftSite4D x μ) - u x) ^ 2 := by
  let D : Site4D N → ℝ := fun x ↦
    if x μ = 0 then -u (shiftSite4D x μ) - u x else u (shiftSite4D x μ) - u x
  have hslice : ∀ (x : Site4D N) (z : ZMod (N μ)),
      zmodAntiDiff (fun w : ZMod (N μ) ↦ u (Function.update x μ w)) z =
        D (Function.update x μ z) := by
    intro x z
    dsimp only [zmodAntiDiff, D, shiftSite4D]
    rw [Function.update_self, Function.update_idem]
  have hpt : ∀ x : Site4D N,
      4 * u x ^ 2 ≤ (N μ : ℝ) * ∑ z : ZMod (N μ), D (Function.update x μ z) ^ 2 := by
    intro x
    have h1 := zmod_antiperiodic_pointwise_sq_le
      (fun w : ZMod (N μ) ↦ u (Function.update x μ w)) (x μ)
    rw [Function.update_eq_self] at h1
    have hconv : (∑ z : ZMod (N μ),
        zmodAntiDiff (fun w : ZMod (N μ) ↦ u (Function.update x μ w)) z ^ 2) =
        ∑ z : ZMod (N μ), D (Function.update x μ z) ^ 2 :=
      sum_congr rfl fun z _ ↦ by rw [hslice x z]
    rwa [hconv] at h1
  have hdouble : (∑ x : Site4D N, ∑ z : ZMod (N μ), D (Function.update x μ z) ^ 2) =
      (N μ : ℝ) * ∑ y : Site4D N, D y ^ 2 := by
    have hshift : ∀ x : Site4D N,
        (∑ z : ZMod (N μ), D (Function.update x μ z) ^ 2) =
          ∑ d : ZMod (N μ), D (shiftCoordEquiv μ d x) ^ 2 := by
      intro x
      refine Fintype.sum_equiv (Equiv.addLeft (x μ)).symm
        (fun z ↦ D (Function.update x μ z) ^ 2) (fun d ↦ D (shiftCoordEquiv μ d x) ^ 2)
        fun z ↦ ?_
      simp [shiftCoordEquiv]
    rw [sum_congr rfl fun x _ ↦ hshift x, sum_comm]
    have hinner : ∀ d : ZMod (N μ),
        (∑ x : Site4D N, D (shiftCoordEquiv μ d x) ^ 2) = ∑ y : Site4D N, D y ^ 2 :=
      fun d ↦ Fintype.sum_equiv (shiftCoordEquiv μ d)
        (fun x ↦ D (shiftCoordEquiv μ d x) ^ 2) (fun y ↦ D y ^ 2) fun _ ↦ rfl
    rw [sum_congr rfl fun d _ ↦ hinner d, sum_const, card_univ, ZMod.card (N μ),
      nsmul_eq_mul]
  calc 4 * ∑ x : Site4D N, u x ^ 2
      = ∑ x : Site4D N, 4 * u x ^ 2 := by rw [mul_sum]
    _ ≤ ∑ x : Site4D N, (N μ : ℝ) * ∑ z : ZMod (N μ), D (Function.update x μ z) ^ 2 :=
        sum_le_sum fun x _ ↦ hpt x
    _ = (N μ : ℝ) * ∑ x : Site4D N, ∑ z : ZMod (N μ), D (Function.update x μ z) ^ 2 := by
        rw [← mul_sum]
    _ = (N μ : ℝ) ^ 2 * ∑ y : Site4D N, D y ^ 2 := by
        rw [hdouble]
        ring

private lemma lieCoord_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    lieCoord1 (A - B) = lieCoord1 A - lieCoord1 B ∧
    lieCoord2 (A - B) = lieCoord2 A - lieCoord2 B ∧
    lieCoord3 (A - B) = lieCoord3 A - lieCoord3 B := by
  unfold lieCoord1 lieCoord2 lieCoord3
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.sub_apply]

/-- **`TEAR4a` (4D Covariant Gradient Coercivity Around Non-Trivial `SU(2)` Torons)**:
For every non-trivial center twist `a ≠ 0` in `SU2Twists` (`7` of `8` twists) and every
traceless `QShape` 0-form `α` on `Site4D N`, there is a spatial axis `b : Fin 3` with
`4 * ∑ x, qn (α x) ≤ (max (N 0) (N (Fin.succ b))) ^ 2 * ∑ e, qn (su2CovGrad ... α e)`. -/
theorem su2_eater_covariant_grad_coercive_4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {a : SU2Twists} (ha : a ≠ 0)
    (α : Site4D N → Matrix (Fin 2) (Fin 2) ℂ)
    (hQ : ∀ x, QShape (α x)) (h0 : ∀ x, (α x 0 0).re = 0) :
    ∃ b : Fin 3,
      4 * ∑ x : Site4D N, qn (α x) ≤
        (max (N 0) (N (Fin.succ b)) : ℝ) ^ 2 *
          ∑ e : Link4D N,
            qn (su2CovGrad (eaterField su2EaterP (su2EaterQ a)) α e) := by
  have hex_b : ∃ b : Fin 3, a b = 1 := by
    by_contra hnone
    have hnone' := not_exists.mp hnone
    apply ha
    funext b
    have hb2 : a b = 0 ∨ a b = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a b)
    rcases hb2 with h0b | h1b
    · exact h0b
    · exact False.elim (hnone' b h1b)
  obtain ⟨b, hb1⟩ := hex_b
  refine ⟨b, ?_⟩
  let E : Link4D N → SU2Group := eaterField su2EaterP (su2EaterQ a)
  let ν : Fin 4 := Fin.succ b
  have hν0 : ν ≠ 0 := Fin.succ_ne_zero b
  have hqν : su2EaterQ a ν = su2Swap := by
    change su2EaterQ a (Fin.succ b) = su2Swap
    unfold su2EaterQ
    simp [hb1]
  -- Bound `u₂` and `u₃` along axis `0`
  have hu2 := site4D_axis_antiperiodic_floor (N := N) 0 (fun x ↦ lieCoord2 (α x))
  have hu3 := site4D_axis_antiperiodic_floor (N := N) 0 (fun x ↦ lieCoord3 (α x))
  have hgrad0 : ∀ x : Site4D N,
      (if x 0 = 0 then -lieCoord2 (α (shiftSite4D x 0)) - lieCoord2 (α x)
        else lieCoord2 (α (shiftSite4D x 0)) - lieCoord2 (α x)) ^ 2 +
      (if x 0 = 0 then -lieCoord3 (α (shiftSite4D x 0)) - lieCoord3 (α x)
        else lieCoord3 (α (shiftSite4D x 0)) - lieCoord3 (α x)) ^ 2 ≤
        qn (su2CovGrad E α (x, 0)) := by
    intro x
    have hE0 : E (x, 0) = if x 0 = 0 then su2EaterP else 1 :=
      eaterField_time su2EaterP (su2EaterQ a) x
    have hle := lieCoord23_sq_le_qn (su2CovGrad E α (x, 0))
    unfold su2CovGrad at hle ⊢
    change _ ≤ qn (su2Ad (E (x, 0)) (α (shiftSite4D x 0)) - α x) at hle ⊢
    have hsub := lieCoord_sub (su2Ad (E (x, 0)) (α (shiftSite4D x 0))) (α x)
    rw [hsub.2.1, hsub.2.2] at hle
    rw [hE0] at hle ⊢
    by_cases hx0 : x 0 = 0
    · simp only [hx0, ↓reduceIte] at hle ⊢
      have hc := su2Ad_su2EaterP_coords (α (shiftSite4D x 0))
      rw [hc.2.1, hc.2.2] at hle
      exact hle
    · simp only [hx0, ↓reduceIte] at hle ⊢
      rw [su2Ad_one] at hle ⊢
      exact hle
  -- Bound `u₁` along axis `ν = Fin.succ b`
  have hu1 := site4D_axis_antiperiodic_floor (N := N) ν (fun x ↦ lieCoord1 (α x))
  have hgradν : ∀ x : Site4D N,
      (if x ν = 0 then -lieCoord1 (α (shiftSite4D x ν)) - lieCoord1 (α x)
        else lieCoord1 (α (shiftSite4D x ν)) - lieCoord1 (α x)) ^ 2 ≤
        qn (su2CovGrad E α (x, ν)) := by
    intro x
    have hEν : E (x, ν) = if x ν = 0 then su2Swap else 1 := by
      change eaterField su2EaterP (su2EaterQ a) (x, ν) = _
      rw [eaterField_space su2EaterP (su2EaterQ a) x hν0, hqν]
    have hle := lieCoord1_sq_le_qn (su2CovGrad E α (x, ν))
    unfold su2CovGrad at hle ⊢
    change _ ≤ qn (su2Ad (E (x, ν)) (α (shiftSite4D x ν)) - α x) at hle ⊢
    have hsub := lieCoord_sub (su2Ad (E (x, ν)) (α (shiftSite4D x ν))) (α x)
    rw [hsub.1] at hle
    rw [hEν] at hle ⊢
    by_cases hxν : x ν = 0
    · simp only [hxν, ↓reduceIte] at hle ⊢
      have hc := su2Ad_su2Swap_coords (hQ (shiftSite4D x ν))
      rw [hc.1] at hle
      exact hle
    · simp only [hxν, ↓reduceIte] at hle ⊢
      rw [su2Ad_one] at hle ⊢
      exact hle
  -- Combine `0` and `ν` (`0 ≠ ν`) inside `∑ μ : Fin 4`
  let Mmax : ℝ := (max (N 0) (N ν) : ℝ)
  have hN0_le : (N 0 : ℝ) ^ 2 ≤ Mmax ^ 2 := by
    have h1 : (N 0 : ℝ) ≤ Mmax := le_max_left _ _
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  have hNν_le : (N ν : ℝ) ^ 2 ≤ Mmax ^ 2 := by
    have h1 : (N ν : ℝ) ≤ Mmax := le_max_right _ _
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  have hsum23 : 4 * ∑ x : Site4D N, (lieCoord2 (α x) ^ 2 + lieCoord3 (α x) ^ 2) ≤
      Mmax ^ 2 * ∑ x : Site4D N, qn (su2CovGrad E α (x, 0)) := by
    have hRHS : ∀ (c : ℝ) (p q : Site4D N → ℝ),
        c * ∑ x, p x + c * ∑ x, q x = c * ∑ x, (p x + q x) := fun c p q ↦ by
      rw [← mul_add, ← sum_add_distrib]
    have hcomb := add_le_add hu2 hu3
    rw [hRHS, hRHS] at hcomb
    have hstep := sum_le_sum fun x (_ : x ∈ univ) ↦ hgrad0 x
    have hnn : 0 ≤ ∑ x : Site4D N, qn (su2CovGrad E α (x, 0)) :=
      sum_nonneg fun x _ ↦ qn_nonneg _
    exact (hcomb.trans (mul_le_mul_of_nonneg_left hstep (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_right hN0_le hnn)
  have hsum1 : 4 * ∑ x : Site4D N, lieCoord1 (α x) ^ 2 ≤
      Mmax ^ 2 * ∑ x : Site4D N, qn (su2CovGrad E α (x, ν)) := by
    have hstep := sum_le_sum fun x (_ : x ∈ univ) ↦ hgradν x
    have hnn : 0 ≤ ∑ x : Site4D N, qn (su2CovGrad E α (x, ν)) :=
      sum_nonneg fun x _ ↦ qn_nonneg _
    exact (hu1.trans (mul_le_mul_of_nonneg_left hstep (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_right hNν_le hnn)
  have hqn_tot : (∑ x : Site4D N, qn (α x)) =
      (∑ x : Site4D N, lieCoord1 (α x) ^ 2) +
        ∑ x : Site4D N, (lieCoord2 (α x) ^ 2 + lieCoord3 (α x) ^ 2) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [su2_traceless_qn_eq_sum_lieCoord_sq (h0 x), add_assoc]
  have hpair_le_all : ∀ x : Site4D N,
      qn (su2CovGrad E α (x, 0)) + qn (su2CovGrad E α (x, ν)) ≤
        ∑ μ : Fin 4, qn (su2CovGrad E α (x, μ)) := by
    intro x
    have hpair : ({0, ν} : Finset (Fin 4)) ⊆ univ := subset_univ _
    have hsum_pair : ∑ μ ∈ ({0, ν} : Finset (Fin 4)), qn (su2CovGrad E α (x, μ)) =
        qn (su2CovGrad E α (x, 0)) + qn (su2CovGrad E α (x, ν)) :=
      sum_pair hν0.symm
    rw [← hsum_pair]
    exact sum_le_sum_of_subset_of_nonneg hpair fun μ _ _ ↦ qn_nonneg _
  have hlink_prod : (∑ e : Link4D N, qn (su2CovGrad E α e)) =
      ∑ x : Site4D N, ∑ μ : Fin 4, qn (su2CovGrad E α (x, μ)) :=
    Fintype.sum_prod_type fun e ↦ qn (su2CovGrad E α e)
  rw [hqn_tot, mul_add, hlink_prod]
  calc 4 * ∑ x : Site4D N, lieCoord1 (α x) ^ 2 +
        4 * ∑ x : Site4D N, (lieCoord2 (α x) ^ 2 + lieCoord3 (α x) ^ 2)
      ≤ Mmax ^ 2 * ∑ x : Site4D N, qn (su2CovGrad E α (x, ν)) +
          Mmax ^ 2 * ∑ x : Site4D N, qn (su2CovGrad E α (x, 0)) :=
        add_le_add hsum1 hsum23
    _ = Mmax ^ 2 * ∑ x : Site4D N,
          (qn (su2CovGrad E α (x, 0)) + qn (su2CovGrad E α (x, ν))) := by
        rw [sum_add_distrib]
        ring
    _ ≤ Mmax ^ 2 * ∑ x : Site4D N, ∑ μ : Fin 4, qn (su2CovGrad E α (x, μ)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ hpair_le_all x) (sq_nonneg _)

/-- **`TEAR4b` (Triviality of the Covariant Zero-Mode Kernel for `a ≠ 0`)**:
For every non-trivial center twist `a ≠ 0` in `SU2Twists`, a traceless `QShape` 0-form has
vanishing covariant gradient around `eaterField su2EaterP (su2EaterQ a)` iff `α = 0`. -/
theorem su2_eater_covariant_grad_eq_zero_iff {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {a : SU2Twists} (ha : a ≠ 0)
    {α : Site4D N → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : ∀ x, QShape (α x)) (h0 : ∀ x, (α x 0 0).re = 0) :
    (∀ e : Link4D N,
      su2CovGrad (eaterField su2EaterP (su2EaterQ a)) α e = 0) ↔ α = 0 := by
  constructor
  · intro hgrad
    obtain ⟨b, hcoer⟩ := su2_eater_covariant_grad_coercive_4D ha α hQ h0
    have hrhs0 : (∑ e : Link4D N,
        qn (su2CovGrad (eaterField su2EaterP (su2EaterQ a)) α e)) = 0 := by
      refine sum_eq_zero fun e _ ↦ ?_
      rw [hgrad e]
      unfold qn
      simp
    rw [hrhs0, mul_zero] at hcoer
    have hsum_nn : 0 ≤ ∑ x : Site4D N, qn (α x) := sum_nonneg fun x _ ↦ qn_nonneg _
    have hsum_eq0 : ∑ x : Site4D N, qn (α x) = 0 := by linarith
    have hpt0 : ∀ x ∈ (univ : Finset (Site4D N)), qn (α x) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun x _ ↦ qn_nonneg (α x)).mp hsum_eq0
    funext x
    exact eq_zero_of_qn_eq_zero (hQ x) (hpt0 x (mem_univ x))
  · intro hα0
    subst hα0
    intro e
    unfold su2CovGrad su2Ad
    simp

/-- **`TEAR4c` (Untwisted `a = 0` Cartan Zero-Mode Witness)**:
At `a = 0`, the constant Cartan mode `fun _ ↦ su2FundRep.ρ su2EaterP` is a nonzero traceless
`QShape` 0-form annihilated by `su2CovGrad (eaterField su2EaterP (su2EaterQ 0))`. -/
theorem su2_untwisted_eater_has_nonzero_cartan_zero_mode
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] :
    ∃ α : Site4D N → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ x, QShape (α x)) ∧ (∀ x, (α x 0 0).re = 0) ∧ α ≠ 0 ∧
      (∀ e : Link4D N, su2CovGrad (eaterField su2EaterP (su2EaterQ 0)) α e = 0) := by
  let α₀ : Site4D N → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ su2FundRep.ρ su2EaterP
  refine ⟨α₀, fun _ ↦ qShape_rho su2EaterP, ?_, ?_, ?_⟩
  · intro _
    dsimp only [α₀]
    rw [rho_su2DiagI_00, Complex.I_re]
  · intro hzero
    have hpt := congrFun hzero 0
    dsimp only [α₀] at hpt
    have hqn := qn_rho su2EaterP
    rw [hpt] at hqn
    unfold qn at hqn
    simp at hqn
  · intro e
    dsimp only [α₀]
    unfold su2CovGrad
    rcases eq_or_ne e.2 0 with he0 | hene
    · have hE : eaterField su2EaterP (su2EaterQ 0) e =
          if e.1 0 = 0 then su2EaterP else 1 := by
        rcases e with ⟨x, μ⟩
        dsimp only at he0
        subst he0
        exact eaterField_time su2EaterP (su2EaterQ 0) x
      rw [hE]
      by_cases hx0 : e.1 0 = 0
      · rw [ite_eq_left hx0]
        unfold su2Ad
        rw [← su2FundRep.ρ_mul, ← su2FundRep.ρ_mul, mul_assoc, mul_inv_cancel,
          mul_one, sub_self]
      · rw [ite_eq_right hx0, su2Ad_one, sub_self]
    · obtain ⟨b, hb⟩ := Fin.exists_succ_eq.mpr hene
      have hq0 : su2EaterQ 0 e.2 = 1 := by
        rw [← hb]
        unfold su2EaterQ
        simp
      have hE : eaterField su2EaterP (su2EaterQ 0) e = 1 := by
        rcases e with ⟨x, μ⟩
        dsimp only at hene hq0 ⊢
        rw [eaterField_space su2EaterP (su2EaterQ 0) x hene, hq0, ite_self]
      rw [hE, su2Ad_one, sub_self]

end

end Aperanton.Su2ToronEaterAdjointRigidityAndAntiperiodicGap4D
