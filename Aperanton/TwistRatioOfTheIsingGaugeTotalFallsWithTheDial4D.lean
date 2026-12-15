/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

/-!
# The twist ratio of the gauge theory of the two-element group does not rise with the dial

A sign system: signs on a finite set `E`, a family of products of signs (`walshChar (A i)`), a
coupling `J i` on each product, the total `walshTotal S J A` (the sum over all sign fields of
`exp (∑ i ∈ S, J i * walshChar (A i) σ)`).

WHAT THE MODULE PROVES.
TRD1 `sum_walshChar_mul_exp_nonneg`, `walshMoment_nonneg`: with couplings `≥ 0` the first
  moment of every product of signs is `≥ 0`.
TRD2 `walshMoment_cross_le`, `neg_walshMoment_cross_le`, `abs_walshMoment_cross_le`: if
  `|J' i| ≤ J i` for every `i`, then for every product of signs `B`
  `|walshTotal J * walshMoment J' B| ≤ walshTotal J' * walshMoment J B`: the mean of `B` under
  the couplings `J'` is, in absolute value, at most its mean under `J`.
TRD3 `walsh_ratio_numerator_nonpos`, `walshTwistRatio_antitoneOn`, `walshTwistRatio_le_one`:
  for weights `w i ≥ 0` and factors `|ε i| ≤ 1`, the ratio of the total with couplings
  `β * (ε i * w i)` to the total with couplings `β * w i` does not rise with `β` on `[0, ∞)`,
  and is at most `1` there.  With `ε i = -1` on a set of products and `1` elsewhere this is the
  total with a field of twists over the total; with `0 ≤ ε i ≤ 1` it is a dilution.
TRD4 `isingGaugePartition4D_eq_walshTotal`, `isingGauge_twistRatio_antitoneOn`,
  `isingGauge_twistRatio_le_one`: the total of the gauge theory of the two-element group on a
  periodic box in four dimensions, with couplings `K p ≥ 0` on the squares and any field of
  twists `ζ`, is such a total; its twisted total over its plain total does not rise with the
  dial on `[0, ∞)` and is at most `1`.

FROM WHICH HYPOTHESES.  None beyond the ones each statement names.  The statements are about
the two-element group and sign systems; no statement of the module is about a group that does
not commute.
-/

set_option autoImplicit false

open scoped BigOperators
open Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

namespace Aperanton.TwistRatioDial

noncomputable section

variable {E : Type*} [Fintype E] {ι : Type*}

lemma walshChar_add_right (A σ t : E → ZMod 2) :
    walshChar A (σ + t) = walshChar A σ * walshChar A t := by
  unfold walshChar
  have hs : (∑ e : E, A e * (σ + t) e) = (∑ e : E, A e * σ e) + ∑ e : E, A e * t e := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ mul_add (A e) (σ e) (t e)
  rw [hs, (zmod2Sign_add _ _).1]

lemma walshChar_add_left (A B σ : E → ZMod 2) :
    walshChar (A + B) σ = walshChar A σ * walshChar B σ := by
  unfold walshChar
  have hs : (∑ e : E, (A + B) e * σ e) = (∑ e : E, A e * σ e) + ∑ e : E, B e * σ e := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ add_mul (A e) (B e) (σ e)
  rw [hs, (zmod2Sign_add _ _).1]

lemma abs_zmod2Sign_le_one (a : ZMod 2) : |zmod2Sign a| ≤ 1 := by
  unfold zmod2Sign
  split_ifs <;> norm_num

lemma abs_walshChar_le_one (A σ : E → ZMod 2) : |walshChar A σ| ≤ 1 :=
  abs_zmod2Sign_le_one _

lemma one_sub_walshChar_nonneg (A σ : E → ZMod 2) : 0 ≤ 1 - walshChar A σ := by
  unfold walshChar zmod2Sign
  split_ifs <;> norm_num

lemma one_add_walshChar_nonneg (A σ : E → ZMod 2) : 0 ≤ 1 + walshChar A σ := by
  unfold walshChar zmod2Sign
  split_ifs <;> norm_num

lemma mul_le_of_abs_le_one {a x m : ℝ} (ha : |a| ≤ 1) (hx : |x| ≤ m) : a * x ≤ m :=
  calc a * x ≤ |a * x| := le_abs_self _
    _ = |a| * |x| := abs_mul _ _
    _ ≤ 1 * m := mul_le_mul ha hx (abs_nonneg _) zero_le_one
    _ = m := one_mul _

variable [DecidableEq E]

/-- The total of the sign system with couplings `J`. -/
def walshTotal (S : Finset ι) (J : ι → ℝ) (A : ι → E → ZMod 2) : ℝ :=
  ∑ σ : E → ZMod 2, Real.exp (walshHamiltonian S J A σ)

/-- The first moment of the product of signs `B` under the couplings `J`, not normalised. -/
def walshMoment (S : Finset ι) (J : ι → ℝ) (A : ι → E → ZMod 2) (B : E → ZMod 2) : ℝ :=
  ∑ σ : E → ZMod 2, walshChar B σ * Real.exp (walshHamiltonian S J A σ)

/-- The inner sum of two copies of the system at a fixed difference `t` of the copies. -/
def dupInner (S : Finset ι) (J J' : ι → ℝ) (A : ι → E → ZMod 2) (B t : E → ZMod 2) : ℝ :=
  ∑ σ : E → ZMod 2, walshChar B σ *
    Real.exp (∑ i ∈ S, (J i + J' i * walshChar (A i) t) * walshChar (A i) σ)

theorem walshTotal_pos (S : Finset ι) (J : ι → ℝ) (A : ι → E → ZMod 2) :
    0 < walshTotal S J A := by
  unfold walshTotal
  exact Finset.sum_pos (fun σ _ ↦ Real.exp_pos _) Finset.univ_nonempty

omit [DecidableEq E] in
lemma walshHamiltonian_mul_left (S : Finset ι) (v : ι → ℝ) (A : ι → E → ZMod 2) (β : ℝ)
    (σ : E → ZMod 2) :
    walshHamiltonian S (fun j ↦ β * v j) A σ = β * walshHamiltonian S v A σ := by
  unfold walshHamiltonian
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _

omit [DecidableEq E] in
lemma pair_exp (S : Finset ι) (J J' : ι → ℝ) (A : ι → E → ZMod 2) (σ t : E → ZMod 2) :
    Real.exp (walshHamiltonian S J A σ) * Real.exp (walshHamiltonian S J' A (σ + t)) =
      Real.exp (∑ i ∈ S, (J i + J' i * walshChar (A i) t) * walshChar (A i) σ) := by
  rw [← Real.exp_add]
  congr 1
  unfold walshHamiltonian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [walshChar_add_right]
  ring

lemma walshTotal_mul_walshMoment_eq (S : Finset ι) (J J' : ι → ℝ) (A : ι → E → ZMod 2)
    (B : E → ZMod 2) :
    walshTotal S J' A * walshMoment S J A B = ∑ t : E → ZMod 2, dupInner S J J' A B t := by
  unfold walshTotal walshMoment
  rw [Finset.sum_mul_sum]
  have hinner : (∑ σ' : E → ZMod 2, ∑ σ : E → ZMod 2,
        Real.exp (walshHamiltonian S J' A σ') *
          (walshChar B σ * Real.exp (walshHamiltonian S J A σ))) =
      ∑ σ : E → ZMod 2, ∑ t : E → ZMod 2,
        walshChar B σ * (Real.exp (walshHamiltonian S J A σ) *
          Real.exp (walshHamiltonian S J' A (σ + t))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.addLeft σ)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change Real.exp (walshHamiltonian S J' A (σ + t)) *
        (walshChar B σ * Real.exp (walshHamiltonian S J A σ)) =
      walshChar B σ * (Real.exp (walshHamiltonian S J A σ) *
        Real.exp (walshHamiltonian S J' A (σ + t)))
    ring
  rw [hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  unfold dupInner
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [pair_exp]

lemma walshTotal_mul_walshMoment_twisted_eq (S : Finset ι) (J J' : ι → ℝ)
    (A : ι → E → ZMod 2) (B : E → ZMod 2) :
    walshTotal S J A * walshMoment S J' A B =
      ∑ t : E → ZMod 2, walshChar B t * dupInner S J J' A B t := by
  unfold walshTotal walshMoment
  rw [Finset.sum_mul_sum]
  have hinner : (∑ σ : E → ZMod 2, ∑ σ' : E → ZMod 2,
        Real.exp (walshHamiltonian S J A σ) *
          (walshChar B σ' * Real.exp (walshHamiltonian S J' A σ'))) =
      ∑ σ : E → ZMod 2, ∑ t : E → ZMod 2,
        walshChar B t * (walshChar B σ * (Real.exp (walshHamiltonian S J A σ) *
          Real.exp (walshHamiltonian S J' A (σ + t)))) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.addLeft σ)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change Real.exp (walshHamiltonian S J A σ) *
        (walshChar B (σ + t) * Real.exp (walshHamiltonian S J' A (σ + t))) =
      walshChar B t * (walshChar B σ * (Real.exp (walshHamiltonian S J A σ) *
        Real.exp (walshHamiltonian S J' A (σ + t))))
    rw [walshChar_add_right]
    ring
  rw [hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  unfold dupInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [pair_exp]

/-- TRD1.  With couplings `≥ 0`, the sum of a product of signs against the weight is `≥ 0`. -/
theorem sum_walshChar_mul_exp_nonneg (S : Finset ι) (K : ι → ℝ)
    (A : ι → E → ZMod 2) (hK : ∀ i ∈ S, 0 ≤ K i) (B : E → ZMod 2) :
    0 ≤ ∑ σ : E → ZMod 2, walshChar B σ * Real.exp (∑ i ∈ S, K i * walshChar (A i) σ) := by
  have hH : IsWalshNonneg (fun σ : E → ZMod 2 ↦ ∑ i ∈ S, K i * walshChar (A i) σ) := by
    intro D
    have hlin : (∑ σ : E → ZMod 2, walshChar D σ * ∑ i ∈ S, K i * walshChar (A i) σ) =
        ∑ i ∈ S, K i * ∑ σ : E → ZMod 2, walshChar (D + A i) σ := by
      calc (∑ σ : E → ZMod 2, walshChar D σ * ∑ i ∈ S, K i * walshChar (A i) σ)
          = ∑ σ : E → ZMod 2, ∑ i ∈ S, walshChar D σ * (K i * walshChar (A i) σ) :=
            Finset.sum_congr rfl fun σ _ ↦ Finset.mul_sum _ _ _
        _ = ∑ i ∈ S, ∑ σ : E → ZMod 2, walshChar D σ * (K i * walshChar (A i) σ) :=
            Finset.sum_comm
        _ = ∑ i ∈ S, K i * ∑ σ : E → ZMod 2, walshChar (D + A i) σ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [walshChar_add_left]
            ring
    change 0 ≤ ∑ σ : E → ZMod 2, walshChar D σ * ∑ i ∈ S, K i * walshChar (A i) σ
    rw [hlin]
    refine Finset.sum_nonneg fun i hi ↦ mul_nonneg (hK i hi) ?_
    rw [walsh_orthogonality]
    split_ifs
    · exact (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)
    · exact le_rfl
  exact gks_first_walshNonneg_exp hH B

theorem walshMoment_nonneg (S : Finset ι) (J : ι → ℝ) (A : ι → E → ZMod 2)
    (hJ : ∀ i ∈ S, 0 ≤ J i) (B : E → ZMod 2) : 0 ≤ walshMoment S J A B :=
  sum_walshChar_mul_exp_nonneg S J A hJ B

lemma dupInner_nonneg (S : Finset ι) (J J' : ι → ℝ) (A : ι → E → ZMod 2)
    (hJ : ∀ i ∈ S, |J' i| ≤ J i) (B t : E → ZMod 2) : 0 ≤ dupInner S J J' A B t := by
  unfold dupInner
  refine sum_walshChar_mul_exp_nonneg S (fun i ↦ J i + J' i * walshChar (A i) t) A
    (fun i hi ↦ ?_) B
  have h1 := hJ i hi
  have h2 : |J' i * walshChar (A i) t| ≤ |J' i| := by
    rw [abs_mul]
    calc |J' i| * |walshChar (A i) t| ≤ |J' i| * 1 :=
          mul_le_mul_of_nonneg_left (abs_walshChar_le_one _ _) (abs_nonneg _)
      _ = |J' i| := mul_one _
  have h3 := neg_abs_le (J' i * walshChar (A i) t)
  change 0 ≤ J i + J' i * walshChar (A i) t
  linarith

/-- TRD2.  If `|J' i| ≤ J i`, the mean of `B` under `J'` is at most its mean under `J`
(written without the division). -/
theorem walshMoment_cross_le (S : Finset ι) (J J' : ι → ℝ)
    (A : ι → E → ZMod 2) (hJ : ∀ i ∈ S, |J' i| ≤ J i) (B : E → ZMod 2) :
    walshTotal S J A * walshMoment S J' A B ≤ walshTotal S J' A * walshMoment S J A B := by
  rw [walshTotal_mul_walshMoment_twisted_eq S J J' A B, walshTotal_mul_walshMoment_eq S J J' A B]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  nlinarith [mul_nonneg (one_sub_walshChar_nonneg B t) (dupInner_nonneg S J J' A hJ B t)]

theorem neg_walshMoment_cross_le (S : Finset ι) (J J' : ι → ℝ)
    (A : ι → E → ZMod 2) (hJ : ∀ i ∈ S, |J' i| ≤ J i) (B : E → ZMod 2) :
    -(walshTotal S J' A * walshMoment S J A B) ≤ walshTotal S J A * walshMoment S J' A B := by
  rw [walshTotal_mul_walshMoment_twisted_eq S J J' A B, walshTotal_mul_walshMoment_eq S J J' A B,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  nlinarith [mul_nonneg (one_add_walshChar_nonneg B t) (dupInner_nonneg S J J' A hJ B t)]

theorem abs_walshMoment_cross_le (S : Finset ι) (J J' : ι → ℝ)
    (A : ι → E → ZMod 2) (hJ : ∀ i ∈ S, |J' i| ≤ J i) (B : E → ZMod 2) :
    |walshTotal S J A * walshMoment S J' A B| ≤ walshTotal S J' A * walshMoment S J A B :=
  abs_le.mpr ⟨neg_walshMoment_cross_le S J J' A hJ B, walshMoment_cross_le S J J' A hJ B⟩

lemma sum_hamiltonian_mul_exp (S : Finset ι) (v : ι → ℝ) (A : ι → E → ZMod 2) (β : ℝ) :
    (∑ σ : E → ZMod 2, walshHamiltonian S v A σ * Real.exp (β * walshHamiltonian S v A σ)) =
      ∑ i ∈ S, v i * walshMoment S (fun j ↦ β * v j) A (A i) := by
  calc (∑ σ : E → ZMod 2, walshHamiltonian S v A σ * Real.exp (β * walshHamiltonian S v A σ))
      = ∑ σ : E → ZMod 2, ∑ i ∈ S,
          v i * (walshChar (A i) σ * Real.exp (walshHamiltonian S (fun j ↦ β * v j) A σ)) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← walshHamiltonian_mul_left S v A β σ]
        have hH : walshHamiltonian S v A σ = ∑ i ∈ S, v i * walshChar (A i) σ := rfl
        rw [hH, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    _ = ∑ i ∈ S, ∑ σ : E → ZMod 2,
          v i * (walshChar (A i) σ * Real.exp (walshHamiltonian S (fun j ↦ β * v j) A σ)) :=
        Finset.sum_comm
    _ = ∑ i ∈ S, v i * walshMoment S (fun j ↦ β * v j) A (A i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        unfold walshMoment
        rw [Finset.mul_sum]

/-- TRD3, the sign of the slope: the numerator of the derivative in the dial of the ratio of
the total with couplings `β * (ε i * w i)` to the total with couplings `β * w i`. -/
theorem walsh_ratio_numerator_nonpos (S : Finset ι) (w ε : ι → ℝ)
    (A : ι → E → ZMod 2) (hw : ∀ i ∈ S, 0 ≤ w i) (hε : ∀ i ∈ S, |ε i| ≤ 1) {β : ℝ}
    (hβ : 0 ≤ β) :
    (∑ σ : E → ZMod 2, walshHamiltonian S (fun i ↦ ε i * w i) A σ *
          Real.exp (β * walshHamiltonian S (fun i ↦ ε i * w i) A σ)) *
        walshTotal S (fun i ↦ β * w i) A -
      walshTotal S (fun i ↦ β * (ε i * w i)) A *
        (∑ σ : E → ZMod 2, walshHamiltonian S w A σ *
          Real.exp (β * walshHamiltonian S w A σ)) ≤ 0 := by
  have hJ : ∀ j ∈ S, |β * (ε j * w j)| ≤ β * w j := by
    intro j hj
    rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg (hw j hj)]
    have h1 : |ε j| * w j ≤ w j := by
      simpa using mul_le_mul_of_nonneg_right (hε j hj) (hw j hj)
    exact mul_le_mul_of_nonneg_left h1 hβ
  rw [sum_hamiltonian_mul_exp S (fun i ↦ ε i * w i) A β, sum_hamiltonian_mul_exp S w A β,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun i hi ↦ ?_
  have hle := abs_walshMoment_cross_le S (fun j ↦ β * w j) (fun j ↦ β * (ε j * w j)) A hJ (A i)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_of_abs_le_one (hε i hi) hle) (hw i hi)
  nlinarith [h2]

lemma hasDerivAt_exp_mul (c β : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (x * c)) (c * Real.exp (β * c)) β := by
  have h := ((hasDerivAt_id β).mul_const c).exp
  have h2 : Real.exp (id β * c) * (1 * c) = c * Real.exp (β * c) := by
    simp [mul_comm]
  rw [h2] at h
  exact h

theorem hasDerivAt_walshTotal_dial (S : Finset ι) (v : ι → ℝ) (A : ι → E → ZMod 2) (β : ℝ) :
    HasDerivAt (fun x : ℝ ↦ walshTotal S (fun i ↦ x * v i) A)
      (∑ σ : E → ZMod 2, walshHamiltonian S v A σ *
        Real.exp (β * walshHamiltonian S v A σ)) β := by
  have h3 : (fun x : ℝ ↦ walshTotal S (fun i ↦ x * v i) A) =
      fun x : ℝ ↦ ∑ σ : E → ZMod 2, Real.exp (x * walshHamiltonian S v A σ) := by
    funext x
    unfold walshTotal
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [walshHamiltonian_mul_left S v A x σ]
  rw [h3]
  exact HasDerivAt.fun_sum fun σ _ ↦ hasDerivAt_exp_mul _ _

/-- TRD3.  The ratio of the total with couplings `β * (ε i * w i)` to the total with couplings
`β * w i` does not rise with the dial `β` on `[0, ∞)`. -/
theorem walshTwistRatio_antitoneOn (S : Finset ι) (w ε : ι → ℝ)
    (A : ι → E → ZMod 2) (hw : ∀ i ∈ S, 0 ≤ w i) (hε : ∀ i ∈ S, |ε i| ≤ 1) :
    AntitoneOn (fun β : ℝ ↦ walshTotal S (fun i ↦ β * (ε i * w i)) A /
      walshTotal S (fun i ↦ β * w i) A) (Set.Ici 0) := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun β : ℝ ↦ walshTotal S (fun i ↦ β * (ε i * w i)) A / walshTotal S (fun i ↦ β * w i) A)
      (((∑ σ : E → ZMod 2, walshHamiltonian S (fun i ↦ ε i * w i) A σ *
            Real.exp (x * walshHamiltonian S (fun i ↦ ε i * w i) A σ)) *
          walshTotal S (fun i ↦ x * w i) A -
        walshTotal S (fun i ↦ x * (ε i * w i)) A *
          (∑ σ : E → ZMod 2, walshHamiltonian S w A σ *
            Real.exp (x * walshHamiltonian S w A σ))) /
        walshTotal S (fun i ↦ x * w i) A ^ 2) x := fun x ↦
    (hasDerivAt_walshTotal_dial S (fun i ↦ ε i * w i) A x).div
      (hasDerivAt_walshTotal_dial S w A x) (walshTotal_pos S (fun i ↦ x * w i) A).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
  · exact fun x _ ↦ (hd x).continuousAt.continuousWithinAt
  · exact fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    refine le_of_eq_of_le (hd x).deriv ?_
    exact div_nonpos_of_nonpos_of_nonneg
      (walsh_ratio_numerator_nonpos S w ε A hw hε (Set.mem_Ioi.mp hx).le) (sq_nonneg _)

theorem walshTwistRatio_le_one (S : Finset ι) (w ε : ι → ℝ)
    (A : ι → E → ZMod 2) (hw : ∀ i ∈ S, 0 ≤ w i) (hε : ∀ i ∈ S, |ε i| ≤ 1) {β : ℝ}
    (hβ : 0 ≤ β) :
    walshTotal S (fun i ↦ β * (ε i * w i)) A / walshTotal S (fun i ↦ β * w i) A ≤ 1 := by
  have h := walshTwistRatio_antitoneOn S w ε A hw hε (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hβ) hβ
  have e1 : (fun i : ι ↦ (0 : ℝ) * (ε i * w i)) = fun i ↦ (0 : ℝ) * w i := by
    funext i
    simp
  calc walshTotal S (fun i ↦ β * (ε i * w i)) A / walshTotal S (fun i ↦ β * w i) A
      ≤ walshTotal S (fun i ↦ (0 : ℝ) * (ε i * w i)) A /
          walshTotal S (fun i ↦ (0 : ℝ) * w i) A := h
    _ = 1 := by
        rw [e1]
        exact div_self (walshTotal_pos _ _ _).ne'

section IsingGauge

open Aperanton.LatticeGaugeModel4D

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The four links of the boundary of a square, counted in `ZMod 2`. -/
def plaqLinks (p : Plaquette4D N) (e : Link4D N) : ZMod 2 :=
  (if e = (p.1, p.2.1.1) then 1 else 0) +
    (if e = (shiftSite4D p.1 p.2.1.1, p.2.1.2) then 1 else 0) +
    (if e = (shiftSite4D p.1 p.2.1.2, p.2.1.1) then 1 else 0) +
    (if e = (p.1, p.2.1.2) then 1 else 0)

lemma sum_plaqLinks_mul (p : Plaquette4D N) (σ : Link4D N → ZMod 2) :
    (∑ e : Link4D N, plaqLinks p e * σ e) = isingD1 σ p := by
  unfold plaqLinks
  simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rfl

lemma zmod2Sign_isingD1 (p : Plaquette4D N) (σ : Link4D N → ZMod 2) :
    zmod2Sign (isingD1 σ p) = walshChar (plaqLinks p) σ := by
  unfold walshChar
  rw [sum_plaqLinks_mul]

/-- TRD4.  The total of the gauge theory of the two-element group is the total of a sign
system on the links, one product of signs for each square. -/
theorem isingGaugePartition4D_eq_walshTotal (K : Plaquette4D N → ℝ)
    (ζ : Plaquette4D N → ZMod 2) :
    isingGaugePartition4D K ζ =
      walshTotal Finset.univ (fun p ↦ zmod2Sign (ζ p) * K p) (plaqLinks (N := N)) := by
  unfold isingGaugePartition4D walshTotal walshHamiltonian
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change zmod2Sign (ζ p + isingD1 σ p) * K p =
    zmod2Sign (ζ p) * K p * walshChar (plaqLinks p) σ
  rw [(zmod2Sign_add _ _).1, zmod2Sign_isingD1]
  ring

lemma isingGauge_ratio_eq (K : Plaquette4D N → ℝ) (ζ : Plaquette4D N → ZMod 2) (β : ℝ) :
    isingGaugePartition4D (fun p ↦ β * K p) ζ / isingGaugePartition4D (fun p ↦ β * K p) 0 =
      walshTotal Finset.univ (fun p ↦ β * (zmod2Sign (ζ p) * K p)) (plaqLinks (N := N)) /
        walshTotal Finset.univ (fun p ↦ β * K p) (plaqLinks (N := N)) := by
  have hnum : isingGaugePartition4D (fun p ↦ β * K p) ζ =
      walshTotal Finset.univ (fun p ↦ β * (zmod2Sign (ζ p) * K p)) (plaqLinks (N := N)) := by
    rw [isingGaugePartition4D_eq_walshTotal]
    congr 1
    funext p
    show zmod2Sign (ζ p) * (β * K p) = β * (zmod2Sign (ζ p) * K p)
    ring
  have hden : isingGaugePartition4D (fun p ↦ β * K p) 0 =
      walshTotal Finset.univ (fun p ↦ β * K p) (plaqLinks (N := N)) := by
    rw [isingGaugePartition4D_eq_walshTotal]
    congr 1
    funext p
    show zmod2Sign ((0 : Plaquette4D N → ZMod 2) p) * (β * K p) = β * K p
    simp [zmod2Sign]
  rw [hnum, hden]

/-- TRD4.  With couplings `K p ≥ 0` on the squares, the total of the gauge theory of the
two-element group with the field of twists `ζ`, over its total with no twist, does not rise
with the dial on `[0, ∞)`. -/
theorem isingGauge_twistRatio_antitoneOn (K : Plaquette4D N → ℝ) (hK : ∀ p, 0 ≤ K p)
    (ζ : Plaquette4D N → ZMod 2) :
    AntitoneOn (fun β : ℝ ↦ isingGaugePartition4D (fun p ↦ β * K p) ζ /
      isingGaugePartition4D (fun p ↦ β * K p) 0) (Set.Ici 0) := by
  have h := walshTwistRatio_antitoneOn (Finset.univ : Finset (Plaquette4D N)) K
    (fun p ↦ zmod2Sign (ζ p)) (plaqLinks (N := N)) (fun p _ ↦ hK p)
    (fun p _ ↦ abs_zmod2Sign_le_one _)
  have e : (fun β : ℝ ↦ isingGaugePartition4D (fun p ↦ β * K p) ζ /
        isingGaugePartition4D (fun p ↦ β * K p) 0) =
      fun β : ℝ ↦
        walshTotal Finset.univ (fun p ↦ β * (zmod2Sign (ζ p) * K p)) (plaqLinks (N := N)) /
          walshTotal Finset.univ (fun p ↦ β * K p) (plaqLinks (N := N)) :=
    funext fun β ↦ isingGauge_ratio_eq K ζ β
  rw [e]
  exact h

theorem isingGauge_twistRatio_le_one (K : Plaquette4D N → ℝ) (hK : ∀ p, 0 ≤ K p)
    (ζ : Plaquette4D N → ZMod 2) {β : ℝ} (hβ : 0 ≤ β) :
    isingGaugePartition4D (fun p ↦ β * K p) ζ / isingGaugePartition4D (fun p ↦ β * K p) 0 ≤
      1 := by
  rw [isingGauge_ratio_eq K ζ β]
  exact walshTwistRatio_le_one (Finset.univ : Finset (Plaquette4D N)) K
    (fun p ↦ zmod2Sign (ζ p)) (plaqLinks (N := N)) (fun p _ ↦ hK p)
    (fun p _ ↦ abs_zmod2Sign_le_one _) hβ

end IsingGauge

end

end Aperanton.TwistRatioDial
