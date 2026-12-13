/-
  Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  On a profile of one coordinate, the second derivative of the integrated slice of one block
  step is the total of its Hessian kernel times the squared norm, plus the second moment of
  the kernel times the squared increments, up to the fourth moment times the squared second
  increments.
-/
import Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D

set_option linter.style.header false

/-!
# The stiffness of the integrated slice is a second moment of its Hessian kernel

## What it binds
The Hessian form `hessForm` of the integrated slice of one block step at the unit coarse field
(Wilson's mean of the stapled kernel, read through a one-parameter subgroup), its kernel
`hessKernel` on the pairs of coarse links, the profile field `profileField`, and the kernel of
one direction `dirKernel`, the form `dirForm` and the centred coordinate `centredCoord` of the
module on gauge-null forms.

## What it proves
* `STM1` (`sum_add_right_eq`, `shift_sub_eq_sum`, `incSq`, `inc2Sq`, `sum_shift_sq_le`,
  `sum_shift_mul_shift_ge`, `crossSum_ge`, `incSq_succ`, `sum_shift_sq_ge`). ON A FINITE
  COMMUTATIVE GROUP, for a real function `g`, an element `e` and `k ≥ 0`: the squared
  increments of `g` along `k e` lie between `k² I₁ − (k⁴/4) I₂` and `k² I₁`, `I₁` the squared
  increments along `e` and `I₂` the squared second increments along `e`.
* `STM2` (`exists_nat_coord`, `coordStep`, `nsmul_coordStep_same`, `incSq_coordProfile`). A
  point of the circle is `k` or `−k` with `k² = c²`, `c` its centred coordinate; for a profile
  of the torus that reads one coordinate `ν`, the squared increments along any site `z` are
  those along `k` steps of the coordinate, `k² = c(z ν)²`.
* `STM3` (`stiffnessCoeff`, `fourthMoment`, `abs_dirForm_coordProfile_sub_le`). THE FORM OF A
  TRANSLATION-INVARIANT KERNEL ON A PROFILE OF ONE COORDINATE: with
  `κ = −½ Σ_z k z c(z ν)²` and `M₄ = Σ_z |k z| c(z ν)⁴`,
  `|Q(u) − (Σ_z k z) Σ_x u(x)² − κ I₁(u)| ≤ (1/8) M₄ I₂(u)`.
* `STM4` (`abs_hessForm_coordProfile_sub_le`, `abs_hessForm_coordProfile_sub_le_simpleGroup`).
  THE SECOND DERIVATIVE OF THE INTEGRATED SLICE ON A PROFILE OF ONE COORDINATE, on Wilson's
  measure: the Hessian form at the profile of the direction `μ` that reads the coordinate `ν`
  is the total of the kernel times the squared norm of the profile, plus THE STIFFNESS
  `κ_μν = −½ Σ_z K((0, μ), (z, μ)) c(z ν)²` times the squared increments of the profile along
  `ν`, within one eighth of the fourth moment of the kernel times the squared second
  increments; on every compact connected simple Lie group along every direction of its Lie
  algebra.

## How it meets the other roots
The module on gauge-null forms writes the form of a kernel on the profiles of one direction as
its total times the squared norm minus half its weighted squared increments, bounds the total
by the second moment over the squared side, and does not identify the coefficient of the
squared increments. This module identifies it: on a profile that varies along one coordinate
the weighted squared increments are the second moment of the kernel along that coordinate
times the squared increments of one step, and the error is the fourth moment times the squared
second increments. For a mode of the wave number `p` along `ν` the three terms are of the
orders `1`, `p²` and `p⁴` of the squared norm: this is the quadratic clause of the stiffness
theorem on these modes, FROM the fourth moment of the kernel.

## Its strength
`STM1` to `STM3` take the translations of the kernel as their one hypothesis; `STM4` takes
none: the kernel of the Hessian form is invariant under the translations of the coarse torus.
No decay of the kernel is proved here: the fourth moment stands on the right side, and its
bound, uniform in the side, is the decay of the fibre covariance of the kernel forces of two
coarse links in their distance. The value of the stiffness is not computed here. The count
read from the finish line of the named statements stays seven.

## The domain of the theorems
`STM1`: every finite commutative group. `STM2`, `STM3`: every four-dimensional torus with
nonzero sides, every pair of directions (equal or not). `STM4`: every compact second-countable
Hausdorff group with a one-parameter subgroup that is regular for the plaquette function, the
fine torus the doubled coarse torus, every sharpness and every coupling.
-/

set_option autoImplicit false

namespace Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D

open Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D

noncomputable section

/-! ## Section 1 (`STM1`). Squared increments on a finite commutative group -/

section Group

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- **`STM1` (`sum_add_right_eq`).** The sum over a finite group does not change under a
    shift. -/
theorem sum_add_right_eq (g : A → ℝ) (a : A) : ∑ x : A, g (x + a) = ∑ x : A, g x := by
  simpa using Equiv.sum_comp (Equiv.addRight a) g

omit [Fintype A] in
/-- **`STM1` (`shift_sub_eq_sum`).** The increment along `k e` is the sum of the `k` increments
    along `e`. -/
theorem shift_sub_eq_sum (g : A → ℝ) (e : A) (k : ℕ) (x : A) :
    g (x + k • e) - g x = ∑ j ∈ range k, (g (x + j • e + e) - g (x + j • e)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, succ_nsmul, ← add_assoc]
    ring

/-- **`STM1` (`incSq`).** The squared increments of `g` along `e`. -/
def incSq (g : A → ℝ) (e : A) : ℝ := ∑ x : A, (g (x + e) - g x) ^ 2

/-- **`STM1` (`inc2Sq`).** The squared second increments of `g` along `e`. -/
def inc2Sq (g : A → ℝ) (e : A) : ℝ := ∑ x : A, (g (x + e + e) - 2 * g (x + e) + g x) ^ 2

/-- **`STM1` (`sum_shift_sq_le`).** The squared increments along `k e` are at most `k²` times
    those along `e`. -/
theorem sum_shift_sq_le (g : A → ℝ) (e : A) (k : ℕ) :
    incSq g (k • e) ≤ (k : ℝ) ^ 2 * incSq g e := by
  unfold incSq
  have h1 : ∀ x : A, (g (x + k • e) - g x) ^ 2 ≤
      (k : ℝ) * ∑ j ∈ range k, (g (x + j • e + e) - g (x + j • e)) ^ 2 := by
    intro x
    rw [shift_sub_eq_sum g e k x]
    have h := sq_sum_le_card_mul_sum_sq (s := range k)
      (f := fun j ↦ g (x + j • e + e) - g (x + j • e))
    rwa [Finset.card_range] at h
  calc ∑ x : A, (g (x + k • e) - g x) ^ 2
      ≤ ∑ x : A, (k : ℝ) * ∑ j ∈ range k, (g (x + j • e + e) - g (x + j • e)) ^ 2 :=
        Finset.sum_le_sum fun x _ ↦ h1 x
    _ = (k : ℝ) * ∑ j ∈ range k, ∑ x : A, (g (x + j • e + e) - g (x + j • e)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (k : ℝ) * ∑ j ∈ range k, ∑ x : A, (g (x + e) - g x) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact sum_add_right_eq (fun x ↦ (g (x + e) - g x) ^ 2) (j • e)
    _ = (k : ℝ) ^ 2 * ∑ x : A, (g (x + e) - g x) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **`STM1` (`sum_shift_mul_shift_ge`).** The correlation of two shifts of a function is at
    least its squared norm minus half `k²` times its squared increments. -/
theorem sum_shift_mul_shift_ge (d : A → ℝ) (e : A) (j k : ℕ) (hjk : j ≤ k) :
    ∑ x : A, d x ^ 2 - 1 / 2 * ((k : ℝ) ^ 2 * incSq d e) ≤
      ∑ x : A, d (x + j • e) * d (x + k • e) := by
  have hk : k • e = j • e + (k - j) • e := by rw [← add_nsmul, Nat.add_sub_cancel' hjk]
  have h1 : ∑ x : A, d (x + j • e) * d (x + k • e) = ∑ x : A, d x * d (x + (k - j) • e) := by
    rw [← sum_add_right_eq (fun x ↦ d x * d (x + (k - j) • e)) (j • e)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hk, add_assoc]
  have hs : ∑ x : A, d (x + (k - j) • e) ^ 2 = ∑ x : A, d x ^ 2 :=
    sum_add_right_eq (fun x ↦ d x ^ 2) ((k - j) • e)
  have h2 : incSq d ((k - j) • e) =
      ∑ x : A, d (x + (k - j) • e) ^ 2 + ∑ x : A, d x ^ 2 -
        2 * ∑ x : A, d x * d (x + (k - j) • e) := by
    unfold incSq
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have h3 := sum_shift_sq_le d e (k - j)
  have h4 : ((k - j : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le k j)) 2
  have h5 : 0 ≤ incSq d e := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have h6 := mul_le_mul_of_nonneg_right h4 h5
  rw [h1]
  linarith

/-- The cross sum of the increment along `k e` with the next increment along `e`. -/
def crossSum (g : A → ℝ) (e : A) (k : ℕ) : ℝ :=
  ∑ x : A, (g (x + k • e) - g x) * (g (x + k • e + e) - g (x + k • e))

/-- **`STM1` (`crossSum_ge`).** The cross sum is at least `k I₁ − (k³/2) I₂`. -/
theorem crossSum_ge (g : A → ℝ) (e : A) (k : ℕ) :
    (k : ℝ) * incSq g e - (k : ℝ) ^ 3 / 2 * inc2Sq g e ≤ crossSum g e k := by
  have hD2 : inc2Sq g e = incSq (fun x ↦ g (x + e) - g x) e := by
    change ∑ x : A, (g (x + e + e) - 2 * g (x + e) + g x) ^ 2 =
      ∑ x : A, ((g (x + e + e) - g (x + e)) - (g (x + e) - g x)) ^ 2
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have h1 : crossSum g e k = ∑ j ∈ range k, ∑ x : A,
      (g (x + j • e + e) - g (x + j • e)) * (g (x + k • e + e) - g (x + k • e)) := by
    unfold crossSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [shift_sub_eq_sum g e k x, Finset.sum_mul]
  have h2 : ∀ j ∈ range k,
      incSq g e - 1 / 2 * ((k : ℝ) ^ 2 * incSq (fun x ↦ g (x + e) - g x) e) ≤
        ∑ x : A, (g (x + j • e + e) - g (x + j • e)) * (g (x + k • e + e) - g (x + k • e)) :=
    fun j hj ↦ sum_shift_mul_shift_ge (fun x ↦ g (x + e) - g x) e j k
      (Finset.mem_range.mp hj).le
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  have h4 : (k : ℝ) * (incSq g e - 1 / 2 * ((k : ℝ) ^ 2 * incSq (fun x ↦ g (x + e) - g x) e)) =
      (k : ℝ) * incSq g e - (k : ℝ) ^ 3 / 2 * incSq (fun x ↦ g (x + e) - g x) e := by ring
  rw [h1, hD2]
  linarith

/-- **`STM1` (`incSq_succ`).** The squared increments along `(k + 1) e` are those along `k e`,
    twice the cross sum, and those along `e`. -/
theorem incSq_succ (g : A → ℝ) (e : A) (k : ℕ) :
    incSq g ((k + 1) • e) = incSq g (k • e) + 2 * crossSum g e k + incSq g e := by
  unfold incSq crossSum
  have hsq : ∑ x : A, (g (x + k • e + e) - g (x + k • e)) ^ 2 =
      ∑ x : A, (g (x + e) - g x) ^ 2 :=
    sum_add_right_eq (fun x ↦ (g (x + e) - g x) ^ 2) (k • e)
  rw [← hsq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [succ_nsmul, ← add_assoc]
  ring

/-- **`STM1` (`sum_shift_sq_ge`).** The squared increments along `k e` are at least
    `k² I₁ − (k⁴/4) I₂`. -/
theorem sum_shift_sq_ge (g : A → ℝ) (e : A) (k : ℕ) :
    (k : ℝ) ^ 2 * incSq g e - (k : ℝ) ^ 4 / 4 * inc2Sq g e ≤ incSq g (k • e) := by
  have hD2nn : 0 ≤ inc2Sq g e := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  induction k with
  | zero => simp [incSq]
  | succ k ih =>
    have hcross := crossSum_ge g e k
    have hpoly : ((k : ℝ) + 1) ^ 4 / 4 * inc2Sq g e =
        (k : ℝ) ^ 4 / 4 * inc2Sq g e + (k : ℝ) ^ 3 * inc2Sq g e +
          (6 * (k : ℝ) ^ 2 + 4 * k + 1) / 4 * inc2Sq g e := by ring
    have hnn : 0 ≤ (6 * (k : ℝ) ^ 2 + 4 * k + 1) / 4 * inc2Sq g e :=
      mul_nonneg (by positivity) hD2nn
    have hsq : ((k : ℝ) + 1) ^ 2 * incSq g e =
        (k : ℝ) ^ 2 * incSq g e + 2 * ((k : ℝ) * incSq g e) + incSq g e := by ring
    rw [incSq_succ g e k]
    push_cast
    linarith

end Group

/-! ## Section 2 (`STM2`). A profile of one coordinate of the torus -/

/-- **`STM2` (`exists_nat_coord`).** A point of the circle is `k` or `−k` for a natural `k`
    whose square is the square of its centred coordinate. -/
theorem exists_nat_coord {n : ℕ} (t : ZMod n) :
    ∃ k : ℕ, (t = (k : ZMod n) ∨ t = -(k : ZMod n)) ∧
      centredCoord t ^ 2 = (k : ℝ) ^ 2 ∧ centredCoord t ^ 4 = (k : ℝ) ^ 4 := by
  obtain ⟨k, hk⟩ := Int.eq_nat_or_neg t.valMinAbs
  have h := ZMod.coe_valMinAbs t
  refine ⟨k, ?_, ?_, ?_⟩
  · rcases hk with hk | hk
    · left
      rw [hk, Int.cast_natCast] at h
      exact h.symm
    · right
      rw [hk, Int.cast_neg, Int.cast_natCast] at h
      exact h.symm
  · unfold centredCoord
    rcases hk with hk | hk <;> rw [hk] <;> push_cast <;> ring
  · unfold centredCoord
    rcases hk with hk | hk <;> rw [hk] <;> push_cast <;> ring

/-- **`STM2` (`coordStep`).** One step of the coordinate `ν` of the torus. -/
def coordStep {N : Fin 4 → ℕ} (ν : Fin 4) : Site4D N := Pi.single ν 1

/-- **`STM2` (`nsmul_coordStep_same`).** `k` steps of the coordinate `ν` have the coordinate
    `k`. -/
theorem nsmul_coordStep_same {N : Fin 4 → ℕ} (ν : Fin 4) (k : ℕ) :
    (k • (coordStep ν : Site4D N)) ν = (k : ZMod (N ν)) := by
  simp [coordStep]

/-- **`STM2` (`incSq_coordProfile`).** For a profile that reads the coordinate `ν` alone, the
    squared increments along a site `z` with `z ν = ± k` are those along `k` steps of the
    coordinate. -/
theorem incSq_coordProfile {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ν : Fin 4)
    (u : Site4D N → ℝ) (hu : ∀ x y : Site4D N, x ν = y ν → u x = u y) (z : Site4D N) (k : ℕ)
    (hk : z ν = (k : ZMod (N ν)) ∨ z ν = -(k : ZMod (N ν))) :
    incSq u z = incSq u (k • coordStep ν) := by
  unfold incSq
  rcases hk with hk | hk
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hu (x + z) (x + k • coordStep ν)
      (by rw [Pi.add_apply, Pi.add_apply, hk, nsmul_coordStep_same])]
  · rw [← sum_add_right_eq (fun x ↦ (u (x + z) - u x) ^ 2) (k • coordStep ν)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hu (x + k • coordStep ν + z) x
      (by rw [Pi.add_apply, Pi.add_apply, hk, nsmul_coordStep_same, add_neg_cancel_right])]
    ring

/-! ## Section 3 (`STM3`). The form of a kernel on a profile of one coordinate -/

/-- **`STM3` (`stiffnessCoeff`).** THE STIFFNESS of the kernel of the direction `μ` along the
    coordinate `ν`: minus half its second moment in the centred coordinate. -/
def stiffnessCoeff {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (q : Link4D N → Link4D N → ℝ)
    (μ ν : Fin 4) : ℝ :=
  -(1 / 2) * ∑ z : Site4D N, dirKernel q μ z * centredCoord (z ν) ^ 2

/-- **`STM3` (`fourthMoment`).** The fourth moment of the absolute kernel of the direction `μ`
    along the coordinate `ν`. -/
def fourthMoment {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (q : Link4D N → Link4D N → ℝ)
    (μ ν : Fin 4) : ℝ :=
  ∑ z : Site4D N, |dirKernel q μ z| * centredCoord (z ν) ^ 4

/-- **`STM3` (`abs_dirForm_coordProfile_sub_le`).** THE FORM ON A PROFILE OF ONE COORDINATE:
    the total of the kernel times the squared norm, plus the stiffness times the squared
    increments, within one eighth of the fourth moment times the squared second
    increments. -/
theorem abs_dirForm_coordProfile_sub_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (μ ν : Fin 4) (u : Site4D N → ℝ) (hu : ∀ x y : Site4D N, x ν = y ν → u x = u y) :
    |dirForm q μ u -
        ((∑ z : Site4D N, dirKernel q μ z) * ∑ x : Site4D N, u x ^ 2 +
          stiffnessCoeff q μ ν * incSq u (coordStep ν))| ≤
      1 / 8 * (fourthMoment q μ ν * inc2Sq u (coordStep ν)) := by
  have hD₂nn : 0 ≤ inc2Sq u (coordStep ν) := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have key : ∀ z : Site4D N,
      |incSq u z - centredCoord (z ν) ^ 2 * incSq u (coordStep ν)| ≤
        centredCoord (z ν) ^ 4 / 4 * inc2Sq u (coordStep ν) := by
    intro z
    obtain ⟨k, hk, h2, h4⟩ := exists_nat_coord (z ν)
    rw [incSq_coordProfile ν u hu z k hk, h2, h4, abs_le]
    have hup := sum_shift_sq_le u (coordStep ν) k
    have hlo := sum_shift_sq_ge u (coordStep ν) k
    have hnn : 0 ≤ (k : ℝ) ^ 4 / 4 * inc2Sq u (coordStep ν) :=
      mul_nonneg (by positivity) hD₂nn
    constructor <;> linarith
  rw [dirForm_eq_total_mul_sq_sub_half_increments q hT μ u]
  have hre : (∑ z : Site4D N, dirKernel q μ z) * ∑ x : Site4D N, u x ^ 2 -
        1 / 2 * ∑ z : Site4D N, dirKernel q μ z * ∑ x : Site4D N, (u (x + z) - u x) ^ 2 -
      ((∑ z : Site4D N, dirKernel q μ z) * ∑ x : Site4D N, u x ^ 2 +
        stiffnessCoeff q μ ν * incSq u (coordStep ν)) =
      -(1 / 2) * ∑ z : Site4D N, dirKernel q μ z *
        (incSq u z - centredCoord (z ν) ^ 2 * incSq u (coordStep ν)) := by
    have h : ∑ z : Site4D N, dirKernel q μ z *
          (incSq u z - centredCoord (z ν) ^ 2 * incSq u (coordStep ν)) =
        ∑ z : Site4D N, dirKernel q μ z * ∑ x : Site4D N, (u (x + z) - u x) ^ 2 -
          (∑ z : Site4D N, dirKernel q μ z * centredCoord (z ν) ^ 2) *
            incSq u (coordStep ν) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      change dirKernel q μ z * (incSq u z - centredCoord (z ν) ^ 2 * incSq u (coordStep ν)) =
        dirKernel q μ z * incSq u z -
          dirKernel q μ z * centredCoord (z ν) ^ 2 * incSq u (coordStep ν)
      ring
    rw [h]
    unfold stiffnessCoeff
    ring
  rw [hre, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc 1 / 2 * |∑ z : Site4D N, dirKernel q μ z *
          (incSq u z - centredCoord (z ν) ^ 2 * incSq u (coordStep ν))|
      ≤ 1 / 2 * ∑ z : Site4D N, |dirKernel q μ z| *
          (centredCoord (z ν) ^ 4 / 4 * inc2Sq u (coordStep ν)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (key z) (abs_nonneg _)
    _ = 1 / 8 * (fourthMoment q μ ν * inc2Sq u (coordStep ν)) := by
        unfold fourthMoment
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by ring

/-! ## Section 4 (`STM4`). The integrated slice of one block step on Wilson's measure -/

/-- **`STM4` (`abs_hessForm_coordProfile_sub_le`).** THE SECOND DERIVATIVE OF THE INTEGRATED
    SLICE ON A PROFILE OF ONE COORDINATE: the Hessian form at the profile of the direction `μ`
    that reads the coordinate `ν` is the total of its kernel times the squared norm, plus the
    stiffness of the kernel times the squared increments along `ν`, within one eighth of the
    fourth moment of the kernel times the squared second increments. -/
theorem abs_hessForm_coordProfile_sub_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (a β : ℝ) (R : OneParamRegular G s) (μ ν : Fin 4) (u : Site4D Nc → ℝ)
    (hu : ∀ x y : Site4D Nc, x ν = y ν → u x = u y) :
    |hessForm G a β Nf R (profileField μ u) (profileField μ u) -
        ((∑ z : Site4D Nc, dirKernel (hessKernel G a β Nf R) μ z) *
            ∑ x : Site4D Nc, u x ^ 2 +
          stiffnessCoeff (N := Nc) (hessKernel G a β Nf R) μ ν * incSq u (coordStep ν))| ≤
      1 / 8 * (fourthMoment (N := Nc) (hessKernel G a β Nf R) μ ν * inc2Sq u (coordStep ν)) := by
  rw [hessForm_profileField G hs a β R μ u]
  exact abs_dirForm_coordProfile_sub_le (hessKernel G a β Nf R)
    (fun z x y μ ν ↦ hessKernel_translation G hNf a β R z x y μ ν) μ ν u hu

/-- **`STM4` (`abs_hessForm_coordProfile_sub_le_simpleGroup`).** The same on every simple group
    of the target, along the one-parameter subgroup of every vector of the tangent space of
    its matrix range. -/
theorem abs_hessForm_coordProfile_sub_le_simpleGroup {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (X : rangeTangent L)
    (μ ν : Fin 4) (u : Site4D Nc → ℝ) (hu : ∀ x y : Site4D Nc, x ν = y ν → u x = u y) :
    |hessForm (carrierRange L) a β Nf (simpleGroupOneParamRegular L X) (profileField μ u)
          (profileField μ u) -
        ((∑ z : Site4D Nc, dirKernel
            (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ z) *
            ∑ x : Site4D Nc, u x ^ 2 +
          stiffnessCoeff (N := Nc)
              (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ ν *
            incSq u (coordStep ν))| ≤
      1 / 8 * (fourthMoment (N := Nc)
          (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ ν *
        inc2Sq u (coordStep ν)) :=
  abs_hessForm_coordProfile_sub_le (carrierRange L) hNf (continuous_matrixPlaq L) a β
    (simpleGroupOneParamRegular L X) μ ν u hu

end

end Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
