/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.DoublingOfASideOfTheTorusWithTheTurnsOfItsPlanes4D
import Aperanton.TracesAroundThePlaquettesOfAnEvenTorusAgainstTheIntegralsAtItsSites4D
import Aperanton.LayerOfSU2WithItsWeightCutAtASpinAndItsDistanceFromTheLayer4D
import Aperanton.LayerOfSU2CutAtTheSpinThreeSplitByTheFirstTwoLinksInARank4D

/-!
# The torus of SU(2) with signs at its planes, from the sums over the winding classes at its sites

Namespace `Aperanton.TorusOfSU2FromTheWindingClasses4D`.

## What it binds

SU(2) with the weight of Wilson `exp (β tr)` at a coupling `β ≥ 0` and with EVERY SPIN of its
expansion, on the torus `N ^ 4` with an even side `N`. An assignment `φ` puts a label `φ p` (twice a
spin) on every plaquette `p`; `cutCoef m β` is the coefficient of the character `χ_m` in the weight
over its mean. The WINDING CLASS `wind φ` of an assignment is a vector of six parities: for every
coordinate plane, the parity of the sum of the labels on the plaquettes at the origin of this plane.
`classSite hN β K k c` is the sum over the assignments of the class `c` with labels at most `K` of
the product of the coefficients times the integral at the sites of one parity `k`
(`spinSiteIntegral`), a sum of numbers that are not negative.

## What it proves

1. `spinChar_su2Sign`, `prod_spinChar_corner`: a sign `-1` at the corner of a plane multiplies the
   term of an assignment by `-1` to the power of its winding parity in this plane.
2. `cutTorus_eq_cls`, `abs_classInt_le`: the partition function with signs `s` and with the weight
   cut at the label `K` is the sum over the 64 classes `c` of `sgn (s . c)` times a class sum, and
   the class sum is at most every common bound of `classSite` at the even and at the odd sites.
3. `Dom`, `threeMeans_le_of_dom`: THE THREE MEANS OF SQUARES RISE WITH THE CLASS SUMS. If
   `|u c| ≤ B c` for every class, the three means of squares of the transform of `u` are at most
   those of the transform of `B`.
4. `tendsto_cutTorus`, `threeMeans_su2TorusZ_le`: with all spins, for every bound `B` of the class
   sums at the sites at all large `K`, the three means of the 64 partition functions of the torus
   are at most `tiltZ ^ (8 * plaquettes)` times the three means of the transform of `B`.
5. `su2_halfBox_le_of_classes`, `su2_swapDefect4D_le_of_classes`: THE BOX FROM 64 NUMBERS. Under the
   same bound `B`, `swapDefect4D β N ≤ 2 log (threeMeans B) - log (Z_full / tiltZ ^ (16 * n))`, `n`
   the number of the plaquettes of the torus `N ^ 4`.

## The proof

The coefficients of a square are the convolution of the coefficients with themselves, and a mean
over the sign of one plane keeps the coefficients of the classes that are even in this plane. Both
steps keep the order `|u c| ≤ B c`, and at the end the value is the sum of the coefficients. The
class sum is bounded by the square root of the sums at the even and at the odd sites. The error of
the weight cut at the label `K` tends to zero uniformly on the group.

## The use

For the side `N = 2` this is the box of the second rung: what is asked are upper bounds of the class
sums at one site parity, sums of terms that are not negative, and a lower bound of the partition
function of the torus `4 ^ 4`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.CentreFluxSwapSplit4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSU2Sectors4D Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.DoublingOfASideOfTheTorusWithTheTurnsOfItsPlanes4D
open Aperanton.TracesAroundPlaquettesAndTheirSites4D
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)

namespace Aperanton.TorusOfSU2FromTheWindingClasses4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Part 1. Signs -/

section Signs

/-- The sign of a parity. -/
def sgn (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

lemma sgn_zero : sgn 0 = 1 := ite_eq_left rfl

lemma sgn_one : sgn 1 = -1 := ite_eq_right (by decide)

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rw [add_zero, sgn_zero, one_mul]
  · rw [zero_add, sgn_zero, one_mul]
  · rw [add_zero, sgn_zero, mul_one]
  · rw [h2, sgn_zero, sgn_one]
    norm_num

lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases zmod2_cases a with rfl | rfl
  · rw [sgn_zero, one_mul]
  · rw [sgn_one]
    norm_num

lemma abs_sgn (a : ZMod 2) : |sgn a| = 1 := by
  rcases zmod2_cases a with rfl | rfl
  · rw [sgn_zero, abs_one]
  · rw [sgn_one, abs_neg, abs_one]

lemma sgn_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, sgn_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

/-- The characters of two consecutive labels at `-u`. -/
lemma spinChar_negOne_mul (u : SU2Group) (m : ℕ) :
    spinChar m (su2NegOne * u) = sgn (m : ZMod 2) * spinChar m u ∧
      spinChar (m + 1) (su2NegOne * u) = sgn ((m + 1 : ℕ) : ZMod 2) * spinChar (m + 1) u := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [spinChar_zero, spinChar_zero, Nat.cast_zero, sgn_zero, one_mul]
    · rw [zero_add, spinChar_one, spinChar_one, Nat.cast_one, sgn_one, charPlaq_negOne_mul,
        neg_one_mul]
  | succ m ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨h1, ?_⟩
    have e1 : sgn ((m + 1 : ℕ) : ZMod 2) = -sgn (m : ZMod 2) := by
      rw [Nat.cast_add_one, sgn_add, sgn_one, mul_neg_one]
    have e2 : sgn ((m + 1 + 1 : ℕ) : ZMod 2) = sgn (m : ZMod 2) := by
      rw [Nat.cast_add_one, sgn_add, e1, sgn_one]
      ring
    have a1 := spinChar_add_two m (su2NegOne * u)
    have a2 := spinChar_add_two m u
    rw [e1] at h1
    rw [h0, h1, charPlaq_negOne_mul] at a1
    change spinChar (m + 2) (su2NegOne * u) = _ * spinChar (m + 2) u
    rw [e2, a1, a2]
    ring

/-- The character of the label `m` at a sign times `u`. -/
lemma spinChar_su2Sign (m : ℕ) (b : ZMod 2) (u : SU2Group) :
    spinChar m (su2Sign b * u) = sgn ((m : ZMod 2) * b) * spinChar m u := by
  rcases zmod2_cases b with rfl | rfl
  · rw [show su2Sign 0 = 1 from ite_eq_right (by decide), one_mul, mul_zero, sgn_zero, one_mul]
  · rw [show su2Sign 1 = su2NegOne from ite_eq_left rfl, mul_one, (spinChar_negOne_mul u m).1]

/-- The pairing of two vectors of parities over the six planes. -/
def pair (c s : Pl → ZMod 2) : ZMod 2 := ∑ P, c P * s P

lemma pair_add (c d s : Pl → ZMod 2) : pair (c + d) s = pair c s + pair d s := by
  unfold pair
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun P _ ↦ add_mul (c P) (d P) (s P)

lemma pair_zero (c : Pl → ZMod 2) : pair c 0 = 0 :=
  Finset.sum_eq_zero fun P _ ↦ mul_zero (c P)

lemma pair_update (c s : Pl → ZMod 2) (P : Pl) (t : ZMod 2) :
    pair c (Function.update s P t) = c P * t + ∑ Q ∈ Finset.univ.erase P, c Q * s Q := by
  have h := Finset.add_sum_erase Finset.univ (fun Q ↦ c Q * Function.update s P t Q)
    (Finset.mem_univ P)
  beta_reduce at h
  rw [Function.update_self] at h
  unfold pair
  rw [← h]
  refine congrArg (c P * t + ·) (Finset.sum_congr rfl fun Q hQ ↦ ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hQ)]

end Signs

/-! ## Part 2. The class sums of a weight cut at a label -/

section Classes

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The winding class of an assignment of labels: for every plane, the parity of the sum of the
labels on the plaquettes at the origin of this plane. -/
def wind (φ : Plaquette4D N → ℕ) (P : Pl) : ZMod 2 :=
  ∑ x : Site4D N, if x P.1.1 = 0 ∧ x P.1.2 = 0 then (φ (x, P) : ZMod 2) else 0

/-- **The signs at the corners of the planes see the winding class alone.** -/
lemma prod_spinChar_corner (φ : Plaquette4D N → ℕ) (s : Pl → ZMod 2)
    (V : Plaquette4D N → SU2Group) :
    ∏ p, spinChar (φ p) (corner (fun P ↦ su2Sign (s P)) p * V p) =
      sgn (pair (wind φ) s) * ∏ p, spinChar (φ p) (V p) := by
  have h : ∀ p : Plaquette4D N, spinChar (φ p) (corner (fun P ↦ su2Sign (s P)) p * V p) =
      sgn ((if p.1 p.2.1.1 = 0 ∧ p.1 p.2.1.2 = 0 then (φ p : ZMod 2) else 0) * s p.2) *
        spinChar (φ p) (V p) := by
    intro p
    unfold corner
    split_ifs
    · exact spinChar_su2Sign (φ p) (s p.2) (V p)
    · rw [one_mul, zero_mul, sgn_zero, one_mul]
  have e : ∑ p : Plaquette4D N,
      (if p.1 p.2.1.1 = 0 ∧ p.1 p.2.1.2 = 0 then (φ p : ZMod 2) else 0) * s p.2 =
        pair (wind φ) s := by
    unfold pair wind
    simp only [Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_comm
  simp_rw [h]
  rw [Finset.prod_mul_distrib, ← sgn_sum, e]

/-- The assignments of labels at most `K`. -/
def labels (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (K : ℕ) : Finset (Plaquette4D N → ℕ) :=
  Fintype.piFinset fun _ ↦ Finset.range (K + 1)

/-- The product of the coefficients of an assignment. -/
def coef (β : ℝ) (φ : Plaquette4D N → ℕ) : ℝ := ∏ p, cutCoef (φ p) β

lemma coef_nonneg {β : ℝ} (hβ : 0 ≤ β) (φ : Plaquette4D N → ℕ) : 0 ≤ coef β φ :=
  Finset.prod_nonneg fun p _ ↦ mul_nonneg (by positivity) (spinLevel_nonneg (φ p) hβ)

/-- The integral over the torus of the characters of an assignment. -/
def plaqInt (φ : Plaquette4D N → ℕ) : ℝ :=
  ∫ U, ∏ p, spinChar (φ p) (plaquetteHolonomy4D U p) ∂(linkHaar4D SU2Group N)

/-- The part of one winding class of the partition function. -/
def classInt (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (β : ℝ) (K : ℕ) (c : Pl → ZMod 2) : ℝ :=
  ∑ φ ∈ (labels N K).filter fun φ ↦ wind φ = c, coef β φ * plaqInt φ

/-- The part of one winding class of the sum at the sites of the parity `k`. -/
def classSite (hN : ∀ μ, 2 ∣ N μ) (β : ℝ) (K : ℕ) (k : ZMod 2) (c : Pl → ZMod 2) : ℝ :=
  ∑ φ ∈ (labels N K).filter fun φ ↦ wind φ = c, coef β φ * spinSiteIntegral hN φ k

lemma classSite_nonneg (hN : ∀ μ, 2 ∣ N μ) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (k : ZMod 2)
    (c : Pl → ZMod 2) : 0 ≤ classSite hN β K k c :=
  Finset.sum_nonneg fun φ _ ↦ mul_nonneg (coef_nonneg hβ φ) (spinSiteIntegral_nonneg hN φ k)

/-- **The class sum is at most every common bound of the sums at the even and at the odd
sites.** -/
theorem abs_classInt_le (hN : ∀ μ, 2 ∣ N μ) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (c : Pl → ZMod 2)
    {B : ℝ} (hB : ∀ k, classSite hN β K k c ≤ B) : |classInt N β K c| ≤ B := by
  have h := sq_sum_integral_prod_spinChar_le hN ((labels N K).filter fun φ ↦ wind φ = c)
    (c := coef β) fun φ _ ↦ coef_nonneg hβ φ
  have h0 : 0 ≤ B := (classSite_nonneg hN hβ K 0 c).trans (hB 0)
  refine abs_le_of_sq_le_sq ?_ h0
  calc classInt N β K c ^ 2 ≤ classSite hN β K 0 c * classSite hN β K 1 c := h
    _ ≤ B * B := mul_le_mul (hB 0) (hB 1) (classSite_nonneg hN hβ K 1 c) h0
    _ = B ^ 2 := (sq B).symm

/-- The sum over the classes with the signs of a vector of parities. -/
def cls (u : (Pl → ZMod 2) → ℝ) (s : Pl → ZMod 2) : ℝ := ∑ c, sgn (pair c s) * u c

/-- The partition function with the weight over its mean cut at the label `K` and with signs at the
corners of the planes. -/
def cutTorus (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (β : ℝ) (K : ℕ) (s : Pl → ZMod 2) : ℝ :=
  ∫ U, ∏ p, cutW K β (corner (fun P ↦ su2Sign (s P)) p * plaquetteHolonomy4D U p)
    ∂(linkHaar4D SU2Group N)

lemma cutW_range (K : ℕ) (β : ℝ) (g : SU2Group) :
    cutW K β g = ∑ m ∈ Finset.range (K + 1), cutCoef m β * spinChar m g :=
  Fin.sum_univ_eq_sum_range (fun m ↦ cutCoef m β * spinChar m g) (K + 1)

lemma prod_cutW (β : ℝ) (K : ℕ) (s : Pl → ZMod 2) (V : Plaquette4D N → SU2Group) :
    ∏ p, cutW K β (corner (fun P ↦ su2Sign (s P)) p * V p) =
      ∑ φ ∈ labels N K, coef β φ * (sgn (pair (wind φ) s) * ∏ p, spinChar (φ p) (V p)) := by
  simp_rw [cutW_range]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [Finset.prod_mul_distrib, prod_spinChar_corner]
  rfl

/-- **The partition function with signs is the transform of the class sums.** -/
theorem cutTorus_eq_cls (β : ℝ) (K : ℕ) (s : Pl → ZMod 2) :
    cutTorus N β K s = cls (classInt N β K) s := by
  have hc : ∀ φ : Plaquette4D N → ℕ, Continuous fun U : Link4D N → SU2Group ↦
      ∏ p, spinChar (φ p) (plaquetteHolonomy4D U p) := fun φ ↦
    continuous_finsetProd _ fun p _ ↦
      (continuous_spinChar (φ p)).comp (continuous_plaquetteHolonomy4D SU2Group p)
  have h1 : cutTorus N β K s =
      ∑ φ ∈ labels N K, coef β φ * (sgn (pair (wind φ) s) * plaqInt φ) := by
    unfold cutTorus plaqInt
    have hi : ∀ φ ∈ labels N K, Integrable (fun U : Link4D N → SU2Group ↦ coef β φ *
        (sgn (pair (wind φ) s) * ∏ p, spinChar (φ p) (plaquetteHolonomy4D U p)))
        (linkHaar4D SU2Group N) := fun φ _ ↦
      integrable_of_cont (continuous_const.mul (continuous_const.mul (hc φ)))
    simp_rw [prod_cutW]
    rw [integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun φ _ ↦ by rw [integral_const_mul, integral_const_mul]
  rw [h1, ← Finset.sum_fiberwise (labels N K) fun φ ↦ wind φ]
  unfold cls classInt
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ hφ ↦ ?_
  rw [(Finset.mem_filter.mp hφ).2]
  ring

end Classes

/-! ## Part 3. The three means of squares rise with the class sums -/

section Means

/-- `f` and `F` are the transforms of two families of numbers, the first bounded by the second. -/
def Dom (f F : (Pl → ZMod 2) → ℝ) : Prop :=
  ∃ u B : (Pl → ZMod 2) → ℝ, (∀ c, |u c| ≤ B c) ∧ f = cls u ∧ F = cls B

lemma cls_sq (u : (Pl → ZMod 2) → ℝ) (s : Pl → ZMod 2) :
    cls u s ^ 2 = cls (fun c ↦ ∑ d, u d * u (c + d)) s := by
  have h : ∀ d : Pl → ZMod 2, ∑ e, sgn (pair d s) * u d * (sgn (pair e s) * u e) =
      ∑ c, sgn (pair c s) * (u d * u (c + d)) := by
    intro d
    rw [← Equiv.sum_comp (Equiv.addRight d) fun e ↦
      sgn (pair d s) * u d * (sgn (pair e s) * u e)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change sgn (pair d s) * u d * (sgn (pair (c + d) s) * u (c + d)) = _
    have e1 : sgn (pair (c + d) s) = sgn (pair c s) * sgn (pair d s) := by
      rw [pair_add, sgn_add]
    rw [e1]
    linear_combination (sgn (pair c s) * u d * u (c + d)) * sgn_mul_self (pair d s)
  unfold cls
  rw [sq, Finset.sum_mul_sum]
  simp_rw [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm

lemma Dom.sq {f F : (Pl → ZMod 2) → ℝ} (h : Dom f F) :
    Dom (fun s ↦ f s ^ 2) fun s ↦ F s ^ 2 := by
  obtain ⟨u, B, hu, rfl, rfl⟩ := h
  refine ⟨fun c ↦ ∑ d, u d * u (c + d), fun c ↦ ∑ d, B d * B (c + d), fun c ↦ ?_,
    funext (cls_sq u), funext (cls_sq B)⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (hu d) (hu _) (abs_nonneg _) ((abs_nonneg _).trans (hu d))

/-- The mean over the sign of one plane. -/
def signMean (P : Pl) (f : (Pl → ZMod 2) → ℝ) (s : Pl → ZMod 2) : ℝ :=
  (f (Function.update s P 0) + f (Function.update s P 1)) / 2

lemma mean_cls (P : Pl) (u : (Pl → ZMod 2) → ℝ) (s : Pl → ZMod 2) :
    signMean P (cls u) s = cls (fun c ↦ if c P = 0 then u c else 0) s := by
  unfold signMean cls
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hs := pair_update c s P (s P)
  rw [Function.update_eq_self] at hs
  rw [pair_update, pair_update, hs, mul_zero, mul_one, zero_add]
  beta_reduce
  rcases zmod2_cases (c P) with h | h
  · rw [h, zero_mul, zero_add, ite_eq_left rfl]
    ring
  · have h1 : ¬(1 : ZMod 2) = 0 := by decide
    rw [h, ite_eq_right h1, sgn_add 1, sgn_one]
    ring

lemma Dom.mean {f F : (Pl → ZMod 2) → ℝ} (h : Dom f F) (P : Pl) :
    Dom (signMean P f) (signMean P F) := by
  obtain ⟨u, B, hu, rfl, rfl⟩ := h
  refine ⟨fun c ↦ if c P = 0 then u c else 0, fun c ↦ if c P = 0 then B c else 0, fun c ↦ ?_,
    funext (mean_cls P u), funext (mean_cls P B)⟩
  beta_reduce
  split_ifs
  · exact hu c
  · rw [abs_zero]

lemma Dom.apply_le {f F : (Pl → ZMod 2) → ℝ} (h : Dom f F) (s : Pl → ZMod 2) : f s ≤ F 0 := by
  obtain ⟨u, B, hu, rfl, rfl⟩ := h
  unfold cls
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [pair_zero, sgn_zero, one_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_sgn, one_mul]
  exact hu c

variable (a b c d e g t : ZMod 2)

lemma update_p03 : Function.update (six a b c d e g) p03 t = six t b c d e g := by
  refine funext (forall_pl ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [Function.update_of_ne (by decide), six_p01, six_p01]
  · rw [Function.update_of_ne (by decide), six_p02, six_p02]
  · rw [Function.update_self, six_p03]
  · rw [Function.update_of_ne (by decide), six_p12, six_p12]
  · rw [Function.update_of_ne (by decide), six_p13, six_p13]
  · rw [Function.update_of_ne (by decide), six_p23, six_p23]

lemma update_p02 : Function.update (six a b c d e g) p02 t = six a t c d e g := by
  refine funext (forall_pl ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [Function.update_of_ne (by decide), six_p01, six_p01]
  · rw [Function.update_self, six_p02]
  · rw [Function.update_of_ne (by decide), six_p03, six_p03]
  · rw [Function.update_of_ne (by decide), six_p12, six_p12]
  · rw [Function.update_of_ne (by decide), six_p13, six_p13]
  · rw [Function.update_of_ne (by decide), six_p23, six_p23]

lemma update_p23 : Function.update (six a b c d e g) p23 t = six a b t d e g := by
  refine funext (forall_pl ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [Function.update_of_ne (by decide), six_p01, six_p01]
  · rw [Function.update_of_ne (by decide), six_p02, six_p02]
  · rw [Function.update_of_ne (by decide), six_p03, six_p03]
  · rw [Function.update_of_ne (by decide), six_p12, six_p12]
  · rw [Function.update_of_ne (by decide), six_p13, six_p13]
  · rw [Function.update_self, six_p23]

lemma update_p01 : Function.update (six a b c d e g) p01 t = six a b c t e g := by
  refine funext (forall_pl ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [Function.update_self, six_p01]
  · rw [Function.update_of_ne (by decide), six_p02, six_p02]
  · rw [Function.update_of_ne (by decide), six_p03, six_p03]
  · rw [Function.update_of_ne (by decide), six_p12, six_p12]
  · rw [Function.update_of_ne (by decide), six_p13, six_p13]
  · rw [Function.update_of_ne (by decide), six_p23, six_p23]

lemma update_p12 : Function.update (six a b c d e g) p12 t = six a b c d t g := by
  refine funext (forall_pl ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [Function.update_of_ne (by decide), six_p01, six_p01]
  · rw [Function.update_of_ne (by decide), six_p02, six_p02]
  · rw [Function.update_of_ne (by decide), six_p03, six_p03]
  · rw [Function.update_self, six_p12]
  · rw [Function.update_of_ne (by decide), six_p13, six_p13]
  · rw [Function.update_of_ne (by decide), six_p23, six_p23]

lemma update_p13 : Function.update (six a b c d e g) p13 t = six a b c d e t := by
  refine funext (forall_pl ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [Function.update_of_ne (by decide), six_p01, six_p01]
  · rw [Function.update_of_ne (by decide), six_p02, six_p02]
  · rw [Function.update_of_ne (by decide), six_p03, six_p03]
  · rw [Function.update_of_ne (by decide), six_p12, six_p12]
  · rw [Function.update_self, six_p13]
  · rw [Function.update_of_ne (by decide), six_p23, six_p23]

lemma sum_zmod2 (f : ZMod 2 → ℝ) : ∑ x, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

lemma six_zero : six (0 : ZMod 2) 0 0 0 0 0 = 0 :=
  funext (forall_pl (six_p01 0 0 0 0 0 0) (six_p02 0 0 0 0 0 0) (six_p03 0 0 0 0 0 0)
    (six_p12 0 0 0 0 0 0) (six_p13 0 0 0 0 0 0) (six_p23 0 0 0 0 0 0))

/-- The mean over the signs of the three planes that contain the axis `1`. -/
lemma mean_three (h : (Pl → ZMod 2) → ℝ) :
    (∑ y : ZMod 2 × ZMod 2 × ZMod 2, h (six a b c y.1 y.2.1 y.2.2)) / 8 =
      signMean p01 (signMean p12 (signMean p13 h)) (six a b c 0 0 0) := by
  unfold signMean
  simp only [Fintype.sum_prod_type, sum_zmod2, update_p01, update_p12, update_p13]
  ring

/-- The mean over the signs of the planes `(0, 2)` and `(2, 3)`. -/
lemma mean_two (h : (Pl → ZMod 2) → ℝ) :
    (∑ x : ZMod 2 × ZMod 2, h (six a x.1 x.2 0 0 0)) / 4 =
      signMean p02 (signMean p23 h) (six a 0 0 0 0 0) := by
  unfold signMean
  simp only [Fintype.sum_prod_type, sum_zmod2, update_p02, update_p23]
  ring

/-- The mean over the sign of the plane `(0, 3)`. -/
lemma mean_last (h : (Pl → ZMod 2) → ℝ) :
    (∑ x : ZMod 2, h (six x 0 0 0 0 0)) / 2 = signMean p03 h (six 0 0 0 0 0 0) := by
  unfold signMean
  simp only [sum_zmod2, update_p03]

/-- The three means of squares of a function of the six signs, as means over one sign each. -/
def allMeans (f : (Pl → ZMod 2) → ℝ) : (Pl → ZMod 2) → ℝ :=
  signMean p03 fun s ↦ signMean p02 (signMean p23 fun s ↦
    signMean p01 (signMean p12 (signMean p13 fun s ↦ f s ^ 2)) s ^ 2) s ^ 2

lemma threeMeans_eq (f : (Pl → ZMod 2) → ℝ) :
    threeMeans (fun a b c d e g ↦ f (six a b c d e g)) = allMeans f 0 := by
  rw [threeMeans_zmod2]
  have h1 : ∀ (a : ZMod 2) (x : ZMod 2 × ZMod 2),
      (∑ y : ZMod 2 × ZMod 2 × ZMod 2, f (six a x.1 x.2 y.1 y.2.1 y.2.2) ^ 2) / 8 =
        signMean p01 (signMean p12 (signMean p13 fun s ↦ f s ^ 2)) (six a x.1 x.2 0 0 0) :=
    fun a x ↦ mean_three a x.1 x.2 fun s ↦ f s ^ 2
  simp_rw [h1]
  have h2 : ∀ a : ZMod 2, (∑ x : ZMod 2 × ZMod 2,
      signMean p01 (signMean p12 (signMean p13 fun s ↦ f s ^ 2)) (six a x.1 x.2 0 0 0) ^ 2) / 4 =
        signMean p02 (signMean p23 fun s ↦
          signMean p01 (signMean p12 (signMean p13 fun s ↦ f s ^ 2)) s ^ 2) (six a 0 0 0 0 0) :=
    fun a ↦ mean_two a fun s ↦ signMean p01 (signMean p12 (signMean p13 fun s ↦ f s ^ 2)) s ^ 2
  simp_rw [h2]
  have h3 := mean_last fun s ↦ signMean p02 (signMean p23 fun s ↦
    signMean p01 (signMean p12 (signMean p13 fun s ↦ f s ^ 2)) s ^ 2) s ^ 2
  beta_reduce at h3
  rw [h3, six_zero]
  rfl

/-- **The three means of squares rise with the class sums.** -/
theorem threeMeans_le_of_dom {f F : (Pl → ZMod 2) → ℝ} (h : Dom f F) :
    threeMeans (fun a b c d e g ↦ f (six a b c d e g)) ≤
      threeMeans (fun a b c d e g ↦ F (six a b c d e g)) := by
  rw [threeMeans_eq, threeMeans_eq]
  have h1 := ((h.sq.mean p13).mean p12).mean p01
  have h2 := (h1.sq.mean p23).mean p02
  exact (h2.sq.mean p03).apply_le 0

/-- The three means of squares of a function divided by a number. -/
lemma threeMeans_div (Z : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ℝ) (z : ℝ) :
    threeMeans (fun a b c d e g ↦ Z a b c d e g / z) = threeMeans Z / z ^ 8 := by
  rw [threeMeans_zmod2, threeMeans_zmod2]
  simp only [div_pow, ← Finset.sum_div]
  ring

end Means

/-! ## Part 4. Every spin -/

section Limit

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma twBoltzmann_div (β : ℝ) (ζ : Plaquette4D N → SU2Group) (U : Link4D N → SU2Group) :
    twBoltzmann χ β ζ U / tiltZ χ β ^ Fintype.card (Plaquette4D N) =
      ∏ p, (Real.exp (β * χ (ζ p * plaquetteHolonomy4D U p)) / tiltZ χ β) := by
  unfold twBoltzmann
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Finset.mul_sum, Real.exp_sum]

/-- **The weight cut at a label tends to the weight of Wilson**, for every vector of signs. -/
theorem tendsto_cutTorus (β : ℝ) (s : Pl → ZMod 2) :
    Tendsto (fun K ↦ cutTorus N β K s) atTop
      (𝓝 (twPartition SU2Group χ β N (corner fun P ↦ su2Sign (s P)) /
        tiltZ χ β ^ Fintype.card (Plaquette4D N))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun K ↦ norm_nonneg _) ?_
    (tendsto_layerErr β (Finset.univ : Finset (Plaquette4D N)).card)
  filter_upwards [eventually_cut β] with K hK
  have c1 : Continuous fun U : Link4D N → SU2Group ↦
      ∏ p, cutW K β (corner (fun P ↦ su2Sign (s P)) p * plaquetteHolonomy4D U p) :=
    continuous_finsetProd _ fun p _ ↦ (continuous_cutW K β).comp
      (continuous_const.mul (continuous_plaquetteHolonomy4D SU2Group p))
  have c2 : Continuous fun U : Link4D N → SU2Group ↦
      ∏ p, (Real.exp (β * χ (corner (fun P ↦ su2Sign (s P)) p * plaquetteHolonomy4D U p)) /
        tiltZ χ β) :=
    continuous_finsetProd _ fun p _ ↦ (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_charPlaq SU2Group su2FundRep).comp
        (continuous_const.mul (continuous_plaquetteHolonomy4D SU2Group p))))).div_const _
  have e : cutTorus N β K s - twPartition SU2Group χ β N (corner fun P ↦ su2Sign (s P)) /
      tiltZ χ β ^ Fintype.card (Plaquette4D N) =
      ∫ U, (∏ p, cutW K β (corner (fun P ↦ su2Sign (s P)) p * plaquetteHolonomy4D U p) -
        ∏ p, (Real.exp (β * χ (corner (fun P ↦ su2Sign (s P)) p * plaquetteHolonomy4D U p)) /
          tiltZ χ β)) ∂(linkHaar4D SU2Group N) := by
    rw [integral_sub (integrable_of_cont c1) (integrable_of_cont c2)]
    unfold cutTorus twPartition
    rw [← integral_div]
    simp_rw [twBoltzmann_div]
  rw [e]
  have hb : ∀ U : Link4D N → SU2Group,
      ‖∏ p, cutW K β (corner (fun P ↦ su2Sign (s P)) p * plaquetteHolonomy4D U p) -
        ∏ p, (Real.exp (β * χ (corner (fun P ↦ su2Sign (s P)) p * plaquetteHolonomy4D U p)) /
          tiltZ χ β)‖ ≤
      (Real.exp (2 * |β|) + cutErr (K + 1) β) ^ (Finset.univ : Finset (Plaquette4D N)).card -
        Real.exp (2 * |β|) ^ (Finset.univ : Finset (Plaquette4D N)).card := by
    intro U
    rw [Real.norm_eq_abs]
    exact abs_prod_sub_prod_le _ _ _ (Real.exp_pos _).le (cutErr_nonneg _ _)
      (fun p _ ↦ abs_weight_div_le β _) fun p _ ↦ abs_cutW_sub_le hK _
  have h := norm_integral_le_of_norm_le_const (μ := linkHaar4D SU2Group N)
    (Eventually.of_forall hb)
  rw [probReal_univ, mul_one] at h
  exact h

/-- **The three means of the 64 partition functions of the torus `N ^ 4` from bounds of the class
sums at the sites**, with every spin. -/
theorem threeMeans_su2TorusZ_le {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} [NeZero n]
    (hn : ∀ _μ : Fin 4, 2 ∣ n) {B : (Pl → ZMod 2) → ℝ}
    (hB : ∀ᶠ K in atTop, ∀ k c, classSite (N := fun _ ↦ n) hn β K k c ≤ B c) :
    threeMeans (su2TorusZ β n) ≤
      (tiltZ χ β ^ Fintype.card (Plaquette4D fun _ ↦ n)) ^ 8 *
        threeMeans (fun a b c d e g ↦ cls B (six a b c d e g)) := by
  have hz : 0 < tiltZ χ β ^ Fintype.card (Plaquette4D fun _ ↦ n) :=
    pow_pos (tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) β) _
  have h1 : Tendsto (fun K ↦ threeMeans fun a b c d e g ↦
      cutTorus (fun _ ↦ n) β K (six a b c d e g)) atTop
      (𝓝 (threeMeans fun a b c d e g ↦
        su2TorusZ β n a b c d e g / tiltZ χ β ^ Fintype.card (Plaquette4D fun _ ↦ n))) := by
    unfold threeMeans
    refine Tendsto.div_const (tendsto_finsetSum _ fun a _ ↦ Tendsto.pow
      (Tendsto.div_const (tendsto_finsetSum _ fun x _ ↦ Tendsto.pow
        (Tendsto.div_const (tendsto_finsetSum _ fun y _ ↦ Tendsto.pow ?_ 2) _) 2) _) 2) _
    exact tendsto_cutTorus β (six a x.1 x.2 y.1 y.2.1 y.2.2)
  have h2 : ∀ᶠ K in atTop, threeMeans (fun a b c d e g ↦
      cutTorus (fun _ ↦ n) β K (six a b c d e g)) ≤
        threeMeans (fun a b c d e g ↦ cls B (six a b c d e g)) := by
    filter_upwards [hB] with K hK
    exact threeMeans_le_of_dom (f := cutTorus (fun _ ↦ n) β K) (F := cls B)
      ⟨classInt (fun _ ↦ n) β K, B,
        fun c ↦ abs_classInt_le hn hβ K c fun k ↦ hK k c, funext (cutTorus_eq_cls β K), rfl⟩
  have h3 := le_of_tendsto h1 h2
  rw [threeMeans_div, div_le_iff₀ (pow_pos hz 8)] at h3
  rw [mul_comm]
  exact h3

/-- **The box `(n, 2 n, 2 n, 2 n)` of SU(2) from bounds of the 64 class sums.** -/
theorem su2_halfBox_le_of_classes {β : ℝ} (hβ : 0 ≤ β) {n m : ℕ} [NeZero n]
    (hm : n = 2 * (m + 1)) {B : (Pl → ZMod 2) → ℝ}
    (hB : ∀ᶠ K in atTop, ∀ k c,
      classSite (N := fun _ ↦ n) (fun _ ↦ ⟨m + 1, hm⟩) β K k c ≤ B c) :
    wilsonPartition4D SU2Group χ β (boxHalf4D n) ≤
      (tiltZ χ β ^ Fintype.card (Plaquette4D fun _ ↦ n)) ^ 8 *
        threeMeans (fun a b c d e g ↦ cls B (six a b c d e g)) :=
  (su2_halfBox_le β hm).trans (threeMeans_su2TorusZ_le hβ (fun _ ↦ ⟨m + 1, hm⟩) hB)

/-- **The reading of the box of SU(2) from bounds of the 64 class sums.** -/
theorem su2_swapDefect4D_le_of_classes {β : ℝ} (hβ : 0 ≤ β) {n m : ℕ} [NeZero n]
    (hm : n = 2 * (m + 1)) {B : (Pl → ZMod 2) → ℝ}
    (hB : ∀ᶠ K in atTop, ∀ k c,
      classSite (N := fun _ ↦ n) (fun _ ↦ ⟨m + 1, hm⟩) β K k c ≤ B c) :
    swapDefect4D SU2Group χ β n ≤
      2 * Real.log (threeMeans (fun a b c d e g ↦ cls B (six a b c d e g))) -
        Real.log (wilsonPartition4D SU2Group χ β (boxFull4D n) /
          (tiltZ χ β ^ Fintype.card (Plaquette4D fun _ ↦ n)) ^ 16) := by
  have hz : 0 < tiltZ χ β ^ Fintype.card (Plaquette4D fun _ ↦ n) :=
    pow_pos (tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) β) _
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hhalf := wilsonPartition4D_pos SU2Group hs β (boxHalf4D n)
  have hfull := wilsonPartition4D_pos SU2Group hs β (boxFull4D n)
  have hthree : 0 < threeMeans (su2TorusZ β n) := hhalf.trans_le (su2_halfBox_le β hm)
  have h1 := threeMeans_su2TorusZ_le hβ (fun _ ↦ ⟨m + 1, hm⟩) hB
  have hT : 0 < threeMeans (fun a b c d e g ↦ cls B (six a b c d e g)) :=
    pos_of_mul_pos_right (hthree.trans_le h1) (pow_pos hz 8).le
  have h2 := Real.log_le_log hthree h1
  rw [Real.log_mul (pow_pos hz 8).ne' hT.ne', Real.log_pow] at h2
  have h3 := su2_swapDefect4D_le_torus hβ hm
  rw [Real.log_div hfull.ne' (pow_pos hz 16).ne', Real.log_pow]
  push_cast at h2 ⊢
  linarith

end Limit

end

end Aperanton.TorusOfSU2FromTheWindingClasses4D
