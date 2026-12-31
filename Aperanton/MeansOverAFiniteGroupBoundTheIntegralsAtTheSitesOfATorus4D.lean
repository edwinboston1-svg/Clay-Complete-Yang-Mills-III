/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TracesAroundThePlaquettesOfAnEvenTorusAgainstTheIntegralsAtItsSites4D

/-!
# The mean over a finite group bounds the integrals at the sites of a torus

Namespace `Aperanton.MeansOverAFiniteGroupAndSiteIntegrals4D`.

## What it binds

A compact group `K` with an invariant probability measure, a finite group `L` with a homomorphism
`j` to `K`, and a function `F` on `K` with `F (x⁻¹ * y) = ∑ i, Φ i y * conj (Φ i x)` for finitely
many continuous functions `Φ i` (a positive definite function of finite rank). The case in hand is
`siteTraces hN R k` of the module of the traces around the plaquettes of an even torus: the product
over the plaquettes of the two traces at their corners at the sites of one parity `k`, for any
family `R` of representations on the plaquettes.

## What it proves

1. `card_mul_integral_le_sum`: THE INTEGRAL OF SUCH A FUNCTION IS AT MOST ITS MEAN OVER THE FINITE
   GROUP: `card L * (∫ F).re ≤ ∑ l, (F (j l)).re`.
2. `card_mul_siteIntegral_le`, `card_mul_spinSiteIntegral_le`: for every family of representations
   on the plaquettes, in particular for every assignment of spins of SU(2), and every finite group
   `Γ` with a homomorphism to the gauge group, the integral at the sites of one parity is at most
   the mean of its integrand over the link fields with values in `Γ`.
3. `card_fields_with_central_corners`: the number of link fields with values in the quaternion group
   of order eight whose corners at a set `S` of plaquettes are `1` or `-1` is `4 ^ c * 2 ^ links`,
   where `c` is the number of connected parts of the links under the corners of `S`
   (`cornerRel hN S k`; a link that no corner meets is a part of its own).
4. `spinSiteIntegral_half_le`: FOR EVERY SET `S` OF PLAQUETTES of an even torus, with the character
   of the spin one half on `S` and one elsewhere, the integral at the sites of one parity is at most
   `4 ^ S.card * 4 ^ c / 4 ^ links`.

## The proof

Let `a i` be the integral of `Φ i` and `b i` its sum over `L`. By invariance the sum of
`a i * conj (Φ i x)` is `∫ F` at every `x`. So the sum of `‖a i‖ ^ 2` is `∫ F`, the sum of
`a i * conj (b i)` is `card L * ∫ F`, and the sum of `‖b i‖ ^ 2` is `card L` times the sum of `F`
over `L`; the inequality of Cauchy and Schwarz gives item 1. In item 4 the trace of a quaternion of
order four is zero, so only fields whose corners at `S` are `1` or `-1` count, and each of them
counts at most `4 ^ S.card`.

## The use

A site integral over eight half links becomes a power of two. At one site with `k` corners of `S`,
`n` half links met and `c` connected parts among them it is `2 ^ (k - 2 * (n - c))`; it is the exact
value for a cycle, `2 ^ (2 - k)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory
open scoped ComplexConjugate
open Aperanton.LatticeGaugeModel4D Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.TracesAroundPlaquettesAndTheirSites4D

namespace Aperanton.MeansOverAFiniteGroupAndSiteIntegrals4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Part 1. A finite group inside a compact group -/

section Mean

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] (H : Measure K) [IsProbabilityMeasure H] {ι : Type*} [Fintype ι]
  {F : K → ℂ} {Φ : ι → K → ℂ} {L : Type*} [Group L] [Fintype L] (j : L →* K)

/-- **The integral of a positive definite function of finite rank is at most its mean over a finite
group.** -/
theorem card_mul_integral_le_sum (hΦ : ∀ i, Continuous (Φ i))
    (hF : ∀ x y, F (x⁻¹ * y) = ∑ i, Φ i y * conj (Φ i x))
    (hinv : ∀ x, ∫ y, F (x⁻¹ * y) ∂H = ∫ y, F y ∂H) :
    (Fintype.card L : ℝ) * (∫ y, F y ∂H).re ≤ ∑ l, (F (j l)).re := by
  obtain ⟨a, ha⟩ : ∃ a : ι → ℂ, ∀ i, a i = ∫ y, Φ i y ∂H := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ι → ℂ, ∀ i, b i = ∑ l, Φ i (j l) := ⟨_, fun _ ↦ rfl⟩
  have key : ∀ x, ∑ i, a i * conj (Φ i x) = ∫ y, F y ∂H := by
    intro x
    have hi : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun y ↦ Φ i y * conj (Φ i x)) H :=
      fun i _ ↦ integrable_of_cont ((hΦ i).mul continuous_const)
    rw [← hinv x]
    simp_rw [hF, ha]
    rw [integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_mul_const _ _).symm
  have h1 : ((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) = ∫ y, F y ∂H := by
    have e1 : ∫ x, ∑ i, a i * conj (Φ i x) ∂H = ∫ y, F y ∂H := by
      simp_rw [key]
      rw [integral_const, probReal_univ, one_smul]
    have hi : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun x ↦ a i * conj (Φ i x)) H :=
      fun i _ ↦ integrable_of_cont (continuous_const.mul (Complex.continuous_conj.comp (hΦ i)))
    rw [← e1, integral_finsetSum _ hi, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_conj, ← ha, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ∑ i, a i * conj (b i) = (Fintype.card L : ℂ) * ∫ y, F y ∂H := by
    simp_rw [hb, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [key]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : ((∑ i, ‖b i‖ ^ 2 : ℝ) : ℂ) = (Fintype.card L : ℂ) * ∑ l, F (j l) := by
    have e : ∀ l' : L, ∑ l, F ((j l')⁻¹ * j l) = ∑ l, F (j l) := by
      intro l'
      rw [← Equiv.sum_comp (Equiv.mulLeft l'⁻¹) fun l ↦ F (j l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change F ((j l')⁻¹ * j l) = F (j (l'⁻¹ * l))
      rw [map_mul, map_inv]
    calc ((∑ i, ‖b i‖ ^ 2 : ℝ) : ℂ) = ∑ i, b i * conj (b i) := by
          rw [Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ∑ i, ∑ l', ∑ l, Φ i (j l) * conj (Φ i (j l')) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hb, map_sum, Finset.sum_mul_sum, Finset.sum_comm]
      _ = ∑ l', ∑ l, ∑ i, Φ i (j l) * conj (Φ i (j l')) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l' _ ↦ Finset.sum_comm
      _ = ∑ _l' : L, ∑ l, F (j l) := by
          refine Finset.sum_congr rfl fun l' _ ↦ ?_
          rw [← e l']
          exact Finset.sum_congr rfl fun l _ ↦ (hF _ _).symm
      _ = (Fintype.card L : ℂ) * ∑ l, F (j l) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : 0 ≤ ∑ i, ‖a i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hB : 0 ≤ ∑ i, ‖b i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hn : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hcs : ((Fintype.card L : ℝ) * ∑ i, ‖a i‖ ^ 2) ^ 2 ≤
      (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 := by
    have e1 : (Fintype.card L : ℝ) * ∑ i, ‖a i‖ ^ 2 = ‖∑ i, a i * conj (b i)‖ := by
      rw [h2, ← h1, norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg hA]
    have e2 : ‖∑ i, a i * conj (b i)‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ le_of_eq (by
        rw [norm_mul, Complex.norm_conj]))
    rw [e1]
    exact (pow_le_pow_left₀ (norm_nonneg _) e2 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hM : ∑ i, ‖b i‖ ^ 2 = (Fintype.card L : ℝ) * ∑ l, (F (j l)).re := by
    have h := congrArg Complex.re h3
    rw [Complex.ofReal_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum] at h
    exact h
  have hI : (∫ y, F y ∂H).re = ∑ i, ‖a i‖ ^ 2 := by rw [← h1, Complex.ofReal_re]
  rw [hI]
  rcases hA.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    rw [hM] at hB
    exact (mul_nonneg_iff_of_pos_left hn).mp hB
  · refine le_of_mul_le_mul_left ?_ (mul_pos hn h0)
    calc (Fintype.card L : ℝ) * (∑ i, ‖a i‖ ^ 2) * ((Fintype.card L : ℝ) * ∑ i, ‖a i‖ ^ 2)
        = ((Fintype.card L : ℝ) * ∑ i, ‖a i‖ ^ 2) ^ 2 := (sq _).symm
      _ ≤ (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 := hcs
      _ = (Fintype.card L : ℝ) * (∑ i, ‖a i‖ ^ 2) * ∑ l, (F (j l)).re := by
          rw [hM]
          ring

end Mean

/-! ## Part 2. The integrals at the sites of a torus -/

section Sites

variable {N : Fin 4 → ℕ}

/-- The two links of the first corner of the class `k`. -/
def pair₁ (k : ZMod 2) (p : Plaquette4D N) : Link4D N × Link4D N :=
  if k = 0 then (edge₄ p, edge₁ p) else (edge₁ p, edge₂ p)

/-- The two links of the second corner of the class `k`. -/
def pair₂ (k : ZMod 2) (p : Plaquette4D N) : Link4D N × Link4D N :=
  if k = 0 then (edge₂ p, edge₃ p) else (edge₃ p, edge₄ p)

section Algebra

variable {G : Type*} [Group G]

lemma corner₁_eq (k : ZMod 2) (p : Plaquette4D N) (u : Link4D N → G) :
    corner₁ k p u = (u (pair₁ k p).1)⁻¹ * u (pair₁ k p).2 := by
  rcases two_cases k with rfl | rfl
  · rw [corner₁_zero, show pair₁ 0 p = (edge₄ p, edge₁ p) from ite_eq_left rfl]
  · rw [corner₁_one, show pair₁ 1 p = (edge₁ p, edge₂ p) from ite_eq_right (by decide)]

lemma corner₂_eq (k : ZMod 2) (p : Plaquette4D N) (u : Link4D N → G) :
    corner₂ k p u = (u (pair₂ k p).1)⁻¹ * u (pair₂ k p).2 := by
  rcases two_cases k with rfl | rfl
  · rw [corner₂_zero, show pair₂ 0 p = (edge₂ p, edge₃ p) from ite_eq_left rfl]
  · rw [corner₂_one, show pair₂ 1 p = (edge₃ p, edge₄ p) from ite_eq_right (by decide)]

/-- The two elements of a pair of links in the other order. -/
def turned (q : Link4D N × Link4D N) (u : Link4D N → G) : G := u q.2 * (u q.1)⁻¹

variable [TopologicalSpace G]

lemma char_quotient {n : ℕ} (S : ContUnitaryRep G n) (q : Link4D N × Link4D N)
    (x y : Link4D N → G) : S.char (((x⁻¹ * y) q.1)⁻¹ * (x⁻¹ * y) q.2) =
      S.char (turned q y * (turned q x)⁻¹) := by
  refine (char_conj S (y q.2) _).symm.trans ?_
  congr 1
  unfold turned
  simp only [Pi.mul_apply, Pi.inv_apply]
  group

variable [IsTopologicalGroup G]

lemma continuous_turned (q : Link4D N × Link4D N) :
    Continuous fun u : Link4D N → G ↦ turned q u :=
  (continuous_apply q.2).mul (continuous_apply q.1).inv

end Algebra

variable [∀ μ, NeZero (N μ)] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : Plaquette4D N → ℕ}

/-- The product of the traces at the corners is a positive definite function of finite rank. -/
lemma siteTraces_quotient (hN : ∀ μ, 2 ∣ N μ) (R : ∀ p, ContUnitaryRep G (d p)) (k : ZMod 2)
    (x y : Link4D N → G) : siteTraces hN R k (x⁻¹ * y) = ∑ i : Idx d,
      entries R (fun p ↦ turned (pair₁ (parity hN p.1 + k) p) y)
        (fun p ↦ turned (pair₂ (parity hN p.1 + k) p) y) i *
      conj (entries R (fun p ↦ turned (pair₁ (parity hN p.1 + k) p) x)
        (fun p ↦ turned (pair₂ (parity hN p.1 + k) p) x) i) := by
  rw [sum_entries_conj]
  unfold siteTraces
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [corner₁_eq, corner₂_eq, char_quotient, char_quotient]

/-- **The integral at the sites of one parity is at most the mean over the link fields with values
in a finite group.** -/
theorem card_mul_siteIntegral_le (hN : ∀ μ, 2 ∣ N μ) (R : ∀ p, ContUnitaryRep G (d p))
    (k : ZMod 2) {Γ : Type*} [Group Γ] [Fintype Γ] (j : Γ →* G) :
    (Fintype.card (Link4D N → Γ) : ℝ) * (siteIntegral hN R k).re ≤
      ∑ u : Link4D N → Γ, (siteTraces hN R k fun e ↦ j (u e)).re := by
  have hl : (linkHaar4D G N).IsMulLeftInvariant := by
    unfold linkHaar4D
    infer_instance
  exact card_mul_integral_le_sum (linkHaar4D G N) (F := siteTraces hN R k)
    (Φ := fun (i : Idx d) (u : Link4D N → G) ↦
      entries R (fun p ↦ turned (pair₁ (parity hN p.1 + k) p) u)
        (fun p ↦ turned (pair₂ (parity hN p.1 + k) p) u) i)
    (MonoidHom.compLeft j (Link4D N))
    (fun i ↦ continuous_entries R (fun p ↦ continuous_turned (pair₁ (parity hN p.1 + k) p))
      (fun p ↦ continuous_turned (pair₂ (parity hN p.1 + k) p)) i)
    (fun x y ↦ siteTraces_quotient hN R k x y)
    (fun x ↦ integral_mul_left_eq_self (siteTraces hN R k) x⁻¹)

end Sites

/-! ## Part 3. The spins of SU(2) -/

section Spins

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma siteTraces_spinRep (hN : ∀ μ, 2 ∣ N μ) (m : Plaquette4D N → ℕ) (k : ZMod 2)
    (u : Link4D N → SU2Group) : (siteTraces hN (fun p ↦ spinRep (m p)) k u).re =
      ∏ p, (spinChar (m p) (corner₁ (parity hN p.1 + k) p u) *
        spinChar (m p) (corner₂ (parity hN p.1 + k) p u)) := by
  have h : siteTraces hN (fun p ↦ spinRep (m p)) k u =
      ((∏ p, (spinChar (m p) (corner₁ (parity hN p.1 + k) p u) *
        spinChar (m p) (corner₂ (parity hN p.1 + k) p u)) : ℝ) : ℂ) := by
    unfold siteTraces
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [spinRep_char, spinRep_char, Complex.ofReal_mul]
  rw [h, Complex.ofReal_re]

/-- **For every assignment of spins on the plaquettes** and every finite group with a homomorphism
to SU(2). -/
theorem card_mul_spinSiteIntegral_le (hN : ∀ μ, 2 ∣ N μ) (m : Plaquette4D N → ℕ) (k : ZMod 2)
    {Γ : Type*} [Group Γ] [Fintype Γ] (j : Γ →* SU2Group) :
    (Fintype.card (Link4D N → Γ) : ℝ) * spinSiteIntegral hN m k ≤
      ∑ u : Link4D N → Γ, ∏ p, (spinChar (m p) (corner₁ (parity hN p.1 + k) p fun e ↦ j (u e)) *
        spinChar (m p) (corner₂ (parity hN p.1 + k) p fun e ↦ j (u e))) := by
  have h := card_mul_siteIntegral_le hN (fun p ↦ spinRep (m p)) k j
  rw [siteIntegral_spinRep, Complex.ofReal_re] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun u _ ↦ ?_))
  exact siteTraces_spinRep hN m k fun e ↦ j (u e)

end Spins

/-! ## Part 4. The quaternion group of order eight -/

section Quaternions

/-- The four classes of the quaternion group modulo its centre. -/
def cl : QuaternionGroup 2 → Fin 2 × Fin 2
  | QuaternionGroup.a i => (0, if i.val % 2 = 0 then 0 else 1)
  | QuaternionGroup.xa i => (1, if i.val % 2 = 0 then 0 else 1)

/-- The place of an element in its class. -/
def sg : QuaternionGroup 2 → Fin 2
  | QuaternionGroup.a i => if i.val < 2 then 0 else 1
  | QuaternionGroup.xa i => if i.val < 2 then 0 else 1

/-- The element of a given class and place. -/
def el : (Fin 2 × Fin 2) × Fin 2 → QuaternionGroup 2
  | ((a, b), s) => if a = 0 then QuaternionGroup.a ((b.val + 2 * s.val : ℕ) : ZMod 4)
      else QuaternionGroup.xa ((b.val + 2 * s.val : ℕ) : ZMod 4)

lemma cl_el : ∀ v s, cl (el (v, s)) = v := by decide

lemma sg_el : ∀ v s, sg (el (v, s)) = s := by decide

lemma el_cl_sg : ∀ q, el (cl q, sg q) = q := by decide

/-- The character of the quaternion group on two elements of one class is `2` or `-2`, on two
elements of different classes it is zero. -/
lemma chi_quotient : ∀ q r : QuaternionGroup 2,
    |Aperanton.Q8.chi 4 (q⁻¹ * r)| = if cl q = cl r then 2 else 0 := by decide

lemma abs_char_quotient (q r : QuaternionGroup 2) :
    |χ ((q8ToSU2Hom q)⁻¹ * q8ToSU2Hom r)| = if cl q = cl r then 2 else 0 := by
  have h : χ ((q8ToSU2Hom q)⁻¹ * q8ToSU2Hom r) = (Aperanton.Q8.chi 4 (q⁻¹ * r) : ℝ) := by
    rw [← map_inv, ← map_mul]
    exact su2_char_q8_eq_chi4 (q⁻¹ * r)
  rw [h, ← Int.cast_abs, chi_quotient]
  split_ifs <;> norm_num

/-- Functions that are constant along a relation are the functions on its classes. -/
def constantAlong {E V : Type*} (r : E → E → Prop) :
    { w : E → V // ∀ e f, r e f → w e = w f } ≃ (Quot r → V) where
  toFun w := Quot.lift w.1 w.2
  invFun v := ⟨fun e ↦ v (Quot.mk r e), fun _ _ h ↦ congrArg v (Quot.sound h)⟩
  left_inv _ := rfl
  right_inv v := funext fun x ↦ by
    induction x using Quot.ind
    rfl

/-- A field with values in the quaternion group whose classes are constant along a relation is a
function on the parts of the relation with a place in the class at every link. -/
def fieldsAlong {E : Type*} (r : E → E → Prop) :
    { u : E → QuaternionGroup 2 // ∀ e f, r e f → cl (u e) = cl (u f) } ≃
      (Quot r → Fin 2 × Fin 2) × (E → Fin 2) where
  toFun u := (Quot.lift (fun e ↦ cl (u.1 e)) u.2, fun e ↦ sg (u.1 e))
  invFun v := ⟨fun e ↦ el (v.1 (Quot.mk r e), v.2 e), fun e f h ↦ by
    rw [cl_el, cl_el, Quot.sound h]⟩
  left_inv u := by
    apply Subtype.ext
    funext e
    exact el_cl_sg (u.1 e)
  right_inv v := by
    refine Prod.ext (funext fun x ↦ ?_) (funext fun e ↦ ?_)
    · induction x using Quot.ind with
      | mk e => exact cl_el (v.1 (Quot.mk r e)) (v.2 e)
    · exact sg_el (v.1 (Quot.mk r e)) (v.2 e)

variable {N : Fin 4 → ℕ}

/-- Two links are joined by a corner of the class `k` of a plaquette of `S`. -/
def cornerRel (hN : ∀ μ, 2 ∣ N μ) (S : Finset (Plaquette4D N)) (k : ZMod 2)
    (e f : Link4D N) : Prop :=
  ∃ p ∈ S, (e, f) = pair₁ (parity hN p.1 + k) p ∨ (e, f) = pair₂ (parity hN p.1 + k) p

variable [∀ μ, NeZero (N μ)]

/-- The number of connected parts of the links under the corners of the class `k` of `S`. -/
def parts (hN : ∀ μ, 2 ∣ N μ) (S : Finset (Plaquette4D N)) (k : ZMod 2) : ℕ :=
  Nat.card (Quot (cornerRel hN S k))

/-- **The number of the link fields with values in the quaternion group whose corners at `S` are
central.** -/
theorem card_fields_with_central_corners (hN : ∀ μ, 2 ∣ N μ) (S : Finset (Plaquette4D N))
    (k : ZMod 2) :
    Nat.card { u : Link4D N → QuaternionGroup 2 // ∀ e f, cornerRel hN S k e f →
      cl (u e) = cl (u f) } = 4 ^ parts hN S k * 2 ^ Fintype.card (Link4D N) := by
  rw [Nat.card_congr (fieldsAlong (cornerRel hN S k)), Nat.card_prod, Nat.card_fun, Nat.card_fun]
  unfold parts
  rw [Nat.card_eq_fintype_card (α := Link4D N), Nat.card_eq_fintype_card (α := Fin 2 × Fin 2),
    Nat.card_eq_fintype_card (α := Fin 2)]
  simp

/-- The spin one half on the plaquettes of `S`, the spin zero elsewhere. -/
def half (S : Finset (Plaquette4D N)) (p : Plaquette4D N) : ℕ := if p ∈ S then 1 else 0

/-- One field: the product is at most `4 ^ S.card`, and it is zero if a corner of `S` is not
central. -/
lemma prod_le_of_field (hN : ∀ μ, 2 ∣ N μ) (S : Finset (Plaquette4D N)) (k : ZMod 2)
    (u : Link4D N → QuaternionGroup 2)
    [Decidable (∀ e f, cornerRel hN S k e f → cl (u e) = cl (u f))] :
    ∏ p, (spinChar (half S p) (corner₁ (parity hN p.1 + k) p fun e ↦ q8ToSU2Hom (u e)) *
        spinChar (half S p) (corner₂ (parity hN p.1 + k) p fun e ↦ q8ToSU2Hom (u e))) ≤
      if ∀ e f, cornerRel hN S k e f → cl (u e) = cl (u f) then (4 : ℝ) ^ S.card else 0 := by
  have hval : ∀ p, |spinChar (half S p) (corner₁ (parity hN p.1 + k) p fun e ↦
        q8ToSU2Hom (u e)) *
      spinChar (half S p) (corner₂ (parity hN p.1 + k) p fun e ↦ q8ToSU2Hom (u e))| =
      if p ∈ S then
        (if cl (u (pair₁ (parity hN p.1 + k) p).1) = cl (u (pair₁ (parity hN p.1 + k) p).2)
          then 2 else 0) *
        (if cl (u (pair₂ (parity hN p.1 + k) p).1) = cl (u (pair₂ (parity hN p.1 + k) p).2)
          then 2 else 0)
      else 1 := by
    intro p
    by_cases hp : p ∈ S
    · have hh : half S p = 1 := ite_eq_left hp
      rw [hh, ite_eq_left hp, abs_mul, spinChar_one, spinChar_one, corner₁_eq, corner₂_eq,
        abs_char_quotient, abs_char_quotient]
    · have hh : half S p = 0 := ite_eq_right hp
      rw [hh, ite_eq_right hp, spinChar_zero, spinChar_zero, mul_one, abs_one]
  refine (le_abs_self _).trans ?_
  rw [Finset.abs_prod]
  simp_rw [hval]
  split_ifs with h
  · have hle : ∀ p ∈ (Finset.univ : Finset (Plaquette4D N)), (if p ∈ S then
        (if cl (u (pair₁ (parity hN p.1 + k) p).1) = cl (u (pair₁ (parity hN p.1 + k) p).2)
          then (2 : ℝ) else 0) *
        (if cl (u (pair₂ (parity hN p.1 + k) p).1) = cl (u (pair₂ (parity hN p.1 + k) p).2)
          then 2 else 0)
        else 1) ≤ if p ∈ S then 4 else 1 := by
      intro p _
      split_ifs <;> norm_num
    refine (Finset.prod_le_prod₀ (fun p _ ↦ ?_) hle).trans (le_of_eq ?_)
    · split_ifs <;> norm_num
    · rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  · push Not at h
    obtain ⟨e, f, ⟨p, hp, hef⟩, hne⟩ := h
    refine le_of_eq (Finset.prod_eq_zero (Finset.mem_univ p) ?_)
    rw [ite_eq_left hp]
    rcases hef with hef | hef
    · rw [← hef, ite_eq_right hne, zero_mul]
    · rw [← hef, ite_eq_right hne, mul_zero]

/-- **The spin one half on a set of plaquettes.** For every set `S` of plaquettes of an even torus
the integral at the sites of one parity is at most `4 ^ (S.card + parts - links)`. -/
theorem spinSiteIntegral_half_le (hN : ∀ μ, 2 ∣ N μ) (S : Finset (Plaquette4D N)) (k : ZMod 2) :
    spinSiteIntegral hN (half S) k ≤
      4 ^ S.card * 4 ^ parts hN S k / 4 ^ Fintype.card (Link4D N) := by
  classical
  have h := card_mul_spinSiteIntegral_le hN (half S) k q8ToSU2Hom
  have h1 := h.trans (Finset.sum_le_sum fun u _ ↦ prod_le_of_field hN S k u)
  have hcount : Fintype.card { u : Link4D N → QuaternionGroup 2 // ∀ e f, cornerRel hN S k e f →
      cl (u e) = cl (u f) } = 4 ^ parts hN S k * 2 ^ Fintype.card (Link4D N) :=
    Nat.card_eq_fintype_card.symm.trans (card_fields_with_central_corners hN S k)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, hcount] at h1
  have hq : Fintype.card (QuaternionGroup 2) = 8 :=
    (QuaternionGroup.card (n := 2)).trans (by norm_num)
  have hc : Fintype.card (Link4D N → QuaternionGroup 2) = 8 ^ Fintype.card (Link4D N) := by
    rw [Fintype.card_fun, hq]
  rw [hc] at h1
  push_cast at h1
  rw [le_div_iff₀ (by positivity)]
  have h2 : (0 : ℝ) < 2 ^ Fintype.card (Link4D N) := by positivity
  have h8 : (8 : ℝ) ^ Fintype.card (Link4D N) =
      2 ^ Fintype.card (Link4D N) * 4 ^ Fintype.card (Link4D N) := by
    rw [← mul_pow]
    norm_num
  rw [h8] at h1
  refine le_of_mul_le_mul_left ?_ h2
  calc 2 ^ Fintype.card (Link4D N) *
        (spinSiteIntegral hN (half S) k * 4 ^ Fintype.card (Link4D N))
      = 2 ^ Fintype.card (Link4D N) * 4 ^ Fintype.card (Link4D N) *
        spinSiteIntegral hN (half S) k := by ring
    _ ≤ 4 ^ parts hN S k * 2 ^ Fintype.card (Link4D N) * 4 ^ S.card := h1
    _ = 2 ^ Fintype.card (Link4D N) * (4 ^ S.card * 4 ^ parts hN S k) := by ring

end Quaternions

end

end Aperanton.MeansOverAFiniteGroupAndSiteIntegrals4D
