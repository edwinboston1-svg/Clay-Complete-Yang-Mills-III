/-
  Aperanton.ExactAreaLawOfParityGaugeTheory
  Gauge theory with the group of two elements on a closed surface: the sum over connections
  localizes on holonomy vectors of even total parity, and the Wilson loop of a bounding cycle
  obeys an exact area law, N_k = (3 ^ (F - k) + 3 ^ k) / 2 at the reference weight.

  Source organ: STDLIB/iii/aether/sagene.iii (S-1 the localization, S-2 the area law).

  Built with Lean 4.35.0 on 2026-12-10 and imported by Aperanton.lean.
-/
import Aperanton.Perron

set_option linter.style.header false

/-!
# The exact area law of parity gauge theory

On a closed surface with face set `ι` every edge lies on exactly two faces, so the holonomy
vector `t : ι → Bool` of a connection with values in `Z/2` has even total parity, and this is
the only constraint. The interaction is this one linear constraint. With a weight `a i` on a
face of holonomy `false` and `b i` on a face of holonomy `true`:

* `sum_prod_bool`: the unconstrained sum of the product of the weights is `∏ (a i + b i)`.
* `sum_parity_weighted`: the sum with the factor `1 + ∏ sign`, which is 2 on vectors of even
  parity and 0 on the others, is `∏ (a i + b i) + ∏ (a i - b i)`.
* `prod_inside_outside`: for a set `A` of faces, `∏ (if i ∈ A then 1 else 3) = 3 ^ (F - |A|)`.
* `area_law`: at the reference weight `a = 2`, `b = 1`, with the Wilson loop that bounds `A`
  inserted (a sign on the faces of `A`), twice the constrained sum is
  `3 ^ (F - |A|) + 3 ^ |A|`. It depends on `A` only through its size, it is symmetric under the
  exchange of `A` and its complement, and it decays by a factor that tends to 3 per face.
-/

namespace Aperanton.ExactAreaLawOfParityGaugeTheory

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unconstrained sum over holonomy vectors factorizes over the faces. -/
theorem sum_prod_bool (f : ι → Bool → ℤ) :
    ∑ t : ι → Bool, ∏ i, f i (t i) = ∏ i, (f i true + f i false) := by
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]

/-- The sign of one face. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

theorem sgn_true : sgn true = -1 := ite_eq_left rfl

theorem sgn_false : sgn false = 1 := ite_eq_right Bool.false_ne_true

/-- **Localization.** The sum with the parity factor `1 + ∏ sign`. -/
theorem sum_parity_weighted (a b : ι → ℤ) :
    ∑ t : ι → Bool, (1 + ∏ i, sgn (t i)) * ∏ i, (if t i then b i else a i) =
      ∏ i, (a i + b i) + ∏ i, (a i - b i) := by
  have h1 : ∑ t : ι → Bool, ∏ i, (if t i then b i else a i) = ∏ i, (a i + b i) := by
    rw [sum_prod_bool (fun i c => if c then b i else a i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    show (if true = true then b i else a i) + (if false = true then b i else a i) = a i + b i
    rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
    ring
  have h2 : ∑ t : ι → Bool, ∏ i, (sgn (t i) * (if t i then b i else a i)) =
      ∏ i, (a i - b i) := by
    rw [sum_prod_bool (fun i c => sgn c * (if c then b i else a i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    show sgn true * (if true = true then b i else a i) +
        sgn false * (if false = true then b i else a i) = a i - b i
    rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true, sgn_true, sgn_false]
    ring
  calc ∑ t : ι → Bool, (1 + ∏ i, sgn (t i)) * ∏ i, (if t i then b i else a i)
      = ∑ t : ι → Bool, (∏ i, (if t i then b i else a i) +
          ∏ i, (sgn (t i) * (if t i then b i else a i))) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.prod_mul_distrib]
        ring
    _ = ∏ i, (a i + b i) + ∏ i, (a i - b i) := by
        rw [Finset.sum_add_distrib, h1, h2]

/-- A product that is 1 on a set of faces and 3 off it. -/
theorem prod_inside_outside (A : Finset ι) :
    ∏ i, (if i ∈ A then (1 : ℤ) else 3) = 3 ^ (Fintype.card ι - A.card) := by
  have h1 : ∏ i ∈ A, (if i ∈ A then (1 : ℤ) else 3) = 1 :=
    Finset.prod_eq_one fun i hi => ite_eq_left hi
  have h2 : ∏ i ∈ Finset.univ \ A, (if i ∈ A then (1 : ℤ) else 3) =
      3 ^ (Finset.univ \ A).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2
  rw [← Finset.prod_sdiff (Finset.subset_univ A), h1, h2, mul_one, Finset.card_univ_sdiff]

/-- A product that is 3 on a set of faces and 1 off it. -/
theorem prod_outside_inside (A : Finset ι) :
    ∏ i, (if i ∈ A then (3 : ℤ) else 1) = 3 ^ A.card := by
  have h1 : ∏ i ∈ A, (if i ∈ A then (3 : ℤ) else 1) = 3 ^ A.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => ite_eq_left hi
  have h2 : ∏ i ∈ Finset.univ \ A, (if i ∈ A then (3 : ℤ) else 1) = 1 :=
    Finset.prod_eq_one fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2
  rw [← Finset.prod_sdiff (Finset.subset_univ A), h1, h2, one_mul]

/-- **The exact area law.** At the reference weight (2 on a face of trivial holonomy, 1
otherwise), with the Wilson loop that bounds the face set `A` inserted as a sign on the faces
of `A`, twice the sum over the holonomy vectors of even parity is `3 ^ (F - |A|) + 3 ^ |A|`. -/
theorem area_law (A : Finset ι) :
    ∑ t : ι → Bool, (1 + ∏ i, sgn (t i)) *
        ∏ i, (if t i then (if i ∈ A then (-1 : ℤ) else 1) else 2) =
      3 ^ (Fintype.card ι - A.card) + 3 ^ A.card := by
  rw [sum_parity_weighted (fun _ => (2 : ℤ)) (fun i => if i ∈ A then (-1 : ℤ) else 1)]
  have e1 : ∏ i, ((2 : ℤ) + (if i ∈ A then (-1 : ℤ) else 1)) =
      ∏ i, (if i ∈ A then (1 : ℤ) else 3) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> norm_num
  have e2 : ∏ i, ((2 : ℤ) - (if i ∈ A then (-1 : ℤ) else 1)) =
      ∏ i, (if i ∈ A then (3 : ℤ) else 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> norm_num
  rw [e1, e2, prod_inside_outside, prod_outside_inside]

end Aperanton.ExactAreaLawOfParityGaugeTheory
