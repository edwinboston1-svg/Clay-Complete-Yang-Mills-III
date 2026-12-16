/-
  Aperanton/RatFuncDerivative.lean -- THE DERIVATIVE OF A FRACTION, ITS VANISHING IN CHARACTERISTIC `p`,
  AND ITS REDUCTION ALONG THE GAUSS VALUATION.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 49 (staked alone at `60a1009bf9`), items D0 to D5.  It stands on `GaussValuation` (seat
  `iii-6f`).  Mathlib holds no derivative on `RatFunc` at this toolchain.

  `K` a field; `K[X] → K(X)` is `algebraMap K[X] (RatFunc K)`.
   D0  `ratDeriv R := (num′·den − num·den′) / den²`.
   D1  `ratDeriv_div`: for `Q ≠ 0`, `ratDeriv (P / Q) = (P′Q − PQ′) / Q²`.
   D2  `ratDeriv_algebraMap`, `ratDeriv_zero`, `ratDeriv_add`, `ratDeriv_C_mul`, `ratDeriv_sum`.
   D3  `expand_contract_of_ratDeriv_eq_zero`: in characteristic `p` (a prime), `ratDeriv R = 0` gives
       numerator and denominator of the form `g(X^p)`.
   D4  `ratDeriv_memG`: for `r` in the Gauss ring of a valuation subring `A`, `ratDeriv r` is in it
       and `resG (ratDeriv r) = ratDeriv (resG r)`.
   D5  `natDegree_denom_resG_le`: `natDegree (resG r).denom ≤ natDegree r.denom`; with it
       `const_mem_of_coe_eq_C` (a constant of the Gauss ring is in `A`).

  Classical: `W = 0`; the claim is the build.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.GaussValuation

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

open IsLocalRing Polynomial

namespace Aperanton.RatFuncDerivative

open Aperanton.ReductionOfPoints Aperanton.GaussValuation

noncomputable section

/-! ## D0 to D2. The derivative of a fraction -/

section Field

variable {K : Type*} [Field K]

/-- **D0.** The derivative of a fraction. -/
def ratDeriv (R : RatFunc K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (derivative R.num * R.denom - R.num * derivative R.denom) /
    algebraMap K[X] (RatFunc K) (R.denom ^ 2)

/-- **D1, any writing.** -/
theorem ratDeriv_div (P Q : K[X]) (hQ : Q ≠ 0) :
    ratDeriv (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) =
      algebraMap K[X] (RatFunc K) (derivative P * Q - P * derivative Q) /
        algebraMap K[X] (RatFunc K) (Q ^ 2) := by
  obtain ⟨R, hR⟩ : ∃ R : RatFunc K,
      R = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q := ⟨_, rfl⟩
  rw [← hR]
  have hQe : algebraMap K[X] (RatFunc K) Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ
  have hde : algebraMap K[X] (RatFunc K) R.denom ≠ 0 := RatFunc.algebraMap_ne_zero R.denom_ne_zero
  have h1 : R.num * Q = P * R.denom := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_mul]
    have h : algebraMap K[X] (RatFunc K) R.num / algebraMap K[X] (RatFunc K) R.denom =
        algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q :=
      (RatFunc.num_div_denom R).trans hR
    exact (div_eq_div_iff hde hQe).mp h
  have h2 : derivative R.num * Q + R.num * derivative Q =
      derivative P * R.denom + P * derivative R.denom := by
    have h := congrArg derivative h1
    rwa [derivative_mul, derivative_mul] at h
  unfold ratDeriv
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 R.denom_ne_zero))
    (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hQ)), ← map_mul, ← map_mul]
  congr 1
  linear_combination (R.denom * Q) * h2 - (derivative R.denom * Q + derivative Q * R.denom) * h1

/-- **D2.** The derivative of a polynomial. -/
theorem ratDeriv_algebraMap (P : K[X]) :
    ratDeriv (algebraMap K[X] (RatFunc K) P) = algebraMap K[X] (RatFunc K) (derivative P) := by
  have h := ratDeriv_div P 1 one_ne_zero
  rw [map_one, div_one, derivative_one, mul_one, mul_zero, sub_zero, one_pow, map_one,
    div_one] at h
  exact h

theorem ratDeriv_zero : ratDeriv (0 : RatFunc K) = 0 := by
  have h := ratDeriv_algebraMap (0 : K[X])
  rwa [map_zero, derivative_zero, map_zero] at h

/-- **D2.** The derivative of a sum. -/
theorem ratDeriv_add (R S : RatFunc K) : ratDeriv (R + S) = ratDeriv R + ratDeriv S := by
  have hd1 : algebraMap K[X] (RatFunc K) R.denom ≠ 0 := RatFunc.algebraMap_ne_zero R.denom_ne_zero
  have hd2 : algebraMap K[X] (RatFunc K) S.denom ≠ 0 := RatFunc.algebraMap_ne_zero S.denom_ne_zero
  have e : R + S = algebraMap K[X] (RatFunc K) (R.num * S.denom + S.num * R.denom) /
      algebraMap K[X] (RatFunc K) (R.denom * S.denom) := by
    rw [map_add, map_mul, map_mul, map_mul, eq_div_iff (mul_ne_zero hd1 hd2)]
    have hR := RatFunc.num_div_denom R
    have hS := RatFunc.num_div_denom S
    have hR' : R * algebraMap K[X] (RatFunc K) R.denom = algebraMap K[X] (RatFunc K) R.num :=
      (eq_div_iff hd1).mp hR.symm
    have hS' : S * algebraMap K[X] (RatFunc K) S.denom = algebraMap K[X] (RatFunc K) S.num :=
      (eq_div_iff hd2).mp hS.symm
    rw [← hR', ← hS']
    ring
  rw [e, ratDeriv_div _ _ (mul_ne_zero R.denom_ne_zero S.denom_ne_zero)]
  unfold ratDeriv
  rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 R.denom_ne_zero))
    (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 S.denom_ne_zero)), ← map_mul, ← map_mul,
    ← map_mul, ← map_add]
  congr 2
  · simp only [derivative_add, derivative_mul]
    ring
  · ring

/-- **D2.** A constant comes out. -/
theorem ratDeriv_C_mul (c : K) (R : RatFunc K) :
    ratDeriv (algebraMap K[X] (RatFunc K) (C c) * R) =
      algebraMap K[X] (RatFunc K) (C c) * ratDeriv R := by
  have e : algebraMap K[X] (RatFunc K) (C c) * R =
      algebraMap K[X] (RatFunc K) (C c * R.num) / algebraMap K[X] (RatFunc K) R.denom := by
    rw [map_mul, mul_div_assoc, RatFunc.num_div_denom]
  rw [e, ratDeriv_div _ _ R.denom_ne_zero]
  unfold ratDeriv
  rw [← mul_div_assoc, ← map_mul]
  congr 2
  rw [derivative_mul, derivative_C]
  ring

/-- **D2.** The derivative of a finite sum. -/
theorem ratDeriv_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc K) :
    ratDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, ratDeriv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ratDeriv_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ratDeriv_add, ih]

/-! ## D3. Derivative zero in characteristic `p` -/

/-- **D3.** In characteristic `p`, a fraction with derivative zero has numerator and denominator
of the form `g(X^p)`. -/
theorem expand_contract_of_ratDeriv_eq_zero (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {R : RatFunc K} (h : ratDeriv R = 0) :
    expand K p (contract p R.num) = R.num ∧ expand K p (contract p R.denom) = R.denom := by
  have hd : R.denom ≠ 0 := R.denom_ne_zero
  have hw : derivative R.num * R.denom - R.num * derivative R.denom = 0 := by
    unfold ratDeriv at h
    rcases div_eq_zero_iff.mp h with h0 | h0
    · exact RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm)
    · exact absurd h0 (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hd))
  have hcop : IsCoprime R.num R.denom := R.isCoprime_num_denom
  have hd' : derivative R.denom = 0 := by
    by_contra hne
    have h1 : R.denom ∣ R.num * derivative R.denom :=
      ⟨derivative R.num, by linear_combination -hw⟩
    have hdvd : R.denom ∣ derivative R.denom := hcop.symm.dvd_of_dvd_mul_left h1
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd hne
    by_cases h0 : R.denom.natDegree = 0
    · apply hne
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, derivative_C]
    · exact absurd hdeg (not_le.mpr (natDegree_derivative_lt h0))
  have hn' : derivative R.num = 0 := by
    rw [hd', mul_zero, sub_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_right hd
  exact ⟨expand_contract p hn' hp.out.ne_zero, expand_contract p hd' hp.out.ne_zero⟩

end Field

/-! ## D4, D5. The reduction along the Gauss valuation -/

variable {K : Type*} [Field K] (A : ValuationSubring K)

/-- A constant that is in the Gauss ring is in `A`. -/
theorem const_mem_of_coe_eq_C (r : gaussSubring A) (c : K)
    (hc : (r : RatFunc K) = RatFunc.C c) : c ∈ A := by
  obtain ⟨g, h, hh, e⟩ := (mem_gaussSubring A).mp r.2
  have e0 : RatFunc.C c * iota A h = iota A g := by rw [← hc]; exact e
  have e1 : g.map A.subtype = C c * h.map A.subtype := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, RatFunc.algebraMap_C]
    exact e0.symm
  obtain ⟨j, hj⟩ : ∃ j, (rho A h).coeff j ≠ 0 := by
    by_contra hall
    apply hh
    ext j
    rw [coeff_zero]
    by_contra hj
    exact hall ⟨j, hj⟩
  rw [rho_apply, coeff_map] at hj
  obtain ⟨v, hv⟩ := (isUnit_of_residue_ne_zero hj).exists_right_inv
  have hv' : ((h.coeff j : A) : K) * (v : K) = 1 := congrArg Subtype.val hv
  have ecj := congrArg (fun q : K[X] ↦ q.coeff j) e1
  simp only [coeff_map, coeff_C_mul] at ecj
  have ecj' : ((g.coeff j : A) : K) = c * ((h.coeff j : A) : K) := ecj
  have hcm : c = ((g.coeff j * v : A) : K) := by
    show c = ((g.coeff j : A) : K) * (v : K)
    rw [ecj', mul_assoc, hv', mul_one]
  rw [hcm]
  exact SetLike.coe_mem _

/-- **D4, the reduction of a derivative.** -/
theorem ratDeriv_memG (r : gaussSubring A) :
    ∃ q : gaussSubring A, (q : RatFunc K) = ratDeriv (r : RatFunc K) ∧
      resG A q = ratDeriv (resG A r) := by
  obtain ⟨g, h, hh, e⟩ := (mem_gaussSubring A).mp r.2
  have hih : iota A h ≠ 0 := iota_ne_zero A hh
  have hhK : h.map A.subtype ≠ 0 := by
    intro h0
    apply hih
    rw [iota_apply, h0, map_zero]
  have er : (r : RatFunc K) = algebraMap K[X] (RatFunc K) (g.map A.subtype) /
      algebraMap K[X] (RatFunc K) (h.map A.subtype) := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hhK)]
    exact e
  have hD : ratDeriv (r : RatFunc K) =
      iota A (derivative g * h - g * derivative h) / iota A (h ^ 2) := by
    rw [er, ratDeriv_div _ _ hhK, iota_apply, iota_apply]
    congr 2
    · simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]
    · rw [Polynomial.map_pow]
  have hh2 : rho A (h ^ 2) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero 2 hh
  obtain ⟨w, hw⟩ := (isUnit_polyG A (h ^ 2) hh2).exists_right_inv
  have hwK : (w : RatFunc K) = (iota A (h ^ 2))⁻¹ := by
    have h1 : iota A (h ^ 2) * (w : RatFunc K) = 1 := congrArg Subtype.val hw
    exact eq_inv_of_mul_eq_one_right h1
  have hwk : resG A w = (algebraMap (ResidueField A)[X] (RatFunc (ResidueField A))
      (rho A (h ^ 2)))⁻¹ := by
    have h1 := congrArg (resG A) hw
    rw [map_mul, map_one, resG_polyG] at h1
    exact eq_inv_of_mul_eq_one_right h1
  refine ⟨polyG A (derivative g * h - g * derivative h) * w, ?_, ?_⟩
  · show iota A (derivative g * h - g * derivative h) * (w : RatFunc K) = _
    rw [hD, hwK, div_eq_mul_inv]
  · rw [map_mul, resG_polyG, hwk, resG_apply A r hh e]
    unfold fracRes
    rw [ratDeriv_div _ _ hh, ← div_eq_mul_inv]
    congr 2
    · simp only [map_sub, map_mul, rho_apply, Polynomial.derivative_map]
    · rw [map_pow]

/-- **D5, the denominator does not grow.** -/
theorem natDegree_denom_resG_le (r : gaussSubring A) :
    (resG A r).denom.natDegree ≤ (r : RatFunc K).denom.natDegree := by
  by_cases hr0 : (r : RatFunc K) = 0
  · have h0 : r = 0 := Subtype.ext hr0
    rw [h0, map_zero, RatFunc.denom_zero, natDegree_one]
    exact Nat.zero_le _
  obtain ⟨c, P', hc0, nP, eP⟩ :=
    exists_primitive A (r : RatFunc K).num (RatFunc.num_ne_zero hr0)
  obtain ⟨d, Q', hd0, nQ, eQ⟩ :=
    exists_primitive A (r : RatFunc K).denom (r : RatFunc K).denom_ne_zero
  have hdegQ' : (r : RatFunc K).denom.natDegree = Q'.natDegree := by
    rw [eQ, Polynomial.natDegree_C_mul hd0,
      Polynomial.natDegree_map_eq_of_injective (fun x y h ↦ Subtype.ext h)]
  have hiP : iota A P' ≠ 0 := iota_ne_zero A nP
  have hiQ : iota A Q' ≠ 0 := iota_ne_zero A nQ
  have hCd : RatFunc.C d ≠ 0 := (map_ne_zero_iff _ RatFunc.C_injective).mpr hd0
  have hfrac : RatFunc.C c * iota A P' / (RatFunc.C d * iota A Q') = (r : RatFunc K) := by
    have hr' := RatFunc.num_div_denom (r : RatFunc K)
    rw [eP, eQ, map_mul, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C] at hr'
    exact hr'
  -- `c / d` is in `A`: it is `r · Q' / P'`, a constant of the Gauss ring
  obtain ⟨vP, hvP⟩ := (isUnit_polyG A P' nP).exists_right_inv
  have hvPK : (vP : RatFunc K) = (iota A P')⁻¹ := by
    have h1 : iota A P' * (vP : RatFunc K) = 1 := congrArg Subtype.val hvP
    exact eq_inv_of_mul_eq_one_right h1
  have hκ : c / d ∈ A := by
    refine const_mem_of_coe_eq_C A (r * polyG A Q' * vP) (c / d) ?_
    show (r : RatFunc K) * iota A Q' * (vP : RatFunc K) = RatFunc.C (c / d)
    rw [hvPK, ← hfrac, map_div₀]
    field_simp
  have e : (r : RatFunc K) * iota A Q' = iota A (C (⟨c / d, hκ⟩ : A) * P') := by
    rw [iota_C_mk_mul, ← hfrac, map_div₀]
    field_simp
  rw [resG_apply A r nQ e]
  unfold fracRes
  have hdvd := RatFunc.denom_div_dvd (rho A (C (⟨c / d, hκ⟩ : A) * P')) (rho A Q')
  calc (algebraMap (ResidueField A)[X] (RatFunc (ResidueField A))
          (rho A (C (⟨c / d, hκ⟩ : A) * P')) /
        algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (rho A Q')).denom.natDegree
      ≤ (rho A Q').natDegree := Polynomial.natDegree_le_of_dvd hdvd nQ
    _ ≤ Q'.natDegree := by
        rw [rho_apply]
        exact Polynomial.natDegree_map_le
    _ = (r : RatFunc K).denom.natDegree := hdegQ'.symm

end

end Aperanton.RatFuncDerivative
