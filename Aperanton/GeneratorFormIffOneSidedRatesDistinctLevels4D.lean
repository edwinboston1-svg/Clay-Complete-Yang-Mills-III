/-
  Aperanton/GeneratorFormIffOneSidedRatesDistinctLevels4D.lean -- FOR PAIRWISE DISTINCT LEVELS THE
  COMPLETED-SQUARE CERTIFICATE `GeneratorFormAt` HOLDS IF AND ONLY IF EVERY EXCITED LEVEL HAS THE
  ONE-SIDED RATE: THE CERTIFICATE OF ROOT 796 IS ITS OWN CONCLUSION (GF1, GF2).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-PLAN-OF-RECORD-4D-PREREGISTRATION.md, act 1.1.C1.L
  (staked under C1 before this module).  2026-12-06.

  (UNB) is NOT proved and (A) is NOT proved; this module proves neither.  It says what the
  certificate is worth.  `GeneratorFormAt W lam k₀ c` asks for SOME frame matrix `a`.  When the
  levels `lam` are pairwise distinct, the matrix `a k l = -W k l * (lam l - lam k)⁻¹` cancels
  every off-diagonal entry `W k l + (lam l - lam k) * a k l`, and what is left is the diagonal:
  the one-sided rates.  So the certificate exists exactly when the rates of PC7 hold.  The frame is
  unrestricted in that definition: a transport field of the slice's law is not an object of the
  library, and nothing here says what a certificate with a RESTRICTED frame is worth.

  GF1 `generatorFormAt_of_oneSided`: the one-sided rates give the certificate.
  GF2 `generatorFormAt_iff_oneSided`: with PC7 (`oneSided_of_generatorFormAt`), the equivalence.
-/
import Aperanton.PairLawChainFormAndOneStepSlope4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

open Matrix Finset

namespace Aperanton.GeneratorFormIffOneSidedRatesDistinctLevels4D

open Aperanton.PairLawChainFormAndOneStepSlope4D

noncomputable section

/-- **GF1 (`generatorFormAt_of_oneSided`).** For pairwise distinct levels the one-sided rates
    give the completed-square certificate: the frame `a k l = -W k l * (lam l - lam k)⁻¹`
    cancels every off-diagonal entry.  The converse of PC7. -/
theorem generatorFormAt_of_oneSided {I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix I I ℝ) (lam : I → ℝ) (k₀ : I) {c : ℝ} (hinj : Function.Injective lam)
    (h : ∀ k ∈ Finset.univ.erase k₀,
      W k k / lam k - W k₀ k₀ / lam k₀ ≤ c * Real.log (lam k₀ / lam k)) :
    GeneratorFormAt W lam k₀ c := by
  unfold GeneratorFormAt
  refine ⟨fun k l ↦ -W k l * (lam l - lam k)⁻¹, fun x hx ↦ ?_⟩
  have hL : ∑ k, ∑ l ∈ Finset.univ.erase k,
      x k * (logKernel (lam k) (lam l) *
        (W k l + (lam l - lam k) * (-W k l * (lam l - lam k)⁻¹))) * x l = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l hl ↦ ?_
    have hne : lam l - lam k ≠ 0 :=
      sub_ne_zero.mpr fun he ↦ Finset.ne_of_mem_erase hl (hinj he)
    have h0 : W k l + (lam l - lam k) * (-W k l * (lam l - lam k)⁻¹) = 0 := by
      rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]
      ring
    rw [h0, mul_zero, mul_zero, zero_mul]
  have hR : 0 ≤ ∑ k,
      (c * Real.log (lam k₀ / lam k) - (W k k / lam k - W k₀ k₀ / lam k₀)) * x k ^ 2 := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    by_cases hk : k = k₀
    · have hxk : x k = 0 := by
        rw [hk]
        exact hx
      rw [hxk]
      simp
    · exact mul_nonneg
        (sub_nonneg.mpr (h k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩))) (sq_nonneg _)
  exact hL.le.trans hR

/-- **GF2 (`generatorFormAt_iff_oneSided`).** For pairwise distinct levels the completed-square
    certificate is equivalent to the one-sided rates at every excited level. -/
theorem generatorFormAt_iff_oneSided {I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix I I ℝ) (lam : I → ℝ) (k₀ : I) {c : ℝ} (hinj : Function.Injective lam) :
    GeneratorFormAt W lam k₀ c ↔
      ∀ k ∈ Finset.univ.erase k₀,
        W k k / lam k - W k₀ k₀ / lam k₀ ≤ c * Real.log (lam k₀ / lam k) :=
  ⟨fun hgf ↦ oneSided_of_generatorFormAt W lam k₀ hgf,
    generatorFormAt_of_oneSided W lam k₀ hinj⟩

end

end Aperanton.GeneratorFormIffOneSidedRatesDistinctLevels4D
