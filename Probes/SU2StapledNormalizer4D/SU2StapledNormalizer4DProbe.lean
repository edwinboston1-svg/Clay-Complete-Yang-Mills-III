/-
  Known answers of the module SU2StapledNormalizer4D (its longer text).
  KA1: the quotient su2CharRatio1 x / x at 2 is at most its value at 1.
  KA2: the two supporting lines at s = 0:
       (t / 2) * su2CharRatio1 t ≤ log (I₀ t) - log (I₀ 0) ≤ t * su2CharRatio1 t.
  KA3: the dispersion of every fine field at every coarse link lies in [0, 1].
  KA4: the stapled kernel of SU(2) is at least exp (peak a - a * deficit + w * D) at every fine
       field, every coarse link value and every sharpness a > 0.
  KA5: the logarithm of the kernel is at most peak a - a * deficit + w * D + w * D ^ 2.
-/
import Aperanton.SU2StapledNormalizer4D

set_option linter.style.header false

set_option autoImplicit false

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2HaarBesselEnclosure4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.SU2StapledNormalizer4D

namespace Aperanton.SU2StapledNormalizerProbe

/-- KA1. -/
theorem ka1 : su2CharRatio1 2 / 2 ≤ su2CharRatio1 1 / 1 :=
  ratio_over_argument_antitone (mem_Ioi.mpr one_pos) (mem_Ioi.mpr two_pos) one_le_two

/-- KA2. -/
theorem ka2 {t : ℝ} (ht : 0 < t) :
    su2CharRatio1 t / (2 * t) * (t ^ 2 - 0 ^ 2) ≤
        Real.log (su2WeylI0 t) - Real.log (su2WeylI0 0) ∧
      Real.log (su2WeylI0 t) - Real.log (su2WeylI0 0) ≤ su2CharRatio1 t * (t - 0) :=
  log_integral_sandwich le_rfl ht.le ht

/-- KA3. -/
theorem ka3 {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) :
    0 ≤ dispersion U ℓ ∧ dispersion U ℓ ≤ 1 := by
  rw [dispersion_eq]
  have h0 := radius_nonneg U ℓ
  have h1 := radius_le_one U ℓ
  constructor
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  · nlinarith [sq_nonneg (pathRadius U ℓ)]

/-- KA4. -/
theorem ka4 {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) {a : ℝ}
    (ha : 0 < a) (v : SU2Group) :
    peak a - a * stapledPathDeficit su2FundRep U ℓ v +
        a * su2CharRatio1 (2 * a) * dispersion U ℓ ≤
      Real.log (stapledLinkKer SU2Group chi a U ℓ v) := by
  obtain ⟨h, -, -⟩ := log_kernel_dispersion U ℓ ha v
  linarith

/-- KA5. -/
theorem ka5 {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) {a : ℝ}
    (ha : 0 < a) (v : SU2Group) :
    Real.log (stapledLinkKer SU2Group chi a U ℓ v) ≤
      peak a - a * stapledPathDeficit su2FundRep U ℓ v +
        a * su2CharRatio1 (2 * a) * dispersion U ℓ +
        a * su2CharRatio1 (2 * a) * dispersion U ℓ ^ 2 := by
  obtain ⟨-, -, h⟩ := log_kernel_dispersion U ℓ ha v
  linarith

end Aperanton.SU2StapledNormalizerProbe

#print axioms Aperanton.SU2StapledNormalizerProbe.ka1
#print axioms Aperanton.SU2StapledNormalizerProbe.ka2
#print axioms Aperanton.SU2StapledNormalizerProbe.ka3
#print axioms Aperanton.SU2StapledNormalizerProbe.ka4
#print axioms Aperanton.SU2StapledNormalizerProbe.ka5
