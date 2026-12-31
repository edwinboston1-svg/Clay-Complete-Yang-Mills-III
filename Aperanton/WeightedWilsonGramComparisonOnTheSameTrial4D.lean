import Aperanton.TheJointSeparatingLayerAtAWilsonPivot4D

/-!
# The localized Gram inequality with a signed outer current

CG418 (11), (13), (14), (43)-(45) and (51). H is the common positive
polynomial denominator. There is one physical trial, one test square, and
one invariant frame. A continuous majorant for the layer charge times
within-law force variance can be integrated against that very square.
The smallness of this integral on the surviving histories is still open.
-/

namespace Aperanton.WeightedWilsonGramComparisonOnTheSameTrial4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "σ₀" => probHaar G₂

def square (φ H : G₂ → ℝ) (z : G₂) := φ z ^ 2 * H z ^ 2

def gram (φ : G₂ → ℝ) (J : G₂ → Fin 3 → ℝ) :=
  ∫ z, φ z ^ 2 * ∑ i, J z i ^ 2 ∂σ₀

def mixed (φ : G₂ → ℝ) (G L : G₂ → Fin 3 → ℝ) :=
  ∫ z, φ z ^ 2 * ∑ i, G z i * L z i ∂σ₀

/-- The mixed quadratic form keeps its negative sign through localization. -/
theorem outer_gram {φ : G₂ → ℝ} {G L : G₂ → Fin 3 → ℝ} (hc : Continuous φ)
    (hg : ∀ i, Continuous fun z ↦ G z i) (hl : ∀ i, Continuous fun z ↦ L z i) :
    gram φ (fun z i ↦ G z i - L z i) =
      gram φ G + gram φ L - 2 * mixed φ G L := by
  have eq (z : G₂) :
      φ z ^ 2 * (∑ i, (G z i - L z i) ^ 2) =
      φ z ^ 2 * (∑ i, G z i ^ 2) + φ z ^ 2 * (∑ i, L z i ^ 2) -
      2 * (φ z ^ 2 * ∑ i, G z i * L z i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have cg := (hc.pow 2).mul (continuous_finsetSum Finset.univ fun i _ ↦ (hg i).pow 2)
  have cl := (hc.pow 2).mul (continuous_finsetSum Finset.univ fun i _ ↦ (hl i).pow 2)
  have cm := (hc.pow 2).mul (continuous_finsetSum Finset.univ fun i _ ↦ (hg i).mul (hl i))
  unfold gram mixed
  simp_rw [eq]
  erw [integral_sub (intC (cg.add cl)) (intC (continuous_const.mul cm)),
    integral_add (intC cg) (intC cl), integral_const_mul]
  rfl

/-- Young's inequality applied after taking the signed difference.
The error is in the full vector, with no factor of three. -/
theorem vector_error {u v : Fin 3 → ℝ} {A E κ : ℝ} (hk : 0 < κ)
    (hu : (∑ i, u i ^ 2) ≤ A) (hv : (∑ i, (v i - u i) ^ 2) ≤ E) :
    (∑ i, v i ^ 2) ≤ (1+κ)*A + (1+1 / κ)*E := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+κ))
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1+1 / κ)))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  apply sub_nonneg.mp
  rw [show (1+κ) * u i ^ 2 + (1+1 / κ) * (v i-u i)^2 - v i^2 =
      (κ * u i - (v i - u i))^2 / κ by field_simp; ring]
  exact div_nonneg (sq_nonneg _) hk.le

/-- B may depend on the whole prefix and on z. Only its integral against
the original localized square needs an upper bound. No change of trial
measure to either of the two predictive densities is made here. -/
theorem localized {φ H B : G₂ → ℝ} {J U : G₂ → Fin 3 → ℝ} {κ ε P : ℝ}
    (hk : 0 < κ) (hh : ∀ z, 0 < H z)
    (hc : Continuous φ) (ch : Continuous H) (cb : Continuous B)
    (cj : ∀ i, Continuous fun z ↦ J z i)
    (hu : ∀ z, (∑ i, U z i ^ 2) ≤ B z)
    (he : ∀ z, (∑ i, (J z i / H z - U z i) ^ 2) ≤ ε ^ 2)
    (hB : (∫ z, square φ H z * B z ∂σ₀) ≤ P * ∫ z, square φ H z ∂σ₀) :
    gram φ J ≤ ((1+κ)*P + (1+1 / κ)*ε^2) * ∫ z, square φ H z ∂σ₀ := by
  have cs : Continuous (square φ H) := (hc.pow 2).mul (ch.pow 2)
  have cl := (hc.pow 2).mul (continuous_finsetSum Finset.univ fun i _ ↦ (cj i).pow 2)
  have hl (z : G₂) : φ z ^ 2 * (∑ i, J z i ^ 2) ≤
      (1+κ) * (square φ H z * B z) + ((1+1 / κ)*ε^2) * square φ H z := by
    have hv := vector_error hk (hu z) (he z)
    have hn : 0 ≤ square φ H z := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have ha := mul_le_mul_of_nonneg_left hv hn
    rw [Finset.mul_sum] at ha
    have eq (i) : square φ H z * (J z i / H z)^2 = φ z^2 * J z i ^ 2 := by
      unfold square
      have hz := hh z
      field_simp
    simp_rw [eq] at ha
    rw [Finset.mul_sum]
    linarith only [ha]
  have hi := integral_mono (μ := σ₀) (intC cl)
    (intC ((continuous_const.mul (cs.mul cb)).add (continuous_const.mul cs))) hl
  erw [integral_add (intC (continuous_const.mul (cs.mul cb))) (intC (continuous_const.mul cs)),
    integral_const_mul, integral_const_mul] at hi
  unfold gram
  have hv := mul_le_mul_of_nonneg_left hB (show 0 ≤ 1+κ by positivity)
  simp only [Pi.mul_apply] at hi
  exact hi.trans (by linarith only [hv])

/-- A constant majorant is an option for every polynomial degree. -/
theorem pointwise {φ H B : G₂ → ℝ} {P : ℝ}
    (hc : Continuous φ) (ch : Continuous H) (cb : Continuous B)
    (hB : ∀ z, B z ≤ P) :
    (∫ z, square φ H z * B z ∂σ₀) ≤ P * ∫ z, square φ H z ∂σ₀ := by
  have cs : Continuous (square φ H) := (hc.pow 2).mul (ch.pow 2)
  rw [mul_comm, ← integral_mul_const]
  exact integral_mono (intC (cs.mul cb)) (intC (cs.mul continuous_const))
    (fun z ↦ mul_le_mul_of_nonneg_left (hB z) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Both moving normalizers at parent and trial survive the second cut. -/
theorem cut_increment {a b A B r₀ r₁ R₀ R₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) (hu : 0 < r₀) (hv : 0 < r₁)
    (hU : 0 < R₀) (hV : 0 < R₁) :
    Real.log ((b*r₁)/(a*r₀)/((B*R₁)/(A*R₀))) =
      Real.log (b/a/(B/A)) + Real.log r₁ - Real.log r₀ - Real.log R₁ + Real.log R₀ := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul hb.ne' hv.ne',
    Real.log_mul ha.ne' hu.ne', Real.log_mul hB.ne' hV.ne', Real.log_mul hA.ne' hU.ne',
    Real.log_div (by positivity) (by positivity), Real.log_div hb.ne' ha.ne',
    Real.log_div hB.ne' hA.ne']
  ring

/-- Ordinary site means at the two ends must be recomputed separately. -/
theorem cut_site {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (x X d D : ℝ) :
    (x-d)/(a*r) - (X-D)/(A*R) =
      (x/a - X/A) + ((1-r)*x-d)/(a*r) - ((1-R)*X-D)/(A*R) := by
  field_simp
  ring

/-- Exact per-pivot cost of using CG418 (13) with κ = R⁻¹⁴. -/
theorem finite_price {R : ℝ} (hR : 0 < R) (J : ℝ) :
    (1+1/R^14) * (J / R ^ 4) + (1+1/(1/R^14)) * (1/R^16)^2 =
      ((1+1/R^14)*(J+1/R^14))/R^4 := by
  field_simp
  ring

/-- A weighted sum allows nonuniform allocation between pivots and channels.
L and C denote squared prices throughout. -/
theorem weighted {ι : Type*} (I : Finset ι) {ω L C : ι → ℝ}
    {R n J K : ℝ} (hR : 0 < R) (hj : 0 ≤ J) (hk : 0 ≤ K)
    (hc : (I.card : ℝ) ≤ 2304 * n * R ^ 4)
    (hw : ∀ i ∈ I, 0 ≤ ω i ∧ ω i ≤ 1)
    (hl : ∀ i ∈ I, L i ≤ J / R ^ 4) (hs : ∀ i ∈ I, C i ≤ K / R ^ 4) :
    (∑ i ∈ I, (ω i * L i + (ω i)^2 * C i)) ≤ 2304*(J+K)*n := by
  calc
    _ ≤ ∑ _i ∈ I, (J / R ^ 4 + K / R ^ 4) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      obtain ⟨h₀,h₁⟩ := hw i hi
      exact add_le_add
        ((mul_le_mul_of_nonneg_left (hl i hi) h₀).trans (mul_le_of_le_one_left
          (by positivity) h₁))
        ((mul_le_mul_of_nonneg_left (hs i hi) (sq_nonneg _)).trans
          (mul_le_of_le_one_left (by positivity) (by nlinarith)))
    _ = (I.card : ℝ) * (J / R ^ 4 + K / R ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2304 * n * R ^ 4) * (J / R ^ 4 + K / R ^ 4) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp

/-- A common ordinary exceptional set may be enlarged by the cube deletion.
The factor counting signs is applied only to the sign-specific error. -/
theorem deletion {n : ℕ} {R γ C M v : ℝ}
    (hc : M * Real.exp (-4 * v) ≤ Real.exp (-γ * R))
    {bad : ℝ} (hb : bad ≤ (2 : ℝ) ^ n * (C * Real.exp (-γ * R)) + M * Real.exp (-4 * v)) :
    bad ≤ ((2 : ℝ) ^ n * C + 1) * Real.exp (-γ * R) := by
  linarith only [hc, hb]

end
end Aperanton.WeightedWilsonGramComparisonOnTheSameTrial4D
