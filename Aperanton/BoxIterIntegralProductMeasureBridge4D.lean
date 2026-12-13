/-
  Aperanton.BoxIterIntegralProductMeasureBridge4D
  The iterated interval integral over a box `[a, b]^D` of a continuous function is its integral
  over the box for the product Lebesgue measure.
-/
import Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D

/-!
# The box integral of the library is the Lebesgue integral over the box

WHY. The chart boxes of the block steps are integrated in the library by `boxIterIntegral`, an
iterated interval integral in a fixed order of the coordinates (`Fin.cons`, the first coordinate
outermost). The theorems on the fading of the exterior (roots 865 to 868) are about layers of
coordinates that are integrated one after the other. To cut the coordinates of one flat chart
box into layers, in any order, the iterated integral has to be the integral for a measure: the
product Lebesgue measure restricted to the box. Then a permutation of the coordinates and a
splitting into two groups are statements about measure-preserving maps.

WHAT THE MODULE PROVES.

* `BMB0` (`boxSet`, `cons_mem_boxSet_iff`, `piFinSuccAbove_zero_symm_apply`,
  `continuous_cons_fixed`, `continuous_cons_pair`). The box as a set; the point
  `Fin.cons x₀ xs` is in the box of dimension `D + 1` iff `x₀` is in `[a, b]` and `xs` is in the
  box of dimension `D`; Mathlib's measurable equivalence of `ℝ^(D+1)` with `ℝ × ℝ^D` at the
  coordinate `0` is `Fin.cons`.
* `BMB1` (`boxIterIntegral_eq_setIntegral`). For `a ≤ b` and a continuous `f`,
  `boxIterIntegral D a b f = ∫ x in boxSet D a b, f x` (the volume of `Fin D → ℝ`).
  Induction on `D`: the measure-preserving equivalence at the coordinate `0`, Fubini on the
  compact product `[a, b] × [a, b]^D`, and the interval integral as the integral over `[a, b]`.

THE DOMAIN OF THE THEOREMS. Continuous integrands, boxes with `a ≤ b`, every dimension
(`D = 0` included: the box is one point of volume one).
-/

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D

namespace Aperanton.BoxIterIntegralProductMeasureBridge4D

noncomputable section

/-! ## Section 0 (`BMB0`). The box, and the equivalence at the coordinate `0` -/

/-- The box `[a, b]^D` as a set of `Fin D → ℝ`. -/
def boxSet (D : ℕ) (a b : ℝ) : Set (Fin D → ℝ) := Set.univ.pi fun _ ↦ Set.Icc a b

/-- The point `Fin.cons x₀ xs` is in the box of dimension `D + 1` iff `x₀ ∈ [a, b]` and `xs`
    is in the box of dimension `D`. -/
theorem cons_mem_boxSet_iff (D : ℕ) (a b x₀ : ℝ) (xs : Fin D → ℝ) :
    (Fin.cons x₀ xs : Fin (D + 1) → ℝ) ∈ boxSet (D + 1) a b ↔
      x₀ ∈ Set.Icc a b ∧ xs ∈ boxSet D a b := by
  unfold boxSet
  rw [Set.mem_univ_pi, Set.mem_univ_pi, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Mathlib's measurable equivalence of `ℝ^(D+1)` with `ℝ × ℝ^D` at the coordinate `0`: its
    inverse is `Fin.cons`. -/
theorem piFinSuccAbove_zero_symm_apply (D : ℕ) (p : ℝ × (Fin D → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D + 1) ↦ ℝ) 0).symm p =
      Fin.cons p.1 p.2 := by
  funext j
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
    Fin.insertNth_zero']

/-- `xs ↦ Fin.cons x₀ xs` is continuous. -/
theorem continuous_cons_fixed (D : ℕ) (x₀ : ℝ) :
    Continuous fun xs : Fin D → ℝ ↦ (Fin.cons x₀ xs : Fin (D + 1) → ℝ) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Fin.cons_zero]
    exact continuous_const
  · simp only [Fin.cons_succ]
    exact continuous_apply j

/-- `(x₀, xs) ↦ Fin.cons x₀ xs` is continuous. -/
theorem continuous_cons_pair (D : ℕ) :
    Continuous fun p : ℝ × (Fin D → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (D + 1) → ℝ) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Fin.cons_zero]
    exact continuous_fst
  · simp only [Fin.cons_succ]
    exact (continuous_apply j).comp continuous_snd

/-! ## Section 1 (`BMB1`). The bridge -/

/-- **`BMB1` (`boxIterIntegral_eq_setIntegral`).** THE BOX INTEGRAL IS THE LEBESGUE INTEGRAL OVER
    THE BOX. -/
theorem boxIterIntegral_eq_setIntegral {a b : ℝ} (hab : a ≤ b) :
    ∀ (D : ℕ) {f : (Fin D → ℝ) → ℝ}, Continuous f →
      boxIterIntegral D a b f = ∫ x in boxSet D a b, f x
  | 0, f, _ => by
      have hc : ∀ x : Fin 0 → ℝ, f x = f Fin.elim0 := fun x ↦
        congrArg f (Subsingleton.elim _ _)
      have hvol : (volume : Measure (Fin 0 → ℝ)).real (boxSet 0 a b) = 1 := by
        unfold boxSet
        rw [measureReal_def, volume_pi_pi, Finset.univ_eq_empty, Finset.prod_empty,
          ENNReal.toReal_one]
      have h1 : ∫ x in boxSet 0 a b, f x = ∫ _x in boxSet 0 a b, f Fin.elim0 :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hc x)
      rw [h1, setIntegral_const, hvol, one_smul]
      rfl
  | D + 1, f, hf => by
      have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (D + 1) ↦ ℝ) 0).symm
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D + 1) ↦ ℝ) 0)
      have h1 := he.setIntegral_preimage_emb
        (MeasurableEquiv.measurableEmbedding _) f (boxSet (D + 1) a b)
      have hpre : (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D + 1) ↦ ℝ) 0).symm) ⁻¹'
          boxSet (D + 1) a b = Set.Icc a b ×ˢ boxSet D a b := by
        ext p
        rw [Set.mem_preimage, piFinSuccAbove_zero_symm_apply, cons_mem_boxSet_iff,
          Set.mem_prod]
      have hin : ∀ x₀ : ℝ, ∫ xs in boxSet D a b, f (Fin.cons x₀ xs) =
          boxIterIntegral D a b (fun xs ↦ f (Fin.cons x₀ xs)) := fun x₀ ↦
        (boxIterIntegral_eq_setIntegral hab D (hf.comp (continuous_cons_fixed D x₀))).symm
      have hK : IsCompact (Set.Icc a b ×ˢ boxSet D a b) :=
        isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      have hInt : IntegrableOn (fun p : ℝ × (Fin D → ℝ) ↦ f (Fin.cons p.1 p.2))
          (Set.Icc a b ×ˢ boxSet D a b) ((volume : Measure ℝ).prod volume) :=
        ContinuousOn.integrableOn_compact hK (hf.comp (continuous_cons_pair D)).continuousOn
      rw [← h1, hpre]
      simp_rw [piFinSuccAbove_zero_symm_apply]
      rw [Measure.volume_eq_prod ℝ (Fin D → ℝ), setIntegral_prod _ hInt]
      simp only [hin]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      rfl

end

end Aperanton.BoxIterIntegralProductMeasureBridge4D
