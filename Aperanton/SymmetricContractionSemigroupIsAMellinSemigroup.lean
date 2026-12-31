/-
  Aperanton.SymmetricContractionSemigroupIsAMellinSemigroup
  A symmetric contraction semigroup on a complex Hilbert space is symmetric and is a contraction
  semigroup, continuous on each vector, in the sense of the Mellin kernel.
-/
import Aperanton.OffDiagTimeGapLimit4D

set_option linter.style.header false

/-!
# A symmetric contraction semigroup is a Mellin semigroup

The Mellin modules take two predicates on a family `T : ℝ → K →L[ℂ] K`,
`Aperanton.MellinGap.IsSymm T` and `Aperanton.MellinGap.IsContrSemi T`. The library discharges both
at the semigroup of an OS datum (`OffDiagTimeGap.isSymm_os`, `OffDiagTimeGap.isContrSemi_os`), by
two proofs that read nothing of the datum beyond `IsSymContrSemigroup`. Here the two discharges are
stated for every symmetric contraction semigroup, with the predicates under their full names.

* `isSymm_of_isSymContrSemigroup`: `IsSymContrSemigroup T → Aperanton.MellinGap.IsSymm T`.
* `continuousOn_of_isSymContrSemigroup`: a symmetric contraction semigroup is continuous on each
  vector for `t > 0` (it is the family of the holomorphic powers of `T 1`; no continuity in `t`
  is assumed).
* `isContrSemi_of_isSymContrSemigroup`:
  `IsSymContrSemigroup T → Aperanton.MellinGap.IsContrSemi T`.
* `isSymm_hpow`, `isContrSemi_hpow`: the holomorphic powers of a positive contraction.
* `isSymm_osSemigroupC`, `isContrSemi_osSemigroupC`: the semigroup of an OS datum.
-/

namespace Aperanton.SymmetricContractionSemigroupIsAMellinSemigroup

open Aperanton Aperanton.OSRealTime

noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **A symmetric contraction semigroup is symmetric in the sense of the Mellin kernel.** -/
theorem isSymm_of_isSymContrSemigroup {T : ℝ → K →L[ℂ] K}
    (hT : Aperanton.OSRealTime.IsSymContrSemigroup T) : Aperanton.MellinGap.IsSymm T := by
  intro t ht u v
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hT.sa ht) u v

/-- A symmetric contraction semigroup is continuous on each vector, for `t > 0`. -/
theorem continuousOn_of_isSymContrSemigroup {T : ℝ → K →L[ℂ] K}
    (hT : Aperanton.OSRealTime.IsSymContrSemigroup T) (v : K) :
    ContinuousOn (fun t : ℝ ↦ T t v) (Set.Ioi 0) := by
  have hA := hT.gen_nonneg
  have hA1 := hT.gen_norm_le
  intro t ht
  have ht0 : 0 < t := ht
  have h1 : ContinuousAt (hpow (T 1)) ((t : ℝ) : ℂ) :=
    continuousAt_hpow hA hA1 (by rw [Complex.ofReal_re]; exact ht0)
  have h2 : ContinuousAt (fun s : ℝ ↦ hpow (T 1) ((s : ℝ) : ℂ)) t :=
    ContinuousAt.comp (g := hpow (T 1)) (f := fun s : ℝ ↦ ((s : ℝ) : ℂ)) h1
      Complex.continuous_ofReal.continuousAt
  have hc : ContinuousAt (fun s : ℝ ↦ hpow (T 1) ((s : ℝ) : ℂ) v) t :=
    h2.clm_apply continuousAt_const
  refine hc.continuousWithinAt.congr (fun s hs ↦ ?_) ?_
  · exact congrArg (fun A : K →L[ℂ] K ↦ A v) (hT.eq_hpow hs)
  · exact congrArg (fun A : K →L[ℂ] K ↦ A v) (hT.eq_hpow ht0)

/-- **A symmetric contraction semigroup is a contraction semigroup in the sense of the Mellin
kernel**, continuous on each vector. -/
theorem isContrSemi_of_isSymContrSemigroup {T : ℝ → K →L[ℂ] K}
    (hT : Aperanton.OSRealTime.IsSymContrSemigroup T) : Aperanton.MellinGap.IsContrSemi T where
  add := fun {s t} hs ht ↦ hT.add hs ht
  norm_le := fun {t} ht v ↦ by
    calc ‖T t v‖ ≤ ‖T t‖ * ‖v‖ := (T t).le_opNorm v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hT.norm_le ht) (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  cont := continuousOn_of_isSymContrSemigroup hT

/-- The holomorphic powers of a positive contraction are symmetric. -/
theorem isSymm_hpow {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) :
    Aperanton.MellinGap.IsSymm (fun t : ℝ ↦ hpow A (t : ℂ)) :=
  isSymm_of_isSymContrSemigroup (isSymContrSemigroup_hpow hA hA1)

/-- The holomorphic powers of a positive contraction are a contraction semigroup, continuous on
each vector. -/
theorem isContrSemi_hpow {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) :
    Aperanton.MellinGap.IsContrSemi (fun t : ℝ ↦ hpow A (t : ℂ)) :=
  isContrSemi_of_isSymContrSemigroup (isSymContrSemigroup_hpow hA hA1)

section Datum

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The complexified semigroup of an OS datum is symmetric, by the general lemma. -/
theorem isSymm_osSemigroupC (D : OSData E) : Aperanton.MellinGap.IsSymm (osSemigroupC D) :=
  isSymm_of_isSymContrSemigroup (isSymContrSemigroup_os D)

/-- The complexified semigroup of an OS datum is a contraction semigroup, continuous on each
vector, by the general lemma. -/
theorem isContrSemi_osSemigroupC (D : OSData E) :
    Aperanton.MellinGap.IsContrSemi (osSemigroupC D) :=
  isContrSemi_of_isSymContrSemigroup (isSymContrSemigroup_os D)

end Datum

end

end Aperanton.SymmetricContractionSemigroupIsAMellinSemigroup
