/-
  Aperanton/OffDiagBoostTranslate4D.lean -- THE ROTATION OF A TIME TRANSLATION: THE FORM OF A
  GENERATOR WITH A GENERATOR TRANSLATED ALONG A ROTATED TIME AXIS IS THE FORM OF THE TWO GENERATORS
  ROTATED IN OPPOSITE SENSES, THE SECOND SHIFTED IN TIME.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 51.4,
  row C3 (staked 2026-11-17 05:42 EST, before any line of this file).  Seat bb5b99c7, 2026-11-18.

  `S` a family invariant under `O(4)` at every order.  `R_σ = rot01Angle σ`.  For `ρ ≥ 0` and
  `ρ cos σ ≥ 0`: `Q` translated by `R_σ (ρ e₀) = ρ cos σ e₀ + ρ sin σ e₁` is
  `(Q.shift (ρ cos σ)).strans (sinVec (ρ sin σ))`.

  What is proved.
   C3a `rot_neg_translate`: `R_{−σ} (ρ cos σ e₀ + ρ sin σ e₁) = ρ e₀`.
   C3b `o4Adm_translate`: a generator admissible at `A`, translated by a vector that `A` carries
       to a vector of non-negative time, is admissible at `A` (the admissibility inside R7).
   C3  `pairVal_rot_translate`, `kern_rot_translate`: for `P` admissible at `R_σ` and `Q` at
       `R_{−σ}`, the value and the kernel of `P` with the translated `Q` are those of `P` rotated
       by `σ` with `Q` rotated by `−σ` and shifted in time by `ρ`.

  NOT proved here: rows C3′, C4, C6; anything about a lattice.  The four-dimensional continuum
  gap is not proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagBoostCurves4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagBoostCurves

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.ContinuumO4Restoration4D (rot01Orthogonal rot01Angle)

noncomputable section

/-! ## C3a. The rotated time axis -/

/-- The vector of the space whose first coordinate is `a`. -/
def sinVec (a : ℝ) : Fin 3 → ℝ := fun i ↦ if i = 0 then a else 0

lemma tv0 (t : ℝ) : timeVec t 0 = t := by simp [timeVec]

lemma tv1 (t : ℝ) : timeVec t 1 = 0 := by simp [timeVec]

lemma tv2 (t : ℝ) : timeVec t 2 = 0 := by simp [timeVec]

lemma tv3 (t : ℝ) : timeVec t 3 = 0 := by simp [timeVec]

lemma sv0 (y : Fin 3 → ℝ) : spaceVec y 0 = 0 := rfl

lemma sv1 (y : Fin 3 → ℝ) : spaceVec y 1 = y 0 := rfl

lemma sv2 (y : Fin 3 → ℝ) : spaceVec y 2 = y 1 := rfl

lemma sv3 (y : Fin 3 → ℝ) : spaceVec y 3 = y 2 := rfl

lemma sinVec0 (a : ℝ) : sinVec a 0 = a := by simp [sinVec]

lemma sinVec1 (a : ℝ) : sinVec a 1 = 0 := by simp [sinVec]

lemma sinVec2 (a : ℝ) : sinVec a 2 = 0 := by simp [sinVec]

/-- **C3a.** `R_{−σ} (ρ cos σ e₀ + ρ sin σ e₁) = ρ e₀`. -/
lemma rot_neg_translate (ρ σ : ℝ) :
    o4Equiv4 (rot01Angle (-σ))
        (timeVec (ρ * Real.cos σ) + spaceVec (sinVec (ρ * Real.sin σ))) =
      timeVec ρ + spaceVec 0 := by
  have hcs := Real.cos_sq_add_sin_sq σ
  have hrot : rot01Angle (-σ) =
      rot01Orthogonal (Real.cos (-σ)) (Real.sin (-σ)) (Real.cos_sq_add_sin_sq (-σ)) := rfl
  funext μ
  rcases fin4_cases' μ with rfl | rfl | rfl | rfl
  · rw [hrot, rot01_apply_zero]
    simp only [Pi.add_apply, tv0, tv1, sv0, sv1, sinVec0, Real.cos_neg,
      Real.sin_neg]
    linear_combination ρ * hcs
  · rw [hrot, rot01_apply_one]
    simp only [Pi.add_apply, Pi.zero_apply, tv0, tv1, sv0, sv1, sinVec0, Real.cos_neg,
      Real.sin_neg]
    ring
  · rw [hrot, rot01_apply_two]
    simp only [Pi.add_apply, Pi.zero_apply, tv2, sv2, sinVec1]
  · rw [hrot, rot01_apply_three]
    simp only [Pi.add_apply, Pi.zero_apply, tv3, sv3, sinVec2]

/-! ## C3b. The admissibility of a translated generator -/

/-- **C3b.** A generator admissible at `A`, shifted in time by `t ≥ 0` and translated in the space
by `y`, is admissible at `A` when `A` carries the translation to one of non-negative time. -/
lemma o4Adm_translate {P : PChain} {A : Matrix.orthogonalGroup (Fin 4) ℝ}
    (hP : P.O4Adm A) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (y y' : Fin 3 → ℝ)
    (hA : o4Equiv4 A (timeVec t + spaceVec y) = timeVec t' + spaceVec y') :
    ((P.shift t ht).strans y).O4Adm A := by
  have hfun : ∀ k : Fin P.r, o4Fn A (transFn (spaceVec y) (shiftFn t (P.f k))) =
      transFn (spaceVec y') (shiftFn t' (o4Fn A (P.f k))) := by
    intro k
    show o4Fn A (transFn (spaceVec y) (transFn (timeVec t) (P.f k))) =
      transFn (spaceVec y') (transFn (timeVec t') (o4Fn A (P.f k)))
    rw [← transFn_add, o4Fn_transFn, add_comm (spaceVec y) (timeVec t), hA,
      add_comm (timeVec t') (spaceVec y'), transFn_add]
  have e : (fun k : Fin P.r ↦ o4Fn A (transFn (spaceVec y) (shiftFn t (P.f k)))) =
      fun k ↦ transFn (spaceVec y') (shiftFn t' (o4Fn A (P.f k))) := funext hfun
  show ∃ (tLow tHigh : Fin P.r → ℝ) (R : ℝ),
    SlabBounds (fun k ↦ o4Fn A (transFn (spaceVec y) (shiftFn t (P.f k)))) tLow tHigh R
  rw [e]
  exact (((⟨P.r, fun k ↦ o4Fn A (P.f k), hP⟩ : PChain).shift t' ht').strans y').hex

/-! ## C3. The rotation of a time translation -/

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- The reflection of the time carries the rotation of the angle `−σ` to the rotation of the
angle `σ`. -/
lemma timeRefl_rot_neg (σ : ℝ) (v : Spacetime4) :
    timeReflEquiv4 (o4Equiv4 (rot01Angle (-σ)) v) =
      o4Equiv4 (rot01Angle σ) (timeReflEquiv4 v) := by
  have h : TimeRev (rot01Angle (-σ)) := rot01_timeRev _ _ _
  have e : (rot01Angle (-σ))⁻¹ = rot01Angle σ := by
    rw [inv_rot01Angle, neg_neg]
  rw [h v, e]

/-- The reflection of the time carries the rotation of the angle `σ` to the rotation of the
angle `−σ`. -/
lemma timeRefl_rot (σ : ℝ) (v : Spacetime4) :
    timeReflEquiv4 (o4Equiv4 (rot01Angle σ) v) =
      o4Equiv4 (rot01Angle (-σ)) (timeReflEquiv4 v) := by
  have h : TimeRev (rot01Angle σ) := rot01_timeRev _ _ _
  rw [h v, inv_rot01Angle]

/-- **C3, FOR THE VALUES.**  For a family invariant under `O(4)` at every order, `P` admissible
at `R_σ`, `Q` admissible at `R_{−σ}`, `ρ ≥ 0` and `ρ cos σ ≥ 0`: the value of `P` with `Q`
translated by `R_σ (ρ e₀)` is the value of `P` rotated by `σ` with `Q` rotated by `−σ` and shifted
in time by `ρ`, in both orders. -/
theorem pairVal_rot_translate
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {P Q : PChain} {ρ σ : ℝ} (hρc : 0 ≤ ρ * Real.cos σ) (hρ : 0 ≤ ρ)
    (hP : P.O4Adm (rot01Angle σ)) (hQ : Q.O4Adm (rot01Angle (-σ))) :
    pairVal S P ((Q.shift (ρ * Real.cos σ) hρc).strans (sinVec (ρ * Real.sin σ))) =
        pairVal S (P.o4 (rot01Angle σ)) ((Q.o4 (rot01Angle (-σ))).shift ρ hρ) ∧
      pairVal S ((Q.shift (ρ * Real.cos σ) hρc).strans (sinVec (ρ * Real.sin σ))) P =
        pairVal S ((Q.o4 (rot01Angle (-σ))).shift ρ hρ) (P.o4 (rot01Angle σ)) := by
  have hA := rot_neg_translate ρ σ
  have hQ' : ((Q.shift (ρ * Real.cos σ) hρc).strans (sinVec (ρ * Real.sin σ))).O4Adm
      (rot01Angle (-σ)) := o4Adm_translate hQ hρc hρ _ 0 hA
  have hmove : ((Q.shift (ρ * Real.cos σ) hρc).strans (sinVec (ρ * Real.sin σ))).o4
      (rot01Angle (-σ)) = (Q.o4 (rot01Angle (-σ))).shift ρ hρ := by
    rw [PChain.o4_translate hQ hρc hρ _ 0 hA, PChain.strans_zero]
  have h1 := pairVal_o4 ho4 (timeRefl_rot_neg σ) hP hQ'
  have h2 := pairVal_o4 ho4 (timeRefl_rot σ) hQ' hP
  rw [hmove] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- **C3: THE ROTATION OF A TIME TRANSLATION.**  The kernel of `P` with `Q` translated by
`R_σ (ρ e₀)` is the kernel of `P` rotated by `σ` with `Q` rotated by `−σ` and shifted in time by
`ρ`. -/
theorem kern_rot_translate
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {P Q : PChain} {ρ σ : ℝ} (hρc : 0 ≤ ρ * Real.cos σ) (hρ : 0 ≤ ρ)
    (hP : P.O4Adm (rot01Angle σ)) (hQ : Q.O4Adm (rot01Angle (-σ))) :
    kern S P ((Q.shift (ρ * Real.cos σ) hρc).strans (sinVec (ρ * Real.sin σ))) =
      kern S (P.o4 (rot01Angle σ)) ((Q.o4 (rot01Angle (-σ))).shift ρ hρ) := by
  obtain ⟨h1, h2⟩ := pairVal_rot_translate ho4 hρc hρ hP hQ
  unfold kern
  rw [h1, h2]

/-- **Known answer.** At the angle `0` the statement is the time shift itself. -/
theorem kern_rot_translate_zero
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (P Q : PChain) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    kern S P ((Q.shift (ρ * Real.cos 0) (by rw [Real.cos_zero, mul_one]; exact hρ)).strans
        (sinVec (ρ * Real.sin 0))) = kern S P (Q.shift ρ hρ) := by
  have hP : P.O4Adm (rot01Angle 0) := by
    rw [Aperanton.ContinuumO4Restoration4D.rot01Angle_zero]
    exact P.o4Adm_one
  have hQ : Q.O4Adm (rot01Angle (-0)) := by
    rw [neg_zero, Aperanton.ContinuumO4Restoration4D.rot01Angle_zero]
    exact Q.o4Adm_one
  have h := kern_rot_translate ho4 (by rw [Real.cos_zero, mul_one]; exact hρ) hρ hP hQ
  rw [h]
  have e0 : rot01Angle (-0) = 1 := by
    rw [neg_zero, Aperanton.ContinuumO4Restoration4D.rot01Angle_zero]
  rw [e0, Aperanton.ContinuumO4Restoration4D.rot01Angle_zero, PChain.o4_one, PChain.o4_one]

end

end Aperanton.OffDiagBoostCurves

#print axioms Aperanton.OffDiagBoostCurves.rot_neg_translate
#print axioms Aperanton.OffDiagBoostCurves.o4Adm_translate
#print axioms Aperanton.OffDiagBoostCurves.pairVal_rot_translate
#print axioms Aperanton.OffDiagBoostCurves.kern_rot_translate
#print axioms Aperanton.OffDiagBoostCurves.kern_rot_translate_zero
