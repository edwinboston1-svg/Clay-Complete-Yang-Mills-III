/-
  BoostVacuumProbe.lean -- known answers K46 for rows C5 and C3 of the Clay spec page's section 51.4
  (modules OffDiagBoostVacuum4D, OffDiagBoostTranslate4D), and the axioms of their statements.

    (a) the vector of the empty generator is the vacuum of the datum, and the group keeps it.
    (b) the vacuum moved by a rotation is the vacuum; the curve of the vacuum is constant.
    (c) C3 at the angle 0 is the time shift.
    (d) the quarter turn carries a translation along the first axis of the space to a time
        translation.
    (e) sighted negative: at the half turn the rotated time axis has a negative time, and the
        hypothesis of C3 fails for every `ρ > 0`.
  Expected: every `#print axioms` line within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.OffDiagBoostVacuum4D
import Aperanton.OffDiagBoostTranslate4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.SymmetricJet Aperanton.OffDiagBoostCurves
open Aperanton.ContinuumO4Restoration4D (rot01Angle rot01Orthogonal)

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **K46 (a).** -/
theorem k46_a (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) (χ : ℝ) :
    chainVec hS vac = osVacuumC (osDataOfOffDiag hS) ∧
      jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) χ
        (osVacuumC (osDataOfOffDiag hS)) = osVacuumC (osDataOfOffDiag hS) :=
  ⟨rfl, boost_fixes_vacuum hS ho4 χ⟩

/-- **K46 (b).** -/
theorem k46_b (hS : OffDiagOSHyp S) (A : Matrix.orthogonalGroup (Fin 4) ℝ) (x : RotGen)
    (hx : x.P = vac) (σ τ : ℝ) :
    vac.o4 A = vac ∧ curveV hS x σ = curveV hS x τ :=
  ⟨vac_o4 A, by rw [curveV_vac hS x hx, curveV_vac hS x hx]⟩

/-- **K46 (c).** -/
theorem k46_c
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (P Q : PChain) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    kern S P ((Q.shift (ρ * Real.cos 0) (by rw [Real.cos_zero, mul_one]; exact hρ)).strans
        (sinVec (ρ * Real.sin 0))) = kern S P (Q.shift ρ hρ) :=
  kern_rot_translate_zero ho4 P Q hρ

/-- **K46 (d).** -/
theorem k46_d (ρ : ℝ) :
    o4Equiv4 (rot01Angle (-(Real.pi / 2))) (timeVec 0 + spaceVec (sinVec ρ)) =
      timeVec ρ + spaceVec 0 := by
  have h := rot_neg_translate ρ (Real.pi / 2)
  rwa [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one] at h

/-- **K46 (e), sighted negative.** -/
theorem k46_e {ρ : ℝ} (hρ : 0 < ρ) : ¬ (0 ≤ ρ * Real.cos Real.pi) := by
  rw [Real.cos_pi]
  intro h
  linarith

#print axioms Aperanton.OffDiagBoostCurves.vac_o4
#print axioms Aperanton.OffDiagBoostCurves.mol_vac
#print axioms Aperanton.OffDiagBoostCurves.molJet_vac_succ
#print axioms Aperanton.OffDiagBoostCurves.boost_fixes_vacuum
#print axioms Aperanton.OffDiagBoostCurves.rot_neg_translate
#print axioms Aperanton.OffDiagBoostCurves.o4Adm_translate
#print axioms Aperanton.OffDiagBoostCurves.pairVal_rot_translate
#print axioms Aperanton.OffDiagBoostCurves.kern_rot_translate
#print axioms k46_a
#print axioms k46_b
#print axioms k46_c
#print axioms k46_d
#print axioms k46_e
