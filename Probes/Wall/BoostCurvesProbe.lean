/-
  BoostCurvesProbe.lean -- known answers K45 for rows C1 and C2 of the Clay spec page's section 51.4
  (modules OffDiagBoostCurves4D, MollifiedStrip), and the axioms of their statements.

    (a) the angle moves across the Gram of two curves.
    (b) every generator has a curve, and the curve at the angle 0 is the vector of the generator.
    (c) the group of the datum's curves is the identity at the time 0 and keeps the norm.
    (d) the function of the strip at `iχ` is the group at `χ` on the mollified vector at 0.
    (e) sighted negative: the radius of the bump on the time axis is below a quarter turn.
  Expected: every `#print axioms` line within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.OffDiagBoostCurves4D
import Aperanton.MollifiedStrip

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.SymmetricJet Aperanton.OffDiagBoostCurves
open Aperanton.ContinuumO4Restoration4D (rot01Angle rot01Orthogonal)

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **K45 (a).** -/
theorem k45_a (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x y : RotGen) {θ : ℝ} (hx : |θ| ≤ x.δ) (hy : |θ| ≤ y.δ) :
    inner ℂ (curveV hS x θ) (curveV hS y 0) = inner ℂ (curveV hS x 0) (curveV hS y θ) :=
  inner_curveV_sum hS ho4 x y hx (by rw [abs_zero]; exact x.hδ.le)
    (by rw [abs_zero]; exact y.hδ.le) hy (by ring)

/-- **K45 (b).** -/
theorem k45_b (hS : OffDiagOSHyp S) (P : PChain) :
    ∃ x : RotGen, curveV hS x 0 = chainVec hS P := by
  obtain ⟨x, rfl⟩ := exists_rotGen P
  exact ⟨x, curveV_zero hS x⟩

/-- **K45 (c).** -/
theorem k45_c (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) :
    jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) 0 = 1 ∧
      ∀ (t : ℝ) (u : OSHilbertC (osDataOfOffDiag hS)),
        ‖jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) t u‖ = ‖u‖ :=
  ⟨jetGroup_zero _, fun t u ↦ jetGroup_norm _ t u⟩

/-- **K45 (d).** -/
theorem k45_d (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : RotGen) (k : ℝ → ℝ) (χ : ℝ) :
    stripF (datum_sumCurves hS ho4) x k (Complex.I * (χ : ℂ)) =
      jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) χ
        (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0) := by
  have h := stripF_add_I (datum_sumCurves hS ho4) x k 0 χ
  rw [zero_add] at h
  have h0 := stripF_ofReal (datum_sumCurves hS ho4) x k 0
  rw [Complex.ofReal_zero] at h0
  rw [h, h0]

/-- **K45 (e), sighted negative.** A generator whose rotations are admissible up to a quarter turn
is not the bump on the time axis: a radius is a datum of the generator, below `π/2` there. -/
theorem k45_e {ε t : ℝ} (hε : 0 < ε) (ht : ε < t) (x : RotGen)
    (hx : x.P = bumpGen ε (ctr t 0)) : x.δ < Real.pi / 2 := by
  by_contra hcon
  have hpos : (0 : ℝ) < Real.pi / 2 := by positivity
  have hle : |Real.pi / 2| ≤ x.δ := by
    rw [abs_of_pos hpos]
    exact not_lt.mp hcon
  have h := x.adm hle
  rw [hx] at h
  have e : rot01Angle (Real.pi / 2) = rot01Orthogonal 0 1 (by norm_num) := by
    simp only [rot01Angle, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [e] at h
  exact bump_not_o4Adm_quarter hε ht h

#print axioms Aperanton.OffDiagBoostCurves.exists_uniform_class
#print axioms Aperanton.OffDiagBoostCurves.inner_curveV_sum
#print axioms Aperanton.OffDiagBoostCurves.continuousOn_curveV
#print axioms Aperanton.OffDiagBoostCurves.datum_sumCurves
#print axioms Aperanton.SymmetricJet.IsKer.shift
#print axioms Aperanton.SymmetricJet.stripF_add_I
#print axioms Aperanton.SymmetricJet.stripF_eq_series
#print axioms Aperanton.SymmetricJet.differentiableOn_stripF
#print axioms Aperanton.SymmetricJet.exists_strip
#print axioms k45_a
#print axioms k45_b
#print axioms k45_c
#print axioms k45_d
#print axioms k45_e
