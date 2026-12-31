/-
  GeneratorRealPartProbe.lean -- known answer K49, for the third clause of the module
  ClayCompleteJaffeWittenTarget4D (its field `hPoincare_momentum_gen`, commit c12af49cc9) and for the
  hardening of that clause staked on the Clay spec page by the pillar desk (d8e3d85fbe), as seat
  iii-6f read it on the page's section 63 (906962bb2a).  Written by seat bb5b99c7 at the request of
  seat iii-6f, 2026-11-18.

  For EVERY term `Q` of the core `GroundedYangMills4DCore G L`, every vector `ψ` of its space and
  every direction `e`, from the three fields `hU_one`, `hU_mul`, `hU_unitary` alone:
    (a) `tr_mul`, `U_tr_comp`, `U_tr_zero`: the translations compose, `U(a) U(b) = U(a + b)`, and
        `U(0)` is the identity;
    (b) `inner_transl_neg`: `⟪ψ, U(-t e) ψ⟫ = conj ⟪ψ, U(t e) ψ⟫`;
    (c) `re_deriv_diag_eq_zero`: if `t ↦ ⟪ψ, U(t e) ψ⟫` has the derivative `p` at `0`, then
        `p.re = 0`;
    (d) `deriv_diag_eq_zero_of_real`: if moreover `p.im = 0`, then `p = 0`.
  The field `hPoincare_momentum_gen` equates that derivative, at `φ = ψ`, with the limit of the
  matrix elements of the stress tensor.  By (d), a clause that also makes that limit REAL forces the
  derivative to be `0` for every `ψ` in the range of `wightmanState`: with the core's convention
  `U(a) = e^{i a·P}` the derivative is `i ⟪ψ, P ψ⟫`, so the expectation of the generator would vanish
  on every such vector.  The repair named on the page: the derivative is `Complex.I` times the limit.

  The statements are for a translation written `⟨t • e, 1⟩`, the form the field uses
  (`re_deriv_diag_eq_zero'`).
  Expected: accepted; every `#print axioms` line within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.ClayMillenniumSpec4D

open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D

namespace Aperanton.Probes.GeneratorRealPart

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {L : IsCompactConnectedSimpleLieGroup G}

/-- A translation, as an element of the group. -/
def tr (a : Spacetime4) : PoincareProper4D := ⟨a, 1⟩

lemma tr_mul (a b : Spacetime4) : tr a * tr b = tr (a + b) := by
  refine PoincareProper4D.ext ?_ (one_mul _)
  show a + Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) b = a + b
  rw [Matrix.one_mulVec]

lemma tr_zero : tr 0 = 1 := rfl

lemma U_tr_comp (Q : GroundedYangMills4DCore G L) (a b : Spacetime4) (ψ : Q.H) :
    Q.U_poincare (tr a) (Q.U_poincare (tr b) ψ) = Q.U_poincare (tr (a + b)) ψ := by
  have h := Q.hU_mul (tr a) (tr b)
  rw [tr_mul] at h
  exact (DFunLike.congr_fun h ψ).symm

lemma U_tr_zero (Q : GroundedYangMills4DCore G L) (ψ : Q.H) :
    Q.U_poincare (tr 0) ψ = ψ :=
  DFunLike.congr_fun Q.hU_one ψ

/-- (b) The diagonal matrix element at `-t` is the conjugate of the one at `t`. -/
theorem inner_transl_neg (Q : GroundedYangMills4DCore G L) (ψ : Q.H) (e : Spacetime4) (t : ℝ) :
    ⟪ψ, Q.U_poincare (tr ((-t) • e)) ψ⟫_ℂ = conj ⟪ψ, Q.U_poincare (tr (t • e)) ψ⟫_ℂ := by
  have h1 := Q.hU_unitary (tr (t • e)) ψ (Q.U_poincare (tr ((-t) • e)) ψ)
  have h0 : t • e + (-t) • e = 0 := by rw [← add_smul, add_neg_cancel, zero_smul]
  rw [U_tr_comp, h0, U_tr_zero] at h1
  rw [← h1, inner_conj_symm]

/-- (c) **THE DERIVATIVE OF A DIAGONAL MATRIX ELEMENT OF THE TRANSLATIONS HAS NO REAL PART.** -/
theorem re_deriv_diag_eq_zero (Q : GroundedYangMills4DCore G L) (ψ : Q.H) (e : Spacetime4)
    {p : ℂ}
    (h : HasDerivAt (fun t : ℝ ↦ ⟪ψ, Q.U_poincare (tr (t • e)) ψ⟫_ℂ) p 0) : p.re = 0 := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) (1 : ℝ) (0 : ℝ) := hasDerivAt_id' (0 : ℝ)
  have hn : HasDerivAt (fun t : ℝ ↦ -t) (-1 : ℝ) (0 : ℝ) := hid.neg
  have h' : HasDerivAt (fun t : ℝ ↦ ⟪ψ, Q.U_poincare (tr (t • e)) ψ⟫_ℂ) p (-(0 : ℝ)) := by
    rw [neg_zero]
    exact h
  have hneg : HasDerivAt (fun t : ℝ ↦ ⟪ψ, Q.U_poincare (tr ((-t) • e)) ψ⟫_ℂ)
      ((-1 : ℝ) • p) 0 := h'.scomp (0 : ℝ) hn
  have hfun : (fun t : ℝ ↦ ⟪ψ, Q.U_poincare (tr ((-t) • e)) ψ⟫_ℂ) =
      fun t : ℝ ↦ star ⟪ψ, Q.U_poincare (tr (t • e)) ψ⟫_ℂ := by
    funext t
    rw [inner_transl_neg Q ψ e t, starRingEnd_apply]
  rw [hfun] at hneg
  have huniq : (-1 : ℝ) • p = star p := hneg.unique h.star
  have hre := congrArg Complex.re huniq
  have hs : (star p).re = p.re := Complex.conj_re p
  rw [hs, Complex.real_smul, Complex.re_ofReal_mul] at hre
  linarith

/-- (c) in the form of the field: the translation written `⟨t • e, 1⟩`. -/
theorem re_deriv_diag_eq_zero' (Q : GroundedYangMills4DCore G L) (ψ : Q.H) (e : Spacetime4)
    {p : ℂ}
    (h : HasDerivAt (fun t : ℝ ↦ ⟪ψ, Q.U_poincare ⟨t • e, 1⟩ ψ⟫_ℂ) p 0) : p.re = 0 :=
  re_deriv_diag_eq_zero Q ψ e h

/-- (d) **A REAL DERIVATIVE IS ZERO.** -/
theorem deriv_diag_eq_zero_of_real (Q : GroundedYangMills4DCore G L) (ψ : Q.H) (e : Spacetime4)
    {p : ℂ}
    (h : HasDerivAt (fun t : ℝ ↦ ⟪ψ, Q.U_poincare ⟨t • e, 1⟩ ψ⟫_ℂ) p 0) (hp : p.im = 0) :
    p = 0 := by
  apply Complex.ext
  · rw [Complex.zero_re]
    exact re_deriv_diag_eq_zero' Q ψ e h
  · rw [Complex.zero_im]
    exact hp

end Aperanton.Probes.GeneratorRealPart

#print axioms Aperanton.Probes.GeneratorRealPart.inner_transl_neg
#print axioms Aperanton.Probes.GeneratorRealPart.re_deriv_diag_eq_zero
#print axioms Aperanton.Probes.GeneratorRealPart.re_deriv_diag_eq_zero'
#print axioms Aperanton.Probes.GeneratorRealPart.deriv_diag_eq_zero_of_real
