/-
  GeneratorForged123.lean -- forgery G123, beside the known answer K49 (GeneratorRealPartProbe.lean).

  The statement of K49 is about a DIAGONAL matrix element `⟪ψ, U(t e) ψ⟫`: its derivative at `0` has
  no real part.  An off-diagonal element `⟪φ, U(t e) ψ⟫` has no such law (take `φ = i ψ`).  Here the
  statement, taken as the hypothesis `T` in the exact form of `re_deriv_diag_eq_zero'`, is applied to
  the derivative of an OFF-diagonal element.

  Expected: refused; LEAN_RC=1, one error, an application type mismatch at the argument `h`.
-/
import Aperanton.ClayMillenniumSpec4D

open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {L : IsCompactConnectedSimpleLieGroup G}

example (Q : GroundedYangMills4DCore G L)
    (T : ∀ (ψ : Q.H) (e : Spacetime4) {p : ℂ},
      HasDerivAt (fun t : ℝ ↦ ⟪ψ, Q.U_poincare ⟨t • e, 1⟩ ψ⟫_ℂ) p 0 → p.re = 0)
    (φ ψ : Q.H) (e : Spacetime4) {p : ℂ}
    (h : HasDerivAt (fun t : ℝ ↦ ⟪φ, Q.U_poincare ⟨t • e, 1⟩ ψ⟫_ℂ) p 0) : p.re = 0 :=
  T ψ e h
