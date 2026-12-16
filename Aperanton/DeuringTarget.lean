/-
  Aperanton/DeuringTarget.lean -- WHAT SIDE L STILL ASKS, AS ONE PROPOSITION: THE MAP FROM THE REDUCED
  FORMS OF DISCRIMINANT `t² − 4p` TO THE PAIRS OVER `𝔽_p` OF TRACE `t`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 45 (staked alone at `f2d0e97fe3`), item TG.

  What is here.
   TG  `DeuringLiftAt p t` (A DEFINITION; NOT PROVED FOR ANY `t`): there is a map `Φ` from the
       reduced forms of discriminant `t² − 4p` to `ZMod p × ZMod p` with (1) every `Φ q` a
       nonsingular pair of trace `t`, (2) for `q₁ ≠ q₂` the pair `Φ q₂` outside the orbit of
       `Φ q₁`, (3) the stabilizer of `Φ q` no larger than the automorphism order of `q`.
       `lawAt_of_deuringLift`: if it holds at every `t` with `t² < 4p`, `p ≥ 5` a prime, then
       `DeuringCount p t` at those `t`, and `LawAt p`.  This is
       `DeuringGroupoidMass.lawAt_of_reducedForms_functor` of desk `agy-r2`, with its hypothesis
       named.

  NOT proved here: `DeuringLiftAt p t` for any `p`, `t`; the law of `Δ` at every prime.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.DeuringGroupoidMass

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.DeuringTarget

open Aperanton.DeltaLaw Aperanton.DeuringGroupoidMass

/-- **TG, the target of side L at one trace** (a definition; not proved): a map from the reduced
forms of discriminant `t² − 4p` to the pairs over `𝔽_p` of trace `t` that separates the orbits and
bounds the stabilizers. -/
def DeuringLiftAt (p : ℕ) [Fact p.Prime] (t : ℤ) : Prop :=
  ∃ Φ : (Σ _a : ℤ, ℤ) → ZMod p × ZMod p,
    (∀ q ∈ reducedForms (Int.toNat (4 * (p : ℤ) - t ^ 2)), Φ q ∈ tracePairsFinset p t) ∧
    (∀ q₁ ∈ reducedForms (Int.toNat (4 * (p : ℤ) - t ^ 2)),
      ∀ q₂ ∈ reducedForms (Int.toNat (4 * (p : ℤ) - t ^ 2)),
        q₁ ≠ q₂ → Φ q₂ ∉ orbitFinset (Φ q₁)) ∧
    (∀ q ∈ reducedForms (Int.toNat (4 * (p : ℤ) - t ^ 2)),
      (stabFinset (Φ q)).card ≤ autOrderForm (Int.toNat (4 * (p : ℤ) - t ^ 2)) q)

/-- If the target holds at every trace of the Hasse range, Deuring's count holds at each of them
and the law of `Δ` holds at `p`. -/
theorem lawAt_of_deuringLift (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (h : ∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) → DeuringLiftAt p t) :
    (∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) → DeuringCount p t) ∧ LawAt p :=
  lawAt_of_reducedForms_functor p hp5 fun t ht ↦ h t ht

end Aperanton.DeuringTarget
