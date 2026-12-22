/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D

/-!
# A Wilson symbol over a commutative coefficient ring

Use the actual stencils with two independent wave phases. This
separates the dependence on the box size from the dependence on
the phase values without expanding the spin or curl terms.
-/
namespace Aperanton.TheWilsonStencilBetweenTwoIndependentPhasesOverAnyCoefficientRing4D

open Finset Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D

set_option autoImplicit false
noncomputable section

variable {K : ℕ} {R S : Type*} [CommRing R] [CommRing S]
  {f : R →+* S} {D : Phases R} {D' : Phases S}

def ringShift (D : Phases R) (z : R) : Shift → R
  | .back => D.cj z
  | .here => 1
  | .fwd => z

def ringStencil (D : Phases R) (st : Stencil K R) (z : R) (v : Fin K → R) : Jet2 R :=
  (st.map fun e ↦ e.2.2 * Jet2.C (v e.1 * ringShift D z e.2.1)).sum

def ringSymbol (D : Phases R) (T : List (Term K R)) (z : R) (v : Fin K → R)
    (w : R) (u : Fin K → R) : Jet2 R :=
  (T.map fun t ↦ t.1 * Jet2.map D.cj (ringStencil D t.2.1 z v) * ringStencil D t.2.2 w u).sum

theorem shift_map (h : Phases.Compat f D D') (z : R) (r : Shift) :
    f (ringShift D z r) = ringShift D' (f z) r := by
  cases r <;> simp [ringShift, h.cj]

theorem stencil_map (h : Phases.Compat f D D') (st : Stencil K R) (z : R) (v : Fin K → R) :
    Jet2.map f (ringStencil D st z v) = ringStencil D' (mapStencil f st) (f z) (f ∘ v) := by
  induction st with
  | nil => simp [ringStencil, mapStencil]
  | cons e t ih =>
    simp only [ringStencil, mapStencil, List.map_cons, List.sum_cons, map_add,
      map_mul, Jet2.map_C, shift_map h, Function.comp_apply] at ih ⊢
    rw [ih]

theorem symbol_map (h : Phases.Compat f D D') (T : List (Term K R))
    (z : R) (v : Fin K → R) (w : R) (u : Fin K → R) :
    Jet2.map f (ringSymbol D T z v w u) =
      ringSymbol D' (T.map (mapTerm f)) (f z) (f ∘ v) (f w) (f ∘ u) := by
  induction T with
  | nil => simp [ringSymbol]
  | cons e t ih =>
    simp only [ringSymbol, List.map_cons, List.sum_cons, map_add, map_mul,
      jet_cj_comm h, stencil_map h, mapTerm] at ih ⊢
    rw [ih]

theorem vector_map (h : Phases.Compat f D D') (c s : Bool) (E₂ E₃ E₄ a b : R)
    (z : R) (v : Fin 4 → R) (w : R) (u : Fin 4 → R) :
    Jet2.map f (ringSymbol D (vecTerms D c s E₂ E₃ E₄ a b) z v w u) =
      ringSymbol D' (vecTerms D' c s (f E₂) (f E₃) (f E₄) (f a) (f b))
        (f z) (f ∘ v) (f w) (f ∘ u) := by
  rw [symbol_map h, vecTerms_map h]

theorem ghost_map (h : Phases.Compat f D D') (E₂ E₃ E₄ a : R)
    (z : R) (v : Fin 1 → R) (w : R) (u : Fin 1 → R) :
    Jet2.map f (ringSymbol D (ghTerms D E₂ E₃ E₄ a) z v w u) =
      ringSymbol D' (ghTerms D' (f E₂) (f E₃) (f E₄) (f a))
        (f z) (f ∘ v) (f w) (f ∘ u) := by
  rw [symbol_map h, ghTerms_map h]

theorem physical_symbol (D : Phases ℂ) (T : List (Term K ℂ))
    (q : ℕ) (v : Fin K → ℂ) (p : ℕ) (u : Fin K → ℂ) :
    ringSymbol D T (D.e (2*q+1)) v (D.e (2*p+1)) u = symK D T q v p u := by
  have he (r : ℕ) : ringShift D (D.e (2*r+1)) = ph D r := by
    funext i
    cases i <;> rfl
  simp only [ringSymbol, symK, ringStencil, symJ, he]

end
end Aperanton.TheWilsonStencilBetweenTwoIndependentPhasesOverAnyCoefficientRing4D
