/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AConjugationStableRingOfWilsonPhaseFunctionsWithQuadraticError4D
import Aperanton.TheWilsonStencilBetweenTwoIndependentPhasesOverAnyCoefficientRing4D

/-!
# A common phase domain for all side lengths

The arguments are the row and column phases, three transverse
phases and one background frequency. Evaluate the vector stencil
in the phase ring. The same functions give every physical entry.
-/
namespace Aperanton.FirstAndSecondWilsonVerticesAsPhaseFunctionsOfSixVariables4D

open Finset Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.QuadraticDoublingRemainderForWilsonPhaseProducts4D
open Aperanton.AConjugationStableRingOfWilsonPhaseFunctionsWithQuadraticError4D
open Aperanton.TheWilsonStencilBetweenTwoIndependentPhasesOverAnyCoefficientRing4D

set_option autoImplicit false
noncomputable section

abbrev Point := Fin 6 → ℂ
abbrev Coefficient := Entry (Fin 6)

def polarization {K : ℕ} (μ : Fin K) : Fin K → Coefficient :=
  fun i ↦ scalar (unitPol μ i)

theorem eval_polarization {K : ℕ} (μ : Fin K) (x : Point) :
    atPoint x ∘ polarization μ = unitPol μ := rfl

def vertex (c s : Bool) (μ ν : Fin 4) (a b : ℂ) : Jet2 Coefficient :=
  let D := liftedPhases (Fin 6) 1
  ringSymbol D (vecTerms D c s (coordinate 2) (coordinate 3) (coordinate 4)
      (scalar a) (scalar b))
    (coordinate 0) (polarization μ) (coordinate 1) (polarization ν)

def value (c s : Bool) (μ ν : Fin 4) (a b : ℂ) (x : Point) : Jet2 ℂ :=
  let D := complexPhases 1
  ringSymbol D (vecTerms D c s (x 2) (x 3) (x 4) a b)
    (x 0) (unitPol μ) (x 1) (unitPol ν)

theorem eval_vertex (c s : Bool) (μ ν : Fin 4) (a b : ℂ) (x : Point) :
    Jet2.map (atPoint x) (vertex c s μ ν a b) = value c s μ ν a b x := by
  simp only [vertex]
  rw [vector_map (eval_compat x 1)]
  rfl

def momentumPoint (N n₂ n₃ n₄ q p : ℕ) (w : ℂ) : Point :=
  let E := fun k ↦ (complexPhases N).e (2 * k + 1)
  ![E q, E p, E n₂, E n₃, E n₄, w]

theorem value_symbol (c s : Bool) (μ ν : Fin 4) (a b : ℂ)
    (N n₂ n₃ n₄ q p : ℕ) (w : ℂ) :
    value c s μ ν a b (momentumPoint N n₂ n₃ n₄ q p w) =
      symK (complexPhases N)
        (vecTerms (complexPhases N) c s ((complexPhases N).e (2 * n₂ + 1))
          ((complexPhases N).e (2 * n₃ + 1)) ((complexPhases N).e (2 * n₄ + 1)) a b)
        q (unitPol μ) p (unitPol ν) := by
  rw [← physical_symbol]
  rfl

def firstVertex (c s : Bool) (μ ν : Fin 4) : Coefficient :=
  (vertex c s μ ν 1 0).c1 + coordinate 5 * (vertex c s μ ν 0 1).c1

def mixedVertex (c s : Bool) (μ ν : Fin 4) : Coefficient :=
  (vertex c s μ ν 1 1).c2 - (vertex c s μ ν 1 0).c2 - (vertex c s μ ν 0 1).c2

def secondVertex (c s : Bool) (μ ν : Fin 4) (middle : Bool) : Coefficient :=
  let a := (vertex c s μ ν 1 0).c2
  let b := (vertex c s μ ν 0 1).c2
  let d := mixedVertex c s μ ν
  let w : Coefficient := coordinate 5
  if middle then a + a + b + b + (w + pointConj _ w) * d else a + w ^ 2 * b + w * d

theorem eval_first (c s : Bool) (μ ν : Fin 4) (x : Point) :
    atPoint x (firstVertex c s μ ν) =
      (value c s μ ν 1 0 x).c1 + x 5 * (value c s μ ν 0 1 x).c1 := by
  rw [firstVertex, map_add, map_mul, ← eval_vertex, ← eval_vertex]
  rfl

theorem eval_second (c s : Bool) (μ ν : Fin 4) (middle : Bool) (x : Point) :
    atPoint x (secondVertex c s μ ν middle) =
      let a := (value c s μ ν 1 0 x).c2
      let b := (value c s μ ν 0 1 x).c2
      let d := (value c s μ ν 1 1 x).c2 - a - b
      if middle then a + a + b + b + (x 5 + star (x 5)) * d
      else a + (x 5) ^ 2 * b + x 5 * d := by
  cases middle <;> simp only [secondVertex, mixedVertex, Bool.false_eq_true, ↓reduceIte,
    map_add, map_sub, map_mul, map_pow, ← eval_vertex, Jet2.map_c2] <;> rfl

end
end Aperanton.FirstAndSecondWilsonVerticesAsPhaseFunctionsOfSixVariables4D
