/- G115: row D1 with the derivative of the function of the conjugate slot taken at `y₀` and not at
   `conj y₀`.  It must fail to elaborate by a type mismatch at the forged argument `hF`. -/
import Aperanton.ConjugateSlotPolar

open scoped ComplexConjugate
open Aperanton.PolarPoint

theorem g115 {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (F b : ℂ → K)
    (F' b' : K) (y₀ : ℂ) (hF : HasDerivAt F F' y₀) (hb : HasDerivAt b b' y₀) :
    HasDerivAt (fun y : ℂ ↦ inner ℂ (F (conj y)) (b y))
      (inner ℂ F' (b y₀) + inner ℂ (F (conj y₀)) b') y₀ :=
  hasDerivAt_inner_conj hF hb
