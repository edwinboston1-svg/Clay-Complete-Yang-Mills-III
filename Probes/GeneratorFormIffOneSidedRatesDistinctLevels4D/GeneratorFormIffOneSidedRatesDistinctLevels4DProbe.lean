import Aperanton.GeneratorFormIffOneSidedRatesDistinctLevels4D

/-! Known answers of `GeneratorFormIffOneSidedRatesDistinctLevels4D`: with one level the
certificate holds for every `W`, `lam`, `c` (nothing is asked); with two distinct levels and
`W = 0`, `c = 1` it holds as soon as `0 ≤ log (lam 0 / lam 1)`; GF2 read backwards gives the rate
of PC7 from a certificate. -/

set_option autoImplicit false

open Aperanton.PairLawChainFormAndOneStepSlope4D
open Aperanton.GeneratorFormIffOneSidedRatesDistinctLevels4D

/-- One level: nothing is asked. -/
example (W : Matrix (Fin 1) (Fin 1) ℝ) (lam : Fin 1 → ℝ) (c : ℝ) : GeneratorFormAt W lam 0 c :=
  generatorFormAt_of_oneSided W lam 0 (Function.injective_of_subsingleton lam)
    (fun k hk ↦ absurd (Subsingleton.elim k 0) (Finset.ne_of_mem_erase hk))

/-- Two distinct levels, `W = 0`, `c = 1`. -/
example (lam : Fin 2 → ℝ) (hinj : Function.Injective lam)
    (h : 0 ≤ Real.log (lam 0 / lam 1)) :
    GeneratorFormAt (0 : Matrix (Fin 2) (Fin 2) ℝ) lam 0 1 := by
  refine generatorFormAt_of_oneSided 0 lam 0 hinj fun k hk ↦ ?_
  have hk1 : k = 1 := by
    fin_cases k
    · simp at hk
    · rfl
  subst hk1
  simpa using h

/-- GF2 read backwards: a certificate gives the rate of PC7. -/
example {I : Type*} [Fintype I] [DecidableEq I] (W : Matrix I I ℝ) (lam : I → ℝ) (k₀ : I)
    (c : ℝ) (hinj : Function.Injective lam) (hgf : GeneratorFormAt W lam k₀ c) (k : I)
    (hk : k ≠ k₀) :
    W k k / lam k - W k₀ k₀ / lam k₀ ≤ c * Real.log (lam k₀ / lam k) :=
  (generatorFormAt_iff_oneSided W lam k₀ hinj).mp hgf k
    (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
