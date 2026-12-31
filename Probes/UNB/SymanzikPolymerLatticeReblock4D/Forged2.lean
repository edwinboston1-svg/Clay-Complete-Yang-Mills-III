/-
  Forged2.lean -- Bent factor check: claims `(1 / 8)` instead of `(1 / 4)` in
  `dyadic_subdiv_grad_contraction_eq_quarter` (must fail with `LEAN_RC=1`).
-/
import Aperanton.SymanzikPolymerLatticeReblock4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SymanzikPolymerLatticeReblock4D

theorem forged2_wrong_eighth_factor {d : ℕ}
    (F_c : Site4D (cube4 4) → Fin 4 → Fin 4 → Matrix (Fin d) (Fin d) ℂ) :
    (∑ y : Site4D (cube4 8), ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm (subdivCellGrad4D (Nc := cube4 4) (Nf := cube4 8)
          (fun _ ↦ rfl) F_c y μν.1.1 μν.1.2) ^ 2) =
      (1 / 8 : ℝ) * ∑ x : Site4D (cube4 4), ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm (F_c (shiftSite4D x μν.1.1) μν.1.1 μν.1.2 - F_c x μν.1.1 μν.1.2) ^ 2 :=
  dyadic_subdiv_grad_contraction_eq_quarter (Nc := cube4 4) (Nf := cube4 8) (fun _ ↦ rfl) F_c
