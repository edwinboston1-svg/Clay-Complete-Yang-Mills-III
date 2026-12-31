import Aperanton.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

set_option autoImplicit false

open Finset
open Aperanton.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

namespace Aperanton.Probes.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

/-- **Forged2:** Weakens neighbor orthogonality `∑ p, D_nbr r p j * Y p i = 0` to `0 ≤ ...` in
    `allM0_singleBlock_covering_dualWitness_schur_coercivity`. Must be rejected. -/
theorem forged2_drop_neighbor_orth
    (D₀ Y : Fin 2 → Fin 2 → ℝ) (D_nbr : Fin 1 → Fin 2 → Fin 2 → ℝ)
    (nbr : Fin 2 → Fin 1 → Fin 2) (curl : Fin 2 → Fin 2 → ℝ)
    (c_fib : Fin 2 → Fin 2 → ℝ) (γ_win : ℝ)
    (hcurl : ∀ (b : Fin 2) (p : Fin 2),
      curl b p = ∑ i : Fin 2, D₀ p i * c_fib b i +
        ∑ r : Fin 1, ∑ j : Fin 2, D_nbr r p j * c_fib (nbr b r) j)
    (horth_weak : ∀ (r : Fin 1) (j i : Fin 2), 0 ≤ ∑ p : Fin 2, D_nbr r p j * Y p i)
    (hpsd : ∀ c₀ : Fin 2 → ℝ,
      γ_win * ∑ i : Fin 2, (c₀ i) ^ 2 ≤
        ∑ i : Fin 2, ∑ j : Fin 2, c₀ i * singleBlockDualMatrix D₀ Y i j * c₀ j) :
    γ_win * ∑ b : Fin 2, ∑ i : Fin 2, (c_fib b i) ^ 2 ≤
      ∑ b : Fin 2, ∑ p : Fin 2, (curl b p) ^ 2 :=
  allM0_singleBlock_covering_dualWitness_schur_coercivity
    D₀ Y D_nbr nbr curl c_fib γ_win hcurl horth_weak hpsd

end Aperanton.Probes.WilsonFlowStiffnessAuditAndSingleBlockSchur4D
