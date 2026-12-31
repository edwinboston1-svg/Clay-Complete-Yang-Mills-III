import Aperanton.FourierFreeBalabanFibreGapAndCert4D

set_option autoImplicit false

open Finset
open Aperanton.FourierFreeBalabanFibreGapAndCert4D

namespace Aperanton.Probes.FourierFreeBalabanFibreGapAndCert4D

/-- **Forged2:** Omits exterior orthogonality `D_ext^T Y = 0` in
    `openPatch_dual_witness_schur_lower_bound`. Must be rejected. -/
theorem forged2_missing_orth
    (D₀ Y D_ext : Fin 2 → Fin 2 → ℝ) (γ_win : ℝ)
    (hbad : 0 ≤ γ_win)
    (hpsd : ∀ c₀ : Fin 2 → ℝ,
      γ_win * ∑ i : Fin 2, (c₀ i) ^ 2 ≤
        ∑ i : Fin 2, ∑ j : Fin 2, c₀ i * schurDualMatrix D₀ Y i j * c₀ j)
    (c₀ c_ext : Fin 2 → ℝ) :
    γ_win * ∑ i : Fin 2, (c₀ i) ^ 2 ≤
      ∑ p : Fin 2, (∑ i : Fin 2, D₀ p i * c₀ i + ∑ e : Fin 2, D_ext p e * c_ext e) ^ 2 :=
  openPatch_dual_witness_schur_lower_bound D₀ Y D_ext γ_win hbad hpsd c₀ c_ext

end Aperanton.Probes.FourierFreeBalabanFibreGapAndCert4D
