import Aperanton.FourierFreeBalabanFibreGapAndCert4D

set_option autoImplicit false

open Finset
open Aperanton.FourierFreeBalabanFibreGapAndCert4D

namespace Aperanton.Probes.FourierFreeBalabanFibreGapAndCert4D

/-- **Forged4:** Weakens `0 < G_max` to `0 ≤ G_max` in `quadForm_weighted_lower_of_rat_ldl`.
    Must be rejected. -/
theorem forged4_gmax_nonpos
    (M_Q L_Q : Fin 2 → Fin 2 → ℚ) (d_Q : Fin 2 → ℚ) (γ_Q : ℚ)
    (hγ : 0 ≤ γ_Q) (hd : ∀ k : Fin 2, 0 ≤ d_Q k)
    (hM : ∀ i j : Fin 2,
      M_Q i j = (if i = j then γ_Q else 0) + ∑ k : Fin 2, L_Q i k * d_Q k * L_Q j k)
    (G_diag : Fin 2 → ℝ) {G_max : ℝ} (hG_weak : 0 ≤ G_max)
    (hG_le : ∀ i : Fin 2, G_diag i ≤ G_max) (x : Fin 2 → ℝ) :
    ((γ_Q : ℝ) / G_max) * ∑ i : Fin 2, G_diag i * (x i) ^ 2 ≤
      ∑ i : Fin 2, ∑ j : Fin 2, x i * (M_Q i j : ℝ) * x j :=
  quadForm_weighted_lower_of_rat_ldl M_Q L_Q d_Q γ_Q hγ hd hM G_diag hG_weak hG_le x

end Aperanton.Probes.FourierFreeBalabanFibreGapAndCert4D
