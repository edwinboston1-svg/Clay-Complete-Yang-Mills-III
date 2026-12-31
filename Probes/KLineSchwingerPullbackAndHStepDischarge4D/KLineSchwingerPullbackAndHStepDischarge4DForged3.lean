import Aperanton.KLineSchwingerPullbackAndHStepDischarge4D

set_option autoImplicit false

namespace Aperanton.Probes.KLineSchwingerPullbackAndHStepDischarge4D

open Aperanton
open Aperanton.UniqueCauchyLimitAndFlow4D
open Aperanton.KLineSchwingerPullbackAndHStepDischarge4D

/-- **Forged3 (the small-field error allowed up to one).** `KHSW2b`
(`khsw_exp_two_eta_sub_one_and_tail_domination_symanzik`) with the hypothesis `η ≤ 1 / 4` bent
to `η ≤ 1`, handed to the library statement itself.

The bent statement is false (argued, not compiled).  Take `η = 1`, `δ_1 = δ_2 = 0`,
`C_lf1 = C_lf2 = 0`, `a = 1` and `C_sf = 1`: `symanzikUVWeight q 1` is `1`, so `hη_sym` reads
`1 ≤ 1`, and the first conclusion would read `Real.exp 2 - 1 ≤ 4`, while `Real.exp 2 > 7`.

Must be rejected, with one type mismatch at the bent hypothesis.

Rewritten 2026-12-01.  The control found beside the module handed `η ≤ 1` to a local function
that the control itself had typed with `η ≤ 1 / 4`, so its refusal did not depend on the
library statement; that text is in git at `b27fb9bab7`. -/
theorem forged3_weakens_eta_quarter
    (q : ℕ) {a η δ_1 δ_2 C_sf C_lf1 C_lf2 : ℝ}
    (ha_pos : 0 < a) (hη_nn : 0 ≤ η) (hη_bad : η ≤ 1)
    (hη_sym : η ≤ C_sf * symanzikUVWeight q a)
    (hδ1_nn : 0 ≤ δ_1) (hδ2_nn : 0 ≤ δ_2) (hδ2_half : δ_2 ≤ 1 / 2)
    (hδ1_a : δ_1 ≤ C_lf1 * a ^ 2) (hδ2_a : δ_2 ≤ C_lf2 * a ^ 2) :
    Real.exp (2 * η) - 1 ≤ 4 * η :=
  (khsw_exp_two_eta_sub_one_and_tail_domination_symanzik q
      (a := a) (η := η) (δ_1 := δ_1) (δ_2 := δ_2) (C_sf := C_sf) (C_lf1 := C_lf1) (C_lf2 := C_lf2)
      ha_pos hη_nn hη_bad hη_sym hδ1_nn hδ2_nn hδ2_half hδ1_a hδ2_a).1

end Aperanton.Probes.KLineSchwingerPullbackAndHStepDischarge4D
