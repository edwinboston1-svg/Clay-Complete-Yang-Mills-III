import Aperanton.TreeCotreeGibbsBogoliubovPartitionBound4D

set_option autoImplicit false

open Set
open Aperanton.TreeCotreeGibbsBogoliubovPartitionBound4D

namespace Aperanton.Probes.TreeCotreeGibbsBogoliubovPartitionBound4D

/-- **Forged4:** Weakens `0 < β` to `0 ≤ β` in `antitone_expect_le_neg_log_partition_div`.
    Must be rejected. -/
theorem forged4_zero_beta
    {f S_mean : ℝ → ℝ} {β Z_tilde F_up : ℝ}
    (hβ_weak : 0 ≤ β) (hf0 : f 0 = 0) (hfβ : f β = -Real.log Z_tilde)
    (hderiv : ∀ x ∈ Set.Icc 0 β, HasDerivAt f (S_mean x) x)
    (hcont : ContinuousOn S_mean (Set.Icc 0 β))
    (hanti : ∀ x ∈ Set.Icc 0 β, S_mean β ≤ S_mean x)
    (hpart : Real.exp (-F_up) ≤ Z_tilde) :
    S_mean β ≤ F_up / β :=
  (antitone_expect_le_neg_log_partition_div (f := f) (S_mean := S_mean)
    (β := β) (Z_tilde := Z_tilde) (F_up := F_up)
    hβ_weak hf0 hfβ hderiv hcont hanti hpart).2

end Aperanton.Probes.TreeCotreeGibbsBogoliubovPartitionBound4D
