import Aperanton.RescaledScheduleGroundedBridge4D

set_option autoImplicit false

open Filter
open Aperanton Aperanton.RescaledScheduleGroundedBridge4D

noncomputable section

-- Forged4 (0-loop mirage divergence without `Tendsto β_lat atTop atTop`):
-- Replaces `Tendsto β_lat atTop atTop` with `∀ m, 0 < β_lat m` (genuinely false at `β_lat = 1`).
theorem forged4_mirage_diverges_on_bounded_beta
    {a_lat β_lat : ℕ → ℝ} (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (hβ_forged : ∀ m : ℕ, 0 < β_lat m) :
    Tendsto (fun m : ℕ ↦ (β_lat m * (a_lat m)⁻¹ ^ 4) ^ 2 * (1 * (a_lat m) ^ 8))
      atTop atTop :=
  ((canonicalCubeScale_pos_and_scaling_algebra (c_R := 1) one_pos ha_pos).2.2
    (κ_phys := 1) one_pos (β_lat := β_lat) hβ_forged).1

end
