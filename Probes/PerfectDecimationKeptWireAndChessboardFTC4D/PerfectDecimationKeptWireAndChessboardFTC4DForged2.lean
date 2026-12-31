import Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.PerfectCoverDecimation4D
open Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D

namespace Aperanton.Probes.PerfectDecimationKeptWireAndChessboardFTC4D

/-- **Forged2:** Drops `∀ μ, Even (N μ)` (weakening to `∀ μ, 1 ≤ N μ`) in
    `isCover_shift_same_iff`. Must be rejected. -/
theorem forged2_drop_even_torus {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE_weak : ∀ μ : Fin 4, 1 ≤ N μ)
    (x : Site4D N) (μ : Fin 4) :
    IsCover (shiftSite4D x μ, μ) ↔ IsCover (x, μ) :=
  isCover_shift_same_iff h2 hE_weak x μ

end Aperanton.Probes.PerfectDecimationKeptWireAndChessboardFTC4D
