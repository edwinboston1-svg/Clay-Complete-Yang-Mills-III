import Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D

/- FORGED CONTROL. A false claim that must be rejected: a configuration at which some
   `K`-connected pocket of at least `k` cells that meets the seed has every cell bad is in the
   closed pocket event of a pocket of at least `k + 1` cells (the module proves at least `k`;
   with exactly one bad cell and `k = 1` no pocket of two cells has every cell bad, as the
   probe shows). -/
example {Ω : Type*} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (bad : Site4D Nc → Set Ω) (K : ℕ)
    (Ω_seed : Finset (Site4D Nc)) (k : ℕ) {ω : Ω}
    (hω : ω ∈ existsConnectedBadPocketSection bad K Ω_seed k) :
    ∃ P : Finset (Site4D Nc), IsStepConnected4D K P ∧ k + 1 ≤ P.card ∧
      (P ∩ Ω_seed).Nonempty ∧ ω ∈ closedBadPocketEvent bad K P :=
  exists_closedBadPocket_of_connectedBadPocket bad K Ω_seed k hω
