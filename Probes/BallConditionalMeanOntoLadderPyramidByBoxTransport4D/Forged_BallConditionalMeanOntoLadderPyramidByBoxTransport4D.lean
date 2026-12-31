import Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D

/- FORGED CONTROL. A false claim that must be rejected: the reverse of the halving bound on the
   circle without the `+ 1`. (The claim is false: at `M = 1`, `u = 1`, `v = 0` the distance is
   `1` and both halves are `0`; the probe holds that instance.) -/
example {M : ℕ} [NeZero M] (u v : ZMod (2 * M)) :
    torusCoordDist (2 * M) u v ≤
      2 * torusCoordDist M (((u.val / 2 : ℕ) : ZMod M)) (((v.val / 2 : ℕ) : ZMod M)) :=
  torusCoordDist_le_two_mul_half_add_one u v
