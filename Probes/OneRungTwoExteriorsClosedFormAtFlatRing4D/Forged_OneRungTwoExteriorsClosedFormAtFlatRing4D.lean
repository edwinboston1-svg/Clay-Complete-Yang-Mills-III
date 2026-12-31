import Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D

open Aperanton
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D

/- FORGED CONTROL. A false claim that must be rejected: under the hypotheses of
   `roughGroupWeight_nonneg` the number `p` is at most `-1` (the module proves it nonnegative;
   the probe derives from it that `p ≤ -1` fails). -/
example {d : ℕ} (hd : 1 ≤ d) {g a β θ τ ε ε' T : ℝ}
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hε' : 0 ≤ ε') (hT : 0 ≤ T) (δ_f δ_w : ℝ) {M : ℕ} (hM : 1 ≤ M) (nA nP nL : ℕ) :
    roughGroupWeight d g a β θ τ ε ε' T δ_f δ_w M nA nP nL ≤ -1 :=
  roughGroupWeight_nonneg hd hg ha hβ hθ hτ hε hε' hT δ_f δ_w hM nA nP nL
