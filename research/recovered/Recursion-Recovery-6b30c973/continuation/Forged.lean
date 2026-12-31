import Aperanton.WilsonPredictableEntropyAndTheExactInnerPressure4D
import Aperanton.SixStaplesAtEveryOutsideOfAFreeWilsonWindow4D

/-! Deliberately stronger conclusions. Each must be rejected at the final application. -/
open Real Aperanton.Peristrophe
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.WilsonPredictableEntropyAndTheExactInnerPressure4D
open Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D
open Aperanton.WilsonContactHead (six)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
local notation "χ" => charPlaq SU2Group su2FundRep

-- Omit the compensating square root.
example {M : ℕ} [NeZero M] (β : ℝ) (R : ℕ) (z : Site4D (cube4 M))
    (k l : Fin 4) (ε c b : ℝ)
    (hb : ∀ W, Q β (2 * R + 1) z W (source β R z k l ε c b) ≤ 1)
    (bits : List (Bit (Config M))) (hout : ∀ i ∈ bits, Outside R z i.plus)
    (W : Config M) :
    Q β (2 * R + 1) z W (fun U ↦
      entropyMoment β (R := 2 * R + 1) z W (source β R z k l ε c b) bits U) ≤ 1 :=
  growing_head_entropy β R z k l ε c b hb bits hout W

-- Demand a strictly larger exponential rate at the very same hypotheses.
example {s rate : ℝ}
    (hrate : 0 ≤ rate) (hs : rate < 1089 / 50 - 2 * s - 26 / 25 * s ^ 2) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)]
      [∀ μ, NeZero (Nc μ)] (x : Site4D Nf) (σ : Equiv.Perm (Fin 4))
      (T : Link4D Nf → Prop) [DecidablePred T] (h f : (Link4D Nf → SU2Group) → ℝ)
      (β b : ℝ) (Vc : Link4D Nc → SU2Group) (U : Link4D Nf → SU2Group),
      (∀ μ, 16 < Nf μ) → (∀ μ, 2 * R < Nf μ) → (∀ e, BallLink x R e → T e) →
      Continuous h → (∀ V, 0 < h V) → Measurable f → (∀ V, 0 ≤ f V) → (∀ V, f V ≤ 1) →
      (∀ V, 0 < f V → six x σ V ≤ s) → 0 ≤ β →
      (∀ V W : Link4D Nf → SU2Group, (∀ e, ¬ BallLink x R e → V e = W e) → h V ≤ Real.exp b * h W) →
      stepSetCondExpectW SU2Group (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0
        (fun V ↦ wilsonBoltzmann4D χ β V * h V) T f Vc U ≤ C * Real.exp (b - β * (rate + 1)) :=
  Aperanton.SixStaplesAtEveryOutsideOfAFreeWilsonWindow4D.six_at_every_outside hrate hs
