import Aperanton.TheConditionalHazardsOfWilsonWallSurvival4D

open Aperanton.WilsonSurvivorHazard4D
open Aperanton.WilsonFirstFailure4D
open Aperanton.WilsonFresh4D

open Aperanton.WilsonBandCharge4D
open Aperanton.WilsonReturnBand4D (Reads FreeShell haar_formula joined_free held_free)
open Aperanton.WilsonRingLoss4D (signal_zero)
open Aperanton.WilsonTiltRun4D
open Aperanton.WilsonFifthRun4D
open Aperanton.WilsonFifthTime4D (wave wave_sq wave_ct)
open Aperanton.WilsonCommonPredictions4D
open Aperanton.WilsonFourShell4D hiding residual loss
open Aperanton.WilsonDirectCurrent4D
open Aperanton.WilsonNextWall4D (nextAt)
open Aperanton.WilsonReturnBand4D (sub_right)
open Aperanton.WilsonPriceTransport4D (creditScale inward outward)
open Aperanton.WilsonWallCutoff4D (late_geometry)
open Aperanton.WilsonWallNeighborhood4D hiding residual
open Aperanton.WilsonFourShell4D (residual)
open Aperanton.WilsonWallDrift4D
open Aperanton.WilsonRingLoss4D (fixed_parameter signal_fixed rim rim_mem inclusion
  expectation_add expectation_scale)
open Aperanton.SignedOrderWilson4D
open Aperanton.HeldOriginWilson4D (origin shiftOn selected)
open Aperanton.WilsonInnerRecord4D (localHead edge edge_cont square_pos)
open Aperanton.WilsonLateTilt4D (start start_mem)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_triangle torusInfDist_symm)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integrable_cont)
open Filter Topology
open MeasureTheory hiding average
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.PinnedHeadTest4D
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.Peristrophe (cube4)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D (uvAnnulusRadius)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (eventually_uvAnnulusRadius)

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "G" => SU2Group
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "I₁" => Set.Icc (0 : ℝ) 1
local notation "slopeC" => oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
local notation "sched" => twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup

local notation "π₀" => linkHaar4D G (cube4 M)


example (β t q : ℝ) (R D J a : ℕ) (c : Bool → ℝ)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ) (hq : q ∈ I₁)
    (hw : 0 < cutoff β q R) (hw' : cutoff β q R ≤ 1) (ht : t ∈ Set.Icc 0 (cutoff β q R))
    (V : Ω) :
    let Y := source β R c b σ x
    let T := joined x R
    let k := span R J
    0 < retained β t (cutoff β q R) (q^4) 0 Y blank T R (4*D+J) a k V →
      (∑ i ∈ Finset.range k, hazard β t Y (fasten (T a) blank V)
        (trial β t Y blank T a k Nat.succ) i) < Real.log (3/2) := by
  intro Y T k h
  exact (hazard_ceiling β t (source_cont _ _ _ _ _ _) blank T R (4*D+J) a k hw hw'
    ⟨pow_nonneg hq.1 4,pow_le_one₀ hq.1 hq.2⟩ le_rfl ⟨ht.1,ht.2.trans hw'⟩ V h Nat.succ k).2.2

example (β t : ℝ) (R a k : ℕ) (c : Bool → ℝ) {n : ℕ}
    (b σ : Fin n → Bool) (x : Fin n → Λ) (j : Fin n) (u v : L → Option G)
    (V : Ω) (B : Finset L) :
    let X := mixed β (source β R c b σ x) u v
    let T := rim (x j) R
    let w := fasten (T a) u V
    let f := trial β t X u T a k Nat.succ
    hazard β t X w f k =
      average β t X w (fun W ↦ prefixWeight f k W * chance β t X u (T a)
        (T (a+k)) (record T a k B Nat.succ k) W) / alive β t X w f k := by
  intro X T w f
  simpa only [WilsonFresh4D.sampled,min_eq_left (Nat.le_succ k)] using
    survivor_redraw β t (mixed_cont β (source_cont β R c b σ x) u v) u T a k B Nat.succ V k

example (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (hc : Continuous Y)
    (T : ℕ → Finset L) (a k : ℕ) (V : Ω)
    (h : 1 ≤ wallSignal β t Y u (T a) V ^ 2) :
    hazard β t Y (fasten (T a) u V) (trial β t Y u T a k (fun _ ↦ 0)) 357 = 0 :=
  (repeat_anchor β t hc u T a k V 357 h).2

example : (4:ℝ)/5*(5/2)*(1-2/3) = 2/3 ∧
    (4:ℝ)/5*(5/2)*(1-3/4) < 3/4 := by norm_num

end
