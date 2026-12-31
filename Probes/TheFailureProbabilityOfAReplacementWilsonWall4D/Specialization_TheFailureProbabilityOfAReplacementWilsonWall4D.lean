import Aperanton.TheFailureProbabilityOfAReplacementWilsonWall4D

open Aperanton.WilsonBandFloor4D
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

-- The initial fifth is an instance of the same two-clock result.
example (β t q : ℝ) {R : ℕ} (hr : 128 ≤ R) (a k : ℕ)
    (hw : 0 < cutoff β q R) (hw' : cutoff β q R ≤ 1) (hp : 0 < q)
    (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (j : Fin n) (u v : L → Option G) (hu : throughRadius (x j) (4 * R / 5) u)
    (hv : throughRadius (x j) (4 * R / 5) v)
    (V : Ω) (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    let Y := source β R c b σ x
    let X := mixed β Y u v
    let S := fun Z h T l ↦ (∑ i ∈ Finset.range k, guaranteed β t Z h T (R/32) a i V) ≤
      bandLoss β t (cutoff β q R) (q^4) l Z h T (R/32) a k V
    S Y blank (joined x R) (floorAt z m * n) ∧
    S X u (rim (x j) R) (floorAt z m) := by
  have he := both_sums β t hr a k hw hw' (p := q^4) (by positivity)
    (l := floorAt z m) (by unfold floorAt; positivity) c b σ x sep V
  exact ⟨he.1,he.2 j u v hu hv⟩

-- A truly fixed last wall has zero guaranteed credit.
example (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L) (a i : ℕ) (V : Ω) :
    guaranteed β t Y u T (a+(i+1)) a i V = 0 := by
  simp [guaranteed]

-- A centered scalar trial. The coefficient three fails even with
-- the actual clipped quadratic test and the minimum likelihood sum.
-- These numbers are not claimed to be Wilson signals.
example :
    let x : ℝ := 2000
    let f := fun y : ℝ ↦ min 1 (max 0 (1+(x^2 - 4*(y-x)^2 - 1 - 48*2)))
    let W : ℝ := (1010^2 + (-1010)^2) / 2
    let d := ((1-f 1010) + (1-f (-1010))) / 2
    ((1010:ℝ) + (-1010)) / 2 = 0 ∧ f 1010 = 1 ∧ f (-1010) = 0 ∧
      (x^2 + 3*W)*d < x^2 ∧ x^2 ≤ (x^2 + 4*W)*d := by
  norm_num [min_def,max_def]

-- Even a strictly positive comparison can be below the sum needed
-- for the exponential estimate at every trial of a whole block.
example {R k : ℕ} (h : 128 ≤ R) (hk : k ≤ R) (P : ℕ → ℝ)
    (hp : ∀ i < k, 0 < P i ∧ P i ≤ 1 / (R : ℝ)) :
    (∑ i ∈ Finset.range k, P i) < 6 * Real.log R := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have ha : (∑ i ∈ Finset.range k, P i) ≤ 1 := by
    refine (Finset.sum_le_sum fun i hi ↦ (hp i (Finset.mem_range.mp hi)).2).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_one hr]
    exact_mod_cast hk
  have hh : 1 < Real.log R := (Real.lt_log_iff_exp_lt hr).mpr
    (Real.exp_one_lt_three.trans (by exact_mod_cast (show 3 < R by omega)))
  linarith only [ha,hh]

end
