import Aperanton.HalfAnchorFailuresUnderTheNormalizedWilsonRedraw4D

open Aperanton.WilsonFresh4D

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

-- Initial fifth on both laws, with the joint floor scaled by n.
example (β t q : ℝ) (R a i : ℕ) (hq : q ∈ I₁)
    (hw : 0 < cutoff β q R) (hw' : cutoff β q R ≤ 1)
    (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (j : Fin n) (u v : L → Option G) (V : Ω) (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    let Y := source β R c b σ x
    let X := mixed β Y u v
    let S := fun Z h (T : ℕ → Finset L) l ↦
      chance β t Z h (T a) (T (a+(i+1))) (seen T (R / 32) (a+i)) V ≤
        loss β t Z h (fun d ↦ seen T (R / 32) (a+d))
          (passTest β t (cutoff β q R) (q^4) l Z h T a) i V
    S Y blank (joined x R) (floorAt (z*n) m) ∧
    S X u (rim (x j) R) (floorAt z m) := by
  have hp : q^4 ∈ I₁ := ⟨pow_nonneg hq.1 _,pow_le_one₀ hq.1 hq.2⟩
  have hc := source_cont β R c b σ x
  exact ⟨band_chance β t hc blank _ _ _ _ hw hw' hp (by unfold floorAt; positivity) V,
    band_chance β t (mixed_cont _ hc u v) u _ _ _ _ hw hw' hp
      (by unfold floorAt; positivity) V⟩

-- With only the anchor in the record the conditional forecast is
-- the anchor in L², including for the final wall and full mixed tilt.
example (β t : ℝ) {R : ℕ} (hr : 128 ≤ R)
    (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (i : Fin n) (u v : L → Option G) (hu : throughRadius (x i) (4 * R / 5) u)
    (hv : throughRadius (x i) (4 * R / 5) v) {a : ℕ} (ha : a ≤ R / 32) :
    let Y := source β R c b σ x
    let S := fun Z h (T : ℕ → Finset L) ↦ average β t Z h (fun V ↦
      (redraw β t Z (T a) h (wallSignal β t Z h (T (R / 32))) V -
        wallSignal β t Z h (T a) V)^2) = 0
    S Y blank (joined x R) ∧ S (mixed β Y u v) u (rim (x i) R) := by
  have hs (T : ℕ → Finset L) : T a ⊆ (Finset.range (a+1)).biUnion T :=
    fun _ h ↦ Finset.mem_biUnion.mpr ⟨a,Finset.mem_range.mpr (by omega),h⟩
  have h := both_forecasts β t hr c b σ x sep ha le_rfl
  exact ⟨(h.1 _ (Finset.Subset.refl _)).2.2 (hs _),
    (h.2 i u v hu hv _ (Finset.Subset.refl _)).2.2 (hs _)⟩

-- Sharp scalar shortfall inequality. No Wilson realization is asserted.
example :
    let D := fun y : ℝ ↦ max 0 (2^2 - 2*2*y)
    let p := 1 - (accept 2 2 + accept 2 (-2))/2
    p = 1/2 ∧ ((D 2 + D (-2))/2)^2 = p * ((D 2 ^ 2 + D (-2) ^ 2)/2) ∧
      p * ((D 2 ^ 2 + D (-2) ^ 2)/2) > 0 := by
  norm_num [accept,min_def,max_def]

-- A centered global pair can have zero conditional failure on the
-- positive branch. Dropping the signed change of test mean fails.
example :
    let p := 1 - accept 20 20
    let d := accept 20 20 - (accept 20 20 + accept 20 (-20))/2
    let W : ℝ := (20^2 + (-20)^2) / 2
    ((20:ℝ) + (-20))/2 = 0 ∧ p = 0 ∧ d = 1/2 ∧
      (20^2 + 4*W)*p < 20^2 ∧ 20^2 ≤ (20^2 + 4*W)*(p+d) := by
  norm_num [accept,min_def,max_def]

end
