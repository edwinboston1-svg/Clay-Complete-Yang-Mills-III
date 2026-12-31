import Aperanton.TheFirstFourWilsonPassesAwayFromPersistentShellPredictions4D

open Aperanton.WilsonFourShell4D
open Aperanton.WilsonPriceTransport4D (creditScale)
open Aperanton.WilsonNextWall4D (nextAt)
open Aperanton.WilsonWallCutoff4D (late_geometry)
open Aperanton.WilsonWallNeighborhood4D
open Aperanton.WilsonWallDrift4D
open Aperanton.WilsonFifthLength4D (pointwise one_center chargeCost)
open Aperanton.WilsonLateTilt4D (start start_mem reserve pair_slack small_arc)
open Aperanton.WilsonRingLoss4D (fixed_parameter signal_fixed rim rim_mem)
open Aperanton.SignedOrderWilson4D
open Aperanton.HeldOriginWilson4D (origin shiftOn selected)
open Aperanton.WilsonDirectCurrent4D
  (cutoff outstanding physical_currents restrict_time windowEnergy)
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


-- All four literal sign and head choices under a free exterior.
example (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ) (x : Λ) :
    let z := fun _ : Fin 1 ↦ x
    let Y := source β R c (fun _ : Fin 1 ↦ false) (fun _ ↦ false) z
    let T := joined z R
    wallEnergy β t Y blank (T 0) ≤
      fractionKept β t Y blank (T 0) (T 1) * wallEnergy β t Y blank (T 1) := by
  intro z Y T
  have hs : ∀ i j : Fin 1, i ≠ j → 4 * R < torusInfDist M (z i) (z j) :=
    fun i j h ↦ (h (Subsingleton.elim i j)).elim
  have hb := joint_bridge β hr c (fun _ : Fin 1 ↦ false) (fun _ ↦ false) z hs
    (show 0 < 1 by decide) (by omega)
  exact (projection_step β t (source_cont _ _ _ _ _ _) hb).2.1

example (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ) (x : Λ) :
    let z := fun _ : Fin 1 ↦ x
    let Y := source β R c (fun _ : Fin 1 ↦ false) (fun _ ↦ true) z
    let T := joined z R
    wallEnergy β t Y blank (T 0) ≤
      fractionKept β t Y blank (T 0) (T 1) * wallEnergy β t Y blank (T 1) := by
  intro z Y T
  have hs : ∀ i j : Fin 1, i ≠ j → 4 * R < torusInfDist M (z i) (z j) :=
    fun i j h ↦ (h (Subsingleton.elim i j)).elim
  have hb := joint_bridge β hr c (fun _ : Fin 1 ↦ false) (fun _ ↦ true) z hs
    (show 0 < 1 by decide) (by omega)
  exact (projection_step β t (source_cont _ _ _ _ _ _) hb).2.1

example (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ) (x : Λ) :
    let z := fun _ : Fin 1 ↦ x
    let Y := source β R c (fun _ : Fin 1 ↦ true) (fun _ ↦ false) z
    let T := joined z R
    wallEnergy β t Y blank (T 0) ≤
      fractionKept β t Y blank (T 0) (T 1) * wallEnergy β t Y blank (T 1) := by
  intro z Y T
  have hs : ∀ i j : Fin 1, i ≠ j → 4 * R < torusInfDist M (z i) (z j) :=
    fun i j h ↦ (h (Subsingleton.elim i j)).elim
  have hb := joint_bridge β hr c (fun _ : Fin 1 ↦ true) (fun _ ↦ false) z hs
    (show 0 < 1 by decide) (by omega)
  exact (projection_step β t (source_cont _ _ _ _ _ _) hb).2.1

example (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ) (x : Λ) :
    let z := fun _ : Fin 1 ↦ x
    let Y := source β R c (fun _ : Fin 1 ↦ true) (fun _ ↦ true) z
    let T := joined z R
    wallEnergy β t Y blank (T 0) ≤
      fractionKept β t Y blank (T 0) (T 1) * wallEnergy β t Y blank (T 1) := by
  intro z Y T
  have hs : ∀ i j : Fin 1, i ≠ j → 4 * R < torusInfDist M (z i) (z j) :=
    fun i j h ↦ (h (Subsingleton.elim i j)).elim
  have hb := joint_bridge β hr c (fun _ : Fin 1 ↦ true) (fun _ ↦ true) z hs
    (show 0 < 1 by decide) (by omega)
  exact (projection_step β t (source_cont _ _ _ _ _ _) hb).2.1

-- A simultaneous source and two separated intervals with a gap.
example (β : ℝ) {R : ℕ} (hr : 256 ≤ R) (c : Bool → ℝ) {n : ℕ}
    (b σ : Fin n → Bool) (x : Fin n → Λ)
    (hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    let Y := source β R c b σ x
    let T := joined x R
    Allowed β Y blank T 4 4 R fun t ↦
      Real.exp (loss β (Set.projIcc 0 1 zero_le_one t) Y blank T [(4,5),(6,8)]) /
        (R:ℝ)^5 := by
  intro Y T
  exact exponential_weight β (source_cont _ _ _ _ _ _) blank T (by omega : 0 < R)
    (fun _ _ hi hj ↦ joint_bridge β (by omega : 128 ≤ R) c b σ x hs hi (by omega))
    (by simp [WilsonFourShell4D.Fits])

-- The held mixed source under the actual exterior, without independence.
example (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (j : Fin n) {u v : L → Option G}
    (hu : throughRadius (x j) (4 * R / 5) u) (hv : throughRadius (x j) (4 * R / 5) v)
    (ht : t ∈ I₁) :
    let Y := mixed β (source β R c b σ x) u v
    let Z := origin β R c (b j) (σ j) (x j) u v
    let T := rim (x j) R
    t ∉ persistent β Z u T 0 (R/32) R →
      (R:ℝ)^6 * wallEnergy β t Y u (T 0) ≤ remaining β t Z u := by
  intro Y Z T h
  obtain ⟨_, hshift⟩ := selected β (by omega : 4 ≤ R) c b σ x hs j hu v
  have hz : Continuous Z := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  rw [show wallEnergy β t Y u (T 0) = _ from hshift.wall β t hz (T 0)]
  exact early_energy β t hz u T 0 (R/32) R
    (fun _ _ hi hj ↦ held_bridge β hr c (b j) (σ j) (x j) hu hv hi (by omega)) ht h _ le_rfl

-- A simultaneous denominator and the denominator of a held origin.
example (β t : ℝ) (R : ℕ) (c : Bool → ℝ) {n : ℕ}
    (b σ : Fin n → Bool) (x : Fin n → Λ) (j : Fin n) (u v : L → Option G)
    (T : Finset L) (V : Ω) :
    let Y := source β R c b σ x
    let Z := origin β R c (b j) (σ j) (x j) u v
    0 < parent β blank (PinnedHeadTest4D.tilt Y t) ∧
    0 < parent β (fasten T blank V) (PinnedHeadTest4D.tilt Y t) ∧
    0 < parent β u (PinnedHeadTest4D.tilt Z t) ∧
    0 < parent β (fasten T u V) (PinnedHeadTest4D.tilt Z t) := by
  intro Y Z
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hz : Continuous Z := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  exact ⟨denominator_pos β t hy _, denominator_pos β t hy _,
    denominator_pos β t hz _, denominator_pos β t hz _⟩

end
