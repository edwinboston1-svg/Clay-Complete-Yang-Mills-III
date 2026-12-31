/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.OneFixedSmearingOfTheThreeWilsonContractions4D

/-!
# One fixed bump and one precision suffice

At a single selected j the actual laws pay all endpoints in the larger
window for the original channels. For the difference channel retain
its exact multiplier. The remaining test is equivalent to eventual
positivity with a fixed lower bound for this smearing.
-/

namespace Aperanton.PhysicalFloorsFromOneSmearedWilsonComparison4D

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4 infNormZ4)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (cellGap idxSite_one_eq)
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.SummableSignedWilsonRowErrorsOnThePowerWindow4D
open Aperanton.EveryMaskOfTheTwoLoopWilsonPowerWindow4D
open scoped Real
open Aperanton.DyadicCellAnglesOfSignedWilsonPairs4D
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (pseudoPair stressPair PairCarry)
open Aperanton.ClayCompleteJaffeWittenTarget4D (oneLoopBetaSlope4D)
open Aperanton.SignedWilsonMasksOnTheTwoLoopSchedule4D (schedule_step)
open Aperanton.SignedWilsonPairsAcrossAGrowingNumberOfRungs4D
open Aperanton.FourKindTowerDifferencePairCarryOfSU2
  (su2_curvDiff_mean_zero diffPair DiffPairCarry)
open Aperanton.CompactSimpleGaugeData4D (FaithfulGaugeCarrier)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq)
open Aperanton.LawOfTheDifferenceOfTwoCurvatureComponents4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D (ivfsWeylCurvDiff)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov)
open Aperanton.WeightedAngularLawsForThreeSignedWilsonPairs4D

open Aperanton.TheThreeSignedWilsonPairsAlongDyadicCells4D
open Aperanton.WilsonPairRetentionAtEveryCoveredEndpoint4D
open Aperanton.FiniteHaarPriceForSignedWilsonPairs4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.ClayCompleteJaffeWittenTarget4D (orientedPlaqHolonomy4D)

open Aperanton.FiniteHaarTestsBeyondTheNewWilsonWindow4D
open Filter MeasureTheory
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D
  (axisBump OnSupport cellGap_axis axisBump_support)

open Aperanton.OneFixedSmearingOfTheThreeWilsonContractions4D
open Aperanton.ReflectedWilsonCarriesAfterTheGrowingWindow4D (start)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "c₁" => oneLoopBetaSlope4D SU2Group L₂
local notation "coupling" => twoLoopBetaSchedule SU2Group L₂

def patch (a : ℕ → ℝ) (j w : ℕ) (B : TimePositiveSchwartz4D) : Prop :=
  ∀ x, OnSupport B x → shell w (cellGap (a j) x) ∧
    ∀ o, sector o (cellGap (a j) x)

theorem patch_exists {a : ℕ → ℝ} {w j : ℕ} (ha : 0 < a j) (hw : 0 < w) :
    ∃ B, patch a j w B := by
  let t := 128*w+1
  have hr : 0 < 3*((t:ℝ)+1)*a j := by positivity
  refine ⟨axisBump _ hr,fun x hx ↦ ?_⟩
  obtain ⟨h₀,h₁,h₂,h₃⟩ := axisBump_support hr hx
  obtain ⟨hl,hu,hc⟩ := cellGap_axis ha (by unfold t; omega : 4 ≤ t) rfl h₀ h₁ h₂ h₃
  refine ⟨⟨hl,hu⟩,?_⟩
  rintro (_|(_|_))
  · exact hc
  · exact trivial
  · exact hc

def coveredEnd (M : ℕ) (K : ℕ → ℕ) (β : ℕ → ℝ) (j w i : ℕ) : Prop :=
  inside (twoLoopTorusSide M K (j+i)) (β (j+i)) w i

def viable (o : Option Channel) (ζ β : ℕ → ℝ) (j p i : ℕ) : Prop :=
  3/4 * (factor o ζ β j)^2 * (1/2:ℝ)^p ≤ (factor o ζ β (j+i))^2

/-- A single signed inequality of finite Haar contractions. -/
def pays (o : Option Channel) (ζ : ℕ → ℝ) (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ)
    (β : ℕ → ℝ) (B : TimePositiveSchwartz4D) (j w p i : ℕ) : Prop :=
  513 * (tolerance o ζ β j p * total B) ≤ amountCut o ζ ℓ M K β B j w p i

def initial (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ) (β : ℕ → ℝ)
    (B : TimePositiveSchwartz4D) (j w : ℕ) : Prop :=
  0 < w ∧ patch (twoLoopSpacing ℓ M) j w B ∧
  (∀ i ≤ 2*w, coveredEnd M K β j w i) ∧
  (∀ c : Channel, ∀ ζ : ℕ → ℝ, ∀ p i, viable (some c) ζ β j p i) ∧
  ∀ o ζ, (∀ m, 0 < ζ m) → ∀ p i, coveredEnd M K β j w i →
    viable o ζ β j p i → pays o ζ ℓ M K β B j w p i

variable {ℓ : ℝ} {M : ℕ} [NeZero M] {K : ℕ → ℕ} {β ζ : ℕ → ℝ}
  {B : TimePositiveSchwartz4D} {j w : ℕ}

theorem payment_of_price (o : Option Channel) (hz : ∀ m, 0 < ζ m) (hb : ∀ m, 0 < β m)
    {i p : ℕ} (hf : viable o ζ β j p i)
    (h : ∀ x, OnSupport B x → (3 / 4) * floorSize o ≤ reduced o ℓ M K β j w i x) :
    pays o ζ ℓ M K β B j w p i := by
  have h₀ := floorSize_pos o
  have h₁ : 576 * tolerance o ζ β j p * total B ≤ amount o ζ ℓ M K β B j w i := by
    apply average_mono
    intro x hx
    have e : term o (scaleAt o ζ β j w i) (β (j+i))
        (cells (twoLoopTorusSide M K (j+i)) (twoLoopSpacing ℓ M (j+i)) x) =
        factor o ζ β (j+i)^2 * reduced o ℓ M K β j w i x := by
      have he : β j ^ 2 = (β j / β (j+i))^2 * β (j+i)^2 := by
        rw [← mul_pow,div_mul_cancel₀ _ (hb _).ne']
      simp only [term,scaleAt,cells,idxSite_one_eq,reduced,level,signedPair]
      rw [he]
      ring
    rw [e]
    unfold viable at hf
    refine le_trans ?_ (mul_le_mul hf (h x hx) (by positivity) (sq_nonneg _))
    unfold tolerance
    exact le_of_eq (by ring)
  have h₂ := (abs_le.mp (cut_error o hz hb ℓ M K B j w p i)).2
  unfold pays
  linarith only [h₁,h₂,mul_pos (tolerance_pos o hz hb j p) (total_pos B)]

theorem shell_already_paid (o : Option Channel) {C : ℝ} {J : ℕ} (hc : 0 ≤ C)
    (hs : ∀ n ≥ J, β n ≤ β (n + 1) ∧ β (n + 1) ≤ β n + C)
    (hb : ∀ k, 0 < β k) (hℓ : 0 < ℓ) (M : ℕ) [NeZero M] (K : ℕ → ℕ) :
    ∃ T : ℕ, ∀ j w, J ≤ j → 0 < w → T ≤ 128*w → coveredEnd M K β j w 0 →
      ∀ B, patch (twoLoopSpacing ℓ M) j w B →
      ∀ ζ, (∀ m, 0 < ζ m) → ∀ p i, coveredEnd M K β j w i → viable o ζ β j p i →
        pays o ζ ℓ M K β B j w p i := by
  obtain ⟨T,hT⟩ := two_endpoints o hb hc hs (by norm_num : (0:ℝ) < 1/8)
  refine ⟨T,?_⟩
  intro j w hj hw ht hstart B hB ζ hz p i hi hf
  refine payment_of_price o hz hb hf fun x hx ↦ ?_
  obtain ⟨hw',hc'⟩ := hB x hx
  obtain ⟨h₁,h₂⟩ := hT hℓ K j w i hj hw ht hstart hi x hw' (hc' o)
  linarith only [h₁,(abs_le.mp h₂).1]

theorem square_reach {w i : ℕ} (hw : 0 < w) (hi : i ≤ 2 * w) :
    extent w i ≤ (16 * radius w w)^2 := by
  have h₁ : 128*w+1 ≤ 16*(128*w) := by omega
  have h₂ : 128*w+1 ≤ (16*(128*w))^2 :=
    h₁.trans (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ 2^(2*w) * (16*(128*w))^2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hi) h₂
    _ = _ := by unfold radius; rw [mul_comm 2 w,pow_mul]; ring

theorem depth_two (M : ℕ) [NeZero M] (K : ℕ → ℕ) {w : ℕ} (hw : 0 < w)
    (hj : 16 * (16 * radius w w) ^ 36 ≤ j)
    (hb : ∀ k ≥ j, ((16 * radius w w : ℕ) : ℝ) ^ 300 ≤ β k)
    {i : ℕ} (hi : i ≤ 2 * w) : coveredEnd M K β j w i := by
  have h := square_reach hw hi
  have h₃ : j+i ≤ twoLoopTorusSide M K (j+i) := by
    unfold twoLoopTorusSide dyadicConfBase
    exact Nat.lt_two_pow_self.le.trans
      ((Nat.le_mul_of_pos_right _ (NeZero.pos M)).trans
        ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by decide))))
  constructor
  · have he := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h 18)
    rw [← pow_mul] at he
    exact he.trans (hj.trans ((Nat.le_add_right _ _).trans h₃))
  have he := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) (Nat.cast_le.mpr h) 126
  rw [Nat.cast_pow,← pow_mul] at he
  have hr : (1:ℝ) ≤ ((16 * radius w w : ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 16 * radius w w by have := radius_pos hw w; omega)
  exact he.trans ((pow_le_pow_right₀ hr (by decide : 2*126 ≤ 300)).trans
    (hb _ (Nat.le_add_right _ _)))

theorem initial_on_schedule {b : ℝ} {e : ℕ → ℝ}
    (hb : 2 * c₁ ≤ b) (hl : ∀ n, -c₁ ≤ e n) (he : Tendsto e atTop (𝓝 0))
    (hℓ : 0 < ℓ) (M : ℕ) [NeZero M] (K : ℕ → ℕ) (W : ℕ) :
    ∃ j w B, W ≤ w ∧ initial ℓ M K (coupling b e) B j w := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (schedule_step hb hl he)
  have hc := (oneLoopSlope_and_dyadicStep_pos SU2Group L₂).1
  obtain ⟨_,hp,ht⟩ := twoLoopBetaSchedule_pos_and_tendsto_atTop SU2Group L₂ hb hl
  have h := fun o ↦ shell_already_paid o (by positivity : 0 ≤ 4*c₁) hJ hp hℓ M K
  obtain ⟨T,hT⟩ := h (some .stress)
  obtain ⟨R,hR⟩ := h (some .pseudo)
  obtain ⟨U,hU⟩ := h none
  let w := W+T+R+U+1
  have hw : 0 < w := by unfold w; omega
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp
    (ht.eventually_ge_atTop (((16 * radius w w:ℕ):ℝ)^300))
  let j := J + j₀ + 16 * (16 * radius w w)^36
  have hj : J ≤ j := by unfold j; omega
  have hf : ∀ i ≤ 2*w, coveredEnd M K (coupling b e) j w i :=
    fun i hi ↦ depth_two M K hw (by unfold j; omega)
      (fun k hk ↦ hj₀ k (by unfold j at hk; omega)) hi
  obtain ⟨B,hB⟩ := patch_exists ((twoLoopSpacing_properties hℓ (NeZero.pos M)).1 j) hw
  refine ⟨j,w,B,by unfold w; omega,hw,hB,hf,?_,?_⟩
  · intro c ζ p i
    have hl' : factor (some c) ζ (coupling b e) j ≤ factor (some c) ζ (coupling b e) (j+i) := by
      cases c
      · exact le_rfl
      · exact (schedule_span hJ hj (Nat.le_add_right _ _)).1
    have hn : 0 ≤ factor (some c) ζ (coupling b e) j := by
      cases c
      · exact zero_le_one
      · exact (hp j).le
    unfold viable
    refine le_trans ?_ (pow_le_pow_left₀ hn hl' 2)
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num)
      (by norm_num : (1:ℝ)/2 ≤ 1))).trans (mul_le_of_le_one_left (sq_nonneg _) (by norm_num))
  rintro (_|(_|_))
  · exact hU j w hj hw (by unfold w; omega) (hf 0 (by omega)) B hB
  · exact hR j w hj hw (by unfold w; omega) (hf 0 (by omega)) B hB
  · exact hT j w hj hw (by unfold w; omega) (hf 0 (by omega)) B hB

/-- One p is fixed before all further refinements. For the two original
fields only endpoints outside the chart are tested. -/
def remaining (o : Option Channel) (ζ : ℕ → ℝ) (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ)
    (β : ℕ → ℝ) (B : TimePositiveSchwartz4D) (j w : ℕ) : Prop :=
  ∃ p : ℕ, ∀ᶠ i in atTop, ¬(coveredEnd M K β j w i ∧ viable o ζ β j p i) →
    pays o ζ ℓ M K β B j w p i

def persistent (B : TimePositiveSchwartz4D) (S : ℕ → SpacetimeN 2 → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, c ≤ smear B S m

theorem remaining_iff (o : Option Channel) (hz : ∀ m, 0 < ζ m) (hb : ∀ m, 0 < β m)
    (hℓ : 0 < ℓ) (hi : initial ℓ M K β B j w) :
    remaining o ζ ℓ M K β B j w ↔ persistent B (pair o ζ ℓ M K β) := by
  have hu : 0 < unitScale ℓ M β j w := by
    have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1 j
    have hr := radius_pos hi.1 0
    unfold unitScale
    exact mul_pos (by positivity) (pow_pos (hb j) 2)
  constructor
  · rintro ⟨p,hp⟩
    have ht := mul_pos (tolerance_pos o hz hb j p) (total_pos B)
    refine ⟨512 * (tolerance o ζ β j p * total B) / unitScale ℓ M β j w,by positivity,?_⟩
    obtain ⟨d,hd⟩ := eventually_atTop.mp hp
    refine eventually_atTop.mpr ⟨j+d,fun m hm ↦ ?_⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ m)
    have h : pays o ζ ℓ M K β B j w p i := by
      by_cases hc : coveredEnd M K β j w i ∧ viable o ζ β j p i
      · exact hi.2.2.2.2 o ζ hz p i hc.1 hc.2
      · exact hd i (by omega) hc
    have hq := (abs_le.mp (cut_error o hz hb ℓ M K B j w p i)).1
    rw [amount_eq o ζ β hℓ] at hq
    rw [div_le_iff₀ hu]
    unfold pays at h
    linarith only [h,hq]
  rintro ⟨c,hc,hc'⟩
  have ht : Tendsto (fun p ↦ 514 * (tolerance o ζ β j p * total B)) atTop (𝓝 0) := by
    simpa only [tolerance,mul_zero,zero_mul] using
      ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (factor o ζ β j ^ 2 * floorSize o / 1024)).mul_const
        (total B)).const_mul 514)
  obtain ⟨p,hp⟩ := (ht.eventually (gt_mem_nhds (mul_pos hu hc))).exists
  obtain ⟨d,hd⟩ := eventually_atTop.mp hc'
  refine ⟨p,eventually_atTop.mpr ⟨d,fun i hi' _ ↦ ?_⟩⟩
  have h := mul_le_mul_of_nonneg_left (hd (j+i) (by omega)) hu.le
  have hq := (abs_le.mp (cut_error o hz hb ℓ M K B j w p i)).2
  rw [amount_eq o ζ β hℓ] at hq
  unfold pays
  change 514 * (tolerance o ζ β j p * total B) < _ at hp
  linarith only [h,hq,hp]

theorem signed_condition (o : Option Channel) (ζ : ℕ → ℝ) (ℓ : ℝ) (M : ℕ) [NeZero M]
    (K : ℕ → ℕ) (β : ℕ → ℝ) (B : TimePositiveSchwartz4D) (j w p i : ℕ) :
    let C := amountCut o ζ ℓ M K β B j w p
    pays o ζ ℓ M K β B j w p i ↔
      charge C i ≤ C 0 - 1026 * (tolerance o ζ β j p * total B) := by
  intro C
  rw [charge_eq,pays]
  unfold C
  constructor <;> intro h <;> linarith only [h]

end
end Aperanton.PhysicalFloorsFromOneSmearedWilsonComparison4D
