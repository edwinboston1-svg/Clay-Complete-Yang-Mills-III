import Aperanton.RetainingWilsonCutInformationAfterDiscardingAnExceptionalSet4D
import Aperanton.RelativeWilsonMixingWithAnExceptionalPriceInTheRadius4D

/-!
# The regular retained law on the Wilson cut tori

Restrict the first block kernel to a measurable subset of the retained
field. Pulling the restriction back to the fine torus gives a continuous
subdensity with exactly the same discarded mass. For all sufficiently
late two-loop intervals the radius estimate provides a single closed
exceptional set at each coupling. All centres and all permitted annuli
work outside that set, while the pulled-back density keeps at least
4095 / 4096 of the original integral.
-/

noncomputable section

open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
  (continuous_stepStapledWeight integral_stepStapledWeight stepStapledWeight)
open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D (discarded mass)
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D (retainedWeight Pin)
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D (Relative)
open Aperanton.AWidthForTheRetainedWilsonCollarsAtExponentialRadii4D (rounds)
open Aperanton.RelativeWilsonMixingWithAnExceptionalPriceInTheRadius4D (radius_mixing cost)
open Aperanton.RetainingWilsonCutInformationAfterDiscardingAnExceptionalSet4D (Retains)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band band_floor)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D (band_bound)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (speed)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdOrbitOfTheWilsonComparison4D (faithfulOneLoopSlope_pos)

namespace Aperanton.TheRegularRetainedWilsonLawOnEveryLateCutSlab4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem hχ : Continuous chi := continuous_charPlaq G su2FundRep

section Restriction

variable {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]
  (a β : ℝ) (D : Set (Link4D M → G))

local notation "Q" => (Link4D N → SU2Group)
local notation "Y" => (Link4D M → SU2Group)
local notation "W" => (wilsonBoltzmann4D chi β (N := N))
local notation "K" => (stapledBlockKer G (Nf := N) (Nc := M) chi (a * β))
local notation "Z" => wilsonPartition4D G chi β N
local notation "R" => (retainedWeight (M := M) a β N)
local notation "μ₀" => linkHaar4D G N
local notation "μ₁" => linkHaar4D G M

def pick (U : Q) := ∫ V in D, K U V ∂μ₁

def portion (U : Q) := pick a β D U * W U

theorem pick_cont : Continuous (pick (N := N) a β D) :=
  continuous_integral_compact ((μ₁).restrict D) K (continuous_stapledBlockKer G hχ _)

theorem portion_cont : Continuous (portion (N := N) a β D) :=
  (pick_cont a β D).mul (continuous_wilsonBoltzmann4D G hχ β)

theorem integral_portion :
    ∫ U, portion (N := N) a β D U ∂μ₀ = ∫ V in D, R V ∂μ₁ := by
  have hc : Continuous (fun p : Q × Y ↦ K p.1 p.2 * W p.1) :=
    (continuous_stapledBlockKer G hχ _).mul
      ((continuous_wilsonBoltzmann4D G hχ β).comp continuous_fst)
  simp only [portion, pick, ← integral_mul_const]
  exact integral_integral_swap (f := fun U V ↦ K U V * W U) (cInt hc)

theorem pick_le (U : Q) : pick a β D U ≤ 1 := by
  have hc : Continuous (K U) :=
    (continuous_stapledBlockKer G hχ _).comp (continuous_const.prodMk continuous_id)
  calc
    _ ≤ ∫ V, K U V ∂μ₁ := setIntegral_le_integral (cInt hc)
      (Filter.Eventually.of_forall fun V ↦ (stapledBlockKer_pos G hχ _ U V).le)
    _ = 1 := integral_stapledBlockKer G hχ _ U

theorem portion_le (U : Q) : portion a β D U ≤ W U := by
  unfold portion
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (pick_le a β D U)
    (wilsonBoltzmann4D_pos chi β U).le

theorem mass_retained : mass R = Z :=
  integral_stepStapledWeight G (Nc := M) hχ _ (continuous_wilsonBoltzmann4D G hχ β)

theorem exact_discard (hD : MeasurableSet D) :
    Z - (∫ U, portion (N := N) a β Dᶜ U ∂μ₀) = discarded R (fun _ ↦ 1) D * Z := by
  have hR : Continuous R :=
    continuous_stepStapledWeight G hχ _ (continuous_wilsonBoltzmann4D G hχ β)
  have hZ : 0 < Z := wilsonPartition4D_pos G hχ β N
  have eq : (fun V ↦ R V * D.indicator (fun _ ↦ |(1 : ℝ)|) V) = D.indicator R := by
    funext V
    by_cases hV : V ∈ D <;> simp [hV]
  have ht : (∫ V in D, R V ∂μ₁) + (∫ V in Dᶜ, R V ∂μ₁) = Z :=
    (integral_add_compl hD (cInt hR)).trans (mass_retained a β)
  rw [integral_portion, discarded, eq, integral_indicator hD, mass_retained,
    div_mul_cancel₀ _ hZ.ne']
  exact sub_eq_iff_eq_add.mpr ht.symm

theorem portion_pos (hd : 0 < ∫ V in D, R V ∂μ₁) (U : Q) : 0 < portion a β D U := by
  have hμ : (μ₁).restrict D ≠ 0 := by
    intro he
    rw [he, integral_zero_measure] at hd
    exact lt_irrefl _ hd
  have hc : Continuous (K U) :=
    (continuous_stapledBlockKer G hχ _).comp (continuous_const.prodMk continuous_id)
  have hp (V) : 0 < K U V := stapledBlockKer_pos G hχ _ U V
  have hsup : Function.support (K U) = Set.univ :=
    Set.eq_univ_of_forall fun V ↦ (hp V).ne'
  unfold portion pick
  apply mul_pos _ (wilsonBoltzmann4D_pos chi β U)
  apply (integral_pos_iff_support_of_nonneg (fun V ↦ (hp V).le) (cInt hc)).mpr
  rw [hsup]
  exact (Measure.measure_univ_pos.mpr hμ)

end Restriction

theorem pull_back (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (m : ℕ)
    {M : Fin 4 → ℕ} [∀ i, NeZero (M i)] (a β : ℝ) {E : Set (Link4D M → G)}
    (hE : MeasurableSet E) (hd : discarded (retainedWeight (M := M) a β
      (cons4 (m + m + 1 + 1) S)) (fun _ ↦ 1) E ≤ 1 / 4096) :
    Retains S m β (portion a β Eᶜ) := by
  let N := cons4 (m + m + 1 + 1) S
  have hz := wilsonPartition4D_pos G hχ β N
  have he := exact_discard (N := N) a β E hE
  have hb := mul_le_mul_of_nonneg_right hd hz.le
  have hp : 0 < ∫ V in Eᶜ, retainedWeight a β N V ∂linkHaar4D G M := by
    rw [integral_portion] at he
    linarith only [he,hz,hb]
  refine ⟨portion_cont a β Eᶜ,portion_pos a β Eᶜ hp,portion_le a β Eᶜ,?_⟩
  have hk (z : ℝ) : 1 / 4096 * z = z / 4096 := by ring
  exact he.le.trans (hb.trans_eq (hk _))

/-- The coarse sides of the opposite-cut torus. -/
abbrev side (l : ℕ) : Fin 4 → ℕ := cons4 (l / 64 - 1 + 1) (fun _ ↦ l)

abbrev fine (l : ℕ) : Fin 4 → ℕ :=
  cons4 (l / 64 - 1 + (l / 64 - 1) + 1 + 1) (space l)

theorem doubled (l : ℕ) (i : Fin 4) : fine l i = 2 * side l i := by
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp only [fine,side,cons4_zero]
    omega
  · rfl

theorem even_side {j : ℕ} (hj : 8 ≤ j) (M : ℕ) [NeZero M] (i : Fin 4) :
    side (2 ^ j * M) i = 2 * (side (2 ^ j * M) i / 2) := by
  obtain ⟨k,hk⟩ : 256 ∣ 2 ^ j * M :=
    dvd_mul_of_dvd_left (show 2 ^ 8 ∣ 2 ^ j from pow_dvd_pow 2 hj) _
  have hpos : 0 < 2 ^ j * M := Nat.mul_pos (pow_pos (by decide) _) (NeZero.pos M)
  rw [hk] at hpos ⊢
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp only [side,cons4_zero,cons4_succ] <;> omega

private lemma growing {j : ℕ} (hj : 16 ≤ j) : 128 * j ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ]; omega

theorem side_bounds {j : ℕ} (hj : 120 ≤ j) (M : ℕ) [NeZero M] (i : Fin 4) :
    j ≤ fine (2 ^ j * M) i ∧ side (2 ^ j * M) i ≤ 2 ^ j * M := by
  have h := (growing (show 16 ≤ j by omega)).trans
    (Nat.le_mul_of_pos_right _ (NeZero.pos M))
  refine Fin.cases ?_ (fun k ↦ ?_) i <;>
    simp only [fine,side,cons4_zero,cons4_succ,space] <;> omega

private lemma speed_pos : 0 < speed :=
  mul_pos (faithfulOneLoopSlope_pos su2F) (Real.log_pos (by norm_num))

theorem volume {j M : ℕ} [NeZero M] (hj : 120 ≤ j) (hM : M ≤ j)
    {β : ℝ} (hβ : β ∈ band j) :
    (Fintype.card (Site4D (side (2 ^ j * M))) : ℝ) ≤ Real.exp (8 / speed * β) := by
  have hc : Fintype.card (Site4D (side (2 ^ j * M))) ≤ (2 ^ j * 2 ^ j) ^ 4 := by
    rw [card_site4D]
    have hm : M ≤ 2 ^ j := hM.trans (Nat.lt_two_pow_self).le
    calc
      _ ≤ ∏ _ : Fin 4, (2 ^ j * 2 ^ j) := by
        exact Finset.prod_le_prod fun i _ ↦ (side_bounds hj M i).2.trans
          (Nat.mul_le_mul_left _ hm)
      _ = _ := by simp
  have h₁ : (2 : ℝ) ^ j ≤ Real.exp (j : ℝ) := by
    have h₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h₂ j
  have h₃ : (8 : ℝ) * j ≤ 8 / speed * β := by
    have hs := speed_pos
    field_simp
    linarith only [band_floor hβ]
  calc
    _ ≤ ((2 : ℝ) ^ j * 2 ^ j) ^ 4 := by exact_mod_cast hc
    _ ≤ (Real.exp j * Real.exp j) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (mul_self_le_mul_self (by positivity) h₁) _
    _ = Real.exp (8 * j) := by
      rw [← Real.exp_add,← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    _ ≤ _ := Real.exp_le_exp.mpr h₃

theorem fourth_root_count (j : ℕ) : rounds (j ^ 4) = j ^ 2 := by
  unfold rounds
  rw [show j ^ 4 = (j ^ 2) ^ 2 by ring, Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg _),Nat.ceil_natCast]

theorem radius_window {δ d H : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hH : 0 < H) :
    ∀ᶠ j : ℕ in atTop, ∀ β ∈ band j,
      Real.log β ≤ d * Real.sqrt (j ^ 4 : ℕ) ∧
      ((j ^ 4 : ℕ) : ℝ) ≤ Real.exp (δ * β) ∧
      cost δ H β (j ^ 4) ≤ Real.exp (- (j : ℝ) ^ 2) ∧
      Real.exp (- (j : ℝ) ^ 2) ≤ 1 / 4096 := by
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 4
    (Real.one_lt_exp_iff.mpr (mul_pos hδ speed_pos))
  filter_upwards [eventually_ge_atTop 120,
    (Aperanton.SparseWilson.grows hd).eventually (eventually_ge_atTop 1),
    (Aperanton.SparseWilson.grows (div_pos hδ hH)).eventually (eventually_ge_atTop 1),
    h₀.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with j hj hj₁ hj₂ hj₃ β hβ
  obtain ⟨hp,hu⟩ := band_bound hj hβ
  have hj₀ : 120 ≤ (j : ℝ) := by exact_mod_cast hj
  have hz : 1 ≤ (j : ℝ) := by linarith only [hj₀]
  refine ⟨?_,?_,?_,?_⟩
  · rw [show j ^ 4 = (j ^ 2) ^ 2 by ring, Nat.cast_pow,
      Real.sqrt_sq (Nat.cast_nonneg _),Nat.cast_pow]
    linarith only [mul_le_mul_of_nonneg_right hj₁ (Nat.cast_nonneg j),
      hu,Real.log_le_sub_one_of_pos hp,hj₀]
  · have hx := (div_lt_iff₀ (by positivity)).mp hj₃
    rw [one_mul,← Real.exp_nat_mul] at hx
    rw [Nat.cast_pow]
    exact hx.le.trans (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left (band_floor hβ) hδ.le]))
  · unfold cost
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_pow]
    have hl : (j : ℝ) ^ 2 ≤ j ^ 3 := pow_le_pow_right₀ hz (by decide)
    have h' : 0 ≤ δ / 2 * β * ↑(rounds (j ^ 4)) := by positivity
    linarith only [h',hl,mul_le_mul_of_nonneg_right hj₂
      (show (0 : ℝ) ≤ j ^ 3 by positivity)]
  · rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by
      nlinarith only [Real.add_one_le_exp ((j : ℝ) ^ 2),hj₀])

/-- A fixed positive first blocking strength for the fundamental representation. -/
def strength : ℝ := 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2)

theorem strength_pos : 0 < strength := by
  have hr : ((L₂).repDim : ℝ) = 2 := rfl
  unfold strength
  rw [hr]
  norm_num

/-- Relative control simultaneously at all centres of the cut torus.
The two decay counts are exact natural numbers. -/
def regular (l : ℕ) [NeZero l] (j : ℕ) (β : ℝ) (V : Link4D (side l) → G) : Prop :=
  ∀ (z : Site4D (side l)) (I R : ℕ), R ≤ j ^ 4 → 2 * I + j ^ 4 ≤ 2 * R →
    Relative L₂ strength β (doubled l) z I R (2 * j ^ 2 + 3) V ∧
    Pin L₂ strength β (doubled l) z I R (2 * j ^ 2) V

def admissible (l : ℕ) [NeZero l] (j : ℕ) (β : ℝ)
    (E : Set (Link4D (side l) → G)) : Prop :=
  IsClosed E ∧
  discarded (retainedWeight (M := side l) strength β (fine l)) (fun _ ↦ 1) E ≤
    Real.exp (- (j : ℝ) ^ 2) ∧
  Retains (space l) (l / 64 - 1) β (portion strength β Eᶜ) ∧
  ∀ V ∉ E, regular l j β V

theorem every_late_band (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ β ∈ band j, ∃ E, admissible (2 ^ j * M) j β E := by
  obtain ⟨δ,H,d,hδ,hH,hd,hfit⟩ := radius_mixing strength_pos (le_refl _)
    (8 / speed) (q := 2) (by decide)
  obtain ⟨b,hb⟩ := eventually_atTop.1 hfit
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 120,
    (Aperanton.SparseWilson.grows speed_pos).eventually (eventually_ge_atTop b),
    radius_window hδ hd hH] with j hM hj hspeed hw β hβ
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hw β hβ
  have hlo := hspeed.trans (band_floor hβ)
  have hn (i : Fin 4) : β ≤ fine (2 ^ j * M) i := by
    have hj' : (j : ℝ) ≤ fine (2 ^ j * M) i := by
      exact_mod_cast (side_bounds hj M i).1
    linarith only [hj',(band_bound hj hβ).2,Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨E,he,hex,hr⟩ := hb β hlo _ h₁ h₂ (doubled (2 ^ j * M))
    (fun i ↦ side (2 ^ j * M) i / 2) (even_side (by omega) M) hn (volume hj hM hβ)
  refine ⟨E,he,hex.trans h₃,pull_back _ _ _ _ he.measurableSet
    (hex.trans (h₃.trans h₄)),?_⟩
  intro V hv z I R hR hi
  simpa only [fourth_root_count] using hr V hv z I R hR hi

end Aperanton.TheRegularRetainedWilsonLawOnEveryLateCutSlab4D
