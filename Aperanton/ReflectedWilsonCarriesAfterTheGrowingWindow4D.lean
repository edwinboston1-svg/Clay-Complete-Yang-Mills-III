/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.SignedWilsonPairsAcrossAGrowingNumberOfRungs4D
import Aperanton.CarriesOfTheThreeTowerPairsOfSU2FromStepsAtInfinitelyManyLevels4D

/-!
# The two reflected Wilson carries after a growing initial interval

An unconditional summable relative step estimate on all covered steps, with
a common growing depth on the two-loop schedule. The implication for the
full frequent step and carry predicates needs Suffix. Its proof does not
assume that the initial negative sign persists outside the window.
-/

namespace Aperanton.ReflectedWilsonCarriesAfterTheGrowingWindow4D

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
open Aperanton.TowerPairRungStepsAtInfinitelyManyLevels (PairRungStepsFrequently)
open Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D
  (carry_of_steps tendsto_exp_sub_one)

set_option autoImplicit false
noncomputable section

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "c₁" => oneLoopBetaSlope4D SU2Group L₂
local notation "coupling" => twoLoopBetaSchedule SU2Group L₂

/-- The starting width and the guaranteed number of subsequent steps both diverge.
The choices are independent of the insertions. -/
theorem common_depth {β : ℕ → ℝ} (hb : Tendsto β atTop atTop)
    (M : ℕ) [NeZero M] (K : ℕ → ℕ) :
    ∃ w : ℕ → ℕ, Tendsto w atTop atTop ∧ ∀ᶠ j in atTop,
      prefixFits (twoLoopTorusSide M K) β j (w j) (w j) := by
  classical
  let P (j n : ℕ) := prefixFits (twoLoopTorusSide M K) β j n n
  have h (n : ℕ) : ∀ᶠ j in atTop, n ≤ j ∧ P j n := by
    let r := 16*radius n n
    obtain ⟨B,hB⟩ := eventually_atTop.mp (hb.eventually_ge_atTop ((r:ℝ)^300))
    filter_upwards [eventually_ge_atTop n, eventually_ge_atTop B,
      eventually_ge_atTop (16*r^36)] with j hj h₀ h₁
    refine ⟨hj, ?_⟩
    intro i hi
    have h₂ : 16 * radius n i ≤ r :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hi)))
    have h₃ : j+i ≤ twoLoopTorusSide M K (j+i) := by
      unfold twoLoopTorusSide dyadicConfBase
      exact Nat.lt_two_pow_self.le.trans
        ((Nat.le_mul_of_pos_right _ (NeZero.pos M)).trans
          ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by decide))))
    exact ⟨(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)).trans
      (h₁.trans ((Nat.le_add_right j i).trans h₃)),
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h₂) _).trans (hB _ (by omega))⟩
  refine ⟨fun j ↦ Nat.findGreatest (P j) j, tendsto_atTop.2 (fun n ↦ ?_), ?_⟩
  · filter_upwards [h n] with j hj
    exact Nat.le_findGreatest (P := P j) hj.1 hj.2
  · filter_upwards [h 1] with j hj
    exact Nat.findGreatest_spec (P := P j) hj.1 hj.2

def start (w : ℕ → ℕ) (j : ℕ) := 128*w j+1

def selected (o : Channel) (a : ℕ → ℝ) (w : ℕ → ℕ) (j : ℕ) (x : SpacetimeN 2) :=
  shell (w j) (cellGap (a j) x) ∧ cone o (cellGap (a j) x)

def covered (side : ℕ → ℕ) (β : ℕ → ℝ) (w : ℕ → ℕ) (j m : ℕ) :=
  prefixFits side β j (w j) (m-j+1)

def PrefixEstimate (o : Channel) (S : ℕ → SpacetimeN 2 → ℝ) (a : ℕ → ℝ)
    (side : ℕ → ℕ) (β : ℕ → ℝ) (w : ℕ → ℕ) : Prop :=
  ∃ (cost : ℕ → ℕ → ℝ) (budget : ℕ → ℝ), Tendsto budget atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, (∀ m, 0 ≤ cost j m) ∧
      (∀ n, ∑ m ∈ Finset.Ico j n, cost j m ≤ budget j) ∧
      (∀ m, j ≤ m → covered side β w j m → ∀ x, selected o a w j x →
        S m x < 0 ∧ |S (m+1) x - S m x| ≤ cost j m * |S m x|)

theorem genuine_prefix (o : Channel) {b : ℝ} {e : ℕ → ℝ}
    (hb : 2 * c₁ ≤ b) (hl : ∀ n, -c₁ ≤ e n) (he : Tendsto e atTop (𝓝 0))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) [NeZero M] (K : ℕ → ℕ) {w : ℕ → ℕ}
    (hw : Tendsto w atTop atTop) :
    PrefixEstimate o (physical o ℓ M K (coupling b e)) (twoLoopSpacing ℓ M)
      (twoLoopTorusSide M K) (coupling b e) w := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (schedule_step hb hl he)
  have hc := (oneLoopSlope_and_dyadicStep_pos SU2Group L₂).1
  have hp := (twoLoopBetaSchedule_pos_and_tendsto_atTop SU2Group L₂ hb hl).2.1
  obtain ⟨T,D,hD,hT⟩ := growing_steps o hp (by positivity : 0 ≤ 4*c₁) hJ
  have hW : Tendsto (fun j ↦ 128*w j) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ by omega) hw
  have hσ := (decay_limit.comp hW).const_mul (4*D)
  rw [mul_zero] at hσ
  refine ⟨fun j m ↦ D * decay (radius (w j) (m-j)),_,hσ,?_⟩
  filter_upwards [eventually_ge_atTop J, hw.eventually_ge_atTop 1, hW.eventually_ge_atTop T]
    with j hj hwj ht
  refine ⟨fun m ↦ mul_nonneg hD.le (decay_pos (radius_pos hwj _)).le,?_,?_⟩
  · intro n
    rw [Finset.sum_Ico_eq_sum_range, ← Finset.mul_sum]
    simp only [Nat.add_sub_cancel_left,Function.comp_apply]
    linarith only [mul_le_mul_of_nonneg_left (radii_sum hwj (n-j)) hD.le]
  · intro m hm hf x hx
    have h := hT hℓ (M := M) K j (w j) (m-j+1) hj hwj ht hf x hx.1 hx.2
      (m-j) (Nat.lt_succ_self _)
    rwa [Nat.add_sub_of_le hm] at h

/-- No estimate is requested on a step that the power-window proof already covers. -/
def Suffix (o : Channel) (S : ℕ → SpacetimeN 2 → ℝ) (a : ℕ → ℝ)
    (side : ℕ → ℕ) (β : ℕ → ℝ) (w : ℕ → ℕ) : Prop :=
  ∃ (e : ℕ → ℕ → ℝ) (σ : ℕ → ℝ), Tendsto σ atTop (𝓝 0) ∧
    ∃ᶠ j in atTop, (∀ m, j ≤ m → 0 ≤ e j m) ∧
      (∀ n, ∑ m ∈ Finset.Ico j n, e j m ≤ σ j) ∧
      (∀ m, j ≤ m → ¬covered side β w j m → ∀ x, selected o a w j x →
        |S (m+1) x - S m x| ≤ e j m * |S m x|)

theorem splice {o : Channel} {S : ℕ → SpacetimeN 2 → ℝ} {a β : ℕ → ℝ} {side w : ℕ → ℕ}
    (hw : Tendsto w atTop atTop) (hf : ∀ᶠ j in atTop, prefixFits side β j (w j) (w j))
    (hp : PrefixEstimate o S a side β w) (hs : Suffix o S a side β w) :
    PairRungStepsFrequently S a side β (cone o) ∧ PairCarry (1/2) S a side β (cone o) := by
  obtain ⟨p,b,hb,hp⟩ := hp
  obtain ⟨e,σ,hσ,hs⟩ := hs
  have h₀ : Tendsto (start w) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ by unfold start; omega) hw
  have h₁ : ∀ᶠ j in atTop, (16 * start w j ^ 36 ≤ side j ∧ (start w j:ℝ)^300 ≤ β j) ∧
      ∀ x, selected o a w j x → S j x < 0 := by
    filter_upwards [hf, hp, hw.eventually_ge_atTop 1] with j hj hpj hwj
    have hm := hj 0 (Nat.zero_le _)
    have ht : start w j ≤ 16 * radius (w j) 0 := by
      simp only [start,radius,pow_zero,one_mul]
      omega
    have hcov : covered side β w j j := fun i hi ↦ hj i (by omega)
    exact ⟨⟨(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)).trans hm.1,
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ht) _).trans hm.2⟩,
      fun x hx ↦ (hpj.2.2 j le_rfl hcov x hx).1⟩
  let c (j m : ℕ) := p j m + e j m
  let s (j : ℕ) := b j + σ j
  have ht : Tendsto s atTop (𝓝 0) := by simpa only [add_zero] using hb.add hσ
  have h₂ : ∃ᶠ j in atTop, (∀ m, j ≤ m → 0 ≤ c j m) ∧
      (∀ n, ∑ m ∈ Finset.Ico j n, c j m ≤ s j) ∧
      (∀ m, j ≤ m → ∀ x, selected o a w j x →
        |S (m+1) x - S m x| ≤ c j m * |S m x|) := by
    refine (hs.and_eventually hp).mono ?_
    rintro j ⟨⟨he,he',he''⟩,hn,hb',hp'⟩
    refine ⟨fun m hm ↦ add_nonneg (hn m) (he m hm),?_,?_⟩
    · intro n
      unfold c
      rw [Finset.sum_add_distrib]
      exact add_le_add (hb' n) (he' n)
    · intro m hm x hx
      by_cases h : covered side β w j m
      · exact (hp' m hm h x hx).2.trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (he m hm)) (abs_nonneg _))
      · exact (he'' m hm h x hx).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hn m)) (abs_nonneg _))
  constructor
  · refine ⟨start w,c,s,h₀,h₁.mono (fun _ h ↦ h.1.1),h₁.mono (fun _ h ↦ h.1.2),ht,?_⟩
    exact h₂.mono fun _ h ↦ ⟨h.1,h.2.1,fun m hm x hx hy hz ↦ h.2.2 m hm x ⟨⟨hx,hy⟩,hz⟩⟩
  intro T
  obtain ⟨j,⟨hc,hs',hstep⟩,hT,⟨⟨hn,hβ⟩,hneg⟩,hη⟩ :=
    (h₂.and_eventually ((h₀.eventually_ge_atTop T).and
      (h₁.and ((tendsto_exp_sub_one ht).eventually
        (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))))).exists
  refine ⟨j,start w j,hT,hn,hβ,eventually_atTop.mpr ⟨j,?_⟩⟩
  intro m hm x hx hy hz
  have hsel : selected o a w j x := ⟨⟨hx,hy⟩,hz⟩
  have h := carry_of_steps (S := S) (W := selected o a w j) hc hs' hstep m hm x hsel
  have hu := hneg x hsel
  rw [abs_of_neg hu] at h
  linarith only [(abs_le.mp h).2, mul_le_mul_of_nonneg_right hη.le (neg_nonneg.mpr hu.le)]

theorem two_original_pairs {b : ℝ} {e : ℕ → ℝ}
    (hb : 2 * c₁ ≤ b) (hl : ∀ n, -c₁ ≤ e n) (he : Tendsto e atTop (𝓝 0))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) [NeZero M] (K : ℕ → ℕ) :
    ∃ w : ℕ → ℕ, Tendsto w atTop atTop ∧
      (∀ᶠ j in atTop, prefixFits (twoLoopTorusSide M K) (coupling b e) j (w j) (w j)) ∧
      ∀ o : Channel,
        let S := physical o ℓ M K (coupling b e)
        let a := twoLoopSpacing ℓ M
        let N := twoLoopTorusSide M K
        let β := coupling b e
        PrefixEstimate o S a N β w ∧
        (Suffix o S a N β w →
          PairRungStepsFrequently S a N β (cone o) ∧ PairCarry (1/2) S a N β (cone o)) := by
  obtain ⟨w,hw,hf⟩ := common_depth
    (twoLoopBetaSchedule_pos_and_tendsto_atTop SU2Group L₂ hb hl).2.2 M K
  refine ⟨w,hw,hf,fun o ↦ ?_⟩
  have h := genuine_prefix o hb hl he hℓ M K hw
  exact ⟨h,splice hw hf h⟩

end
end Aperanton.ReflectedWilsonCarriesAfterTheGrowingWindow4D
