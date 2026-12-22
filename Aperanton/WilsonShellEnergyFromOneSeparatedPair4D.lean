/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
import Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
import Aperanton.TwoLoopMatchOfTheTwoPointFunctionFromAProfile4D
import Aperanton.AnnulusMeanSecondMomentBound4D

/-!
# Wilson shell energy seen by a separated pair of cubes

A bound on the full two-point function by a single conditional
second moment pays only one power of the energy. Work with the
ordinary Wilson expectation first, then restore the prescribed event.

A nonvanishing pair at a single physical separation supplies the
energy threshold uniformly in the inner radius. This property follows
from the two-loop matching clause. At any fixed sufficiently small
ending spacing the running energy has a positive lower bound
independent of the number of doublings.
-/

namespace Aperanton.WilsonShellEnergyFromOneSeparatedPair4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.TwoLoopMatchOfTheTwoPointFunctionFromAProfile4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.AnnulusMeanSecondMomentBound4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D
open Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
variable {M : ℕ} [NeZero M] {β r a ℓ : ℝ} {R : ℕ}

/-! ## Finite torus -/

/-- The actual lattice two-point function, with the normalization used
in the two-loop matching clause. -/
def pair (M : ℕ) [NeZero M] (β a : ℝ) (x : SpacetimeN 2) :=
  siteCorr chi β (cube4 M) a
    (rescaledCubeField (L₂).carrier (F₂.c_R⁻¹ * a⁻¹ ^ 4) β (cube4 M)) 2 x

def locations (M : ℕ) (a : ℝ) (x : SpacetimeN 2) (i : Fin 2) :=
  idxSite (cube4 M) (cellIdx a 2 x i)

theorem pair_scale (M : ℕ) [NeZero M] (β a : ℝ) (x : SpacetimeN 2) :
    pair M β a x = (F₂.c_R⁻¹ * a⁻¹ ^ 4) ^ 2 *
      ymExpect4D G₂ chi β (cube4 M) (fun U ↦ ∏ i : Fin 2,
        centred chi β (cube4 M) (plaqCubeCellField chi) (locations M a x i) U) := by
  let Z := F₂.c_R⁻¹ * a⁻¹ ^ 4
  let F := centred chi β (cube4 M) (plaqCubeCellField chi)
  change ymExpect4D G₂ chi β (cube4 M)
    (fun U ↦ ∏ i : Fin 2, (Z * F (locations M a x i) U)) = _
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact WilsonTimeSymmetries4D.ymExpect4D_const_mul G₂ chi β (cube4 M) _ _

/-- Disjoint conditioning regions replace both centred factors at once.
The annulus average costs at most the innermost projection squared. -/
theorem pair_raw (β a : ℝ) (x : SpacetimeN 2) (hR : 1 ≤ R)
    (hs : ∀ i j : Fin 2, i ≠ j →
      4 * R + 3 ≤ torusInfDist M (locations M a x i) (locations M a x j)) :
    |pair M β a x| ≤ (F₂.c_R⁻¹ * a⁻¹ ^ 4) ^ 2 *
      raw β (Set.univ : Set (Link4D (cube4 M) → G₂)) R := by
  have h := abs_ymExpect4D_centred_prod_le_annulus_moment G₂ cont β
    (by decide : 1 ≤ 2) hR hR (locations M a x) hs (plaqCubeCellField chi)
    (fun z ↦ continuous_plaqCubeCellField cont z) (plaqCubeCellField_shift chi)
    (plaqCubeCellField_local chi)
  simp only [sq_abs] at h
  rw [pair_scale, abs_mul, abs_of_nonneg (sq_nonneg _), ← raw_full]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (sq_nonneg _)
  simp_rw [shell_eq]
  exact ymExpect4D_sq_annulusCondCentred_le G₂ cont β hR 0
    (ψ := plaqCubeCellField chi) (continuous_plaqCubeCellField cont 0)

theorem raw_floor (β : ℝ) (ha : 0 < a) (x : SpacetimeN 2) (hR : 1 ≤ R)
    (hs : ∀ i j : Fin 2, i ≠ j →
      4 * R + 3 ≤ torusInfDist M (locations M a x i) (locations M a x j)) :
    16 * a ^ 8 * |pair M β a x| ≤
      raw β (Set.univ : Set (Link4D (cube4 M) → G₂)) R := by
  refine (mul_le_mul_of_nonneg_left (pair_raw β a x hR hs) (by positivity)).trans_eq ?_
  rw [four, ← mul_assoc, show 16 * a ^ 8 * ((4 : ℝ)⁻¹ * a⁻¹ ^ 4) ^ 2 = 1 by
    field_simp
    ring, one_mul]

/-! ## A fixed physical pair -/

def axis (r : ℝ) : SpacetimeN 2 := ![0, ![r,0,0,0]]

theorem axis_norm (hr : 0 < r) : euclidNorm4 (axis r 0 - axis r 1) = r := by
  have h : euclidNormSq4 (axis r 0 - axis r 1) = r ^ 2 := by
    rw [euclidNormSq4_eq]
    simp [axis]
  unfold euclidNorm4
  rw [h, Real.sqrt_sq hr.le]

theorem axis_shell (r : ℝ) : axis r ∈ offDiagShell4D 2 r := by
  intro i j hij
  rw [euclidNormSq4_eq]
  fin_cases i <;> fin_cases j <;> simp_all [axis]

theorem axis_ball (hr : 0 < r) {ρ : ℝ} (h : r ≤ ρ) : axis r ∈ ballN 2 ρ := by
  intro i
  rw [euclidNormSq4_eq]
  fin_cases i
  · simpa [axis] using sq_nonneg ρ
  · simpa [axis] using pow_le_pow_left₀ hr.le h 2

abbrev side (M j : ℕ) := twoLoopTorusSide M (fun i ↦ i) j
abbrev physical (M : ℕ) [NeZero M] (ℓ : ℝ) (b : ℕ → ℝ) (j : ℕ) (r : ℝ) :=
  pair (side M j) (b j) (twoLoopSpacing ℓ M j) (axis r)

theorem axis_separated (M : ℕ) [NeZero M] (hℓ : 0 < ℓ) (hr : 0 < r) :
    ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, (R : ℝ) * twoLoopSpacing ℓ M j ≤ r / 16 →
      ∀ i i' : Fin 2, i ≠ i' → 4 * R + 3 ≤ torusInfDist (side M j)
        (locations (side M j) (twoLoopSpacing ℓ M j) (axis r) i)
        (locations (side M j) (twoLoopSpacing ℓ M j) (axis r) i') := by
  have ha := twoLoopSpacing_properties hℓ (NeZero.pos M)
  have ht := ha.2.2.2
  have hIR := (twoLoopTorusSide_physical_ir hℓ (NeZero.pos M)
    (show Tendsto (fun i : ℕ ↦ i) atTop atTop from tendsto_id)).2
  have hz : Tendsto (fun i : ℕ ↦ ((1 : ℕ) : ℝ) * twoLoopSpacing ℓ M i) atTop (𝓝 0) := by
    simpa using ht
  have hd := eventually_siteNear4D_idxSite_cellIdx_disjoint_quarterBall
    (side M) (fun _ ↦ 1) (twoLoopSpacing ℓ M) ha.1 ht hz hIR 2 hr
  filter_upwards [hd,ht.eventually (Iic_mem_nhds (show 0 < r / 64 by positivity)),
    hIR.eventually (eventually_ge_atTop (4 * r))] with j hj hv hb
  intro R hR i i' hi
  have hp := ha.1 j
  have hsep := (hj (axis r) (axis_shell r) (axis_ball hr
    ((le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by linarith only [hb])))).2.2 i i' hi
  have hh := uvAnnulusRadius_bounds (r_loc := 1) hp hr (by
    rw [Nat.cast_one]
    have h' : twoLoopSpacing ℓ M j ≤ r / 64 := hv
    linarith)
  have hu : R ≤ uvAnnulusRadius r (twoLoopSpacing ℓ M j) := by
    refine Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ?_)
    linarith only [hR]
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hu) _) (hh.2.2.2.2.2 hsep)

/-- A single nonzero correlation is enough for the lower bounds below. -/
def PairFloor (M : ℕ) [NeZero M] (ℓ : ℝ) (b : ℕ → ℝ) : Prop :=
  ∃ ρ c : ℝ, 0 < ρ ∧ 0 < c ∧ ∀ᶠ j : ℕ in atTop, c ≤ |physical M ℓ b j ρ|

theorem model_lower {Λ c κ v : ℝ} (hc : 0 < c) (hr : 0 < r) (h : 1 < twoLoopLog κ Λ r)
    (hv : twoLoopMatchWeight κ Λ r * |v - twoLoopModelRadial c κ Λ r| ≤ c / 2) :
    c / 2 / twoLoopMatchWeight κ Λ r ≤ |v| := by
  have hp : 0 < twoLoopLog κ Λ r := zero_lt_one.trans h
  have hw : 0 < twoLoopMatchWeight κ Λ r := by
    unfold twoLoopMatchWeight
    positivity
  have he : twoLoopMatchWeight κ Λ r * twoLoopModelRadial c κ Λ r =
      c * twoLoopLog κ Λ r := by
    unfold twoLoopMatchWeight twoLoopModelRadial
    change r ^ 8 * |twoLoopLog κ Λ r| ^ 3 * (c / (r ^ 8 * twoLoopLog κ Λ r ^ 2)) = _
    rw [abs_of_pos hp]
    field_simp
  have ha := mul_le_mul_of_nonneg_left
    (neg_le_abs (v - twoLoopModelRadial c κ Λ r)) hw.le
  rw [div_le_iff₀ hw]
  linarith only [ha,hv,he,mul_lt_mul_of_pos_left h hc,
    mul_le_mul_of_nonneg_left (le_abs_self v) hw.le]

/-- The match is used only at one positive separation. -/
theorem match_pair {b : ℕ → ℝ}
    (h : WilsonTwoLoopTwoPointMatch L₂ ℓ M (fun j ↦ j) b) : PairFloor M ℓ b := by
  obtain ⟨Λ,hΛ,hm⟩ := h
  let c := cAFCube (L₂).repDim (killingRatio L₂) (simpleLieDim L₂)
  let κ := twoLoopRatio4D G₂ L₂
  have hc : 0 < c := cAFCube_pos L₂
  obtain ⟨r₀,hr₀,H⟩ := hm (c / 2) (half_pos hc)
  have ht := tendsto_log_inv_scale_nhdsGT hΛ
  obtain ⟨ρ,hρ,hρ',hl⟩ := ((show ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), 0 < ρ from
    self_mem_nhdsWithin).and ((show ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ρ < r₀ from
      nhdsWithin_le_nhds (Iio_mem_nhds hr₀)).and (ht.eventually_gt_atTop 1))).exists
  have hk : 1 < twoLoopLog κ Λ ρ := by
    have hp := Real.log_pos hl
    unfold κ twoLoopLog
    rw [twoLoopRatio4D_eq]
    linarith
  have hw : 0 < twoLoopMatchWeight κ Λ ρ := by
    have hp : 0 < twoLoopLog κ Λ ρ := zero_lt_one.trans hk
    unfold twoLoopMatchWeight
    positivity
  refine ⟨ρ, c / 2 / twoLoopMatchWeight κ Λ ρ, hρ, by positivity, ?_⟩
  filter_upwards [H ρ hρ hρ'.le (show 0 < ρ / 4 by positivity) (by linarith)] with j hj
  have h₀ : euclidNormSq4 (axis ρ 0) ≤ (ρ / 4) ^ 2 := by
    rw [euclidNormSq4_eq]
    simpa [axis] using sq_nonneg (ρ / 4)
  have h₁ : euclidNormSq4 (axis ρ 1 - ![ρ,0,0,0]) ≤ (ρ / 4) ^ 2 := by
    rw [euclidNormSq4_eq]
    simpa [axis] using sq_nonneg (ρ / 4)
  have hu := hj (axis ρ) h₀ h₁
  dsimp only at hu
  rw [axis_norm hρ] at hu
  exact model_lower hc hρ hk hu

/-! ## Removal of the exponential threshold -/

theorem spacing_eighth (M : ℕ) [NeZero M] (hℓ : 0 < ℓ) {j : ℕ}
    (hβ : slope F₂ * j ≤ β) (hm : (M : ℝ) / ℓ ≤ β) :
    Real.exp (-(168 * β)) ≤ twoLoopSpacing ℓ M j ^ 8 := by
  have hc : (2 : ℝ) ^ j ≤ Real.exp (20 * β) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ j), Real.log_pow, Real.exp_le_exp]
    linarith only [index_bound hβ,mul_le_mul_of_nonneg_left
      (show Real.log 2 ≤ 1 by linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg j)]
  have h : (twoLoopSpacing ℓ M j)⁻¹ ≤ Real.exp (21 * β) := by
    have hh : (M : ℝ) / ℓ ≤ Real.exp β := by linarith only [hm,Real.add_one_le_exp β]
    unfold twoLoopSpacing dyadicConfBase
    rw [inv_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]
    refine (mul_le_mul hc hh (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hu := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1 j
  have hp := pow_le_pow_left₀ (by positivity) h 8
  rw [inv_pow, ← Real.exp_nat_mul] at hp
  rw [Real.exp_neg, ← inv_inv (twoLoopSpacing ℓ M j ^ 8),
    inv_le_inv₀ (by positivity) (by positivity)]
  convert hp using 2
  push_cast
  ring

theorem enough_room (M : ℕ) [NeZero M] (hℓ : 0 < ℓ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, slope F₂ * j ≤ β →
      Real.exp (-(512 * β)) ≤ c * twoLoopSpacing ℓ M j ^ 8 := by
  have ht := SparseWilson.grows (slope_pos F₂)
  filter_upwards [ht.eventually (eventually_ge_atTop (M / ℓ)),
    ht.eventually (eventually_ge_atTop (1 / c))] with j hm hn
  intro β hb
  have hp := (one_div_pos.mpr hc).trans_le (hn.trans hb)
  have h : Real.exp (-(344 * β)) ≤ c := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _), mul_comm]
    refine (div_le_iff₀ hc).mp ?_
    linarith only [hn.trans hb,hp,Real.add_one_le_exp (344 * β)]
  rw [show -(512 * β) = -(344 * β) + -(168 * β) by ring, Real.exp_add]
  exact mul_le_mul h (spacing_eighth M hℓ hb (hm.trans hb)) (by positivity) hc.le

/-- Lower bound at every radius in a fixed physical window. The outer
radius defining the sparse restriction may vary independently. -/
theorem energy_floor (M : ℕ) [NeZero M] (hℓ : 0 < ℓ) {ε : ℝ} (he : 0 < ε)
    {b : ℕ → ℝ} (hb : ∀ i : ℕ, slope F₂ * i ≤ b i)
    (hp : PairFloor M ℓ b) :
    ∃ ρ c : ℝ, 0 < ρ ∧ 0 < c ∧ ∀ᶠ j : ℕ in atTop, ∀ R : ℕ,
      2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) * twoLoopSpacing ℓ M j ≤ ρ / 16 →
        Real.exp (-(512 * b j)) ≤ c * twoLoopSpacing ℓ M j ^ 8 ∧
        12 * (c * twoLoopSpacing ℓ M j ^ 8) ≤ amount (b j) (targetSet M ε j R) n := by
  obtain ⟨ρ,c,hρ,hc,h⟩ := hp
  refine ⟨ρ,c,hρ,hc,?_⟩
  filter_upwards [h,axis_separated M hℓ hρ,sparse_tail M he,target_mass M he,
    enough_room M hℓ hc] with j hj hs hq hm he'
  intro R hR n hn hv
  let S := targetSet M ε j R
  have hu := he' (b j) (hb j)
  refine ⟨hu,?_⟩
  have hp' : 0 < prob chi (b j) S := lt_of_lt_of_le (by norm_num) (hm _ (hb j) R hR)
  have hx := (abs_le.mp (raw_excision (b j) (target_open M ε j R) hp' hn)).2
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1 j
  have hl := (mul_le_mul_of_nonneg_left hj (show
    0 ≤ 16 * twoLoopSpacing ℓ M j ^ 8 by positivity)).trans (raw_floor (b j)
      ha (axis ρ) hn (hs n hv))
  have hβ := (mul_nonneg (slope_pos F₂).le (Nat.cast_nonneg j)).trans (hb j)
  have hq' := (hq _ (hb j) R hR).trans (Real.exp_le_exp.mpr
    (show -(1024 * b j) ≤ -(512 * b j) by linarith))
  unfold amount
  linarith only [hl,hx,hq',hu]

/-- Comparison directly with the sum in the product criterion. No test
on the size of a projection occurs here. -/
theorem match_uniform_change (M : ℕ) [NeZero M] (hℓ : 0 < ℓ) {ε : ℝ} (he : 0 < ε)
    (ha : 0 < a) (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2))
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {δ : ℕ → ℝ} (hδ : ∀ i, -faithfulOneLoopSlope F₂ ≤ δ i) (ht : Tendsto δ atTop (𝓝 0))
    (hp : WilsonTwoLoopTwoPointMatch L₂ ℓ M (fun j ↦ j)
      (faithfulTwoLoopBetaSchedule F₂ b₀ δ)) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ δ
    ∃ ρ d : ℝ, 0 < ρ ∧ 0 < d ∧ ∀ τ : ℝ, 0 < τ → ∀ᶠ j : ℕ in atTop,
      ∀ R : ℕ, 2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
      ∀ n : ℕ, (2 : ℝ) ^ n * twoLoopSpacing ℓ M j ≤ ρ / 16 →
      ∀ m ≤ n, Real.log (b j) ≤ d * Real.sqrt (2 ^ m) →
        ∑ k ∈ Finset.Ico m n,
          |loss (row M ε b j R) k - kept M ε a b j R k| ≤ τ := by
  intro b
  have hl (i : ℕ) : slope F₂ * i ≤ b i :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (schedule_lower hb hδ i)
  obtain ⟨ρ,c,hρ,hc,H⟩ := energy_floor M hℓ he hl (match_pair hp)
  obtain ⟨d,hd,K⟩ := uniform_change M he ha ha' hb hδ ht hℓ ρ
  refine ⟨ρ,d,hρ,hd,fun τ hτ ↦ ?_⟩
  filter_upwards [H,K τ hτ] with j hj hk
  intro R hR n hn m _ hm
  refine hk R hR n hn _ (fun k h ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp h).2) ?_
  intro k h
  obtain ⟨hmk,hkn⟩ := Finset.mem_Ico.mp h
  refine ⟨hm.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hmk)) hd.le),?_⟩
  have ha₀ := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1 j
  have ht' : (↑(2 ^ k : ℕ) : ℝ) * twoLoopSpacing ℓ M j ≤ ρ / 16 := by
    push_cast
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hkn.le) ha₀.le).trans hn
  obtain ⟨hv,hu⟩ := hj R hR (2 ^ k) (one_le_pow₀ (by decide)) ht'
  linarith only [hv,hu,Real.exp_pos (-(512 * b j))]

/-! ## The end of a physical chain -/

theorem unit_shift (M : ℕ) (ℓ : ℝ) (p n : ℕ) :
    (2 : ℝ) ^ n * twoLoopSpacing ℓ M (p + n) = twoLoopSpacing ℓ M p := by
  simp only [twoLoopSpacing,dyadicConfBase,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  rw [mul_comm ((2 : ℝ) ^ p),mul_assoc ((2 : ℝ) ^ n),← mul_div_assoc,
    mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]

theorem shifted_large (p : ℕ) {b : ℕ → ℝ} {A : ℝ} (hA : 1 ≤ A)
    (hu : ∀ j : ℕ, b j ≤ A * (j + 1 : ℝ)) :
    ∀ᶠ n : ℕ in atTop, 2 * b (p + n) < F₂.c_R⁻¹ * (↑(2 ^ n : ℕ) : ℝ) ^ 4 := by
  filter_upwards [eventually_ge_atTop p,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16 * A))] with n hn hh
  have hx : (n : ℝ) + 1 ≤ 2 ^ n := by
    exact_mod_cast (show n + 1 ≤ 2 ^ n from Nat.lt_two_pow_self)
  have hy : (↑(p + n) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
    exact_mod_cast (show p + n + 1 ≤ 2 * (n + 1) by omega)
  have h := (hu _).trans (mul_le_mul_of_nonneg_left hy (zero_le_one.trans hA))
  have hz := pow_le_pow_left₀ (by positivity) hx 2
  have ht := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 ^ n from one_le_pow₀ (by norm_num))
    (by decide : 2 ≤ 4)
  have hh' : 16 * A < (n : ℝ) + 1 := by linarith
  rw [four]
  push_cast
  linarith only [h,hz,ht,mul_lt_mul_of_pos_right hh' (by positivity : (0 : ℝ) < n + 1)]

theorem raw_le_row (M : ℕ) [NeZero M] (ε : ℝ) (b : ℕ → ℝ) (j R n : ℕ) :
    b (j - n) ^ 2 * (((2 : ℝ) ^ n) ^ 8 * amount (b j) (targetSet M ε j R) (2 ^ n)) ≤
      row M ε b j R n := by
  let S := targetSet M ε j R
  have hS := (target_open M ε j R).measurableSet
  have hp : prob chi (b j) S ≤ 1 := by
    linarith only [prob_compl cont (b j) hS, prob_nn (b j) Sᶜ]
  have hr : amount (b j) S (2 ^ n) ≤ raw (b j) S (2 ^ n) :=
    mul_le_of_le_one_left (raw_nonneg (b j) hS _) hp
  have hh := congrArg (b (j - n) ^ 2 * ·) (signal_factor cont (b j) (2 ^ n) S
    (cubeSource M j))
  push_cast at hh
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr
    (by positivity)) (sq_nonneg _)) (le_of_eq hh.symm)

/-- Every sufficiently small fixed physical spacing supplies a
strictly positive lower bound independent of the number of doublings.
The outer event is the actual annulus event at radius 2ⁿ. -/
theorem physical_floor (M : ℕ) [NeZero M] (hℓ : 0 < ℓ) {ε : ℝ} (he : 0 < ε)
    {b : ℕ → ℝ} {A : ℝ} (hA : 1 ≤ A) (hl : ∀ i : ℕ, slope F₂ * (i + 1 : ℝ) ≤ b i)
    (hu : ∀ i : ℕ, b i ≤ A * (i + 1 : ℝ)) (hp : PairFloor M ℓ b) :
    ∀ᶠ p : ℕ in atTop, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ row M ε b (p + n) (2 ^ n) n := by
  have hb (i : ℕ) : slope F₂ * i ≤ b i :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (hl i)
  obtain ⟨ρ,c,hρ,hc,H⟩ := energy_floor M hℓ he hb hp
  have ha := twoLoopSpacing_properties hℓ (NeZero.pos M)
  filter_upwards [ha.2.2.2.eventually (Iic_mem_nhds (show 0 < ρ / 16 by positivity))]
    with p h
  have h₀ := ha.1 p
  have h₁ : 0 < b p := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl p)
  refine ⟨b p ^ 2 * (12 * (c * twoLoopSpacing ℓ M p ^ 8)), by positivity, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat p).eventually H, shifted_large p hA hu] with n hh hR
  have hs : (↑(2 ^ n : ℕ) : ℝ) * twoLoopSpacing ℓ M (p + n) ≤ ρ / 16 := by
    push_cast
    rw [unit_shift]
    exact h
  rw [Nat.add_comm n p] at hh
  have hv := (hh (2 ^ n) hR (2 ^ n) (one_le_pow₀ (by decide)) hs).2
  refine le_trans ?_ (raw_le_row M ε b (p + n) (2 ^ n) n)
  rw [Nat.add_sub_cancel, ← unit_shift M ℓ p n, mul_pow]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_left hv (by positivity))) (sq_nonneg _)
  exact le_of_eq (by ring)

end
end Aperanton.WilsonShellEnergyFromOneSeparatedPair4D
