/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D

/-!
# Unconditional 4D Plaquette-Animal Peierls Discharge, Side-After-`B` (`§9CE`) Cumulant Welds,
# One-Loop `O(1 / β)` Self-Resetting Slack, and Post-Bulk + Stride-5 Synthesis
# (`Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D`, `SLRP1`–`SLRP4`)

`W = 0`: pigeonhole over 24 transverse plaquette classes, `x^p exp(-c x) ≤ p! / c^p`, Duhamel
mean-value bounds, and strong induction are classical; what is earned here is the concrete 4D
lattice-animal Peierls discharge on `boxHalf4D (2 * m)` and `boxFull4D (2 * m)`, its `§9CE`
side-after-`0 < B` weld into `CSKP1b`, the `O(1 / β)` one-loop self-resetting slack reductions
(`≤ 7 / 720` and `≤ 131 / 6300`), and the finite post-bulk window + high-`β` stride-5 split into
`hcold_sc`, `(UNB)`, and `J2`.

## Summary of Results (`#156`, `#169` Item 7, & `#187` / `§9CE`, `SLRP1`–`SLRP4`)

1. **`SLRP1` (`roughPlaqAnimalEvent4D`, `slrpPeierlsBetaMin`,
   `peierls_plaqAnimal_and_summedCluster_exp_le_evenBox`,
   `KlineSmallFieldCubeCumulantWithAnimalsSideAfterHyp`,
   `KlinePureDiameter2SymanzikCumulantSideAfterHyp`,
   `unboundedCold_of_smallFieldCubeCumulant_sideAfter`):**
   - Proves unconditionally (`0` open hypotheses) across all 4-even-side tori `N μ = 2 * n μ`
     (including `boxHalf4D (2 * m)` and `boxFull4D (2 * m)`) and all 20 compact simple Lie
     families that every rough-plaquette animal `S` of size `≥ k` satisfies
     `K_anim ^ k * ymExpect4D G F.wilsonPlaq β N ((roughPlaqAnimalEvent4D F ε₀ S).indicator 1) ≤
      exp(-((ε₀ / 48) * β * k))` for `β ≥ slrpPeierlsBetaMin d ε₀ K_anim`.
   - Quantifies `L_half` strictly **after** `0 < B` (`∀ {B : ℝ}, 0 < B → ∃ L_half, ...`, `§9CE`-
     safe) and discharges `c_KP = ε₀ / 48 > 0` directly into `CSKP1b`
     (`KlineLocalCubeVarianceAndPeierlsSideAfterHyp`, `KlineCoarseSymanzikKPMatchSideAfterHyp`,
     and `UnboundedCold`).
2. **`SLRP2` (`duhamel_oneLoop_singleCube_to_reset_slack_le`, `OneLoopSelfResettingStepHyp`,
   `selfResettingSystem_and_unboundedCold_of_oneLoopStep`):**
   - Combines `CSKP1a` with `CSKP2` to prove that one-loop `O(1 / β)` accuracy `C_stride / β`
     (`0` two-loop summability needed) meets the `7 / 720` self-resetting bar above
     `max 1 ((720 / 7) * C_stride)` (and the `131 / 6300` `32 ×` `carrier_far` bar above
     `max 1 ((6300 / 131) * C_stride)`), constructing `SelfResettingStepUNBSystem` and `(UNB)`.
3. **`SLRP3` (`PostBulkWindowAndHighBetaStride5Hyp`,
   `hcold_and_clayComplete_of_postBulkWindow_and_highBetaStride5`):**
   - Splits stride-5 two-loop coldness into `(a)` finite post-bulk rungs `m < m_reset + 5`
     (discharged simultaneously on `32 * M₀` from single-side `M₀` compact-window coldness via
     `carrier_far`) and `(b)` high-`β` (`q ≥ m_reset`, `β_sc q ≥ β_reset`) one-loop
     `C_stride / β_sc q` stride-5 reset, welding into `hcold_sc`, `(UNB)`, and `J2`.
4. **`SLRP4` (`slrp_su2_su3_so3_peierls_reset_and_foils`):**
   Unconditional `Rule 15.6` verification across `SUNGroup 2`, `#P1 SUNGroup 3`, and `SONGroup 3` /
   `so3AdjointPlaq`, paired with `ε₀ = 0`, `c_KP = 0`, and `β = 0` (`ymExpect4D ≥ 1 / 2`) foils.

## What this file does not prove

* `KlineSmallFieldCubeCumulantWithAnimalsSideAfterHyp`,
  `KlinePureDiameter2SymanzikCumulantSideAfterHyp`, `OneLoopSelfResettingStepHyp`, and
  `PostBulkWindowAndHighBetaStride5Hyp` remain conditional hypotheses. Per `§9CE.A.4` (`§9BH`) and
  `§9CE.B.8`, side-after-`B` coarse matching lies between cold boxes at two bars at the same
  coupling (it does not shorten `(UNB)`), and the stride-5 step bounds `1 / 16`-side boxes at bar
  `1 / 45` on the same schedule (not weaker than `hcold_sc`).
* `(UNB)` is not proved; `hcold_sc` is not proved; `hoffB` is not proved; `hseq` and `hmgf` are not
  proved; and the four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.UnboundedCold
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SwapDefectEnlargement
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.KlineBlockStepToGradedKPDressedEntrance4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D
open Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D
open Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D

noncomputable section

/-! ## Section 1 (`SLRP1`): Unconditional 4D Plaquette-Animal Peierls & Side-After-`0 < B` Welds -/

/-- Event that every plaquette `p ∈ S` has trace deficit `(d : ℝ) - F.wilsonPlaq U_p ≥ ε₀`. -/
def roughPlaqAnimalEvent4D
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {N : Fin 4 → ℕ} (ε₀ : ℝ) (S : Finset (Plaquette4D N)) :
    Set (Link4D N → G) :=
  {U | ∀ p ∈ S, ε₀ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)}

/-- Explicit closed-form Peierls coupling threshold ensuring `K_anim ^ k` animal entropy is
cancelled with `exp(-((ε₀ / 48) * β * k))` decay remaining (`p = d * d * 16`). -/
def slrpPeierlsBetaMin (d : ℕ) (ε₀ K_anim : ℝ) : ℝ :=
  max 1 ((4 / ε₀) * Real.log
    ((max 0 (carrierRateConst d) + 1) *
      (((Nat.factorial (d * d * 16) : ℝ) / (ε₀ / 4) ^ (d * d * 16)) + 1) *
      (max 1 K_anim) ^ 24))

private lemma carrierRateConst_nonneg (d : ℕ) : 0 ≤ carrierRateConst d := by
  unfold carrierRateConst
  positivity

private lemma measurableSet_roughPlaqAnimalEvent4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ε₀ : ℝ) (S : Finset (Plaquette4D N)) :
    MeasurableSet (roughPlaqAnimalEvent4D F ε₀ S) := by
  have heq : roughPlaqAnimalEvent4D F ε₀ S =
      ⋂ p ∈ (S : Set (Plaquette4D N)),
        {U : Link4D N → G | ε₀ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)} := by
    ext U; simp [roughPlaqAnimalEvent4D]
  rw [heq]
  refine (isClosed_biInter fun p _ ↦ ?_).measurableSet
  exact isClosed_le continuous_const
    (continuous_const.sub ((continuous_charPlaq G F.rep).comp (continuous_plaquetteHolonomy4D G p)))

private lemma exists_plaqClass24_card_ge {N : Fin 4 → ℕ} (S : Finset (Plaquette4D N)) :
    ∃ cls : PlaqClass24,
      S.card ≤ 24 * (S.filter (fun p ↦ plaqTransverseClass p = cls)).card := by
  have hpart : S.card =
      ∑ cls : PlaqClass24, (S.filter (fun p ↦ plaqTransverseClass p = cls)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      exact hne (h1.symm.trans h2)
  have hcard24 : Fintype.card PlaqClass24 = 24 := by decide
  by_contra hall
  have hlt : ∀ cls ∈ (Finset.univ : Finset PlaqClass24),
      24 * (S.filter (fun p ↦ plaqTransverseClass p = cls)).card < S.card := fun cls _ ↦
    not_le.mp fun hle ↦ hall ⟨cls, hle⟩
  have hne : (Finset.univ : Finset PlaqClass24).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, hcard24]; decide)
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hlt
  rw [← Finset.mul_sum, ← hpart, Finset.sum_const, Finset.card_univ, hcard24, smul_eq_mul]
    at hsum_lt
  exact (lt_irrefl _) hsum_lt

private lemma pow_mul_exp_neg_quarter_le (p : ℕ) {ε₀ β : ℝ} (hε₀ : 0 < ε₀) (hβ0 : 0 ≤ β) :
    β ^ p * Real.exp (-((ε₀ / 4) * β)) ≤
      (Nat.factorial p : ℝ) / (ε₀ / 4) ^ p := by
  have hc : 0 < ε₀ / 4 := by linarith
  have hcp_pos : 0 < (ε₀ / 4) ^ p := pow_pos hc p
  have hexp := Real.pow_div_factorial_le_exp ((ε₀ / 4) * β) (mul_nonneg hc.le hβ0) p
  rw [mul_pow] at hexp
  have hm := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-((ε₀ / 4) * β))).le
  have hexp_one : Real.exp ((ε₀ / 4) * β) * Real.exp (-((ε₀ / 4) * β)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hexp_one, div_mul_eq_mul_div] at hm
  have hfac_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hm2 := (div_le_iff₀ hfac_pos).mp hm
  rw [one_mul] at hm2
  rw [le_div_iff₀' hcp_pos]
  have hassoc : (ε₀ / 4) ^ p * (β ^ p * Real.exp (-((ε₀ / 4) * β))) =
      (ε₀ / 4) ^ p * β ^ p * Real.exp (-((ε₀ / 4) * β)) := by ring
  linarith

private lemma slrp_peierls_rate_base_le (d : ℕ) {ε₀ K_anim β : ℝ}
    (hε₀ : 0 < ε₀) (hK : 1 ≤ K_anim) (hβ : slrpPeierlsBetaMin d ε₀ K_anim ≤ β) :
    1 ≤ β ∧
    K_anim ^ 24 * (carrierRateConst d * β ^ (d * d * 16) * Real.exp (-(β * (ε₀ / 2)))) ≤ 1 := by
  have hβ1 : 1 ≤ β := (le_max_left 1 _).trans hβ
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ1
  set p : ℕ := d * d * 16
  set A₁ : ℝ := max 0 (carrierRateConst d) + 1
  set A₂ : ℝ := ((Nat.factorial p : ℝ) / (ε₀ / 4) ^ p) + 1
  set A₃ : ℝ := (max 1 K_anim) ^ 24
  set M_p : ℝ := A₁ * A₂ * A₃
  have hA1_ge1 : 1 ≤ A₁ := by dsimp only [A₁]; linarith [le_max_left (0 : ℝ) (carrierRateConst d)]
  have hA2_ge1 : 1 ≤ A₂ := by
    dsimp only [A₂]
    have hnn : 0 ≤ (Nat.factorial p : ℝ) / (ε₀ / 4) ^ p := by positivity
    linarith
  have hK_eq : max 1 K_anim = K_anim := max_eq_right hK
  have hA3_ge1 : 1 ≤ A₃ := by dsimp only [A₃]; rw [hK_eq]; exact one_le_pow₀ hK
  have hMp_pos : 0 < M_p := by dsimp only [M_p]; positivity
  have hlog_le : (4 / ε₀) * Real.log M_p ≤ β := (le_max_right 1 _).trans hβ
  have hlog_mul : Real.log M_p ≤ (ε₀ / 4) * β := by
    have h4ε : 0 < 4 / ε₀ := by positivity
    have hd : Real.log M_p ≤ β / (4 / ε₀) := (le_div_iff₀' h4ε).mpr hlog_le
    have heq : β / (4 / ε₀) = (ε₀ / 4) * β := by field_simp [hε₀.ne']
    rwa [heq] at hd
  have hexp_q2 : Real.exp (-((ε₀ / 4) * β)) ≤ M_p⁻¹ := by
    set E_q : ℝ := Real.exp (-((ε₀ / 4) * β))
    have h1 : -((ε₀ / 4) * β) ≤ -Real.log M_p := by linarith
    have h2 : E_q ≤ Real.exp (-Real.log M_p) := Real.exp_le_exp.mpr h1
    rwa [Real.exp_neg, Real.exp_log hMp_pos] at h2
  have hexp_q1 : β ^ p * Real.exp (-((ε₀ / 4) * β)) ≤ A₂ := by
    have h := pow_mul_exp_neg_quarter_le p hε₀ hβ0
    dsimp only [A₂]
    linarith
  have hcr_le : carrierRateConst d ≤ A₁ := by
    dsimp only [A₁]; linarith [le_max_right (0 : ℝ) (carrierRateConst d)]
  have hcr_nn : 0 ≤ carrierRateConst d := carrierRateConst_nonneg d
  refine ⟨hβ1, ?_⟩
  have hsplit : Real.exp (-(β * (ε₀ / 2))) =
      Real.exp (-((ε₀ / 4) * β)) * Real.exp (-((ε₀ / 4) * β)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have hlhs : K_anim ^ 24 * (carrierRateConst d * β ^ p *
      (Real.exp (-((ε₀ / 4) * β)) * Real.exp (-((ε₀ / 4) * β)))) =
      K_anim ^ 24 * carrierRateConst d * (β ^ p * Real.exp (-((ε₀ / 4) * β))) *
        Real.exp (-((ε₀ / 4) * β)) := by ring
  rw [hlhs]
  have hprod1 : K_anim ^ 24 * carrierRateConst d ≤ A₃ * A₁ := by
    dsimp only [A₃]; rw [hK_eq]
    exact mul_le_mul_of_nonneg_left hcr_le (by positivity)
  have hprod2 : K_anim ^ 24 * carrierRateConst d *
      (β ^ p * Real.exp (-((ε₀ / 4) * β))) ≤ A₃ * A₁ * A₂ :=
    mul_le_mul hprod1 hexp_q1 (by positivity) (by positivity)
  have hprod3 : K_anim ^ 24 * carrierRateConst d *
      (β ^ p * Real.exp (-((ε₀ / 4) * β))) * Real.exp (-((ε₀ / 4) * β)) ≤
      (A₃ * A₁ * A₂) * M_p⁻¹ :=
    mul_le_mul hprod2 hexp_q2 (Real.exp_pos _).le (by positivity)
  have hcancel : (A₃ * A₁ * A₂) * M_p⁻¹ = 1 := by
    have heqM : A₃ * A₁ * A₂ = M_p := by dsimp only [M_p]; ring
    rw [heqM, mul_inv_cancel₀ hMp_pos.ne']
  rwa [hcancel] at hprod3

/-- **`SLRP1a` (`peierls_plaqAnimal_and_summedCluster_exp_le_evenBox`, `0` open hypotheses).**
Unconditional 4D 24-class checkerboard Peierls bound across all 4-even-side tori `N μ = 2 * n μ`:
1. Every `S : Finset (Plaquette4D N)` contains a monochromatic `PlaqClass24` subset of size
   `≥ S.card / 24` (`S.card ≤ 24 * J.card`);
2. For every `FaithfulGaugeCarrier G d`, `0 < ε₀`, `1 ≤ K_anim`, `β ≥ slrpPeierlsBetaMin d ε₀
   K_anim`, and `k ≤ S.card`:
   `K_anim ^ k * ymExpect4D G F.wilsonPlaq β N ((roughPlaqAnimalEvent4D F ε₀ S).indicator 1) ≤
    exp(-((ε₀ / 48) * β * k))` (in particular on both `boxHalf4D (2 * m)` and `boxFull4D (2 * m)`);
3. Summed over any animal family `animals` with `(animals.card : ℝ) ≤ M_0 * K_anim ^ k` (`0 ≤ M_0`,
   `∀ S ∈ animals, k ≤ S.card`), the expected animal count is `≤ M_0 * exp(-((ε₀ / 48) * β * k))`;
4. Holds across `(G_F, FC_F)` and its `[SimplyConnectedSpace]` universal cover for all 20
   `CompactSimpleGaugeFamily` tags. -/
theorem peierls_plaqAnimal_and_summedCluster_exp_le_evenBox :
    (∀ {N : Fin 4 → ℕ} (S : Finset (Plaquette4D N)),
      ∃ cls : PlaqClass24,
        S.card ≤ 24 * (S.filter (fun p ↦ plaqTransverseClass p = cls)).card) ∧
    (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d : ℕ} (F : FaithfulGaugeCarrier G d)
      {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {ε₀ K_anim β : ℝ}, 0 < ε₀ → 1 ≤ K_anim → slrpPeierlsBetaMin d ε₀ K_anim ≤ β →
      ∀ {k : ℕ} (S : Finset (Plaquette4D N)), k ≤ S.card →
        K_anim ^ k * ymExpect4D G F.wilsonPlaq β N
            ((roughPlaqAnimalEvent4D F ε₀ S).indicator fun _ ↦ (1 : ℝ)) ≤
          Real.exp (-((ε₀ / 48) * β * (k : ℝ)))) ∧
    (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d : ℕ} (F : FaithfulGaugeCarrier G d)
      {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {ε₀ K_anim M_0 β : ℝ}, 0 < ε₀ → 1 ≤ K_anim → 0 ≤ M_0 →
        slrpPeierlsBetaMin d ε₀ K_anim ≤ β →
      ∀ {k : ℕ} (animals : Finset (Finset (Plaquette4D N))),
        (animals.card : ℝ) ≤ M_0 * K_anim ^ k →
        (∀ S ∈ animals, k ≤ S.card) →
        ymExpect4D G F.wilsonPlaq β N
            (fun U ↦ ∑ S ∈ animals,
              (roughPlaqAnimalEvent4D F ε₀ S).indicator (fun _ ↦ (1 : ℝ)) U) ≤
          M_0 * Real.exp (-((ε₀ / 48) * β * (k : ℝ)))) ∧
    (∀ (tag : CompactSimpleGaugeFamily),
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (FC_F : FaithfulGaugeCarrier G_F tag.faithfulRepDim)
        (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
        (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
        (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
        (π : G_sc →* G_F),
        Continuous π ∧ Function.Surjective π ∧
        ∀ (m : ℕ) [NeZero m] {ε₀ K_anim β : ℝ},
          0 < ε₀ → 1 ≤ K_anim → slrpPeierlsBetaMin tag.faithfulRepDim ε₀ K_anim ≤ β →
          ∀ {k : ℕ} (S_h : Finset (Plaquette4D (boxHalf4D (2 * m))))
            (S_f : Finset (Plaquette4D (boxFull4D (2 * m)))),
            k ≤ S_h.card → k ≤ S_f.card →
            K_anim ^ k * ymExpect4D G_F FC_F.wilsonPlaq β (boxHalf4D (2 * m))
                ((roughPlaqAnimalEvent4D FC_F ε₀ S_h).indicator fun _ ↦ (1 : ℝ)) ≤
              Real.exp (-((ε₀ / 48) * β * (k : ℝ))) ∧
            K_anim ^ k * ymExpect4D G_F FC_F.wilsonPlaq β (boxFull4D (2 * m))
                ((roughPlaqAnimalEvent4D FC_F ε₀ S_f).indicator fun _ ↦ (1 : ℝ)) ≤
              Real.exp (-((ε₀ / 48) * β * (k : ℝ)))) := by
  have hsingle : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d : ℕ} (F : FaithfulGaugeCarrier G d)
      {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {ε₀ K_anim β : ℝ}, 0 < ε₀ → 1 ≤ K_anim → slrpPeierlsBetaMin d ε₀ K_anim ≤ β →
      ∀ {k : ℕ} (S : Finset (Plaquette4D N)), k ≤ S.card →
        K_anim ^ k * ymExpect4D G F.wilsonPlaq β N
            ((roughPlaqAnimalEvent4D F ε₀ S).indicator fun _ ↦ (1 : ℝ)) ≤
          Real.exp (-((ε₀ / 48) * β * (k : ℝ))) := by
    intro G _ _ _ _ _ _ _ _ d F N _ n hN ε₀ K_anim β hε₀ hK hβ k S hkS
    obtain ⟨hβ1, hbase⟩ := slrp_peierls_rate_base_le d hε₀ hK hβ
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
    obtain ⟨cls, hcls_card⟩ := exists_plaqClass24_card_ge S
    set J := S.filter (fun p ↦ plaqTransverseClass p = cls)
    have hk_le_24J : k ≤ 24 * J.card := hkS.trans hcls_card
    have hJ_cls : ∀ p ∈ J, plaqTransverseClass p = cls :=
      fun p hp ↦ (Finset.mem_filter.mp hp).2
    have hJ_sub : J ⊆ S := Finset.filter_subset _ S
    have hmom := (faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox F).2
      n hN hβ1 hβ_pos.le le_rfl cls J hJ_cls
    let major : (Link4D N → G) → ℝ := fun U ↦
      Real.exp (-(β * ε₀ * (J.card : ℝ))) *
        ∏ p ∈ J, Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))
    have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
    have hmaj_cont : Continuous major :=
      continuous_const.mul (continuous_finsetProd _ fun p _ ↦
        Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
          (hs_cont.comp (continuous_plaquetteHolonomy4D G p)))))
    have hpt : ∀ U : Link4D N → G,
        (roughPlaqAnimalEvent4D F ε₀ S).indicator (fun _ ↦ (1 : ℝ)) U ≤ major U := fun U ↦ by
      by_cases hU : U ∈ roughPlaqAnimalEvent4D F ε₀ S
      · rw [Set.indicator_of_mem hU]
        dsimp only [major]
        rw [← Real.exp_sum, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have hsum_ge : β * ε₀ * (J.card : ℝ) ≤
            ∑ p ∈ J, β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) := by
          calc β * ε₀ * (J.card : ℝ)
              = ∑ _p ∈ J, (β * ε₀) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ p ∈ J, β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) :=
                Finset.sum_le_sum fun p hp ↦
                  mul_le_mul_of_nonneg_left (hU p (hJ_sub hp)) hβ_pos.le
        linarith
      · rw [Set.indicator_of_notMem hU]
        exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    have hB_cont := continuous_wilsonBoltzmann4D G (N := N) hs_cont β
    have hZ_pos := wilsonPartition4D_pos G hs_cont β N
    have hmeas := measurableSet_roughPlaqAnimalEvent4D F ε₀ S
    have hint_lhs : Integrable (fun U : Link4D N → G ↦
        wilsonBoltzmann4D F.wilsonPlaq β U *
          (roughPlaqAnimalEvent4D F ε₀ S).indicator (fun _ ↦ (1 : ℝ)) U)
        (linkHaar4D G N) := by
      have h1 : Integrable (fun U : Link4D N → G ↦
          wilsonBoltzmann4D F.wilsonPlaq β U) (linkHaar4D G N) :=
        hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      refine h1.mono'
        (hB_cont.aestronglyMeasurable.mul
          (measurable_const.indicator hmeas).aestronglyMeasurable)
        (Eventually.of_forall fun U ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos _ β U)]
      by_cases hU : U ∈ roughPlaqAnimalEvent4D F ε₀ S
      · rw [Set.indicator_of_mem hU, abs_one, mul_one]
      · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]; exact (wilsonBoltzmann4D_pos _ β U).le
    have hint_rhs : Integrable (fun U : Link4D N → G ↦
        wilsonBoltzmann4D F.wilsonPlaq β U * major U) (linkHaar4D G N) :=
      (hB_cont.mul hmaj_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hexp_le : ymExpect4D G F.wilsonPlaq β N
          ((roughPlaqAnimalEvent4D F ε₀ S).indicator fun _ ↦ (1 : ℝ)) ≤
        Real.exp (-(β * ε₀ * (J.card : ℝ))) *
          ymExpect4D G F.wilsonPlaq β N (fun U ↦
            ∏ p ∈ J, Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) := by
      have hmono : ymExpect4D G F.wilsonPlaq β N
            ((roughPlaqAnimalEvent4D F ε₀ S).indicator fun _ ↦ (1 : ℝ)) ≤
          ymExpect4D G F.wilsonPlaq β N major := by
        unfold ymExpect4D
        refine div_le_div_of_nonneg_right ?_ hZ_pos.le
        exact integral_mono hint_lhs hint_rhs fun U ↦
          mul_le_mul_of_nonneg_left (hpt U) (wilsonBoltzmann4D_pos _ β U).le
      have heq_maj : ymExpect4D G F.wilsonPlaq β N major =
          Real.exp (-(β * ε₀ * (J.card : ℝ))) *
            ymExpect4D G F.wilsonPlaq β N (fun U ↦
              ∏ p ∈ J, Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) := by
        unfold ymExpect4D
        dsimp only [major]
        have hassoc : (fun U : Link4D N → G ↦
              wilsonBoltzmann4D F.wilsonPlaq β U *
                (Real.exp (-(β * ε₀ * (J.card : ℝ))) *
                  ∏ p ∈ J, Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))))) =
            fun U ↦ Real.exp (-(β * ε₀ * (J.card : ℝ))) *
              (wilsonBoltzmann4D F.wilsonPlaq β U *
                ∏ p ∈ J, Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) := by
          funext U; ring
        rw [hassoc, integral_const_mul, mul_div_assoc]
      rwa [heq_maj] at hmono
    have hprob_nn : 0 ≤ ymExpect4D G F.wilsonPlaq β N
        ((roughPlaqAnimalEvent4D F ε₀ S).indicator fun _ ↦ (1 : ℝ)) := by
      unfold ymExpect4D
      refine div_nonneg (integral_nonneg fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos _ β U).le ?_)
        hZ_pos.le
      by_cases hU : U ∈ roughPlaqAnimalEvent4D F ε₀ S
      · rw [Set.indicator_of_mem hU]; exact zero_le_one
      · rw [Set.indicator_of_notMem hU]
    have hK_pow : K_anim ^ k ≤ (K_anim ^ 24) ^ J.card := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hK hk_le_24J
    have hexp_split : Real.exp (-(β * ε₀ * (J.card : ℝ))) =
        (Real.exp (-(β * (ε₀ / 2)))) ^ J.card *
          Real.exp (-((J.card : ℝ) * (β * (ε₀ / 2)))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hcr_nn : 0 ≤ carrierRateConst d := carrierRateConst_nonneg d
    have hK_nn : 0 ≤ K_anim := zero_le_one.trans hK
    have hrate_nn : 0 ≤ K_anim ^ 24 *
        (carrierRateConst d * β ^ (d * d * 16) * Real.exp (-(β * (ε₀ / 2)))) := by positivity
    calc K_anim ^ k * ymExpect4D G F.wilsonPlaq β N
            ((roughPlaqAnimalEvent4D F ε₀ S).indicator fun _ ↦ (1 : ℝ))
        ≤ (K_anim ^ 24) ^ J.card *
            (Real.exp (-(β * ε₀ * (J.card : ℝ))) *
              (carrierRateConst d * β ^ (d * d * 16)) ^ J.card) :=
          mul_le_mul hK_pow
            (hexp_le.trans (mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le))
            hprob_nn (by positivity)
      _ = (K_anim ^ 24 * (carrierRateConst d * β ^ (d * d * 16) *
              Real.exp (-(β * (ε₀ / 2))))) ^ J.card *
            Real.exp (-((J.card : ℝ) * (β * (ε₀ / 2)))) := by
          rw [hexp_split, mul_pow, mul_pow]
          ring
      _ ≤ 1 ^ J.card * Real.exp (-((J.card : ℝ) * (β * (ε₀ / 2)))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrate_nn hbase J.card) (Real.exp_pos _).le
      _ ≤ Real.exp (-((ε₀ / 48) * β * (k : ℝ))) := by
          rw [one_pow, one_mul]
          refine Real.exp_le_exp.mpr ?_
          have hk_r : (k : ℝ) ≤ 24 * (J.card : ℝ) := by exact_mod_cast hk_le_24J
          nlinarith [mul_le_mul_of_nonneg_left hk_r (mul_nonneg hε₀.le hβ_pos.le)]
  refine ⟨fun S ↦ exists_plaqClass24_card_ge S, hsingle, ?_, ?_⟩
  · intro G _ _ _ _ _ _ _ _ d F N _ n hN ε₀ K_anim M_0 β hε₀ hK hM0 hβ k animals hcard hsz
    have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
    have hB_cont := continuous_wilsonBoltzmann4D G (N := N) hs_cont β
    have hterm_int : ∀ S ∈ animals, Integrable (fun U : Link4D N → G ↦
        wilsonBoltzmann4D F.wilsonPlaq β U *
          (roughPlaqAnimalEvent4D F ε₀ S).indicator (fun _ ↦ (1 : ℝ)) U)
        (linkHaar4D G N) := fun S _ ↦ by
      have h1 : Integrable (fun U : Link4D N → G ↦
          wilsonBoltzmann4D F.wilsonPlaq β U) (linkHaar4D G N) :=
        hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      refine h1.mono'
        (hB_cont.aestronglyMeasurable.mul
          (measurable_const.indicator
            (measurableSet_roughPlaqAnimalEvent4D F ε₀ S)).aestronglyMeasurable)
        (Eventually.of_forall fun U ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos _ β U)]
      by_cases hU : U ∈ roughPlaqAnimalEvent4D F ε₀ S
      · rw [Set.indicator_of_mem hU, abs_one, mul_one]
      · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]; exact (wilsonBoltzmann4D_pos _ β U).le
    have hsum_eq : ymExpect4D G F.wilsonPlaq β N
          (fun U ↦ ∑ S ∈ animals,
            (roughPlaqAnimalEvent4D F ε₀ S).indicator (fun _ ↦ (1 : ℝ)) U) =
        ∑ S ∈ animals, ymExpect4D G F.wilsonPlaq β N
          ((roughPlaqAnimalEvent4D F ε₀ S).indicator fun _ ↦ (1 : ℝ)) := by
      unfold ymExpect4D
      simp_rw [Finset.mul_sum]
      rw [MeasureTheory.integral_finsetSum animals hterm_int, Finset.sum_div]
    rw [hsum_eq]
    have hK_pos : 0 < K_anim ^ k := pow_pos (lt_of_lt_of_le zero_lt_one hK) k
    have hmul_sum : K_anim ^ k * (∑ S ∈ animals, ymExpect4D G F.wilsonPlaq β N
          ((roughPlaqAnimalEvent4D F ε₀ S).indicator fun _ ↦ (1 : ℝ))) ≤
        (M_0 * K_anim ^ k) * Real.exp (-((ε₀ / 48) * β * (k : ℝ))) := by
      rw [Finset.mul_sum]
      calc ∑ S ∈ animals, K_anim ^ k * ymExpect4D G F.wilsonPlaq β N
              ((roughPlaqAnimalEvent4D F ε₀ S).indicator fun _ ↦ (1 : ℝ))
          ≤ ∑ _S ∈ animals, Real.exp (-((ε₀ / 48) * β * (k : ℝ))) :=
            Finset.sum_le_sum fun S hS ↦ hsingle F n hN hε₀ hK hβ S (hsz S hS)
        _ = (animals.card : ℝ) * Real.exp (-((ε₀ / 48) * β * (k : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M_0 * K_anim ^ k) * Real.exp (-((ε₀ / 48) * β * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    have hdiv := (le_div_iff₀' hK_pos).mpr hmul_sum
    have hcancel : (M_0 * K_anim ^ k) * Real.exp (-((ε₀ / 48) * β * (k : ℝ))) / K_anim ^ k =
        M_0 * Real.exp (-((ε₀ / 48) * β * (k : ℝ))) := by
      field_simp [hK_pos.ne']
    rwa [hcancel] at hdiv
  · intro tag
    obtain ⟨G_F, iGr, iTop, iTG, iComp, iT2, iSC, iMeas, iBor, _L_F, FC_F,
      G_sc, iGr_s, iTop_s, iTG_s, iComp_s, iT2_s, iSC_s, iMeas_s, iBor_s, iSimp_s, π,
      _hq, hπ_cont, hπ_surj, _⟩ :=
      all20_spanningCutSet_hlfFree_hoffB_and_twoLoop_synthesis tag
    refine ⟨G_F, iGr, iTop, iTG, iComp, iT2, iSC, iMeas, iBor, FC_F,
      G_sc, iGr_s, iTop_s, iTG_s, iComp_s, iT2_s, iSC_s, iMeas_s, iBor_s, iSimp_s, π,
      hπ_cont, hπ_surj, ?_⟩
    intro m _ ε₀ K_anim β hε₀ hK hβ k S_h S_f hk_h hk_f
    have hm_pos : 0 < 2 * m := Nat.mul_pos two_pos (NeZero.pos m)
    let _ : NeZero (2 * m) := ⟨hm_pos.ne'⟩
    have hn_half : ∀ μ : Fin 4, boxHalf4D (2 * m) μ = 2 * (if μ = 0 then m else 2 * m) := by
      intro μ; fin_cases μ <;> simp [boxHalf4D]
    have hn_full : ∀ μ : Fin 4, boxFull4D (2 * m) μ = 2 * (2 * m) := by
      intro μ; fin_cases μ <;> simp [boxFull4D]
    exact ⟨hsingle FC_F (fun μ ↦ if μ = 0 then m else 2 * m) hn_half hε₀ hK hβ S_h hk_h,
      hsingle FC_F (fun _ ↦ 2 * m) hn_full hε₀ hK hβ S_f hk_f⟩

/-- Side-after-`0 < B` (`§9CE`) small-field diameter-`2` Symanzik cumulant + raw 24-class animal
hypothesis (`c_KP = ε₀ / 48 > 0` discharged unconditionally into `CSKP1b`). -/
def KlineSmallFieldCubeCumulantWithAnimalsSideAfterHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) : Prop :=
  ∃ (β_hi C_rect C_sym C_0 ε₀ K_anim : ℝ),
    0 ≤ β_hi ∧ 0 ≤ C_rect ∧ 0 ≤ C_sym ∧ 0 ≤ C_0 ∧ 0 < ε₀ ∧ 1 ≤ K_anim ∧
    18 * (d : ℝ) * β_hi + 90 * (d : ℝ) * C_rect ≤ 1 / 4 ∧
    ∀ {B : ℝ}, 0 < B → ∃ (L_half : ℕ) (_ : NeZero L_half),
      IsAdmissibleGradedKPHalfSide (C_0 + 1) (cskpCombRho C_0 (ε₀ / 48)) L_half ∧
      ∃ (β a c_bulk β_eff c_rect η_h η_f : ℝ) (K_max : ℕ)
        (r_sym : (PatchLinkIdx 2 → G) → ℝ)
        (w_peierls : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ),
        B ≤ β ∧ 1 ≤ β ∧ 2 ≤ K_max ∧
        |β_eff| ≤ β_hi ∧ |c_rect| ≤ C_rect ∧
        Continuous r_sym ∧ (∀ P, |r_sym P| ≤ C_sym / β ^ 2) ∧
        (∀ k ∈ Finset.Icc 1 K_max, Continuous (w_peierls k)) ∧
        (∀ k ∈ Finset.Icc 1 K_max, ∀ P,
          |w_peierls k P| ≤ C_0 * K_anim ^ k *
            (carrierRateConst d * β ^ (d * d * 16) * Real.exp (-(β * ε₀))) ^ ((k + 23) / 24)) ∧
        2 * η_h + η_f ≤ 7 / 480 ∧
        (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → G,
          |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
              (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
              β a (klineBalabanEpsilon4D d L_half β) V_h) -
            (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq G F.rep) β_eff V_h +
              c_rect * symanzikRectAction4D (charPlaq G F.rep) V_h +
              localPatchAction4D (N := boxHalf4D (2 * L_half)) r_sym V_h +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxHalf4D (2 * L_half)),
                  w_peierls k (patchAt4D k V_h x))| ≤ η_h) ∧
        (∀ V_f : Link4D (boxFull4D (2 * L_half)) → G,
          |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
              (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
              β a (klineBalabanEpsilon4D d L_half β) V_f) -
            (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq G F.rep) β_eff V_f +
              c_rect * symanzikRectAction4D (charPlaq G F.rep) V_f +
              localPatchAction4D (N := boxFull4D (2 * L_half)) r_sym V_f +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxFull4D (2 * L_half)),
                  w_peierls k (patchAt4D k V_f x))| ≤ η_f)

/-- Pure side-after-`0 < B` (`§9CE`) diameter-`2` coarse-cube `O(1 / β^2)` Symanzik cumulant
hypothesis (`w_peierls`, `K_max`, `C_kp`, `c_KP` completely eliminated). -/
def KlinePureDiameter2SymanzikCumulantSideAfterHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) : Prop :=
  ∃ (β_hi C_rect C_sym : ℝ),
    0 ≤ β_hi ∧ 0 ≤ C_rect ∧ 0 ≤ C_sym ∧
    18 * (d : ℝ) * β_hi + 90 * (d : ℝ) * C_rect ≤ 1 / 4 ∧
    ∀ {B : ℝ}, 0 < B → ∃ (L_half : ℕ) (_ : NeZero L_half),
      IsAdmissibleGradedKPHalfSide 1 (cskpCombRho 0 1) L_half ∧
      ∃ (β a c_bulk β_eff c_rect η_h η_f : ℝ)
        (r_sym : (PatchLinkIdx 2 → G) → ℝ),
        B ≤ β ∧ 1 ≤ β ∧
        |β_eff| ≤ β_hi ∧ |c_rect| ≤ C_rect ∧
        Continuous r_sym ∧ (∀ P, |r_sym P| ≤ C_sym / β ^ 2) ∧
        2 * η_h + η_f ≤ 7 / 480 ∧
        (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → G,
          |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
              (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
              β a (klineBalabanEpsilon4D d L_half β) V_h) -
            (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq G F.rep) β_eff V_h +
              c_rect * symanzikRectAction4D (charPlaq G F.rep) V_h +
              localPatchAction4D (N := boxHalf4D (2 * L_half)) r_sym V_h)| ≤ η_h) ∧
        (∀ V_f : Link4D (boxFull4D (2 * L_half)) → G,
          |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
              (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
              β a (klineBalabanEpsilon4D d L_half β) V_f) -
            (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq G F.rep) β_eff V_f +
              c_rect * symanzikRectAction4D (charPlaq G F.rep) V_f +
              localPatchAction4D (N := boxFull4D (2 * L_half)) r_sym V_f)| ≤ η_f)

/-- **`SLRP1b` (`unboundedCold_of_smallFieldCubeCumulant_sideAfter`).**
Side-after-`0 < B` (`§9CE`) discharge of `c_KP = ε₀ / 48 > 0` into `CSKP1b`
(`KlineLocalCubeVarianceAndPeierlsSideAfterHyp`, `KlineCoarseSymanzikKPMatchSideAfterHyp`, and
`UnboundedCold`), in curried, animal-bundled, and pure-diameter-`2` forms. -/
theorem unboundedCold_of_smallFieldCubeCumulant_sideAfter
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (∀ {β_hi C_rect C_sym C_0 ε₀ K_anim : ℝ},
      0 ≤ β_hi → 0 ≤ C_rect → 0 ≤ C_sym → 0 ≤ C_0 → 0 < ε₀ → 1 ≤ K_anim →
      18 * (d : ℝ) * β_hi + 90 * (d : ℝ) * C_rect ≤ 1 / 4 →
      (∀ (B : ℝ), 0 < B → ∃ (L_half : ℕ) (_ : NeZero L_half),
        IsAdmissibleGradedKPHalfSide (C_0 + 1) (cskpCombRho C_0 (ε₀ / 48)) L_half ∧
        ∃ (β a c_bulk β_eff c_rect η_h η_f : ℝ) (K_max : ℕ)
          (r_sym : (PatchLinkIdx 2 → G) → ℝ)
          (w_peierls : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ),
          B ≤ β ∧ 1 ≤ β ∧ 2 ≤ K_max ∧
          |β_eff| ≤ β_hi ∧ |c_rect| ≤ C_rect ∧
          Continuous r_sym ∧ (∀ P, |r_sym P| ≤ C_sym / β ^ 2) ∧
          (∀ k ∈ Finset.Icc 1 K_max, Continuous (w_peierls k)) ∧
          (∀ k ∈ Finset.Icc 1 K_max, ∀ P,
            |w_peierls k P| ≤ C_0 * K_anim ^ k *
              (carrierRateConst d * β ^ (d * d * 16) * Real.exp (-(β * ε₀))) ^ ((k + 23) / 24)) ∧
          2 * η_h + η_f ≤ 7 / 480 ∧
          (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → G,
            |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
                (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
                β a (klineBalabanEpsilon4D d L_half β) V_h) -
              (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
                wilsonAction4D (charPlaq G F.rep) β_eff V_h +
                c_rect * symanzikRectAction4D (charPlaq G F.rep) V_h +
                localPatchAction4D (N := boxHalf4D (2 * L_half)) r_sym V_h +
                ∑ k ∈ Finset.Icc 1 K_max,
                  ∑ x : Site4D (boxHalf4D (2 * L_half)),
                    w_peierls k (patchAt4D k V_h x))| ≤ η_h) ∧
          (∀ V_f : Link4D (boxFull4D (2 * L_half)) → G,
            |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
                (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
                β a (klineBalabanEpsilon4D d L_half β) V_f) -
              (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
                wilsonAction4D (charPlaq G F.rep) β_eff V_f +
                c_rect * symanzikRectAction4D (charPlaq G F.rep) V_f +
                localPatchAction4D (N := boxFull4D (2 * L_half)) r_sym V_f +
                ∑ k ∈ Finset.Icc 1 K_max,
                  ∑ x : Site4D (boxFull4D (2 * L_half)),
                    w_peierls k (patchAt4D k V_f x))| ≤ η_f)) →
      KlineLocalCubeVarianceAndPeierlsSideAfterHyp F ∧
      KlineCoarseSymanzikKPMatchSideAfterHyp F ∧
      UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
      UnboundedCold (cubicDefect G F.rep)) ∧
    (KlineSmallFieldCubeCumulantWithAnimalsSideAfterHyp F →
      KlineLocalCubeVarianceAndPeierlsSideAfterHyp F ∧
      KlineCoarseSymanzikKPMatchSideAfterHyp F ∧
      UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
      UnboundedCold (cubicDefect G F.rep)) ∧
    (KlinePureDiameter2SymanzikCumulantSideAfterHyp F →
      KlineLocalCubeVarianceAndPeierlsSideAfterHyp F ∧
      KlineCoarseSymanzikKPMatchSideAfterHyp F ∧
      UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
      UnboundedCold (cubicDefect G F.rep)) := by
  have hcurried : ∀ {β_hi C_rect C_sym C_0 ε₀ K_anim : ℝ},
      0 ≤ β_hi → 0 ≤ C_rect → 0 ≤ C_sym → 0 ≤ C_0 → 0 < ε₀ → 1 ≤ K_anim →
      18 * (d : ℝ) * β_hi + 90 * (d : ℝ) * C_rect ≤ 1 / 4 →
      (∀ (B : ℝ), 0 < B → ∃ (L_half : ℕ) (_ : NeZero L_half),
        IsAdmissibleGradedKPHalfSide (C_0 + 1) (cskpCombRho C_0 (ε₀ / 48)) L_half ∧
        ∃ (β a c_bulk β_eff c_rect η_h η_f : ℝ) (K_max : ℕ)
          (r_sym : (PatchLinkIdx 2 → G) → ℝ)
          (w_peierls : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ),
          B ≤ β ∧ 1 ≤ β ∧ 2 ≤ K_max ∧
          |β_eff| ≤ β_hi ∧ |c_rect| ≤ C_rect ∧
          Continuous r_sym ∧ (∀ P, |r_sym P| ≤ C_sym / β ^ 2) ∧
          (∀ k ∈ Finset.Icc 1 K_max, Continuous (w_peierls k)) ∧
          (∀ k ∈ Finset.Icc 1 K_max, ∀ P,
            |w_peierls k P| ≤ C_0 * K_anim ^ k *
              (carrierRateConst d * β ^ (d * d * 16) * Real.exp (-(β * ε₀))) ^ ((k + 23) / 24)) ∧
          2 * η_h + η_f ≤ 7 / 480 ∧
          (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → G,
            |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
                (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
                β a (klineBalabanEpsilon4D d L_half β) V_h) -
              (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
                wilsonAction4D (charPlaq G F.rep) β_eff V_h +
                c_rect * symanzikRectAction4D (charPlaq G F.rep) V_h +
                localPatchAction4D (N := boxHalf4D (2 * L_half)) r_sym V_h +
                ∑ k ∈ Finset.Icc 1 K_max,
                  ∑ x : Site4D (boxHalf4D (2 * L_half)),
                    w_peierls k (patchAt4D k V_h x))| ≤ η_h) ∧
          (∀ V_f : Link4D (boxFull4D (2 * L_half)) → G,
            |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
                (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
                β a (klineBalabanEpsilon4D d L_half β) V_f) -
              (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
                wilsonAction4D (charPlaq G F.rep) β_eff V_f +
                c_rect * symanzikRectAction4D (charPlaq G F.rep) V_f +
                localPatchAction4D (N := boxFull4D (2 * L_half)) r_sym V_f +
                ∑ k ∈ Finset.Icc 1 K_max,
                  ∑ x : Site4D (boxFull4D (2 * L_half)),
                    w_peierls k (patchAt4D k V_f x))| ≤ η_f)) →
      KlineLocalCubeVarianceAndPeierlsSideAfterHyp F ∧
      KlineCoarseSymanzikKPMatchSideAfterHyp F ∧
      UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
      UnboundedCold (cubicDefect G F.rep) := by
    intro β_hi C_rect C_sym C_0 ε₀ K_anim hβ_hi hCr hCsym hC0 hε₀ hK halpha hstep
    have hloc : KlineLocalCubeVarianceAndPeierlsSideAfterHyp F := by
      refine ⟨β_hi, C_rect, C_sym, C_0, ε₀ / 48,
        hβ_hi, hCr, hCsym, hC0, by linarith, halpha, fun {B} hB_pos ↦ ?_⟩
      set B_req : ℝ := max B (slrpPeierlsBetaMin d ε₀ K_anim)
      have hBr_pos : 0 < B_req := lt_of_lt_of_le hB_pos (le_max_left B _)
      obtain ⟨L_half, hLh_nz, hadm, β, a, c_bulk, β_eff, c_rect, η_h, η_f, K_max,
        r_sym, w_peierls, hB_max, hβ1, hK2, hβe, hcr, hrs_c, hrs_b, hwp_c, hwp_b, hη,
        hm_h, hm_f⟩ := hstep B_req hBr_pos
      let _ : NeZero L_half := hLh_nz
      have hB : B ≤ β := (le_max_left B _).trans hB_max
      have hβ_min : slrpPeierlsBetaMin d ε₀ K_anim ≤ β := (le_max_right B _).trans hB_max
      obtain ⟨_, hbase⟩ := slrp_peierls_rate_base_le d hε₀ hK hβ_min
      have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
      refine ⟨L_half, hLh_nz, hadm, β, a, c_bulk, β_eff, c_rect, η_h, η_f, K_max,
        r_sym, w_peierls, hB, hβ1, hK2, hβe, hcr, hrs_c, hrs_b, hwp_c,
        fun k hk P ↦ ?_, hη, hm_h, hm_f⟩
      set q : ℕ := (k + 23) / 24
      have hk_24q : k ≤ 24 * q := by dsimp only [q]; omega
      have hK_pow : K_anim ^ k ≤ (K_anim ^ 24) ^ q := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hK hk_24q
      have hcr_nn : 0 ≤ carrierRateConst d := carrierRateConst_nonneg d
      have hK_nn : 0 ≤ K_anim := zero_le_one.trans hK
      have hrate_nn : 0 ≤ K_anim ^ 24 *
          (carrierRateConst d * β ^ (d * d * 16) * Real.exp (-(β * (ε₀ / 2)))) := by positivity
      have hexp_sp : (carrierRateConst d * β ^ (d * d * 16) * Real.exp (-(β * ε₀))) ^ q =
          (carrierRateConst d * β ^ (d * d * 16) * Real.exp (-(β * (ε₀ / 2)))) ^ q *
            Real.exp (-((q : ℝ) * (β * (ε₀ / 2)))) := by
        have h1 : Real.exp (-(β * ε₀)) =
            Real.exp (-(β * (ε₀ / 2))) * Real.exp (-(β * (ε₀ / 2))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h1, ← mul_assoc, mul_pow, ← Real.exp_nat_mul]
        congr 2; ring
      have hfactor : K_anim ^ k *
          (carrierRateConst d * β ^ (d * d * 16) * Real.exp (-(β * ε₀))) ^ q ≤
          Real.exp (-((ε₀ / 48) * β * (k : ℝ))) := by
        calc K_anim ^ k *
              (carrierRateConst d * β ^ (d * d * 16) * Real.exp (-(β * ε₀))) ^ q
            ≤ (K_anim ^ 24) ^ q *
                (carrierRateConst d * β ^ (d * d * 16) * Real.exp (-(β * ε₀))) ^ q :=
              mul_le_mul_of_nonneg_right hK_pow (by positivity)
          _ = (K_anim ^ 24 * (carrierRateConst d * β ^ (d * d * 16) *
                  Real.exp (-(β * (ε₀ / 2))))) ^ q *
                Real.exp (-((q : ℝ) * (β * (ε₀ / 2)))) := by
              rw [hexp_sp, ← mul_assoc, ← mul_pow]
          _ ≤ 1 ^ q * Real.exp (-((q : ℝ) * (β * (ε₀ / 2)))) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrate_nn hbase q) (Real.exp_pos _).le
          _ ≤ Real.exp (-((ε₀ / 48) * β * (k : ℝ))) := by
              rw [one_pow, one_mul]
              refine Real.exp_le_exp.mpr ?_
              have hk_r : (k : ℝ) ≤ 24 * (q : ℝ) := by exact_mod_cast hk_24q
              nlinarith [mul_le_mul_of_nonneg_left hk_r (mul_nonneg hε₀.le hβ_pos.le)]
      exact (hwp_b k hk P).trans (by
        calc C_0 * K_anim ^ k *
              (carrierRateConst d * β ^ (d * d * 16) * Real.exp (-(β * ε₀))) ^ q
            = C_0 * (K_anim ^ k *
                (carrierRateConst d * β ^ (d * d * 16) * Real.exp (-(β * ε₀))) ^ q) := by ring
          _ ≤ C_0 * Real.exp (-((ε₀ / 48) * β * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hfactor hC0)
    have hall :=
      (klineCoarseSymanzikKPMatch_sideAfter_of_localCubeVarianceAndPeierls F).2 hloc
    exact ⟨hloc, hall.1, hall.2.1, hall.2.2⟩
  refine ⟨hcurried, fun hanim ↦ ?_, fun hpure ↦ ?_⟩
  · obtain ⟨β_hi, C_rect, C_sym, C_0, ε₀, K_anim,
      hβ_hi, hCr, hCsym, hC0, hε₀, hK, halpha, hstep⟩ := hanim
    exact hcurried hβ_hi hCr hCsym hC0 hε₀ hK halpha fun B hB ↦ hstep hB
  · have hloc : KlineLocalCubeVarianceAndPeierlsSideAfterHyp F := by
      obtain ⟨β_hi, C_rect, C_sym, hβ_hi, hCr, hCsym, halpha, hstep⟩ := hpure
      refine ⟨β_hi, C_rect, C_sym, 0, 1,
        hβ_hi, hCr, hCsym, le_rfl, one_pos, halpha, fun {B} hB_pos ↦ ?_⟩
      obtain ⟨L_half, hLh_nz, hadm, β, a, c_bulk, β_eff, c_rect, η_h, η_f, r_sym,
        hB, hβ1, hβe, hcr, hrs_c, hrs_b, hη, hm_h, hm_f⟩ := hstep hB_pos
      let _ : NeZero L_half := hLh_nz
      have hadm0 : IsAdmissibleGradedKPHalfSide (0 + 1) (cskpCombRho 0 1) L_half := by
        simpa only [zero_add] using hadm
      refine ⟨L_half, hLh_nz, hadm0, β, a, c_bulk, β_eff, c_rect, η_h, η_f, 2, r_sym,
        fun _ _ ↦ 0, hB, hβ1, le_rfl, hβe, hcr, hrs_c, hrs_b,
        fun _ _ ↦ continuous_const, fun _ _ _ ↦ by simp, hη, fun V_h ↦ ?_, fun V_f ↦ ?_⟩
      · simpa only [Finset.sum_const_zero, add_zero] using hm_h V_h
      · simpa only [Finset.sum_const_zero, add_zero] using hm_f V_f
    have hall :=
      (klineCoarseSymanzikKPMatch_sideAfter_of_localCubeVarianceAndPeierls F).2 hloc
    exact ⟨hloc, hall.1, hall.2.1, hall.2.2⟩

/-! ## Section 2 (`SLRP2`): One-Loop `O(1 / β)` Self-Resetting Slack Budgets `7/720` & `131/6300` -/

/-- **`SLRP2a` (`duhamel_oneLoop_singleCube_to_reset_slack_le`, `0` open hypotheses).**
Combines `CSKP1a` (`cskp_duhamel_singleCube_translation_cancel`) with one-loop `O(1 / β)` accuracy
(`16 * L_c^4 * ε_per + 2 * B_wh + B_wf ≤ C_stride / β`, `0 ≤ C_stride`):
1. Above `max 1 ((720 / 7) * C_stride)`, `|dressedSwapDefect4D - swapDefect4D| ≤ 7 / 720`;
2. Above `max 1 ((6300 / 131) * C_stride)` (`> 2.1 ×` lower threshold),
   `|dressedSwapDefect4D - swapDefect4D| ≤ 131 / 6300`. -/
theorem duhamel_oneLoop_singleCube_to_reset_slack_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L_c : ℕ} [NeZero L_c] {s : G → ℝ} (hs : Continuous s)
    {β c_rect c₀ ε_per B_wh B_wf C_stride : ℝ} (hβ1 : 1 ≤ β) (_hCs : 0 ≤ C_stride)
    {K_half : (Link4D (boxHalf4D L_c) → G) → ℝ}
    {K_full : (Link4D (boxFull4D L_c) → G) → ℝ}
    (hKh : Continuous K_half) (hKf : Continuous K_full)
    (hKh_inv : ∀ (v : Site4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → G),
      K_half (shiftConfig v V) = K_half V)
    (hKf_inv : ∀ (v : Site4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → G),
      K_full (shiftConfig v V) = K_full V)
    (r_h : Site4D (boxHalf4D L_c) → (Link4D (boxHalf4D L_c) → G) → ℝ)
    (r_f : Site4D (boxFull4D L_c) → (Link4D (boxFull4D L_c) → G) → ℝ)
    (R_wind_h : (Link4D (boxHalf4D L_c) → G) → ℝ)
    (R_wind_f : (Link4D (boxFull4D L_c) → G) → ℝ)
    (hrh_cont : ∀ x, Continuous (r_h x)) (hrf_cont : ∀ x, Continuous (r_f x))
    (hwh_cont : Continuous R_wind_h) (hwf_cont : Continuous R_wind_f)
    (hRh_decomp : ∀ V, symanzikPolymerTilt s c_rect K_half V =
      (8 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_h x V) + R_wind_h V)
    (hRf_decomp : ∀ V, symanzikPolymerTilt s c_rect K_full V =
      (16 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_f x V) + R_wind_f V)
    (hrh_cov : ∀ (x v : Site4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → G),
      r_h (x + v) (shiftConfig v V) = r_h x V)
    (hrf_cov : ∀ (x v : Site4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → G),
      r_f (x + v) (shiftConfig v V) = r_f x V)
    (hper : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |tiltedExpect4D G s β (symanzikPolymerTilt s c_rect K_half) t (r_h 0) -
        tiltedExpect4D G s β (symanzikPolymerTilt s c_rect K_full) t (r_f 0)| ≤ ε_per)
    (hwh_bd : ∀ V, |R_wind_h V| ≤ B_wh)
    (hwf_bd : ∀ V, |R_wind_f V| ≤ B_wf)
    (h1loop : 16 * (L_c : ℝ) ^ 4 * ε_per + 2 * B_wh + B_wf ≤ C_stride / β) :
    |dressedSwapDefect4D G s β c_rect L_c K_half K_full - swapDefect4D G s β L_c| ≤
        C_stride / β ∧
      ((720 / 7) * C_stride ≤ β →
        |dressedSwapDefect4D G s β c_rect L_c K_half K_full - swapDefect4D G s β L_c| ≤
          7 / 720) ∧
      ((6300 / 131) * C_stride ≤ β →
        |dressedSwapDefect4D G s β c_rect L_c K_half K_full - swapDefect4D G s β L_c| ≤
          131 / 6300) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hduh := cskp_duhamel_singleCube_translation_cancel G hs hβ_pos.le hKh hKf
    hKh_inv hKf_inv r_h r_f R_wind_h R_wind_f hrh_cont hrf_cont hwh_cont hwf_cont
    hRh_decomp hRf_decomp hrh_cov hrf_cov hper hwh_bd hwf_bd
  have hle_1loop := hduh.trans h1loop
  refine ⟨hle_1loop, fun h720 ↦ hle_1loop.trans ?_, fun h6300 ↦ hle_1loop.trans ?_⟩
  · rw [div_le_iff₀ hβ_pos]
    linarith [_hCs]
  · rw [div_le_iff₀ hβ_pos]
    linarith [_hCs]

/-- One-loop `O(1 / β)` self-resetting RG hypothesis (`C_stride / β_f` step accuracy above
`β_reset`, **zero** two-loop `O(1 / β^2)` summability required). -/
structure OneLoopSelfResettingStepHyp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) where
  /-- Base lattice side `M₀ > 0`. -/
  M₀ : ℕ
  hM₀_pos : 0 < M₀
  /-- Blocking ratio `b ≥ 1`. -/
  b : ℕ
  hb_ge_one : 1 ≤ b
  /-- Post-bulk floor `β_floor`, one-loop validity threshold `β_reset`, and step `Δ > 0`. -/
  β_floor : ℝ
  β_reset : ℝ
  Δ : ℝ
  C_stride : ℝ
  hΔ_pos : 0 < Δ
  hC_nonneg : 0 ≤ C_stride
  /-- Single-side `M₀` coldness across the compact interval up to the explicit reset coupling
  `max (β_floor + 2 * Δ) (max (max 1 β_reset) ((720 / 7) * C_stride))`. -/
  base_cold : ∀ {γ : ℝ}, β_floor ≤ γ →
    γ ≤ max (β_floor + 2 * Δ) (max (max 1 β_reset) ((720 / 7) * C_stride)) →
    swapDefect4D G L.carrier.wilsonPlaq γ M₀ ≤ 1 / 80
  /-- Pure `O(1 / β_f)` one-loop step bound above `max 1 β_reset` (`∑ 1 / β_j = +∞` allowed!). -/
  oneLoop_step : ∀ {β_f : ℝ} (N : ℕ), 32 * M₀ ≤ N → max 1 β_reset ≤ β_f →
    ∃ β_c : ℝ, β_f - 2 * Δ ≤ β_c ∧ β_c ≤ β_f - Δ ∧
      swapDefect4D G L.carrier.wilsonPlaq β_f (b * N) ≤
        swapDefect4D G L.carrier.wilsonPlaq β_c N + C_stride / β_f

/-- **`SLRP2b` (`selfResettingSystem_and_unboundedCold_of_oneLoopStep`).**
1. Curried & bundled one-loop self-resetting bridges constructing `SelfResettingStepUNBSystem G L`
   at `β_IR = max (β_floor + 2 * Δ) (max (max 1 β_reset) ((720 / 7) * C_stride))` and proving
   `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)`;
2. Enhanced `131 / 6300` (`32 ×` `carrier_far`) single-stride reset above
   `max 1 ((6300 / 131) * C_stride)`. -/
theorem selfResettingSystem_and_unboundedCold_of_oneLoopStep :
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G)
      {M₀ b_step : ℕ} {β_floor β_reset Δ C_stride : ℝ},
      0 < M₀ → 1 ≤ b_step → 0 < Δ → 0 ≤ C_stride →
      (∀ (γ : ℝ), β_floor ≤ γ →
        γ ≤ max (β_floor + 2 * Δ) (max (max 1 β_reset) ((720 / 7) * C_stride)) →
        swapDefect4D G L.carrier.wilsonPlaq γ M₀ ≤ 1 / 80) →
      (∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → max 1 β_reset ≤ β_f →
        ∃ β_c : ℝ, β_f - 2 * Δ ≤ β_c ∧ β_c ≤ β_f - Δ ∧
          swapDefect4D G L.carrier.wilsonPlaq β_f (b_step * N) ≤
            swapDefect4D G L.carrier.wilsonPlaq β_c N + C_stride / β_f) →
      Nonempty (SelfResettingStepUNBSystem G L) ∧
      UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G),
      OneLoopSelfResettingStepHyp G L →
      Nonempty (SelfResettingStepUNBSystem G L) ∧
      UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G) {b_step N : ℕ},
      1 ≤ b_step → 0 < N → ∀ {C_stride β_lo β_hi : ℝ},
        0 ≤ C_stride → max 1 ((6300 / 131) * C_stride) ≤ β_hi →
        swapDefect4D G L.carrier.wilsonPlaq β_lo N ≤ 1 / 80 →
        swapDefect4D G L.carrier.wilsonPlaq β_hi (b_step * (32 * N)) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_lo (32 * N) + C_stride / β_hi →
        swapDefect4D G L.carrier.wilsonPlaq β_hi (16 * (b_step * (32 * N))) ≤ 1 / 80) := by
  have hcur : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G)
      {M₀ b_step : ℕ} {β_floor β_reset Δ C_stride : ℝ},
      0 < M₀ → 1 ≤ b_step → 0 < Δ → 0 ≤ C_stride →
      (∀ (γ : ℝ), β_floor ≤ γ →
        γ ≤ max (β_floor + 2 * Δ) (max (max 1 β_reset) ((720 / 7) * C_stride)) →
        swapDefect4D G L.carrier.wilsonPlaq γ M₀ ≤ 1 / 80) →
      (∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → max 1 β_reset ≤ β_f →
        ∃ β_c : ℝ, β_f - 2 * Δ ≤ β_c ∧ β_c ≤ β_f - Δ ∧
          swapDefect4D G L.carrier.wilsonPlaq β_f (b_step * N) ≤
            swapDefect4D G L.carrier.wilsonPlaq β_c N + C_stride / β_f) →
      Nonempty (SelfResettingStepUNBSystem G L) ∧
      UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
    intro G _ _ _ _ _ _ _ _ L M₀ b_step β_floor β_reset Δ C_stride hM₀ hb hΔ hCs hbase hstep
    set β_IR : ℝ := max (β_floor + 2 * Δ) (max (max 1 β_reset) ((720 / 7) * C_stride))
    let S : SelfResettingStepUNBSystem G L :=
      { M₀ := M₀
        hM₀_pos := hM₀
        b := b_step
        hb_ge_one := hb
        β_floor := β_floor
        β_IR := β_IR
        Δ := Δ
        hΔ_pos := hΔ
        hfloor_gap := le_max_left _ _
        base_cold := fun {γ} hlo hhi ↦ hbase γ hlo hhi
        reset_step := fun {β_f} N hN hIR ↦ by
          have h1r : max 1 β_reset ≤ β_f :=
            (le_max_left _ _).trans ((le_max_right _ _).trans hIR)
          have h720 : (720 / 7) * C_stride ≤ β_f :=
            (le_max_right _ _).trans ((le_max_right _ _).trans hIR)
          have hβ_pos : 0 < β_f := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans h1r)
          have hslack : C_stride / β_f ≤ 7 / 720 := by
            rw [div_le_iff₀ hβ_pos]; linarith
          obtain ⟨β_c, hlo, hhi, hst⟩ := hstep β_f N hN h1r
          exact ⟨β_c, hlo, hhi, hst.trans (by linarith)⟩ }
    exact ⟨⟨S⟩, ((unboundedCold_of_selfResettingStep_without_summability G L).2 S).2.2⟩
  refine ⟨hcur, fun G _ _ _ _ _ _ _ _ L H ↦
    hcur G L H.hM₀_pos H.hb_ge_one H.hΔ_pos H.hC_nonneg
      (fun _ hlo hhi ↦ H.base_cold hlo hhi) (fun _ N hN h1r ↦ H.oneLoop_step N hN h1r), ?_⟩
  intro G _ _ _ _ _ _ _ _ L b_step N hb hN C_stride _β_lo β_hi hCs hβ_hi h80 hstep
  have hβ_pos : 0 < β_hi := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hβ_hi)
  have h6300 : (6300 / 131) * C_stride ≤ β_hi := (le_max_right 1 _).trans hβ_hi
  have hslack : C_stride / β_hi ≤ 131 / 6300 := by
    rw [div_le_iff₀ hβ_pos]; linarith
  exact selfResetting_singleStep_bar_and_harmonic_contrast.2.1 G L hb hN h80
    (hstep.trans (by linarith))

/-! ## Section 3 (`SLRP3`): Post-Bulk Compact Window + High-`β` Stride-5 Reset Synthesis -/

/-- Splits stride-5 two-loop coldness into:
(a) a **finite** conjunction of `m_reset + 5` initial post-bulk rungs `m < m_reset + 5`, and
(b) a high-`β` (`q ≥ m_reset`, where `β_sc q ≥ β_reset ≥ max 1 ((720 / 7) * C_stride)`) one-loop
    `C_stride / β_sc q` stride-5 bound (`0` summability needed!). -/
def PostBulkWindowAndHighBetaStride5Hyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (M₀ : ℕ) (β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ) : Prop :=
  ∃ (m_reset : ℕ) (β_reset C_stride : ℝ),
    0 ≤ C_stride ∧ 1 ≤ β_reset ∧ (720 / 7) * C_stride ≤ β_reset ∧
    (∀ m : ℕ, m < m_reset + 5 →
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
    (∀ q : ℕ, m_reset ≤ q →
      β_reset ≤ faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc q ∧
      swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (q + 5)) (2 * dyadicConfBase M₀ q) ≤
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc q) (dyadicConfBase M₀ q) +
            C_stride / faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc q)

/-- **`SLRP3` (`hcold_and_clayComplete_of_postBulkWindow_and_highBetaStride5`).**
1. Unconditional `m_reset` existence along any `faithfulTwoLoopBetaSchedule`;
2. Single-side `M₀` compact-window discharge of finite base rungs `m < m_reset + 5` on `32 * M₀`
   via `carrier_far`;
3. Curried & bundled high-`β` stride-5 synthesis discharging `hcold_sc`, `UnboundedCold`, and
   `J2` (`GroundedYangMills4D`, `ClayCompleteYangMills4D`, `ClayCompleteFaithfulYangMills4D`). -/
theorem hcold_and_clayComplete_of_postBulkWindow_and_highBetaStride5 :
    (∀ {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
      [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
      [MeasurableSpace G_sc] [BorelSpace G_sc]
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      {M₀ : ℕ} [NeZero M₀]
      {β_sc₀ : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ →
      ∀ {δβ_sc : ℕ → ℝ}, (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) →
      Tendsto δβ_sc atTop (𝓝 0) →
      ∀ (β_reset : ℝ), ∃ m_reset : ℕ, ∀ q : ℕ, m_reset ≤ q →
        β_reset ≤ faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc q) ∧
    (∀ {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
      [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
      [MeasurableSpace G_sc] [BorelSpace G_sc]
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      {M₀ : ℕ}, 0 < M₀ → ∀ {B_lo B_hi : ℝ} (β_sc : ℕ → ℝ) (m_reset : ℕ),
      (∀ {γ : ℝ}, B_lo ≤ γ → γ ≤ B_hi →
        swapDefect4D G_sc L_sc.carrier.wilsonPlaq γ M₀ ≤ 1 / 80) →
      (∀ m : ℕ, m < m_reset + 5 → B_lo ≤ β_sc m ∧ β_sc m ≤ B_hi) →
      ∀ m : ℕ, m < m_reset + 5 →
        swapDefect4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (dyadicConfBase (32 * M₀) m) ≤
          1 / 700 ∧
        swapDefect4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (dyadicConfBase (32 * M₀) m) ≤
          1 / 80) ∧
    (∀ {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
      [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
      [MeasurableSpace G_sc] [BorelSpace G_sc]
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      {M₀ : ℕ} [NeZero M₀]
      {β_sc₀ : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ →
      ∀ {δβ_sc : ℕ → ℝ}, (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) →
      Tendsto δβ_sc atTop (𝓝 0) →
      ∀ (m_reset : ℕ) {β_reset C_stride : ℝ},
        0 ≤ C_stride → 1 ≤ β_reset → (720 / 7) * C_stride ≤ β_reset →
        (∀ m : ℕ, m < m_reset + 5 →
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) →
        (∀ q : ℕ, m_reset ≤ q →
          β_reset ≤ faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc q ∧
          swapDefect4D G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (q + 5)) (2 * dyadicConfBase M₀ q) ≤
            swapDefect4D G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc q) (dyadicConfBase M₀ q) +
                C_stride / faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc q) →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
        UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq)) ∧
    (∀ {G_sc G : Type}
      [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
      [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
      [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      (L : IsCompactConnectedSimpleLieGroup G)
      (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
      {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀]
      {β_sc₀ : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ →
      ∀ {δβ_sc : ℕ → ℝ}, (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) →
      Tendsto δβ_sc atTop (𝓝 0) →
      PostBulkWindowAndHighBetaStride5Hyp F_sc M₀ β_sc₀ δβ_sc →
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
      UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
      ((∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
          ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
            2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
            (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
            Tendsto δβ_sc₁ atTop (𝓝 0) →
            (∀ m : ℕ,
              swapDefect4D G_sc F_sc.wilsonPlaq
                (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
            CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
              (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) →
        ∀ (Δβ_1loop : ℝ),
          CoverLayer3ATransferCleanHyp F_sc L ℓ_conf Δβ_1loop →
          Layer3BSubExpMGFAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
            L_sc F_sc π_G L ℓ_conf Δβ_1loop →
          Nonempty (GroundedYangMills4D G L) ∧
          Nonempty (ClayCompleteYangMills4D G L) ∧
          ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
            Nonempty (ClayCompleteFaithfulYangMills4D G F_faith))) := by
  have hcur3 : ∀ {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
      [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
      [MeasurableSpace G_sc] [BorelSpace G_sc]
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      {M₀ : ℕ} [NeZero M₀]
      {β_sc₀ : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ →
      ∀ {δβ_sc : ℕ → ℝ}, (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) →
      Tendsto δβ_sc atTop (𝓝 0) →
      ∀ (m_reset : ℕ) {β_reset C_stride : ℝ},
        0 ≤ C_stride → 1 ≤ β_reset → (720 / 7) * C_stride ≤ β_reset →
        (∀ m : ℕ, m < m_reset + 5 →
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) →
        (∀ q : ℕ, m_reset ≤ q →
          β_reset ≤ faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc q ∧
          swapDefect4D G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (q + 5)) (2 * dyadicConfBase M₀ q) ≤
            swapDefect4D G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc q) (dyadicConfBase M₀ q) +
                C_stride / faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc q) →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
        UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    intro G_sc _ _ _ _ _ _ _ _ d_sc F_sc M₀ _ β_sc₀ hβ_sc₀ δβ_sc hδ_lo hδ_zero
      m_reset β_reset C_stride _hCs hβr1 h720 hbase htail
    have hcold_sc : ∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hm_init : m < m_reset + 5
        · exact hbase m hm_init
        · set q : ℕ := m - 5
          have hm_eq : m = q + 5 := by omega
          have hq_lt : q < m := by omega
          have hq_ge : m_reset ≤ q := by omega
          have hq_cold := ih q hq_lt
          obtain ⟨hβq_ge, hstep_q⟩ := htail q hq_ge
          have hβq_pos : 0 < faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc q :=
            lt_of_lt_of_le zero_lt_one (hβr1.trans hβq_ge)
          have hslack : C_stride / faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc q ≤ 7 / 720 := by
            rw [div_le_iff₀ hβq_pos]
            linarith
          have hstep7 : swapDefect4D G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (q + 5)) (2 * dyadicConfBase M₀ q) ≤
            swapDefect4D G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc q) (dyadicConfBase M₀ q) + 7 / 720 :=
            hstep_q.trans (by linarith)
          have hN_pos : 0 < dyadicConfBase M₀ q := dyadicConfBase_pos (NeZero.pos M₀) q
          let _ : NeZero (dyadicConfBase M₀ q) := ⟨hN_pos.ne'⟩
          have h16 := (selfResetting_singleStep_bar_and_harmonic_contrast.1 F_sc
            (by decide : 1 ≤ 2) hq_cold hstep7).2
          have hdyad : dyadicConfBase M₀ (q + 5) = 16 * (2 * dyadicConfBase M₀ q) := by
            unfold dyadicConfBase; ring
          rw [hm_eq, hdyad]
          exact h16
    exact ⟨hcold_sc, unboundedCold_of_faithfulTwoLoop_cold F_sc hβ_sc₀ hδ_lo hδ_zero hcold_sc⟩
  refine ⟨?_, ?_, hcur3, ?_⟩
  · intro G_sc _ _ _ _ _ _ _ _ d_sc F_sc M₀ _ β_sc₀ hβ_sc₀ δβ_sc hδ_lo hδ_zero β_reset
    have hasym := faithfulTwoLoopBetaSchedule_subseq_asymptotics F_sc one_pos (NeZero.pos M₀)
      hβ_sc₀ hδ_lo hδ_zero strictMono_id
    exact Filter.eventually_atTop.mp (hasym.2.2.1.eventually_ge_atTop β_reset)
  · intro G_sc _ _ _ _ _ _ _ _ L_sc M₀ hM₀ B_lo B_hi β_sc m_reset hwin hmem m hm
    obtain ⟨hlo, hhi⟩ := hmem m hm
    have hge : 32 * M₀ ≤ dyadicConfBase (32 * M₀) m := by
      unfold dyadicConfBase
      exact Nat.le_mul_of_pos_left _ (pow_pos two_pos m)
    have h700 : swapDefect4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (dyadicConfBase (32 * M₀) m) ≤
        1 / 700 :=
      (carrier_far L_sc.carrier (β_sc m) hM₀ (hwin hlo hhi) hge).2
    exact ⟨h700, by linarith⟩
  · intro G_sc G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L_sc d_sc F_sc L π_G hπG_ker_fin
      ℓ_conf hℓ M₀ _ β_sc₀ hβ_sc₀ δβ_sc hδ_lo hδ_zero hpost_stride
    obtain ⟨m_reset, β_reset, C_stride, hCs, hβr1, h720, hbase, htail⟩ := hpost_stride
    obtain ⟨hcold_sc, hunb⟩ :=
      hcur3 F_sc hβ_sc₀ hδ_lo hδ_zero m_reset hCs hβr1 h720 hbase htail
    refine ⟨hcold_sc, hunb, fun hlayer2A Δβ_1loop h3A h3B ↦ ?_⟩
    refine spanningCutSet_fourLayer_clayComplete4D L_sc F_sc L π_G hπG_ker_fin hℓ
      hβ_sc₀ hδ_lo hδ_zero hcold_sc hlayer2A Δβ_1loop ?_ h3B
    intro M₁ _ β_cross hβc δβ hδ_l hδ_z K hK hc
    obtain ⟨r_UV, hr_pos, hr⟩ := h3A hβc hδ_l hδ_z K hK hc
    refine ⟨r_UV, hr_pos, ?_⟩
    intro _ hk _ hδ0 hδr
    obtain ⟨ε_seq, hε0, hε⟩ := hr hk hδ0 hδr
    exact ⟨ε_seq, hε0, hε⟩

/-! ## Section 4 (`SLRP4`): Concrete `SU(2)` / `SU(3)` / `SO(3)` Checks & Foils -/

private lemma sun2_centerNeg_charPlaq_eq_neg (g : SUNGroup 2) :
    charPlaq (SUNGroup 2) (sunFundRep 2) (sunCenterElem 2 ⟨1, by decide⟩ * g) =
      -charPlaq (SUNGroup 2) (sunFundRep 2) g := by
  change (Matrix.trace (((sunCenterElem 2 ⟨1, by decide⟩ * g).1.1))).re =
    -(Matrix.trace g.1.1).re
  have hroot : sunRoot 2 ⟨1, by decide⟩ = -1 := by
    unfold sunRoot
    have harg : (2 * Real.pi * ((⟨1, by decide⟩ : Fin 2).1 : ℝ) / ((2 : ℕ) : ℝ) : ℝ) =
        Real.pi := by
      norm_num
    rw [harg]
    exact Complex.exp_pi_mul_I
  have hmat : (((sunCenterElem 2 ⟨1, by decide⟩ * g).1.1) : Matrix (Fin 2) (Fin 2) ℂ) =
      (-1 : ℂ) • g.1.1 := by
    rw [sun_coe_mul]
    change (sunRoot 2 ⟨1, by decide⟩ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * g.1.1 = _
    rw [hroot, Matrix.smul_mul, Matrix.one_mul]
  rw [hmat, Matrix.trace_smul, smul_eq_mul, neg_one_mul, Complex.neg_re]

/-- **`SLRP4` (`slrp_su2_su3_so3_peierls_reset_and_foils`, `0` open hypotheses).**
Unconditional `Rule 15.6` verification across `SUNGroup 2` (`SU(2)`), `#P1 SUNGroup 3` (`SU(3)`),
and `SONGroup 3` / `so3AdjointPlaq`, plus `ε₀ = 0`, `c_KP = 0`, and `β = 0` (`ymExpect4D ≥ 1 / 2`
refuting `Forged1`) foils. -/
theorem slrp_su2_su3_so3_peierls_reset_and_foils :
    (∀ (m : ℕ) [NeZero m] {β : ℝ}, slrpPeierlsBetaMin 2 1 3888 ≤ β →
      ∀ {k : ℕ} (S_f : Finset (Plaquette4D (boxFull4D (2 * m)))), k ≤ S_f.card →
        (3888 : ℝ) ^ k * ymExpect4D (SUNGroup 2)
            (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (boxFull4D (2 * m))
            ((roughPlaqAnimalEvent4D (sunFaithfulGaugeCarrier 2 le_rfl) 1 S_f).indicator
              fun _ ↦ (1 : ℝ)) ≤
          Real.exp (-((1 / 48) * β * (k : ℝ)))) ∧
    (∀ (m : ℕ) [NeZero m] {β : ℝ}, slrpPeierlsBetaMin 3 1 3888 ≤ β →
      ∀ {k : ℕ} (S_h : Finset (Plaquette4D (boxHalf4D (2 * m)))), k ≤ S_h.card →
        (3888 : ℝ) ^ k * ymExpect4D (SUNGroup 3)
            (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β (boxHalf4D (2 * m))
            ((roughPlaqAnimalEvent4D (sunFaithfulGaugeCarrier 3 (by decide)) 1 S_h).indicator
              fun _ ↦ (1 : ℝ)) ≤
          Real.exp (-((1 / 48) * β * (k : ℝ)))) ∧
    (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d : ℕ} (F : FaithfulGaugeCarrier G d)
      {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ) (S : Finset (Plaquette4D N)),
      ymExpect4D G F.wilsonPlaq β N
        ((roughPlaqAnimalEvent4D F 0 S).indicator fun _ ↦ (1 : ℝ)) = 1) ∧
    (∀ (β : ℝ) (k : ℕ), Real.exp (-((0 : ℝ) * β * (k : ℝ))) = 1) ∧
    (1 / 2 ≤ ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq 0 (boxFull4D 2)
        ((roughPlaqAnimalEvent4D (sunFaithfulGaugeCarrier 2 le_rfl) 2
          {(0, plane01_4D)}).indicator fun _ ↦ (1 : ℝ)) ∧
      Real.exp (-((2 / 48 : ℝ) * 0 * (1 : ℝ))) <
        (4 : ℝ) ^ (1 : ℕ) *
          ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq 0 (boxFull4D 2)
            ((roughPlaqAnimalEvent4D (sunFaithfulGaugeCarrier 2 le_rfl) 2
              {(0, plane01_4D)}).indicator fun _ ↦ (1 : ℝ))) ∧
    (so3AdjointPlaq su2CenterNegOne = 3 ∧
      so3AdjointPlaq 1 = 3 ∧
      ¬ SimplyConnectedSpace (SONGroup 3) ∧
      ∀ {β : ℝ}, 337 ≤ β → (7 : ℝ) / β ≤ 131 / 6300) := by
  refine ⟨?_, ?_, ?_, fun _ _ ↦ by simp, ?_, ?_⟩
  · intro m _ β hβ k S_f hk
    have hm_pos : 0 < 2 * m := Nat.mul_pos two_pos (NeZero.pos m)
    let _ : NeZero (2 * m) := ⟨hm_pos.ne'⟩
    have hn_full : ∀ μ : Fin 4, boxFull4D (2 * m) μ = 2 * (2 * m) := by
      intro μ; fin_cases μ <;> simp [boxFull4D]
    exact peierls_plaqAnimal_and_summedCluster_exp_le_evenBox.2.1
      (sunFaithfulGaugeCarrier 2 le_rfl) (fun _ ↦ 2 * m) hn_full
      one_pos (by norm_num) hβ S_f hk
  · intro m _ β hβ k S_h hk
    have hm_pos : 0 < 2 * m := Nat.mul_pos two_pos (NeZero.pos m)
    let _ : NeZero (2 * m) := ⟨hm_pos.ne'⟩
    have hn_half : ∀ μ : Fin 4, boxHalf4D (2 * m) μ = 2 * (if μ = 0 then m else 2 * m) := by
      intro μ; fin_cases μ <;> simp [boxHalf4D]
    exact peierls_plaqAnimal_and_summedCluster_exp_le_evenBox.2.1
      (sunFaithfulGaugeCarrier 3 (by decide)) (fun μ ↦ if μ = 0 then m else 2 * m) hn_half
      one_pos (by norm_num) hβ S_h hk
  · intro G _ _ _ _ _ _ _ _ d F N _ β S
    have huniv : roughPlaqAnimalEvent4D F 0 S = Set.univ := by
      ext U
      simp only [Set.mem_univ, iff_true]
      intro p _
      have hle := (le_abs_self _).trans
        (abs_charPlaq_le_dim G F.rep (plaquetteHolonomy4D U p))
      change 0 ≤ (d : ℝ) - charPlaq G F.rep _
      linarith
    rw [huniv, Set.indicator_univ]
    exact Aperanton.Peristrophe.ymExpect4D_const (G := G) (N := N)
      (continuous_charPlaq G F.rep) β 1
  · set F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    set N₂ := boxFull4D 2
    set p₀ : Plaquette4D N₂ := (0, plane01_4D)
    set e₀ : Link4D N₂ := (0, 0)
    set z₀ : SUNGroup 2 := sunCenterElem 2 ⟨1, by decide⟩
    let flip : (Link4D N₂ → SUNGroup 2) → (Link4D N₂ → SUNGroup 2) :=
      fun U l ↦ if l = e₀ then z₀ * U l else U l
    have hmp : MeasurePreserving flip (linkHaar4D (SUNGroup 2) N₂)
        (linkHaar4D (SUNGroup 2) N₂) := by
      have hf : ∀ l : Link4D N₂,
          MeasurePreserving (fun u : SUNGroup 2 ↦ if l = e₀ then z₀ * u else u)
            (probHaar (SUNGroup 2)) (probHaar (SUNGroup 2)) := fun l ↦ by
        by_cases hl : l = e₀
        · simp only [hl, ↓reduceIte]
          exact ⟨measurable_const_mul z₀, probHaar_mul_left (SUNGroup 2) z₀⟩
        · simp only [hl, ↓reduceIte]
          exact MeasurePreserving.id _
      exact MeasureTheory.measurePreserving_pi (fun _ : Link4D N₂ ↦ probHaar (SUNGroup 2))
        (fun _ : Link4D N₂ ↦ probHaar (SUNGroup 2)) hf
    have he1 : (shiftSite4D (0 : Site4D N₂) 0, (1 : Fin 4)) ≠ e₀ := by decide
    have he2 : (shiftSite4D (0 : Site4D N₂) 1, (0 : Fin 4)) ≠ e₀ := by decide
    have he3 : ((0 : Site4D N₂), (1 : Fin 4)) ≠ e₀ := by decide
    have hhol_flip : ∀ U : Link4D N₂ → SUNGroup 2,
        plaquetteHolonomy4D (flip U) p₀ = z₀ * plaquetteHolonomy4D U p₀ := fun U ↦ by
      unfold plaquetteHolonomy4D
      dsimp only [p₀, plane01_4D, flip]
      have he0 : ((0 : Site4D N₂), (0 : Fin 4)) = e₀ := rfl
      simp only [he0, he1, he2, he3, ↓reduceIte, mul_assoc]
    let ind : (Link4D N₂ → SUNGroup 2) → ℝ :=
      (roughPlaqAnimalEvent4D F₂ 2 {p₀}).indicator fun _ ↦ (1 : ℝ)
    have hind_meas : Measurable ind :=
      measurable_const.indicator (measurableSet_roughPlaqAnimalEvent4D F₂ 2 {p₀})
    have hind_int : Integrable ind (linkHaar4D (SUNGroup 2) N₂) := by
      refine (integrable_const (1 : ℝ)).mono' hind_meas.aestronglyMeasurable
        (Eventually.of_forall fun U ↦ ?_)
      dsimp only [ind]
      rw [Real.norm_eq_abs]
      by_cases hU : U ∈ roughPlaqAnimalEvent4D F₂ 2 {p₀}
      · rw [Set.indicator_of_mem hU, abs_one]
      · rw [Set.indicator_of_notMem hU, abs_zero]; exact zero_le_one
    have hsum_ge1 : ∀ U : Link4D N₂ → SUNGroup 2, 1 ≤ ind U + ind (flip U) := fun U ↦ by
      by_cases hx : charPlaq (SUNGroup 2) (sunFundRep 2) (plaquetteHolonomy4D U p₀) ≤ 0
      · have hU : U ∈ roughPlaqAnimalEvent4D F₂ 2 {p₀} := by
          intro p hp
          rcases Finset.mem_singleton.mp hp with rfl
          change (2 : ℝ) ≤ 2 - charPlaq (SUNGroup 2) (sunFundRep 2) (plaquetteHolonomy4D U p₀)
          linarith
        have hnn : 0 ≤ ind (flip U) := by
          dsimp only [ind]
          by_cases h2 : flip U ∈ roughPlaqAnimalEvent4D F₂ 2 {p₀}
          · rw [Set.indicator_of_mem h2]; exact zero_le_one
          · rw [Set.indicator_of_notMem h2]
        dsimp only [ind]
        rw [Set.indicator_of_mem hU]
        linarith
      · have hx_pos : 0 < charPlaq (SUNGroup 2) (sunFundRep 2) (plaquetteHolonomy4D U p₀) :=
          not_le.mp hx
        have hfl_mem : flip U ∈ roughPlaqAnimalEvent4D F₂ 2 {p₀} := by
          intro p hp
          rcases Finset.mem_singleton.mp hp with rfl
          change (2 : ℝ) ≤
            2 - charPlaq (SUNGroup 2) (sunFundRep 2) (plaquetteHolonomy4D (flip U) p₀)
          rw [hhol_flip U, sun2_centerNeg_charPlaq_eq_neg]
          linarith
        have hnn : 0 ≤ ind U := by
          dsimp only [ind]
          by_cases h1 : U ∈ roughPlaqAnimalEvent4D F₂ 2 {p₀}
          · rw [Set.indicator_of_mem h1]; exact zero_le_one
          · rw [Set.indicator_of_notMem h1]
        dsimp only [ind]
        rw [Set.indicator_of_mem hfl_mem]
        linarith
    have hint_flip : (∫ U, ind (flip U) ∂linkHaar4D (SUNGroup 2) N₂) =
        ∫ U, ind U ∂linkHaar4D (SUNGroup 2) N₂ := by
      conv_rhs => rw [← hmp.2]
      exact (integral_map hmp.1.aemeasurable hind_meas.aestronglyMeasurable).symm
    have hind_fl_int : Integrable (fun U ↦ ind (flip U)) (linkHaar4D (SUNGroup 2) N₂) := by
      refine (integrable_const (1 : ℝ)).mono' (hind_meas.comp hmp.1).aestronglyMeasurable
        (Eventually.of_forall fun U ↦ ?_)
      dsimp only [ind]
      rw [Real.norm_eq_abs]
      by_cases hU : flip U ∈ roughPlaqAnimalEvent4D F₂ 2 {p₀}
      · rw [Set.indicator_of_mem hU, abs_one]
      · rw [Set.indicator_of_notMem hU, abs_zero]; exact zero_le_one
    have hint_ge : (1 / 2 : ℝ) ≤ ∫ U, ind U ∂linkHaar4D (SUNGroup 2) N₂ := by
      have h1 : (1 : ℝ) = ∫ _U : Link4D N₂ → SUNGroup 2, (1 : ℝ) ∂linkHaar4D (SUNGroup 2) N₂ := by
        simp
      have h2 : (∫ _U, (1 : ℝ) ∂linkHaar4D (SUNGroup 2) N₂) ≤
          ∫ U, (ind U + ind (flip U)) ∂linkHaar4D (SUNGroup 2) N₂ :=
        integral_mono (integrable_const 1) (hind_int.add hind_fl_int) hsum_ge1
      rw [integral_add hind_int hind_fl_int, hint_flip] at h2
      linarith
    have hym_eq : ymExpect4D (SUNGroup 2) F₂.wilsonPlaq 0 N₂ ind =
        ∫ U, ind U ∂linkHaar4D (SUNGroup 2) N₂ := by
      unfold ymExpect4D wilsonPartition4D wilsonBoltzmann4D wilsonAction4D
      simp
    have hhalf : 1 / 2 ≤ ymExpect4D (SUNGroup 2) F₂.wilsonPlaq 0 N₂ ind := by
      rwa [hym_eq]
    refine ⟨hhalf, ?_⟩
    have hexp0 : Real.exp (-((2 / 48 : ℝ) * 0 * (1 : ℝ))) = 1 := by simp
    rw [hexp0, pow_one]
    linarith
  · refine ⟨su2_postBulk_negTrace_exp_le_and_so3_blind_foil.2.1,
      su2_postBulk_negTrace_exp_le_and_so3_blind_foil.2.2.1,
      so3_not_simplyConnectedSpace_and_guard_refusal.1, fun {β} hβ ↦ ?_⟩
    have hβ_pos : 0 < β := by linarith
    rw [div_le_iff₀ hβ_pos]
    linarith

end

end Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D
