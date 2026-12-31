/-
  SeparatedShellBridgeIICollarAndAllDGramDischarge4D.lean
  -------------------------------------------------------
  Wave-2 Module 2 (All-Arity Zero-Singleton Centering Shift, Separated-Shell / Combes-Thomas
  Collar Discharge of S8 across Spin(4k) & All 10 Central Quotients, and Normalized All-D Gram
  Filtration for S7 #43 on Wilson's Weight — Zero New ...Hyp Wrappers):
    1. Exact all-arity (n >= 2) binomial centering-shift identity on ymExpect4D / siteCorr with
       every singleton (|S| = 1) term vanishing identically (= delta_mu^2 at n = 2, zero n = 1 or
       coincident L^2 moments), plus direct S8 centering-shift decay from mean-difference decay
       and separated (2 <= |S| < n) sub-correlator bounds;
    2. Direct discharge of S8 (SeparatedShellCollarBridgeIIHyp, SeparatedShellSpin4kCollarHyp, and
       CombesThomasGoodEventCollarHyp) from m-uniform ball Combes-Thomas collar decay (discharging
       R = 2^(m/2) quartic-collar decay with zero spectator L^2 premise), zero-singleton centering
       shift, and separated-shell / near-insertion bounds, welded with
       nineCyclicSC_families_layer3A_unconditional across all 20 compact simple Lie group families;
    3. Normalized Gram diagonal-dominance LinearIndependent theorem across arbitrary scaling-
       dimension hierarchies (Delta_k = 4 * k), discharging S7 #43's all-D filtration and ICSM3a's
       Gram margin even when the single-scale unnormalized ratio (D - 1) * eps / v diverges.
-/
import Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
import Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D
import Aperanton.FreeBaseTowerClassLayer3BReduction4D

/-!
# SeparatedShellBridgeIICollarAndAllDGramDischarge4D: the grade at entry

GRADE AT ENTRY (2026-12-08, the desk; root 947; the text read has the digest
1496829997 106202).

WHAT IT BINDS. The site correlators of Wilson's weight of a cover group at the couplings of
the two-loop schedule (siteCorr, ymExpect4D, fieldMean on the cubes of the two-loop torus
tower), the affinely rescaled plaquette cell field of the target group pulled back to the
cover, the sheet-tamed cover plaquette weight sheetTamedCoverPlaq, the Duhamel covariance
pair of the collar of a ball (duhamelActionCovPair, ballCollarAction) on the shifted
spanning-cut-set event, the Wall-3A statements SeparatedShellCollarBridgeIIHyp and
CombesThomasGoodEventCollarHyp, the twenty families, and Gram matrices of channel vectors
in a Hilbert space.

WHAT IT PROVES.
(1) allArity_siteCorr_centering_shift_eq_empty_add_geTwo: for a continuous site field with
    mean 0 under Wilson's weight and a constant shift delta, the n-point site correlator of
    the shifted field minus that of the field is delta^n plus the sum over the subsets S
    with 2 <= |S| < n of delta^(n - |S|) times the mean of the product over S (no subset of
    one element enters); at n = 2 the difference is delta^2.
(2) bridgeII_centering_shift_tendsto_zero_of_meanDiff_and_subCorr: FROM the hypothesis that
    the rescaled difference of the two field means tends to 0 and a bound B_sub on the
    means of the sub-products on the off-diagonal shell: the difference of the two centred
    n-point correlators is at most a sequence that tends to 0.
(3) separatedShellCollarBridgeII_of_combesThomas_near4_and_meanShift: FROM the hypothesis
    hct_ball (a bound C_ct B_f (1 + |beta| B_s) e^(-gamma R) of the Duhamel covariance pair
    of the collar of every ball on the shifted spanning-cut-set event, uniform in the side
    and in the plaquette weight) and the hypothesis hsched (along every cold two-loop
    schedule of the cover: the collar bound of the correlators when the kernel is not
    trivial, the decay of the rescaled mean difference, the bound of the sub-products and
    the near-insertion bounds): the Wall-3A statement SeparatedShellCollarBridgeIIHyp.
(4) spin4k_and_all20_wall3A_of_combesThomas_near4_and_meanShift: for the nine families with
    cyclic centre and simply connected group the two ratios are 1; every family is in one
    of the three cases (cyclic and simply connected; Spin(4k) with the coupling ratio 1/2;
    a central quotient).
(5) linearIndependent_of_normalized_gram_margin,
    dim_filtration_unbounded_of_normalized_gram_margin: D vectors of a complex inner
    product space with positive norms and normalized off-diagonal Gram entries at most eta,
    (D - 1) eta < 1, are linearly independent; FROM such a normalized Gram bound for the
    channel vectors at every D (hnorm_gram): the unbounded dimension filtration (the clause
    43 of root 937's list).
(6) d3_scaling_hierarchy_normalized_gram_and_zeroMeanShift_checks: instances (the margin
    2 * (1/4) < 1; the n = 2 shift delta^2 for SU(2); the ratio 1/2 of Spin(8); pi_1 order
    2 of SO(5)).

HOW IT MEETS THE OTHER ROOTS. It works on the statement S8 of the finish line's list (the
collar statement of the central quotients and of Spin(4k)) and on the clause 43 of S7: S8
is reduced to the collar decay hct_ball and the schedule hypothesis hsched; the centring
shift, which root 938 took inside its bridge hypotheses, is an exact identity here.
Against the scoreboard (root 941): it concerns the groups that are not simply connected,
which the scoreboard does not cover; none of the six hypotheses is removed.

ITS STRENGTH. (1), (4), (6) and the first statement of (5) have no hypothesis beyond their
domains. (2), (3) and the second statement of (5) take the hypotheses named there: the
exponential collar decay of the Duhamel covariance pair on the good event, the decay of the
mean difference, the bounds of the sub-products and of the near insertions, the normalized
Gram bound; no statement of the module derives them.

THE DOMAIN OF ITS THEOREMS. (1): every compact group with a continuous plaquette weight,
every cube, arity n >= 2. (2), (3): a cover group with a faithful carrier and a continuous
homomorphism onto a compact connected simple Lie group with finite kernel, the two-loop
torus tower, positive confinement scale. (4): the twenty families. (5): complex inner
product spaces; compact connected simple Lie groups for the filtration.

THE CONTROL WORKS: the false claim (the n = 2 shift identity delta^2 for the constant field
1, whose mean under Wilson's weight is 1 and not 0, with the mean hypothesis passed as rfl)
is rejected with a type mismatch at the claim, LEAN_RC=1.

The header of the module names no declaration in code marks; its probe has eight axiom
statements, every one inside the standard three.
-/

set_option autoImplicit false

namespace Aperanton.SeparatedShellBridgeIICollarAndAllDGramDischarge4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.AdjointCompactSimpleGroup4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D
open Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D

noncomputable section

/-!
## Section 1: Exact All-Arity Zero-Singleton Centering-Shift Identity on Wilson's Weight

* `allArity_siteCorr_centering_shift_eq_empty_add_geTwo`
* `bridgeII_centering_shift_tendsto_zero_of_meanDiff_and_subCorr`
-/

/-- **Exact All-Arity `n ≥ 2` Binomial Centering-Shift Identity (`|S| = 1` Vanishing):**
    For any zero-mean continuous field `Φ_pull` (`ymExpect4D G_sc s_sc β_sc (cube4 M) (Φ_pull x) =
    0` at every site `x`) and constant shift `δ_μ : ℝ`, expanding
    `siteCorr ... (Φ_pull + δ_μ) n y - siteCorr ... Φ_pull n y` cancels `S = Finset.univ` and
    annihilates **every singleton `S.card = 1` term**, leaving solely `δ_μ ^ n` (`S = ∅`) plus
    separated sub-correlators of cardinality `2 ≤ S.card < n` (and equaling `δ_μ ^ 2` identically
    at `n = 2`). -/
theorem allArity_siteCorr_centering_shift_eq_empty_add_geTwo
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {s_sc : G_sc → ℝ} (hs_sc : Continuous s_sc) (β_sc : ℝ)
    {M : ℕ} [NeZero M] (a_sp : ℝ)
    (Φ_pull : Site4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ)
    (hΦ_cont : ∀ x : Site4D (cube4 M), Continuous (Φ_pull x))
    (hΦ_mean0 : ∀ x : Site4D (cube4 M),
      ymExpect4D G_sc s_sc β_sc (cube4 M) (Φ_pull x) = 0)
    (δ_μ : ℝ) :
    (∀ {n : ℕ}, 2 ≤ n → ∀ (y : SpacetimeN n),
      siteCorr s_sc β_sc (cube4 M) a_sp (fun x U ↦ Φ_pull x U + δ_μ) n y -
        siteCorr s_sc β_sc (cube4 M) a_sp Φ_pull n y =
      δ_μ ^ n +
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun S ↦ 2 ≤ S.card ∧ S.card < n),
          δ_μ ^ (n - S.card) *
            ymExpect4D G_sc s_sc β_sc (cube4 M)
              (fun U ↦ ∏ i ∈ S,
                Φ_pull (idxSite (cube4 M) (cellIdx a_sp n y i)) U)) ∧
    (∀ y : SpacetimeN 2,
      siteCorr s_sc β_sc (cube4 M) a_sp (fun x U ↦ Φ_pull x U + δ_μ) 2 y -
        siteCorr s_sc β_sc (cube4 M) a_sp Φ_pull 2 y = δ_μ ^ 2) := by
  have hall : ∀ {n : ℕ}, 2 ≤ n → ∀ (y : SpacetimeN n),
      siteCorr s_sc β_sc (cube4 M) a_sp (fun x U ↦ Φ_pull x U + δ_μ) n y -
        siteCorr s_sc β_sc (cube4 M) a_sp Φ_pull n y =
      δ_μ ^ n +
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun S ↦ 2 ≤ S.card ∧ S.card < n),
          δ_μ ^ (n - S.card) *
            ymExpect4D G_sc s_sc β_sc (cube4 M)
              (fun U ↦ ∏ i ∈ S,
                Φ_pull (idxSite (cube4 M) (cellIdx a_sp n y i)) U) := by
    intro n hn y
    set σ : Fin n → Site4D (cube4 M) := fun i ↦ idxSite (cube4 M) (cellIdx a_sp n y i)
    have hpt_expand : ∀ U : Link4D (cube4 M) → G_sc,
        (∏ i : Fin n, (Φ_pull (σ i) U + δ_μ)) - (∏ i : Fin n, Φ_pull (σ i) U) =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase Finset.univ,
            δ_μ ^ (n - S.card) * ∏ i ∈ S, Φ_pull (σ i) U := fun U ↦ by
      have hpa := Finset.prod_add (fun i : Fin n ↦ Φ_pull (σ i) U) (fun _ ↦ δ_μ)
        (Finset.univ : Finset (Fin n))
      have hpows : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
        ext S; simp
      rw [hpows] at hpa
      have hterm : ∀ S : Finset (Fin n),
          (∏ i ∈ S, Φ_pull (σ i) U) * (∏ _i ∈ (Finset.univ : Finset (Fin n)) \ S, δ_μ) =
            δ_μ ^ (n - S.card) * ∏ i ∈ S, Φ_pull (σ i) U := fun S ↦ by
        rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin, mul_comm]
      simp_rw [hterm] at hpa
      rw [hpa, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Finset.univ)]
      simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul,
        add_sub_cancel_left]
    have hcont_sh : Continuous (fun U ↦ ∏ i : Fin n, (Φ_pull (σ i) U + δ_μ)) :=
      continuous_finsetProd _ fun i _ ↦ (hΦ_cont (σ i)).add continuous_const
    have hcont_p : Continuous (fun U ↦ ∏ i : Fin n, Φ_pull (σ i) U) :=
      continuous_finsetProd _ fun i _ ↦ hΦ_cont (σ i)
    unfold siteCorr siteCorrSites
    change ymExpect4D G_sc s_sc β_sc (cube4 M) (fun U ↦ ∏ i : Fin n, (Φ_pull (σ i) U + δ_μ)) -
        ymExpect4D G_sc s_sc β_sc (cube4 M) (fun U ↦ ∏ i : Fin n, Φ_pull (σ i) U) = _
    rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hs_sc β_sc (cube4 M)
      hcont_sh hcont_p]
    have hcongr := congrArg (ymExpect4D G_sc s_sc β_sc (cube4 M)) (funext hpt_expand)
    rw [hcongr]
    -- Push `ymExpect4D` inside the finite subset sum
    have hsum_ym : ∀ (𝒜 : Finset (Finset (Fin n))),
        ymExpect4D G_sc s_sc β_sc (cube4 M)
          (fun U ↦ ∑ S ∈ 𝒜, δ_μ ^ (n - S.card) * ∏ i ∈ S, Φ_pull (σ i) U) =
        ∑ S ∈ 𝒜, δ_μ ^ (n - S.card) *
          ymExpect4D G_sc s_sc β_sc (cube4 M) (fun U ↦ ∏ i ∈ S, Φ_pull (σ i) U) := by
      intro 𝒜
      induction 𝒜 using Finset.cons_induction with
      | empty =>
          simpa only [Finset.sum_empty] using
            Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_sc β_sc (cube4 M) 0
      | cons S₀ 𝒜 hnot ih =>
          simp_rw [Finset.sum_cons]
          have hc1 : Continuous (fun U ↦ δ_μ ^ (n - S₀.card) * ∏ i ∈ S₀, Φ_pull (σ i) U) :=
            continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hΦ_cont (σ i))
          have hc2 : Continuous (fun U ↦
              ∑ S ∈ 𝒜, δ_μ ^ (n - S.card) * ∏ i ∈ S, Φ_pull (σ i) U) :=
            continuous_finsetSum _ fun S _ ↦
              continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hΦ_cont (σ i))
          rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G_sc hs_sc β_sc (cube4 M) hc1 hc2,
            Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, ih]
    rw [hsum_ym]
    -- Split `erase univ` into `∅`, singletons (`S.card = 1`, all `0`), and `2 ≤ S.card < n`
    have hnot_univ_empty : (∅ : Finset (Fin n)) ∈
        (Finset.univ : Finset (Finset (Fin n))).erase Finset.univ := by
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro hemp
      have hc := congrArg Finset.card hemp
      simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hc
      omega
    rw [← Finset.add_sum_erase _ _ hnot_univ_empty]
    have hemp_val : δ_μ ^ (n - (∅ : Finset (Fin n)).card) *
        ymExpect4D G_sc s_sc β_sc (cube4 M)
          (fun U ↦ ∏ i ∈ (∅ : Finset (Fin n)), Φ_pull (σ i) U) = δ_μ ^ n := by
      simp only [Finset.card_empty, Nat.sub_zero, Finset.prod_empty]
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_sc β_sc (cube4 M) 1, mul_one]
    rw [hemp_val]
    congr 1
    symm
    refine Finset.sum_subset
      (fun S hS ↦ by
        rw [Finset.mem_filter] at hS
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨?_, ?_, Finset.mem_univ S⟩
        · intro he
          subst he
          simp at hS
        · intro hu
          subst hu
          simp [Fintype.card_fin] at hS)
      (fun S hS hnot ↦ ?_)
    rw [Finset.mem_erase, Finset.mem_erase] at hS
    rw [Finset.mem_filter] at hnot
    have hlt_n : S.card < n := by
      have hle : S.card ≤ n := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_le_card (Finset.subset_univ S)
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        apply hS.2.1
        exact Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
          (by simp [Fintype.card_fin, heq])
      · exact hlt
    have hpos_card : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS.1)
    have hcard1 : S.card = 1 := by
      by_contra hne1
      exact hnot ⟨Finset.mem_univ S, by omega, hlt_n⟩
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard1
    simp only [Finset.prod_singleton]
    rw [hΦ_mean0 (σ i₀), mul_zero]
  refine ⟨hall, fun y ↦ ?_⟩
  rw [hall (le_rfl : 2 ≤ 2) y]
  have hemp2 : (Finset.univ : Finset (Finset (Fin 2))).filter
      (fun S ↦ 2 ≤ S.card ∧ S.card < 2) = ∅ := by
    ext S; simp; omega
  rw [hemp2, Finset.sum_empty, add_zero]

/-- **Direct `S8` Centering-Shift Decay on Wilson's Weight (`0` `n = 1` or Coincident `L^2`
    Moments):**
    Applies `allArity_siteCorr_centering_shift_eq_empty_add_geTwo` to
    `Φ_pull = aff Z_Gm μ_sc (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))` and
    `δ_μ = Z_Gm * (μ_sc - μ_tamed)` (`aff Z_Gm μ_tamed = Φ_pull + δ_μ`), proving that whenever
    `Z_Gm m * (μ_sc m - μ_tamed m) → 0` and separated sub-correlators (`2 ≤ S.card < n`) on
    `offDiagShell4D n δ` are bounded by `B_sub`, the `ε_cent` difference in
    `SeparatedShellCollarBridgeIIHyp` (`S8`) decays to `0`. -/
theorem bridgeII_centering_shift_tendsto_zero_of_meanDiff_and_subCorr
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    [Fintype π_G.ker]
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross Δβ : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    {n : ℕ} (hn : 2 ≤ n) {δ B_sub : ℝ} (hB_nn : 0 ≤ B_sub)
    (hmean_diff_zero : Tendsto (fun m : ℕ ↦
      canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m *
        (fieldMean F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ)
          (cube4 (twoLoopTorusSide M₁ K m))
          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) -
        fieldMean
          (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ m)
            (superAlphaSchedule (centralKernelPlaqGap F_sc π_G)
              (twoLoopSpacing ℓ_conf M₁) m))
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))))
      atTop (𝓝 0))
    (hsub_bdd : ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
      y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
      ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun S ↦ 2 ≤ S.card ∧ S.card < n),
        |ymExpect4D G_sc F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ)
          (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ ∏ i ∈ S,
            aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
              (fieldMean F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ)
                (cube4 (twoLoopTorusSide M₁ K m))
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
              (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U)| ≤ B_sub) :
    ∃ ε_cent : ℕ → ℝ,
      (∀ m : ℕ, 0 ≤ ε_cent m) ∧
      Tendsto ε_cent atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
              (fieldMean
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (superAlphaSchedule (centralKernelPlaqGap F_sc π_G)
                    (twoLoopSpacing ℓ_conf M₁) m))
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y -
          siteCorr F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
              (fieldMean F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ)
                (cube4 (twoLoopTorusSide M₁ K m))
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤ ε_cent m := by
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + Δβ
  let α_seq := superAlphaSchedule (centralKernelPlaqGap F_sc π_G) a_lat
  let δ_μ : ℕ → ℝ := fun m ↦
    canonicalCubeScale (killingRatio L) a_lat m *
      (fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) -
      fieldMean (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m))
        (β_G m) (cube4 (twoLoopTorusSide M₁ K m))
        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
  let 𝒮 : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ 2 ≤ S.card ∧ S.card < n)
  let ε_cent : ℕ → ℝ := fun m ↦
    |δ_μ m| ^ n + ∑ S ∈ 𝒮, |δ_μ m| ^ (n - S.card) * B_sub
  have hε_nn : ∀ m : ℕ, 0 ≤ ε_cent m := fun m ↦
    add_nonneg (pow_nonneg (abs_nonneg _) n)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) hB_nn)
  have hδ_abs0 : Tendsto (fun m : ℕ ↦ |δ_μ m|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hmean_diff_zero.abs
  have hpow0 : ∀ k : ℕ, 1 ≤ k → Tendsto (fun m : ℕ ↦ |δ_μ m| ^ k) atTop (𝓝 0) := by
    intro k hk
    have hk_ne : k ≠ 0 := Nat.ne_of_gt hk
    simpa only [zero_pow hk_ne] using hδ_abs0.pow k
  have hε_zero : Tendsto ε_cent atTop (𝓝 0) := by
    have h1 := hpow0 n (by omega)
    have h2 : Tendsto (fun m : ℕ ↦ ∑ S ∈ 𝒮, |δ_μ m| ^ (n - S.card) * B_sub) atTop (𝓝 0) := by
      have hs : Tendsto (fun m : ℕ ↦ ∑ S ∈ 𝒮, |δ_μ m| ^ (n - S.card) * B_sub)
          atTop (𝓝 (∑ _S ∈ 𝒮, (0 : ℝ))) :=
        tendsto_finsetSum 𝒮 fun S hS ↦ by
          have hlt : S.card < n := (Finset.mem_filter.mp hS).2.2
          simpa only [zero_mul] using (hpow0 (n - S.card) (by omega)).mul_const B_sub
      simpa only [Finset.sum_const_zero] using hs
    simpa only [add_zero] using h1.add h2
  refine ⟨ε_cent, hε_nn, hε_zero, ?_⟩
  have hsF_c : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hsP_c : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  filter_upwards [hsub_bdd] with m hm y hy_sh hy_bl
  have : NeZero (twoLoopTorusSide M₁ K m) :=
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  set M_m := twoLoopTorusSide M₁ K m
  set Z_m := canonicalCubeScale (killingRatio L) a_lat m
  set μ_sc := fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
  set μ_tm := fieldMean (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m))
    (β_G m) (cube4 M_m) (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
  let Φ_pull : Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
    aff Z_m μ_sc (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
  have hΦ_cont : ∀ x : Site4D (cube4 M_m), Continuous (Φ_pull x) := fun x ↦
    continuous_const.mul ((continuous_plaqCubeCellField hsP_c x).sub continuous_const)
  have hΦ_mean0 : ∀ x : Site4D (cube4 M_m),
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (Φ_pull x) = 0 := fun x ↦ by
    have hsh : ∀ (z v : Site4D (cube4 M_m)) (U : Link4D (cube4 M_m) → G_sc),
        plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) (z + v) (shiftConfig v U) =
          plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) z U :=
      plaqCubeCellField_shift (L.carrier.wilsonPlaq ∘ π_G)
    have hfn : plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) x =
        fun U ↦ plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 (shiftConfig (-x) U) := by
      funext U
      have h := hsh x (-x) U
      rw [add_neg_cancel] at h
      exact h.symm
    have hex_eq : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) x) = μ_sc := by
      dsimp only [μ_sc, fieldMean]
      rw [hfn, Aperanton.Peristrophe.ymExpect4D_shiftConfig (G := G_sc) F_sc.wilsonPlaq
        (β_sc m) (-x)]
    dsimp only [Φ_pull]; unfold aff
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hsF_c (β_sc m) (cube4 M_m)
        (continuous_plaqCubeCellField hsP_c x) continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hsF_c (β_sc m) (cube4 M_m) μ_sc,
      hex_eq, sub_self, mul_zero]
  have haff_eq : aff Z_m μ_tm (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) =
      fun x U ↦ Φ_pull x U + δ_μ m := by
    funext x U
    dsimp only [Φ_pull, δ_μ, Z_m, μ_sc, μ_tm]
    unfold aff
    ring
  rw [haff_eq,
    (allArity_siteCorr_centering_shift_eq_empty_add_geTwo hsF_c (β_sc m) (a_lat m)
      Φ_pull hΦ_cont hΦ_mean0 (δ_μ m)).1 hn y]
  calc |δ_μ m ^ n + ∑ S ∈ 𝒮, δ_μ m ^ (n - S.card) *
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (fun U ↦ ∏ i ∈ S,
              Φ_pull (idxSite (cube4 M_m) (cellIdx (a_lat m) n y i)) U)|
      ≤ |δ_μ m ^ n| + |∑ S ∈ 𝒮, δ_μ m ^ (n - S.card) *
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (fun U ↦ ∏ i ∈ S,
              Φ_pull (idxSite (cube4 M_m) (cellIdx (a_lat m) n y i)) U)| :=
        abs_add_le _ _
    _ ≤ |δ_μ m| ^ n + ∑ S ∈ 𝒮, |δ_μ m| ^ (n - S.card) * B_sub := by
        rw [abs_pow]
        refine add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun S hS ↦ ?_))
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (hm y hy_sh hy_bl S hS) (pow_nonneg (abs_nonneg _) _)

/-!
## Section 2: Direct Discharge of S8 (Separated-Shell Collar) & All-20-Family Wall 3A

* `separatedShellCollarBridgeII_of_combesThomas_near4_and_meanShift`
* `spin4k_and_all20_wall3A_of_combesThomas_near4_and_meanShift`
-/

private lemma dyadic_quartic_combesThomas_tendsto_zero_ssbg
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf C_ct γ_ct : ℝ} (hℓ : 0 < ℓ_conf) (hCct : 0 < C_ct) (hγ : 0 < γ_ct)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (Δβ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let Z_G := canonicalCubeScale (killingRatio L) a_lat
    let Z_sc := fun m : ℕ ↦ killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
    let β_sc := fun m : ℕ ↦
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ
    Tendsto (fun m : ℕ ↦
      2 * (2 * max |Z_G m| |Z_sc m|) ^ (n - 1) *
        (768 * ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 *
          (C_ct * cubeQuarticSupBound F_sc L (a_lat m) * (1 + |β_sc m| * (d_sc : ℝ)) *
            Real.exp (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ))))))
      atTop (𝓝 0) := by
  intro a_lat Z_G Z_sc β_sc
  have hM1_pos : 0 < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
  have hkL_pos : 0 < killingRatio L := killingRatio_pos L
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hamp_pos : 0 < killingAmplitudeRatio F_sc L :=
    (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
  set c₁ := oneLoopBetaSlope4D G L
  have hc₁_pos : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hβ_props := twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo
  have hδ_lt1 : ∀ᶠ m : ℕ in atTop, |δβ m| ≤ 1 :=
    (hδ_zero.eventually (Metric.ball_mem_nhds 0 one_pos)).mono fun m hm ↦ by
      rw [Real.dist_eq, sub_zero] at hm; exact hm.le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) (by linarith only [Real.exp_one_gt_d9])
  let C_G : ℝ := |β_cross| + c₁ + c₁ * (|β_cross| / c₁ + 1) + 2
  have hCG_pos : 0 < C_G := by dsimp only [C_G]; positivity
  have hrK_pos : 0 < killingCouplingRatio F_sc L := div_pos F_sc.hc_R_pos (killingRatio_pos L)
  let C_sc : ℝ := 1 + (killingCouplingRatio F_sc L * C_G + |Δβ| + 1) * ((d_sc : ℝ) + 1)
  have hCsc_pos : 0 < C_sc := by dsimp only [C_sc]; positivity
  let C_Zmax : ℝ := 2 * max ((killingRatio L)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)
    (killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)) + 1
  have hCZmax_pos : 0 < C_Zmax := by
    have hm_nn : 0 ≤ max ((killingRatio L)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)
        (killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)) :=
      le_max_of_le_left (by positivity)
    dsimp only [C_Zmax]; linarith
  let C_Dq : ℝ := (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4 *
    (2 * (killingRatio L)⁻¹ + 2 * killingAmplitudeRatio F_sc L * (F_sc.c_R)⁻¹) + 1
  have hCDq_pos : 0 < C_Dq := by dsimp only [C_Dq]; positivity
  -- Stretched exponential `X ^ K * exp(-γ_ct * X) → 0` along `X = 2 ^ (m / 2)`
  let K_pow : ℕ := 4 + 2 * (4 * n + 3)
  have hu_top : Tendsto (fun m : ℕ ↦ γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ)) atTop atTop := by
    have hdiv_top : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun m hm ↦ by omega⟩
    have h2_top : Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    exact Tendsto.const_mul_atTop hγ (h2_top.comp hdiv_top)
  let K_maj : ℝ := 2 * C_Zmax ^ (n - 1) * (768 * 27 * C_ct * C_Dq * C_sc) *
    (9 * (2 : ℝ) ^ (4 * n + 3) * (γ_ct⁻¹) ^ K_pow)
  have hmaj0 : Tendsto (fun m : ℕ ↦
      K_maj * ((γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ)) ^ K_pow *
        Real.exp (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ))))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K_pow).comp hu_top).const_mul K_maj
  refine squeeze_zero' (Eventually.of_forall fun m ↦ ?_) ?_ hmaj0
  · have hDq_nn : 0 ≤ cubeQuarticSupBound F_sc L (a_lat m) := by
      unfold cubeQuarticSupBound; positivity
    exact mul_nonneg (mul_nonneg zero_le_two
      (pow_nonneg (mul_nonneg zero_le_two (le_max_of_le_left (abs_nonneg _))) _))
      (mul_nonneg (by positivity) (by positivity))
  · filter_upwards [hδ_lt1] with m hδ1
    set X : ℝ := ((2 ^ (m / 2) : ℕ) : ℝ)
    have hX_ge1 : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr Nat.one_le_two_pow
    have hhalf_ge : (2 : ℝ) ^ m ≤ 2 * X ^ 2 := by
      dsimp only [X]; push_cast; rw [← pow_mul]
      calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * (m / 2) + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 2 * (2 : ℝ) ^ ((m / 2) * 2) := by rw [pow_succ, mul_comm 2 (m / 2), mul_comm]
    have hm1_le : (m : ℝ) + 1 ≤ 3 * X ^ 2 := by
      have h1 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m + 1 := by
        exact_mod_cast Nat.add_le_add_right m.lt_two_pow_self.le 1
      have hX2 : (1 : ℝ) ≤ X ^ 2 := by
        simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hX_ge1 2
      linarith
    have ha_eq : a_lat m = (ℓ_conf / (M₁ : ℝ)) * ((2 : ℝ) ^ m)⁻¹ := by
      dsimp only [a_lat]; unfold twoLoopSpacing dyadicConfBase
      push_cast; field_simp [hM1_pos.ne']
    have hZmax_le : (2 * max |Z_G m| |Z_sc m|) ^ (n - 1) ≤
        C_Zmax ^ (n - 1) * ((2 : ℝ) ^ (4 * (n - 1))) ^ m := by
      have hg1 : |Z_G m| =
          ((killingRatio L)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4) * ((2 : ℝ) ^ 4) ^ m := by
        dsimp only [Z_G]; unfold canonicalCubeScale
        rw [ha_eq, mul_inv, inv_inv, mul_pow, abs_mul, abs_of_pos (inv_pos.mpr hkL_pos),
          abs_mul, abs_pow, abs_inv, abs_of_pos (div_pos hℓ hM1_pos),
          abs_pow, abs_of_pos (pow_pos two_pos m), ← pow_mul, mul_comm m 4, pow_mul, mul_assoc]
      have hg2 : |Z_sc m| =
          (killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)) *
            ((2 : ℝ) ^ 4) ^ m := by
        dsimp only [Z_sc]; unfold canonicalCubeScale
        rw [ha_eq, mul_inv, inv_inv, mul_pow, abs_mul, abs_of_pos hamp_pos, abs_mul,
          abs_of_pos (inv_pos.mpr hcR_pos),
          abs_mul, abs_pow, abs_inv, abs_of_pos (div_pos hℓ hM1_pos),
          abs_pow, abs_of_pos (pow_pos two_pos m), ← pow_mul, mul_comm m 4, pow_mul]
        ring
      have h1 : 2 * max |Z_G m| |Z_sc m| ≤ C_Zmax * ((2 : ℝ) ^ 4) ^ m := by
        rw [hg1, hg2, ← max_mul_of_nonneg _ _ (by positivity), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp only [C_Zmax]; linarith) (by positivity)
      calc _ ≤ (C_Zmax * ((2 : ℝ) ^ 4) ^ m) ^ (n - 1) :=
            pow_le_pow_left₀ (mul_nonneg zero_le_two (le_max_of_le_left (abs_nonneg _))) h1 _
        _ = C_Zmax ^ (n - 1) * ((2 : ℝ) ^ (4 * (n - 1))) ^ m := by
            rw [mul_pow]; congr 1; rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hDq_le : cubeQuarticSupBound F_sc L (a_lat m) ≤ C_Dq * ((2 : ℝ) ^ 4) ^ m := by
      unfold cubeQuarticSupBound
      rw [ha_eq, abs_mul, abs_inv, abs_of_pos (div_pos hℓ hM1_pos),
        abs_of_pos (pow_pos two_pos m), mul_inv, inv_inv, mul_pow,
        ← pow_mul, mul_comm m 4, pow_mul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by dsimp only [C_Dq]; linarith) (by positivity)
    have hrad3_le : ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 ≤ 27 * ((2 : ℝ) ^ 3) ^ m := by
      have h2m : X ≤ (2 : ℝ) ^ m := by
        dsimp only [X]; push_cast
        exact pow_le_pow_right₀ (by norm_num) (Nat.div_le_self m 2)
      have hp : ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ m := by
        have hc : ((2 ^ (m / 2) + 2 : ℕ) : ℝ) = X + 2 := by dsimp only [X]; push_cast; rfl
        have h1_le2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        linarith
      calc ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 ≤ (3 * (2 : ℝ) ^ m) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hp 3
        _ = 27 * ((2 : ℝ) ^ 3) ^ m := by
            rw [mul_pow, ← pow_mul, mul_comm m 3, pow_mul]; norm_num
    have hβ_sc_le : 1 + |β_sc m| * (d_sc : ℝ) ≤ C_sc * ((m : ℝ) + 1) ^ 2 := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [hm_nn]
      have hm1_sq : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_right (by linarith only [hm_nn]) hm1_ge1
      have hβG_pos : 0 < twoLoopBetaSchedule G L β_cross δβ m := hβ_props.2.1 m
      have hβG_lin : twoLoopBetaSchedule G L β_cross δβ m ≤ C_G * ((m : ℝ) + 1) := by
        unfold twoLoopBetaSchedule
        have hb_ge2 : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁_pos).mpr (by linarith only [hβc])
        have harg_pos : 1 < β_cross / c₁ + (m : ℝ) * Real.log 2 := by
          have hml_nn : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm_nn hlog2_pos.le
          linarith only [hb_ge2, hml_nn]
        have hlog_le : Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
            (|β_cross| / c₁ + 1) * ((m : ℝ) + 1) := by
          have hsub := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one harg_pos)
          have hb_le : β_cross / c₁ ≤ |β_cross| / c₁ :=
            div_le_div_of_nonneg_right (le_abs_self β_cross) hc₁_pos.le
          have hmlg : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2_lt1.le hm_nn
          have hq : 0 ≤ (|β_cross| / c₁) * (m : ℝ) := by positivity
          have hrhs_exp : (|β_cross| / c₁ + 1) * ((m : ℝ) + 1) =
              |β_cross| / c₁ + (|β_cross| / c₁) * (m : ℝ) + (m : ℝ) + 1 := by ring
          linarith only [hsub, hb_le, hmlg, hq, hrhs_exp]
        have h2l : c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
            c₁ * ((|β_cross| / c₁ + 1) * ((m : ℝ) + 1)) := by
          have hlg_nn : 0 ≤ Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
            (Real.log_pos harg_pos).le
          exact (mul_le_mul_of_nonneg_right
            (by linarith only [hc₁_pos] : c₁ * (51 / 121 : ℝ) ≤ c₁) hlg_nn).trans
            (mul_le_mul_of_nonneg_left hlog_le hc₁_pos.le)
        have hδ_hi : δβ m ≤ 1 := le_of_abs_le hδ1
        have hbc_m : β_cross ≤ |β_cross| * ((m : ℝ) + 1) :=
          (le_abs_self β_cross).trans (le_mul_of_one_le_right (abs_nonneg _) hm1_ge1)
        have hmc : (m : ℝ) * (c₁ * Real.log 2) ≤ c₁ * (m : ℝ) := by
          rw [← mul_assoc, mul_comm (m : ℝ) c₁]
          exact (mul_le_mul_of_nonneg_left hlog2_lt1.le
            (mul_nonneg hc₁_pos.le hm_nn)).trans_eq (mul_one _)
        have hcG_exp : C_G * ((m : ℝ) + 1) =
            |β_cross| * ((m : ℝ) + 1) + c₁ * (m : ℝ) + c₁ +
              c₁ * ((|β_cross| / c₁ + 1) * ((m : ℝ) + 1)) + 2 * (m : ℝ) + 2 := by
          dsimp only [C_G]; ring
        linarith only [hbc_m, hmc, h2l, hδ_hi, hm_nn, hc₁_pos, hcG_exp]
      have hβG_sq : |twoLoopBetaSchedule G L β_cross δβ m| ≤ C_G * ((m : ℝ) + 1) ^ 2 := by
        rw [abs_of_pos hβG_pos]
        exact hβG_lin.trans (mul_le_mul_of_nonneg_left hm1_sq hCG_pos.le)
      have htri := abs_add_le
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m) Δβ
      rw [abs_mul, abs_of_pos hrK_pos] at htri
      have hm_sq_ge1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := hm1_ge1.trans hm1_sq
      have hm1 := mul_le_mul_of_nonneg_left hβG_sq hrK_pos.le
      have hm2 : |Δβ| ≤ |Δβ| * ((m : ℝ) + 1) ^ 2 :=
        le_mul_of_one_le_right (abs_nonneg _) hm_sq_ge1
      have hβsc_sq : |β_sc m| ≤ (killingCouplingRatio F_sc L * C_G + |Δβ|) *
          ((m : ℝ) + 1) ^ 2 := by
        have hsum : killingCouplingRatio F_sc L * (C_G * ((m : ℝ) + 1) ^ 2) +
            |Δβ| * ((m : ℝ) + 1) ^ 2 =
            (killingCouplingRatio F_sc L * C_G + |Δβ|) * ((m : ℝ) + 1) ^ 2 := by ring
        dsimp only [β_sc]
        linarith only [htri, hm1, hm2, hsum]
      have hp := mul_le_mul_of_nonneg_right hβsc_sq (Nat.cast_nonneg d_sc)
      have hCsc_exp : C_sc * ((m : ℝ) + 1) ^ 2 =
          ((m : ℝ) + 1) ^ 2 +
            ((killingCouplingRatio F_sc L * C_G + |Δβ|) * ((m : ℝ) + 1) ^ 2) * (d_sc : ℝ) +
            (killingCouplingRatio F_sc L * C_G + |Δβ|) * ((m : ℝ) + 1) ^ 2 +
            ((m : ℝ) + 1) ^ 2 * (d_sc : ℝ) + ((m : ℝ) + 1) ^ 2 := by
        dsimp only [C_sc]; ring
      have hextra_nn : 0 ≤ (killingCouplingRatio F_sc L * C_G + |Δβ|) * ((m : ℝ) + 1) ^ 2 +
          ((m : ℝ) + 1) ^ 2 * (d_sc : ℝ) := by positivity
      linarith only [hp, hm_sq_ge1, hCsc_exp, hextra_nn]
    -- Combine powers of `2^m` (`4(n-1) + 3 + 4 ≤ 4n + 3`) and `(m+1)^2`
    have hpow_comb : ((2 : ℝ) ^ (4 * (n - 1))) ^ m * ((2 : ℝ) ^ 3) ^ m * ((2 : ℝ) ^ 4) ^ m ≤
        ((2 : ℝ) ^ (4 * n + 3)) ^ m := by
      rw [← mul_pow, ← mul_pow, ← pow_add, ← pow_add]
      exact pow_le_pow_left₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)) m
    have h2R_le : ((2 : ℝ) ^ (4 * n + 3)) ^ m ≤
        (2 : ℝ) ^ (4 * n + 3) * X ^ (2 * (4 * n + 3)) := by
      rw [← pow_mul, mul_comm (4 * n + 3) m, pow_mul]
      calc ((2 : ℝ) ^ m) ^ (4 * n + 3) ≤ (2 * X ^ 2) ^ (4 * n + 3) :=
            pow_le_pow_left₀ (by positivity) hhalf_ge _
        _ = (2 : ℝ) ^ (4 * n + 3) * X ^ (2 * (4 * n + 3)) := by rw [mul_pow, ← pow_mul]
    have hm_sq_X : ((m : ℝ) + 1) ^ 2 ≤ 9 * X ^ 4 := by
      calc ((m : ℝ) + 1) ^ 2 ≤ (3 * X ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hm1_le 2
        _ = 9 * X ^ 4 := by ring
    have hcX : (γ_ct⁻¹) ^ K_pow * (γ_ct * X) ^ K_pow = X ^ K_pow := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hγ.ne', one_pow, one_mul]
    have hDq_nn : 0 ≤ cubeQuarticSupBound F_sc L (a_lat m) := by
      unfold cubeQuarticSupBound; positivity
    have h12 := mul_le_mul hZmax_le hrad3_le (by positivity) (by positivity)
    have h34 := mul_le_mul hDq_le hβ_sc_le (by positivity) (by positivity)
    have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
    have hX_all :
        (C_Zmax ^ (n - 1) * ((2 : ℝ) ^ (4 * (n - 1))) ^ m * (27 * ((2 : ℝ) ^ 3) ^ m)) *
          (C_Dq * ((2 : ℝ) ^ 4) ^ m * (C_sc * ((m : ℝ) + 1) ^ 2)) ≤
        (C_Zmax ^ (n - 1) * 27 * C_Dq * C_sc) *
          (9 * (2 : ℝ) ^ (4 * n + 3) * X ^ K_pow) := by
      have hp1 : ((2 : ℝ) ^ (4 * (n - 1))) ^ m * ((2 : ℝ) ^ 3) ^ m * ((2 : ℝ) ^ 4) ^ m *
            ((m : ℝ) + 1) ^ 2 ≤
          ((2 : ℝ) ^ (4 * n + 3) * X ^ (2 * (4 * n + 3))) * (9 * X ^ 4) :=
        mul_le_mul (hpow_comb.trans h2R_le) hm_sq_X (by positivity) (by positivity)
      have hp2 : ((2 : ℝ) ^ (4 * n + 3) * X ^ (2 * (4 * n + 3))) * (9 * X ^ 4) =
          9 * (2 : ℝ) ^ (4 * n + 3) * X ^ K_pow := by
        dsimp only [K_pow]
        rw [show X ^ (4 + 2 * (4 * n + 3)) = X ^ 4 * X ^ (2 * (4 * n + 3)) from
          pow_add X 4 (2 * (4 * n + 3))]
        ring
      rw [hp2] at hp1
      have hpref_nn : 0 ≤ C_Zmax ^ (n - 1) * 27 * C_Dq * C_sc := by positivity
      calc (C_Zmax ^ (n - 1) * ((2 : ℝ) ^ (4 * (n - 1))) ^ m * (27 * ((2 : ℝ) ^ 3) ^ m)) *
              (C_Dq * ((2 : ℝ) ^ 4) ^ m * (C_sc * ((m : ℝ) + 1) ^ 2))
          = (C_Zmax ^ (n - 1) * 27 * C_Dq * C_sc) *
              (((2 : ℝ) ^ (4 * (n - 1))) ^ m * ((2 : ℝ) ^ 3) ^ m * ((2 : ℝ) ^ 4) ^ m *
                ((m : ℝ) + 1) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp1 hpref_nn
    have hfin := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h1234.trans hX_all)
        (by positivity : 0 ≤ 2 * 768 * C_ct))
      (Real.exp_pos (-(γ_ct * X))).le
    calc 2 * (2 * max |Z_G m| |Z_sc m|) ^ (n - 1) *
            (768 * ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 *
              (C_ct * cubeQuarticSupBound F_sc L (a_lat m) *
                (1 + |β_sc m| * (d_sc : ℝ)) * Real.exp (-(γ_ct * X))))
        = (2 * 768 * C_ct) *
            (((2 * max |Z_G m| |Z_sc m|) ^ (n - 1) * ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3) *
              (cubeQuarticSupBound F_sc L (a_lat m) * (1 + |β_sc m| * (d_sc : ℝ)))) *
            Real.exp (-(γ_ct * X)) := by ring
      _ ≤ (2 * 768 * C_ct) *
            ((C_Zmax ^ (n - 1) * 27 * C_Dq * C_sc) *
              (9 * (2 : ℝ) ^ (4 * n + 3) * X ^ K_pow)) *
            Real.exp (-(γ_ct * X)) := hfin
      _ = K_maj * ((γ_ct * X) ^ K_pow * Real.exp (-(γ_ct * X))) := by
            dsimp only [K_maj]; rw [← hcX]; ring

/-- **Direct Discharge of `S8` (`SeparatedShellCollarBridgeIIHyp`, `0` New `...Hyp` Wrappers):**
    Proves `SeparatedShellCollarBridgeIIHyp` directly on `ymExpect4D` by combining:
    1. `m`-uniform good-event ball Combes–Thomas collar covariance decay (`0 < γ_ct`), which
       discharges the `R = 2 ^ (m / 2)` quartic-collar clause (`ε_qcol → 0`) unconditionally
       with **zero** `M_spec` / `L^2` spectator moment hypothesis;
    2. `bridgeII_centering_shift_tendsto_zero_of_meanDiff_and_subCorr`, which discharges the
       `ε_cent → 0` centering-shift clause from `Z_Gm * (μ_sc - μ_tamed) → 0` and separated
       (`2 ≤ |S| < n`) sub-correlator bounds (**zero** `n = 1` or coincident `L^2` moments);
    3. `L_box` sheet-tamed Bridge-I `siteCorr` decay and separated-shell (`4 ≤ d_p` / `d_p < 4`)
       Duhamel covariance decay. -/
theorem separatedShellCollarBridgeII_of_combesThomas_near4_and_meanShift
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    {ℓ_conf ε₀ C_ct γ_ct : ℝ}
    (hℓ : 0 < ℓ_conf) (hε₀ : 0 < ε₀) (hCct : 0 < C_ct) (hγ : 0 < γ_ct)
    (hct_ball : ∀ {M R R_cut : ℕ} [NeZero M], 1 ≤ R → R + 2 ≤ R_cut →
      ∀ (z : Site4D (cube4 M)) {s_loc : G_sc → ℝ}, Continuous s_loc →
      ∀ (β_loc B_f B_s : ℝ), 0 ≤ B_f → 0 ≤ B_s →
      (∀ v : G_sc, |s_loc v| ≤ B_s) →
      ∀ {f_in : (Link4D (cube4 M) → G_sc) → ℝ}, Continuous f_in →
      (∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
        (∀ e : Link4D (cube4 M), ballLinkPred M 1 z e → U₁ e = U₂ e) →
          f_in U₁ = f_in U₂) →
      (∀ U : Link4D (cube4 M) → G_sc, |f_in U| ≤ B_f) →
      ∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z,
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ q ∈ ballCollarPlaqFinset M R z,
        |duhamelActionCovPair (ballLinkHaar G_sc M R z)
          (fun u_in ↦ ballBulkAction s_loc β_loc M R z u_in +
            ballCollarAction s_loc β_loc M R z (fun _ ↦ 1) u_in)
          (fun u_in ↦ ballBulkAction s_loc β_loc M R z u_in +
            ballCollarAction s_loc β_loc M R z W u_in)
          (fun u_in ↦ f_in (patchBallLinks M R z u_in (fun _ ↦ 1)))
          (fun u_in ↦ β_loc *
            (s_loc (plaquetteHolonomy4D (patchBallLinks M R z u_in W) q) -
              s_loc (plaquetteHolonomy4D (patchBallLinks M R z u_in (fun _ ↦ 1)) q))) τ| ≤
        C_ct * B_f * (1 + |β_loc| * B_s) * Real.exp (-(γ_ct * (R : ℝ))))
    (hsched : ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ((∃ z : π_G.ker, z ≠ 1) →
        ∃ L_box : ℕ,
          ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
            ∃ ε_col : ℕ → ℝ, Tendsto ε_col atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) *
                  twoLoopSpacing ℓ_conf M₁ m / 4) →
                |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (twoLoopBetaSchedule G L β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m))) n y -
                  siteCorr
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                          hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (fieldMean
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (cube4 (twoLoopTorusSide M₁ K m))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤
                  48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
                    |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m| ^ n *
                      (6 * (L_box : ℝ) ^ 4 *
                        (@Fintype.card π_G.ker hπG_ker_fin.fintype : ℝ) *
                        Real.exp (-(superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m *
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype / 2))))) ∧
      Tendsto (fun m : ℕ ↦
        canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m *
          (fieldMean F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
            (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) -
          fieldMean
            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (superAlphaSchedule
                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                (twoLoopSpacing ℓ_conf M₁) m))
            (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))))
        atTop (𝓝 0) ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ (B_sub : ℝ) (ε_col ε_near : ℕ → ℝ),
          0 ≤ B_sub ∧ (∀ m : ℕ, 0 ≤ ε_col m) ∧ (∀ m : ℕ, 0 ≤ ε_near m) ∧
          Tendsto ε_col atTop (𝓝 0) ∧ Tendsto ε_near atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            (∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
                (fun S ↦ 2 ≤ S.card ∧ S.card < n),
              |ymExpect4D G_sc F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m))
                (fun U ↦ ∏ i ∈ S,
                  aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                    (fieldMean F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (cube4 (twoLoopTorusSide M₁ K m))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                    (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U)| ≤ B_sub) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
              4 ≤ plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p →
              ∃ η_col : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ,
                Continuous η_col ∧ (∀ W, 0 ≤ η_col W) ∧
                (∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                  (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p)) p.1,
                  ∀ τ ∈ Set.Icc (0 : ℝ) 1,
                  ∀ q ∈ ballCollarPlaqFinset (twoLoopTorusSide M₁ K m)
                    (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2) p.1,
                    |duhamelActionCovPair
                      (ballLinkHaar G_sc (twoLoopTorusSide M₁ K m)
                        (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                          (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2) p.1)
                      (fun u_in ↦
                        ballBulkAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 u_in +
                        ballCollarAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 (fun _ ↦ 1) u_in)
                      (fun u_in ↦
                        ballBulkAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 u_in +
                        ballCollarAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 W u_in)
                      (fun u_in ↦
                        @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m)
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (plaquetteHolonomy4D
                            (patchBallLinks (twoLoopTorusSide M₁ K m)
                              (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                              p.1 u_in (fun _ ↦ 1)) p))
                      (fun u_in ↦ 1 *
                        (duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t
                          (plaquetteHolonomy4D
                            (patchBallLinks (twoLoopTorusSide M₁ K m)
                              (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                              p.1 u_in W) q) -
                        duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t
                          (plaquetteHolonomy4D
                            (patchBallLinks (twoLoopTorusSide M₁ K m)
                              (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                              p.1 u_in (fun _ ↦ 1)) q))) τ| ≤ η_col W) ∧
                2 * Real.sqrt
                    (duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun U ↦
                        ((∏ i : Fin n,
                            aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁)
                                m)
                              (fieldMean
                                (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype L.carrier.wilsonPlaq
                                  (twoLoopBetaSchedule G L β_cross δβ m)
                                  (superAlphaSchedule
                                    (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                      hπG_ker_fin.fintype)
                                    (twoLoopSpacing ℓ_conf M₁) m))
                                (twoLoopBetaSchedule G L β_cross δβ m)
                                (cube4 (twoLoopTorusSide M₁ K m))
                                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                              (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U) -
                          duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                            (wilsonAction4D F_sc.wilsonPlaq
                              (killingCouplingRatio F_sc L *
                                  twoLoopBetaSchedule G L β_cross δβ m +
                                hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                            (wilsonAction4D
                              (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                                L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                                (superAlphaSchedule
                                  (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                    hπG_ker_fin.fintype)
                                  (twoLoopSpacing ℓ_conf M₁) m))
                              (twoLoopBetaSchedule G L β_cross δβ m))
                            (fun V ↦ ∏ i : Fin n,
                              aff (canonicalCubeScale (killingRatio L)
                                  (twoLoopSpacing ℓ_conf M₁) m)
                                (fieldMean
                                  (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G
                                    hπG_ker_fin.fintype L.carrier.wilsonPlaq
                                    (twoLoopBetaSchedule G L β_cross δβ m)
                                    (superAlphaSchedule
                                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                        hπG_ker_fin.fintype)
                                      (twoLoopSpacing ℓ_conf M₁) m))
                                  (twoLoopBetaSchedule G L β_cross δβ m)
                                  (cube4 (twoLoopTorusSide M₁ K m))
                                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V) t) ^ 2) t) *
                  (768 * ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2 +
                            2 : ℕ) : ℝ) ^ 3 *
                    Real.sqrt
                      (duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                        (wilsonAction4D F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                        (wilsonAction4D
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (twoLoopBetaSchedule G L β_cross δβ m))
                        ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                            (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p))
                            p.1).indicator (fun W ↦ (η_col W) ^ 2)) t)) ≤
                  ε_col m /
                    ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p +
                            1 : ℕ) : ℝ) ^ 6) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
              plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p < 4 →
              |duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                (wilsonAction4D F_sc.wilsonPlaq
                  (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                (wilsonAction4D
                  (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m))
                  (twoLoopBetaSchedule G L β_cross δβ m))
                ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                    (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p))
                    p.1).indicator (fun U ↦
                  ((∏ i : Fin n,
                      aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                        (fieldMean
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (twoLoopBetaSchedule G L β_cross δβ m)
                          (cube4 (twoLoopTorusSide M₁ K m))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                          (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U) -
                    duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ ∏ i : Fin n,
                        aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                          (fieldMean
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (twoLoopBetaSchedule G L β_cross δβ m)
                            (cube4 (twoLoopTorusSide M₁ K m))
                            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V) t) *
                  (@bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (plaquetteHolonomy4D U p) -
                    duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G
                        hπG_ker_fin.fintype L.carrier.wilsonPlaq
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m)
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                        (plaquetteHolonomy4D V p)) t))) t| ≤
                ε_near m /
                  ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p + 1 : ℕ) : ℝ) ^ 6)) :
    SeparatedShellCollarBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf := by
  let _ : Fintype π_G.ker := hπG_ker_fin.fintype
  refine ⟨ε₀, hε₀, fun {M₁} iM₁ {β_cross} hβc {δβ} hδ_lo hδ_zero K hK_top hcold ↦ ?_⟩
  have : NeZero M₁ := iM₁
  let Δβ := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
  obtain ⟨hbI, hmean_diff, hn_all⟩ := hsched hβc hδ_lo hδ_zero K hK_top hcold
  refine ⟨hbI, fun ⦃n⦄ hn {δ} hδ ↦ ?_⟩
  obtain ⟨B_sub, ε_col, ε_near, hB_nn, hc_nn, hnr_nn, hc_z, hnr_z, hev_n⟩ := hn_all hn hδ
  have hsub_ev : ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
      y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
      ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun S ↦ 2 ≤ S.card ∧ S.card < n),
        |ymExpect4D G_sc F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ)
          (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ ∏ i ∈ S,
            aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
              (fieldMean F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ)
                (cube4 (twoLoopTorusSide M₁ K m))
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
              (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U)| ≤ B_sub :=
    hev_n.mono fun m hm y hy_sh hy_bl ↦ (hm y hy_sh hy_bl).1
  obtain ⟨ε_cent, hct_nn, hct_z, hev_cent⟩ :=
    bridgeII_centering_shift_tendsto_zero_of_meanDiff_and_subCorr F_sc L π_G hπG_cont
      ℓ_conf M₁ β_cross Δβ δβ K hn hB_nn hmean_diff hsub_ev
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let Z_G := canonicalCubeScale (killingRatio L) a_lat
  let Z_sc := fun m : ℕ ↦ killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
  let β_sc := fun m : ℕ ↦
    killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ
  let c_qcol : ℕ → ℝ := fun m ↦
    C_ct * cubeQuarticSupBound F_sc L (a_lat m) * (1 + |β_sc m| * (d_sc : ℝ)) *
      Real.exp (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ)))
  let ε_qcol : ℕ → ℝ := fun m ↦
    2 * (2 * max |Z_G m| |Z_sc m|) ^ (n - 1) *
      (768 * ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 * c_qcol m)
  have hDq_nn : ∀ m : ℕ, 0 ≤ cubeQuarticSupBound F_sc L (a_lat m) := fun m ↦ by
    have hkL := killingRatio_pos L
    have hcR := F_sc.hc_R_pos
    have hamp := (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
    unfold cubeQuarticSupBound; positivity
  have hcq_nn : ∀ m : ℕ, 0 ≤ c_qcol m := fun m ↦ by
    dsimp only [c_qcol]; have := hDq_nn m; positivity
  have hqc_nn : ∀ m : ℕ, 0 ≤ ε_qcol m := fun m ↦
    mul_nonneg (mul_nonneg zero_le_two
      (pow_nonneg (mul_nonneg zero_le_two (le_max_of_le_left (abs_nonneg _))) _))
      (mul_nonneg (by positivity) (hcq_nn m))
  have hqc_z : Tendsto ε_qcol atTop (𝓝 0) :=
    dyadic_quartic_combesThomas_tendsto_zero_ssbg F_sc L hℓ hCct hγ hβc hδ_lo hδ_zero Δβ hn
  refine ⟨ε_col, ε_near, ε_cent, ε_qcol,
    hc_nn, hnr_nn, hct_nn, hqc_nn, hc_z, hnr_z, hct_z, hqc_z, ?_⟩
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsF_c : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hsP_c : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  have hsP_le1 : ∀ v : G_sc, |(L.carrier.wilsonPlaq ∘ π_G) v| ≤
      (L.carrier.wilsonPlaq ∘ π_G) 1 := fun v ↦ by
    dsimp only [Function.comp_apply]; rw [map_one]
    exact abs_wilsonPlaq_le L.carrier (π_G v)
  have hsP_pos : 0 < (L.carrier.wilsonPlaq ∘ π_G) 1 := by
    dsimp only [Function.comp_apply]; rw [map_one]
    exact wilsonPlaq_one_pos L.carrier
  have hsF_le1 : ∀ v : G_sc, |F_sc.wilsonPlaq v| ≤ F_sc.wilsonPlaq 1 := fun v ↦ by
    rw [hlaws.2.2.2.2.1]; exact hlaws.2.2.2.2.2.1 v
  have hsF_pos : 0 < F_sc.wilsonPlaq 1 := by
    rw [hlaws.2.2.2.2.1]; exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  filter_upwards [hev_n, hev_cent] with m hm hm_cent y hy_sh hy_bl
  refine ⟨(hm y hy_sh hy_bl).2.1,
    fun t ht p hp ↦ ((hm y hy_sh hy_bl).2.2 t ht p hp).trans
      (div_le_self (hnr_nn m) (one_le_pow₀ (by exact_mod_cast Nat.succ_pos _))),
    hm_cent y hy_sh hy_bl, fun j ↦ ?_⟩
  have : NeZero (twoLoopTorusSide M₁ K m) :=
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  set N_m := twoLoopTorusSide M₁ K m
  set z_j := idxSite (cube4 N_m) (cellIdx (a_lat m) n y j)
  -- Localize `cubeQuarticDefectField` in `ballLinkPred N_m 1 z_j` and bound its sup norm
  have htc_le1 : ∀ (x : Site4D (cube4 N_m)) (ε : Fin 4 → Bool),
      torusInfDist N_m x (cubeShiftSite x ε) ≤ 1 := fun x ε ↦ by
    have hv1 : (1 : ZMod N_m).val ≤ 1 := by
      by_cases hne : N_m = 1
      · have hlt : (1 : ZMod N_m).val < N_m := ZMod.val_lt (1 : ZMod N_m)
        omega
      · have : Fact (1 < N_m) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne N_m, hne⟩⟩
        rw [ZMod.val_one]
    unfold torusInfDist
    refine Finset.sup_le fun ν _ ↦ ?_
    let xν : ZMod N_m := x ν
    change torusCoordDist N_m xν (xν + if ε ν then (1 : ZMod N_m) else 0) ≤ 1
    unfold torusCoordDist
    cases ε ν
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, sub_self, ZMod.val_zero, min_self,
        zero_le]
    · simp only [↓reduceIte]
      have hsub : xν + 1 - xν = (1 : ZMod N_m) := by ring
      exact (min_le_right _ _).trans (by rw [hsub]; exact hv1)
  have hsh_upd : ∀ (x : Site4D (cube4 N_m)) (ε : Fin 4 → Bool) {μ : Fin 4},
      ε μ = false →
      shiftSite4D (cubeShiftSite x ε) μ = cubeShiftSite x (Function.update ε μ true) := by
    intro x ε μ hμ; funext ν
    by_cases hν : ν = μ
    · subst hν; simp [shiftSite4D, cubeShiftSite, hμ]
    · simp [shiftSite4D, cubeShiftSite, hν]
  have hD_c : Continuous (cubeQuarticDefectField F_sc L π_G (a_lat m) z_j) := by
    unfold cubeQuarticDefectField
    refine continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ ?_)
    exact (continuous_const.mul (continuous_const.sub
      ((hsP_c.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))).sub
      (continuous_const.mul (continuous_const.mul (continuous_const.sub
        ((hsF_c.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))))
  have hD_loc : ∀ U₁ U₂ : Link4D (cube4 N_m) → G_sc,
      (∀ e : Link4D (cube4 N_m), ballLinkPred N_m 1 z_j e → U₁ e = U₂ e) →
      cubeQuarticDefectField F_sc L π_G (a_lat m) z_j U₁ =
        cubeQuarticDefectField F_sc L π_G (a_lat m) z_j U₂ := fun U₁ U₂ hU ↦ by
    unfold cubeQuarticDefectField
    congr 1; refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hhol : plaquetteHolonomy4D U₁ (cubeShiftSite z_j f.1.1, f.1.2) =
        plaquetteHolonomy4D U₂ (cubeShiftSite z_j f.1.1, f.1.2) := by
      unfold plaquetteHolonomy4D; dsimp only
      have hy1 : ballLinkPred N_m 1 z_j (cubeShiftSite z_j f.1.1, f.1.2.1.1) :=
        htc_le1 z_j f.1.1
      have hy2 : ballLinkPred N_m 1 z_j (cubeShiftSite z_j f.1.1, f.1.2.1.2) := hy1
      have ha1 : ballLinkPred N_m 1 z_j
          (shiftSite4D (cubeShiftSite z_j f.1.1) f.1.2.1.1, f.1.2.1.2) := by
        change torusInfDist N_m z_j (shiftSite4D (cubeShiftSite z_j f.1.1) f.1.2.1.1) ≤ 1
        rw [hsh_upd z_j f.1.1 f.2.1]; exact htc_le1 z_j _
      have hb1 : ballLinkPred N_m 1 z_j
          (shiftSite4D (cubeShiftSite z_j f.1.1) f.1.2.1.2, f.1.2.1.1) := by
        change torusInfDist N_m z_j (shiftSite4D (cubeShiftSite z_j f.1.1) f.1.2.1.2) ≤ 1
        rw [hsh_upd z_j f.1.1 f.2.2]; exact htc_le1 z_j _
      rw [hU _ hy1, hU _ ha1, hU _ hb1, hU _ hy2]
    rw [hhol]
  have hD_sup : ∀ U : Link4D (cube4 N_m) → G_sc,
      |cubeQuarticDefectField F_sc L π_G (a_lat m) z_j U| ≤
        cubeQuarticSupBound F_sc L (a_lat m) := fun U ↦ by
    unfold cubeQuarticDefectField
    rw [abs_mul, abs_neg, abs_div, abs_pow, abs_inv, show |(24 : ℝ)| = 24 by norm_num]
    have hd_sc_pos : (0 : ℝ) < (d_sc : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
    have hd_G_pos : (0 : ℝ) < (L.repDim : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.hrepDim)
    have hkL_pos : 0 < killingRatio L := killingRatio_pos L
    have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
    have hamp_pos : 0 < killingAmplitudeRatio F_sc L :=
      (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
    set C_term : ℝ := 2 * (killingRatio L)⁻¹ + 2 * killingAmplitudeRatio F_sc L * (F_sc.c_R)⁻¹
    have hsum_le : |∑ f : CubeFace4D,
          ((killingRatio L)⁻¹ *
              (1 - L.carrier.wilsonPlaq
                (π_G (plaquetteHolonomy4D U (cubeShiftSite z_j f.1.1, f.1.2))) / (L.repDim : ℝ)) -
            killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ *
              (1 - F_sc.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite z_j f.1.1, f.1.2)) /
                (d_sc : ℝ))))| ≤ 24 * C_term := by
      calc |∑ f : CubeFace4D, _|
          ≤ ∑ _f : CubeFace4D, C_term :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ ↦ by
              set u := plaquetteHolonomy4D U (cubeShiftSite z_j f.1.1, f.1.2)
              have hG_abs : |L.carrier.wilsonPlaq (π_G u)| ≤ (L.repDim : ℝ) :=
                abs_charPlaq_le_dim G L.carrier.rep (π_G u)
              have hF_abs : |F_sc.wilsonPlaq u| ≤ (d_sc : ℝ) := hlaws.2.2.2.2.2.1 u
              have hG_div : |1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ)| ≤ 2 := by
                have h1 := neg_le_of_abs_le hG_abs; have h2 := le_of_abs_le hG_abs
                have hd1 : -(1 : ℝ) ≤ L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ) := by
                  rw [le_div_iff₀ hd_G_pos]; linarith
                have hd2 := (div_le_one hd_G_pos).mpr h2
                exact abs_le.mpr ⟨by linarith, by linarith⟩
              have hF_div : |1 - F_sc.wilsonPlaq u / (d_sc : ℝ)| ≤ 2 := by
                have h1 := neg_le_of_abs_le hF_abs; have h2 := le_of_abs_le hF_abs
                have hd1 : -(1 : ℝ) ≤ F_sc.wilsonPlaq u / (d_sc : ℝ) := by
                  rw [le_div_iff₀ hd_sc_pos]; linarith
                have hd2 := (div_le_one hd_sc_pos).mpr h2
                exact abs_le.mpr ⟨by linarith, by linarith⟩
              have htri := abs_sub
                ((killingRatio L)⁻¹ * (1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ)))
                (killingAmplitudeRatio F_sc L *
                  ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq u / (d_sc : ℝ))))
              rw [abs_mul, abs_of_pos (inv_pos.mpr hkL_pos), abs_mul, abs_of_pos hamp_pos,
                abs_mul, abs_of_pos (inv_pos.mpr hcR_pos)] at htri
              have hm1 := mul_le_mul_of_nonneg_left hG_div (inv_pos.mpr hkL_pos).le
              have hm2 := mul_le_mul_of_nonneg_left hF_div
                (mul_pos hamp_pos (inv_pos.mpr hcR_pos)).le
              dsimp only [C_term]; linarith)
        _ = 24 * C_term := by
            rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]; norm_num
    calc |a_lat m|⁻¹ ^ 4 / 24 * |∑ f : CubeFace4D, _|
        ≤ |a_lat m|⁻¹ ^ 4 / 24 * (24 * C_term) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = cubeQuarticSupBound F_sc L (a_lat m) := by
          dsimp only [C_term]; unfold cubeQuarticSupBound; ring
  refine ⟨fun _ ↦ c_qcol m, continuous_const, fun _ ↦ hcq_nn m,
    fun W hW τ hτ q hq ↦
      hct_ball Nat.one_le_two_pow le_rfl z_j hsF_c (β_sc m)
        (cubeQuarticSupBound F_sc L (a_lat m)) (d_sc : ℝ)
        (hDq_nn m) (Nat.cast_nonneg d_sc) (fun v ↦ hlaws.2.2.2.2.2.1 v)
        hD_c hD_loc hD_sup W hW τ hτ q hq, ?_⟩
  -- Bound the spectator variance by `((2 * max |Z_G m| |Z_sc m|) ^ (n - 1)) ^ 2`
  set Spec_j : (Link4D (cube4 N_m) → G_sc) → ℝ := fun U ↦
    ∏ i ∈ Finset.univ.erase j,
      (if i.1 < j.1 then
        aff (Z_G m)
          (fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
          (idxSite (cube4 N_m) (cellIdx (a_lat m) n y i)) U
       else
        faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 N_m)
          (idxSite (cube4 N_m) (cellIdx (a_lat m) n y i)) U)
  have hSpec_c : Continuous Spec_j :=
    continuous_finsetProd _ fun i _ ↦ by
      split_ifs
      · exact continuous_const.mul ((continuous_plaqCubeCellField hsP_c _).sub continuous_const)
      · exact continuous_const.mul ((continuous_plaqCubeCellField hsF_c _).sub continuous_const)
  have haff_le : ∀ {s : G_sc → ℝ}, Continuous s →
      (∀ u : G_sc, |s u| ≤ s 1) → 0 < s 1 → ∀ (Z : ℝ) (x : Site4D (cube4 N_m))
      (U : Link4D (cube4 N_m) → G_sc),
      |aff Z (fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (plaqCubeCellField s))
        (plaqCubeCellField s) x U| ≤ 2 * |Z| := by
    intro s hs hs_le hs_1 Z x U
    have hcell : ∀ (z : Site4D (cube4 N_m)) (V : Link4D (cube4 N_m) → G_sc),
        |plaqCubeCellField s z V| ≤ 1 :=
      fun z V ↦ abs_plaqCubeCellField_le s hs_le hs_1 z V
    have hmean : |fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (plaqCubeCellField s)| ≤ 1 := by
      unfold fieldMean
      have hle := Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G_sc hsF_c (β_sc m)
        (cube4 N_m) (continuous_plaqCubeCellField hs 0) (fun V ↦ hcell 0 V)
      exact hle
    unfold aff
    rw [abs_mul]
    calc |Z| * |plaqCubeCellField s x U -
            fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (plaqCubeCellField s)|
        ≤ |Z| * (|plaqCubeCellField s x U| +
            |fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (plaqCubeCellField s)|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg Z)
      _ ≤ |Z| * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add (hcell x U) hmean) (abs_nonneg Z)
      _ = 2 * |Z| := by ring
  set B_sp : ℝ := (2 * max |Z_G m| |Z_sc m|) ^ (n - 1)
  have hBsp_nn : 0 ≤ B_sp :=
    pow_nonneg (mul_nonneg zero_le_two (le_max_of_le_left (abs_nonneg _))) _
  have hSpec_pt : ∀ U : Link4D (cube4 N_m) → G_sc, |Spec_j U| ≤ B_sp := fun U ↦ by
    dsimp only [Spec_j, B_sp]
    have hcard_er : (Finset.univ.erase j : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rw [Finset.abs_prod]
    calc (∏ i ∈ Finset.univ.erase j, _)
        ≤ ∏ _i ∈ Finset.univ.erase j, (2 * max |Z_G m| |Z_sc m|) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
            split_ifs
            · exact (haff_le hsP_c hsP_le1 hsP_pos (Z_G m) _ U).trans
                (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
            · exact (haff_le hsF_c hsF_le1 hsF_pos (Z_sc m) _ U).trans
                (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
      _ = (2 * max |Z_G m| |Z_sc m|) ^ (n - 1) := by rw [Finset.prod_const, hcard_er]
  have hvar_le : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
      (fun U ↦ (Spec_j U - ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) Spec_j) ^ 2) ≤
      B_sp ^ 2 := by
    have h1 := (ymExpect4D_var_le_sq_expect hsF_c (β_sc m) hSpec_c).2
    have h2 : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
        (fun U ↦ (Spec_j U) ^ 2) ≤ B_sp ^ 2 := by
      have hm := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G_sc hsF_c (β_sc m) (cube4 N_m)
        (hSpec_c.pow 2) continuous_const fun U ↦ by
          have hp := pow_le_pow_left₀ (abs_nonneg _) (hSpec_pt U) 2
          rwa [sq_abs] at hp
      exact hm.trans_eq
        (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hsF_c (β_sc m) (cube4 N_m) _)
    exact h1.trans h2
  have hsqrt_sp : Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
      (fun U ↦ (Spec_j U - ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) Spec_j) ^ 2)) ≤
      B_sp := by
    rw [← Real.sqrt_sq hBsp_nn]
    exact Real.sqrt_le_sqrt hvar_le
  -- Bound the good-event indicator expectation of `(c_qcol m)^2` by `(c_qcol m)^2`
  set E_good := shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (2 ^ (m / 2) + 2) z_j
  have hEg_m : MeasurableSet E_good :=
    ((shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split F_sc ε₀).1 _ z_j).2.1
  have hind_le : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
      (E_good.indicator fun _ ↦ (c_qcol m) ^ 2) ≤ (c_qcol m) ^ 2 := by
    have hZ_pos := wilsonPartition4D_pos G_sc hsF_c (β_sc m) (cube4 N_m)
    have hBw := continuous_wilsonBoltzmann4D G_sc (N := cube4 N_m) hsF_c (β_sc m)
    have hi2 : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * (c_qcol m) ^ 2)
        (linkHaar4D G_sc (cube4 N_m)) :=
      (hBw.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi1 : Integrable
        (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
          E_good.indicator (fun _ ↦ (c_qcol m) ^ 2) U)
        (linkHaar4D G_sc (cube4 N_m)) :=
      hi2.mono'
        (hBw.aestronglyMeasurable.mul (measurable_const.indicator hEg_m).aestronglyMeasurable)
        (Eventually.of_forall fun U ↦ by
          have hw_pos : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := Real.exp_pos _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
          refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
          by_cases hU : U ∈ E_good
          · rw [Set.indicator_of_mem hU, abs_of_nonneg (sq_nonneg _)]
          · rw [Set.indicator_of_notMem hU, abs_zero]; exact sq_nonneg _)
    have hle : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
        (E_good.indicator fun _ ↦ (c_qcol m) ^ 2) ≤
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (fun _ ↦ (c_qcol m) ^ 2) := by
      unfold ymExpect4D
      refine div_le_div_of_nonneg_right (integral_mono hi1 hi2 fun U ↦ ?_) hZ_pos.le
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      by_cases hU : U ∈ E_good
      · rw [Set.indicator_of_mem hU]
      · rw [Set.indicator_of_notMem hU]; exact sq_nonneg _
    exact hle.trans_eq
      (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hsF_c (β_sc m) (cube4 N_m) _)
  have hsqrt_cq : Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
      (E_good.indicator fun _ ↦ (c_qcol m) ^ 2)) ≤ c_qcol m :=
    (Real.sqrt_le_sqrt hind_le).trans_eq (Real.sqrt_sq (hcq_nn m))
  have hm1 := mul_le_mul_of_nonneg_left hsqrt_sp zero_le_two
  have hm2 := mul_le_mul_of_nonneg_left hsqrt_cq
    (by positivity : 0 ≤ 768 * ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3)
  exact (mul_le_mul hm1 hm2 (by positivity) (mul_nonneg zero_le_two hBsp_nn)).trans_eq rfl

/-- Welds `nineCyclicSC_families_layer3A_unconditional` (all `9` cyclic-center simply-connected
    families, `0` open Layer-3A hypotheses) with `COGS3a` (`Spin(4k)` via
    `semiSpin4kCover k : Spin4kGroup k →* SemiSpin4kGroup k`) and `COGS3b` (all `10` central
    quotient families `2 ≤ F.pi1Order`) into an all-`20`-family `Wall 3A` package. -/
theorem spin4k_and_all20_wall3A_of_combesThomas_near4_and_meanShift :
    (∀ F : CompactSimpleGaugeFamily, isCyclicSCTag20 F.tag = true →
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (hfaith : Function.Injective L_F.carrier.rep.ρ),
        L_F.quotientDatum = F.toCentralQuotientDatum ∧
        killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 1 ∧
        killingAmplitudeRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 1) ∧
    (∀ F : CompactSimpleGaugeFamily,
      (isCyclicSCTag20 F.tag = true) ∨
      (∃ (k : ℕ) (hk : 2 ≤ k), F = .spinDeven k hk ∧
        killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
          (spin4kIsCompactConnectedSimpleLieGroup k hk) = 1 / 2) ∨
      (2 ≤ F.pi1Order)) := by
  refine ⟨fun F hcyc ↦ ?_, fun F ↦ ?_⟩
  · obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hfaith, _, _, _, hqd, hrK, hamp, _⟩ :=
      nineCyclicSC_families_layer3A_unconditional F hcyc
    exact ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hfaith, hqd, hrK, hamp⟩
  · rcases all20_separatedShell_and_combesThomas_layer3A_master_weld F with
      ⟨hcyc, _⟩ | ⟨k, hk, hF, hrK, _⟩ | ⟨hpi1, _⟩
    · exact Or.inl hcyc
    · exact Or.inr (Or.inl ⟨k, hk, hF, hrK⟩)
    · exact Or.inr (Or.inr hpi1)

/-!
## Section 3: Normalized Gram Margin Linear Independence & All-D Filtration (S7 #43)

* `linearIndependent_of_normalized_gram_margin`
* `dim_filtration_unbounded_of_normalized_gram_margin`
-/

/-- **Normalized Gram Diagonal-Dominance Linear Independence (`∀ D : ℕ`):**
    Whenever `0 < ‖u i‖` for every `i : Fin D` and the normalized off-diagonal Gram correlations
    satisfy `‖⟪u i, u j⟫_ℂ‖ ≤ η * ‖u i‖ * ‖u j‖` (`i ≠ j`) with `((D - 1 : ℕ) : ℝ) * η < 1`,
    the vectors `u : Fin D → H` satisfy `LinearIndependent ℂ u` — regardless of how widely the
    individual norms `‖u i‖` separate across engineering dimensions `Δ_k = 4 * k`. -/
theorem linearIndependent_of_normalized_gram_margin
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : ℕ} {η : ℝ} (u : Fin D → H)
    (hnorm_pos : ∀ i : Fin D, 0 < ‖u i‖)
    (hoff_norm : ∀ i j : Fin D, i ≠ j → ‖⟪u i, u j⟫_ℂ‖ ≤ η * ‖u i‖ * ‖u j‖)
    (hmargin : ((D - 1 : ℕ) : ℝ) * η < 1) :
    LinearIndependent ℂ u := by
  cases D with
  | zero => exact linearIndependent_empty_type
  | succ d =>
      let s : Fin (d + 1) → ℂ := fun i ↦ (((‖u i‖ : ℝ) : ℂ))⁻¹
      let u_hat : Fin (d + 1) → H := fun i ↦ s i • u i
      have hs_ne : ∀ i : Fin (d + 1), s i ≠ 0 := fun i ↦
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (hnorm_pos i).ne')
      have hs_norm : ∀ i : Fin (d + 1), ‖s i‖ = (‖u i‖)⁻¹ := fun i ↦ by
        dsimp only [s]
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hnorm_pos i).le]
      have hu_hat_norm : ∀ i : Fin (d + 1), ‖u_hat i‖ ^ 2 = 1 := fun i ↦ by
        dsimp only [u_hat]
        rw [norm_smul, hs_norm i, inv_mul_cancel₀ (hnorm_pos i).ne', one_pow]
      have hdom : ∀ i : Fin (d + 1),
          ∑ j ∈ Finset.univ.erase i, ‖⟪u_hat i, u_hat j⟫_ℂ‖ < ‖u_hat i‖ ^ 2 := fun i ↦ by
        rw [hu_hat_norm i]
        have hcard : (Finset.univ.erase i : Finset (Fin (d + 1))).card = d := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        have hpt : ∀ j ∈ (Finset.univ.erase i : Finset (Fin (d + 1))),
            ‖⟪u_hat i, u_hat j⟫_ℂ‖ ≤ η := fun j hj ↦ by
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          dsimp only [u_hat]
          rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj,
            hs_norm i, hs_norm j]
          have h1 := mul_le_mul_of_nonneg_left (hoff_norm i j hij)
            (mul_nonneg (inv_nonneg.mpr (hnorm_pos i).le) (inv_nonneg.mpr (hnorm_pos j).le))
          have hni : ‖u i‖ ≠ 0 := (hnorm_pos i).ne'
          have hnj : ‖u j‖ ≠ 0 := (hnorm_pos j).ne'
          calc (‖u i‖)⁻¹ * ((‖u j‖)⁻¹ * ‖⟪u i, u j⟫_ℂ‖)
              = ((‖u i‖)⁻¹ * (‖u j‖)⁻¹) * ‖⟪u i, u j⟫_ℂ‖ := by ring
            _ ≤ ((‖u i‖)⁻¹ * (‖u j‖)⁻¹) * (η * ‖u i‖ * ‖u j‖) := h1
            _ = η := by field_simp [hni, hnj]
        calc (∑ j ∈ Finset.univ.erase i, ‖⟪u_hat i, u_hat j⟫_ℂ‖)
            ≤ ∑ _j ∈ Finset.univ.erase i, η := Finset.sum_le_sum hpt
          _ = (d : ℝ) * η := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ < 1 := by simpa only [Nat.add_sub_cancel] using hmargin
      have hli_hat : LinearIndependent ℂ u_hat :=
        linearIndependent_of_strictly_diag_dominant_gram u_hat hdom
      rw [Fintype.linearIndependent_iff] at hli_hat ⊢
      intro c hc
      have hsum_eq : (∑ i : Fin (d + 1), (c i * (s i)⁻¹) • u_hat i) = 0 := by
        have hterm : ∀ i : Fin (d + 1), (c i * (s i)⁻¹) • u_hat i = c i • u i := fun i ↦ by
          dsimp only [u_hat]
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hs_ne i), mul_one]
        simp_rw [hterm]
        exact hc
      intro i
      have h0 := hli_hat (fun k ↦ c k * (s k)⁻¹) hsum_eq i
      exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (hs_ne i))

/-- **Discharging `S7` / `FBTC2` Conjunct `#43`'s All-`D` Unbounded Filtration from Normalized
    Gram Margin (`0` New `...Hyp` Wrappers):**
    Upgrades `dim_filtration_unbounded_of_strictly_diag_dominant_gram` so `∀ D : ℕ` operator and
    smeared-state linear independence on `properPlaqPowerWord (i.1 + D + 1)` and
    `nontrivialLoopPowerPoly (i.1 + D + 1)` follow directly from normalized Gram correlation margin
    `((D - 1 : ℕ) : ℝ) * η < 1` (`0 < ‖u i‖`). -/
theorem dim_filtration_unbounded_of_normalized_gram_margin
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω_f : H) (ch : FullChannelIdx4D → SchwartzMap Spacetime4 ℂ →L[ℂ] H)
    (hnorm_gram : ∀ D : ℕ,
      ∃ (f₀ g₀ : SchwartzMap Spacetime4 ℂ) (η_w η_p : ℝ),
        (∀ i : Fin D,
          ⟪Ω_f, ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀⟫_ℂ = 0) ∧
        (∀ i : Fin D,
          0 < ‖ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀‖) ∧
        (∀ i j : Fin D, i ≠ j →
          ‖⟪ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀,
            ch (embedPoly4D (properPlaqPowerWord (j.1 + D + 1))) f₀⟫_ℂ‖ ≤
            η_w * ‖ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀‖ *
              ‖ch (embedPoly4D (properPlaqPowerWord (j.1 + D + 1))) f₀‖) ∧
        ((D - 1 : ℕ) : ℝ) * η_w < 1 ∧
        (∀ i : Fin D,
          0 < ‖ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀‖) ∧
        (∀ i j : Fin D, i ≠ j →
          ‖⟪ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀,
            ch (embedLoopPoly4D (nontrivialLoopPowerPoly (j.1 + D + 1))) g₀⟫_ℂ‖ ≤
            η_p * ‖ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀‖ *
              ‖ch (embedLoopPoly4D (nontrivialLoopPowerPoly (j.1 + D + 1))) g₀‖) ∧
        ((D - 1 : ℕ) : ℝ) * η_p < 1) :
    ∀ D : ℕ,
      ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
        (f : Fin D → SchwartzMap Spacetime4 ℂ),
        (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
        (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
        (∀ i : Fin D,
          D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
        (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
        LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
        LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
        LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i)) := by
  intro D
  obtain ⟨f₀, g₀, η_w, η_p, hvac, hnw, hoff_w, hmw, hnp, hoff_p, hmp⟩ := hnorm_gram D
  let w : Fin D → DisplacedPlaqMonomial4D := fun i ↦ properPlaqPowerWord (i.1 + D + 1)
  let p : Fin D → ClosedLoopPoly4D := fun i ↦ nontrivialLoopPowerPoly (i.1 + D + 1)
  have hpseq := fun i : Fin D ↦ proper_and_nontrivial_power_sequences L
    (show 1 ≤ i.1 + D + 1 by omega)
  have hli_wf : LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) f₀) :=
    linearIndependent_of_normalized_gram_margin _ hnw hoff_w hmw
  have hli_pg : LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i)) g₀) :=
    linearIndependent_of_normalized_gram_margin _ hnp hoff_p hmp
  have hli_w : LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) := by
    rw [Fintype.linearIndependent_iff] at hli_wf ⊢
    intro c hc
    refine hli_wf c ?_
    have h0 := ContinuousLinearMap.ext_iff.mp hc f₀
    simpa only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, _root_.zero_apply] using h0
  have hli_p : LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) := by
    rw [Fintype.linearIndependent_iff] at hli_pg ⊢
    intro c hc
    refine hli_pg c ?_
    have h0 := ContinuousLinearMap.ext_iff.mp hc g₀
    simpa only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, _root_.zero_apply] using h0
  refine ⟨w, p, fun _ ↦ f₀, fun i ↦ (hpseq i).1, fun i ↦ (hpseq i).2.1, fun i ↦ ⟨?_, ?_⟩,
    hvac, hli_w, hli_p, hli_wf⟩
  · dsimp only [w]; rw [(hpseq i).2.2.1]; omega
  · dsimp only [p]; rw [(hpseq i).2.2.2]; omega

/-!
## Section 4: Concrete D = 3 Scaling-Hierarchy Foil, Zero-Mean Shift, & Group Checks

* `d3_scaling_hierarchy_normalized_gram_and_zeroMeanShift_checks`
-/

/-- Concrete verification beds:
    1. On a `D = 3` scaling hierarchy `(1, 256, 65536)` (`r = 1 / 4`, `Δ_k = 16, 20, 24`) with
       normalized off-diagonal correlation `η = 1 / 4`, `(3 - 1) * η = 1 / 2 < 1` (admitting
       `linearIndependent_of_normalized_gram_margin`), whereas the unnormalized single-scale ratio
       `(3 - 1) * ((1 / 4) * 256 * 65536) / 1 = 8388608 > 1`;
    2. On `SU(2)`, for any zero-mean `rescaledCubeField` (`n = 2`), shifting by `δ_μ` shifts
       `siteCorr` by exactly `δ_μ ^ 2`;
    3. `Spin(8)` (`k = 2`) has `killingCouplingRatio = 1 / 2`, while `SO(5)` has `pi1Order = 2`. -/
theorem d3_scaling_hierarchy_normalized_gram_and_zeroMeanShift_checks
    (β a_sp δ_μ : ℝ) (M : ℕ) [NeZero M] (y : SpacetimeN 2) :
    ((3 - 1 : ℕ) : ℝ) * (1 / 4 : ℝ) < 1 ∧
    1 < ((3 - 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) * 256 * 65536) / 1 ∧
    siteCorr su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 M) a_sp
        (fun x U ↦
          rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier 1 β (cube4 M) x U + δ_μ)
        2 y -
      siteCorr su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 M) a_sp
        (rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier 1 β (cube4 M)) 2 y =
      δ_μ ^ 2 ∧
    killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
    (CompactSimpleGaugeFamily.soOdd 2 le_rfl).pi1Order = 2 := by
  let C_su2 := su2IsCompactConnectedSimpleLieGroup.carrier
  have hcont_su2 : ∀ x : Site4D (cube4 M),
      Continuous (rescaledCubeField C_su2 1 β (cube4 M) x) := fun x ↦ by
    unfold rescaledCubeField aff
    exact continuous_const.mul
      ((continuous_plaqCubeCellField C_su2.continuous_wilsonPlaq x).sub continuous_const)
  have hmean_su2 : ∀ x : Site4D (cube4 M),
      ymExpect4D SU2Group C_su2.wilsonPlaq β (cube4 M)
        (rescaledCubeField C_su2 1 β (cube4 M) x) = 0 := fun x ↦ by
    have hm_eq : ymExpect4D SU2Group C_su2.wilsonPlaq β (cube4 M)
        (plaqCubeCellField C_su2.wilsonPlaq x) =
        fieldMean C_su2.wilsonPlaq β (cube4 M) (plaqCubeCellField C_su2.wilsonPlaq) :=
      Peristrophe.ymExpect4D_site_const (G := SU2Group) C_su2.wilsonPlaq β
        (plaqCubeCellField C_su2.wilsonPlaq)
        (fun y v U ↦ plaqCubeCellField_shift C_su2.wilsonPlaq y v U) x
    unfold rescaledCubeField aff
    rw [ymExpect4D_const_mul SU2Group C_su2.wilsonPlaq β (cube4 M) 1 _,
      ymExpect4D_sub SU2Group C_su2.continuous_wilsonPlaq β (cube4 M)
        (continuous_plaqCubeCellField C_su2.continuous_wilsonPlaq x) continuous_const,
      ymExpect4D_const SU2Group C_su2.continuous_wilsonPlaq β (cube4 M) _,
      hm_eq, sub_self, mul_zero]
  have hcent2 := (allArity_siteCorr_centering_shift_eq_empty_add_geTwo
    C_su2.continuous_wilsonPlaq β a_sp
    (rescaledCubeField C_su2 1 β (cube4 M))
    hcont_su2 hmean_su2 δ_μ).2 y
  refine ⟨by norm_num, by norm_num, hcent2, ?_, rfl⟩
  have h8 := all20_separatedShell_and_combesThomas_layer3A_master_weld (.spinDeven 2 le_rfl)
  rcases h8 with ⟨hcyc, _⟩ | ⟨k, hk, hF, hrK, _⟩ | ⟨hpi1, _⟩
  · cases hcyc
  · cases hF
    exact hrK
  · exfalso
    change 2 ≤ 1 at hpi1
    omega

end

end Aperanton.SeparatedShellBridgeIICollarAndAllDGramDischarge4D
