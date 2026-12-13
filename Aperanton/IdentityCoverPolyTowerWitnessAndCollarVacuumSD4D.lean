/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D

/-!
# Polynomial Perturbative Tower Witness, Cold-Vacuum Interior Ball Schwinger–Dyson, and
# Collar-Duhamel `38 → 37` Conjunct Reduction
# (`Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D`)

Advances Wall 3B.1 (`IdentityCoverBallCondOPETaylorAndWardAnomaly4D`, `BCOW1`–`BCOW4`) across four
zero-`sorry`, zero-custom-`axiom` theorem families (`PTVS1`–`PTVS4`):

* **`PTVS1` (Sublist-Centering Generating Identity, `polyPerturbRenormTower4D`, & Unconditional
  `#11 hB_sub` Discharge):**
  1. `centeredSublistMix_abs_prod_eq` & `centeredSublistMix_abs_sum_le_two_mul_pow` (`W = 0`):
     Exact polynomial identity
     `B ^ |l| + ∑_{(c, q)} |c| * B ^ |q| + |c_∅| = ∏_{x ∈ l} (B + |mu x|)`
     yielding `B ^ |l| + ∑_{(c, q)} |c| * B ^ |q| ≤ (2 * B) ^ |l|` uniformly in `m` and `β`.
  2. `polyPerturbBaseTower4D` & `polyPerturbRenormTower4D`: Explicit `1`-loop perturbative
     curvature renormalization tower (`max (1 / 2) (1 + c_1 / max 1 β)` normalizations,
     `c_mix1 / max 1 β` curvature mixing, `z_tr + c_tr1 / max 1 β` trace coefficient, and
     `plaqCenteredMix` / `loopCenteredMix` sublist centering) satisfying
     `riemLoopCenteredRenormTower4D_laws`, centered-product factorization, `IsPolyRenormTower4D`
     (`d_Z = 0`), automatic `Tendsto Z_trace_mix atTop (𝓝 z_tr)`, and **unconditional `#11 hB_sub`
     across every scalar and non-scalar channel in `FullChannelIdx4D`** (`0` open hypotheses).
  3. `polyClampedRenormTower4D` & `polyClampedRenormTower4D_isPoly_unconditional`: General
     anomalous-dimension polynomial adapter clamping any `base : CurvatureRenormTower4D` by
     `(max 1 (1 + a_m⁻¹)) ^ (d_poly α)`, proving `IsPolyRenormTower4D` unconditionally (`0` open
     hypotheses) while preserving `Tendsto Z_trace_mix atTop (𝓝 z_tr)`.
* **`PTVS2` (Normalized `ballCondGibbsMeasure` & Cold-Vacuum Interior Haar Schwinger–Dyson):**
  1. `ballCondGibbsMeasure` & `ballCondExpect_eq_integral_gibbs`: Probability measure realization
     of `ballCondExpect` on `Link4D (cube4 M) → G` (`W = 1` and general `W`).
  2. `ballCondExpect_linkVar_schwingerDyson_eq_zero`: Exact Haar single-link integration-by-parts
     under `ballCondExpect G s β M r z · 1` (and arbitrary `W`) for every interior link
     `ballLinkPred M r z e₀`.
  3. `deepInterior_staple_in_ball_and_vacuumSD_eq`: For `1 ≤ r` and `ballLinkPred M (r - 1) z e₀`,
     orthogonal-axis `ℓ^∞` geometry (`μ ≠ ν`) forces all 4 links of every staple plaquette
     `p ∈ linkStaplePlaquettes (cube4 M) e₀` inside `ballLinkPred M r z`, so `linkMulDeltaAction`
     is independent of `W` and every local SD operator on `ballLinkPred M (r - 1) z` satisfies the
     identical equation `ballCondExpect ... 1 = 0 = ymExpect4D ...`.
* **`PTVS3` (Boundary-Duhamel Split of `annulusCondCentred` & `38 → 37` Conjunct Reduction):**
  1. `annulusCollarDiff` & `annulusCondCentred_eq_collarDiff_add_coldVacuum`: Splits
     `annulusCondCentred` into pure exterior-collar fluctuation (`W` vs `1`, vanishing at `W = 1`
     and thin-collar local via `NestedBallMartingaleMGFAndShellVariance4D`) plus deterministic
     `W`-independent scalar shift `annulusCondCentred ... 1`.
  2. `ballCondExpect_sub_coldVacuum_le_sum_collarCov` & `idcRawField_local_at_switchLevel`:
     Lifts `UCDC2b` to arbitrary `ballLinkPred M r z`-local observables (`FullChannelIdx4D`),
     bounding `|ballCondExpect ... W - ballCondExpect ... 1|` by `∑_{p ∈ collarBoundaryPlaqs} B_p`
     (`≤ 768 * (r + 2) ^ 3 * B_max`).
  3. `Layer3BIdentityCoverPolyTowerReducedHyp` (`37` conjuncts) &
     `minimalCore_of_polyTowerReduced`: Retires `IsPolyRenormTower4D` unconditionally (`38 → 37`
     conjuncts, zero hidden structure fields) and splits `#13` into collar fluctuation + cold-vacuum
     shift, welding directly into `ClayCompleteYangMills4D`.
* **`PTVS4` (`su2_and_su3_polyPerturb_and_collarVacuum_concrete`):**
  Unconditional concrete verification on `SU2Group` (`SUNGroup 2`) and `SU3Group` (`SUNGroup 3`).

## What this file does not prove

- In `Layer3BIdentityCoverPolyTowerReducedAtLatticeLimitHyp` (`37` conjuncts), the collar
  fluctuation + cold-vacuum shift bounds on `#13`, the `ν_dir`-indexed Ward continuum-discretization
  limit, the `G_ball` Taylor/Wilson-matching bounds, and Wall-3B.2's `29` spectral/`SO(4)`
  hypotheses remain explicit premises.
- `(UNB)` is not proved. `hoffB` is not proved. `hseq`, `hmgf`, and cold boxes are not proved.
- The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D

open Filter Set Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D
open Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D

noncomputable section

/-- Canonical `NeZero` instance on `twoLoopTorusSide M₁ K m`, avoiding `have` in `Prop` types. -/
instance instNeZeroTwoLoopTorusSide (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-! ## Section 1 (`PTVS1`): Sublist Generating Identity & `polyPerturbRenormTower4D` Witness -/

private lemma list_sum_map_const_mul {β : Type*} (c : ℝ) (f : β → ℝ) (l : List β) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

private lemma list_prod_nonneg_and_le_pow {l : List ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hl : ∀ y ∈ l, 0 ≤ y ∧ y ≤ B) : 0 ≤ l.prod ∧ l.prod ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at hl
      simp only [List.prod_cons, List.length_cons, pow_succ']
      have hrest := ih hl.2
      exact ⟨mul_nonneg hl.1.1 hrest.1, mul_le_mul hl.1.2 hrest.2 hrest.1 hB⟩

private lemma list_weighted_pow_nonneg {α : Type*} (mix : List (ℝ × List α))
    {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ (mix.map fun q ↦ |q.1| * B ^ q.2.length).sum := by
  induction mix with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hB _)) ih

/-- **`PTVS1a-1` (`centeredSublistMix_abs_prod_eq` — zero open hypotheses, `W = 0`):**
    Exact generating identity for the sublist-centering expansion `centeredSublistMix`: for every
    `B : ℝ` and list `l : List α`,
    `B ^ l.length + ∑_{(c, q) ∈ centeredSublistMix mu l} |c| * B ^ q.length +
      |centeredEmptyConst mu l| = ∏_{x ∈ l} (B + |mu x|)`. -/
theorem centeredSublistMix_abs_prod_eq {α : Type*} (mu : α → ℝ) (B : ℝ) :
    ∀ l : List α,
      B ^ l.length +
        ((centeredSublistMix mu l).map fun q ↦ |q.1| * B ^ q.2.length).sum +
        |centeredEmptyConst mu l| =
      (l.map fun x ↦ B + |mu x|).prod
  | [] => by simp [centeredSublistMix, centeredEmptyConst]
  | [a] => by
      simp only [centeredSublistMix, centeredEmptyConst, List.length_singleton, pow_one,
        List.map_nil, List.sum_nil, add_zero, List.map_cons, List.prod_cons, List.prod_nil,
        mul_one]
  | a :: b :: rest => by
      let tail := b :: rest
      have ih := centeredSublistMix_abs_prod_eq mu B tail
      let mix_t := centeredSublistMix mu tail
      let c_t := centeredEmptyConst mu tail
      have hmap1 :
          ((mix_t.map fun q ↦ (q.1, a :: q.2)).map fun q ↦ |q.1| * B ^ q.2.length).sum =
          B * (mix_t.map fun q ↦ |q.1| * B ^ q.2.length).sum := by
        rw [List.map_map]
        have hfn : ((fun q : ℝ × List α ↦ |q.1| * B ^ q.2.length) ∘
            fun q : ℝ × List α ↦ (q.1, a :: q.2)) =
            fun q : ℝ × List α ↦ B * (|q.1| * B ^ q.2.length) := by
          funext q
          simp only [Function.comp_apply, List.length_cons, pow_succ']
          ring
        rw [hfn]
        exact list_sum_map_const_mul B _ mix_t
      have hmap2 :
          ((mix_t.map fun q ↦ (-mu a * q.1, q.2)).map fun q ↦ |q.1| * B ^ q.2.length).sum =
          |mu a| * (mix_t.map fun q ↦ |q.1| * B ^ q.2.length).sum := by
        rw [List.map_map]
        have hfn : ((fun q : ℝ × List α ↦ |q.1| * B ^ q.2.length) ∘
            fun q : ℝ × List α ↦ (-mu a * q.1, q.2)) =
            fun q : ℝ × List α ↦ |mu a| * (|q.1| * B ^ q.2.length) := by
          funext q
          simp only [Function.comp_apply, abs_mul, abs_neg]
          ring
        rw [hfn]
        exact list_sum_map_const_mul |mu a| _ mix_t
      have hc_eq : |centeredEmptyConst mu (a :: tail)| = |mu a| * |c_t| := by
        change |-mu a * c_t| = |mu a| * |c_t|
        rw [abs_mul, abs_neg]
      have hmix_eq :
          ((centeredSublistMix mu (a :: tail)).map fun q ↦ |q.1| * B ^ q.2.length).sum =
          B * (mix_t.map fun q ↦ |q.1| * B ^ q.2.length).sum +
            (|c_t| * B + |mu a| * B ^ tail.length) +
            |mu a| * (mix_t.map fun q ↦ |q.1| * B ^ q.2.length).sum := by
        change (((mix_t.map fun q ↦ (q.1, a :: q.2)) ++ [(-c_t, [a]), (-mu a, tail)] ++
            (mix_t.map fun q ↦ (-mu a * q.1, q.2))).map fun q ↦ |q.1| * B ^ q.2.length).sum = _
        simp only [List.map_append, List.sum_append, hmap1, hmap2, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, List.length_singleton, pow_one, abs_neg, add_zero]
      have hlen : B ^ (a :: tail).length = B * B ^ tail.length := by
        simp only [List.length_cons, pow_succ']
      have hprod : ((a :: tail).map fun x ↦ B + |mu x|).prod =
          (B + |mu a|) * (tail.map fun x ↦ B + |mu x|).prod := rfl
      rw [hlen, hmix_eq, hc_eq, hprod, ← ih]
      ring

/-- **`PTVS1a-2` (`centeredSublistMix_abs_sum_le_two_mul_pow` — zero open hypotheses):**
    Whenever `0 ≤ B` and `∀ x ∈ l, |mu x| ≤ B`, the sublist-mixing weight sum satisfies
    `B ^ l.length + ∑_{(c, q)} |c| * B ^ q.length ≤ (2 * B) ^ l.length`. -/
theorem centeredSublistMix_abs_sum_le_two_mul_pow {α : Type*} (mu : α → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (l : List α) (hmu : ∀ x ∈ l, |mu x| ≤ B) :
    B ^ l.length + ((centeredSublistMix mu l).map fun q ↦ |q.1| * B ^ q.2.length).sum ≤
      (2 * B) ^ l.length := by
  have hid := centeredSublistMix_abs_prod_eq mu B l
  have hle_prod : B ^ l.length +
      ((centeredSublistMix mu l).map fun q ↦ |q.1| * B ^ q.2.length).sum ≤
      (l.map fun x ↦ B + |mu x|).prod := by
    linarith [abs_nonneg (centeredEmptyConst mu l)]
  have hlen : (l.map fun x ↦ B + |mu x|).length = l.length := by simp
  refine hle_prod.trans ?_
  rw [← hlen]
  refine (list_prod_nonneg_and_le_pow (by positivity) ?_).2
  rintro y hy
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact ⟨add_nonneg hB (abs_nonneg _), by linarith [hmu x hx]⟩

/-- Safe `1`-loop positive wavefunction normalization `max (1 / 2) (1 + c₁ / max 1 β)` (`> 0` for
    all `c₁, β : ℝ`, `≤ 1 + |c₁|`, and `= 1 + c₁ / β` for `β ≥ max 1 (2 * |c₁|)`). -/
def oneLoopPosNorm (c₁ β : ℝ) : ℝ :=
  max (1 / 2 : ℝ) (1 + c₁ / max 1 β)

lemma oneLoopPosNorm_laws (c₁ β : ℝ) :
    0 < oneLoopPosNorm c₁ β ∧
    |oneLoopPosNorm c₁ β| ≤ 1 + |c₁| ∧
    (max 1 (2 * |c₁|) ≤ β → oneLoopPosNorm c₁ β = 1 + c₁ / β) := by
  have hm_pos : (0 : ℝ) < max 1 β := lt_of_lt_of_le one_pos (le_max_left 1 β)
  have hm_ge1 : (1 : ℝ) ≤ max 1 β := le_max_left 1 β
  have hpos : 0 < oneLoopPosNorm c₁ β :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
  have hdiv_le : |c₁ / max 1 β| ≤ |c₁| := by
    rw [abs_div, abs_of_pos hm_pos]
    exact div_le_self (abs_nonneg c₁) hm_ge1
  have hub : oneLoopPosNorm c₁ β ≤ 1 + |c₁| := by
    unfold oneLoopPosNorm
    refine max_le (by linarith [abs_nonneg c₁]) ?_
    linarith [le_abs_self (c₁ / max 1 β)]
  refine ⟨hpos, by rw [abs_of_pos hpos]; exact hub, fun hβ ↦ ?_⟩
  have h1 : 1 ≤ β := (le_max_left 1 (2 * |c₁|)).trans hβ
  have h2 : 2 * |c₁| ≤ β := (le_max_right 1 (2 * |c₁|)).trans hβ
  unfold oneLoopPosNorm
  rw [max_eq_right h1]
  refine max_eq_right ?_
  have hc_ge : -(1 / 2 : ℝ) ≤ c₁ / β := by
    have hβ_pos : 0 < β := lt_of_lt_of_le one_pos h1
    rw [le_div_iff₀ hβ_pos]
    linarith [neg_abs_le c₁]
  linarith

/-- Explicit `1`-loop perturbative base `CurvatureRenormTower4D` (`polyPerturbBaseTower4D`)
    populating `polyMix`, `loopPolyMix`, and `auxLoopMix` via `plaqCenteredMix` / `loopCenteredMix`
    and `Z` normalizations via `oneLoopPosNorm`. -/
def polyPerturbBaseTower4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ)
    (z_tr c_0mp1 c_2pp_diag1 c_2pp_off1 c_tr1 : ℝ)
    (c_z1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c_mix1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c_poly1 : DisplacedPlaqMonomial4D → ℝ)
    (c_loop1 : ClosedLoopPoly4D → ℝ)
    (c_aux1 : ClosedLoopPoly4D → ℝ) : CurvatureRenormTower4D where
  r_mix := fixedChannelRadius
  Z_0mp := fun m ↦ oneLoopPosNorm c_0mp1 (β_lat m)
  hZ_0mp_pos := fun m ↦ (oneLoopPosNorm_laws c_0mp1 (β_lat m)).1
  Z_2pp_diag := fun m ↦ oneLoopPosNorm c_2pp_diag1 (β_lat m)
  hZ_2pp_diag_pos := fun m ↦ (oneLoopPosNorm_laws c_2pp_diag1 (β_lat m)).1
  Z_2pp_off := fun m ↦ oneLoopPosNorm c_2pp_off1 (β_lat m)
  hZ_2pp_off_pos := fun m ↦ (oneLoopPosNorm_laws c_2pp_off1 (β_lat m)).1
  Z_trace_mix := fun m ↦ z_tr + c_tr1 / max 1 (β_lat m)
  c_trace_sub := fun _ ↦ 0
  Z_curvQuad := fun i j k l m ↦ oneLoopPosNorm (c_z1 i j k l) (β_lat m)
  hZ_curvQuad_pos := fun i j k l m ↦ (oneLoopPosNorm_laws (c_z1 i j k l) (β_lat m)).1
  curvQuadMix := fun i j k l m a b c d' ↦ c_mix1 i j k l a b c d' / max 1 (β_lat m)
  c_curvQuad_trace := fun _ _ _ _ _ ↦ 0
  c_curvQuad_sub := fun _ _ _ _ _ ↦ 0
  Z_poly := fun w m ↦ oneLoopPosNorm (c_poly1 w) (β_lat m)
  hZ_poly_pos := fun w m ↦ (oneLoopPosNorm_laws (c_poly1 w) (β_lat m)).1
  polyMix := fun w m ↦ plaqCenteredMix G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) w
  hPolyMix_len := fun w m q hq ↦
    ((displacedPlaq_centeredProduct_eq_combo G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) w).2 q
        hq).2.2.1
  hPolyMix_rad := fun w m q hq ↦
    ((displacedPlaq_centeredProduct_eq_combo G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) w).2 q
        hq).2.2.2.1
  c_poly := fun w m ↦ plaqCenteredConst G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) w
  Z_loopPoly := fun p m ↦ oneLoopPosNorm (c_loop1 p) (β_lat m)
  hZ_loopPoly_pos := fun p m ↦ (oneLoopPosNorm_laws (c_loop1 p) (β_lat m)).1
  loopPolyMix := fun p m ↦ loopCenteredMix G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) C.rep p
  hLoopPolyMix_rad := fun p m q hq ↦
    ((closedLoop_centeredProduct_eq_combo G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) C.rep p).2 q
        hq).2.2.2.1
  c_loopPoly := fun p m ↦ loopCenteredConst G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) C.rep p
  Z_auxLoop := fun p m ↦ oneLoopPosNorm (c_aux1 p) (β_lat m)
  hZ_auxLoop_pos := fun p m ↦ (oneLoopPosNorm_laws (c_aux1 p) (β_lat m)).1
  auxLoopMix := fun p m ↦ loopCenteredMix G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) R_aux p
  hAuxLoopMix_rad := fun p m q hq ↦
    ((closedLoop_centeredProduct_eq_combo G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) R_aux p).2 q
        hq).2.2.2.1
  c_auxLoop := fun p m ↦ loopCenteredConst G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) R_aux p

/-- **`PTVS1b` Tower (`polyPerturbRenormTower4D`):**
    Riemann-symmetrized and loop-centered `1`-loop perturbative curvature renormalization tower. -/
def polyPerturbRenormTower4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ)
    (z_tr c_0mp1 c_2pp_diag1 c_2pp_off1 c_tr1 : ℝ)
    (c_z1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c_mix1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c_poly1 : DisplacedPlaqMonomial4D → ℝ)
    (c_loop1 : ClosedLoopPoly4D → ℝ)
    (c_aux1 : ClosedLoopPoly4D → ℝ) : CurvatureRenormTower4D :=
  riemLoopCenteredRenormTower4D C R_aux N_lat β_lat
    (polyPerturbBaseTower4D C R_aux N_lat β_lat z_tr c_0mp1 c_2pp_diag1 c_2pp_off1 c_tr1
      c_z1 c_mix1 c_poly1 c_loop1 c_aux1)

/-- Rescaled centered `0^{++}` scalar field along the two-loop lattice schedule. -/
def twoLoopCubeField4D
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ) (r : ℕ) :
    Site4D (cube4 (twoLoopTorusSide M₁ K r)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K r)) → G) → ℝ :=
  rescaledCubeField L.carrier
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
    (twoLoopBetaSchedule G L β_cross δβ r)
    (cube4 (twoLoopTorusSide M₁ K r))

private lemma abs_riemSymCurvZ_le {Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ} {B : ℝ} {m : ℕ}
    (hZ : ∀ a b c d' : Fin 4, |Z a b c d' m| ≤ B) (i j k l : Fin 4) :
    |riemSymCurvZ Z i j k l m| ≤ B := by
  unfold riemSymCurvZ
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  have h1 := abs_add_le
    (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
      Z k l i j m + Z l k i j m + Z k l j i m) (Z l k j i m)
  have h2 := abs_add_le
    (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
      Z k l i j m + Z l k i j m) (Z k l j i m)
  have h3 := abs_add_le
    (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m + Z k l i j m) (Z l k i j m)
  have h4 := abs_add_le
    (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m) (Z k l i j m)
  have h5 := abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m) (Z j i l k m)
  have h6 := abs_add_le (Z i j k l m + Z j i k l m) (Z i j l k m)
  have h7 := abs_add_le (Z i j k l m) (Z j i k l m)
  linarith [hZ i j k l, hZ j i k l, hZ i j l k, hZ j i l k,
    hZ k l i j, hZ l k i j, hZ k l j i, hZ l k j i]

private lemma abs_riemSymCurvMix_le
    {M_c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {B : ℝ} {m : ℕ}
    (hM : ∀ p q r s a b c d' : Fin 4, |M_c p q r s m a b c d'| ≤ B)
    (i j k l a b c d' : Fin 4) :
    |riemSymCurvMix M_c i j k l m a b c d'| ≤ B := by
  unfold riemSymCurvMix
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  have h1 := abs_add_le
    (M_c i j k l m a b c d' + M_c j i k l m b a c d' +
      M_c i j l k m a b d' c + M_c j i l k m b a d' c +
      M_c k l i j m c d' a b + M_c l k i j m d' c a b +
      M_c k l j i m c d' b a) (M_c l k j i m d' c b a)
  have h2 := abs_add_le
    (M_c i j k l m a b c d' + M_c j i k l m b a c d' +
      M_c i j l k m a b d' c + M_c j i l k m b a d' c +
      M_c k l i j m c d' a b + M_c l k i j m d' c a b) (M_c k l j i m c d' b a)
  have h3 := abs_add_le
    (M_c i j k l m a b c d' + M_c j i k l m b a c d' +
      M_c i j l k m a b d' c + M_c j i l k m b a d' c +
      M_c k l i j m c d' a b) (M_c l k i j m d' c a b)
  have h4 := abs_add_le
    (M_c i j k l m a b c d' + M_c j i k l m b a c d' +
      M_c i j l k m a b d' c + M_c j i l k m b a d' c) (M_c k l i j m c d' a b)
  have h5 := abs_add_le
    (M_c i j k l m a b c d' + M_c j i k l m b a c d' + M_c i j l k m a b d' c)
    (M_c j i l k m b a d' c)
  have h6 := abs_add_le (M_c i j k l m a b c d' + M_c j i k l m b a c d')
    (M_c i j l k m a b d' c)
  have h7 := abs_add_le (M_c i j k l m a b c d') (M_c j i k l m b a c d')
  linarith [hM i j k l a b c d', hM j i k l b a c d',
    hM i j l k a b d' c, hM j i l k b a d' c,
    hM k l i j c d' a b, hM l k i j d' c a b,
    hM k l j i c d' b a, hM l k j i d' c b a]

/-- **`PTVS1c` (`polyPerturbRenormTower4D_laws_and_subExp` — zero open hypotheses):**
    Proves unconditionally (`0` open premises) that `polyPerturbBaseTower4D` and
    `polyPerturbRenormTower4D` satisfy:
    1. `IsPolyRenormTower4D` (`d_Z = 0` uniform bound across all `m : ℕ`);
    2. Full-channel `ymExpect4D = 0` (`#1 hmean0`), `Z_curvQuad` (`#4`) & `curvQuadMix` (`#5`)
       Riemann symmetries, and exact stress trace identity;
    3. **Unconditional `#11 hB_sub` (`siteZeroSupNorm ≤ Real.exp (c / a_m)` eventually for all
       `c > 0`) across EVERY scalar and non-scalar channel in `FullChannelIdx4D`**;
    4. Automatic `Tendsto Z_trace_mix atTop (𝓝 z_tr)` (`#2`) when `Tendsto β_lat atTop atTop`. -/
theorem polyPerturbRenormTower4D_laws_and_subExp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (p_uv : FullChannelIdx4D → ℕ)
    (z_tr c_0mp1 c_2pp_diag1 c_2pp_off1 c_tr1 : ℝ)
    (c_z1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c_mix1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c_poly1 : DisplacedPlaqMonomial4D → ℝ)
    (c_loop1 : ClosedLoopPoly4D → ℝ)
    (c_aux1 : ClosedLoopPoly4D → ℝ) :
    IsPolyRenormTower4D (L.carrier.wilsonPlaq 1) (L.repDim : ℝ) (d_F : ℝ) ℓ_conf M₁
      (polyPerturbBaseTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) z_tr c_0mp1 c_2pp_diag1 c_2pp_off1 c_tr1
        c_z1 c_mix1 c_poly1 c_loop1 c_aux1) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
          (polyPerturbRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopBetaSchedule G L β_cross δβ) z_tr c_0mp1 c_2pp_diag1 c_2pp_off1 c_tr1
            c_z1 c_mix1 c_poly1 c_loop1 c_aux1) α m x) = 0) ∧
    (∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop,
        siteZeroSupNorm
          (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
            (polyPerturbRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ) z_tr c_0mp1 c_2pp_diag1 c_2pp_off1 c_tr1
              c_z1 c_mix1 c_poly1 c_loop1 c_aux1) p_uv α m) ≤
          Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) ∧
    (Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop atTop →
      Tendsto
        (polyPerturbRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (twoLoopBetaSchedule G L β_cross δβ) z_tr c_0mp1 c_2pp_diag1 c_2pp_off1 c_tr1
          c_z1 c_mix1 c_poly1 c_loop1 c_aux1).Z_trace_mix
        atTop (𝓝 z_tr)) := by
  let N_lat := twoLoopTorusSide M₁ K
  let β_lat := twoLoopBetaSchedule G L β_cross δβ
  let base := polyPerturbBaseTower4D L.carrier F_faith.rep N_lat β_lat z_tr
    c_0mp1 c_2pp_diag1 c_2pp_off1 c_tr1 c_z1 c_mix1 c_poly1 c_loop1 c_aux1
  let s₁ := L.carrier.wilsonPlaq 1
  have hs1_pos : 0 < s₁ := Aperanton.Peristrophe.wilsonPlaq_one_pos L.carrier
  have habs_s : ∀ u : G, |L.carrier.wilsonPlaq u| ≤ s₁ :=
    Aperanton.Peristrophe.abs_wilsonPlaq_le L.carrier
  have hpoly : IsPolyRenormTower4D s₁ (L.repDim : ℝ) (d_F : ℝ) ℓ_conf M₁ base := by
    intro α hsc
    rcases α with t | (w | (p | p))
    · cases t with
      | scalar0pp => exact absurd rfl hsc
      | pseudoscalar0mp =>
          refine ⟨1 + |c_0mp1|, 0, Eventually.of_forall fun m ↦ ?_⟩
          simp only [towerCoeffNorm, pow_zero, mul_one]
          exact (oneLoopPosNorm_laws c_0mp1 (β_lat m)).2.1
      | stress2pp μ ν =>
          refine ⟨(1 + |c_2pp_diag1|) + (|z_tr| + |c_tr1|) + (1 + |c_2pp_off1|), 0,
            Eventually.of_forall fun m ↦ ?_⟩
          dsimp only [towerCoeffNorm, base, polyPerturbBaseTower4D]
          rw [pow_zero, mul_one]
          have hd := (oneLoopPosNorm_laws c_2pp_diag1 (β_lat m)).2.1
          have ho := (oneLoopPosNorm_laws c_2pp_off1 (β_lat m)).2.1
          have htr : |z_tr + c_tr1 / max 1 (β_lat m)| ≤ |z_tr| + |c_tr1| := by
            have hm_pos : (0 : ℝ) < max 1 (β_lat m) := lt_of_lt_of_le one_pos (le_max_left 1 _)
            have hc_le : |c_tr1 / max 1 (β_lat m)| ≤ |c_tr1| := by
              rw [abs_div, abs_of_pos hm_pos]
              exact div_le_self (abs_nonneg _) (le_max_left 1 _)
            exact (abs_add_le _ _).trans (add_le_add le_rfl hc_le)
          split_ifs
          · linarith [abs_nonneg c_2pp_off1]
          · linarith [abs_nonneg c_2pp_diag1, abs_nonneg z_tr, abs_nonneg c_tr1]
      | curvQuad i j k l =>
          let B_z : ℝ := 1 + ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
            |c_z1 a b c d'|
          let B_m : ℝ := ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |c_mix1 p q r s a b c d'|
          refine ⟨B_z + 256 * B_m, 0, Eventually.of_forall fun m ↦ ?_⟩
          dsimp only [towerCoeffNorm, riemSymRenormTower4D, base, polyPerturbBaseTower4D]
          rw [pow_zero, mul_one]
          have hz_pt : ∀ a b c d' : Fin 4, |oneLoopPosNorm (c_z1 a b c d') (β_lat m)| ≤ B_z := by
            intro a b c d'
            have h1 := (oneLoopPosNorm_laws (c_z1 a b c d') (β_lat m)).2.1
            have hle_sum : |c_z1 a b c d'| ≤
                ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, |c_z1 p q r s| := by
              have hs4 := Finset.single_le_sum (f := fun s : Fin 4 ↦ |c_z1 a b c s|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ d')
              have hs3 := Finset.single_le_sum
                (f := fun r : Fin 4 ↦ ∑ s : Fin 4, |c_z1 a b r s|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)
              have hs2 := Finset.single_le_sum
                (f := fun q : Fin 4 ↦ ∑ r : Fin 4, ∑ s : Fin 4, |c_z1 a q r s|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ b)
              have hs1 := Finset.single_le_sum
                (f := fun p : Fin 4 ↦ ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, |c_z1 p q r s|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
              exact hs4.trans (hs3.trans (hs2.trans hs1))
            dsimp only [B_z]
            linarith
          have hm_pt : ∀ p q r s a b c d' : Fin 4,
              |c_mix1 p q r s a b c d' / max 1 (β_lat m)| ≤ B_m := by
            intro p q r s a b c d'
            have hm_pos : (0 : ℝ) < max 1 (β_lat m) := lt_of_lt_of_le one_pos (le_max_left 1 _)
            have hdiv : |c_mix1 p q r s a b c d' / max 1 (β_lat m)| ≤
                |c_mix1 p q r s a b c d'| := by
              rw [abs_div, abs_of_pos hm_pos]
              exact div_le_self (abs_nonneg _) (le_max_left 1 _)
            refine hdiv.trans ?_
            have h8 := Finset.single_le_sum (f := fun x : Fin 4 ↦ |c_mix1 p q r s a b c x|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ d')
            have h7 := Finset.single_le_sum
              (f := fun x : Fin 4 ↦ ∑ y : Fin 4, |c_mix1 p q r s a b x y|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)
            have h6 := Finset.single_le_sum
              (f := fun x : Fin 4 ↦ ∑ y, ∑ z, |c_mix1 p q r s a x y z|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ b)
            have h5 := Finset.single_le_sum
              (f := fun x : Fin 4 ↦ ∑ y, ∑ z, ∑ w, |c_mix1 p q r s x y z w|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
            have h4 := Finset.single_le_sum
              (f := fun x : Fin 4 ↦ ∑ a', ∑ b', ∑ c', ∑ d'', |c_mix1 p q r x a' b' c' d''|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ s)
            have h3 := Finset.single_le_sum
              (f := fun x : Fin 4 ↦ ∑ s', ∑ a', ∑ b', ∑ c', ∑ d'', |c_mix1 p q x s' a' b' c' d''|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
            have h2 := Finset.single_le_sum
              (f := fun x : Fin 4 ↦
                ∑ r', ∑ s', ∑ a', ∑ b', ∑ c', ∑ d'', |c_mix1 p x r' s' a' b' c' d''|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ q)
            have h1 := Finset.single_le_sum
              (f := fun x : Fin 4 ↦
                ∑ q', ∑ r', ∑ s', ∑ a', ∑ b', ∑ c', ∑ d'', |c_mix1 x q' r' s' a' b' c' d''|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
            exact h8.trans (h7.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans h1))))))
          have hz_sym := abs_riemSymCurvZ_le
            (Z := fun a b c d' m' ↦ oneLoopPosNorm (c_z1 a b c d') (β_lat m')) hz_pt i j k l
          have hm_sum : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
              |riemSymCurvMix (fun p q r s m' a' b' c' d'' ↦ c_mix1 p q r s a' b' c' d'' /
                max 1 (β_lat m')) i j k l m a b c d'|) ≤ 256 * B_m := by
            calc (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, _)
                ≤ ∑ _a : Fin 4, ∑ _b : Fin 4, ∑ _c : Fin 4, ∑ _d' : Fin 4, B_m :=
                  Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
                    Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d' _ ↦
                      abs_riemSymCurvMix_le hm_pt i j k l a b c d'
              _ = 256 * B_m := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  ring
          linarith
    · refine ⟨(1 + |c_poly1 w|) * (2 * s₁) ^ w.length, 0, Eventually.of_forall fun m ↦ ?_⟩
      dsimp only [towerCoeffNorm, base, polyPerturbBaseTower4D, plaqCenteredMix]
      rw [pow_zero, mul_one]
      have hz := (oneLoopPosNorm_laws (c_poly1 w) (β_lat m)).2.1
      have hmu : ∀ item ∈ w,
          |singlePlaqMean4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) item| ≤ s₁ := by
        intro item _
        unfold singlePlaqMean4D
        refine WilsonTimeSymmetries4D.abs_ymExpect4D_le G L.carrier.continuous_wilsonPlaq _ _
          ?_ (fun U ↦ habs_s _)
        unfold singlePlaqObs
        exact L.carrier.continuous_wilsonPlaq.comp
          (continuous_orientedPlaqHolonomy4D (0 + idxSite (cube4 (N_lat m)) item.1)
            item.2.1 item.2.2)
      have hmix := centeredSublistMix_abs_sum_le_two_mul_pow _ hs1_pos.le w hmu
      exact mul_le_mul hz hmix
        (add_nonneg (pow_nonneg hs1_pos.le _) (list_weighted_pow_nonneg _ hs1_pos.le))
        (by positivity)
    · refine ⟨(1 + |c_loop1 p|) * (2 * (L.repDim : ℝ)) ^ p.length, 0,
        Eventually.of_forall fun m ↦ ?_⟩
      dsimp only [towerCoeffNorm, base, polyPerturbBaseTower4D, loopCenteredMix]
      rw [pow_zero, mul_one]
      have hz := (oneLoopPosNorm_laws (c_loop1 p) (β_lat m)).2.1
      have hmu : ∀ item ∈ p,
          |singleLoopMean4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            L.carrier.rep item| ≤ (L.repDim : ℝ) := by
        intro item _
        unfold singleLoopMean4D singleLoopObs
        exact WilsonTimeSymmetries4D.abs_ymExpect4D_le G L.carrier.continuous_wilsonPlaq _ _
          (continuous_closedLoopTraceObs L.carrier.rep item.1 item.2.1 item.2.2 0)
          (fun U ↦ (raw_observables_uniform_sup_bounds L.carrier L.carrier.rep 0 U).2.2.2.2.1
            item.1 item.2.1 item.2.2)
      have hmix := centeredSublistMix_abs_sum_le_two_mul_pow _ (Nat.cast_nonneg L.repDim) p hmu
      exact mul_le_mul hz hmix
        (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
          (list_weighted_pow_nonneg _ (Nat.cast_nonneg _)))
        (by positivity)
    · refine ⟨(1 + |c_aux1 p|) * (2 * (d_F : ℝ)) ^ p.length, 0,
        Eventually.of_forall fun m ↦ ?_⟩
      dsimp only [towerCoeffNorm, base, polyPerturbBaseTower4D, loopCenteredMix]
      rw [pow_zero, mul_one]
      have hz := (oneLoopPosNorm_laws (c_aux1 p) (β_lat m)).2.1
      have hmu : ∀ item ∈ p,
          |singleLoopMean4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            F_faith.rep item| ≤ (d_F : ℝ) := by
        intro item _
        unfold singleLoopMean4D singleLoopObs
        exact WilsonTimeSymmetries4D.abs_ymExpect4D_le G L.carrier.continuous_wilsonPlaq _ _
          (continuous_closedLoopTraceObs F_faith.rep item.1 item.2.1 item.2.2 0)
          (fun U ↦ (raw_observables_uniform_sup_bounds L.carrier F_faith.rep 0 U).2.2.2.2.1
            item.1 item.2.1 item.2.2)
      have hmix := centeredSublistMix_abs_sum_le_two_mul_pow _ (Nat.cast_nonneg d_F) p hmu
      exact mul_le_mul hz hmix
        (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
          (list_weighted_pow_nonneg _ (Nat.cast_nonneg _)))
        (by positivity)
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep N_lat β_lat base
    (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hsub := idc_nonScalar_hB_sub_of_loopSup L F_faith hℓ M₁ β_cross δβ K base p_uv hpoly
  refine ⟨hpoly, hrl.2.2.2.2.2.1, fun α {_} hc ↦ hsub α hc, fun hβ_top ↦ ?_⟩
  change Tendsto (fun m : ℕ ↦ z_tr + c_tr1 / max 1 (β_lat m)) atTop (𝓝 z_tr)
  have hmax_top : Tendsto (fun m : ℕ ↦ max 1 (β_lat m)) atTop atTop :=
    Filter.tendsto_atTop_mono (fun m ↦ le_max_right 1 (β_lat m)) hβ_top
  have hdiv0 : Tendsto (fun m : ℕ ↦ c_tr1 * (max 1 (β_lat m))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp hmax_top).const_mul c_tr1
  have hfn : (fun m : ℕ ↦ z_tr + c_tr1 / max 1 (β_lat m)) =
      fun m ↦ z_tr + c_tr1 * (max 1 (β_lat m))⁻¹ :=
    funext fun _ ↦ by rw [div_eq_mul_inv]
  rw [hfn]
  simpa only [add_zero] using tendsto_const_nhds.add hdiv0

/-- Proof-free positive polynomial inverse-spacing cap `(max 1 (1 + a_m⁻¹)) ^ k`. -/
def polyCap (ℓ_conf : ℝ) (M₁ k m : ℕ) : ℝ :=
  (max 1 (1 + (twoLoopSpacing ℓ_conf M₁ m)⁻¹)) ^ k

lemma polyCap_pos (ℓ_conf : ℝ) (M₁ k m : ℕ) : 0 < polyCap ℓ_conf M₁ k m :=
  pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) k

/-- General polynomial anomalous-dimension clamping adapter (`polyClampedRenormTower4D`):
    takes **zero proof arguments** so it embeds directly into `Prop` signatures without `let` or
    `have`, and unconditionally enforces `IsPolyRenormTower4D` across all `FullChannelIdx4D`. -/
def polyClampedRenormTower4D
    (s₁ : ℝ) (d_L d_aux : ℕ) (ℓ_conf : ℝ) (M₁ : ℕ) (d_poly : FullChannelIdx4D → ℕ)
    (base : CurvatureRenormTower4D) : CurvatureRenormTower4D :=
  let d_curv : ℕ := Finset.univ.sup fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
    d_poly (embedTag4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2))
  { base with
    Z_0mp := fun m ↦ min (base.Z_0mp m) (polyCap ℓ_conf M₁ (d_poly (embedTag4D .pseudoscalar0mp)) m)
    hZ_0mp_pos := fun m ↦ lt_min (base.hZ_0mp_pos m) (polyCap_pos _ _ _ _)
    Z_2pp_diag := fun m ↦ min (base.Z_2pp_diag m)
      (polyCap ℓ_conf M₁ (Finset.univ.sup fun μ : Fin 4 ↦ d_poly (embedTag4D (.stress2pp μ μ))) m)
    hZ_2pp_diag_pos := fun m ↦ lt_min (base.hZ_2pp_diag_pos m) (polyCap_pos _ _ _ _)
    Z_2pp_off := fun m ↦ min (base.Z_2pp_off m)
      (polyCap ℓ_conf M₁ (Finset.univ.sup fun pq : Fin 4 × Fin 4 ↦
        d_poly (embedTag4D (.stress2pp pq.1 pq.2))) m)
    hZ_2pp_off_pos := fun m ↦ lt_min (base.hZ_2pp_off_pos m) (polyCap_pos _ _ _ _)
    Z_trace_mix := fun m ↦
      max (-polyCap ℓ_conf M₁ 1 m) (min (base.Z_trace_mix m) (polyCap ℓ_conf M₁ 1 m))
    Z_curvQuad := fun i j k l m ↦ min (base.Z_curvQuad i j k l m) (polyCap ℓ_conf M₁ d_curv m)
    hZ_curvQuad_pos := fun i j k l m ↦ lt_min (base.hZ_curvQuad_pos i j k l m) (polyCap_pos _ _ _ _)
    curvQuadMix := fun i j k l m a b c d' ↦
      max (-polyCap ℓ_conf M₁ d_curv m)
        (min (base.curvQuadMix i j k l m a b c d') (polyCap ℓ_conf M₁ d_curv m))
    Z_poly := fun w m ↦
      min (base.Z_poly w m)
        (polyCap ℓ_conf M₁ (d_poly (embedPoly4D w)) m /
          max 1 (|s₁| ^ w.length +
            ((base.polyMix w m).map fun q ↦ |q.1| * |s₁| ^ q.2.length).sum))
    hZ_poly_pos := fun w m ↦ lt_min (base.hZ_poly_pos w m)
      (div_pos (polyCap_pos _ _ _ _) (lt_of_lt_of_le one_pos (le_max_left _ _)))
    Z_loopPoly := fun p m ↦
      min (base.Z_loopPoly p m)
        (polyCap ℓ_conf M₁ (d_poly (embedLoopPoly4D p)) m /
          max 1 ((d_L : ℝ) ^ p.length +
            ((base.loopPolyMix p m).map fun q ↦ |q.1| * (d_L : ℝ) ^ q.2.length).sum))
    hZ_loopPoly_pos := fun p m ↦ lt_min (base.hZ_loopPoly_pos p m)
      (div_pos (polyCap_pos _ _ _ _) (lt_of_lt_of_le one_pos (le_max_left _ _)))
    Z_auxLoop := fun p m ↦
      min (base.Z_auxLoop p m)
        (polyCap ℓ_conf M₁ (d_poly (embedAuxLoopPoly4D p)) m /
          max 1 ((d_aux : ℝ) ^ p.length +
            ((base.auxLoopMix p m).map fun q ↦ |q.1| * (d_aux : ℝ) ^ q.2.length).sum))
    hZ_auxLoop_pos := fun p m ↦ lt_min (base.hZ_auxLoop_pos p m)
      (div_pos (polyCap_pos _ _ _ _) (lt_of_lt_of_le one_pos (le_max_left _ _))) }

/-- **`PTVS1d` (`polyClampedRenormTower4D_isPoly_unconditional` — zero open hypotheses on
    `base`):**
    For **every** `base : CurvatureRenormTower4D` and **every** `d_poly : FullChannelIdx4D → ℕ`,
    `polyClampedRenormTower4D` satisfies `IsPolyRenormTower4D` unconditionally (`0` hypotheses on
    `base`) and preserves `Tendsto Z_trace_mix atTop (𝓝 z_tr)`. -/
theorem polyClampedRenormTower4D_isPoly_unconditional
    {s₁ ℓ_conf : ℝ} (hs₁ : 0 ≤ s₁) (hℓ : 0 < ℓ_conf)
    (d_L d_aux M₁ : ℕ) [NeZero M₁]
    (d_poly : FullChannelIdx4D → ℕ) (base : CurvatureRenormTower4D) :
    IsPolyRenormTower4D s₁ (d_L : ℝ) (d_aux : ℝ) ℓ_conf M₁
      (polyClampedRenormTower4D s₁ d_L d_aux ℓ_conf M₁ d_poly base) ∧
    ∀ z_tr : ℝ, Tendsto base.Z_trace_mix atTop (𝓝 z_tr) →
      Tendsto (polyClampedRenormTower4D s₁ d_L d_aux ℓ_conf M₁ d_poly base).Z_trace_mix
        atTop (𝓝 z_tr) := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hev_a1 : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₁ m ≤ 1 :=
    hsp.2.2.2.eventually (Iic_mem_nhds zero_lt_one)
  have hcap_le : ∀ (k m : ℕ), twoLoopSpacing ℓ_conf M₁ m ≤ 1 →
      polyCap ℓ_conf M₁ k m ≤ (2 : ℝ) ^ k * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ k := by
    intro k m hm1
    have ha_pos : 0 < twoLoopSpacing ℓ_conf M₁ m := hsp.1 m
    have hinv_ge1 : (1 : ℝ) ≤ (twoLoopSpacing ℓ_conf M₁ m)⁻¹ := (one_le_inv₀ ha_pos).mpr hm1
    unfold polyCap
    have hm_eq : max 1 (1 + (twoLoopSpacing ℓ_conf M₁ m)⁻¹) =
        1 + (twoLoopSpacing ℓ_conf M₁ m)⁻¹ := max_eq_right (by linarith)
    rw [hm_eq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have habs_clamp : ∀ {x C : ℝ}, 0 < C → |max (-C) (min x C)| ≤ C := by
    intro x C hC
    exact abs_le.mpr ⟨by linarith [le_max_left (-C) (min x C)],
      max_le (by linarith) (min_le_right x C)⟩
  set P_c := polyClampedRenormTower4D s₁ d_L d_aux ℓ_conf M₁ d_poly base
  refine ⟨?_, ?_⟩
  · intro α hsc
    rcases α with t | (w | (p | p))
    · cases t with
      | scalar0pp => exact absurd rfl hsc
      | pseudoscalar0mp =>
          let k := d_poly (embedTag4D .pseudoscalar0mp)
          refine ⟨(2 : ℝ) ^ k, k, hev_a1.mono fun m hm1 ↦ ?_⟩
          dsimp only [towerCoeffNorm, P_c, polyClampedRenormTower4D]
          rw [abs_of_pos (lt_min (base.hZ_0mp_pos m) (polyCap_pos _ _ _ _))]
          exact (min_le_right _ _).trans (hcap_le k m hm1)
      | stress2pp μ ν =>
          let k_d := Finset.univ.sup fun α' : Fin 4 ↦ d_poly (embedTag4D (.stress2pp α' α'))
          let k_o := Finset.univ.sup fun pq : Fin 4 × Fin 4 ↦
            d_poly (embedTag4D (.stress2pp pq.1 pq.2))
          let k_s := max 1 (max k_d k_o)
          refine ⟨(2 : ℝ) ^ k_d + 2 + (2 : ℝ) ^ k_o, k_s, hev_a1.mono fun m hm1 ↦ ?_⟩
          have ha_pos : 0 < twoLoopSpacing ℓ_conf M₁ m := hsp.1 m
          have hinv1 : (1 : ℝ) ≤ (twoLoopSpacing ℓ_conf M₁ m)⁻¹ := (one_le_inv₀ ha_pos).mpr hm1
          have hpow_mono : ∀ j : ℕ, j ≤ k_s →
              (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ j ≤ (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ k_s :=
            fun j hj ↦ pow_le_pow_right₀ hinv1 hj
          dsimp only [towerCoeffNorm, P_c, polyClampedRenormTower4D]
          split_ifs
          · have hd_le : |min (base.Z_2pp_diag m) (polyCap ℓ_conf M₁ k_d m)| ≤
                (2 : ℝ) ^ k_d * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ k_s := by
              rw [abs_of_pos (lt_min (base.hZ_2pp_diag_pos m) (polyCap_pos _ _ _ _))]
              exact ((min_le_right _ _).trans (hcap_le k_d m hm1)).trans
                (mul_le_mul_of_nonneg_left
                  (hpow_mono k_d ((le_max_left _ _).trans (le_max_right _ _))) (by positivity))
            have htr_le : |max (-polyCap ℓ_conf M₁ 1 m)
                (min (base.Z_trace_mix m) (polyCap ℓ_conf M₁ 1 m))| ≤
                2 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ k_s := by
              refine (habs_clamp (polyCap_pos _ _ 1 m)).trans ?_
              have h1 := hcap_le 1 m hm1
              rw [pow_one] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left
                (by simpa only [pow_one] using hpow_mono 1 (le_max_left 1 _)) zero_le_two)
            have hk_nn : 0 ≤ (2 : ℝ) ^ k_o * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ k_s := by positivity
            linarith
          · have ho_le : |min (base.Z_2pp_off m) (polyCap ℓ_conf M₁ k_o m)| ≤
                (2 : ℝ) ^ k_o * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ k_s := by
              rw [abs_of_pos (lt_min (base.hZ_2pp_off_pos m) (polyCap_pos _ _ _ _))]
              exact ((min_le_right _ _).trans (hcap_le k_o m hm1)).trans
                (mul_le_mul_of_nonneg_left
                  (hpow_mono k_o ((le_max_right _ _).trans (le_max_right _ _))) (by positivity))
            have h1_nn : 0 ≤ ((2 : ℝ) ^ k_d + 2) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ k_s := by
              positivity
            linarith
      | curvQuad i j k l =>
          let d_c := Finset.univ.sup fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
            d_poly (embedTag4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2))
          refine ⟨257 * (2 : ℝ) ^ d_c, d_c, hev_a1.mono fun m hm1 ↦ ?_⟩
          dsimp only [towerCoeffNorm, riemSymRenormTower4D, P_c, polyClampedRenormTower4D]
          have hcap_c := hcap_le d_c m hm1
          have hz_pt : ∀ a b c d' : Fin 4,
              |min (base.Z_curvQuad a b c d' m) (polyCap ℓ_conf M₁ d_c m)| ≤
                polyCap ℓ_conf M₁ d_c m := fun a b c d' ↦ by
            rw [abs_of_pos (lt_min (base.hZ_curvQuad_pos a b c d' m) (polyCap_pos _ _ _ _))]
            exact min_le_right _ _
          have hm_pt : ∀ p q r s a b c d' : Fin 4,
              |max (-polyCap ℓ_conf M₁ d_c m)
                (min (base.curvQuadMix p q r s m a b c d') (polyCap ℓ_conf M₁ d_c m))| ≤
                polyCap ℓ_conf M₁ d_c m :=
            fun _ _ _ _ _ _ _ _ ↦ habs_clamp (polyCap_pos _ _ _ _)
          have hz_s := abs_riemSymCurvZ_le
            (Z := fun a b c d' m' ↦ min (base.Z_curvQuad a b c d' m') (polyCap ℓ_conf M₁ d_c m'))
            hz_pt i j k l
          have hm_s : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
              |riemSymCurvMix (fun p q r s m' a' b' c' d'' ↦
                max (-polyCap ℓ_conf M₁ d_c m')
                  (min (base.curvQuadMix p q r s m' a' b' c' d'') (polyCap ℓ_conf M₁ d_c m')))
                i j k l m a b c d'|) ≤ 256 * polyCap ℓ_conf M₁ d_c m := by
            calc (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, _)
                ≤ ∑ _a : Fin 4, ∑ _b : Fin 4, ∑ _c : Fin 4, ∑ _d' : Fin 4,
                    polyCap ℓ_conf M₁ d_c m :=
                  Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
                    Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d' _ ↦
                      abs_riemSymCurvMix_le hm_pt i j k l a b c d'
              _ = 256 * polyCap ℓ_conf M₁ d_c m := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  ring
          linarith
    · let k := d_poly (embedPoly4D w)
      refine ⟨(2 : ℝ) ^ k, k, hev_a1.mono fun m hm1 ↦ ?_⟩
      dsimp only [towerCoeffNorm, P_c, polyClampedRenormTower4D]
      rw [abs_of_nonneg hs₁]
      set S_w := s₁ ^ w.length + ((base.polyMix w m).map fun q ↦ |q.1| * s₁ ^ q.2.length).sum
      have hSw_nn : 0 ≤ S_w :=
        add_nonneg (pow_nonneg hs₁ _) (list_weighted_pow_nonneg _ hs₁)
      have hmax_pos : 0 < max 1 S_w := lt_of_lt_of_le one_pos (le_max_left 1 S_w)
      rw [abs_of_pos (lt_min (base.hZ_poly_pos w m) (div_pos (polyCap_pos _ _ _ _) hmax_pos))]
      calc min (base.Z_poly w m) (polyCap ℓ_conf M₁ k m / max 1 S_w) * S_w
          ≤ (polyCap ℓ_conf M₁ k m / max 1 S_w) * max 1 S_w :=
            mul_le_mul (min_le_right _ _) (le_max_right 1 S_w) hSw_nn
              (div_pos (polyCap_pos _ _ _ _) hmax_pos).le
        _ = polyCap ℓ_conf M₁ k m := div_mul_cancel₀ _ hmax_pos.ne'
        _ ≤ (2 : ℝ) ^ k * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ k := hcap_le k m hm1
    · let k := d_poly (embedLoopPoly4D p)
      refine ⟨(2 : ℝ) ^ k, k, hev_a1.mono fun m hm1 ↦ ?_⟩
      dsimp only [towerCoeffNorm, P_c, polyClampedRenormTower4D]
      set S_p := (d_L : ℝ) ^ p.length +
        ((base.loopPolyMix p m).map fun q ↦ |q.1| * (d_L : ℝ) ^ q.2.length).sum
      have hSp_nn : 0 ≤ S_p :=
        add_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
          (list_weighted_pow_nonneg _ (Nat.cast_nonneg _))
      have hmax_pos : 0 < max 1 S_p := lt_of_lt_of_le one_pos (le_max_left 1 S_p)
      rw [abs_of_pos (lt_min (base.hZ_loopPoly_pos p m) (div_pos (polyCap_pos _ _ _ _) hmax_pos))]
      calc min (base.Z_loopPoly p m) (polyCap ℓ_conf M₁ k m / max 1 S_p) * S_p
          ≤ (polyCap ℓ_conf M₁ k m / max 1 S_p) * max 1 S_p :=
            mul_le_mul (min_le_right _ _) (le_max_right 1 S_p) hSp_nn
              (div_pos (polyCap_pos _ _ _ _) hmax_pos).le
        _ = polyCap ℓ_conf M₁ k m := div_mul_cancel₀ _ hmax_pos.ne'
        _ ≤ (2 : ℝ) ^ k * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ k := hcap_le k m hm1
    · let k := d_poly (embedAuxLoopPoly4D p)
      refine ⟨(2 : ℝ) ^ k, k, hev_a1.mono fun m hm1 ↦ ?_⟩
      dsimp only [towerCoeffNorm, P_c, polyClampedRenormTower4D]
      set S_p := (d_aux : ℝ) ^ p.length +
        ((base.auxLoopMix p m).map fun q ↦ |q.1| * (d_aux : ℝ) ^ q.2.length).sum
      have hSp_nn : 0 ≤ S_p :=
        add_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
          (list_weighted_pow_nonneg _ (Nat.cast_nonneg _))
      have hmax_pos : 0 < max 1 S_p := lt_of_lt_of_le one_pos (le_max_left 1 S_p)
      rw [abs_of_pos (lt_min (base.hZ_auxLoop_pos p m) (div_pos (polyCap_pos _ _ _ _) hmax_pos))]
      calc min (base.Z_auxLoop p m) (polyCap ℓ_conf M₁ k m / max 1 S_p) * S_p
          ≤ (polyCap ℓ_conf M₁ k m / max 1 S_p) * max 1 S_p :=
            mul_le_mul (min_le_right _ _) (le_max_right 1 S_p) hSp_nn
              (div_pos (polyCap_pos _ _ _ _) hmax_pos).le
        _ = polyCap ℓ_conf M₁ k m := div_mul_cancel₀ _ hmax_pos.ne'
        _ ≤ (2 : ℝ) ^ k * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ k := hcap_le k m hm1
  · intro z_tr hlim
    have hnear : ∀ᶠ m : ℕ in atTop, |base.Z_trace_mix m - z_tr| < 1 := by
      have hm := Metric.tendsto_nhds.mp hlim 1 one_pos
      exact hm.mono fun m h ↦ by simpa [Real.dist_eq] using h
    have hinv_top : Tendsto (fun m : ℕ ↦ (twoLoopSpacing ℓ_conf M₁ m)⁻¹) atTop atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsp.2.2.2
          (Eventually.of_forall fun m ↦ hsp.1 m))
    have hlarge : ∀ᶠ m : ℕ in atTop, |z_tr| + 1 ≤ (twoLoopSpacing ℓ_conf M₁ m)⁻¹ :=
      hinv_top.eventually_ge_atTop (|z_tr| + 1)
    refine hlim.congr' ?_
    filter_upwards [hnear, hlarge] with m hm_near hm_lg
    dsimp only [P_c, polyClampedRenormTower4D, polyCap]
    rw [pow_one]
    have hcap_ge : |base.Z_trace_mix m| ≤ max 1 (1 + (twoLoopSpacing ℓ_conf M₁ m)⁻¹) := by
      have h1 : |base.Z_trace_mix m| ≤ |z_tr| + 1 := by
        have hsub := abs_sub_abs_le_abs_sub (base.Z_trace_mix m) z_tr
        linarith
      exact h1.trans ((by linarith : |z_tr| + 1 ≤ 1 + (twoLoopSpacing ℓ_conf M₁ m)⁻¹).trans
        (le_max_right _ _))
    have hmin_eq : min (base.Z_trace_mix m) (max 1 (1 + (twoLoopSpacing ℓ_conf M₁ m)⁻¹)) =
        base.Z_trace_mix m := min_eq_left ((le_abs_self _).trans hcap_ge)
    rw [hmin_eq]
    exact (max_eq_right (neg_le_of_abs_le hcap_ge)).symm

/-! ## Section 2 (`PTVS2`): `ballCondGibbsMeasure` & Cold-Vacuum Interior Haar Schwinger–Dyson -/

private lemma continuous_patchBallLinks_in_ptvs {G : Type*} [TopologicalSpace G]
    (M r : ℕ) (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    Continuous (fun u_in : Subtype (ballLinkPred M r z) → G ↦ patchBallLinks M r z u_in W) := by
  refine continuous_pi fun e ↦ ?_
  unfold patchBallLinks
  by_cases he : ballLinkPred M r z e
  · simp only [he, ↓reduceDIte]
    exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M r z))
  · simp only [he, ↓reduceDIte]
    exact continuous_const

/-- Normalized conditional Wilson–Gibbs probability measure on `Link4D (cube4 M) → G` holding
    exterior links fixed to `W` (`W = 1` gives the cold-vacuum exterior measure). -/
def ballCondGibbsMeasure (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G) : Measure (Link4D (cube4 M) → G) :=
  Measure.map (fun u_in ↦ patchBallLinks M r z u_in W)
    ((ballLinkHaar G M r z).withDensity fun u_in ↦
      ENNReal.ofReal
        (wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) /
          ballCondPartition G s β M r z W))

/-- **`PTVS2a-1` (`ballCondExpect_eq_integral_gibbs` — zero open hypotheses):**
    `ballCondGibbsMeasure G s β M r z W` is a probability measure on `Link4D (cube4 M) → G` whose
    integral on every continuous observable `Φ` equals `ballCondExpect G s β M r z Φ W` (in
    particular at `W = 1` cold vacuum exterior). -/
theorem ballCondExpect_eq_integral_gibbs
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M r : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    IsProbabilityMeasure (ballCondGibbsMeasure G s β M r z W) ∧
    ∀ (Φ : (Link4D (cube4 M) → G) → ℝ), Continuous Φ →
      (∫ U : Link4D (cube4 M) → G, Φ U ∂(ballCondGibbsMeasure G s β M r z W)) =
        ballCondExpect G s β M r z Φ W := by
  let μ_in := ballLinkHaar G M r z
  have : IsProbabilityMeasure μ_in := by dsimp [μ_in]; unfold ballLinkHaar; infer_instance
  let p_W : (Subtype (ballLinkPred M r z) → G) → (Link4D (cube4 M) → G) :=
    fun u_in ↦ patchBallLinks M r z u_in W
  have hp_cont : Continuous p_W := continuous_patchBallLinks_in_ptvs M r z W
  let B_w : (Subtype (ballLinkPred M r z) → G) → ℝ :=
    fun u_in ↦ wilsonBoltzmann4D s β (p_W u_in)
  have hB_cont : Continuous B_w := (continuous_wilsonBoltzmann4D G hs β).comp hp_cont
  have hB_int : Integrable B_w μ_in :=
    hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set Z : ℝ := ballCondPartition G s β M r z W
  have hZ_pos : 0 < Z := ballCondPartition_pos G hs β M r z W
  let ρ : (Subtype (ballLinkPred M r z) → G) → ENNReal :=
    fun u_in ↦ ENNReal.ofReal (B_w u_in / Z)
  have hρ_meas : Measurable ρ := (hB_cont.measurable.div_const Z).ennreal_ofReal
  let ν_in : Measure (Subtype (ballLinkPred M r z) → G) := μ_in.withDensity ρ
  have hlint : ∫⁻ u_in, ρ u_in ∂μ_in = 1 := by
    have hdiv_int : Integrable (fun u_in ↦ B_w u_in / Z) μ_in := hB_int.div_const Z
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hdiv_int
      (Eventually.of_forall fun u_in ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le)]
    have hZ_eq : (∫ u_in, B_w u_in ∂μ_in) = Z := rfl
    rw [MeasureTheory.integral_div, hZ_eq, div_self hZ_pos.ne', ENNReal.ofReal_one]
  have : IsProbabilityMeasure ν_in := ⟨by
    dsimp [ν_in]
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hlint]⟩
  have hprob_map : IsProbabilityMeasure (Measure.map p_W ν_in) :=
    ⟨by rw [Measure.map_apply hp_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine ⟨hprob_map, fun Φ hΦ ↦ ?_⟩
  change (∫ U, Φ U ∂(Measure.map p_W ν_in)) = ballCondExpect G s β M r z Φ W
  rw [integral_map hp_cont.measurable.aemeasurable
    (by
      have hc : Continuous Φ := hΦ
      exact hc.aestronglyMeasurable)]
  dsimp only [ν_in]
  rw [integral_withDensity_eq_integral_toReal_smul hρ_meas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpt : (fun u_in ↦ (ρ u_in).toReal • Φ (p_W u_in)) =
      fun u_in ↦ (B_w u_in * Φ (p_W u_in)) / Z := funext fun u_in ↦ by
    have hB_nn : 0 ≤ B_w u_in := by
      dsimp only [B_w, wilsonBoltzmann4D]
      exact (Real.exp_pos _).le
    dsimp only [ρ]
    rw [ENNReal.toReal_ofReal (div_nonneg hB_nn hZ_pos.le), smul_eq_mul]
    ring
  rw [hpt, MeasureTheory.integral_div]
  rfl

/-- Single-link left multiplication on interior ball configurations
    `Subtype (ballLinkPred M r z) → G`. -/
def ballLinkMul {G : Type*} [Mul G] (M r : ℕ) (z : Site4D (cube4 M))
    (e_in : Subtype (ballLinkPred M r z)) (g : G)
    (u_in : Subtype (ballLinkPred M r z) → G) : Subtype (ballLinkPred M r z) → G :=
  fun k ↦ if k = e_in then g * u_in k else u_in k

private lemma patchBallLinks_ballLinkMul {G : Type*} [Group G] (M r : ℕ)
    (z : Site4D (cube4 M)) {e₀ : Link4D (cube4 M)} (he₀ : ballLinkPred M r z e₀) (g : G)
    (u_in : Subtype (ballLinkPred M r z) → G) (W : Link4D (cube4 M) → G) :
    patchBallLinks M r z (ballLinkMul M r z ⟨e₀, he₀⟩ g u_in) W =
      linkMul e₀ g (patchBallLinks M r z u_in W) := by
  funext e
  by_cases heq : e = e₀
  · subst heq
    simp only [patchBallLinks, he₀, ↓reduceDIte, ballLinkMul, ↓reduceIte, linkMul]
  · by_cases he : ballLinkPred M r z e
    · have hsub_ne : (⟨e, he⟩ : Subtype (ballLinkPred M r z)) ≠ ⟨e₀, he₀⟩ :=
        fun h ↦ heq (congrArg Subtype.val h)
      simp only [patchBallLinks, he, ↓reduceDIte, ballLinkMul, hsub_ne, ↓reduceIte,
        linkMul, heq]
    · simp only [patchBallLinks, he, ↓reduceDIte, linkMul, heq, ↓reduceIte]

private lemma measurePreserving_ballLinkMul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (e_in : Subtype (ballLinkPred M r z)) (g : G) :
    MeasurePreserving (ballLinkMul M r z e_in g) (ballLinkHaar G M r z)
      (ballLinkHaar G M r z) := by
  have hf : ∀ k : Subtype (ballLinkPred M r z),
      MeasurePreserving (fun u : G ↦ if k = e_in then g * u else u)
        (probHaar G) (probHaar G) := by
    intro k
    by_cases h : k = e_in
    · simp only [h, ↓reduceIte]
      exact ⟨measurable_const_mul g, probHaar_mul_left G g⟩
    · simp only [h, ↓reduceIte]
      exact MeasurePreserving.id _
  have h := MeasureTheory.measurePreserving_pi
    (fun _ : Subtype (ballLinkPred M r z) ↦ probHaar G)
    (fun _ : Subtype (ballLinkPred M r z) ↦ probHaar G) hf
  have heq : (fun (u_in : Subtype (ballLinkPred M r z) → G)
        (k : Subtype (ballLinkPred M r z)) ↦ if k = e_in then g * u_in k else u_in k) =
      ballLinkMul M r z e_in g := rfl
  rw [← heq]
  exact h

/-- **`PTVS2a-2` (`ballCondExpect_linkVar_schwingerDyson_eq_zero` — zero open hypotheses):**
    Exact interior-ball Haar single-link integration-by-parts for **every** interior link `e₀`
    (`ballLinkPred M r z e₀`), group step `g : G`, continuous observable `F`, and exterior
    configuration `W` (and specifically at the cold-vacuum exterior `W = 1`). -/
theorem ballCondExpect_linkVar_schwingerDyson_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) {e₀ : Link4D (cube4 M)} (he₀ : ballLinkPred M r z e₀)
    (g : G) {F : (Link4D (cube4 M) → G) → ℝ} (hF : Continuous F) :
    (∀ W : Link4D (cube4 M) → G,
      ballCondExpect G s β M r z
        (fun U ↦ F (linkMul e₀ g U) * (Real.exp (linkMulDeltaAction s β e₀ g U) - 1) +
          (F (linkMul e₀ g U) - F U)) W = 0) ∧
    ballCondExpect G s β M r z
      (fun U ↦ F (linkMul e₀ g U) * (Real.exp (linkMulDeltaAction s β e₀ g U) - 1) +
        (F (linkMul e₀ g U) - F U)) 1 = 0 ∧
    (∫ U : Link4D (cube4 M) → G,
      (F (linkMul e₀ g U) * (Real.exp (linkMulDeltaAction s β e₀ g U) - 1) +
        (F (linkMul e₀ g U) - F U))
      ∂(ballCondGibbsMeasure G s β M r z 1)) = 0 := by
  have hall : ∀ W : Link4D (cube4 M) → G,
      ballCondExpect G s β M r z
        (fun U ↦ F (linkMul e₀ g U) * (Real.exp (linkMulDeltaAction s β e₀ g U) - 1) +
          (F (linkMul e₀ g U) - F U)) W = 0 := by
    intro W
    let μ_in := ballLinkHaar G M r z
    have : IsProbabilityMeasure μ_in := by dsimp [μ_in]; unfold ballLinkHaar; infer_instance
    have hmp := measurePreserving_ballLinkMul (G := G) M r z ⟨e₀, he₀⟩ g
    let G_in : (Subtype (ballLinkPred M r z) → G) → ℝ :=
      fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
        F (patchBallLinks M r z u_in W)
    have hp_cont := continuous_patchBallLinks_in_ptvs (G := G) M r z W
    have hG_cont : Continuous G_in :=
      ((continuous_wilsonBoltzmann4D G hs β).comp hp_cont).mul (hF.comp hp_cont)
    have hinv : (∫ u_in, G_in (ballLinkMul M r z ⟨e₀, he₀⟩ g u_in) ∂μ_in) =
        ∫ u_in, G_in u_in ∂μ_in := by
      have hm := integral_map (μ := μ_in) hmp.measurable.aemeasurable (f := G_in)
        (by rw [hmp.map_eq]; exact hG_cont.aestronglyMeasurable)
      rw [hmp.map_eq] at hm
      exact hm.symm
    have hboltz : ∀ U : Link4D (cube4 M) → G,
        wilsonBoltzmann4D s β (linkMul e₀ g U) =
          wilsonBoltzmann4D s β U * Real.exp (linkMulDeltaAction s β e₀ g U) :=
      fun U ↦ wilsonBoltzmann4D_linkMul_eq s β e₀ g U
    have hpt : ∀ u_in : Subtype (ballLinkPred M r z) → G,
        wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
          (F (linkMul e₀ g (patchBallLinks M r z u_in W)) *
              (Real.exp (linkMulDeltaAction s β e₀ g (patchBallLinks M r z u_in W)) - 1) +
            (F (linkMul e₀ g (patchBallLinks M r z u_in W)) -
              F (patchBallLinks M r z u_in W))) =
        G_in (ballLinkMul M r z ⟨e₀, he₀⟩ g u_in) - G_in u_in := by
      intro u_in
      dsimp only [G_in]
      rw [patchBallLinks_ballLinkMul M r z he₀ g u_in W,
        hboltz (patchBallLinks M r z u_in W)]
      ring
    have hbm_cont : Continuous (ballLinkMul M r z ⟨e₀, he₀⟩ g) := by
      refine continuous_pi fun k ↦ ?_
      unfold ballLinkMul
      by_cases hk : k = ⟨e₀, he₀⟩
      · simp only [hk, ↓reduceIte]
        exact continuous_const.mul (continuous_apply _)
      · simp only [hk, ↓reduceIte]
        exact continuous_apply _
    have hint1 : Integrable (fun a ↦ G_in (ballLinkMul M r z ⟨e₀, he₀⟩ g a)) μ_in :=
      (hG_cont.comp hbm_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable G_in μ_in :=
      hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold ballCondExpect
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_sub hint1 hint2, hinv, sub_self, zero_div]
  have hSD_cont : Continuous
      (fun U : Link4D (cube4 M) → G ↦
        F (linkMul e₀ g U) * (Real.exp (linkMulDeltaAction s β e₀ g U) - 1) +
          (F (linkMul e₀ g U) - F U)) := by
    have hlm := hF.comp (continuous_linkMul_config e₀ g)
    have hda := continuous_linkMulDeltaAction_config hs β e₀ g
    exact (hlm.mul ((Real.continuous_exp.comp hda).sub continuous_const)).add (hlm.sub hF)
  refine ⟨hall, hall 1, ?_⟩
  rw [(ballCondExpect_eq_integral_gibbs G hs β M r z 1).2 _ hSD_cont]
  exact hall 1

private lemma torusCoordDist_add_one_le_one_ptvs {M : ℕ} [NeZero M] (u : ZMod M) :
    torusCoordDist M u (u + 1) ≤ 1 ∧ torusCoordDist M (u + 1) u ≤ 1 := by
  have h1 : torusCoordDist M u (u + 1) ≤ 1 := by
    unfold torusCoordDist
    have hsub : u + 1 - u = (1 : ZMod M) := by ring
    refine (min_le_right _ _).trans ?_
    rw [hsub]
    rcases eq_or_ne M 1 with rfl | hne
    · have hlt := ZMod.val_lt (1 : ZMod 1); omega
    · have hm : 1 < M := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne M, hne⟩
      have : Fact (1 < M) := ⟨hm⟩
      rw [ZMod.val_one]
  exact ⟨h1, by rwa [torusCoordDist_symm]⟩

private lemma torusInfDist_shiftSite_pair_le_one_ptvs {M : ℕ} [NeZero M]
    (y : Site4D (cube4 M)) {μ ν : Fin 4} (hne : μ ≠ ν) :
    torusInfDist M (shiftSite4D y μ) (shiftSite4D y ν) ≤ 1 := by
  unfold torusInfDist
  refine Finset.sup_le fun κ _ ↦ ?_
  by_cases hκμ : κ = μ
  · subst hκμ
    have h1 : shiftSite4D y κ κ = y κ + 1 := by simp [shiftSite4D]
    have h2 : shiftSite4D y ν κ = y κ := by
      unfold shiftSite4D
      exact Function.update_of_ne hne _ _
    rw [h1, h2]
    exact (torusCoordDist_add_one_le_one_ptvs (y κ)).2
  · by_cases hκν : κ = ν
    · subst hκν
      have h1 : shiftSite4D y μ κ = y κ := by
        unfold shiftSite4D
        exact Function.update_of_ne hne.symm _ _
      have h2 : shiftSite4D y κ κ = y κ + 1 := by simp [shiftSite4D]
      rw [h1, h2]
      exact (torusCoordDist_add_one_le_one_ptvs (y κ)).1
    · have h1 : shiftSite4D y μ κ = y κ := by
        unfold shiftSite4D
        exact Function.update_of_ne hκμ _ _
      have h2 : shiftSite4D y ν κ = y κ := by
        unfold shiftSite4D
        exact Function.update_of_ne hκν _ _
      rw [h1, h2]
      exact (torusCoordDist_self M (y κ)).le.trans (Nat.zero_le 1)

/-- **`PTVS2b` (`deepInterior_staple_in_ball_and_vacuumSD_eq` — zero open hypotheses):**
    Whenever `1 ≤ r` and `e₀` lies strictly inside the boundary (`ballLinkPred M (r - 1) z e₀`):
    1. **All 4 links** of every staple plaquette `p ∈ linkStaplePlaquettes (cube4 M) e₀` lie inside
       `ballLinkPred M r z` (`p ∈ strictlyInsidePlaqs M r z`);
    2. `linkMulDeltaAction s β e₀ g (patchBallLinks M r z u_in W)` is completely independent of the
       exterior configuration `W` (`= linkMulDeltaAction ... (patchBallLinks M r z u_in 1)`);
    3. Every local finite-step Schwinger–Dyson operator `localFiniteStepSDOp` whose varied links lie
       in `ballLinkPred M (r - 1) z` satisfies **both**
       `ballCondExpect G s β M r z (localFiniteStepSDOp ... x) 1 = 0` **and**
       `ymExpect4D G s β (cube4 M) (localFiniteStepSDOp ... x) = 0`. -/
theorem deepInterior_staple_in_ball_and_vacuumSD_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (hr1 : 1 ≤ r)
    (z : Site4D (cube4 M)) :
    (∀ {e₀ : Link4D (cube4 M)}, ballLinkPred M (r - 1) z e₀ →
      ∀ p ∈ linkStaplePlaquettes (cube4 M) e₀, p ∈ strictlyInsidePlaqs M r z) ∧
    (∀ {e₀ : Link4D (cube4 M)}, ballLinkPred M (r - 1) z e₀ →
      ∀ (g : G) (u_in : Subtype (ballLinkPred M r z) → G) (W : Link4D (cube4 M) → G),
        linkMulDeltaAction s β e₀ g (patchBallLinks M r z u_in W) =
          linkMulDeltaAction s β e₀ g (patchBallLinks M r z u_in 1)) ∧
    (∀ {ι : Type*} [Fintype ι]
      (e_at : ι → Site4D (cube4 M) → Link4D (cube4 M))
      (g_step : ι → G)
      (K_pre : ι → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
      (x : Site4D (cube4 M)),
      (∀ α : ι, ballLinkPred M (r - 1) z (e_at α x)) →
      (∀ α : ι, Continuous (K_pre α x)) →
      ballCondExpect G s β M r z (localFiniteStepSDOp s β e_at g_step K_pre x) 1 = 0 ∧
      ymExpect4D G s β (cube4 M) (localFiniteStepSDOp s β e_at g_step K_pre x) = 0) := by
  have hstaple_in : ∀ {e₀ : Link4D (cube4 M)}, ballLinkPred M (r - 1) z e₀ →
      ∀ p ∈ linkStaplePlaquettes (cube4 M) e₀, p ∈ strictlyInsidePlaqs M r z := by
    intro e₀ he₀ p hp
    change torusInfDist M z e₀.1 ≤ r - 1 at he₀
    rcases p with ⟨y, ⟨⟨μ, ν⟩, hμν⟩⟩
    have hne : μ ≠ ν := ne_of_lt hμν
    unfold linkStaplePlaquettes at hp
    have hmem := (Finset.mem_filter.mp hp).2
    rw [strictlyInsidePlaqs, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold plaqStrictlyInsideBall
    rw [decide_eq_true_eq]
    dsimp only
    rcases hmem with h1 | h2 | h3 | h4
    · have hy : y = e₀.1 := (Prod.ext_iff.mp h1).1
      subst hy
      have hd_y : torusInfDist M z e₀.1 ≤ r := by omega
      have hd_μ : torusInfDist M z (shiftSite4D e₀.1 μ) ≤ r := by
        have ht := torusInfDist_triangle z e₀.1 (shiftSite4D e₀.1 μ)
        have hs := torusInfDist_shiftSite4D_le_one e₀.1 μ
        omega
      have hd_ν : torusInfDist M z (shiftSite4D e₀.1 ν) ≤ r := by
        have ht := torusInfDist_triangle z e₀.1 (shiftSite4D e₀.1 ν)
        have hs := torusInfDist_shiftSite4D_le_one e₀.1 ν
        omega
      exact ⟨hd_y, hd_μ, hd_ν⟩
    · have hsh : shiftSite4D y μ = e₀.1 := (Prod.ext_iff.mp h2).1
      have hd_μ : torusInfDist M z (shiftSite4D y μ) ≤ r - 1 := by rwa [hsh]
      have hd_y : torusInfDist M z y ≤ r := by
        have ht := torusInfDist_triangle z (shiftSite4D y μ) y
        have hs := torusInfDist_shiftSite4D_le_one y μ
        rw [torusInfDist_symm] at hs
        omega
      have hd_ν : torusInfDist M z (shiftSite4D y ν) ≤ r := by
        have ht := torusInfDist_triangle z (shiftSite4D y μ) (shiftSite4D y ν)
        have hp_le := torusInfDist_shiftSite_pair_le_one_ptvs y hne
        omega
      exact ⟨hd_y, by omega, hd_ν⟩
    · have hsh : shiftSite4D y ν = e₀.1 := (Prod.ext_iff.mp h3).1
      have hd_ν : torusInfDist M z (shiftSite4D y ν) ≤ r - 1 := by rwa [hsh]
      have hd_y : torusInfDist M z y ≤ r := by
        have ht := torusInfDist_triangle z (shiftSite4D y ν) y
        have hs := torusInfDist_shiftSite4D_le_one y ν
        rw [torusInfDist_symm] at hs
        omega
      have hd_μ : torusInfDist M z (shiftSite4D y μ) ≤ r := by
        have ht := torusInfDist_triangle z (shiftSite4D y ν) (shiftSite4D y μ)
        have hp_le := torusInfDist_shiftSite_pair_le_one_ptvs y hne.symm
        omega
      exact ⟨hd_y, hd_μ, by omega⟩
    · have hy : y = e₀.1 := (Prod.ext_iff.mp h4).1
      subst hy
      have hd_y : torusInfDist M z e₀.1 ≤ r := by omega
      have hd_μ : torusInfDist M z (shiftSite4D e₀.1 μ) ≤ r := by
        have ht := torusInfDist_triangle z e₀.1 (shiftSite4D e₀.1 μ)
        have hs := torusInfDist_shiftSite4D_le_one e₀.1 μ
        omega
      have hd_ν : torusInfDist M z (shiftSite4D e₀.1 ν) ≤ r := by
        have ht := torusInfDist_triangle z e₀.1 (shiftSite4D e₀.1 ν)
        have hs := torusInfDist_shiftSite4D_le_one e₀.1 ν
        omega
      exact ⟨hd_y, hd_μ, hd_ν⟩
  have hdelta_eq : ∀ {e₀ : Link4D (cube4 M)}, ballLinkPred M (r - 1) z e₀ →
      ∀ (g : G) (u_in : Subtype (ballLinkPred M r z) → G) (W : Link4D (cube4 M) → G),
        linkMulDeltaAction s β e₀ g (patchBallLinks M r z u_in W) =
          linkMulDeltaAction s β e₀ g (patchBallLinks M r z u_in 1) := by
    intro e₀ he₀ g u_in W
    have he_r : ballLinkPred M r z e₀ := by
      change torusInfDist M z e₀.1 ≤ r
      change torusInfDist M z e₀.1 ≤ r - 1 at he₀
      omega
    unfold linkMulDeltaAction
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_in := hstaple_in he₀ p hp
    have hsplit_W := (wilsonBoltzmann4D_patchBallLinks_split G s β M r z u_in W).2.2.1 p hp_in
    have hsplit_m := (wilsonBoltzmann4D_patchBallLinks_split G s β M r z
      (ballLinkMul M r z ⟨e₀, he_r⟩ g u_in) W).2.2.1 p hp_in
    rw [← patchBallLinks_ballLinkMul M r z he_r g u_in W,
      ← patchBallLinks_ballLinkMul M r z he_r g u_in 1,
      hsplit_m, hsplit_W]
  refine ⟨hstaple_in, hdelta_eq, fun {_} [_] e_at g_step K_pre x he_in hK_cont ↦ ⟨?_, ?_⟩⟩
  · let μ_in := ballLinkHaar G M r z
    have : IsProbabilityMeasure μ_in := by dsimp [μ_in]; unfold ballLinkHaar; infer_instance
    let term_α := fun α (U : Link4D (cube4 M) → G) ↦
      K_pre α x (linkMul (e_at α x) (g_step α) U) *
        (Real.exp (linkMulDeltaAction s β (e_at α x) (g_step α) U) - 1) +
      (K_pre α x (linkMul (e_at α x) (g_step α) U) - K_pre α x U)
    have ht_cont : ∀ α, Continuous (term_α α) := fun α ↦ by
      have hlm := (hK_cont α).comp (continuous_linkMul_config (e_at α x) (g_step α))
      have hda := continuous_linkMulDeltaAction_config hs β (e_at α x) (g_step α)
      exact (hlm.mul ((Real.continuous_exp.comp hda).sub continuous_const)).add
        (hlm.sub (hK_cont α))
    have hp_cont := continuous_patchBallLinks_in_ptvs (G := G) M r z 1
    have hbw_cont : Continuous (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r z u_in 1)) :=
      (continuous_wilsonBoltzmann4D G hs β).comp hp_cont
    unfold ballCondExpect localFiniteStepSDOp
    have hpt : (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r z u_in 1) *
          ∑ α, term_α α (patchBallLinks M r z u_in 1)) =
        fun u_in ↦ ∑ α, wilsonBoltzmann4D s β (patchBallLinks M r z u_in 1) *
          term_α α (patchBallLinks M r z u_in 1) :=
      funext fun _ ↦ Finset.mul_sum _ _ _
    have hint_α : ∀ α ∈ Finset.univ, Integrable
        (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r z u_in 1) *
          term_α α (patchBallLinks M r z u_in 1)) μ_in :=
      fun α _ ↦ (hbw_cont.mul ((ht_cont α).comp hp_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hpt, MeasureTheory.integral_finsetSum Finset.univ
      (f := fun α u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r z u_in 1) *
        term_α α (patchBallLinks M r z u_in 1)) hint_α, Finset.sum_div]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have he_r : ballLinkPred M r z (e_at α x) := by
      have h0 := he_in α
      change torusInfDist M z (e_at α x).1 ≤ r - 1 at h0
      change torusInfDist M z (e_at α x).1 ≤ r
      omega
    exact (ballCondExpect_linkVar_schwingerDyson_eq_zero hs β z he_r (g_step α) (hK_cont α)).2.1
  · unfold localFiniteStepSDOp
    let term_α := fun α (U : Link4D (cube4 M) → G) ↦
      K_pre α x (linkMul (e_at α x) (g_step α) U) *
        (Real.exp (linkMulDeltaAction s β (e_at α x) (g_step α) U) - 1) +
      (K_pre α x (linkMul (e_at α x) (g_step α) U) - K_pre α x U)
    have ht_cont : ∀ α, Continuous (term_α α) := fun α ↦ by
      have hlm := (hK_cont α).comp (continuous_linkMul_config (e_at α x) (g_step α))
      have hda := continuous_linkMulDeltaAction_config hs β (e_at α x) (g_step α)
      exact (hlm.mul ((Real.continuous_exp.comp hda).sub continuous_const)).add
        (hlm.sub (hK_cont α))
    change ymExpect4D G s β (cube4 M) (fun U ↦ ∑ α, term_α α U) = 0
    rw [Peristrophe.ymExpect4D_sum hs β Finset.univ term_α (fun α _ ↦ ht_cont α)]
    exact Finset.sum_eq_zero fun α _ ↦
      (ymExpect4D_linkMul_schwingerDyson G hs β (e_at α x) (g_step α) (hK_cont α)).2.1

/-! ## Section 3 (`PTVS3`): Boundary-Duhamel Split of `annulusCondCentred` & `38 → 37` Reduction -/

/-- Pure exterior-collar response of `annulusCondCentred` comparing exterior `W` against the
    cold-vacuum exterior `1 : Link4D (cube4 M) → G` (cancelling all `W`-independent interior bulk
    fluctuations). -/
def annulusCollarDiff
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M R : ℕ) [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) : ℝ :=
  (1 / (R : ℝ)) * ∑ j : Fin R,
    (ballCondExpect G s β M (R + j.1) z (ψ z) W -
      ballCondExpect G s β M (R + j.1) z (ψ z) 1)

/-- **`PTVS3a` (`annulusCondCentred_eq_collarDiff_add_coldVacuum` — zero open hypotheses):**
    1. Exact decomposition `annulusCondCentred ... W = annulusCollarDiff ... W +
       annulusCondCentred ... 1` with `annulusCollarDiff ... 1 = 0`;
    2. Thin outer-annulus locality (via `NestedBallMartingaleMGFAndShellVariance4D`): whenever
       `ψ z` is local in `ballLinkPred M R z`, `annulusCollarDiff ... W` depends ONLY on links in
       the exterior shell `{e | ¬ ballLinkPred M R z e ∧ torusInfDist M z e.1 ≤ 2 * R + 1}`;
    3. Whenever `0 ≤ Y_col`, `|annulusCollarDiff ... W| ≤ c_col * r_pow * Y_col ^ L_w`, and the
       deterministic scalar shift satisfies `|annulusCondCentred ... 1| ≤ c_vac * r_pow`, setting
       `Y_tot = Y_col + 1` yields
       `|annulusCondCentred ... W| ≤ (c_col + c_vac) * r_pow * Y_tot ^ L_w`. -/
theorem annulusCondCentred_eq_collarDiff_add_coldVacuum
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M R : ℕ} [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (z : Site4D (cube4 M)) :
    (∀ W : Link4D (cube4 M) → G,
      annulusCondCentred G s β M R ψ z W =
        annulusCollarDiff G s β M R ψ z W + annulusCondCentred G s β M R ψ z 1) ∧
    annulusCollarDiff G s β M R ψ z 1 = 0 ∧
    ((∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ballLinkPred M R z e → U₁ e = U₂ e) → ψ z U₁ = ψ z U₂) →
      ∀ W₁ W₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M),
          ¬ ballLinkPred M R z e → torusInfDist M z e.1 ≤ 2 * R + 1 → W₁ e = W₂ e) →
        annulusCollarDiff G s β M R ψ z W₁ = annulusCollarDiff G s β M R ψ z W₂) ∧
    (∀ (W : Link4D (cube4 M) → G) {c_col c_vac r_pow Y_col : ℝ} (L_w : ℕ),
      0 ≤ c_col → 0 ≤ c_vac → 0 ≤ r_pow → 0 ≤ Y_col →
      |annulusCollarDiff G s β M R ψ z W| ≤ c_col * r_pow * Y_col ^ L_w →
      |annulusCondCentred G s β M R ψ z 1| ≤ c_vac * r_pow →
      |annulusCondCentred G s β M R ψ z W| ≤
        (c_col + c_vac) * r_pow * (Y_col + 1) ^ L_w) := by
  have hsplit : ∀ W : Link4D (cube4 M) → G,
      annulusCondCentred G s β M R ψ z W =
        annulusCollarDiff G s β M R ψ z W + annulusCondCentred G s β M R ψ z 1 := by
    intro W
    unfold annulusCondCentred annulusCollarDiff
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hzero : annulusCollarDiff G s β M R ψ z 1 = 0 := by
    unfold annulusCollarDiff
    simp only [sub_self, Finset.sum_const_zero, mul_zero]
  refine ⟨hsplit, hzero, fun hψ_loc W₁ W₂ hW ↦ ?_,
    fun W {c_col c_vac r_pow Y_col} L_w hc_col hc_vac hr_pow hY hbd_col hbd_vac ↦ ?_⟩
  · unfold annulusCollarDiff
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hloc_j : ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ballLinkPred M (R + j.1) z e → U₁ e = U₂ e) →
        ψ z U₁ = ψ z U₂ := by
      intro U₁ U₂ hU
      refine hψ_loc U₁ U₂ fun e he ↦ hU e ?_
      change torusInfDist M z e.1 ≤ R at he
      change torusInfDist M z e.1 ≤ R + j.1
      omega
    have hbeq := ballCondExpect_congr_thinCollar G s β z hloc_j (W₁ := W₁) (W₂ := W₂)
      fun e hnot_rj hdist ↦ hW e
        (fun he_R ↦ hnot_rj (by
          change torusInfDist M z e.1 ≤ R at he_R
          change torusInfDist M z e.1 ≤ R + j.1
          omega))
        (by have hj := j.2; omega)
    rw [hbeq]
  · rw [hsplit W]
    have hY_pow : Y_col ^ L_w ≤ (Y_col + 1) ^ L_w :=
      pow_le_pow_left₀ hY (by linarith) L_w
    have h1_pow : (1 : ℝ) ≤ (Y_col + 1) ^ L_w :=
      one_le_pow₀ (by linarith)
    have ht1 : |annulusCollarDiff G s β M R ψ z W| ≤
        c_col * r_pow * (Y_col + 1) ^ L_w :=
      hbd_col.trans (mul_le_mul_of_nonneg_left hY_pow (mul_nonneg hc_col hr_pow))
    have ht2 : |annulusCondCentred G s β M R ψ z 1| ≤
        c_vac * r_pow * (Y_col + 1) ^ L_w := by
      calc |annulusCondCentred G s β M R ψ z 1|
          ≤ c_vac * r_pow * 1 := by linarith
        _ ≤ c_vac * r_pow * (Y_col + 1) ^ L_w :=
            mul_le_mul_of_nonneg_left h1_pow (mul_nonneg hc_vac hr_pow)
    calc |annulusCollarDiff G s β M R ψ z W + annulusCondCentred G s β M R ψ z 1|
        ≤ |annulusCollarDiff G s β M R ψ z W| + |annulusCondCentred G s β M R ψ z 1| :=
          abs_add_le _ _
      _ ≤ c_col * r_pow * (Y_col + 1) ^ L_w + c_vac * r_pow * (Y_col + 1) ^ L_w :=
          add_le_add ht1 ht2
      _ = (c_col + c_vac) * r_pow * (Y_col + 1) ^ L_w := by ring

/-- **`PTVS3b-1` (`ballCondExpect_sub_coldVacuum_le_sum_collarCov` — zero open hypotheses):**
    Generalizes `UCDC2b` from `SiteNear4D 1 z`-local observables to **arbitrary** continuous
    `ballLinkPred M r z`-local observables `Φ` (covering all `FullChannelIdx4D` once `r` exceeds the
    channel locality radius):
    1. Exact boundary-plaquette Duhamel covariance formula
       `ballCondExpect G s β M r z Φ W - ballCondExpect G s β M r z Φ 1 =
         ∫ t in (0 : ℝ)..1, ∑ p ∈ collarBoundaryPlaqs M r z,
           duhamelSinglePlaqCollarCov G s β M r z Φ 1 W p t`;
    2. Pointwise covariance bounds `|duhamelSinglePlaqCollarCov ... p t| ≤ B_cov p` on `t ∈ [0, 1]`
       imply `|ballCondExpect ... W - ballCondExpect ... 1| ≤
         ∑ p ∈ collarBoundaryPlaqs M r z, B_cov p`,
       and `≤ (768 * (r + 2) ^ 3 : ℝ) * B_max` under a uniform per-plaquette bound `B_max`. -/
theorem ballCondExpect_sub_coldVacuum_le_sum_collarCov
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M r : ℕ) [NeZero M]
    (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_loc : ∀ U V : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M r z e → U e = V e) → Φ U = Φ V)
    (W : Link4D (cube4 M) → G) :
    (ballCondExpect G s β M r z Φ W - ballCondExpect G s β M r z Φ 1 =
      ∫ t in (0 : ℝ)..1, ∑ p ∈ collarBoundaryPlaqs M r z,
        duhamelSinglePlaqCollarCov G s β M r z Φ 1 W p t) ∧
    (∀ (B_cov : Plaquette4D (cube4 M) → ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ collarBoundaryPlaqs M r z,
        |duhamelSinglePlaqCollarCov G s β M r z Φ 1 W p t| ≤ B_cov p) →
      |ballCondExpect G s β M r z Φ W - ballCondExpect G s β M r z Φ 1| ≤
        ∑ p ∈ collarBoundaryPlaqs M r z, B_cov p) ∧
    (∀ {B_max : ℝ}, 0 ≤ B_max →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ collarBoundaryPlaqs M r z,
        |duhamelSinglePlaqCollarCov G s β M r z Φ 1 W p t| ≤ B_max) →
      |ballCondExpect G s β M r z Φ W - ballCondExpect G s β M r z Φ 1| ≤
        ((768 * (r + 2) ^ 3 : ℕ) : ℝ) * B_max) := by
  let μ := ballLinkHaar G M r z
  have : IsProbabilityMeasure μ := by dsimp [μ]; unfold ballLinkHaar; infer_instance
  have hΦ_indep : ∀ (u_in : Subtype (ballLinkPred M r z) → G) (W' : Link4D (cube4 M) → G),
      Φ (patchBallLinks M r z u_in W') = Φ (patchBallLinks M r z u_in 1) := by
    intro u_in W'
    refine hΦ_loc _ _ fun e he ↦ ?_
    unfold patchBallLinks
    simp only [he, ↓reduceDIte]
  let A_base : (Subtype (ballLinkPred M r z) → G) → ℝ := fun u_in ↦
    intBulkWilsonAction G s β M r z u_in + collarBoundaryWilsonAction G s β M r z 1 u_in
  let ΔS : (Subtype (ballLinkPred M r z) → G) → ℝ := fun u_in ↦
    collarBoundaryWilsonAction G s β M r z W u_in -
      collarBoundaryWilsonAction G s β M r z 1 u_in
  let Ψ : (Subtype (ballLinkPred M r z) → G) → ℝ := fun u_in ↦ Φ (patchBallLinks M r z u_in 1)
  have hc_int : Continuous (intBulkWilsonAction G s β M r z) := by
    unfold intBulkWilsonAction
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs.comp ((continuous_plaquetteHolonomy4D G p).comp
        (continuous_patchBallLinks_in_ptvs M r z 1)))
  have hc_col : ∀ W', Continuous (collarBoundaryWilsonAction G s β M r z W') := fun W' ↦ by
    unfold collarBoundaryWilsonAction
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs.comp ((continuous_plaquetteHolonomy4D G p).comp
        (continuous_patchBallLinks_in_ptvs M r z W')))
  have hc_A : Continuous A_base := hc_int.add (hc_col 1)
  have hc_Δ : Continuous ΔS := (hc_col W).sub (hc_col 1)
  have hc_Ψ : Continuous Ψ := hΦ_cont.comp (continuous_patchBallLinks_in_ptvs M r z 1)
  obtain ⟨B_A, hBA⟩ := isCompact_univ.exists_bound_of_continuousOn hc_A.continuousOn
  obtain ⟨B_Δ, hBΔ⟩ := isCompact_univ.exists_bound_of_continuousOn hc_Δ.continuousOn
  obtain ⟨B_Ψ, hBΨ⟩ := isCompact_univ.exists_bound_of_continuousOn hc_Ψ.continuousOn
  have hduh := hasDerivAt_duhamelGibbsExpect_eq_cov μ
    hc_A.aestronglyMeasurable hc_Δ.aestronglyMeasurable hc_Ψ.aestronglyMeasurable
    (fun u ↦ by simpa [Real.norm_eq_abs] using hBA u (Set.mem_univ u))
    (fun u ↦ by simpa [Real.norm_eq_abs] using hBΔ u (Set.mem_univ u))
    (fun u ↦ by simpa [Real.norm_eq_abs] using hBΨ u (Set.mem_univ u))
  have hend_eq : ∀ b : Bool,
      duhamelCollarExpect G s β M r z Φ 1 W (if b then 1 else 0) =
        ballCondExpect G s β M r z Φ (if b then W else 1) := by
    intro b
    set W_b := if b then W else 1
    set E_ext := extWilsonBoltzmann G s β M r z W_b
    have hE_pos : 0 < E_ext := by dsimp [E_ext]; exact Real.exp_pos _
    have hexp_eq : ∀ u_in : Subtype (ballLinkPred M r z) → G,
        wilsonBoltzmann4D s β (patchBallLinks M r z u_in W_b) =
          Real.exp (A_base u_in + (if b then (1 : ℝ) else 0) * ΔS u_in) * E_ext := by
      intro u_in
      rw [(wilsonBoltzmann4D_patchBallLinks_split G s β M r z u_in W_b).2.2.2]
      dsimp only [E_ext]
      congr 1
      cases b <;> { dsimp [A_base, ΔS, W_b]; congr 1; ring }
    unfold duhamelCollarExpect duhamelGibbsExpect duhamelGibbsPartition
      ballCondExpect ballCondPartition
    have hnum : (∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r z u_in W_b) *
          Φ (patchBallLinks M r z u_in W_b) ∂μ) =
        (∫ u_in, Real.exp (A_base u_in + (if b then (1 : ℝ) else 0) * ΔS u_in) * Ψ u_in ∂μ) *
          E_ext := by
      have h1 : (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r z u_in W_b) *
            Φ (patchBallLinks M r z u_in W_b)) =
          fun u_in ↦ (Real.exp (A_base u_in + (if b then (1 : ℝ) else 0) * ΔS u_in) * Ψ u_in) *
            E_ext := by
        funext u_in
        rw [hexp_eq u_in, hΦ_indep u_in W_b]
        dsimp [Ψ]; ring
      rw [h1, integral_mul_const]
    have hden : (∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r z u_in W_b) ∂μ) =
        (∫ u_in, Real.exp (A_base u_in + (if b then (1 : ℝ) else 0) * ΔS u_in) ∂μ) * E_ext := by
      simp_rw [hexp_eq]
      exact integral_mul_const _ _
    dsimp only [μ, A_base, ΔS, Ψ] at hnum hden
    rw [hnum, hden, mul_div_mul_right _ _ hE_pos.ne']
  have he0 := hend_eq false
  simp only [Bool.false_eq_true, ↓reduceIte] at he0
  have he1 := hend_eq true
  simp only [↓reduceIte] at he1
  have hftc_eq : ballCondExpect G s β M r z Φ W - ballCondExpect G s β M r z Φ 1 =
      ∫ t in (0 : ℝ)..1, ∑ p ∈ collarBoundaryPlaqs M r z,
        duhamelSinglePlaqCollarCov G s β M r z Φ 1 W p t := by
    rw [← he0, ← he1]
    change duhamelGibbsExpect μ A_base ΔS Ψ 1 - duhamelGibbsExpect μ A_base ΔS Ψ 0 = _
    rw [hduh.2.2.2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    let δp (p : Plaquette4D (cube4 M)) (u_in : Subtype (ballLinkPred M r z) → G) : ℝ :=
      β * (s (plaquetteHolonomy4D (patchBallLinks M r z u_in W) p) -
        s (plaquetteHolonomy4D (patchBallLinks M r z u_in 1) p))
    have hΔ_sum : ∀ u_in, ΔS u_in = ∑ p ∈ collarBoundaryPlaqs M r z, δp p u_in := by
      intro u_in
      dsimp [ΔS, collarBoundaryWilsonAction, δp]
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hc_δp : ∀ p, Continuous (δp p) := fun p ↦
      continuous_const.mul
        ((hs.comp ((continuous_plaquetteHolonomy4D G p).comp
            (continuous_patchBallLinks_in_ptvs M r z W))).sub
          (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
            (continuous_patchBallLinks_in_ptvs M r z 1))))
    have hc_w : Continuous (fun u_in ↦ Real.exp (A_base u_in + t * ΔS u_in)) :=
      Real.continuous_exp.comp (hc_A.add (continuous_const.mul hc_Δ))
    have hmΔ_sum : duhamelGibbsExpect μ A_base ΔS ΔS t =
        ∑ p ∈ collarBoundaryPlaqs M r z, duhamelGibbsExpect μ A_base ΔS (δp p) t := by
      unfold duhamelGibbsExpect
      have hpt : ∀ u_in, Real.exp (A_base u_in + t * ΔS u_in) * ΔS u_in =
          ∑ p ∈ collarBoundaryPlaqs M r z,
            Real.exp (A_base u_in + t * ΔS u_in) * δp p u_in := fun u_in ↦ by
        rw [hΔ_sum u_in, Finset.mul_sum]
      have hi_p : ∀ p ∈ collarBoundaryPlaqs M r z,
          Integrable (fun u_in ↦ Real.exp (A_base u_in + t * ΔS u_in) * δp p u_in) μ :=
        fun p _ ↦ (hc_w.mul (hc_δp p)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_congr_ae (Eventually.of_forall hpt),
        MeasureTheory.integral_finsetSum (collarBoundaryPlaqs M r z)
          (f := fun p u_in ↦ Real.exp (A_base u_in + t * ΔS u_in) * δp p u_in) hi_p,
        Finset.sum_div]
    set cΨ := duhamelGibbsExpect μ A_base ΔS Ψ t
    set cΔ := duhamelGibbsExpect μ A_base ΔS ΔS t
    let cδ : Plaquette4D (cube4 M) → ℝ := fun p ↦ duhamelGibbsExpect μ A_base ΔS (δp p) t
    have hpt2 : ∀ u_in,
        Real.exp (A_base u_in + t * ΔS u_in) * ((Ψ u_in - cΨ) * (ΔS u_in - cΔ)) =
        ∑ p ∈ collarBoundaryPlaqs M r z,
          Real.exp (A_base u_in + t * ΔS u_in) * ((Ψ u_in - cΨ) * (δp p u_in - cδ p)) :=
      fun u_in ↦ by
        have hcΔ_eq : cΔ = ∑ p ∈ collarBoundaryPlaqs M r z, cδ p := hmΔ_sum
        rw [hcΔ_eq]
        conv_lhs =>
          rhs
          rhs
          rw [hΔ_sum u_in, ← Finset.sum_sub_distrib]
        rw [Finset.mul_sum, Finset.mul_sum]
    have hint_p : ∀ p ∈ collarBoundaryPlaqs M r z,
        Integrable (fun u_in ↦ Real.exp (A_base u_in + t * ΔS u_in) *
          ((Ψ u_in - cΨ) * (δp p u_in - cδ p))) μ := fun p _ ↦
      (hc_w.mul ((hc_Ψ.sub continuous_const).mul
        ((hc_δp p).sub continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    change duhamelGibbsExpect μ A_base ΔS (fun u_in ↦ (Ψ u_in - cΨ) * (ΔS u_in - cΔ)) t =
      ∑ p ∈ collarBoundaryPlaqs M r z,
        duhamelGibbsExpect μ A_base ΔS (fun u_in ↦ (Ψ u_in - cΨ) * (δp p u_in - cδ p)) t
    unfold duhamelGibbsExpect
    rw [integral_congr_ae (Eventually.of_forall hpt2),
      MeasureTheory.integral_finsetSum (collarBoundaryPlaqs M r z)
        (f := fun p u_in ↦ Real.exp (A_base u_in + t * ΔS u_in) *
          ((Ψ u_in - cΨ) * (δp p u_in - cδ p))) hint_p,
      Finset.sum_div]
  have hsum_bd : ∀ (B_cov : Plaquette4D (cube4 M) → ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ collarBoundaryPlaqs M r z,
        |duhamelSinglePlaqCollarCov G s β M r z Φ 1 W p t| ≤ B_cov p) →
      |ballCondExpect G s β M r z Φ W - ballCondExpect G s β M r z Φ 1| ≤
        ∑ p ∈ collarBoundaryPlaqs M r z, B_cov p := by
    intro B_cov hB
    rw [hftc_eq]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ∑ p ∈ collarBoundaryPlaqs M r z, B_cov p)
      (f := fun t ↦ ∑ p ∈ collarBoundaryPlaqs M r z,
        duhamelSinglePlaqCollarCov G s β M r z Φ 1 W p t)
      (a := 0) (b := 1) fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun p hp ↦ hB t ⟨ht.1.le, ht.2⟩ p hp)
    simpa [Real.norm_eq_abs] using h1
  refine ⟨hftc_eq, hsum_bd, fun {B_max} hB_nn hB ↦ ?_⟩
  have h1 := hsum_bd (fun _ ↦ B_max) hB
  have hcard : ((collarBoundaryPlaqs M r z).card : ℝ) ≤ ((768 * (r + 2) ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast (collarBoundaryPlaqs_shell_and_card_cubic_le M r z).2
  calc |ballCondExpect G s β M r z Φ W - ballCondExpect G s β M r z Φ 1|
      ≤ ∑ _p ∈ collarBoundaryPlaqs M r z, B_max := h1
    _ = ((collarBoundaryPlaqs M r z).card : ℝ) * B_max := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((768 * (r + 2) ^ 3 : ℕ) : ℝ) * B_max :=
        mul_le_mul_of_nonneg_right hcard hB_nn

/-- **`PTVS3b-2` (`idcRawField_local_at_switchLevel` — zero open hypotheses):**
    Sharp `m`-independent locality of `idcRawField`: at **every** channel `α : FullChannelIdx4D`
    and **every** level `m : ℕ`, `idcRawField ... α m z` depends ONLY on links within the
    `m`-independent radius `idcSwitchLevel base α` (hence within `ballLinkPred ... r z` whenever
    `idcSwitchLevel base α ≤ r`). -/
theorem idcRawField_local_at_switchLevel
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) (ℓ_conf : ℝ)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))) :
    (∀ U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (idcSwitchLevel base α) z e.1 → U₁ e = U₂ e) →
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m z U₁ =
        idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m z U₂) ∧
    (∀ {r : ℕ}, idcSwitchLevel base α ≤ r →
      ∀ U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
        (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
          ballLinkPred (twoLoopTorusSide M₁ K m) r z e → U₁ e = U₂ e) →
        idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m z U₁ =
          idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m z U₂) := by
  have hnear_loc : ∀ U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (idcSwitchLevel base α) z e.1 → U₁ e = U₂ e) →
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m z U₁ =
        idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m z U₂ := by
    intro U₁ U₂ hU
    unfold idcRawField
    by_cases hsw : idcSwitchLevel base α ≤ m
    · simp only [hsw, ↓reduceIte]
      congr 1
      have hlaws := latticeChannelObs4D_laws L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
          (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j)))
        (fun _ ↦ 1)
        (fun k x g U ↦ by
          dsimp only [rescaledCubeField, aff]
          rw [plaqCubeCellField_gauge_inv L.carrier])
        (fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq))
        (fun k x U V hUV ↦ by
          dsimp only [rescaledCubeField, aff]
          rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV])
        (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
        (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
          (twoLoopBetaSchedule G L β_cross δβ) base) α m
      exact hlaws.2.2.1 z U₁ U₂ hU
    · simp only [hsw, ↓reduceIte]
  refine ⟨hnear_loc, fun {r} hr U₁ U₂ hU ↦ hnear_loc U₁ U₂ fun e he ↦ hU e ?_⟩
  exact (siteNear4D_imp_torusInfDist_le he).trans hr

/-- Clamped, Riemann-symmetrized, loop-centered renormalization tower (`rfl` fixpoint of
    `mcMixCenteredRenormTower4D`) used in `Layer3BIdentityCoverPolyTowerReducedHyp` with zero
    `let` or `have` in `Prop` signatures. -/
def polyClampedCenteredTower4D
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) (ℓ_conf : ℝ)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (d_poly : FullChannelIdx4D → ℕ) (base : CurvatureRenormTower4D) :
    CurvatureRenormTower4D :=
  riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
    (twoLoopBetaSchedule G L β_cross δβ)
    (polyClampedRenormTower4D (L.carrier.wilsonPlaq 1) L.repDim d_F ℓ_conf M₁ d_poly base)

/-- Centered shift-scaled lattice channel field on `F_sc` avoiding `let` in `Prop` signatures. -/
def idcCentredScaledObs4D
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base_rl : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (α : FullChannelIdx4D) (m : ℕ) :
    Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
  centredShiftScale F_sc.wilsonPlaq ((1 : ℝ) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α))
    (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m)

/-- GNS channel state of `sys : MCTensorSO4System` avoiding `let` in `Prop` signatures. -/
def mcSysChannelState
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s) :=
  mcGNSChannelState
    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)

/-- GNS vacuum vector of `sys : MCTensorSO4System` avoiding `let` in `Prop` signatures. -/
def mcSysVacuum
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s) :=
  mcGNSVacuum
    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)

/-- GNS multi-channel state of `sys : MCTensorSO4System` avoiding `let` in `Prop` signatures. -/
def mcSysState
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s) :=
  mcGNSState
    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)

/-- Identity-channel OPE term avoiding `let` in `Prop` signatures. -/
def opeIdentityTerm4D
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (a b : CurvatureChannelTag4D) : Spacetime4 → ℂ :=
  if a = .scalar0pp ∧ b = .scalar0pp then
    fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
  else offScalarIdentityC a b

/-- **`PTVS3c-1` (`Layer3BIdentityCoverPolyTowerReducedHyp` — `37` conjuncts, zero `let`/`have`):**
    Upgrades `Layer3BIdentityCoverMinimalCoreHyp` (`BCOW4a`, `38` conjuncts) by:
    1. **Retiring `IsPolyRenormTower4D` unconditionally (`38 → 37` conjuncts)** via
       `polyClampedRenormTower4D` (`PTVS1d`, zero hidden structure fields, full anomalous-dimension
       generality);
    2. **Splitting `#13` single-origin Weibull MGF** into pure exterior-collar fluctuation
       `annulusCollarDiff` (`W` vs `1`) plus the deterministic `W`-independent cold-vacuum shift
       `|annulusCondCentred ... 0 1|` (`PTVS3a`);
    3. Preserving all `29` Wall-3B.2 conjuncts (`#14–#39, #41–#43`) with zero `let`/`letI`/`have`/
       `haveI` anywhere in the `Prop` signature. -/
def Layer3BIdentityCoverPolyTowerReducedHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) : Prop :=
  ∃ (base_renorm : CurvatureRenormTower4D) (d_poly : FullChannelIdx4D → ℕ) (z_tr : ℝ)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ)
    (p_uv : FullChannelIdx4D → ℕ)
    (c_col c_vac : FullChannelIdx4D → ℝ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (secScalar : SectorIdx) (idxScalar : Fin (secDim secScalar))
    (secPseudo : SectorIdx) (idxPseudo : Fin (secDim secPseudo))
    (secStress : SectorIdx) (equivStress : (Fin 4 × Fin 4) ≃ Fin (secDim secStress))
    (secCurv : SectorIdx)
    (equivCurv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Fin (secDim secCurv))
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (M_cso4 : ∀ s : SectorIdx,
      ComplexSO4 →* Matrix (Fin (secDim s)) (Fin (secDim s)) ℂ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (q_norm : ℕ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ),
    z_tr ≠ 0 ∧
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) ∧
    0 < γ_lf ∧ 0 < r_UV ∧
    (∀ α : FullChannelIdx4D,
      ∃ (C_lf_1 : ℝ)
        (G_loc : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
        (Y_col : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ m R, MeasurableSet (G_loc m R)) ∧
        (∀ m R, Continuous (Y_col m R)) ∧
        (∀ (m R : ℕ) (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
          (U₁ ∈ G_loc m R ↔ U₂ ∈ G_loc m R) ∧ Y_col m R U₁ = Y_col m R U₂) ∧
        ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV →
          ∀ᶠ m : ℕ in atTop,
            (∀ U ∈ G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)),
              0 ≤ Y_col m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) U) ∧
            (∀ U ∈ G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)),
              |annulusCollarDiff G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                    (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly
                      base_renorm) p_uv α m) 0 U| ≤
                max 0 (c_col α) *
                  (((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))⁻¹) ^ (p_uv α) *
                  (Y_col m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) U) ^ (L_weib α)) ∧
            |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly
                    base_renorm) p_uv α m) 0 1| ≤
              max 0 (c_vac α) *
                (((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))⁻¹) ^ (p_uv α) ∧
            (∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
              ballCondExpect G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
                ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator
                  (fun U ↦ Real.exp (Y_col m
                    (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) U))) W ≤
                max 1 M_mgf) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
                fun _ ↦ (1 : ℝ)) ≤
              C_lf_1 * Real.exp
                (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) ∧
    (∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t) ∧
    (∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                p_uv (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              p_uv (αs i) m) F_s.1)
        atTop (𝓝 0)) ∧
    (∀ i : Fin (secDim secScalar), i = idxScalar) ∧
    basisChan ⟨secScalar, idxScalar⟩ = embedTag4D .scalar0pp ∧
    (∀ i : Fin (secDim secPseudo), i = idxPseudo) ∧
    basisChan ⟨secPseudo, idxPseudo⟩ = embedTag4D .pseudoscalar0mp ∧
    (∀ p : Fin 4 × Fin 4, basisChan ⟨secStress, equivStress p⟩ = embedTag4D (.stress2pp p.1 p.2)) ∧
    (∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨secCurv, equivCurv p⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
    (∀ u : Σ s : SectorIdx, Fin (secDim s), toBasis (basisChan u) = Finsupp.single u 1) ∧
    (∀ (α : FullChannelIdx4D) (u : Σ s : SectorIdx, Fin (secDim s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α) ∧
    (∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              (basisChan u) m x U) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)), D_so4 s 1 i j = if i = j then 1 else 0) ∧
    (∀ (s : SectorIdx) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j = ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j)) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 secScalar R idxScalar idxScalar = 1) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 secPseudo R idxPseudo idxPseudo = 1) ∧
    (∀ (s : SectorIdx) (α : ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (mcRot01SO4 (-α)) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (mcRot01SO4 α) l i) ∧
    (∀ (s : SectorIdx) (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (so4BlockSO3 M) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (so4BlockSO3 M) l i) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Differentiable ℂ (fun z : ℂ ↦ M_cso4 s (complexSO4Rot01 (Complex.I * z)) j i)) ∧
    (∀ g : ComplexSO4, M_cso4 secScalar g idxScalar idxScalar = 1) ∧
    (∀ g : ComplexSO4, M_cso4 secPseudo g idxPseudo idxPseudo = 1) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      M_cso4 secStress g (equivStress p) (equivStress q) = mcWickConjMat2 g p q) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      M_cso4 secCurv g (equivCurv p) (equivCurv q) = mcWickConjMat4 g p q) ∧
    (∀ (s : SectorIdx) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (j i : Fin (secDim s)),
      M_cso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, i⟩) *
          (D_so4 s R j i : ℂ)) ∧
    (∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              p_uv (basisChan (us i)) m)
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (basisChan ⟨(us i).1, js i⟩) m) F.1)
        atTop (𝓝 0)) ∧
    (∀ ν_dir : Fin 4,
      ∃ (r_sd k_terms : ℕ)
        (e_at : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          Link4D (cube4 (twoLoopTorusSide M₁ K m)))
        (g_step : ∀ _m : ℕ, Fin k_terms → G)
        (K_pre : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ (m : ℕ) (α : Fin k_terms) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) r_sd x (e_at m α x).1 ∧
          Continuous (K_pre m α x)) ∧
        ∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D) (i₀ : Fin (r_ord + 2))
          (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
          Tendsto (fun m : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
              (Function.update
                (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  (ξ₀ j) m) i₀
                (fun x U ↦ latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
                    (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly
                      base_renorm)
                    (twoLoopSpacing ℓ_conf M₁ m) m ν_dir x U -
                  localFiniteStepSDOp L.carrier.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m) (e_at m) (g_step m)
                    (K_pre m) x U)) G_s.1)
            atTop (𝓝 0)) ∧
    (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
      ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
        (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) 2
              ![idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D .pseudoscalar0mp) m,
                idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D .pseudoscalar0mp) m]
              (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                hf_0mp_bdd hf_0mp_pos).1).re) ∧
    (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
      ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
        (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) 2
              ![idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D (.stress2pp 0 1)) m,
                idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D (.stress2pp 0 1)) m]
              (reflPairOffDiag R_st hR_st t_st ht_st f_st
                hf_st_bdd hf_st_pos).1).re) ∧
    (∀ (μ : ℕ → ℕ), StrictMono μ →
     ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
     ∀ (sys : MCTensorSO4System S S_mix θ_sign)
      (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        S_mix n αs (offDiagO4N n thetaMat4D F_s) =
          ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
      (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪mcSysVacuum sys hTimeRefl,
          mcSysChannelState sys hTimeRefl (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          mcSysChannelState sys hTimeRefl (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • mcSysChannelState sys hTimeRefl (embedTag4D .scalar0pp) f +
              c₁ • mcSysChannelState sys hTimeRefl (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                c₂ μ ν_idx • mcSysChannelState sys hTimeRefl
                  (embedTag4D (.stress2pp μ ν_idx)) f) ∧
      (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪mcSysVacuum sys hTimeRefl,
            mcSysChannelState sys hTimeRefl (embedPoly4D w) f⟫_ℂ = 0 ∧
          mcSysChannelState sys hTimeRefl (embedPoly4D w) f ≠ 0) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f -
            ⟪mcSysVacuum sys hTimeRefl,
              mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f⟫_ℂ •
              mcSysVacuum sys hTimeRefl‖ ≤ 1) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪mcSysVacuum sys hTimeRefl,
            mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f‖) ∧
      (∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D,
            ⟪mcSysVacuum sys hTimeRefl,
              mcSysChannelState sys hTimeRefl (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦
            mcSysChannelState sys hTimeRefl (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦
            mcSysChannelState sys hTimeRefl (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦
            mcSysChannelState sys hTimeRefl (embedPoly4D (w i)) (f i))) ∧
      (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        Tendsto (fun R_idx : ℕ ↦
          ⟪mcSysState sys hTimeRefl r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
            mcSysState sys hTimeRefl (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
              (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ)
          atTop
          (𝓝 ⟪mcSysState sys hTimeRefl r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
            Complex.I • mcSysState sys hTimeRefl s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ))) ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
      0 < euclidNorm4 z → euclidNorm4 z ≤ r_UV →
      ‖wilsonC a b K_ord k z‖ ≤
        ampBound a b K_ord k *
          (euclidNorm4 z) ^
            ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
              (fullChanDim4D (embedTag4D a) : ℝ) -
              (fullChanDim4D (embedTag4D b) : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (x₀ : Spacetime4),
      ∃ C_rem C_match : ℝ,
        ∀ (z : Spacetime4) (ρ : ℝ),
          0 < euclidNorm4 z → euclidNorm4 z ≤ r_UV →
          0 < ρ → 4 * ρ ≤ euclidNorm4 z →
          ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
          ∃ (G_ball : ∀ m : ℕ, Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
            (C_lf_ball : ℝ) (ε_rem ε_match : ℕ → ℝ)
            (S_jet : Finset (Fin 4 → ℕ)),
            0 ≤ C_lf_ball ∧ Tendsto ε_rem atTop (𝓝 0) ∧ Tendsto ε_match atTop (𝓝 0) ∧
            (∀ m : ℕ, MeasurableSet (G_ball m)) ∧
            ∀ᶠ m_idx : ℕ in atTop,
              ymExpect4D G F_sc.wilsonPlaq (β_sc m_idx)
                  (cube4 (twoLoopTorusSide M₁ K m_idx))
                  ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
                C_lf_ball * Real.exp
                  (-(γ_lf *
                    (mcboPairBallRadius (euclidNorm4 z)
                      (twoLoopSpacing ℓ_conf M₁ m_idx) : ℝ))) ∧
              ∀ (u_L u_R : Spacetime4),
                euclidNormSq4 (u_L - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                euclidNormSq4 (u_R - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                ∀ W ∈ G_ball m_idx,
                  ∃ c_jet : (Fin 4 → ℕ) → ℂ,
                    ‖((ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
                          (twoLoopTorusSide M₁ K m_idx)
                          (mcboPairBallRadius (euclidNorm4 z)
                            (twoLoopSpacing ℓ_conf M₁ m_idx))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                          (fun U ↦
                            idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                                d_poly base_renorm) p_uv (embedTag4D a) m_idx
                              (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                                (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)) U *
                            idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                                d_poly base_renorm) p_uv (embedTag4D b) m_idx
                              (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                                (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)) U)
                          W : ℝ) : ℂ) -
                        ∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)‖ ≤
                      max 0 C_rem * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_rem m_idx| ∧
                    ‖(∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)) -
                        (opeIdentityTerm4D hC₀ S hlaws ho4 hreal offScalarIdentityC a b z +
                          ∑ k_idx : Fin K_ord,
                            wilsonC a b K_ord k_idx z *
                              ((ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
                                (twoLoopTorusSide M₁ K m_idx)
                                (mcboPairBallRadius (euclidNorm4 z)
                                  (twoLoopSpacing ℓ_conf M₁ m_idx))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                                  (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                                (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ
                                  β_sc K
                                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                                    d_poly base_renorm)
                                  p_uv (opeBasis a b K_ord k_idx) m_idx
                                  (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                                    (fun μ ↦
                                      ⌊(u_L - (1 / 2 : ℝ) • z) μ /
                                        twoLoopSpacing ℓ_conf M₁ m_idx⌋))) W : ℝ) : ℂ))‖ ≤
                      max 0 C_match * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_match m_idx|)

/-- **`PTVS3c-2` (`Layer3BIdentityCoverPolyTowerReducedAtLatticeLimitHyp`):**
    Lattice-limit counterpart of `Layer3BIdentityCoverPolyTowerReducedHyp` (`0` `let`/`have`). -/
def Layer3BIdentityCoverPolyTowerReducedAtLatticeLimitHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (ℓ_conf : ℝ) : Prop :=
  ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {M₁ : ℕ} [NeZero M₁] (β_cross : ℝ) (δβ_G β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (ν₀ : ℕ → ℕ),
    2 * oneLoopBetaSlope4D G L ≤ β_cross →
    (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
    Tendsto δβ_G atTop (𝓝 0) →
    Tendsto K atTop atTop →
    (∀ m : ℕ, m ≤ K m) →
    (∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + 0 =
        β_sc m) →
    (∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
    StrictMono ν₀ →
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ_G K (ν₀ k)) n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ_G K (ν₀ k)) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    Layer3BIdentityCoverPolyTowerReducedHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- **`PTVS3d` (`minimalCore_of_polyTowerReduced`):**
    Welds `PTVS1d` and `PTVS3a` to turn the 37-conjunct
    `Layer3BIdentityCoverPolyTowerReducedHyp` into the 38-conjunct
    `Layer3BIdentityCoverMinimalCoreHyp`. -/
theorem minimalCore_of_polyTowerReduced
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hpt : Layer3BIdentityCoverPolyTowerReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverMinimalCoreHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  obtain ⟨base_renorm, d_poly, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_col, c_vac, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_uv, hweib_split,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_univ, h0mp, hst, hSpec_witnesses, hWilsonC_power_log_bound,
    hball_split⟩ := hpt
  let base_clamp := polyClampedRenormTower4D (L.carrier.wilsonPlaq 1) L.repDim d_F ℓ_conf M₁
    d_poly base_renorm
  have hs1_pos : 0 < L.carrier.wilsonPlaq 1 := Aperanton.Peristrophe.wilsonPlaq_one_pos L.carrier
  have hclamp := polyClampedRenormTower4D_isPoly_unconditional hs1_pos.le hℓ L.repDim d_F M₁
    d_poly base_renorm
  refine ⟨base_clamp, z_tr, γ_lf, Real.exp 1 * max 1 M_mgf, r_UV, L_weib, p_uv,
    fun α ↦ max 0 (c_col α) + max 0 (c_vac α), θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hclamp.2 z_tr hZ_tr_lim, hγ_lf, hr_uv, hclamp.1, ?_,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_univ, h0mp, hst, hSpec_witnesses, hWilsonC_power_log_bound,
    hball_split⟩
  intro α
  obtain ⟨C_lf_1, G_loc, Y_col, hG_meas, hY_cont, hGY_loc, hev_α⟩ := hweib_split α
  refine ⟨C_lf_1, G_loc, fun m R U ↦ Y_col m R U + 1,
    hG_meas, fun m R ↦ (hY_cont m R).add continuous_const,
    fun m R U₁ U₂ hU ↦ ⟨(hGY_loc m R U₁ U₂ hU).1, by
      dsimp only
      rw [(hGY_loc m R U₁ U₂ hU).2]⟩,
    fun {δ} hδ1 hδ2 ↦ ?_⟩
  filter_upwards [hev_α hδ1 hδ2] with m hm
  rcases hm with ⟨hY_nn, hcol_bd, hvac_bd, hmgf_bd, htail_bd⟩
  set M_m := twoLoopTorusSide M₁ K m
  set R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
  refine ⟨fun U hU ↦ by linarith [hY_nn U hU], fun U hU ↦ ?_, fun W ↦ ?_, htail_bd⟩
  · have hmax_eq : max 0 (max 0 (c_col α) + max 0 (c_vac α)) =
        max 0 (c_col α) + max 0 (c_vac α) :=
      max_eq_right (add_nonneg (le_max_left 0 _) (le_max_left 0 _))
    rw [hmax_eq]
    exact (annulusCondCentred_eq_collarDiff_add_coldVacuum G F_sc.wilsonPlaq (β_sc m)
      (M := M_m) (R := R_m)
      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
        p_uv α m) 0).2.2.2 U (L_weib α)
      (le_max_left 0 (c_col α)) (le_max_left 0 (c_vac α))
      (by positivity) (hY_nn U hU) (hcol_bd U hU) hvac_bd
  · have hind_pt : ((G_loc m R_m).indicator fun U ↦ Real.exp (Y_col m R_m U + 1)) =
        fun U ↦ Real.exp 1 *
          (G_loc m R_m).indicator (fun U' ↦ Real.exp (Y_col m R_m U')) U := by
      funext U
      by_cases hU : U ∈ G_loc m R_m
      · simp only [Set.indicator_of_mem hU, Real.exp_add]
        ring
      · simp only [Set.indicator_of_notMem hU, mul_zero]
    have hbce_mul : ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
          (fun U ↦ Real.exp 1 *
            (G_loc m R_m).indicator (fun U' ↦ Real.exp (Y_col m R_m U')) U) W =
        Real.exp 1 * ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
          ((G_loc m R_m).indicator (fun U' ↦ Real.exp (Y_col m R_m U'))) W := by
      unfold ballCondExpect
      have h1 : (fun u_in ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
            (patchBallLinks M_m (2 * R_m + 1) 0 u_in W) *
          (Real.exp 1 * (G_loc m R_m).indicator (fun U' ↦ Real.exp (Y_col m R_m U'))
            (patchBallLinks M_m (2 * R_m + 1) 0 u_in W))) =
          fun u_in ↦ Real.exp 1 * (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)
            (patchBallLinks M_m (2 * R_m + 1) 0 u_in W) *
            (G_loc m R_m).indicator (fun U' ↦ Real.exp (Y_col m R_m U'))
              (patchBallLinks M_m (2 * R_m + 1) 0 u_in W)) :=
        funext fun _ ↦ by ring
      rw [h1, integral_const_mul, mul_div_assoc]
    have hexp_ge1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hm_ge1 : 1 ≤ Real.exp 1 * max 1 M_mgf := by
      nlinarith [le_max_left 1 M_mgf]
    rw [hind_pt, hbce_mul, max_eq_right hm_ge1]
    exact mul_le_mul_of_nonneg_left (hmgf_bd W) (Real.exp_pos 1).le

/-- **`PTVS3e` (`minimalCoreAtLatticeLimit_of_polyTowerReduced`):**
    Lattice-limit implication from `Layer3BIdentityCoverPolyTowerReducedAtLatticeLimitHyp` to
    `Layer3BIdentityCoverMinimalCoreAtLatticeLimitHyp`. -/
theorem minimalCoreAtLatticeLimit_of_polyTowerReduced
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hpt : Layer3BIdentityCoverPolyTowerReducedAtLatticeLimitHyp L F_sc ℓ_conf) :
    Layer3BIdentityCoverMinimalCoreAtLatticeLimitHyp L F_sc ℓ_conf := by
  intro d_F F_faith M₁ _ β_cross δβ_G β_sc K C₀ hC₀ S hlaws ho4 hreal ν₀
    h1 h2 h3 hK_top hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13
  exact minimalCore_of_polyTowerReduced F_sc L F_faith hℓ M₁ β_cross δβ_G β_sc K ν₀
    hC₀ S hlaws ho4 hreal
    (hpt (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 hK_top hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13)

/-- **`PTVS3f` (`spanningCutSet_clayComplete4D_of_simplyConnected_polyTowerReduced`):**
    Crown route upgrade from the 37-conjunct
    `Layer3BIdentityCoverPolyTowerReducedAtLatticeLimitHyp` directly to `GroundedYangMills4D`,
    `ClayCompleteYangMills4D`, and `ClayCompleteFaithfulYangMills4D`. -/
theorem spanningCutSet_clayComplete4D_of_simplyConnected_polyTowerReduced
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_pt : Layer3BIdentityCoverPolyTowerReducedAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_minimalCore L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (minimalCoreAtLatticeLimit_of_polyTowerReduced L F_sc hℓ hlayer3B_pt)

/-! ## Section 4 (`PTVS4`): Concrete `SU(2)` & `SU(3)` Verification (`SUNGroup 2`, `SU3Group`) -/

/-- **`PTVS4` (`su2_and_su3_polyPerturb_and_collarVacuum_concrete` — zero open hypotheses):**
    Concrete unconditional verification on both `SUNGroup 2` (`SU(2)`) and `SU3Group` (`SU(3)`):
    1. Full-channel `#11 hB_sub` (`siteZeroSupNorm ≤ Real.exp (c / a_m)` eventually for all `c > 0`)
       and `ymExpect4D = 0` hold unconditionally under `polyPerturbRenormTower4D` across every
       channel `α : FullChannelIdx4D`;
    2. At the cold-vacuum exterior `W = 1`, `annulusCollarDiff = 0` identically and
       `ballCondExpect ... 1` satisfies exact interior Haar single-link Schwinger–Dyson
       integration-by-parts (`= 0`). -/
theorem su2_and_su3_polyPerturb_and_collarVacuum_concrete
    {ℓ_conf c : ℝ} (hℓ : 0 < ℓ_conf) (hc : 0 < c)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (p_uv : FullChannelIdx4D → ℕ) (α : FullChannelIdx4D)
    {M r R : ℕ} [NeZero M] (g₂ : SUNGroup 2) (g₃ : SU3Group) :
    (∀ᶠ m : ℕ in atTop,
      siteZeroSupNorm
        (idcRawField (sunIsCompactConnectedSimpleLieGroup 2 (by decide))
          (sunFaithfulGaugeCarrier 2 (by decide)) ℓ_conf M₁ β_cross δβ K
          (polyPerturbRenormTower4D
            (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier
            (sunFaithfulGaugeCarrier 2 (by decide)).rep
            (twoLoopTorusSide M₁ K)
            (twoLoopBetaSchedule (SUNGroup 2)
              (sunIsCompactConnectedSimpleLieGroup 2 (by decide)) β_cross δβ)
            1 0 0 0 0 (fun _ _ _ _ ↦ 0) (fun _ _ _ _ _ _ _ _ ↦ 0)
            (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) p_uv α m) ≤
        Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) ∧
    (∀ᶠ m : ℕ in atTop,
      siteZeroSupNorm
        (idcRawField su3IsCompactConnectedSimpleLieGroup
          (sunFaithfulGaugeCarrier 3 (by decide)) ℓ_conf M₁ β_cross δβ K
          (polyPerturbRenormTower4D
            su3IsCompactConnectedSimpleLieGroup.carrier
            (sunFaithfulGaugeCarrier 3 (by decide)).rep
            (twoLoopTorusSide M₁ K)
            (twoLoopBetaSchedule SU3Group su3IsCompactConnectedSimpleLieGroup β_cross δβ)
            1 0 0 0 0 (fun _ _ _ _ ↦ 0) (fun _ _ _ _ _ _ _ _ ↦ 0)
            (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) p_uv α m) ≤
        Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) ∧
    annulusCollarDiff (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq
      β_cross M R (plaqCubeCellField
        (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq) 0 1 = 0 ∧
    annulusCollarDiff SU3Group su3GaugeCarrier.wilsonPlaq
      β_cross M R (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) 0 1 = 0 ∧
    ballCondExpect (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq β_cross M r 0
      (fun U ↦
        plaqCubeCellField
          (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq 0
          (linkMul (0, 0) g₂ U) *
          (Real.exp (linkMulDeltaAction
            (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq
            β_cross (0, 0) g₂ U) - 1) +
        (plaqCubeCellField
          (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq 0
          (linkMul (0, 0) g₂ U) -
          plaqCubeCellField
            (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq 0 U))
      1 = 0 ∧
    ballCondExpect SU3Group su3GaugeCarrier.wilsonPlaq β_cross M r 0
      (fun U ↦
        plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0 (linkMul (0, 0) g₃ U) *
          (Real.exp (linkMulDeltaAction su3GaugeCarrier.wilsonPlaq β_cross (0, 0) g₃ U) - 1) +
        (plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0 (linkMul (0, 0) g₃ U) -
          plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0 U))
      1 = 0 := by
  have hsu2 := polyPerturbRenormTower4D_laws_and_subExp
    (sunIsCompactConnectedSimpleLieGroup 2 (by decide))
    (sunFaithfulGaugeCarrier 2 (by decide)) hℓ M₁ β_cross δβ K p_uv
    1 0 0 0 0 (fun _ _ _ _ ↦ 0) (fun _ _ _ _ _ _ _ _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
  have hsu3 := polyPerturbRenormTower4D_laws_and_subExp
    su3IsCompactConnectedSimpleLieGroup
    (sunFaithfulGaugeCarrier 3 (by decide)) hℓ M₁ β_cross δβ K p_uv
    1 0 0 0 0 (fun _ _ _ _ ↦ 0) (fun _ _ _ _ _ _ _ _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
  have he0 : ∀ {M' r' : ℕ} [NeZero M'], ballLinkPred M' r' 0 (0, 0) := by
    intro M' r' _
    change torusInfDist M' 0 0 ≤ r'
    rw [torusInfDist_self M' 0]
    exact Nat.zero_le r'
  exact ⟨hsu2.2.2.1 α hc,
    hsu3.2.2.1 α hc,
    (annulusCondCentred_eq_collarDiff_add_coldVacuum (SUNGroup 2) _ β_cross _ 0).2.1,
    (annulusCondCentred_eq_collarDiff_add_coldVacuum SU3Group _ β_cross _ 0).2.1,
    (ballCondExpect_linkVar_schwingerDyson_eq_zero
      (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.continuous_wilsonPlaq
      β_cross 0 he0 g₂
      (continuous_plaqCubeCellField
        (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.continuous_wilsonPlaq 0)).2.1,
    (ballCondExpect_linkVar_schwingerDyson_eq_zero
      su3GaugeCarrier.continuous_wilsonPlaq β_cross 0 he0 g₃
      (continuous_plaqCubeCellField su3GaugeCarrier.continuous_wilsonPlaq 0)).2.1⟩

end

end Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
