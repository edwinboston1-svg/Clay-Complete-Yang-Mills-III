/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FreeBaseTowerReductionAtTheClassLawWithGrowingCurvatureMultipliers4D

/-!
# The tower with the four kinds of curvature rows, and its laws at the class with growth

Namespace `Aperanton.TowerWithFourKindsOfCurvatureRows4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The renormalisation towers `CurvatureRenormTower4D`, the class laws of root 846
(`HasPolyBoundedRenormMultipliers4D`, `IsReflWiredRenormPackage4D`, the limit of the trace
mixing), the package with growth `IsReflWiredRenormPackageWithGrowth4D` of root 2548, the
tuned tower `tunedHypercubicReflWiredTower4D` of root 846 and the two-loop schedule
`twoLoopBetaSchedule` with its spacing `twoLoopSpacing`.

## What it proves

* `withCurvatureRows T Z hZ M`: the tower `T` with its curvature rows replaced by the
  multipliers `Z` and the mixing weights `M`; every other field is kept.
  `polyBounded_withCurvatureRows`, `growthPackage_withCurvatureRows`: a tower with the laws of
  root 846 keeps the polynomial bound and gets the package with growth at `g` when its new
  rows have a polynomial bound, are at most `B * g m` at the bare scale, and mix only tags of
  one sign under the reflection of the axis `0`.
  `latticeChannelObs4D_freeBase_withCurvatureRows`: away from the curvature tags, the channel
  observables of the centred tower do not read the curvature rows.
* The weights of the four kinds on the 256 raw components of a curvature channel:
  `kindScalarW` (the trace part), `kindPseudoW` (the totally antisymmetric part), `kindStressW`
  (the traceless contraction, through `ricciContrW`). Each keeps the sign of a tag under the
  reflection of the axis `0` (`kindScalarW_sign`, `kindPseudoW_sign`, `kindStressW_sign`) and
  is bounded (`abs_kindScalarW_le`, `abs_kindPseudoW_le`, `abs_kindStressW_le`).
* `fourKindZ`, `fourKindMix`, `fourKindGrowth`, `withFourKindRows`: the rows
  `a⁻⁴ (ζs P_s + ζp P_p + ζT P_T + ζW P_W)` with four free factors, `ζW > 0`: the multiplier is
  `a⁻⁴ ζW` and the mixing weights are
  `a⁻⁴ ((ζs - ζW) kindScalarW + (ζp - ζW) kindPseudoW + (ζT - ζW) kindStressW)`; the growth is
  `1 + |ζs| + |ζp| + |ζT| + ζW`. `fourKindMix_parity`, `fourKindRows_le`.
* `classLaws_withFourKindRows`: for every tower with the laws of root 846 and the exponent `4`
  on the curvature tags, the tower with the four-kind rows has the polynomial bound, the
  package with growth at `fourKindGrowth`, the same limit of the trace mixing, and
  `1 ≤ fourKindGrowth`, when `fourKindGrowth ^ k * a → 0` for every `k`.
  `tunedTower_withFourKindRows_classLaws`: the same for the tuned tower of root 846 on the
  two-loop spacing.
* `twoLoopSpacing_eq_div_two_pow`, `tendsto_pow_mul_twoLoopSpacing_of_le_level_pow`,
  `twoLoopBetaSchedule_le_level_linear`, `tendsto_pow_mul_twoLoopSpacing_of_le_schedule_pow`: a
  growth bounded by a power of the level, or by a power of `1 + β_m` along a two-loop schedule
  with a bounded remainder, has `g ^ k * a → 0` for every `k`.

## Why

At the class law of root 846 every curvature row of a tower is of the order `a⁻⁴` (root
1220), where the stress part and the fourth part of a curvature channel vanish in every limit
(argued at the desk; `proofplan_1219/hb/tower_1224/CLAUSES.md`, section 14). The tower here
carries one free factor on each of the four kinds, and it lies in the class with growth of
root 2548 for the factors `1`, `1`, `β_m` and a power of `β_m`.

## The constants at the values their hypotheses force

The weights are at most `1`, `1` and `2` in absolute value; the rows are at most
`1025 * fourKindGrowth` at the bare scale (`256` components, each at most `4 * fourKindGrowth`,
and the multiplier). Along a two-loop schedule with `δβ ≤ B_δ` the coupling is at most
`(2 β_cross + 2 c₁ log 2 + |B_δ|) (m + 1)` and the spacing is the spacing of the level `0`
over `2 ^ m`.

## The controls

With `ζs = ζp = ζT = ζW` the mixing weights vanish and the rows are `a⁻⁴ ζW` times the raw
components. The sign statements fail for a weight that ties a time index to a space index.
The rate fails for a growth like `2 ^ m`: the hypothesis of
`tendsto_pow_mul_twoLoopSpacing_of_le_level_pow` is a power of the level.

## The field it works towards

The tower statement at the class with growth (the argument `hfb` of the end theorems, retyped):
its three law conjuncts and the two conditions on the growth, for an explicit tower. The
thirteen dynamical conjuncts for this tower are not in this module. It concludes no clause of
the tower statement.
-/

set_option autoImplicit false

namespace Aperanton.TowerWithFourKindsOfCurvatureRows4D

open Filter Set Topology MeasureTheory Matrix Finset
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
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D

noncomputable section

/-! ## Section 1: a tower with its curvature rows replaced -/

/-- The tower `T` with its curvature rows replaced by the multipliers `Z` and the mixing
weights `M`; every other field is kept. -/
def withCurvatureRows (T : CurvatureRenormTower4D)
    (Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ)
    (hZ : ∀ (i j k l : Fin 4) (m : ℕ), 0 < Z i j k l m)
    (M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    CurvatureRenormTower4D :=
  { T with
    Z_curvQuad := Z
    hZ_curvQuad_pos := hZ
    curvQuadMix := M }

/-- **The polynomial bound of the multipliers after a change of the curvature rows.** -/
theorem polyBounded_withCurvatureRows
    {s1 : ℝ} {d_rep d_aux : ℕ} {a_lat : ℕ → ℝ} {T : CurvatureRenormTower4D}
    (hp : HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat T)
    (Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ)
    (hZ : ∀ (i j k l : Fin 4) (m : ℕ), 0 < Z i j k l m)
    (M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hrows : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |Z i j k l m| +
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
          |M i j k l m a b c d'|) ≤ C * (a_lat m)⁻¹ ^ q) :
    HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat (withCurvatureRows T Z hZ M) :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hrows, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩

/-- **The package with growth after a change of the curvature rows.** A tower with the
package of root 758 gets the package with growth at `g` when its new curvature rows are at
most `B * g m` at the bare scale and mix only tags of one sign under the reflection of the
axis `0`. -/
theorem growthPackage_withCurvatureRows
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} {C : CompactNonAbelianGaugeCarrier G d} {R_aux : ContUnitaryRep G d_F}
    {M₁ : ℕ} {K : ℕ → ℕ} {a_lat g : ℕ → ℝ}
    {T : CurvatureRenormTower4D} {p_uv : FullChannelIdx4D → ℕ}
    {Higher : Type} {higherRank : Higher → ℕ}
    {higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)}
    (hw : IsReflWiredRenormPackage4D C R_aux M₁ K a_lat T p_uv higherEmbed)
    (Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ)
    (hZ : ∀ (i j k l : Fin 4) (m : ℕ), 0 < Z i j k l m)
    (M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hgrow : ∃ B : ℝ, 0 ≤ B ∧ ∀ (a b c d' : Fin 4) (m : ℕ),
      a_lat m ^ p_uv (embedTag4D (.curvQuad 0 1 2 3)) *
        (|Z a b c d' m| +
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
            |M a b c d' m i j k l|) ≤ B * g m)
    (hpar : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      tagThetaSign4D (.curvQuad a b c d') ≠ tagThetaSign4D (.curvQuad i j k l) →
        M i j k l m a b c d' = 0) :
    IsReflWiredRenormPackageWithGrowth4D C R_aux M₁ K a_lat g
      (withCurvatureRows T Z hZ M) p_uv higherEmbed :=
  { hp_curv_eq := hw.hp_curv_eq
    hcurv_growth := hgrow
    hmix_parity := hpar
    hfig8_mix := hw.hfig8_mix
    hp_fig8 := hw.hp_fig8
    hfig8_bare_lo := hw.hfig8_bare_lo
    hem_mix := hw.hem_mix
    hp_em := hw.hp_em
    hem_bare_lo := hw.hem_bare_lo
    hinr_shift_refl := by
      obtain ⟨v, hv⟩ := hw.hinr_shift_refl
      refine ⟨v, fun s ↦ (hv s).mono fun m hm x U ↦ ?_⟩
      have e : ∀ (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          icnrInrCombo C R_aux (withCurvatureRows T Z hZ M) s m y W =
            icnrInrCombo C R_aux T s m y W := by
        intro y W
        rcases s with w | (p | p) <;> rfl
      rw [e (cellRefl0 x) (reflLinkConfig0 U), e]
      exact hm x U }

/-- **Away from the curvature tags the channel observables of the centred tower do not read
the curvature rows.** For every channel that is not a curvature tag, the observable of
`riemLoopCenteredRenormTower4D` at the tower with replaced curvature rows is the observable at
the tower itself. -/
theorem latticeChannelObs4D_freeBase_withCurvatureRows
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (β_lat : ℕ → ℝ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (T : CurvatureRenormTower4D)
    (Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ)
    (hZ : ∀ (i j k l : Fin 4) (m : ℕ), 0 < Z i j k l m)
    (M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (α : FullChannelIdx4D) (hα : ∀ i j k l : Fin 4, α ≠ Sum.inl (.curvQuad i j k l))
    (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G) :
    latticeChannelObs4D C R_aux N_lat φ_0pp
        (riemLoopCenteredRenormTower4D C R_aux N_lat β_lat (withCurvatureRows T Z hZ M))
        α m x U =
      latticeChannelObs4D C R_aux N_lat φ_0pp
        (riemLoopCenteredRenormTower4D C R_aux N_lat β_lat T) α m x U := by
  rcases α with t | w | p | p
  · cases t with
    | scalar0pp => rfl
    | pseudoscalar0mp => rfl
    | stress2pp μ ν => rfl
    | curvQuad i j k l => exact absurd rfl (hα i j k l)
  · rfl
  · rfl
  · rfl

/-! ## Section 2: the weights of the four kinds -/

/-- The indicator of a decidable proposition, as a real number. -/
def eqInd (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

theorem eqInd_nonneg (P : Prop) [Decidable P] : 0 ≤ eqInd P := by
  unfold eqInd
  split_ifs <;> norm_num

theorem eqInd_le_one (P : Prop) [Decidable P] : eqInd P ≤ 1 := by
  unfold eqInd
  split_ifs <;> norm_num

/-- Under the proposition of an indicator, two factors may be exchanged. -/
theorem eqInd_mul_congr {P : Prop} [Decidable P] {u v : ℝ} (h : P → u = v) :
    eqInd P * u = eqInd P * v := by
  by_cases hP : P
  · rw [h hP]
  · unfold eqInd
    simp only [hP, ↓reduceIte, zero_mul]

/-- The sign of a direction under the reflection of the axis `0`. -/
def axisSign (e : Fin 4) : ℝ := if e = 0 then -1 else 1

theorem tagThetaSign4D_curvQuad_eq (i j k l : Fin 4) :
    tagThetaSign4D (.curvQuad i j k l) =
      axisSign i * axisSign j * axisSign k * axisSign l := rfl

private lemma sgn_13 {i k : Fin 4} (h : i = k) (j l : Fin 4) :
    axisSign i * axisSign j * axisSign k * axisSign l = axisSign j * axisSign l := by
  subst h
  unfold axisSign
  split_ifs <;> norm_num

private lemma sgn_14 {i l : Fin 4} (h : i = l) (j k : Fin 4) :
    axisSign i * axisSign j * axisSign k * axisSign l = axisSign j * axisSign k := by
  subst h
  unfold axisSign
  split_ifs <;> norm_num

private lemma sgn_23 {j k : Fin 4} (h : j = k) (i l : Fin 4) :
    axisSign i * axisSign j * axisSign k * axisSign l = axisSign i * axisSign l := by
  subst h
  unfold axisSign
  split_ifs <;> norm_num

private lemma sgn_24 {j l : Fin 4} (h : j = l) (i k : Fin 4) :
    axisSign i * axisSign j * axisSign k * axisSign l = axisSign i * axisSign k := by
  subst h
  unfold axisSign
  split_ifs <;> norm_num

/-- The weights of the totally antisymmetric part of a curvature channel: the mean of the
three cyclic arrangements of the last three indices. -/
def kindPseudoW (i j k l a b c d' : Fin 4) : ℝ :=
  (1 / 3 : ℝ) * (eqInd (a = i ∧ b = j ∧ c = k ∧ d' = l) +
    eqInd (a = i ∧ b = k ∧ c = l ∧ d' = j) + eqInd (a = i ∧ b = l ∧ c = j ∧ d' = k))

/-- The weights of the trace part of a curvature channel: the double contraction over the
first with the third and the second with the fourth index, over twelve. -/
def kindScalarW (i j k l a b c d' : Fin 4) : ℝ :=
  (1 / 12 : ℝ) * (eqInd (i = k ∧ j = l ∧ a = c ∧ b = d') -
    eqInd (i = l ∧ j = k ∧ a = c ∧ b = d'))

/-- The weights of the traceless contraction over the first and the third index, at `(j, l)`. -/
def ricciContrW (j l a b c d' : Fin 4) : ℝ :=
  eqInd (a = c ∧ b = j ∧ d' = l) - (1 / 4 : ℝ) * eqInd (j = l ∧ a = c ∧ b = d')

/-- The weights of the stress part of a curvature channel: the traceless contraction put
back on the four index pairs. -/
def kindStressW (i j k l a b c d' : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (eqInd (i = k) * ricciContrW j l a b c d' -
    eqInd (i = l) * ricciContrW j k a b c d' - eqInd (j = k) * ricciContrW i l a b c d' +
    eqInd (j = l) * ricciContrW i k a b c d')

theorem kindPseudoW_sign (i j k l a b c d' : Fin 4) :
    kindPseudoW i j k l a b c d' * (axisSign a * axisSign b * axisSign c * axisSign d') =
      kindPseudoW i j k l a b c d' * (axisSign i * axisSign j * axisSign k * axisSign l) := by
  have h1 : eqInd (a = i ∧ b = j ∧ c = k ∧ d' = l) *
        (axisSign a * axisSign b * axisSign c * axisSign d') =
      eqInd (a = i ∧ b = j ∧ c = k ∧ d' = l) *
        (axisSign i * axisSign j * axisSign k * axisSign l) :=
    eqInd_mul_congr (by rintro ⟨rfl, rfl, rfl, rfl⟩; ring)
  have h2 : eqInd (a = i ∧ b = k ∧ c = l ∧ d' = j) *
        (axisSign a * axisSign b * axisSign c * axisSign d') =
      eqInd (a = i ∧ b = k ∧ c = l ∧ d' = j) *
        (axisSign i * axisSign j * axisSign k * axisSign l) :=
    eqInd_mul_congr (by rintro ⟨rfl, rfl, rfl, rfl⟩; ring)
  have h3 : eqInd (a = i ∧ b = l ∧ c = j ∧ d' = k) *
        (axisSign a * axisSign b * axisSign c * axisSign d') =
      eqInd (a = i ∧ b = l ∧ c = j ∧ d' = k) *
        (axisSign i * axisSign j * axisSign k * axisSign l) :=
    eqInd_mul_congr (by rintro ⟨rfl, rfl, rfl, rfl⟩; ring)
  unfold kindPseudoW
  linear_combination (1 / 3 : ℝ) * h1 + (1 / 3 : ℝ) * h2 + (1 / 3 : ℝ) * h3

theorem kindScalarW_sign (i j k l a b c d' : Fin 4) :
    kindScalarW i j k l a b c d' * (axisSign a * axisSign b * axisSign c * axisSign d') =
      kindScalarW i j k l a b c d' * (axisSign i * axisSign j * axisSign k * axisSign l) := by
  have h1 : eqInd (i = k ∧ j = l ∧ a = c ∧ b = d') *
        (axisSign a * axisSign b * axisSign c * axisSign d') =
      eqInd (i = k ∧ j = l ∧ a = c ∧ b = d') *
        (axisSign i * axisSign j * axisSign k * axisSign l) :=
    eqInd_mul_congr (by
      rintro ⟨rfl, rfl, rfl, rfl⟩
      unfold axisSign
      split_ifs <;> norm_num)
  have h2 : eqInd (i = l ∧ j = k ∧ a = c ∧ b = d') *
        (axisSign a * axisSign b * axisSign c * axisSign d') =
      eqInd (i = l ∧ j = k ∧ a = c ∧ b = d') *
        (axisSign i * axisSign j * axisSign k * axisSign l) :=
    eqInd_mul_congr (by
      rintro ⟨rfl, rfl, rfl, rfl⟩
      unfold axisSign
      split_ifs <;> norm_num)
  unfold kindScalarW
  linear_combination (1 / 12 : ℝ) * h1 - (1 / 12 : ℝ) * h2

theorem ricciContrW_sign (j l a b c d' : Fin 4) :
    ricciContrW j l a b c d' * (axisSign a * axisSign b * axisSign c * axisSign d') =
      ricciContrW j l a b c d' * (axisSign j * axisSign l) := by
  have h1 : eqInd (a = c ∧ b = j ∧ d' = l) *
        (axisSign a * axisSign b * axisSign c * axisSign d') =
      eqInd (a = c ∧ b = j ∧ d' = l) * (axisSign j * axisSign l) :=
    eqInd_mul_congr (by
      rintro ⟨rfl, rfl, rfl⟩
      unfold axisSign
      split_ifs <;> norm_num)
  have h2 : eqInd (j = l ∧ a = c ∧ b = d') *
        (axisSign a * axisSign b * axisSign c * axisSign d') =
      eqInd (j = l ∧ a = c ∧ b = d') * (axisSign j * axisSign l) :=
    eqInd_mul_congr (by
      rintro ⟨rfl, rfl, rfl⟩
      unfold axisSign
      split_ifs <;> norm_num)
  unfold ricciContrW
  linear_combination h1 - (1 / 4 : ℝ) * h2

theorem kindStressW_sign (i j k l a b c d' : Fin 4) :
    kindStressW i j k l a b c d' * (axisSign a * axisSign b * axisSign c * axisSign d') =
      kindStressW i j k l a b c d' * (axisSign i * axisSign j * axisSign k * axisSign l) := by
  have t1 : eqInd (i = k) * (ricciContrW j l a b c d' *
        (axisSign a * axisSign b * axisSign c * axisSign d')) =
      eqInd (i = k) * (ricciContrW j l a b c d' *
        (axisSign i * axisSign j * axisSign k * axisSign l)) :=
    eqInd_mul_congr fun h ↦ by rw [ricciContrW_sign j l a b c d', sgn_13 h j l]
  have t2 : eqInd (i = l) * (ricciContrW j k a b c d' *
        (axisSign a * axisSign b * axisSign c * axisSign d')) =
      eqInd (i = l) * (ricciContrW j k a b c d' *
        (axisSign i * axisSign j * axisSign k * axisSign l)) :=
    eqInd_mul_congr fun h ↦ by rw [ricciContrW_sign j k a b c d', sgn_14 h j k]
  have t3 : eqInd (j = k) * (ricciContrW i l a b c d' *
        (axisSign a * axisSign b * axisSign c * axisSign d')) =
      eqInd (j = k) * (ricciContrW i l a b c d' *
        (axisSign i * axisSign j * axisSign k * axisSign l)) :=
    eqInd_mul_congr fun h ↦ by rw [ricciContrW_sign i l a b c d', sgn_23 h i l]
  have t4 : eqInd (j = l) * (ricciContrW i k a b c d' *
        (axisSign a * axisSign b * axisSign c * axisSign d')) =
      eqInd (j = l) * (ricciContrW i k a b c d' *
        (axisSign i * axisSign j * axisSign k * axisSign l)) :=
    eqInd_mul_congr fun h ↦ by rw [ricciContrW_sign i k a b c d', sgn_24 h i k]
  unfold kindStressW
  linear_combination (1 / 2 : ℝ) * t1 - (1 / 2 : ℝ) * t2 - (1 / 2 : ℝ) * t3 +
    (1 / 2 : ℝ) * t4

theorem abs_kindPseudoW_le (i j k l a b c d' : Fin 4) :
    |kindPseudoW i j k l a b c d'| ≤ 1 := by
  have h1 := eqInd_nonneg (a = i ∧ b = j ∧ c = k ∧ d' = l)
  have h1' := eqInd_le_one (a = i ∧ b = j ∧ c = k ∧ d' = l)
  have h2 := eqInd_nonneg (a = i ∧ b = k ∧ c = l ∧ d' = j)
  have h2' := eqInd_le_one (a = i ∧ b = k ∧ c = l ∧ d' = j)
  have h3 := eqInd_nonneg (a = i ∧ b = l ∧ c = j ∧ d' = k)
  have h3' := eqInd_le_one (a = i ∧ b = l ∧ c = j ∧ d' = k)
  unfold kindPseudoW
  rw [abs_le]
  constructor <;> linarith

theorem abs_kindScalarW_le (i j k l a b c d' : Fin 4) :
    |kindScalarW i j k l a b c d'| ≤ 1 := by
  have h1 := eqInd_nonneg (i = k ∧ j = l ∧ a = c ∧ b = d')
  have h1' := eqInd_le_one (i = k ∧ j = l ∧ a = c ∧ b = d')
  have h2 := eqInd_nonneg (i = l ∧ j = k ∧ a = c ∧ b = d')
  have h2' := eqInd_le_one (i = l ∧ j = k ∧ a = c ∧ b = d')
  unfold kindScalarW
  rw [abs_le]
  constructor <;> linarith

theorem abs_ricciContrW_le (j l a b c d' : Fin 4) : |ricciContrW j l a b c d'| ≤ 1 := by
  have h1 := eqInd_nonneg (a = c ∧ b = j ∧ d' = l)
  have h1' := eqInd_le_one (a = c ∧ b = j ∧ d' = l)
  have h2 := eqInd_nonneg (j = l ∧ a = c ∧ b = d')
  have h2' := eqInd_le_one (j = l ∧ a = c ∧ b = d')
  unfold ricciContrW
  rw [abs_le]
  constructor <;> linarith

private lemma abs_eqInd_mul_le {P : Prop} [Decidable P] {x : ℝ} (hx : |x| ≤ 1) :
    |eqInd P * x| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (eqInd_nonneg P)]
  calc eqInd P * |x| ≤ 1 * 1 := mul_le_mul (eqInd_le_one P) hx (abs_nonneg x) zero_le_one
    _ = 1 := one_mul 1

theorem abs_kindStressW_le (i j k l a b c d' : Fin 4) :
    |kindStressW i j k l a b c d'| ≤ 2 := by
  have h1 := abs_le.mp (abs_eqInd_mul_le (P := i = k) (abs_ricciContrW_le j l a b c d'))
  have h2 := abs_le.mp (abs_eqInd_mul_le (P := i = l) (abs_ricciContrW_le j k a b c d'))
  have h3 := abs_le.mp (abs_eqInd_mul_le (P := j = k) (abs_ricciContrW_le i l a b c d'))
  have h4 := abs_le.mp (abs_eqInd_mul_le (P := j = l) (abs_ricciContrW_le i k a b c d'))
  unfold kindStressW
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-! ## Section 3: the four-kind rows -/

/-- The multiplier of the four-kind rows: `a⁻⁴ ζW` on every curvature tag. -/
def fourKindZ (a_lat ζW : ℕ → ℝ) (_i _j _k _l : Fin 4) (m : ℕ) : ℝ :=
  (a_lat m)⁻¹ ^ 4 * ζW m

/-- The mixing weights of the four-kind rows. With the multiplier they give the row
`a⁻⁴ (ζs P_s + ζp P_p + ζT P_T + ζW P_W)` on the raw components. -/
def fourKindMix (a_lat ζs ζp ζT ζW : ℕ → ℝ)
    (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4) : ℝ :=
  (a_lat m)⁻¹ ^ 4 * ((ζs m - ζW m) * kindScalarW i j k l a b c d' +
    (ζp m - ζW m) * kindPseudoW i j k l a b c d' +
    (ζT m - ζW m) * kindStressW i j k l a b c d')

/-- The growth of the four-kind rows. -/
def fourKindGrowth (ζs ζp ζT ζW : ℕ → ℝ) (m : ℕ) : ℝ :=
  1 + |ζs m| + |ζp m| + |ζT m| + ζW m

theorem fourKindZ_pos {a_lat ζW : ℕ → ℝ} (ha : ∀ m : ℕ, 0 < a_lat m)
    (hW : ∀ m : ℕ, 0 < ζW m) (i j k l : Fin 4) (m : ℕ) :
    0 < fourKindZ a_lat ζW i j k l m :=
  mul_pos (pow_pos (inv_pos.mpr (ha m)) 4) (hW m)

theorem one_le_fourKindGrowth (ζs ζp ζT : ℕ → ℝ) {ζW : ℕ → ℝ} (hW : ∀ m : ℕ, 0 < ζW m)
    (m : ℕ) : 1 ≤ fourKindGrowth ζs ζp ζT ζW m := by
  unfold fourKindGrowth
  linarith [abs_nonneg (ζs m), abs_nonneg (ζp m), abs_nonneg (ζT m), hW m]

theorem zetaW_le_fourKindGrowth (ζs ζp ζT ζW : ℕ → ℝ) (m : ℕ) :
    ζW m ≤ fourKindGrowth ζs ζp ζT ζW m := by
  unfold fourKindGrowth
  linarith [abs_nonneg (ζs m), abs_nonneg (ζp m), abs_nonneg (ζT m)]

/-- **The four-kind rows mix only tags of one sign under the reflection of the axis `0`.** -/
theorem fourKindMix_parity (a_lat ζs ζp ζT ζW : ℕ → ℝ)
    (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4)
    (h : tagThetaSign4D (.curvQuad a b c d') ≠ tagThetaSign4D (.curvQuad i j k l)) :
    fourKindMix a_lat ζs ζp ζT ζW i j k l m a b c d' = 0 := by
  have hs := kindScalarW_sign i j k l a b c d'
  have hp := kindPseudoW_sign i j k l a b c d'
  have hT := kindStressW_sign i j k l a b c d'
  have h' : axisSign a * axisSign b * axisSign c * axisSign d' ≠
      axisSign i * axisSign j * axisSign k * axisSign l := h
  have hprod : fourKindMix a_lat ζs ζp ζT ζW i j k l m a b c d' *
      (axisSign a * axisSign b * axisSign c * axisSign d' -
        axisSign i * axisSign j * axisSign k * axisSign l) = 0 := by
    unfold fourKindMix
    linear_combination (a_lat m)⁻¹ ^ 4 * ((ζs m - ζW m) * hs + (ζp m - ζW m) * hp +
      (ζT m - ζW m) * hT)
  exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr h')

private lemma abs_mul_le_of_abs_le {x w c : ℝ} (hw : |w| ≤ c) : |x * w| ≤ |x| * c := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hw (abs_nonneg x)

private lemma abs_sub_le_abs_add (x : ℝ) {y : ℝ} (hy : 0 < y) : |x - y| ≤ |x| + y := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le x, le_abs_self x]

private lemma sum_fin4_le {f : Fin 4 → ℝ} {c : ℝ} (h : ∀ a : Fin 4, f a ≤ c) :
    (∑ a : Fin 4, f a) ≤ 4 * c := by
  rw [Fin.sum_univ_four]
  linarith [h 0, h 1, h 2, h 3]

private lemma sum4_fin4_le {f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {c : ℝ}
    (h : ∀ a b c' d' : Fin 4, f a b c' d' ≤ c) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, f a b c' d') ≤ 256 * c := by
  have h1 : ∀ a b c' : Fin 4, (∑ d' : Fin 4, f a b c' d') ≤ 4 * c := fun a b c' ↦
    sum_fin4_le (h a b c')
  have h2 : ∀ a b : Fin 4, (∑ c' : Fin 4, ∑ d' : Fin 4, f a b c' d') ≤ 4 * (4 * c) :=
    fun a b ↦ sum_fin4_le (h1 a b)
  have h3 : ∀ a : Fin 4, (∑ b : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, f a b c' d') ≤
      4 * (4 * (4 * c)) := fun a ↦ sum_fin4_le (h2 a)
  have h4 := sum_fin4_le h3
  linarith

theorem abs_fourKindMix_le {a_lat ζs ζp ζT ζW : ℕ → ℝ} (ha : ∀ m : ℕ, 0 < a_lat m)
    (hW : ∀ m : ℕ, 0 < ζW m) (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4) :
    |fourKindMix a_lat ζs ζp ζT ζW i j k l m a b c d'| ≤
      (a_lat m)⁻¹ ^ 4 * (4 * fourKindGrowth ζs ζp ζT ζW m) := by
  have ha4 : 0 < (a_lat m)⁻¹ ^ 4 := pow_pos (inv_pos.mpr (ha m)) 4
  have e1 := abs_le.mp (abs_mul_le_of_abs_le (x := ζs m - ζW m)
    (abs_kindScalarW_le i j k l a b c d'))
  have e2 := abs_le.mp (abs_mul_le_of_abs_le (x := ζp m - ζW m)
    (abs_kindPseudoW_le i j k l a b c d'))
  have e3 := abs_le.mp (abs_mul_le_of_abs_le (x := ζT m - ζW m)
    (abs_kindStressW_le i j k l a b c d'))
  have d1 := abs_sub_le_abs_add (ζs m) (hW m)
  have d2 := abs_sub_le_abs_add (ζp m) (hW m)
  have d3 := abs_sub_le_abs_add (ζT m) (hW m)
  have hW0 := hW m
  have n1 := abs_nonneg (ζs m)
  have n2 := abs_nonneg (ζp m)
  have n3 := abs_nonneg (ζT m)
  unfold fourKindMix
  rw [abs_mul, abs_of_pos ha4]
  refine mul_le_mul_of_nonneg_left ?_ ha4.le
  unfold fourKindGrowth
  rw [abs_le]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- **The size of the four-kind rows at the bare scale.** -/
theorem fourKindRows_le {a_lat ζs ζp ζT ζW : ℕ → ℝ} (ha : ∀ m : ℕ, 0 < a_lat m)
    (hW : ∀ m : ℕ, 0 < ζW m) (i j k l : Fin 4) (m : ℕ) :
    |fourKindZ a_lat ζW i j k l m| +
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
          |fourKindMix a_lat ζs ζp ζT ζW i j k l m a b c d'| ≤
      (a_lat m)⁻¹ ^ 4 * (1025 * fourKindGrowth ζs ζp ζT ζW m) := by
  have ha4 : 0 < (a_lat m)⁻¹ ^ 4 := pow_pos (inv_pos.mpr (ha m)) 4
  have hZ : |fourKindZ a_lat ζW i j k l m| = (a_lat m)⁻¹ ^ 4 * ζW m :=
    abs_of_pos (fourKindZ_pos ha hW i j k l m)
  have hM := sum4_fin4_le fun a b c d' ↦
    abs_fourKindMix_le (ζs := ζs) (ζp := ζp) (ζT := ζT) ha hW i j k l m a b c d'
  have hWG : (a_lat m)⁻¹ ^ 4 * ζW m ≤ (a_lat m)⁻¹ ^ 4 * fourKindGrowth ζs ζp ζT ζW m :=
    mul_le_mul_of_nonneg_left (zetaW_le_fourKindGrowth ζs ζp ζT ζW m) ha4.le
  rw [hZ]
  linarith

/-- The tower `T` with the four-kind curvature rows. -/
def withFourKindRows (T : CurvatureRenormTower4D) (a_lat ζs ζp ζT ζW : ℕ → ℝ)
    (ha : ∀ m : ℕ, 0 < a_lat m) (hW : ∀ m : ℕ, 0 < ζW m) : CurvatureRenormTower4D :=
  withCurvatureRows T (fourKindZ a_lat ζW)
    (fun i j k l m ↦ fourKindZ_pos ha hW i j k l m) (fourKindMix a_lat ζs ζp ζT ζW)

/-! ## Section 4: the laws of the tower with the four-kind rows -/

/-- **The laws of the tower with the four-kind rows at the class with growth.** For every
tower with the laws of root 846 and the exponent `4` on the curvature tags: when
`fourKindGrowth ^ k * a → 0` for every `k`, the tower with the four-kind rows has the
polynomial bound of its multipliers, the package with growth at `fourKindGrowth`, the same
limit of the trace mixing, and `1 ≤ fourKindGrowth`. -/
theorem classLaws_withFourKindRows
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} {C : CompactNonAbelianGaugeCarrier G d} {R_aux : ContUnitaryRep G d_F}
    {M₁ : ℕ} {K : ℕ → ℕ} {a_lat : ℕ → ℝ}
    {T : CurvatureRenormTower4D} {p_uv : FullChannelIdx4D → ℕ}
    {Higher : Type} {higherRank : Higher → ℕ}
    {higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)}
    {s1 : ℝ} {d_rep d_aux : ℕ} {z_tr₀ : ℝ}
    (hpoly : HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat T)
    (hw : IsReflWiredRenormPackage4D C R_aux M₁ K a_lat T p_uv higherEmbed)
    (htr : Tendsto T.Z_trace_mix atTop (𝓝 z_tr₀))
    (hp4 : p_uv (embedTag4D (.curvQuad 0 1 2 3)) = 4)
    (ζs ζp ζT ζW : ℕ → ℝ) (ha : ∀ m : ℕ, 0 < a_lat m) (hW : ∀ m : ℕ, 0 < ζW m)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * a_lat m) atTop (𝓝 0)) :
    HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat
      (withFourKindRows T a_lat ζs ζp ζT ζW ha hW) ∧
    IsReflWiredRenormPackageWithGrowth4D C R_aux M₁ K a_lat (fourKindGrowth ζs ζp ζT ζW)
      (withFourKindRows T a_lat ζs ζp ζT ζW ha hW) p_uv higherEmbed ∧
    Tendsto (withFourKindRows T a_lat ζs ζp ζT ζW ha hW).Z_trace_mix atTop (𝓝 z_tr₀) ∧
    (∀ m : ℕ, 1 ≤ fourKindGrowth ζs ζp ζT ζW m) := by
  obtain ⟨Cb, hCb⟩ := (hrate 1).bddAbove_range
  have hC' : ∀ m : ℕ, fourKindGrowth ζs ζp ζT ζW m * a_lat m ≤ Cb := fun m ↦ by
    have h : fourKindGrowth ζs ζp ζT ζW m ^ 1 * a_lat m ≤ Cb :=
      mem_upperBounds.mp hCb _ (Set.mem_range_self m)
    rwa [pow_one] at h
  have hGa : ∀ m : ℕ, fourKindGrowth ζs ζp ζT ζW m ≤ max Cb 0 * (a_lat m)⁻¹ := fun m ↦ by
    have hinv : 0 < (a_lat m)⁻¹ := inv_pos.mpr (ha m)
    calc fourKindGrowth ζs ζp ζT ζW m
        = fourKindGrowth ζs ζp ζT ζW m * a_lat m * (a_lat m)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (ha m).ne', mul_one]
      _ ≤ max Cb 0 * (a_lat m)⁻¹ :=
          mul_le_mul_of_nonneg_right ((hC' m).trans (le_max_left Cb 0)) hinv.le
  have hP : HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat
      (withFourKindRows T a_lat ζs ζp ζT ζW ha hW) := by
    unfold withFourKindRows
    refine polyBounded_withCurvatureRows hpoly _ _ _ fun i j k l ↦
      ⟨1025 * max Cb 0, 5, mul_nonneg (by norm_num) (le_max_right Cb 0), fun m ↦ ?_⟩
    have h1 := fourKindRows_le (ζs := ζs) (ζp := ζp) (ζT := ζT) ha hW i j k l m
    have ha4 : 0 < (a_lat m)⁻¹ ^ 4 := pow_pos (inv_pos.mpr (ha m)) 4
    calc _ ≤ (a_lat m)⁻¹ ^ 4 * (1025 * fourKindGrowth ζs ζp ζT ζW m) := h1
      _ ≤ (a_lat m)⁻¹ ^ 4 * (1025 * (max Cb 0 * (a_lat m)⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hGa m) (by norm_num)) ha4.le
      _ = 1025 * max Cb 0 * (a_lat m)⁻¹ ^ 5 := by ring
  have hGr : IsReflWiredRenormPackageWithGrowth4D C R_aux M₁ K a_lat
      (fourKindGrowth ζs ζp ζT ζW) (withFourKindRows T a_lat ζs ζp ζT ζW ha hW) p_uv
      higherEmbed := by
    unfold withFourKindRows
    refine growthPackage_withCurvatureRows hw _ _ _
      ⟨1025, by norm_num, fun a b c d' m ↦ ?_⟩
      (fun i j k l m a b c d' h ↦ fourKindMix_parity a_lat ζs ζp ζT ζW i j k l m a b c d' h)
    rw [hp4]
    have h1 := fourKindRows_le (ζs := ζs) (ζp := ζp) (ζT := ζT) ha hW a b c d' m
    have hA4 : 0 < a_lat m ^ 4 := pow_pos (ha m) 4
    have hone : a_lat m ^ 4 * (a_lat m)⁻¹ ^ 4 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (ha m).ne', one_pow]
    calc a_lat m ^ 4 * (|fourKindZ a_lat ζW a b c d' m| +
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
            |fourKindMix a_lat ζs ζp ζT ζW a b c d' m i j k l|)
        ≤ a_lat m ^ 4 * ((a_lat m)⁻¹ ^ 4 * (1025 * fourKindGrowth ζs ζp ζT ζW m)) :=
          mul_le_mul_of_nonneg_left h1 hA4.le
      _ = 1025 * fourKindGrowth ζs ζp ζT ζW m := by rw [← mul_assoc, hone, one_mul]
  exact ⟨hP, hGr, htr, fun m ↦ one_le_fourKindGrowth ζs ζp ζT hW m⟩

/-- **The laws of the tuned tower of root 846 with the four-kind rows**, on the spacing of
the two-loop schedule, at the exponent map `canonicalReflWiredPUV`. -/
theorem tunedTower_withFourKindRows_classLaws
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_G z_diag z_off z_tr ζs ζp ζT ζW : ℕ → ℝ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    (hW : ∀ m : ℕ, 0 < ζW m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hβ_poly : ∃ (C_β : ℝ) (q_β : ℕ), 0 ≤ C_β ∧ ∀ m : ℕ,
      |β_G m| ≤ C_β * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_β)
    (hzd_poly : ∃ (C_d : ℝ) (q_d : ℕ), 0 ≤ C_d ∧ ∀ m : ℕ,
      |z_diag m| ≤ C_d * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_d)
    (hzo_poly : ∃ (C_o : ℝ) (q_o : ℕ), 0 ≤ C_o ∧ ∀ m : ℕ,
      |z_off m| ≤ C_o * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_o)
    (hsub_poly : ∀ w : DisplacedPlaqMonomial4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((polySub w m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_s)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M₁ m)
      atTop (𝓝 0)) :
    let ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
    let T := withFourKindRows
      (tunedHypercubicReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
        β_G z_diag z_off z_tr polySub ha_pos hβ_pos hzd_pos hzo_pos)
      (twoLoopSpacing ℓ_conf M₁) ζs ζp ζT ζW ha_pos hW
    HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) T ∧
    IsReflWiredRenormPackageWithGrowth4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) (fourKindGrowth ζs ζp ζT ζW) T canonicalReflWiredPUV
      nonTagBijectiveEmbed ∧
    Tendsto T.Z_trace_mix atTop (𝓝 z_tr₀) ∧
    (∀ m : ℕ, 1 ≤ fourKindGrowth ζs ζp ζT ζW m) := by
  intro ha_pos T
  obtain ⟨hpolyT, hwiredT, htrT, -⟩ :=
    tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0 L F_faith hℓ M₁ K
      β_G z_diag z_off z_tr polySub hβ_pos hzd_pos hzo_pos hZ_tr hβ_poly hzd_poly hzo_poly
      hsub_poly
  exact classLaws_withFourKindRows hpolyT hwiredT htrT rfl ζs ζp ζT ζW ha_pos hW hrate

/-! ## Section 5: the rate of a growth along the two-loop schedule -/

/-- The dyadic spacing at the level `m` is the spacing at the level `0` over `2 ^ m`. -/
theorem twoLoopSpacing_eq_div_two_pow {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ}
    (hM₁ : 0 < M₁) (m : ℕ) :
    twoLoopSpacing ℓ_conf M₁ m = twoLoopSpacing ℓ_conf M₁ 0 / 2 ^ m := by
  induction m with
  | zero => rw [pow_zero, div_one]
  | succ n ih =>
    rw [(twoLoopSpacing_properties hℓ hM₁).2.2.1 n, ih, pow_succ, div_div]

/-- **A growth bounded by a power of the level.** If `0 ≤ g m ≤ C (m + 1) ^ q`, then
`g m ^ k * a_m → 0` for every `k`, with `a_m` the dyadic spacing. -/
theorem tendsto_pow_mul_twoLoopSpacing_of_le_level_pow
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} (hM₁ : 0 < M₁)
    {g : ℕ → ℝ} {C : ℝ} {q : ℕ} (hg0 : ∀ m : ℕ, 0 ≤ g m)
    (hg : ∀ m : ℕ, g m ≤ C * ((m : ℝ) + 1) ^ q) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ g m ^ k * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0) := by
  have ha := (twoLoopSpacing_properties hℓ hM₁).1
  have h0 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (q * k) / (2 : ℝ) ^ (m + 1))
      atTop (𝓝 0) :=
    (tendsto_pow_const_div_const_pow_of_one_lt (q * k) (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  have h1 := h0.const_mul (2 * C ^ k * twoLoopSpacing ℓ_conf M₁ 0)
  rw [mul_zero] at h1
  refine squeeze_zero (fun m ↦ mul_nonneg (pow_nonneg (hg0 m) k) (ha m).le) (fun m ↦ ?_) h1
  have e1 : g m ^ k ≤ (C * ((m : ℝ) + 1) ^ q) ^ k := pow_le_pow_left₀ (hg0 m) (hg m) k
  have e2 : 0 ≤ twoLoopSpacing ℓ_conf M₁ 0 / 2 ^ m :=
    div_nonneg (ha 0).le (pow_nonneg zero_le_two m)
  have e3 : twoLoopSpacing ℓ_conf M₁ 0 / 2 ^ m =
      2 * twoLoopSpacing ℓ_conf M₁ 0 / 2 ^ (m + 1) := by
    rw [pow_succ, mul_comm (2 : ℝ) (twoLoopSpacing ℓ_conf M₁ 0),
      mul_div_mul_right _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  calc g m ^ k * twoLoopSpacing ℓ_conf M₁ m
      = g m ^ k * (twoLoopSpacing ℓ_conf M₁ 0 / 2 ^ m) := by
        rw [twoLoopSpacing_eq_div_two_pow hℓ hM₁ m]
    _ ≤ (C * ((m : ℝ) + 1) ^ q) ^ k * (twoLoopSpacing ℓ_conf M₁ 0 / 2 ^ m) :=
        mul_le_mul_of_nonneg_right e1 e2
    _ = 2 * C ^ k * twoLoopSpacing ℓ_conf M₁ 0 *
          (((m + 1 : ℕ) : ℝ) ^ (q * k) / (2 : ℝ) ^ (m + 1)) := by
        rw [e3]
        push_cast
        ring

/-- **The coupling of a two-loop schedule is at most linear in the level**, when its
remainder is bounded above. -/
theorem twoLoopBetaSchedule_le_level_linear
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_cross B_δ : ℝ} {δβ : ℕ → ℝ}
    (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_hi : ∀ m : ℕ, δβ m ≤ B_δ) (m : ℕ) :
    twoLoopBetaSchedule G L β_cross δβ m ≤
      (2 * β_cross + 2 * (oneLoopBetaSlope4D G L * Real.log 2) + |B_δ|) *
        ((m : ℝ) + 1) := by
  have hc₁ : 0 < oneLoopBetaSlope4D G L := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg := (twoLoopBetaSchedule_pos_and_tendsto_atTop (G := G) (L := L) hβc hδ_lo).1 m
  have hlog : Real.log (β_cross / oneLoopBetaSlope4D G L + (m : ℝ) * Real.log 2) ≤
      β_cross / oneLoopBetaSlope4D G L + (m : ℝ) * Real.log 2 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hβ : 0 < β_cross := by linarith
  have hdiv : oneLoopBetaSlope4D G L * (β_cross / oneLoopBetaSlope4D G L) = β_cross :=
    mul_div_cancel₀ β_cross hc₁.ne'
  have hcl : 0 < oneLoopBetaSlope4D G L * Real.log 2 := mul_pos hc₁ hlog2
  have h1 : oneLoopBetaSlope4D G L * (51 / 121 : ℝ) *
        Real.log (β_cross / oneLoopBetaSlope4D G L + (m : ℝ) * Real.log 2) ≤
      oneLoopBetaSlope4D G L * (51 / 121 : ℝ) *
        (β_cross / oneLoopBetaSlope4D G L + (m : ℝ) * Real.log 2 - 1) :=
    mul_le_mul_of_nonneg_left hlog (mul_nonneg hc₁.le (by norm_num))
  have h2 : oneLoopBetaSlope4D G L * (51 / 121 : ℝ) *
        (β_cross / oneLoopBetaSlope4D G L + (m : ℝ) * Real.log 2 - 1) =
      (51 / 121 : ℝ) * (β_cross + (m : ℝ) * (oneLoopBetaSlope4D G L * Real.log 2) -
        oneLoopBetaSlope4D G L) := by
    linear_combination (51 / 121 : ℝ) * hdiv
  have hmb : 0 ≤ (m : ℝ) * β_cross := mul_nonneg hm hβ.le
  have hmc : 0 ≤ (m : ℝ) * (oneLoopBetaSlope4D G L * Real.log 2) := mul_nonneg hm hcl.le
  have hmB : 0 ≤ (m : ℝ) * |B_δ| := mul_nonneg hm (abs_nonneg B_δ)
  have hB := le_abs_self B_δ
  have hhi := hδ_hi m
  unfold twoLoopBetaSchedule
  dsimp only
  linarith

/-- **A growth bounded by a power of `1 + β_m` along a two-loop schedule** with a remainder
bounded above has `g m ^ k * a_m → 0` for every `k`. -/
theorem tendsto_pow_mul_twoLoopSpacing_of_le_schedule_pow
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf β_cross B_δ : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} (hM₁ : 0 < M₁) {δβ : ℕ → ℝ}
    (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_hi : ∀ m : ℕ, δβ m ≤ B_δ)
    {g : ℕ → ℝ} {C : ℝ} {n : ℕ} (hC : 0 ≤ C) (hg0 : ∀ m : ℕ, 0 ≤ g m)
    (hg : ∀ m : ℕ, g m ≤ C * (1 + twoLoopBetaSchedule G L β_cross δβ m) ^ n) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ g m ^ k * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0) := by
  have hβ_pos := (twoLoopBetaSchedule_pos_and_tendsto_atTop (G := G) (L := L) hβc hδ_lo).2.1
  refine tendsto_pow_mul_twoLoopSpacing_of_le_level_pow hℓ hM₁ hg0
    (C := C * (1 + (2 * β_cross + 2 * (oneLoopBetaSlope4D G L * Real.log 2) + |B_δ|)) ^ n)
    (q := n) (fun m ↦ ?_) k
  have hlin := twoLoopBetaSchedule_le_level_linear L hβc hδ_lo hδ_hi m
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 : 1 + twoLoopBetaSchedule G L β_cross δβ m ≤
      (1 + (2 * β_cross + 2 * (oneLoopBetaSlope4D G L * Real.log 2) + |B_δ|)) *
        ((m : ℝ) + 1) := by
    linarith
  have h0 : (0 : ℝ) ≤ 1 + twoLoopBetaSchedule G L β_cross δβ m := by
    linarith [hβ_pos m]
  have h2 := pow_le_pow_left₀ h0 h1 n
  calc g m ≤ C * (1 + twoLoopBetaSchedule G L β_cross δβ m) ^ n := hg m
    _ ≤ C * ((1 + (2 * β_cross + 2 * (oneLoopBetaSlope4D G L * Real.log 2) + |B_δ|)) *
          ((m : ℝ) + 1)) ^ n := mul_le_mul_of_nonneg_left h2 hC
    _ = C * (1 + (2 * β_cross + 2 * (oneLoopBetaSlope4D G L * Real.log 2) + |B_δ|)) ^ n *
          ((m : ℝ) + 1) ^ n := by
        rw [mul_pow, ← mul_assoc]

end

end Aperanton.TowerWithFourKindsOfCurvatureRows4D
