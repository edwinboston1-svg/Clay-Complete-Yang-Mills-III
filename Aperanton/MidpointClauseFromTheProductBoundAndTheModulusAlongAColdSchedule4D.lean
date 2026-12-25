/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EndTheoremsOfTheLibraryAtTheTowerStatementWithGrowthAtABaseExponent4D
import Aperanton.LimitsOfTheCorrelatorsHaveTwoMirrorsAndTheSymmetriesOfTheLattice4D
import Aperanton.ManyPointFunctionsWithTwoMirrorsAndTheLatticeSymmetriesAreInvariantUnderRotations4D

/-!
# The midpoint clause from the product bound and the modulus, along a cold schedule

Namespace `Aperanton.MidpointClauseFromTheProductBound4D`.

The midpoint clause of the second premise asks, at every number `k` of points, for kernels
invariant under `O(4)` near the correlators of the rungs. Here it follows from a bound and a common
modulus of the correlators on the shells, along a cold schedule of couplings: no statement on
rotations is a hypothesis.

* `ProductBound a S s K₀`: ON THE SHELLS, eventually in the rung, `|S m|` is at most `K₀ ^ k` times
  the product over the `k` points of `1 + ∑ |x_i - x_j| ^ (-s)`, `K₀` the same on every shell.
  `ProductBound.shellBound`: it is a bound on the shells. `ProductBound.limit`: it passes to the
  limits, at every configuration of pairwise distinct points.
* `rungCorr_one`: the one-point function of the rungs is zero.
* `mirrorFamily_of_limits`: along a cold schedule, limits at all numbers of points along one filter
  are a family with two mirrors (`MirrorFamily` of root 2563).
* `invariantLimits_of_productBound`: with `3 < s < 5` every limit of the correlators is invariant
  under `O(4)`, at every number of points.
* `testFreeOffDiagMidpoint_of_productBound`: THE MIDPOINT CLAUSE (`TestFreeOffDiagMidpointHyp`).
* `CoverProductBoundLayer2AHyp`, `coverAnnulusOrdersLayer2AHyp_of_productBound`: the second premise
  with the product bound and the modulus in the place of its midpoint clause gives the second
  premise. `complete_of_cold_schedule_and_productBound`: THE END THEOREM in that form, with the
  tower statement of root 2561 (`FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp`).

FROM WHICH HYPOTHESES: the cold schedule (`ColdSchedule`), `m ≤ K m`, and at every `k ≥ 2` the
product bound with one `s` between `3` and `5` and one `K₀`, and the common modulus on the shells.

THE CONSTANTS AT THE VALUES THE HYPOTHESES FORCE: a field of the dimension four has the power
`s = 4` in the product over the points: the two-point function rises as the eighth power, four for
each point. `s < 5` leaves room for logarithms, and `3 < s` is what the chain bound of root 2527
asks for a point smeared in two directions. A sum over the permutations of the points without a
fixed point of the products of `|x_i - x_σ(i)| ^ (-s)` is at most the product over `i` of the sums
over `j ≠ i`: the product bound holds for it with no factorial in the number of points.

THE ROW: root 2507 turns the clause into the invariance of the limits; root 2539 gives the two
mirrors and the symmetries of the limits; root 2563 proves the invariance of a family with two
mirrors (`MirrorFamily.rotation_invariant`). The end theorem composes root 2374 at the tower
statement of root 2561 (`complete_of_cold_schedule_and_annulus_orders_base`, root 2562).

THE CONTROLS: `productBound_one`: the function that is one satisfies the product bound with every
power and `K₀ = 1`.

THE FIELD IT WORKS TOWARDS: the second conjunct of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the
premise `h2A` of the end theorem `complete_of_cold_schedule_and_annulus_orders` (root 2374). The
product bound and the common modulus are hypotheses here.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.MidpointClauseFromTheProductBound4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs (Spacetime4 SpacetimeN o4EquivN IsCompactConnectedSimpleLieGroup)
open Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ContinuumO4Restoration4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.O4InvarianceOfAManyPointFunctionAtEverySeparationFromOneTurnAtShortSeparations4D
  (injective_o4EquivN)
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MidpointClauseAtALogarithmicResolution4D
open Aperanton.MidpointClauseFromTheLimits4D
open Aperanton.LimitsHaveTwoMirrors4D Aperanton.FamilyWithTwoMirrors4D

noncomputable section

/-! ## 1. The product bound -/

section Bound

variable {k : ℕ}

/-- **THE PRODUCT BOUND ON THE SHELLS**: eventually in the rung, at most `K₀ ^ k` times the product
    over the points of `1 + ∑ |x_i - x_j| ^ (-s)`, with `K₀` the same on every shell. -/
def ProductBound (a : ℕ → ℝ) (S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ) (s K₀ : ℝ) : Prop :=
  ∀ {δ R : ℝ}, 0 < δ → 0 < R → ∀ᶠ m : ℕ in atTop, ∀ n : Fin k → Fin 4 → ℤ, OnShell (a m) δ R n →
    |S m n| ≤ K₀ ^ k * ∏ i, (1 + ∑ j ∈ Finset.univ.erase i,
      ‖gridMidpointN (a m) k n i - gridMidpointN (a m) k n j‖ ^ (-s))

/-- The function that is one satisfies the product bound. -/
lemma productBound_one (a : ℕ → ℝ) (s : ℝ) :
    ProductBound a (fun _ (_ : Fin k → Fin 4 → ℤ) ↦ 1) s 1 := by
  intro δ R _ _
  refine Eventually.of_forall fun m n _ ↦ ?_
  rw [one_pow, one_mul, abs_one]
  have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin k ↦ (1 : ℝ))
    (g := fun i ↦ 1 + ∑ j ∈ Finset.univ.erase i,
      ‖gridMidpointN (a m) k n i - gridMidpointN (a m) k n j‖ ^ (-s))
    (fun _ _ ↦ zero_le_one) fun i _ ↦ le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  rwa [Finset.prod_const_one] at h

lemma half_le_norm {δ : ℝ} (hδ : 0 < δ) {v : Spacetime4} (h : δ ^ 2 ≤ euclidNormSq4 v) :
    δ / 2 ≤ ‖v‖ := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 := euclidNormSq4_le_of_norm_le (le_refl ‖v‖)
  nlinarith [norm_nonneg v]

/-- The product bound is a bound on the shells. -/
theorem ProductBound.shellBound {a : ℕ → ℝ} {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ} {s K₀ : ℝ}
    (h : ProductBound a S s K₀) (hs : 0 ≤ s) (hK₀ : 0 ≤ K₀) : ShellBound a S := by
  intro δ R hδ hR
  refine ⟨K₀ ^ k * ∏ i : Fin k, (1 + ∑ _j ∈ Finset.univ.erase i, (δ / 2) ^ (-s)), ?_⟩
  filter_upwards [h hδ hR] with m hm n hn
  refine (hm n hn).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK₀ k))
  refine Finset.prod_le_prod₀ (fun i _ ↦ add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦
    Real.rpow_nonneg (norm_nonneg _) _)) fun i _ ↦ ?_
  have h1 : ∑ j ∈ Finset.univ.erase i,
      ‖gridMidpointN (a m) k n i - gridMidpointN (a m) k n j‖ ^ (-s)
        ≤ ∑ _j ∈ Finset.univ.erase i, (δ / 2) ^ (-s) := Finset.sum_le_sum fun j hj ↦
    Real.rpow_le_rpow_of_nonpos (half_pos hδ)
      (half_le_norm hδ (hn.1 i j (Finset.ne_of_mem_erase hj).symm)) (neg_nonpos.mpr hs)
  linarith

/-- **THE PRODUCT BOUND PASSES TO THE LIMITS**, at every configuration of pairwise distinct
    points. -/
theorem ProductBound.limit {a : ℕ → ℝ} (ha : ∀ m, 0 < a m) (ha0 : Tendsto a atTop (𝓝 0))
    {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ} {s K₀ : ℝ} (h : ProductBound a S s K₀) {U : Filter ℕ}
    [U.NeBot] (hU : U ≤ atTop) {G : SpacetimeN k → ℝ} (hG : FilterLimit a S U G)
    {x : SpacetimeN k} (hx : Function.Injective x) :
    |G x| ≤ K₀ ^ k * ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ (-s)) := by
  obtain ⟨δ, R, hδ, hR, hxδ, hxR⟩ := exists_shell_of_injective hx
  have hn := tendsto_midpoint ha (ha0.mono_left hU) x
  have h1 := (hG x hx _ hn).abs
  have h2 : Tendsto (fun m ↦ K₀ ^ k * ∏ i, (1 + ∑ j ∈ Finset.univ.erase i,
      ‖gridMidpointN (a m) k (cellIdx (a m) k x) i
        - gridMidpointN (a m) k (cellIdx (a m) k x) j‖ ^ (-s))) U
      (𝓝 (K₀ ^ k * ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ (-s)))) := by
    refine Tendsto.const_mul _ (tendsto_finsetProd _ fun i _ ↦ Tendsto.const_add _
      (tendsto_finsetSum _ fun j hj ↦ ?_))
    have h3 := tendsto_pi_nhds.mp hn
    refine ((h3 i).sub (h3 j)).norm.rpow_const (Or.inl ?_)
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ Finset.ne_of_mem_erase hj (hx h).symm)
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [hU (h (half_pos hδ) (by linarith : (0 : ℝ) < R + 1)),
    eventually_onShell hδ hR hxδ hxR hn] with m g1 g2
  exact g1 _ g2

/-- A function of the cells with one value has a common modulus. -/
lemma shellModulus_of_const {a : ℕ → ℝ} {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ} {c : ℝ}
    (h : ∀ m n, S m n = c) : ShellModulus a S := by
  intro δ R _ _ ε hε
  refine ⟨1, one_pos, Eventually.of_forall fun m n n' _ _ _ ↦ ?_⟩
  rw [h, h, sub_self, abs_zero]
  exact hε.le

lemma shellBound_of_const {a : ℕ → ℝ} {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ} {c : ℝ}
    (h : ∀ m n, S m n = c) : ShellBound a S := by
  intro δ R _ _
  exact ⟨|c|, Eventually.of_forall fun m n _ ↦ by rw [h]⟩

end Bound

/-! ## 2. The limits of the correlators along a cold schedule -/

section Limits

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- **THE ONE-POINT FUNCTION OF THE RUNGS IS ZERO.** -/
lemma rungCorr_one (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β : ℕ → ℝ) (m : ℕ) (n : Fin 1 → Fin 4 → ℤ) : rungCorr F ℓ M₁ K β 1 m n = 0 := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have h1 : (fun U ↦ ∏ i : Fin 1, rungField F ℓ M₁ K β m
      (idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)) U)
      = rungField F ℓ M₁ K β m (idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n 0)) :=
    funext fun U ↦ Fin.prod_univ_one _
  have h2 := mean_site (s := F.wilsonPlaq) (β m) (rungField_shift F ℓ M₁ K β m)
    (idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n 0))
  have h3 : fieldMean F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m))
      (rungField F ℓ M₁ K β m) = 0 := by
    unfold rungField faithfulRescaledCubeField
    rw [fieldMean_aff hs _ _ _ fun y ↦ continuous_plaqCubeCellField hs y, sub_self, mul_zero]
  rw [rungCorr_eq, h1, h2, h3]

variable (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {b : ℝ}
  {e : ℕ → ℝ} (hcs : ColdSchedule F M₁ b e) {K : ℕ → ℕ} (hK : ∀ m, m ≤ K m) {s K₀ : ℝ}
  (hK₀ : 0 ≤ K₀)
  (hb : ∀ k : ℕ, 2 ≤ k → ProductBound (twoLoopSpacing ℓ M₁)
    (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) s K₀)
  (hmod : ∀ k : ℕ, 2 ≤ k → ShellModulus (twoLoopSpacing ℓ M₁)
    (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k))

include hmod in
/-- The modulus at every number of points. -/
lemma shellModulus_all (k : ℕ) : ShellModulus (twoLoopSpacing ℓ M₁)
    (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) := by
  match k with
  | 0 => exact @shellModulus_of_const 0 _ _ 1 fun m n ↦ rungCorr_zero F ℓ M₁ K _ m n
  | 1 => exact @shellModulus_of_const 1 _ _ 0 fun m n ↦ rungCorr_one F ℓ M₁ K _ m n
  | k + 2 => exact @hmod (k + 2) (Nat.le_add_left 2 k)

include hK₀ hb in
/-- The bound on the shells at every number of points. -/
lemma shellBound_all (hs : 0 ≤ s) (k : ℕ) : ShellBound (twoLoopSpacing ℓ M₁)
    (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) := by
  match k with
  | 0 => exact @shellBound_of_const 0 _ _ 1 fun m n ↦ rungCorr_zero F ℓ M₁ K _ m n
  | 1 => exact @shellBound_of_const 1 _ _ 0 fun m n ↦ rungCorr_one F ℓ M₁ K _ m n
  | k + 2 =>
    exact @ProductBound.shellBound (k + 2) _ _ s K₀ (@hb (k + 2) (Nat.le_add_left 2 k)) hs hK₀

include hℓ hcs hK hK₀ hb hmod in
/-- **LIMITS AT ALL NUMBERS OF POINTS ALONG ONE FILTER ARE A FAMILY WITH TWO MIRRORS**, along a cold
    schedule. -/
theorem mirrorFamily_of_limits {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop)
    {H : ∀ k, SpacetimeN k → ℝ} (hH : ∀ k, FilterLimit (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) U (H k)) :
    MirrorFamily H s K₀ where
  cont k x hx := by
    obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
    exact (hH k).continuousAt ha ha0 (shellModulus_all F hmod k) hU hx
  zero x := limit_zero F hℓ M₁ K _ hU (hH 0) x
  add k _ v hx := limit_add F hℓ M₁ K _ hU (hH k) v hx
  act k g _ hx := limit_act F hℓ M₁ K _ hU (hH k) g hx
  perm k π _ hx := limit_perm F hℓ M₁ K _ hU (hH k) π hx
  time S κ w hw ht c := time_mirror_of_limits F hℓ M₁ (tendsto_atTop_mono hK tendsto_id) _ hU S κ
    (fun _ _ _ _ ↦ hH _) w hw ht c
  exch S κ w hw ht c := exchange_mirror_of_limits F hℓ hcs hK hU S κ
    (fun _ _ _ _ ↦ hH _) w hw ht c
  nonneg := hK₀
  bound k x hx := by
    obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
    match k with
    | 0 =>
      rw [limit_zero F hℓ M₁ K _ hU (hH 0) x, abs_one, pow_zero, one_mul, Finset.univ_eq_empty,
        Finset.prod_empty]
    | 1 =>
      have h1 := hH 1 x hx _ (tendsto_midpoint ha (ha0.mono_left hU) x)
      have h2 : H 1 x = 0 := tendsto_nhds_unique h1
        (tendsto_const_nhds.congr fun m ↦ (rungCorr_one F ℓ M₁ K _ m _).symm)
      rw [h2, abs_zero]
      exact mul_nonneg (pow_nonneg hK₀ 1) (Finset.prod_nonneg fun i _ ↦ add_nonneg zero_le_one
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    | k + 2 =>
      exact ProductBound.limit ha ha0 (@hb (k + 2) (Nat.le_add_left 2 k)) hU (hH (k + 2)) hx

include hℓ hcs hK hK₀ hb hmod in
/-- **THE LIMITS OF THE CORRELATORS ARE INVARIANT UNDER `O(4)`**, at every number of points: along a
    cold schedule, from the product bound with `3 < s < 5` and the common modulus on the shells. -/
theorem invariantLimits_of_productBound (hs3 : 3 < s) (hs5 : s < 5) (k : ℕ) :
    InvariantLimits (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) := by
  intro φ hφ G' hG Q x hx
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  obtain ⟨U, hUφ⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ map φ atTop :=
    ⟨Ultrafilter.of _, Ultrafilter.of_le _⟩
  have hU : (U : Filter ℕ) ≤ atTop := hUφ.trans hφ.tendsto_atTop
  choose H hH using fun k ↦ exists_filterLimit ha ha0
    (shellBound_all F hK₀ hb (by linarith) k) (shellModulus_all F hmod k) U hU
  have hM := mirrorFamily_of_limits F hℓ hcs hK hK₀ hb hmod hU hH
  have h : ∀ y : SpacetimeN k, Function.Injective y → H k y = G' y := fun y hy ↦ by
    have h1 := hH k y hy _ (tendsto_midpoint ha (ha0.mono_left hU) y)
    have h2 := filterLimit_of_cellLimit hG y hy _
      (tendsto_midpoint ha (ha0.mono_left hφ.tendsto_atTop) y)
    exact tendsto_nhds_unique h1 (h2.mono_left hUφ)
  rw [← h _ (injective_o4EquivN Q hx), ← h x hx]
  exact hM.rotation_invariant hs3 hs5 k Q hx

include hℓ hcs hK hK₀ hb hmod in
/-- **THE MIDPOINT CLAUSE FROM THE PRODUCT BOUND AND THE MODULUS**, along a cold schedule. -/
theorem testFreeOffDiagMidpoint_of_productBound (hs3 : 3 < s) (hs5 : s < 5) :
    TestFreeOffDiagMidpointHyp F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) :=
  (testFreeOffDiagMidpoint_iff_invariantLimits F hℓ M₁ K _
    (fun k hk ↦ @ProductBound.shellBound k _ _ s K₀ (@hb k hk) (by linarith) hK₀) hmod).mpr
      fun k _ ↦ invariantLimits_of_productBound F hℓ hcs hK hK₀ hb hmod hs3 hs5 k

end Limits

/-! ## 3. The second premise and the end theorem -/

section Premise

open Aperanton.PerturbativeUVDriftCone4D (kappaBanachUV)
open Aperanton.SimpleLieSharpRateAndE8Group4D (simpleLieDim)
open Aperanton.UVCompositeOperatorLocalization4D (annulusCondCentred)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVOctaveScales4D (uvCoarseSide)
open Aperanton.UVShortDistanceAFAndAnnulus4D (iterCoarseSiteCorr twoPointRadialAF cAFCube)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
open Aperanton.ClayCompleteJaffeWittenTarget4D (euclidNorm4)

/-- **THE SECOND PREMISE WITH THE PRODUCT BOUND**: the second premise with moment bounds
    (`CoverAnnulusOrdersLayer2AHyp`) with its midpoint clause replaced by the product bound and the
    common modulus of the correlators on the shells, at every number of points. -/
def CoverProductBoundLayer2AHyp
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann δ_uv : ℝ) (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ)
    (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    1 ≤ C_ann ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < δ4 ∧
    (∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    (∃ s K₀ : ℝ, 3 < s ∧ s < 5 ∧ 0 ≤ K₀ ∧ ∀ k : ℕ, 2 ≤ k →
      ProductBound (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k) s K₀ ∧
      ShellModulus (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
        let φ_coarse : Site4D (scaleBox4D (m - s₁) Nc_m) →
            (Link4D (scaleBox4D (m - s₁) Nc_m) → G_sc) → ℝ :=
          faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
              (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE SECOND PREMISE FROM ITS FORM WITH THE PRODUCT BOUND**, along a cold schedule. -/
theorem coverAnnulusOrdersLayer2AHyp_of_productBound (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {b : ℝ} {e : ℕ → ℝ} (hcs : ColdSchedule F M₁ b e) {K : ℕ → ℕ} (hK : ∀ m, m ≤ K m)
    (h : CoverProductBoundLayer2AHyp L F ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F b e)) :
    CoverAnnulusOrdersLayer2AHyp L F ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F b e) := by
  obtain ⟨C_ann, δ_uv, aSeq, s₁, T₀, δ4, h1, h2, h3, h4, hmom, ⟨s, K₀, hs3, hs5, hK₀, hp⟩, htwo,
    hfour⟩ := h
  exact ⟨C_ann, δ_uv, aSeq, s₁, T₀, δ4, h1, h2, h3, h4, hmom,
    hmid_tendsto_of_testFree_shellC2_kernel F (testFreeOffDiagMidpoint_of_productBound F hℓ hcs hK
      hK₀ (fun k hk ↦ @(hp k hk).1) (fun k hk ↦ @(hp k hk).2) hs3 hs5), htwo, hfour⟩

end Premise

section EndTheorem

open scoped InnerProductSpace
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.OnePhysicalTorusSequence4D Aperanton.FullEnergySpectrum4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.TowerStatementWithGrowthAtABaseExponent4D
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowthAtABaseExponent4D

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]

/-- **THE END THEOREM WITH THE PRODUCT BOUND**: the three structures from one cold schedule, the
    second premise with the product bound and the modulus in the place of its midpoint clause, and
    the tower statement with growing curvature multipliers at a base exponent (root 2561), on the
    tori of any `K` with `m ≤ K m`. -/
theorem complete_of_cold_schedule_and_productBound
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverProductBoundLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    (hfb : FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) :=
  complete_of_cold_schedule_and_annulus_orders_base L hfaith hℓ hcs K hK
    (coverAnnulusOrdersLayer2AHyp_of_productBound L _ hℓ hcs hK h2A) hfb

end EndTheorem

end

end Aperanton.MidpointClauseFromTheProductBound4D
