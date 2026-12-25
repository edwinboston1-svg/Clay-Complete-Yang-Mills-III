/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MidpointClauseIsTheInvarianceOfTheLimitsOfTheCorrelators4D
import Aperanton.SecondMirrorOfTheCubeOfAColdBoxAndAlongAColdSchedule4D
import Aperanton.SiteReflectionSchwarz4D
import Aperanton.GaugeCurvatureDualAndStress4D
import Aperanton.WilsonTimeSymmetries4D

/-!
# The limits of the correlators have two mirrors and the symmetries of the lattice

Namespace `Aperanton.LimitsHaveTwoMirrors4D`.

`rungCorr F ℓ M K β k m n` is the `k`-point function of the rescaled cube field at the rung `m`, at
the cells `n`. Here the two mirrors and the symmetries of the lattice are carried from the rungs to
the limits, for words of any length.

* `FilterLimit a S U G`: `G` IS A LIMIT ALONG THE FILTER `U` of the rungs: at every configuration
  of pairwise distinct points, along all cells whose midpoints tend to it.
  `filterLimit_of_cellLimit`: a limit along a subsequence is one. `exists_filterLimit`: with a bound
  and a modulus on the shells there is a limit along every ultrafilter below `atTop`, hence one
  ultrafilter for all numbers of points together. `FilterLimit.continuousAt`: it is continuous.
* `limit_add`, `limit_act`, `limit_perm`, `limit_zero`: a limit is invariant under every move of the
  space, under the signed permutations of the axes and under the order of its points; at no point it
  is one.
* `time_mirror_at_rung`, `time_mirror_of_limits`: THE MIRROR OF THE TIME: for finitely many words
  with all times positive and real coefficients the sum over the pairs of
  `c i * c j * G (mirrored word i, word j)` is not negative.
* `exchange_mirror_at_rung`, `exchange_mirror_of_limits`: THE MIRROR OF THE EXCHANGE of the time and
  the first axis of the space, along a cold schedule, for words with the time ahead of the first
  axis at every point.

FROM WHICH HYPOTHESES: the mirror of the time and the symmetries take the limits and no more; the
mirror of the exchange takes the cold schedule and `m ≤ K m`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: the loss of the exchange at the rung `m` is
`(18 / 5) B² √((2 / 19) (19 / 160) ^ 2 ^ K m)` with `B` a power of the scale of the field, at most a
constant times `16 ^ m` for each point (`tendsto_loss`): it tends to zero for words of any length.

THE ROW: root 2497 gives the mirror of the exchange for one function of the links at one rung; here
it is a statement on the limits of the correlators.

THE CONTROLS: a word with a point of the time zero is not admitted: its image and the word meet, and
the limits are asked at pairwise distinct points alone.

THE FIELD IT WORKS TOWARDS: the second conjunct of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the
premise `h2A` of the end theorems, from the invariance of the limits under `O(4)`
(`InvariantLimits`, root 2507): the two mirrors are the hypotheses `pos` of the two functions of
root 2515.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology

namespace Aperanton.LimitsHaveTwoMirrors4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs (Spacetime4 SpacetimeN)
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.ClayMillenniumSpec4D (SiteNear4D euclidNormSq4)
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.GaugeCurvatureDualAndStress4D (actCellIso actCellIso_inv_right
  plaqCubeCellField_actConfIso)
open Aperanton.CompactSimpleGaugeData4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D (gridMidpointN)
open Aperanton.MidpointClauseAtALogarithmicResolution4D
open Aperanton.MidpointClauseFromTheLimits4D
open Aperanton.SecondMirror4D Aperanton.SecondMirrorAlongAColdSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D (faithfulTwoLoopBetaSchedule)
open Aperanton.ContinuumRungBridge4D (reflLinkConfig0 isNegHalfLink
  ymExpect4D_site_reflection_positive)
open Aperanton.ClaySpecCellReflection4D (cellRefl0)
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.OffDiagSchwingerCompactness4D

noncomputable section

/-! ## 1. Limits along a filter of the rungs -/

section Limits

variable {k : ℕ}

/-- **A LIMIT ALONG A FILTER OF THE RUNGS**: at every configuration of pairwise distinct points,
    along all cells whose midpoints tend to it. -/
def FilterLimit (a : ℕ → ℝ) (S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ) (U : Filter ℕ)
    (G : SpacetimeN k → ℝ) : Prop :=
  ∀ x : SpacetimeN k, Function.Injective x → ∀ n : ℕ → Fin k → Fin 4 → ℤ,
    Tendsto (fun m ↦ gridMidpointN (a m) k (n m)) U (𝓝 x) →
      Tendsto (fun m ↦ S m (n m)) U (𝓝 (G x))

/-- A limit along a subsequence is a limit along its filter. -/
lemma filterLimit_of_cellLimit {a : ℕ → ℝ} {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ} {φ : ℕ → ℕ}
    {G : SpacetimeN k → ℝ} (h : CellLimit a S φ G) : FilterLimit a S (map φ atTop) G := by
  intro x hx n hn
  rw [tendsto_map'_iff] at hn ⊢
  exact h x hx (fun j ↦ n (φ j)) hn

/-- The midpoints of the cells of a configuration tend to it. -/
lemma tendsto_midpoint {a : ℕ → ℝ} (ha : ∀ m, 0 < a m) {U : Filter ℕ} (ha0 : Tendsto a U (𝓝 0))
    (x : SpacetimeN k) :
    Tendsto (fun m ↦ gridMidpointN (a m) k (cellIdx (a m) k x)) U (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun m ↦ a m / 2) U (𝓝 0) := by
    have h := ha0.div_const 2
    rwa [zero_div] at h
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ norm_midpoint_cell_sub_le (ha m) x) h1

lemma eventually_onShell {a : ℕ → ℝ} {U : Filter ℕ} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    {x : SpacetimeN k} (hx : x ∈ offDiagShell4D k δ) (hxR : ∀ i, euclidNormSq4 (x i) ≤ R ^ 2)
    {n : ℕ → Fin k → Fin 4 → ℤ} (hn : Tendsto (fun m ↦ gridMidpointN (a m) k (n m)) U (𝓝 x)) :
    ∀ᶠ m in U, OnShell (a m) (δ / 2) (R + 1) (n m) := by
  have hρ : 0 < min (δ / 8) (1 / 2) := lt_min (by positivity) (by norm_num)
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hn).eventually (gt_mem_nhds hρ)]
    with m hm
  have h1 := min_le_left (δ / 8) (1 / 2)
  have h2 := min_le_right (δ / 8) (1 / 2)
  exact onShell_of_near hR hx hxR hm.le (by linarith) (by linarith)

/-- **THE LIMIT ALONG AN ULTRAFILTER**: with a bound and a common modulus on the shells there is
    one. -/
theorem exists_filterLimit {a : ℕ → ℝ} (ha : ∀ m, 0 < a m) (ha0 : Tendsto a atTop (𝓝 0))
    {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ} (hb : ShellBound a S) (hmod : ShellModulus a S)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ G : SpacetimeN k → ℝ, FilterLimit a S U G := by
  have haU : Tendsto a U (𝓝 0) := ha0.mono_left hU
  have hex : ∀ x : SpacetimeN k, Function.Injective x →
      ∃ y : ℝ, Tendsto (fun m ↦ S m (cellIdx (a m) k x)) U (𝓝 y) := by
    intro x hx
    obtain ⟨δ, R, hδ, hR, hxδ, hxR⟩ := exists_shell_of_injective hx
    obtain ⟨C, hC⟩ := hb (half_pos hδ) (by linarith : (0 : ℝ) < R + 1)
    have h1 : Set.Icc (-C) C ∈ U.map fun m ↦ S m (cellIdx (a m) k x) := by
      have h2 : ∀ᶠ m in (U : Filter ℕ), S m (cellIdx (a m) k x) ∈ Set.Icc (-C) C := by
        filter_upwards [hU hC, eventually_onShell hδ hR hxδ hxR (tendsto_midpoint ha haU x)]
          with m h3 h4
        exact abs_le.mp (h3 _ h4)
      exact h2
    obtain ⟨y, _, hy⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h1
    exact ⟨y, hy⟩
  choose! G hG using hex
  refine ⟨G, fun x hx n hn ↦ ?_⟩
  obtain ⟨δ, R, hδ, hR, hxδ, hxR⟩ := exists_shell_of_injective hx
  have hcell := tendsto_midpoint ha haU x
  have hsub : Tendsto (fun m ↦ S m (n m) - S m (cellIdx (a m) k x)) U (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη, hm⟩ := hmod (half_pos hδ) (by linarith : (0 : ℝ) < R + 1) (ε / 2)
      (half_pos hε)
    have hd : Tendsto (fun m ↦ ‖gridMidpointN (a m) k (cellIdx (a m) k x) -
        gridMidpointN (a m) k (n m)‖) U (𝓝 0) := by
      have h := (hcell.sub hn).norm
      rwa [sub_self, norm_zero] at h
    filter_upwards [hU hm, eventually_onShell hδ hR hxδ hxR hn,
      eventually_onShell hδ hR hxδ hxR hcell, hd.eventually (gt_mem_nhds hη)] with m h1 h2 h3 h4
    rw [Real.dist_eq, sub_zero]
    exact (h1 _ _ h2 h3 h4.le).trans_lt (half_lt_self hε)
  have h := hsub.add (hG x hx)
  rw [zero_add] at h
  exact h.congr fun m ↦ sub_add_cancel _ _

/-- With the modulus, a limit is continuous at every configuration of pairwise distinct points. -/
theorem FilterLimit.continuousAt {a : ℕ → ℝ} (ha : ∀ m, 0 < a m) (ha0 : Tendsto a atTop (𝓝 0))
    {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ} (hmod : ShellModulus a S) {U : Filter ℕ} [U.NeBot]
    (hU : U ≤ atTop) {G : SpacetimeN k → ℝ} (hG : FilterLimit a S U G) {x : SpacetimeN k}
    (hx : Function.Injective x) : ContinuousAt G x := by
  have haU : Tendsto a U (𝓝 0) := ha0.mono_left hU
  obtain ⟨δ, R, hδ, hR, hxδ, hxR⟩ := exists_shell_of_injective hx
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨η, hη, hm⟩ := hmod (half_pos hδ) (by linarith : (0 : ℝ) < R + 1) (ε / 2)
    (half_pos hε)
  refine ⟨min (min (δ / 16) (1 / 4)) (η / 2),
    lt_min (lt_min (by positivity) (by norm_num)) (half_pos hη), fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm] at hy
  have r1 : ‖y - x‖ < δ / 16 :=
    hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : ‖y - x‖ < 1 / 4 := hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : ‖y - x‖ < η / 2 := hy.trans_le (min_le_right _ _)
  have hyi : Function.Injective y := injective_of_mem_offDiagShell4D (half_pos hδ)
    (mem_offDiagShell4D_half_of_near (norm_nonneg _) (by linarith) hxδ le_rfl)
  have hcx := tendsto_midpoint ha haU x
  have hcy := tendsto_midpoint ha haU y
  have hdx := tendsto_iff_norm_sub_tendsto_zero.mp hcx
  have hdy := tendsto_iff_norm_sub_tendsto_zero.mp hcy
  have hρ : 0 < min (min (δ / 16) (1 / 4)) (η / 4) :=
    lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have q1 : min (min (δ / 16) (1 / 4)) (η / 4) ≤ δ / 16 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have q2 : min (min (δ / 16) (1 / 4)) (η / 4) ≤ 1 / 4 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have q3 : min (min (δ / 16) (1 / 4)) (η / 4) ≤ η / 4 := min_le_right _ _
  have hle : |G y - G x| ≤ ε / 2 := by
    refine le_of_tendsto ((hG y hyi _ hcy).sub (hG x hx _ hcx)).abs ?_
    filter_upwards [hU hm, hdx.eventually (gt_mem_nhds hρ), hdy.eventually (gt_mem_nhds hρ)]
      with m h1 h2 h3
    have t3 : ‖gridMidpointN (a m) k (cellIdx (a m) k y) - x‖ ≤
        ‖gridMidpointN (a m) k (cellIdx (a m) k y) - y‖ + ‖y - x‖ := by
      rw [← sub_add_sub_cancel _ y x]
      exact norm_add_le _ _
    have t4 : ‖gridMidpointN (a m) k (cellIdx (a m) k x) -
        gridMidpointN (a m) k (cellIdx (a m) k y)‖ ≤ η := by
      rw [← sub_add_sub_cancel _ x _]
      refine (norm_add_le _ _).trans ?_
      rw [norm_sub_rev x]
      linarith
    exact h1 _ _ (onShell_of_near hR hxδ hxR t3 (by linarith) (by linarith))
      (onShell_of_near hR hxδ hxR h2.le (by linarith) (by linarith)) t4
  rw [Real.dist_eq]
  exact hle.trans_lt (half_lt_self hε)

end Limits

/-! ## 2. The signed permutations of the axes on the cells -/

section Cells

/-- the cell that a signed permutation of the axes makes of a cell: a reversed axis takes `n` to
    `-n - 1` -/
def actIdx (g : SignedPerm4) (n : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun μ ↦ if g.neg μ then -n (g.perm μ) - 1 else n (g.perm μ)

lemma actCellIso_idxSite {L : ℕ} (g : SignedPerm4) (n : Fin 4 → ℤ) :
    actCellIso g (idxSite (cube4 L) n) = idxSite (cube4 L) (actIdx g n) := by
  funext μ
  change (if g.neg μ then -((n (g.perm μ) : ℤ) : ZMod L) - 1 else ((n (g.perm μ) : ℤ) : ZMod L))
    = ((if g.neg μ then -n (g.perm μ) - 1 else n (g.perm μ) : ℤ) : ZMod L)
  by_cases h : g.neg μ = true
  · rw [ite_eq_left h, ite_eq_left h, Int.cast_sub, Int.cast_neg, Int.cast_one]
  · rw [ite_eq_right h, ite_eq_right h]

lemma cellRefl0_idxSite (N : Fin 4 → ℕ) (n : Fin 4 → ℤ) :
    cellRefl0 (idxSite N n) = idxSite N (actIdx (reflAxis 0) n) := by
  funext μ
  by_cases h : μ = 0
  · subst h
    simp [cellRefl0, idxSite, actIdx]
  · simp [cellRefl0, idxSite, actIdx, h]

lemma idxSite_add (N : Fin 4 → ℕ) (n v : Fin 4 → ℤ) :
    idxSite N (n + v) = idxSite N n + idxSite N v := by
  funext μ
  exact Int.cast_add (n μ) (v μ)

lemma midpoint_actIdx (a : ℝ) (g : SignedPerm4) (n : Fin 4 → ℤ) :
    (fun μ ↦ ((actIdx g n μ : ℝ) + 1 / 2) * a) = g • fun μ ↦ ((n μ : ℝ) + 1 / 2) * a := by
  funext μ
  rw [SignedPerm4.smul_apply]
  unfold actIdx
  by_cases h : g.neg μ = true
  · rw [ite_eq_left h, ite_eq_left h]
    push_cast
    ring
  · rw [ite_eq_right h, ite_eq_right h, one_mul]

lemma gridMidpointN_actIdx (a : ℝ) {k : ℕ} (g : SignedPerm4) (n : Fin k → Fin 4 → ℤ) :
    gridMidpointN a k (fun l ↦ actIdx g (n l)) = fun l ↦ g • gridMidpointN a k n l :=
  funext fun l ↦ midpoint_actIdx a g (n l)

lemma continuous_act (g : SignedPerm4) (k : ℕ) :
    Continuous fun (x : SpacetimeN k) (l : Fin k) ↦ (g • x l : Spacetime4) := by
  refine continuous_pi fun l ↦ continuous_pi fun μ ↦ ?_
  exact continuous_const.mul ((continuous_apply (g.perm μ)).comp (continuous_apply l))

lemma tendsto_midpoint_act {k : ℕ} {a : ℕ → ℝ} {U : Filter ℕ} (g : SignedPerm4)
    {n : ℕ → Fin k → Fin 4 → ℤ} {x : SpacetimeN k}
    (hn : Tendsto (fun m ↦ gridMidpointN (a m) k (n m)) U (𝓝 x)) :
    Tendsto (fun m ↦ gridMidpointN (a m) k fun l ↦ actIdx g (n m l)) U
      (𝓝 fun l ↦ (g • x l : Spacetime4)) := by
  have h := ((continuous_act g k).tendsto x).comp hn
  exact h.congr fun m ↦ (gridMidpointN_actIdx (a m) g (n m)).symm

lemma tendsto_midpoint_append {k k' : ℕ} {a : ℕ → ℝ} {U : Filter ℕ} {p : ℕ → Fin k → Fin 4 → ℤ}
    {q : ℕ → Fin k' → Fin 4 → ℤ} {x : SpacetimeN k} {y : SpacetimeN k'}
    (hp : Tendsto (fun m ↦ gridMidpointN (a m) k (p m)) U (𝓝 x))
    (hq : Tendsto (fun m ↦ gridMidpointN (a m) k' (q m)) U (𝓝 y)) :
    Tendsto (fun m ↦ gridMidpointN (a m) (k + k') (Fin.append (p m) (q m))) U
      (𝓝 (Fin.append x y)) := by
  rw [tendsto_pi_nhds] at hp hq ⊢
  intro i
  induction i using Fin.addCases with
  | left l =>
    have h : ∀ m, gridMidpointN (a m) (k + k') (Fin.append (p m) (q m)) (Fin.castAdd k' l)
        = gridMidpointN (a m) k (p m) l := fun m ↦ by
      unfold gridMidpointN
      funext μ
      rw [Fin.append_left]
    simp only [h, Fin.append_left]
    exact hp l
  | right l =>
    have h : ∀ m, gridMidpointN (a m) (k + k') (Fin.append (p m) (q m)) (Fin.natAdd k l)
        = gridMidpointN (a m) k' (q m) l := fun m ↦ by
      unfold gridMidpointN
      funext μ
      rw [Fin.append_right]
    simp only [h, Fin.append_right]
    exact hq l

end Cells

/-! ## 3. The cube field of a rung -/

section Rung

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- the rescaled cube field of the rung `m` -/
def rungField (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β : ℕ → ℝ) (m : ℕ) : Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
  faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) (β m)
    (cube4 (twoLoopTorusSide M₁ K m))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- the fields of a torus, moved by a signed permutation of the axes -/
def actField {L : ℕ} (g : SignedPerm4) (U : Link4D (cube4 L) → G) : Link4D (cube4 L) → G :=
  actConfIso (L := L) G g U

variable (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β : ℕ → ℝ)

omit [T2Space G] [SecondCountableTopology G] in
lemma rungCorr_eq (k m : ℕ) (n : Fin k → Fin 4 → ℤ) :
    rungCorr F ℓ M₁ K β k m n = ymExpect4D G F.wilsonPlaq (β m)
      (cube4 (twoLoopTorusSide M₁ K m)) (fun U ↦ ∏ i, rungField F ℓ M₁ K β m
        (idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)) U) := rfl

lemma continuous_rungField (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))) :
    Continuous (rungField F ℓ M₁ K β m x) :=
  cont_aff _ _ (fun y ↦ continuous_plaqCubeCellField (continuous_charPlaq G F.rep) y) x

lemma rungField_shift (m : ℕ) (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
    (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) :
    rungField F ℓ M₁ K β m (x + v) (shiftConfig v U) = rungField F ℓ M₁ K β m x U :=
  cov_aff _ _ (fun y v U ↦ plaqCubeCellField_shift F.wilsonPlaq y v U) x v U

lemma rungField_act (m : ℕ) (g : SignedPerm4) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
    (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) :
    rungField F ℓ M₁ K β m (actCellIso g x) (actField g U) = rungField F ℓ M₁ K β m x U := by
  have h : plaqCubeCellField F.wilsonPlaq (actCellIso g x) (actField g U)
      = plaqCubeCellField F.wilsonPlaq x U :=
    plaqCubeCellField_actConfIso (L := twoLoopTorusSide M₁ K m) g F.wilsonPlaq
      (charPlaq_conj G F.rep) (charPlaq_inv G F.rep) x U
  unfold rungField faithfulRescaledCubeField aff
  rw [h]

lemma rungField_refl (m : ℕ) (n : Fin 4 → ℤ) (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) :
    rungField F ℓ M₁ K β m (idxSite _ n) (reflLinkConfig0 U)
      = rungField F ℓ M₁ K β m (idxSite _ (actIdx (reflAxis 0) n)) U := by
  rw [← cellRefl0_idxSite]
  exact (readsCell_aff _ _ (fun x U ↦ plaqCubeCellField_cellRefl0 F.wilsonPlaq
    (charPlaq_conj G F.rep) (charPlaq_inv G F.rep) x U) _ U).symm

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [NeZero M₁] in
lemma canonicalCubeScale_nonneg (m : ℕ) :
    0 ≤ canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m := by
  have h := F.hc_R_pos
  unfold canonicalCubeScale
  positivity

lemma abs_rungField_le (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
    (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) :
    |rungField F ℓ M₁ K β m x U| ≤ 2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have h1 : F.wilsonPlaq 1 = d := CarrierSmallBallRate4D.charPlaq_one_dim F.rep
  have hd : (0 : ℝ) < d := by
    have := F.two_le_dim
    exact_mod_cast (by omega : 0 < d)
  have hp : ∀ (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (V : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      |plaqCubeCellField F.wilsonPlaq y V| ≤ 1 := fun y V ↦
    abs_plaqCubeCellField_le F.wilsonPlaq (fun u ↦ by
      rw [h1]; exact abs_charPlaq_le_dim G F.rep u) (by rw [h1]; exact hd) y V
  have hm : |fieldMean F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m))
      (plaqCubeCellField F.wilsonPlaq)| ≤ 1 := by
    have h := abs_ymExpect4D_le hs (β m) (N := cube4 (twoLoopTorusSide M₁ K m))
      (plaqCubeCellField F.wilsonPlaq 0) (H := fun _ ↦ 1) continuous_const fun V ↦ hp 0 V
    rwa [ymExpect4D_const hs (β m) 1] at h
  have hz := canonicalCubeScale_nonneg F ℓ M₁ m
  unfold rungField faithfulRescaledCubeField aff
  rw [abs_mul, abs_of_nonneg hz, mul_comm 2]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hz
  linarith [hp x U, hm]

/-- The correlators of a rung do not change when all cells are moved. -/
lemma rungCorr_shift (k m : ℕ) (v : Fin 4 → ℤ) (n : Fin k → Fin 4 → ℤ) :
    rungCorr F ℓ M₁ K β k m (fun i ↦ n i + v) = rungCorr F ℓ M₁ K β k m n := by
  rw [rungCorr_eq, rungCorr_eq, ← ymExpect4D_shiftConfig F.wilsonPlaq (β m) (idxSite _ v)
    (fun U ↦ ∏ i, rungField F ℓ M₁ K β m (idxSite _ (n i + v)) U)]
  congr 1
  funext U
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [idxSite_add, rungField_shift]

/-- They do not change under the signed permutations of the axes. -/
lemma rungCorr_act (k m : ℕ) (g : SignedPerm4) (n : Fin k → Fin 4 → ℤ) :
    rungCorr F ℓ M₁ K β k m (fun i ↦ actIdx g (n i)) = rungCorr F ℓ M₁ K β k m n := by
  have h : ymExpect4D G F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m)) (fun U ↦
        ∏ i, rungField F ℓ M₁ K β m (idxSite _ (actIdx g (n i))) (actField g U))
      = ymExpect4D G F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m)) (fun U ↦
        ∏ i, rungField F ℓ M₁ K β m (idxSite _ (actIdx g (n i))) U) :=
    ymExpect4D_actConfIso G (L := twoLoopTorusSide M₁ K m) g (charPlaq_conj G F.rep)
      (charPlaq_inv G F.rep) (β m)
      (fun U ↦ ∏ i, rungField F ℓ M₁ K β m (idxSite _ (actIdx g (n i))) U)
  rw [rungCorr_eq, rungCorr_eq]
  refine h.symm.trans ?_
  congr 1
  funext U
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← actCellIso_idxSite, rungField_act]

omit [T2Space G] [SecondCountableTopology G] in
/-- They do not change under the order of the cells. -/
lemma rungCorr_perm (k m : ℕ) (π : Equiv.Perm (Fin k)) (n : Fin k → Fin 4 → ℤ) :
    rungCorr F ℓ M₁ K β k m (fun i ↦ n (π i)) = rungCorr F ℓ M₁ K β k m n := by
  rw [rungCorr_eq, rungCorr_eq]
  congr 1
  funext U
  exact Equiv.prod_comp π fun i ↦ rungField F ℓ M₁ K β m (idxSite _ (n i)) U

lemma rungCorr_zero (m : ℕ) (n : Fin 0 → Fin 4 → ℤ) : rungCorr F ℓ M₁ K β 0 m n = 1 := by
  rw [rungCorr_eq]
  simp only [Finset.univ_eq_empty, Finset.prod_empty]
  exact ymExpect4D_const (continuous_charPlaq G F.rep) (β m) 1

/-- **A SUM OF WORDS TIMES ITS IMAGE** is a sum of correlators of the words with their images. -/
lemma expect_image (m : ℕ) {T : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G)} {A : (Fin 4 → ℤ) → Fin 4 → ℤ}
    (hA : ∀ n U, rungField F ℓ M₁ K β m (idxSite _ n) (T U)
      = rungField F ℓ M₁ K β m (idxSite _ (A n)) U)
    {I : Type*} (S : Finset I) (κ : I → ℕ) (n : ∀ i, Fin (κ i) → Fin 4 → ℤ) (c : I → ℝ) :
    ymExpect4D G F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m)) (fun U ↦
        (∑ i ∈ S, c i * ∏ l, rungField F ℓ M₁ K β m (idxSite _ (n i l)) (T U))
          * ∑ j ∈ S, c j * ∏ l, rungField F ℓ M₁ K β m (idxSite _ (n j l)) U)
      = ∑ i ∈ S, ∑ j ∈ S, c i * c j
        * rungCorr F ℓ M₁ K β (κ i + κ j) m (Fin.append (fun l ↦ A (n i l)) (n j)) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hc : ∀ (k : ℕ) (p : Fin k → Fin 4 → ℤ), Continuous fun U ↦
      ∏ l, rungField F ℓ M₁ K β m (idxSite _ (p l)) U := fun k p ↦
    continuous_finsetProd _ fun l _ ↦ continuous_rungField F ℓ M₁ K β m _
  have h : (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
        (∑ i ∈ S, c i * ∏ l, rungField F ℓ M₁ K β m (idxSite _ (n i l)) (T U))
          * ∑ j ∈ S, c j * ∏ l, rungField F ℓ M₁ K β m (idxSite _ (n j l)) U)
      = fun U ↦ ∑ i ∈ S, ∑ j ∈ S, c i * c j * ∏ l, rungField F ℓ M₁ K β m
          (idxSite _ (Fin.append (fun l ↦ A (n i l)) (n j) l)) U := by
    funext U
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, hA]
    ring
  rw [h, ymExpect4D_sum hs (β m) S (fun i U ↦ ∑ j ∈ S, c i * c j * ∏ l, rungField F ℓ M₁ K β m
    (idxSite _ (Fin.append (fun l ↦ A (n i l)) (n j) l)) U)
    fun i _ ↦ continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hc _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ymExpect4D_sum hs (β m) S (fun j U ↦ c i * c j * ∏ l, rungField F ℓ M₁ K β m
    (idxSite _ (Fin.append (fun l ↦ A (n i l)) (n j) l)) U)
    fun j _ ↦ continuous_const.mul (hc _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G]
  rfl

/-- **THE MIRROR OF THE TIME AT A RUNG**, for words whose cells have times from `0` to under half
    the side of the torus. -/
theorem time_mirror_at_rung (m : ℕ) {I : Type*} (S : Finset I) (κ : I → ℕ)
    (n : ∀ i, Fin (κ i) → Fin 4 → ℤ) (c : I → ℝ)
    (hn : ∀ i ∈ S, ∀ l, 0 ≤ n i l 0 ∧ n i l 0 < (2 ^ K m * dyadicConfBase M₁ m : ℕ)) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j * rungCorr F ℓ M₁ K β (κ i + κ j) m
      (Fin.append (fun l ↦ actIdx (reflAxis 0) (n i l)) (n j)) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hq : 0 < 2 ^ K m * dyadicConfBase M₁ m :=
    Nat.mul_pos (Nat.two_pow_pos _) (dyadicConfBase_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) m)
  have hN0 : cube4 (twoLoopTorusSide M₁ K m) 0 = 2 * (2 ^ K m * dyadicConfBase M₁ m) := rfl
  rw [← expect_image F ℓ M₁ K β m (T := reflLinkConfig0) (A := actIdx (reflAxis 0))
    (rungField_refl F ℓ M₁ K β m) S κ n c]
  refine ymExpect4D_site_reflection_positive G hN0 hq hs (charPlaq_conj G F.rep)
    (charPlaq_inv G F.rep) (β m)
    (F := fun U ↦ ∑ i ∈ S, c i * ∏ l, rungField F ℓ M₁ K β m (idxSite _ (n i l)) U) ?_ ?_
  · exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun l _ ↦ continuous_rungField F ℓ M₁ K β m _)
  · intro U V hUV
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have h := Aperanton.SiteReflectionSchwarz4D.plaqCubeCellField_posHalf F.wilsonPlaq hN0 hq
      (x := idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i l)) (hn i hi l).1 (hn i hi l).2 rfl
      U V hUV
    unfold rungField faithfulRescaledCubeField aff
    rw [h]

/-! ### What the cube fields read along the walks from the corner -/

/-- the walk from the corner that reaches a place of the torus -/
def walkTo {L : ℕ} (x : Site4D (cube4 L)) : Fin 4 → ℤ := fun ν ↦ ((x ν).val : ℤ)

lemma place_walkTo {L : ℕ} [NeZero L] (x : Site4D (cube4 L)) : place (cube4 L) (walkTo x) = x := by
  funext ν
  change ((((x ν).val : ℕ) : ℤ) : ZMod L) = x ν
  rw [Int.cast_natCast]
  exact ZMod.natCast_zmod_val (n := L) (x ν)

lemma walkTo_eq {L : ℕ} [NeZero L] {x : Site4D (cube4 L)} {ν : Fin 4} {j : ℤ}
    (hx : x ν = ((j : ℤ) : ZMod (cube4 L ν))) (h0 : 0 ≤ j) (hL : j < L) : walkTo x ν = j := by
  unfold walkTo
  rw [hx]
  exact (ZMod.val_intCast (n := L) j).trans (Int.emod_eq_of_lt h0 hL)

/-- The field of a cell in the corner with its time ahead of its length reads only links in the
    corner with the time ahead of the length. -/
lemma rungField_congr (m : ℕ) {r : ℕ} (hr : r < twoLoopTorusSide M₁ K m) {n : Fin 4 → ℤ}
    (h1 : ∀ ν, 1 ≤ n ν ∧ n ν + 1 ≤ r) (h2 : n 1 + 3 ≤ n 0)
    {U V : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G}
    (h : ∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
      (∀ ν, 0 ≤ walkTo e.1 ν ∧ walkTo e.1 ν ≤ r) → walkTo e.1 1 < walkTo e.1 0 → U e = V e) :
    rungField F ℓ M₁ K β m (idxSite _ n) U = rungField F ℓ M₁ K β m (idxSite _ n) V := by
  have hp : plaqCubeCellField F.wilsonPlaq (idxSite (cube4 (twoLoopTorusSide M₁ K m)) n) U
      = plaqCubeCellField F.wilsonPlaq (idxSite (cube4 (twoLoopTorusSide M₁ K m)) n) V := by
    refine plaqCubeCellField_local F.wilsonPlaq _ U V fun e he ↦ ?_
    obtain ⟨j, hj, he⟩ := he
    have hj' : ∀ ν, -1 ≤ j ν ∧ j ν ≤ 1 := fun ν ↦ by
      have := abs_le.mp (hj ν)
      rwa [Nat.cast_one] at this
    have hw : ∀ ν, walkTo e.1 ν = n ν + j ν := fun ν ↦ by
      refine walkTo_eq ?_ ?_ ?_
      · rw [he ν]
        exact (Int.cast_add (n ν) (j ν)).symm
      · linarith [(h1 ν).1, (hj' ν).1]
      · have : (r : ℤ) < (twoLoopTorusSide M₁ K m : ℤ) := by exact_mod_cast hr
        linarith [(h1 ν).2, (hj' ν).2]
    refine h e (fun ν ↦ ?_) ?_
    · rw [hw ν]
      exact ⟨by linarith [(h1 ν).1, (hj' ν).1], by linarith [(h1 ν).2, (hj' ν).2]⟩
    · rw [hw 0, hw 1]
      linarith [(hj' 0).1, (hj' 1).2]
  unfold rungField faithfulRescaledCubeField aff
  rw [hp]

end Rung

/-! ## 4. The mirror of the exchange at a rung -/

section Exchange

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- the exchange of the time and the first axis of the space -/
def exch : SignedPerm4 := ofPerm (Equiv.swap 0 1)

lemma exch_inv : exch⁻¹ = exch := by
  unfold exch
  ext μ
  · rw [inv_perm, ofPerm_perm, Equiv.swap_inv]
  · rfl

lemma exch_smul (v : Spacetime4) (μ : Fin 4) :
    (exch • v : Spacetime4) μ = v (Equiv.swap 0 1 μ) :=
  ofPerm_smul (Equiv.swap 0 1) v μ

lemma actIdx_exch (n : Fin 4 → ℤ) (μ : Fin 4) : actIdx exch n μ = n (Equiv.swap 0 1 μ) := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The exchange on the fields of a torus, read along the walks. -/
lemma actField_exch {L : ℕ} (U : Link4D (cube4 L) → G) (e : Link4D (cube4 L)) :
    actField exch U e = U (fun μ ↦ e.1 (Equiv.swap 0 1 μ), Equiv.swap 0 1 e.2) := by
  have h : ∀ μ, cube4 L (exch.perm μ) = cube4 L μ := fun _ ↦ rfl
  have h1 : actField exch U e = U (pullLink exch h e) := rfl
  have h2 : pullLink exch h e
      = (actSite exch⁻¹ (invCompat h) e.1, Equiv.swap 0 1 e.2) := rfl
  rw [h1, h2]
  exact congrArg U (Prod.ext (funext fun _ ↦ rfl) rfl)

/-- **THE MIRROR OF THE EXCHANGE AT A RUNG**, along a cold schedule, for words whose cells lie in
    the corner of the torus with the time ahead of the first axis. -/
theorem exchange_mirror_at_rung (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) {M₁ : ℕ} [NeZero M₁]
    {b : ℝ} {e : ℕ → ℝ} (hcs : SignedWilsonIntervals4D.ColdSchedule F M₁ b e) (K : ℕ → ℕ)
    (m : ℕ) (hK : 1 ≤ K m) {r : ℕ} (hr : r < 2 ^ (K m - 1) * dyadicConfBase M₁ m)
    {I : Type*} (S : Finset I) (κ : I → ℕ) (n : ∀ i, Fin (κ i) → Fin 4 → ℤ) (c : I → ℝ)
    (hn : ∀ i ∈ S, ∀ l, (∀ ν, 1 ≤ n i l ν ∧ n i l ν + 1 ≤ r) ∧ n i l 1 + 3 ≤ n i l 0) :
    -(18 / 5 * (∑ i ∈ S, |c i| * (2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ κ i)
        ^ 2 * √(2 / 19 * (19 / 160) ^ 2 ^ K m))
      ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j
        * rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) (κ i + κ j) m
          (Fin.append (fun l ↦ actIdx exch (n i l)) (n j)) := by
  obtain ⟨β, hβ⟩ : ∃ β, β = faithfulTwoLoopBetaSchedule F b e := ⟨_, rfl⟩
  rw [← hβ]
  have hbase : 0 < dyadicConfBase M₁ m :=
    dyadicConfBase_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) m
  have hrL : r < twoLoopTorusSide M₁ K m := by
    have h1 : 2 ^ (K m - 1) ≤ 2 ^ K m := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
    have h2 : 2 ^ (K m - 1) * dyadicConfBase M₁ m ≤ 2 ^ K m * dyadicConfBase M₁ m :=
      Nat.mul_le_mul_right _ h1
    unfold twoLoopTorusSide
    omega
  -- the sum of the words, as a function of the links of the torus and of the endless lattice
  obtain ⟨P, hP⟩ : ∃ P : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ, ∀ U, P U
      = ∑ i ∈ S, c i * ∏ l, rungField F ℓ M₁ K β m (idxSite _ (n i l)) U := ⟨_, fun _ ↦ rfl⟩
  have cP : Continuous P := by
    have h : P = fun U ↦ ∑ i ∈ S, c i * ∏ l, rungField F ℓ M₁ K β m (idxSite _ (n i l)) U :=
      funext hP
    rw [h]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun l _ ↦ continuous_rungField F ℓ M₁ K β m _)
  have hPc : ∀ U V : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
      (∀ e, (∀ ν, 0 ≤ walkTo e.1 ν ∧ walkTo e.1 ν ≤ r) → walkTo e.1 1 < walkTo e.1 0 →
        U e = V e) → P U = P V := by
    intro U V h
    rw [hP, hP]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    congr 1
    exact Finset.prod_congr rfl fun l _ ↦
      rungField_congr F ℓ M₁ K β m hrL (hn i hi l).1 (hn i hi l).2 h
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (EndlessLinks → G) → ℝ, ∀ W, Φ W
      = P fun e ↦ W (walkTo e.1, e.2) := ⟨_, fun _ ↦ rfl⟩
  have cΦ : Continuous Φ := by
    have h : Φ = fun W ↦ P fun e ↦ W (walkTo e.1, e.2) := funext hΦ
    rw [h]
    exact cP.comp (continuous_pi fun e ↦ continuous_apply _)
  have wΦ : Within r Φ := by
    intro U W h
    rw [hΦ, hΦ]
    exact hPc _ _ fun e he _ ↦ h _ he
  have aΦ : TimeAhead Φ := by
    intro U W h
    rw [hΦ, hΦ]
    exact hPc _ _ fun e _ he ↦ h _ he.le fun _ ↦ he
  have hz := canonicalCubeScale_nonneg F ℓ M₁ m
  have hB : ∀ W, |Φ W| ≤ ∑ i ∈ S, |c i|
      * (2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ κ i := by
    intro W
    rw [hΦ, hP]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Finset.prod_le_prod₀ (fun l _ ↦ abs_nonneg _) fun l _ ↦
      abs_rungField_le F ℓ M₁ K β m _ _).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have key := second_mirror_along_cold_schedule F hcs K m hK hr cΦ wΦ aΦ hB
  rw [← hβ] at key
  have e1 : (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
        withImage Φ (unrolled (place (cube4 (twoLoopTorusSide M₁ K m))) U))
      = fun U ↦ (∑ i ∈ S, c i * ∏ l, rungField F ℓ M₁ K β m (idxSite _ (n i l))
          (actField exch U))
        * ∑ j ∈ S, c j * ∏ l, rungField F ℓ M₁ K β m (idxSite _ (n j l)) U := by
    funext U
    rw [← hP, ← hP]
    unfold withImage exchanged
    rw [hΦ, hΦ]
    congr 1
    · congr 1
      funext e
      rw [actField_exch]
      unfold unrolled
      congr 2
      funext μ
      change ((walkTo e.1 ((Equiv.swap (0 : Fin 4) 1).symm μ) : ℤ) :
        ZMod (twoLoopTorusSide M₁ K m)) = e.1 (Equiv.swap 0 1 μ)
      rw [Equiv.symm_swap]
      exact congrFun (place_walkTo e.1) (Equiv.swap 0 1 μ)
    · congr 1
      funext e
      unfold unrolled
      change U (place _ (walkTo e.1), e.2) = U e
      rw [place_walkTo]
  rw [e1, expect_image F ℓ M₁ K β m (T := actField exch) (A := actIdx exch)
    (fun p U ↦ by
      have h := rungField_act F ℓ M₁ K β m exch
        (actCellIso exch⁻¹ (idxSite (cube4 (twoLoopTorusSide M₁ K m)) p)) U
      rw [actCellIso_inv_right, exch_inv, actCellIso_idxSite] at h
      exact h) S κ n c] at key
  exact key

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- the scale of the field at the rungs -/
lemma two_scale_eq (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ m : ℕ) :
    2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m
      = 2 * (F.c_R⁻¹ * ((M₁ : ℝ) / ℓ) ^ 4) * 16 ^ m := by
  have h : (twoLoopSpacing ℓ M₁ m)⁻¹ = 2 ^ m * ((M₁ : ℝ) / ℓ) := by
    unfold twoLoopSpacing dyadicConfBase
    rw [inv_div]
    push_cast
    ring
  have h16 : ((2 : ℝ) ^ m) ^ 4 = 16 ^ m := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  unfold canonicalCubeScale
  rw [h, mul_pow, h16]
  ring

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- **THE LOSS OF THE EXCHANGE TENDS TO ZERO**, for words of any length. -/
lemma tendsto_loss (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) {K : ℕ → ℕ}
    (hK : ∀ m, m ≤ K m) {I : Type*} (S : Finset I) (κ : I → ℕ) (c : I → ℝ) :
    Tendsto (fun m ↦ 18 / 5 * (∑ i ∈ S, |c i|
      * (2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ κ i) ^ 2
        * √(2 / 19 * (19 / 160) ^ 2 ^ K m)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * (F.c_R⁻¹ * ((M₁ : ℝ) / ℓ) ^ 4) := ⟨_, rfl⟩
  have e : ∀ m, 18 / 5 * (∑ i ∈ S, |c i|
      * (2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ κ i) ^ 2
        * √(2 / 19 * (19 / 160) ^ 2 ^ K m)
      = ∑ i ∈ S, ∑ j ∈ S, 18 / 5 * |c i| * |c j| * C ^ (κ i + κ j)
        * (((16 : ℝ) ^ (κ i + κ j)) ^ m * √(2 / 19 * (19 / 160) ^ 2 ^ K m)) := by
    intro m
    rw [two_scale_eq, ← hC, sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h : (C * 16 ^ m) ^ κ i * (C * 16 ^ m) ^ κ j
        = C ^ (κ i + κ j) * ((16 : ℝ) ^ (κ i + κ j)) ^ m := by
      rw [← pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm m]
    linear_combination (18 / 5 * |c i| * |c j| * √(2 / 19 * (19 / 160) ^ 2 ^ K m)) * h
  have t : Tendsto (fun m ↦ ∑ i ∈ S, ∑ j ∈ S, 18 / 5 * |c i| * |c j| * C ^ (κ i + κ j)
        * (((16 : ℝ) ^ (κ i + κ j)) ^ m * √(2 / 19 * (19 / 160) ^ 2 ^ K m))) atTop
      (𝓝 (∑ i ∈ S, ∑ j ∈ S, 18 / 5 * |c i| * |c j| * C ^ (κ i + κ j) * 0)) :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      (tendsto_schedule_loss K hK (D := (16 : ℝ) ^ (κ i + κ j)) (by positivity)).const_mul _
  simp only [mul_zero, Finset.sum_const_zero] at t
  exact t.congr fun m ↦ (e m).symm

end Exchange

/-! ## 5. The limits of the correlators -/

section LimitsOfCorrelators

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- **A LIMIT IS INVARIANT UNDER THE MOVES OF THE SPACE.** -/
theorem limit_add (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β : ℕ → ℝ) {k : ℕ} {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop)
    {H : SpacetimeN k → ℝ} (hH : FilterLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β k) U H)
    (v : Spacetime4) {x : SpacetimeN k} (hx : Function.Injective x) :
    H (fun i ↦ x i + v) = H x := by
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have haU : Tendsto (twoLoopSpacing ℓ M₁) U (𝓝 0) := ha0.mono_left hU
  have hcell := tendsto_midpoint ha haU x
  have hv : Tendsto (fun m (_ : Fin k) (μ : Fin 4) ↦
      ((⌊v μ / twoLoopSpacing ℓ M₁ m⌋ : ℤ) : ℝ) * twoLoopSpacing ℓ M₁ m) U
      (𝓝 fun _ ↦ v) := by
    refine tendsto_pi_nhds.mpr fun _ ↦ tendsto_pi_nhds.mpr fun μ ↦ ?_
    have h1 : Tendsto (fun m ↦ v μ - twoLoopSpacing ℓ M₁ m) U (𝓝 (v μ)) := by
      have h := haU.const_sub (v μ)
      rwa [sub_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun m ↦ ?_) fun m ↦ ?_
    · have h2 := Int.lt_floor_add_one (v μ / twoLoopSpacing ℓ M₁ m)
      rw [div_lt_iff₀ (ha m), add_mul, one_mul] at h2
      change v μ - twoLoopSpacing ℓ M₁ m
        ≤ ((⌊v μ / twoLoopSpacing ℓ M₁ m⌋ : ℤ) : ℝ) * twoLoopSpacing ℓ M₁ m
      linarith
    · exact (le_div_iff₀ (ha m)).mp (Int.floor_le _)
  have hmid : Tendsto (fun m ↦ gridMidpointN (twoLoopSpacing ℓ M₁ m) k fun i ↦
      cellIdx (twoLoopSpacing ℓ M₁ m) k x i + fun μ ↦ ⌊v μ / twoLoopSpacing ℓ M₁ m⌋) U
      (𝓝 fun i ↦ x i + v) := by
    refine (hcell.add hv).congr fun m ↦ ?_
    funext i μ
    simp only [gridMidpointN, Pi.add_apply]
    push_cast
    ring
  have h1 := hH _ (fun i j h ↦ hx (add_right_cancel h)) _ hmid
  have h2 := hH x hx _ hcell
  exact tendsto_nhds_unique h1 (h2.congr fun m ↦ (rungCorr_shift F ℓ M₁ K β k m _ _).symm)

/-- **A LIMIT IS INVARIANT UNDER THE SIGNED PERMUTATIONS OF THE AXES.** -/
theorem limit_act (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β : ℕ → ℝ) {k : ℕ} {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop)
    {H : SpacetimeN k → ℝ} (hH : FilterLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β k) U H)
    (g : SignedPerm4) {x : SpacetimeN k} (hx : Function.Injective x) :
    H (fun i ↦ g • x i) = H x := by
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hcell := tendsto_midpoint ha (ha0.mono_left hU) x
  have h1 := hH _ (fun i j h ↦ hx (MulAction.injective g h)) _ (tendsto_midpoint_act g hcell)
  have h2 := hH x hx _ hcell
  exact tendsto_nhds_unique h1 (h2.congr fun m ↦ (rungCorr_act F ℓ M₁ K β k m g _).symm)

omit [T2Space G] [SecondCountableTopology G] in
/-- **A LIMIT IS INVARIANT UNDER THE ORDER OF ITS POINTS.** -/
theorem limit_perm (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β : ℕ → ℝ) {k : ℕ} {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop)
    {H : SpacetimeN k → ℝ} (hH : FilterLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β k) U H)
    (π : Equiv.Perm (Fin k)) {x : SpacetimeN k} (hx : Function.Injective x) :
    H (fun i ↦ x (π i)) = H x := by
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hcell := tendsto_midpoint ha (ha0.mono_left hU) x
  have hp : Tendsto (fun m ↦ gridMidpointN (twoLoopSpacing ℓ M₁ m) k fun i ↦
      cellIdx (twoLoopSpacing ℓ M₁ m) k x (π i)) U (𝓝 fun i ↦ x (π i)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mp hcell (π i)
  have h1 := hH _ (hx.comp π.injective) _ hp
  have h2 := hH x hx _ hcell
  exact tendsto_nhds_unique h1 (h2.congr fun m ↦ (rungCorr_perm F ℓ M₁ K β k m π _).symm)

/-- At no point a limit is one. -/
theorem limit_zero (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β : ℕ → ℝ) {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop)
    {H : SpacetimeN 0 → ℝ} (hH : FilterLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β 0) U H)
    (x : SpacetimeN 0) : H x = 1 := by
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have h2 := hH x (Function.injective_of_subsingleton x) _
    (tendsto_midpoint ha (ha0.mono_left hU) x)
  exact tendsto_nhds_unique h2
    (tendsto_const_nhds.congr fun m ↦ (rungCorr_zero F ℓ M₁ K β m _).symm)

/-- **THE MIRROR OF THE TIME FOR THE LIMITS**: for finitely many words of any lengths, with all
    times positive, and real coefficients. -/
theorem time_mirror_of_limits (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ)
    [NeZero M₁] {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) (β : ℕ → ℝ) {U : Filter ℕ} [U.NeBot]
    (hU : U ≤ atTop) {H : ∀ k, SpacetimeN k → ℝ} {I : Type*} (S : Finset I) (κ : I → ℕ)
    (hH : ∀ i ∈ S, ∀ j ∈ S, FilterLimit (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K β (κ i + κ j)) U (H (κ i + κ j)))
    (w : ∀ i, SpacetimeN (κ i)) (hw : ∀ i ∈ S, Function.Injective (w i))
    (ht : ∀ i ∈ S, ∀ l, 0 < w i l 0) (c : I → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j
      * H (κ i + κ j) (Fin.append (fun l ↦ (reflAxis 0 • w i l : Spacetime4)) (w j)) := by
  obtain ⟨ha, hprod, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have haU : Tendsto (twoLoopSpacing ℓ M₁) U (𝓝 0) := ha0.mono_left hU
  have hcell : ∀ i, Tendsto (fun m ↦ gridMidpointN (twoLoopSpacing ℓ M₁ m) (κ i)
      (cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i))) U (𝓝 (w i)) := fun i ↦
    tendsto_midpoint ha haU (w i)
  have hsum : Tendsto (fun m ↦ ∑ i ∈ S, ∑ j ∈ S, c i * c j
      * rungCorr F ℓ M₁ K β (κ i + κ j) m (Fin.append
        (fun l ↦ actIdx (reflAxis 0) (cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l))
        (cellIdx (twoLoopSpacing ℓ M₁ m) (κ j) (w j)))) U
      (𝓝 (∑ i ∈ S, ∑ j ∈ S, c i * c j
        * H (κ i + κ j) (Fin.append (fun l ↦ (reflAxis 0 • w i l : Spacetime4)) (w j)))) := by
    refine tendsto_finsetSum _ fun i hi ↦ tendsto_finsetSum _ fun j hj ↦ ?_
    refine (hH i hi j hj _ ?_ _ (tendsto_midpoint_append (tendsto_midpoint_act (reflAxis 0)
      (hcell i)) (hcell j))).const_mul _
    refine Fin.append_injective_iff.mpr
      ⟨fun l l' h ↦ hw i hi (MulAction.injective _ h), hw j hj, fun l l' h ↦ ?_⟩
    have h0 := congrFun h 0
    rw [reflAxis_smul, ite_eq_left rfl] at h0
    linarith [ht i hi l, ht j hj l']
  refine ge_of_tendsto hsum ?_
  have hside : Tendsto (fun m ↦ (2 : ℝ) ^ K m * ℓ) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hK).atTop_mul_const hℓ
  have hev : ∀ᶠ m in atTop, ∀ i ∈ S, ∀ l, 0 ≤ cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l 0 ∧
      cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l 0
        < (2 ^ K m * dyadicConfBase M₁ m : ℕ) := by
    refine (Finset.eventually_all S).mpr fun i hi ↦ eventually_all.mpr fun l ↦ ?_
    filter_upwards [hside.eventually_gt_atTop (w i l 0)] with m hm
    refine ⟨Int.floor_nonneg.mpr (div_nonneg (ht i hi l).le (ha m).le), ?_⟩
    rw [cellIdx, Int.floor_lt, div_lt_iff₀ (ha m)]
    push_cast
    rw [mul_assoc, hprod m]
    exact hm
  filter_upwards [hU hev] with m hm
  exact time_mirror_at_rung F ℓ M₁ K β m S κ _ c hm

end LimitsOfCorrelators

section ExchangeOfLimits

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- A coordinate, moved by half of the corner, lies in the corner at all large rungs. -/
lemma eventually_in_corner {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ}
    (hK : ∀ m, m ≤ K m) (w : ℝ) : ∀ᶠ m in atTop,
      1 ≤ ⌊w / twoLoopSpacing ℓ M₁ m⌋ + (2 ^ (K m - 1) * dyadicConfBase M₁ m / 2 : ℕ) ∧
        ⌊w / twoLoopSpacing ℓ M₁ m⌋ + (2 ^ (K m - 1) * dyadicConfBase M₁ m / 2 : ℕ) + 1
          ≤ (2 ^ (K m - 1) * dyadicConfBase M₁ m - 1 : ℕ) := by
  obtain ⟨ha, hprod, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hK1 : Tendsto (fun m ↦ K m - 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.sub_le_sub_right (hK m) 1) (tendsto_sub_atTop_nat 1)
  have hside : Tendsto (fun m ↦ (2 : ℝ) ^ (K m - 1) * ℓ) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hK1).atTop_mul_const hℓ
  filter_upwards [hside.eventually_ge_atTop (2 * |w| + 1),
    ha0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with m h1 h2
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (K m - 1) * dyadicConfBase M₁ m := ⟨_, rfl⟩
  have ham := ha m
  have hqa : (q : ℝ) * twoLoopSpacing ℓ M₁ m = 2 ^ (K m - 1) * ℓ := by
    rw [hq]
    push_cast
    rw [mul_assoc, hprod m]
  have hq1 : 2 * |w / twoLoopSpacing ℓ M₁ m| + 10 ≤ q := by
    rw [abs_div, abs_of_pos ham, ← mul_div_assoc, div_add' _ _ _ ham.ne', div_le_iff₀ ham, hqa]
    linarith
  rw [← hq]
  obtain ⟨y, hy⟩ : ∃ y, y = w / twoLoopSpacing ℓ M₁ m := ⟨_, rfl⟩
  rw [← hy] at hq1 ⊢
  have f1 := Int.floor_le y
  have f2 := Int.lt_floor_add_one y
  have a1 := neg_abs_le y
  have a2 := le_abs_self y
  have hq10 : 10 ≤ q := by
    have : (10 : ℝ) ≤ q := by linarith [abs_nonneg y]
    exact_mod_cast this
  obtain ⟨p, hp⟩ : ∃ p, p = q / 2 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = q - 1 := ⟨_, rfl⟩
  rw [← hp, ← hu]
  have hs1 : (2 : ℝ) * p ≤ q := by exact_mod_cast (by omega : 2 * p ≤ q)
  have hs2 : (q : ℝ) ≤ 2 * p + 1 := by exact_mod_cast (by omega : q ≤ 2 * p + 1)
  have hc : (u : ℝ) + 1 = q := by exact_mod_cast (by omega : u + 1 = q)
  constructor
  · have : (1 : ℝ) ≤ (⌊y⌋ : ℝ) + p := by linarith
    exact_mod_cast this
  · have : (⌊y⌋ : ℝ) + p + 1 ≤ (u : ℝ) := by linarith
    exact_mod_cast this

lemma eventually_ahead {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] {w w' : ℝ} (h : w' < w) :
    ∀ᶠ m in atTop, ⌊w' / twoLoopSpacing ℓ M₁ m⌋ + 3 ≤ ⌊w / twoLoopSpacing ℓ M₁ m⌋ := by
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  filter_upwards [ha0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < (w - w') / 4))] with m hm
  have ham := ha m
  have h1 : 4 ≤ w / twoLoopSpacing ℓ M₁ m - w' / twoLoopSpacing ℓ M₁ m := by
    rw [← sub_div, le_div_iff₀ ham]
    linarith
  have f1 := Int.floor_le (w' / twoLoopSpacing ℓ M₁ m)
  have f2 := Int.lt_floor_add_one (w / twoLoopSpacing ℓ M₁ m)
  have h2 : ((⌊w' / twoLoopSpacing ℓ M₁ m⌋ + 3 : ℤ) : ℝ) < (⌊w / twoLoopSpacing ℓ M₁ m⌋ : ℝ) := by
    push_cast
    linarith
  exact (Int.cast_lt.mp h2).le

/-- **THE MIRROR OF THE EXCHANGE FOR THE LIMITS**, along a cold schedule: for finitely many words
    of any lengths, with the time ahead of the first axis at every point, and real
    coefficients. -/
theorem exchange_mirror_of_limits (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ}
    [NeZero M₁] {b : ℝ} {e : ℕ → ℝ} (hcs : SignedWilsonIntervals4D.ColdSchedule F M₁ b e)
    {K : ℕ → ℕ} (hK : ∀ m, m ≤ K m) {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop)
    {H : ∀ k, SpacetimeN k → ℝ} {I : Type*} (S : Finset I) (κ : I → ℕ)
    (hH : ∀ i ∈ S, ∀ j ∈ S, FilterLimit (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) (κ i + κ j)) U (H (κ i + κ j)))
    (w : ∀ i, SpacetimeN (κ i)) (hw : ∀ i ∈ S, Function.Injective (w i))
    (ht : ∀ i ∈ S, ∀ l, w i l 1 < w i l 0) (c : I → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j
      * H (κ i + κ j) (Fin.append (fun l ↦ (exch • w i l : Spacetime4)) (w j)) := by
  obtain ⟨β, hβ⟩ : ∃ β, β = faithfulTwoLoopBetaSchedule F b e := ⟨_, rfl⟩
  rw [← hβ] at hH
  obtain ⟨ha, hprod, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have haU : Tendsto (twoLoopSpacing ℓ M₁) U (𝓝 0) := ha0.mono_left hU
  have hcell : ∀ i, Tendsto (fun m ↦ gridMidpointN (twoLoopSpacing ℓ M₁ m) (κ i)
      (cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i))) U (𝓝 (w i)) := fun i ↦
    tendsto_midpoint ha haU (w i)
  have hsum : Tendsto (fun m ↦ ∑ i ∈ S, ∑ j ∈ S, c i * c j
      * rungCorr F ℓ M₁ K β (κ i + κ j) m (Fin.append
        (fun l ↦ actIdx exch (cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l))
        (cellIdx (twoLoopSpacing ℓ M₁ m) (κ j) (w j)))) U
      (𝓝 (∑ i ∈ S, ∑ j ∈ S, c i * c j
        * H (κ i + κ j) (Fin.append (fun l ↦ (exch • w i l : Spacetime4)) (w j)))) := by
    refine tendsto_finsetSum _ fun i hi ↦ tendsto_finsetSum _ fun j hj ↦ ?_
    refine (hH i hi j hj _ ?_ _ (tendsto_midpoint_append (tendsto_midpoint_act exch
      (hcell i)) (hcell j))).const_mul _
    refine Fin.append_injective_iff.mpr
      ⟨fun l l' h ↦ hw i hi (MulAction.injective _ h), hw j hj, fun l l' h ↦ ?_⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rw [exch_smul, Equiv.swap_apply_left] at h0
    rw [exch_smul, Equiv.swap_apply_right] at h1
    linarith [ht i hi l, ht j hj l']
  have hloss : Tendsto (fun m ↦ -(18 / 5 * (∑ i ∈ S, |c i|
      * (2 * canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) ^ κ i) ^ 2
        * √(2 / 19 * (19 / 160) ^ 2 ^ K m))) U (𝓝 0) := by
    have h := ((tendsto_loss F ℓ M₁ hK S κ c).mono_left hU).neg
    rwa [neg_zero] at h
  refine le_of_tendsto_of_tendsto hloss hsum ?_
  have hev : ∀ᶠ m in atTop, ∀ i ∈ S, ∀ l, (∀ ν,
      1 ≤ cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l ν
          + (2 ^ (K m - 1) * dyadicConfBase M₁ m / 2 : ℕ) ∧
        cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l ν
          + (2 ^ (K m - 1) * dyadicConfBase M₁ m / 2 : ℕ) + 1
          ≤ (2 ^ (K m - 1) * dyadicConfBase M₁ m - 1 : ℕ)) ∧
      cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l 1 + 3
        ≤ cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l 0 :=
    (Finset.eventually_all S).mpr fun i hi ↦ eventually_all.mpr fun l ↦
      (eventually_all.mpr fun ν ↦ eventually_in_corner hℓ M₁ hK (w i l ν)).and
        (eventually_ahead hℓ M₁ (ht i hi l))
  filter_upwards [hU hev, hU (eventually_ge_atTop 1)] with m hm hm1
  have hq : 0 < 2 ^ (K m - 1) * dyadicConfBase M₁ m :=
    Nat.mul_pos (Nat.two_pow_pos _) (dyadicConfBase_pos (NeZero.pos M₁) m)
  have h1 := exchange_mirror_at_rung F ℓ hcs K m (hm1.trans (hK m))
    (r := 2 ^ (K m - 1) * dyadicConfBase M₁ m - 1) (by omega) S κ
    (fun i l ↦ cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l
      + fun _ ↦ ((2 ^ (K m - 1) * dyadicConfBase M₁ m / 2 : ℕ) : ℤ)) c fun i hi l ↦
      ⟨fun ν ↦ (hm i hi l).1 ν, by
        have h := (hm i hi l).2
        simp only [Pi.add_apply]
        linarith⟩
  rw [← hβ] at h1
  refine h1.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [← rungCorr_shift F ℓ M₁ K β (κ i + κ j) m
    (fun _ ↦ ((2 ^ (K m - 1) * dyadicConfBase M₁ m / 2 : ℕ) : ℤ))
    (Fin.append (fun l ↦ actIdx exch (cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l))
      (cellIdx (twoLoopSpacing ℓ M₁ m) (κ j) (w j)))]
  congr 1
  funext l
  induction l using Fin.addCases with
  | left l =>
    rw [Fin.append_left, Fin.append_left]
    rfl
  | right l => rw [Fin.append_right, Fin.append_right]

end ExchangeOfLimits

end

end Aperanton.LimitsHaveTwoMirrors4D
