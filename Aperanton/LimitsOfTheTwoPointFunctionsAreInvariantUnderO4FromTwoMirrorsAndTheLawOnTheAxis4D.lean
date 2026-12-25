/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.O4InvarianceOfAFunctionOfOneSeparationFromItsPositivityInTwoMirrors4D
import Aperanton.LimitsOfTheCorrelatorsHaveTwoMirrorsAndTheSymmetriesOfTheLattice4D
import Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

/-!
# The limits of the two-point functions of the rungs are invariant under `O(4)`
(`Aperanton.LimitsOfTheTwoPointFunctionsAreInvariantUnderO4FromTwoMirrorsAndTheLawOnTheAxis4D`)

Every limit of the two-point functions of the rescaled cube field along the rungs is unchanged by
every element of `O(4)`: along a cold schedule, on tori with `m ≤ K m`, from the moment bounds of
the centred annulus mean of the cell field (the first clause of the second premise) and the
coarse law at short distances (its third clause). No modulus of the two-point functions on the
shells is asked for the invariance of the limits; the modulus is asked for the kernel clause
alone.

## What it proves

1. **A limit is continuous, with no modulus** (`continuousAt_of_filterLimit`). At every number of
   points: a limit along a filter of the rungs, in the sense of `FilterLimit`, is continuous at
   every configuration of pairwise distinct points.
2. **A limit at two points is a function of the separation** (`sepFun`, `limit_eq_sepFun`):
   `H ![u, v] = sepFun H (v - u)` for `u ≠ v`, with `sepFun H v = H ![0, v]`.
3. **The clauses of the function of the separation** (`sepFun_perm`, `sepFun_flip`,
   `sepFun_timePos`, `sepFun_diagPos`, `sepFun_continuousAt`): it is unchanged by the
   permutations and the changes of sign of the axes, positive in the mirror of the time when
   `K m` tends to infinity, positive in the mirror of the exchange along a cold schedule with
   `m ≤ K m`, and continuous away from the origin.
4. **The bound of a limit** (`abs_limit_le_of_offDiag_bound`, `abs_sepFun_le`). At every number of
   points: a limit at a configuration of the shell of the separation `δ` is at most the bound of
   the rungs off the diagonal at `δ / 2`.
5. **The bound on the axis** (`near_axis`, `le_of_axis_law`, `sepFun_axis_le`). From the law of the
   two-point functions near the axis of the time with the constant `c ≥ 0`:
   `sepFun H ![r, 0, 0, 0] ≤ ((log 2)⁻² + 256 c) r⁻⁸` for `0 < r ≤ min r₀ (1/2)`.
6. **The invariance** (`twoMirrorPositive_sepFun`, `filterLimit_two_o4_invariant`,
   `invariantLimits_two`). The function of the separation satisfies `TwoMirrorPositive` of root
   2538; so `H (o4EquivN 2 Q x) = H x` at every configuration of two distinct points, and
   `InvariantLimits` of root 2507 holds at two points.
7. **From the clauses of the second premise** (`lib_bound_two_le`,
   `two_point_clause_of_annulus_orders_and_coarse_law`). From a cold schedule, `m ≤ K m`, the
   moment bounds of the annulus and the coarse law: `InvariantLimits` at two points; and, with
   a common modulus of the two-point functions on the shells (`ShellModulus`), the clause
   `KernelClause` at two points.

## From which hypotheses

`ColdSchedule F M₁ b e` and `m ≤ K m` (for the mirror of the exchange); `0 < ℓ`; the moment bounds
of the centred annulus mean with `1 ≤ C_ann`, `0 < δ_uv ≤ 1`, in the form of the first conjunct of
`CoverAnnulusOrdersLayer2AHyp` (root 2371); the coarse law in the form of its third conjunct, with
a compact connected simple Lie group structure `L` for its constant. In statements 1 to 6 the two
clauses enter in the forms the library derives from them: a bound of the correlators off the
diagonal on the balls of a quarter of the side of the torus, and the law of the two-point
functions of the fine lattice near the axis. `ShellModulus` at two points is a hypothesis of the
kernel clause in statement 7 and of nothing else.

## The constants at the values the hypotheses force

The conclusions hold no constant. On the way: the bound of the library off the diagonal at two
points is `C_lin² 2! (1 + δ⁻¹¹)` with `C_lin = 2 · 24⁴ C_ann (1 + δ_uv⁻⁷)`, at least `1327104`; it
is carried to `8192 C_lin² (1 + |v|⁻¹²)`, the power twelve of the inverse distance, above the bar
of the eighth power: for that reason the eighth power is taken on the axis from the coarse law,
with the constant `(log 2)⁻² + 256 c`, about `2.08 + 256 c`, at `r ≤ 1/2`, and root 2538 carries
it to every direction.

## The controls

`InvariantLimits` speaks of the limits that exist: with no bound and no modulus on the shells
there may be none, and the statement is then empty; the kernel clause takes the modulus as a
hypothesis for that reason. `atTwo H` is `H` at two points and zero at every other number of
points: the two mirrors of root 2539 are read at words of one point, where they ask the limit at
`1 + 1` points alone. The forged claim offers the value of a limit at the doubled configuration.

## The field it works towards

The midpoint clause of the second premise at two points: the second conjunct of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), which is `TestFreeOffDiagMidpointHyp`, by
`testFreeOffDiagMidpoint_iff_kernelClause` of root 2493 the clause `KernelClause` at every number
`k ≥ 2` of points; this module gives it at `k = 2` from the other clauses of the premise, the
cold schedule and the modulus at two points.

## The row

Root 2507 proves that the kernel clause at one number of points is the invariance of the limits,
with a bound and a modulus on the shells. Root 2539 proves the symmetries of the lattice and the
two mirrors for the limits at every number of points. Root 2538 proves the invariance under
`O(4)` of a function of one separation with two mirrors and the bound of the eighth power. The
library carries the moment bounds to a bound off the diagonal
(`faithful_rescaled_hoffB_linear_factorial_of_simple`) and the coarse law to the law of the fine
lattice near the axis (`iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2`). Here they are
joined at two points. Root 2568 proves the invariance of the limits at every number of points
from a product bound of the correlators at every number of points from two on and a common
modulus on the shells (`invariantLimits_of_productBound`); here, at two points, neither a product
bound nor a modulus is a hypothesis of the invariance: the bound of the eighth power comes from
the first and the third clause of the premise.

## The proofs

The continuity: if a limit were not continuous at `x`, there would be configurations `y j` that
tend to `x` with values away from the value at `x`; at every rung take the greatest index `j`,
at most the rung, whose cells carry the rung function near the value at `y j`; the midpoints of
those cells tend to `x`, so the rung function at them tends to the value at `x`: a contradiction.
The function of the separation: the invariance of a limit under the moves of the space. Its
symmetries: `limit_act` of root 2539 at the permutations and the reflections of the axes. Its
positivities: the two mirrors of root 2539 at words of one point, for the family `atTwo H`. The
bounds: the cells of a configuration are on the shell of half the separation at all large rungs,
where the rung function is the site correlator at the midpoint; the bounds pass to the limit.
On the axis: at the midpoints of the cells of `(0, (r, 0, 0, 0))` the law gives the rung function
within `(r⁸ log² (1/r))⁻¹` of `twoPointRadialAF c ρ` with `ρ ≥ r / 2`.

## The names it supplies

`exists_greatest_index`, `continuousAt_of_filterLimit`, `atTwo`, `atTwo_two`, `append_one_one`,
`atTwo_append`, `sepFun`, `injective_pair`, `continuous_pair_zero`, `limit_eq_sepFun`,
`sepFun_perm`, `sepFun_flip`, `sepFun_timePos`, `sepFun_diagPos`, `sepFun_continuousAt`,
`abs_limit_le_of_offDiag_bound`, `abs_sepFun_le`, `near_axis`, `le_of_axis_law`,
`sepFun_axis_le`, `twoMirrorPositive_sepFun`, `filterLimit_two_o4_invariant`,
`invariantLimits_two`, `zpow_neg_eleven`, `inv_pow_eleven_le`, `lib_bound_two_le`,
`two_point_clause_of_annulus_orders_and_coarse_law`.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology

namespace Aperanton.TwoPointLimitsRound4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs (Spacetime4 SpacetimeN o4EquivN IsCompactConnectedSimpleLieGroup)
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.ClayMillenniumSpec4D (euclidNormSq4 euclidNormSq4_eq euclidNormSq4_nonneg
  euclidNormSq4_neg euclidNormSq4_eq_zero_iff)
open Aperanton.ContinuumO4Restoration4D (plaqCubeCellField)
open Aperanton.CompactSimpleGaugeData4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D (gridMidpointN)
open Aperanton.MidpointClauseAtALogarithmicResolution4D
open Aperanton.MidpointClauseFromTheLimits4D
open Aperanton.LimitsHaveTwoMirrors4D (FilterLimit filterLimit_of_cellLimit tendsto_midpoint
  eventually_onShell limit_add limit_act time_mirror_of_limits exchange_mirror_of_limits exch
  exch_smul)
open Aperanton.GroundedYangMillsSimplyConnected4D (faithfulTwoLoopBetaSchedule)
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.ClayCompleteJaffeWittenTarget4D (euclidNorm4)
open Aperanton.UVShortDistanceAFAndAnnulus4D (twoPointRadialAF cAFCube iterCoarseSiteCorr)
open Aperanton.UVCompositeOperatorLocalization4D (annulusCondCentred
  faithful_rescaled_hoffB_linear_factorial_of_simple)
open Aperanton.PerturbativeUVDriftCone4D (kappaBanachUV)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVOctaveScales4D (uvCoarseSide)
open Aperanton.SimpleLieSharpRateAndE8Group4D (simpleLieDim)
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
  (iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2)
open Aperanton.TwoPointFromTwoMirrors4D (PermInvariant FlipInvariant TimePositive DiagPositive
  TwoMirrorPositive twoMirrorPositive_of_axis_bound o4_invariant_of_two_mirrors vec4_congr
  vec4_eta mulVec_ne_zero)

noncomputable section

/-! ## A limit is continuous, with no modulus -/

section Continuity

/-- The greatest index that holds at each rung: for a property of an index and a rung that holds
at indices at most the rung alone, an index at every rung that holds wherever some index holds
and is at least every index that holds. -/
theorem exists_greatest_index (P : ℕ → ℕ → Prop) (hP : ∀ j m, P j m → j ≤ m) :
    ∃ J : ℕ → ℕ, ∀ j m, P j m → P (J m) m ∧ j ≤ J m := by
  classical
  refine ⟨fun m ↦ Nat.findGreatest (fun j ↦ P j m) m, fun j m h ↦ ?_⟩
  exact ⟨Nat.findGreatest_spec (P := fun j ↦ P j m) (hP j m h) h,
    Nat.le_findGreatest (P := fun j ↦ P j m) (hP j m h) h⟩

/-- **A LIMIT IS CONTINUOUS AT EVERY CONFIGURATION OF PAIRWISE DISTINCT POINTS, WITH NO MODULUS.**
The convergence along all cells whose midpoints tend to a configuration is a continuous
convergence. -/
theorem continuousAt_of_filterLimit {k : ℕ} {a : ℕ → ℝ} (ha : ∀ m, 0 < a m)
    (ha0 : Tendsto a atTop (𝓝 0)) {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ} {U : Filter ℕ} [U.NeBot]
    (hU : U ≤ atTop) {H : SpacetimeN k → ℝ} (hH : FilterLimit a S U H) {x : SpacetimeN k}
    (hx : Function.Injective x) : ContinuousAt H x := by
  have haU : Tendsto a U (𝓝 0) := ha0.mono_left hU
  obtain ⟨δ, _, hδ, -, hxδ, -⟩ := exists_shell_of_injective hx
  by_contra hcon
  rw [Metric.continuousAt_iff] at hcon
  push Not at hcon
  obtain ⟨ε, hε, hbad⟩ := hcon
  have hpos : ∀ j : ℕ, 0 < min (δ / 8) (1 / ((j : ℝ) + 1)) := fun j ↦
    lt_min (by positivity) (by positivity)
  choose y hy using fun j : ℕ ↦ hbad (min (δ / 8) (1 / ((j : ℝ) + 1))) (hpos j)
  have hyinj : ∀ j, Function.Injective (y j) := fun j ↦ by
    have h1 : ‖y j - x‖ ≤ δ / 8 := by
      rw [← dist_eq_norm]
      exact ((hy j).1.trans_le (min_le_left _ _)).le
    exact injective_of_mem_offDiagShell4D (half_pos hδ)
      (mem_offDiagShell4D_half_of_near (by positivity) (by linarith) hxδ h1)
  have hlimy : ∀ j, Tendsto (fun m ↦ S m (cellIdx (a m) k (y j))) U (𝓝 (H (y j))) := fun j ↦
    hH (y j) (hyinj j) _ (tendsto_midpoint ha haU (y j))
  have hAU : ∀ j : ℕ, ∀ᶠ m in U,
      j ≤ m ∧ dist (S m (cellIdx (a m) k (y j))) (H (y j)) < ε / 2 := fun j ↦
    ((eventually_ge_atTop j).filter_mono hU).and
      (Metric.tendsto_nhds.mp (hlimy j) (ε / 2) (half_pos hε))
  obtain ⟨J, hJ⟩ := exists_greatest_index
    (fun j m ↦ j ≤ m ∧ dist (S m (cellIdx (a m) k (y j))) (H (y j)) < ε / 2)
    fun _ _ h ↦ h.1
  have hmid : Tendsto (fun m ↦ gridMidpointN (a m) k (cellIdx (a m) k (y (J m)))) U
      (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨j₀, hj₀⟩ := exists_nat_one_div_lt (half_pos hη)
    filter_upwards [hAU j₀, haU.eventually (gt_mem_nhds hη)] with m hm1 hm2
    have h1 : j₀ ≤ J m := (hJ j₀ m hm1).2
    have h2 : dist (y (J m)) x < 1 / ((J m : ℝ) + 1) :=
      (hy (J m)).1.trans_le (min_le_right _ _)
    have h3 : 1 / ((J m : ℝ) + 1) ≤ 1 / ((j₀ : ℝ) + 1) := by
      have h4 : (j₀ : ℝ) ≤ (J m : ℝ) := Nat.cast_le.mpr h1
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h5 : dist (gridMidpointN (a m) k (cellIdx (a m) k (y (J m)))) (y (J m)) ≤ a m / 2 := by
      rw [dist_eq_norm]
      exact norm_midpoint_cell_sub_le (ha m) (y (J m))
    have h6 := dist_triangle (gridMidpointN (a m) k (cellIdx (a m) k (y (J m)))) (y (J m)) x
    linarith
  have hnear : ∀ᶠ m in U, dist (S m (cellIdx (a m) k (y (J m)))) (H x) < ε / 2 :=
    Metric.tendsto_nhds.mp (hH x hx _ hmid) (ε / 2) (half_pos hε)
  obtain ⟨m, hm1, hm2⟩ := (hnear.and (hAU 0)).exists
  have h5 : dist (S m (cellIdx (a m) k (y (J m)))) (H (y (J m))) < ε / 2 := (hJ 0 m hm2).1.2
  have h6 : ε ≤ dist (H (y (J m))) (H x) := (hy (J m)).2
  have h7 := dist_triangle (H (y (J m))) (S m (cellIdx (a m) k (y (J m)))) (H x)
  have h8 := dist_comm (H (y (J m))) (S m (cellIdx (a m) k (y (J m))))
  linarith

end Continuity

/-! ## Two points -/

section TwoPoints

/-- The family of functions of the lists of points that is a given function at two points and
zero at every other number of points. -/
def atTwo (H : SpacetimeN 2 → ℝ) : ∀ k, SpacetimeN k → ℝ :=
  fun k x ↦ if h : k = 2 then H (fun i ↦ x (Fin.cast h.symm i)) else 0

theorem atTwo_two (H : SpacetimeN 2 → ℝ) : atTwo H 2 = H := by
  funext x
  change (if h : (2 : ℕ) = 2 then H (fun i ↦ x (Fin.cast h.symm i)) else 0) = H x
  rw [dite_eq_left rfl]
  rfl

/-- Two words of one point, one after the other, are a pair. -/
theorem append_one_one (u v : Spacetime4) :
    (Fin.append (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v) : Fin (1 + 1) → Spacetime4) =
      ![u, v] := by
  funext i
  refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) i
  · rw [Fin.append_left]
    fin_cases l
    rfl
  · rw [Fin.append_right]
    fin_cases l
    rfl

theorem atTwo_append (H : SpacetimeN 2 → ℝ) (u v : Spacetime4) :
    atTwo H (1 + 1) (Fin.append (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v)) = H ![u, v] := by
  rw [append_one_one]
  exact congrFun (atTwo_two H) ![u, v]

/-- **THE FUNCTION OF THE SEPARATION** of a function of two points: its value at the origin and
the separation. -/
def sepFun (H : SpacetimeN 2 → ℝ) (v : Spacetime4) : ℝ := H ![0, v]

theorem injective_pair {u v : Spacetime4} (h : u ≠ v) :
    Function.Injective (![u, v] : SpacetimeN 2) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h
  · exact absurd hij.symm h
  · rfl

theorem continuous_pair_zero : Continuous fun w : Spacetime4 ↦ (![0, w] : SpacetimeN 2) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact (continuous_const : Continuous fun _ : Spacetime4 ↦ (0 : Spacetime4))
  · exact (continuous_id : Continuous fun w : Spacetime4 ↦ w)

end TwoPoints

/-! ## The clauses of the function of the separation -/

section Clauses

variable {G : Type} {d : ℕ}

/-- **A LIMIT AT TWO POINTS IS A FUNCTION OF THE SEPARATION.** -/
theorem limit_eq_sepFun [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β : ℕ → ℝ) {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop) {H : SpacetimeN 2 → ℝ}
    (hH : FilterLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β 2) U H) {u v : Spacetime4}
    (h : u ≠ v) : H ![u, v] = sepFun H (v - u) := by
  have h1 := limit_add F hℓ M₁ K β hU hH (-u) (injective_pair h)
  have e : (fun i ↦ (![u, v] : SpacetimeN 2) i + -u) = ![0, v - u] := by
    funext i
    fin_cases i
    · exact add_neg_cancel u
    · exact (sub_eq_add_neg v u).symm
  exact ((congrArg H e).symm.trans h1).symm

/-- Unchanged by the permutations of the four axes. -/
theorem sepFun_perm [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β : ℕ → ℝ) {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop) {H : SpacetimeN 2 → ℝ}
    (hH : FilterLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β 2) U H) :
    PermInvariant (sepFun H) := by
  intro σ v
  by_cases hv : v = 0
  · subst hv
    rfl
  · have h1 := limit_act F hℓ M₁ K β hU hH (ofPerm σ) (injective_pair (Ne.symm hv))
    have e : (fun i ↦ (ofPerm σ • (![0, v] : SpacetimeN 2) i : Spacetime4)) =
        ![0, fun μ ↦ v (σ μ)] := by
      funext i
      fin_cases i
      · funext μ
        exact ofPerm_smul σ 0 μ
      · funext μ
        exact ofPerm_smul σ v μ
    exact (congrArg H e).symm.trans h1

/-- Unchanged by the change of the sign of one axis. -/
theorem sepFun_flip [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β : ℕ → ℝ) {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop) {H : SpacetimeN 2 → ℝ}
    (hH : FilterLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β 2) U H) :
    FlipInvariant (sepFun H) := by
  intro μ v
  by_cases hv : v = 0
  · subst hv
    refine congrArg (sepFun H) (funext fun ν ↦ ?_)
    by_cases h : ν = μ
    · rw [ite_eq_left h]
      exact neg_zero
    · rw [ite_eq_right h]
  · have h1 := limit_act F hℓ M₁ K β hU hH (reflAxis μ) (injective_pair (Ne.symm hv))
    have e : (fun i ↦ (reflAxis μ • (![0, v] : SpacetimeN 2) i : Spacetime4)) =
        ![0, fun ν ↦ if ν = μ then -(v ν) else v ν] := by
      funext i
      fin_cases i
      · funext ν
        have h2 := reflAxis_smul μ (0 : Spacetime4) ν
        by_cases h : ν = μ
        · rw [ite_eq_left h] at h2
          exact h2.trans neg_zero
        · rw [ite_eq_right h] at h2
          exact h2
      · funext ν
        exact reflAxis_smul μ v ν
    exact (congrArg H e).symm.trans h1

/-- **POSITIVE IN THE MIRROR OF THE TIME**, on tori whose exponents tend to infinity, at any
couplings. -/
theorem sepFun_timePos [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) (β : ℕ → ℝ) {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop)
    {H : SpacetimeN 2 → ℝ}
    (hH : FilterLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β 2) U H) :
    TimePositive (sepFun H) := by
  intro n p c hp
  have hH2 : FilterLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β (1 + 1)) U
      (atTwo H (1 + 1)) := by
    have e : atTwo H (1 + 1) = H := atTwo_two H
    rw [e]
    exact hH
  have h := time_mirror_of_limits F hℓ M₁ hK β hU (H := atTwo H)
    (Finset.univ : Finset (Fin n)) (fun _ ↦ 1) (fun _ _ _ _ ↦ hH2)
    (fun i _ ↦ p i) (fun _ _ ↦ Function.injective_of_subsingleton _) (fun i _ _ ↦ hp i) c
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  have hne : (reflAxis 0 • p i : Spacetime4) ≠ p j := by
    intro e
    have e0 := congrFun e 0
    rw [reflAxis_smul, ite_eq_left rfl] at e0
    linarith [hp i, hp j]
  have e1 := atTwo_append H (reflAxis 0 • p i : Spacetime4) (p j)
  have e2 := limit_eq_sepFun F hℓ M₁ K β hU hH hne
  have e3 : p j - (reflAxis 0 • p i : Spacetime4) =
      ![p j 0 + p i 0, p j 1 - p i 1, p j 2 - p i 2, p j 3 - p i 3] := by
    refine (vec4_eta _).trans (vec4_congr ?_ ?_ ?_ ?_)
    · rw [Pi.sub_apply, reflAxis_smul, ite_eq_left rfl]
      ring
    · rw [Pi.sub_apply, reflAxis_smul, ite_eq_right (by decide)]
    · rw [Pi.sub_apply, reflAxis_smul, ite_eq_right (by decide)]
    · rw [Pi.sub_apply, reflAxis_smul, ite_eq_right (by decide)]
  exact congrArg (fun t ↦ c i * c j * t) (e1.trans (e2.trans (congrArg (sepFun H) e3)))

/-- **POSITIVE IN THE MIRROR OF THE EXCHANGE** of the time and the first length, along a cold
schedule on tori with `m ≤ K m`. -/
theorem sepFun_diagPos [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {b : ℝ}
    {e : ℕ → ℝ} (hcs : SignedWilsonIntervals4D.ColdSchedule F M₁ b e) {K : ℕ → ℕ}
    (hK : ∀ m, m ≤ K m) {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop) {H : SpacetimeN 2 → ℝ}
    (hH : FilterLimit (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) 2) U H) :
    DiagPositive (sepFun H) := by
  intro n p c hp
  have hH2 : FilterLimit (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) (1 + 1)) U
      (atTwo H (1 + 1)) := by
    have e' : atTwo H (1 + 1) = H := atTwo_two H
    rw [e']
    exact hH
  have h := exchange_mirror_of_limits F hℓ hcs hK hU (H := atTwo H)
    (Finset.univ : Finset (Fin n)) (fun _ ↦ 1) (fun _ _ _ _ ↦ hH2)
    (fun i _ ↦ p i) (fun _ _ ↦ Function.injective_of_subsingleton _) (fun i _ _ ↦ hp i) c
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  have hne : (exch • p i : Spacetime4) ≠ p j := by
    intro e'
    have e0 := congrFun e' 0
    have e1 := congrFun e' 1
    rw [exch_smul, Equiv.swap_apply_left] at e0
    rw [exch_smul, Equiv.swap_apply_right] at e1
    linarith [hp i, hp j]
  have e1 := atTwo_append H (exch • p i : Spacetime4) (p j)
  have e2 := limit_eq_sepFun F hℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) hU hH hne
  have e3 : p j - (exch • p i : Spacetime4) =
      ![p j 0 - p i 1, p j 1 - p i 0, p j 2 - p i 2, p j 3 - p i 3] := by
    refine (vec4_eta _).trans (vec4_congr ?_ ?_ ?_ ?_)
    · rw [Pi.sub_apply, exch_smul, Equiv.swap_apply_left]
    · rw [Pi.sub_apply, exch_smul, Equiv.swap_apply_right]
    · rw [Pi.sub_apply, exch_smul, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    · rw [Pi.sub_apply, exch_smul, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  exact congrArg (fun t ↦ c i * c j * t) (e1.trans (e2.trans (congrArg (sepFun H) e3)))

/-- Continuous away from the origin, with no modulus. -/
theorem sepFun_continuousAt [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β : ℕ → ℝ) {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop) {H : SpacetimeN 2 → ℝ}
    (hH : FilterLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β 2) U H) {v : Spacetime4}
    (hv : v ≠ 0) : ContinuousAt (sepFun H) v := by
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have h1 : ContinuousAt H (![0, v] : SpacetimeN 2) :=
    continuousAt_of_filterLimit ha ha0 hU hH (injective_pair (Ne.symm hv))
  exact ContinuousAt.comp (f := fun w : Spacetime4 ↦ (![0, w] : SpacetimeN 2)) h1
    continuous_pair_zero.continuousAt

end Clauses

/-! ## The bounds of a limit -/

section Bounds

variable {G : Type} {d : ℕ}

/-- **A LIMIT HAS THE BOUND OF THE RUNGS OFF THE DIAGONAL**, at half the separation, at every
number of points. -/
theorem abs_limit_le_of_offDiag_bound {k : ℕ} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) (β : ℕ → ℝ) {B : ℝ → ℝ}
    (hoff : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) →
      |siteCorr F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m))
        (twoLoopSpacing ℓ M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) (β m)
          (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ B δ)
    {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop) {H : SpacetimeN k → ℝ}
    (hH : FilterLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β k) U H) {δ : ℝ} (hδ : 0 < δ)
    {x : SpacetimeN k} (hx : x ∈ offDiagShell4D k δ) : |H x| ≤ B (δ / 2) := by
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have haU : Tendsto (twoLoopSpacing ℓ M₁) U (𝓝 0) := ha0.mono_left hU
  have hinj := injective_of_mem_offDiagShell4D hδ hx
  obtain ⟨_, R, -, hR, -, hxR⟩ := exists_shell_of_injective hinj
  have hcell := tendsto_midpoint ha haU x
  have hsh := eventually_onShell hδ hR hx hxR hcell
  have hlim := hH x hinj _ hcell
  have hside := (twoLoopTorusSide_physical_ir hℓ (NeZero.pos M₁) hK).2
  have hev : ∀ᶠ m in U,
      |rungCorr F ℓ M₁ K β k m (cellIdx (twoLoopSpacing ℓ M₁ m) k x)| ≤ B (δ / 2) := by
    filter_upwards [hsh, (hoff (half_pos hδ)).filter_mono hU,
      (hside.eventually (eventually_ge_atTop (4 * (R + 1)))).filter_mono hU] with m h1 h2 h3
    have h4 := h2 (gridMidpointN (twoLoopSpacing ℓ M₁ m) k
      (cellIdx (twoLoopSpacing ℓ M₁ m) k x)) h1.1 fun i ↦
      (h1.2 i).trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    unfold siteCorr at h4
    rw [cellIdx_midpoint (ha m) (cellIdx (twoLoopSpacing ℓ M₁ m) k x)] at h4
    exact h4
  exact le_of_tendsto hlim.abs hev

/-- The bound of the function of the separation of a limit of the two-point functions, by a power
of the inverse distance. -/
theorem abs_sepFun_le [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) (β : ℕ → ℝ) {B : ℝ → ℝ}
    (hoff : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ,
      y ∈ ballN 2 ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) →
      |siteCorr F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m))
        (twoLoopSpacing ℓ M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) (β m)
          (cube4 (twoLoopTorusSide M₁ K m))) 2 y| ≤ B δ)
    {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop) {H : SpacetimeN 2 → ℝ}
    (hH : FilterLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β 2) U H) {C₁ : ℝ} {N : ℕ}
    (hB : ∀ δ : ℝ, 0 < δ → B (δ / 2) ≤ C₁ * (1 + ((δ ^ 2) ^ N)⁻¹)) {v : Spacetime4}
    (hv : v ≠ 0) : |sepFun H v| ≤ C₁ * (1 + ((∑ μ, v μ ^ 2) ^ N)⁻¹) := by
  have hs : 0 < ∑ μ, v μ ^ 2 :=
    lt_of_le_of_ne (euclidNormSq4_nonneg v) fun h ↦ hv ((euclidNormSq4_eq_zero_iff v).mp h.symm)
  have hδ : 0 < Real.sqrt (∑ μ, v μ ^ 2) := Real.sqrt_pos.mpr hs
  have e01 : euclidNormSq4 ((0 : Spacetime4) - v) = ∑ μ, v μ ^ 2 :=
    (congrArg euclidNormSq4 (zero_sub v)).trans (euclidNormSq4_neg v)
  have e10 : euclidNormSq4 (v - (0 : Spacetime4)) = ∑ μ, v μ ^ 2 :=
    congrArg euclidNormSq4 (sub_zero v)
  have hx : (![0, v] : SpacetimeN 2) ∈ offDiagShell4D 2 (Real.sqrt (∑ μ, v μ ^ 2)) := by
    intro i j hij
    rw [Real.sq_sqrt hs.le]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact e01.ge
    · exact e10.ge
    · exact absurd rfl hij
  have h1 := abs_limit_le_of_offDiag_bound F hℓ M₁ hK β @hoff hU hH hδ hx
  have h2 := hB _ hδ
  rw [Real.sq_sqrt hs.le] at h2
  exact h1.trans h2

/-- The midpoints near the configuration of the origin and a point of the axis of the time are
within the quarter of the distance of its two points. -/
theorem near_axis {r : ℝ} {y : SpacetimeN 2}
    (hy : ‖y - (![0, ![r, 0, 0, 0]] : SpacetimeN 2)‖ ≤ r / 8) :
    euclidNormSq4 (y 0) ≤ (r / 4) ^ 2 ∧
      euclidNormSq4 (y 1 - ![r, 0, 0, 0]) ≤ (r / 4) ^ 2 := by
  have h0 : ‖(y - (![0, ![r, 0, 0, 0]] : SpacetimeN 2)) 0‖ ≤ r / 8 :=
    (norm_le_pi_norm (y - (![0, ![r, 0, 0, 0]] : SpacetimeN 2)) 0).trans hy
  have h1 : ‖(y - (![0, ![r, 0, 0, 0]] : SpacetimeN 2)) 1‖ ≤ r / 8 :=
    (norm_le_pi_norm (y - (![0, ![r, 0, 0, 0]] : SpacetimeN 2)) 1).trans hy
  have e0 : (y - (![0, ![r, 0, 0, 0]] : SpacetimeN 2)) 0 = y 0 := sub_zero (y 0)
  have e1 : (y - (![0, ![r, 0, 0, 0]] : SpacetimeN 2)) 1 = y 1 - ![r, 0, 0, 0] := rfl
  have h0' := euclidNormSq4_le_of_norm_le h0
  have h1' := euclidNormSq4_le_of_norm_le h1
  rw [e0] at h0'
  rw [e1] at h1'
  exact ⟨h0'.trans_eq (by ring), h1'.trans_eq (by ring)⟩

/-- From the law near the axis at one rung to the eighth power of the inverse distance. -/
theorem le_of_axis_law {c r S : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hr2 : r ≤ 1 / 2)
    {y : SpacetimeN 2} (hy : ‖y - (![0, ![r, 0, 0, 0]] : SpacetimeN 2)‖ ≤ r / 8)
    (hlaw : r ^ 8 * (Real.log (1 / r)) ^ 2 *
      |S - twoPointRadialAF c (euclidNorm4 (y 0 - y 1))| ≤ 1) :
    S ≤ (((Real.log 2) ^ 2)⁻¹ + 256 * c) * (r ^ 8)⁻¹ := by
  have h0 : ‖(y - (![0, ![r, 0, 0, 0]] : SpacetimeN 2)) 0‖ ≤ r / 8 :=
    (norm_le_pi_norm (y - (![0, ![r, 0, 0, 0]] : SpacetimeN 2)) 0).trans hy
  have h1 : ‖(y - (![0, ![r, 0, 0, 0]] : SpacetimeN 2)) 1‖ ≤ r / 8 :=
    (norm_le_pi_norm (y - (![0, ![r, 0, 0, 0]] : SpacetimeN 2)) 1).trans hy
  have a0 : |y 0 0 - 0| ≤ r / 8 :=
    (norm_le_pi_norm ((y - (![0, ![r, 0, 0, 0]] : SpacetimeN 2)) 0) 0).trans h0
  have a1 : |y 1 0 - r| ≤ r / 8 :=
    (norm_le_pi_norm ((y - (![0, ![r, 0, 0, 0]] : SpacetimeN 2)) 1) 0).trans h1
  rw [sub_zero] at a0
  have b0 := abs_le.mp a0
  have b1 := abs_le.mp a1
  have hw0 : r / 2 ≤ y 1 0 - y 0 0 := by linarith [b0.2, b1.1]
  have hsq : (r / 2) ^ 2 ≤ euclidNormSq4 (y 0 - y 1) := by
    rw [euclidNormSq4_eq]
    have e : (y 0 - y 1) 0 = y 0 0 - y 1 0 := rfl
    rw [e]
    nlinarith [sq_nonneg ((y 0 - y 1) 1), sq_nonneg ((y 0 - y 1) 2), sq_nonneg ((y 0 - y 1) 3),
      mul_nonneg (sub_nonneg.mpr hw0) (by linarith : 0 ≤ y 1 0 - y 0 0 + r / 2)]
  have hρ : r / 2 ≤ euclidNorm4 (y 0 - y 1) := by
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at h
    exact h
  have hρpos : 0 < euclidNorm4 (y 0 - y 1) := lt_of_lt_of_le (by positivity) hρ
  have hden : (r / 2) ^ 8 ≤ euclidNorm4 (y 0 - y 1) ^ 8 *
      (1 + (Real.log (1 / euclidNorm4 (y 0 - y 1))) ^ 2) := by
    have h2 : (r / 2) ^ 8 ≤ euclidNorm4 (y 0 - y 1) ^ 8 :=
      pow_le_pow_left₀ (by positivity) hρ 8
    have h3 : euclidNorm4 (y 0 - y 1) ^ 8 ≤ euclidNorm4 (y 0 - y 1) ^ 8 *
        (1 + (Real.log (1 / euclidNorm4 (y 0 - y 1))) ^ 2) :=
      le_mul_of_one_le_right (pow_nonneg hρpos.le 8)
        (by linarith [sq_nonneg (Real.log (1 / euclidNorm4 (y 0 - y 1)))])
    exact h2.trans h3
  have hT : twoPointRadialAF c (euclidNorm4 (y 0 - y 1)) ≤ c / (r / 2) ^ 8 :=
    div_le_div_of_nonneg_left hc (by positivity) hden
  have hc8 : c / (r / 2) ^ 8 = 256 * c * (r ^ 8)⁻¹ := by
    rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv]
    ring
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2r : (2 : ℝ) ≤ 1 / r := (le_div_iff₀ hr).mpr (by linarith)
  have hL : Real.log 2 ≤ Real.log (1 / r) := Real.log_le_log (by norm_num) h2r
  have hL2 : Real.log 2 ^ 2 ≤ Real.log (1 / r) ^ 2 := pow_le_pow_left₀ hl.le hL 2
  have hX : r ^ 8 * Real.log 2 ^ 2 * |S - twoPointRadialAF c (euclidNorm4 (y 0 - y 1))| ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (pow_nonneg hr.le 8))
      (abs_nonneg _)).trans hlaw
  have hpos : 0 < r ^ 8 * Real.log 2 ^ 2 := mul_pos (pow_pos hr 8) (pow_pos hl 2)
  have hX3 : |S - twoPointRadialAF c (euclidNorm4 (y 0 - y 1))| ≤
      1 / (r ^ 8 * Real.log 2 ^ 2) :=
    (le_div_iff₀ hpos).mpr ((mul_comm _ _).trans_le hX)
  have e : 1 / (r ^ 8 * Real.log 2 ^ 2) = (Real.log 2 ^ 2)⁻¹ * (r ^ 8)⁻¹ := by
    rw [one_div, mul_inv]
    exact mul_comm _ _
  calc S ≤ twoPointRadialAF c (euclidNorm4 (y 0 - y 1)) +
        |S - twoPointRadialAF c (euclidNorm4 (y 0 - y 1))| := by
        linarith [le_abs_self (S - twoPointRadialAF c (euclidNorm4 (y 0 - y 1)))]
    _ ≤ 256 * c * (r ^ 8)⁻¹ + (Real.log 2 ^ 2)⁻¹ * (r ^ 8)⁻¹ :=
        add_le_add (hT.trans_eq hc8) (hX3.trans_eq e)
    _ = ((Real.log 2 ^ 2)⁻¹ + 256 * c) * (r ^ 8)⁻¹ := by ring

/-- **THE BOUND ON THE AXIS.** From the law of the two-point functions of the rungs near the axis
of the time, with a constant `c ≥ 0`: the function of the separation of a limit is at most a
multiple of the eighth power of the inverse distance on the axis of the time, at short
distances. -/
theorem sepFun_axis_le [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hlat : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ M₁ m)
              (faithfulRescaledCubeField F
                (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
                (β m) (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c (euclidNorm4 (x 0 - x 1))| ≤ ε)
    {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop) {H : SpacetimeN 2 → ℝ}
    (hH : FilterLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β 2) U H) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
      sepFun H ![r, 0, 0, 0] ≤ (((Real.log 2) ^ 2)⁻¹ + 256 * c) * (r ^ 8)⁻¹ := by
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have haU : Tendsto (twoLoopSpacing ℓ M₁) U (𝓝 0) := ha0.mono_left hU
  obtain ⟨r₀, hr₀, hlaw⟩ := hlat 1 one_pos
  refine ⟨min r₀ (1 / 2), lt_min hr₀ (by norm_num), fun r hr hr1 ↦ ?_⟩
  have hr0 : r ≤ r₀ := hr1.trans (min_le_left _ _)
  have hr2 : r ≤ 1 / 2 := hr1.trans (min_le_right _ _)
  have hq : (0 : ℝ) < r / 4 := by positivity
  have hne : (0 : Spacetime4) ≠ ![r, 0, 0, 0] := fun e ↦ hr.ne (congrFun e 0)
  have hcell := tendsto_midpoint ha haU (![0, ![r, 0, 0, 0]] : SpacetimeN 2)
  have hlim := hH _ (injective_pair hne) _ hcell
  have hnear : ∀ᶠ m in U, ‖gridMidpointN (twoLoopSpacing ℓ M₁ m) 2
      (cellIdx (twoLoopSpacing ℓ M₁ m) 2 (![0, ![r, 0, 0, 0]] : SpacetimeN 2)) -
        (![0, ![r, 0, 0, 0]] : SpacetimeN 2)‖ ≤ r / 8 := by
    filter_upwards [haU.eventually (gt_mem_nhds hq)] with m hm
    exact (norm_midpoint_cell_sub_le (ha m) (![0, ![r, 0, 0, 0]] : SpacetimeN 2)).trans
      (by linarith)
  have hev : ∀ᶠ m in U, rungCorr F ℓ M₁ K β 2 m
      (cellIdx (twoLoopSpacing ℓ M₁ m) 2 (![0, ![r, 0, 0, 0]] : SpacetimeN 2)) ≤
        (((Real.log 2) ^ 2)⁻¹ + 256 * c) * (r ^ 8)⁻¹ := by
    filter_upwards [hnear, (hlaw r hr hr0 hq (by linarith)).filter_mono hU] with m hm1 hm2
    obtain ⟨h0, h1⟩ := near_axis hm1
    have h3 := hm2 _ h0 h1
    unfold siteCorr at h3
    rw [cellIdx_midpoint (ha m)] at h3
    exact le_of_axis_law hc hr hr2 hm1 h3
  exact le_of_tendsto hlim hev

end Bounds

/-! ## The invariance of the limits at two points -/

section Invariance

variable {G : Type} {d : ℕ}

/-- **THE FUNCTION OF THE SEPARATION OF A LIMIT IS POSITIVE IN TWO MIRRORS**, in the sense of root
2538: along a cold schedule on tori with `m ≤ K m`, from a bound of the two-point functions off
the diagonal by a power of the inverse separation and the law near the axis of the time. -/
theorem twoMirrorPositive_sepFun [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {b : ℝ}
    {e : ℕ → ℝ} (hcs : SignedWilsonIntervals4D.ColdSchedule F M₁ b e) {K : ℕ → ℕ}
    (hK : ∀ m, m ≤ K m) {B : ℝ → ℝ}
    (hoff : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ,
      y ∈ ballN 2 ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) →
      |siteCorr F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
          (faithfulTwoLoopBetaSchedule F b e m)
          (cube4 (twoLoopTorusSide M₁ K m))) 2 y| ≤ B δ)
    {C₁ : ℝ} {N : ℕ} (hB : ∀ δ : ℝ, 0 < δ → B (δ / 2) ≤ C₁ * (1 + ((δ ^ 2) ^ N)⁻¹))
    {c : ℝ} (hc : 0 ≤ c)
    (hlat : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
              (faithfulRescaledCubeField F
                (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
                (faithfulTwoLoopBetaSchedule F b e m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c (euclidNorm4 (x 0 - x 1))| ≤ ε)
    {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop) {H : SpacetimeN 2 → ℝ}
    (hH : FilterLimit (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) 2) U H) :
    TwoMirrorPositive (sepFun H) := by
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  obtain ⟨r₁, hr₁, haxis⟩ := sepFun_axis_le F hℓ M₁ K _ hc hlat hU hH
  exact twoMirrorPositive_of_axis_bound
    (fun v hv ↦ sepFun_continuousAt F hℓ M₁ K _ hU hH hv)
    (sepFun_perm F hℓ M₁ K _ hU hH) (sepFun_flip F hℓ M₁ K _ hU hH)
    (sepFun_timePos F hℓ M₁ hKtop _ hU hH) (sepFun_diagPos F hℓ hcs hK hU hH)
    (fun v hv ↦ abs_sepFun_le F hℓ M₁ hKtop _ @hoff hU hH hB hv) hr₁ haxis

/-- **A LIMIT OF THE TWO-POINT FUNCTIONS IS INVARIANT UNDER `O(4)`**, at every configuration of two
distinct points. -/
theorem filterLimit_two_o4_invariant [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {b : ℝ}
    {e : ℕ → ℝ} (hcs : SignedWilsonIntervals4D.ColdSchedule F M₁ b e) {K : ℕ → ℕ}
    (hK : ∀ m, m ≤ K m) {B : ℝ → ℝ}
    (hoff : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ,
      y ∈ ballN 2 ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) →
      |siteCorr F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
          (faithfulTwoLoopBetaSchedule F b e m)
          (cube4 (twoLoopTorusSide M₁ K m))) 2 y| ≤ B δ)
    {C₁ : ℝ} {N : ℕ} (hB : ∀ δ : ℝ, 0 < δ → B (δ / 2) ≤ C₁ * (1 + ((δ ^ 2) ^ N)⁻¹))
    {c : ℝ} (hc : 0 ≤ c)
    (hlat : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
              (faithfulRescaledCubeField F
                (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
                (faithfulTwoLoopBetaSchedule F b e m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c (euclidNorm4 (x 0 - x 1))| ≤ ε)
    {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop) {H : SpacetimeN 2 → ℝ}
    (hH : FilterLimit (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) 2) U H)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {x : SpacetimeN 2} (hx : Function.Injective x) :
    H (o4EquivN 2 Q x) = H x := by
  have hg := twoMirrorPositive_sepFun F hℓ hcs hK @hoff hB hc hlat hU hH
  have hne : x 0 ≠ x 1 := fun h ↦ absurd (hx h) (by decide)
  have e1 : x = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  have e2 : o4EquivN 2 Q x = ![Q.1.mulVec (x 0), Q.1.mulVec (x 1)] := by
    funext i
    fin_cases i <;> rfl
  have h2 : Q.1.mulVec (x 1 - x 0) = Q.1.mulVec (x 1) - Q.1.mulVec (x 0) :=
    Matrix.mulVec_sub Q.1 (x 1) (x 0)
  have hne' : Q.1.mulVec (x 0) ≠ Q.1.mulVec (x 1) := fun h ↦
    mulVec_ne_zero Q (sub_ne_zero.mpr (Ne.symm hne)) (h2.trans (sub_eq_zero.mpr h.symm))
  calc H (o4EquivN 2 Q x) = H ![Q.1.mulVec (x 0), Q.1.mulVec (x 1)] := congrArg H e2
    _ = sepFun H (Q.1.mulVec (x 1) - Q.1.mulVec (x 0)) :=
        limit_eq_sepFun F hℓ M₁ K _ hU hH hne'
    _ = sepFun H (Q.1.mulVec (x 1 - x 0)) := congrArg (sepFun H) h2.symm
    _ = sepFun H (x 1 - x 0) := o4_invariant_of_two_mirrors hg Q (x 1 - x 0)
    _ = H ![x 0, x 1] := (limit_eq_sepFun F hℓ M₁ K _ hU hH hne).symm
    _ = H x := (congrArg H e1).symm

/-- **THE INVARIANCE OF THE LIMITS AT TWO POINTS**, in the sense of root 2507. -/
theorem invariantLimits_two [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {b : ℝ}
    {e : ℕ → ℝ} (hcs : SignedWilsonIntervals4D.ColdSchedule F M₁ b e) {K : ℕ → ℕ}
    (hK : ∀ m, m ≤ K m) {B : ℝ → ℝ}
    (hoff : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ,
      y ∈ ballN 2 ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) →
      |siteCorr F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
          (faithfulTwoLoopBetaSchedule F b e m)
          (cube4 (twoLoopTorusSide M₁ K m))) 2 y| ≤ B δ)
    {C₁ : ℝ} {N : ℕ} (hB : ∀ δ : ℝ, 0 < δ → B (δ / 2) ≤ C₁ * (1 + ((δ ^ 2) ^ N)⁻¹))
    {c : ℝ} (hc : 0 ≤ c)
    (hlat : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
              (faithfulRescaledCubeField F
                (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
                (faithfulTwoLoopBetaSchedule F b e m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    InvariantLimits (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) 2) := by
  intro φ hφ H hH Q x hx
  have hU : Filter.map φ atTop ≤ atTop := hφ.tendsto_atTop
  exact filterLimit_two_o4_invariant F hℓ hcs hK @hoff hB hc hlat hU
    (filterLimit_of_cellLimit hH) Q hx

end Invariance

/-! ## From the clauses of the second premise -/

section Premise

variable {G : Type} {d : ℕ}

theorem zpow_neg_eleven (δ : ℝ) : δ ^ (-(4 * ((2 : ℕ) : ℤ) + 3)) = (δ ^ 11)⁻¹ := by
  have e : (-(4 * ((2 : ℕ) : ℤ) + 3)) = -((11 : ℕ) : ℤ) := by norm_num
  rw [e, zpow_neg, zpow_natCast]

theorem inv_pow_eleven_le {δ : ℝ} (hδ : 0 < δ) : (δ ^ 11)⁻¹ ≤ 1 + ((δ ^ 2) ^ 6)⁻¹ := by
  have h12 : (δ ^ 2) ^ 6 = δ ^ 12 := by ring
  rw [h12]
  rcases le_or_gt 1 δ with h | h
  · have h1 : (δ ^ 11)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h)
    have h2 : 0 ≤ (δ ^ 12)⁻¹ := inv_nonneg.mpr (pow_nonneg hδ.le 12)
    linarith
  · have h1 : δ ^ 12 ≤ δ ^ 11 := pow_le_pow_of_le_one hδ.le h.le (by norm_num)
    have h2 : (δ ^ 11)⁻¹ ≤ (δ ^ 12)⁻¹ := inv_anti₀ (pow_pos hδ 12) h1
    linarith

/-- The bound of the library off the diagonal at two points, at half the separation, is at most
a multiple of one plus the twelfth power of the inverse separation. -/
theorem lib_bound_two_le (Cl : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Cl ^ 2 * ((Nat.factorial 2 : ℕ) : ℝ) * (1 + (δ / 2) ^ (-(4 * ((2 : ℕ) : ℤ) + 3))) ≤
      Cl ^ 2 * 8192 * (1 + ((δ ^ 2) ^ 6)⁻¹) := by
  have hf2 : Nat.factorial 2 = 2 := rfl
  have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by
    rw [hf2]
    norm_num
  have h1 : ((δ / 2) ^ 11)⁻¹ = 2048 * (δ ^ 11)⁻¹ := by
    rw [div_pow, inv_div, div_eq_mul_inv]
    norm_num
  have h2 := inv_pow_eleven_le hδ
  have h3 : (0 : ℝ) ≤ ((δ ^ 2) ^ 6)⁻¹ := inv_nonneg.mpr (by positivity)
  rw [zpow_neg_eleven, hf, h1]
  have h4 : 2 * (1 + 2048 * (δ ^ 11)⁻¹) ≤ 8192 * (1 + ((δ ^ 2) ^ 6)⁻¹) := by linarith
  calc Cl ^ 2 * 2 * (1 + 2048 * (δ ^ 11)⁻¹) = Cl ^ 2 * (2 * (1 + 2048 * (δ ^ 11)⁻¹)) := by
        ring
    _ ≤ Cl ^ 2 * (8192 * (1 + ((δ ^ 2) ^ 6)⁻¹)) := mul_le_mul_of_nonneg_left h4 (sq_nonneg Cl)
    _ = Cl ^ 2 * 8192 * (1 + ((δ ^ 2) ^ 6)⁻¹) := by ring

/-- **THE CLAUSE AT TWO POINTS FROM THE OTHER CLAUSES OF THE SECOND PREMISE.** Along a cold
schedule on tori with `m ≤ K m`: from the moment bounds of the centred annulus mean of the cell
field (the first conjunct of `CoverAnnulusOrdersLayer2AHyp`) and the coarse law at short
distances (its third conjunct), every limit of the two-point functions of the rungs is invariant
under `O(4)`; and with a common modulus of the two-point functions on the shells the midpoint
clause holds at two points. -/
theorem two_point_clause_of_annulus_orders_and_coarse_law [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F : FaithfulGaugeCarrier G d) {ℓ : ℝ}
    (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {b : ℝ} {e : ℕ → ℝ}
    (hcs : SignedWilsonIntervals4D.ColdSchedule F M₁ b e) {K : ℕ → ℕ} (hK : ∀ m, m ≤ K m)
    {β : ℕ → ℝ} (hβ : β = faithfulTwoLoopBetaSchedule F b e)
    {C_ann δ_uv : ℝ} (hC_ann : 1 ≤ C_ann) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ M₁ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G F.wilsonPlaq (β m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U| ^ k) ≤
          (F.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ))))
    (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ)
    (hcoarse_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
        let φ_coarse : Site4D (scaleBox4D (m - s₁) Nc_m) →
            (Link4D (scaleBox4D (m - s₁) Nc_m) → G) → ℝ :=
          faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) (β m)
            (scaleBox4D (m - s₁) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G F.wilsonPlaq (aSeq m) (β m) Nc_m (m - s₁)
              (twoLoopSpacing ℓ M₁ m) φ_coarse 2 x -
            twoPointRadialAF (cAFCube d F.c_R (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    InvariantLimits (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β 2) ∧
      (ShellModulus (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β 2) →
        KernelClause (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β 2)) := by
  subst hβ
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  have hbound := (faithful_rescaled_hoffB_linear_factorial_of_simple F hℓ hC_ann huv_pos
    huv_le1 hKtop (faithfulTwoLoopBetaSchedule F b e) hann_uv).2
  have hlaw := iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2 L F hℓ K
    (faithfulTwoLoopBetaSchedule F b e) aSeq s₁ hcoarse_af
  have hinv : InvariantLimits (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) 2) :=
    invariantLimits_two F hℓ hcs hK (fun {_} hδ ↦ hbound 2 hδ)
      (fun _ hδ ↦ lib_bound_two_le _ hδ) hlaw.1.le hlaw.2.1
  refine ⟨hinv, fun hmod ↦ ?_⟩
  have hb : ShellBound (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) 2) :=
    shellBound_rungCorr_of_offDiag_bound F hℓ M₁ hKtop (faithfulTwoLoopBetaSchedule F b e) 2
      (fun {_} hδ ↦ hbound 2 hδ)
  intro δ R hδ hR
  exact (kernelClause_rungCorr_iff_invariantLimits F hℓ M₁ K
    (faithfulTwoLoopBetaSchedule F b e) 2 hb hmod).mpr hinv hδ hR

end Premise

end

end Aperanton.TwoPointLimitsRound4D
