/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CorrelatorsOfARungHaveTheMirrorsOfThePlaneTheLayerAndTheExchange4D
import Aperanton.ManyPointFunctionsWithTwoMirrorsOffANullSetAreInvariantUnderTurns4D
import Aperanton.MidpointClauseFromTheProductBoundFromThreePointsOnAlongAColdSchedule4D

/-!
# The limits of the correlators exist and are invariant under the turns with no modulus

Namespace `Aperanton.LimitsOfTheCorrelatorsWithNoModulus4D`.

## What it proves

Along a cold schedule on tori with `m ≤ K m`:

1. `exists_modulus_of_gaps`: THE CORRELATORS OF THE RUNGS HAVE A COMMON MODULUS at the
   configurations whose points are apart by a gap `g` along the four directions `e₂`, `e₀ - e₂`,
   `e₁ - e₂`, `e₃ - e₂`, from their bounds on the shells at up to `2 k` points.
2. `shellModulus_two`: THE HYPOTHESIS `ShellModulus` AT TWO POINTS IS A THEOREM: two points at any
   distance have the gaps after a signed permutation of the axes (`exists_act_gaps`).
3. `genericModulus_rungCorr`, `exists_genericLimit`, `GenericLimit.continuousAt`: at every generic
   configuration the correlators have a common modulus, along every ultrafilter of the rungs they
   have a limit, and the limit is continuous there.
4. `exists_genericFamily`: THE LIMITS ARE A FAMILY WITH TWO MIRRORS OFF A NULL SET
   (`GenericFamily`), from the bound off the diagonal at every number of points, the law of the
   two-point functions near the axis of the time, and the product bound from three points on with
   an exponent `4 ≤ s`.
5. `tendsto_turn_sub`: THE CORRELATORS OF THE RUNGS AND THEIR TURNS HAVE ONE LIMIT: with
   `4 ≤ s < 5`, at a generic configuration over distinct places of the plane of the time and the
   first axis whose turn by an angle `θ` is generic, the difference of the values of the rungs at
   the two configurations tends to zero along the full sequence of the rungs. Almost every
   configuration of the space is such.

## From which hypotheses

A cold schedule (`ColdSchedule`), `m ≤ K m`, the bound off the diagonal on the balls of a quarter
of the side of the torus and the law near the axis (the forms the library derives from the first and
the third conjunct of the second premise), and the product bound from three points on. No modulus
is among them.

## The row in the library

`invariantLimits_from_three`, in the module
`MidpointClauseFromTheProductBoundFromThreePointsOnAlongAColdSchedule4D`, has the invariance of the
limits under the same hypotheses and the hypothesis `ShellModulus` at every number of points.
`Mirrors.move`, in the module `MovesOfThePointsOfACorrelatorFromTheMirrorsOfFourDirections4D`, and
`mirrors_of_rung` are the source of the modulus here; `GenericFamily.turn_invariant` is the
invariance of a family known at almost all configurations.

## The constants at the values the hypotheses force

In 1 the move `η` is at most `g / 128` and at most `ε g / (1792 (k B + 1))`, with `B` the sum of
the bounds on the shells of separation `g / 16` at up to `2 k` points: no spacing enters. The loss
of the mirror of the exchange enters as `a⁻²` times itself, which tends to zero.

## The controls

At no point and at one point the correlators are one and zero, and all statements hold. In 1 a
configuration with two points at one height along one of the four directions has no gap; the
statement asks nothing there.

## The field it works towards

The second conjunct of `CoverAnnulusOrdersLayer2AHyp`, the premise `h2A` of the end theorems, with
no hypothesis on a modulus: the end theorems read the correlators under integrals against test
functions, where almost every configuration is enough.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.LimitsOfTheCorrelatorsWithNoModulus4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs (Spacetime4 SpacetimeN)
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.ClayMillenniumSpec4D (euclidNormSq4)
open Aperanton.CompactSimpleGaugeData4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D (gridMidpointN)
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.GroundedYangMillsSimplyConnected4D (faithfulTwoLoopBetaSchedule)
open Aperanton.UVShortDistanceAFAndAnnulus4D (twoPointRadialAF)
open Aperanton.ClayCompleteJaffeWittenTarget4D (euclidNorm4)
open Aperanton.MidpointClauseAtALogarithmicResolution4D
open Aperanton.MidpointClauseFromTheLimits4D
open Aperanton.LimitsHaveTwoMirrors4D
open Aperanton.FamilyWithTwoMirrors4D (under)
open Aperanton.RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D
  (rotPlane)
open Aperanton.FamilyWithTwoMirrorsOffANullSet4D (Generic MirrorSums GenericFamily norm_act_sub)
open Aperanton.MidpointClauseFromTheProductBound4D (ProductBound half_le_norm rungCorr_one)
open Aperanton.TwoPointLimitsRound4D (sepFun limit_eq_sepFun twoMirrorPositive_sepFun)
open Aperanton.ProductBoundFromThreePointsOn4D (norm_sq_le_sum_sq two_point_product_form
  uniform_shell_bound_of_offDiag_bound)
open Aperanton.MovesOfThePointsOfACorrelatorFromTheMirrorsOfFourDirections4D (Cell cfg Apart Gap
  Mirrors)
open Aperanton.CorrelatorsOfARungHaveTheMirrorsOfThePlaneTheLayerAndTheExchange4D

noncomputable section

/-! ## 1. Configurations with gaps along the four directions -/

section Gaps

variable {k : ℕ}

/-- the heights of two different points along `e₂`, `e₀ - e₂`, `e₁ - e₂` and `e₃ - e₂` are apart by
    at least `g` -/
def Gaps (g : ℝ) (x : SpacetimeN k) : Prop :=
  ∀ i j, i ≠ j → g ≤ |x i 2 - x j 2| ∧ ∀ ν, ν ≠ 2 → g ≤ |(x i ν - x i 2) - (x j ν - x j 2)|

lemma Gaps.mono {g g' : ℝ} {x : SpacetimeN k} (h : Gaps g x) (hg : g' ≤ g) : Gaps g' x :=
  fun i j hij ↦ ⟨hg.trans (h i j hij).1, fun ν hν ↦ hg.trans ((h i j hij).2 ν hν)⟩

lemma coord_le {x y : SpacetimeN k} {ρ : ℝ} (h : ‖y - x‖ ≤ ρ) (i : Fin k) (ν : Fin 4) :
    |y i ν - x i ν| ≤ ρ :=
  ((norm_le_pi_norm ((y - x) i) ν).trans (norm_le_pi_norm (y - x) i)).trans h

/-- The gaps at a configuration near a given one. -/
lemma Gaps.near {g ρ : ℝ} {x y : SpacetimeN k} (h : Gaps g x) (hxy : ‖y - x‖ ≤ ρ) :
    Gaps (g - 4 * ρ) y := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hxy
  intro i j hij
  obtain ⟨h1, h2⟩ := h i j hij
  have c := fun i ν ↦ abs_le.mp (coord_le hxy i ν)
  refine ⟨?_, fun ν hν ↦ ?_⟩
  · have h3 := abs_sub_abs_le_abs_sub (x i 2 - x j 2) (y i 2 - y j 2)
    have h4 : |(x i 2 - x j 2) - (y i 2 - y j 2)| ≤ 4 * ρ := by
      rw [abs_le]
      constructor <;> linarith [(c i 2).1, (c i 2).2, (c j 2).1, (c j 2).2]
    linarith
  · have h3 := abs_sub_abs_le_abs_sub ((x i ν - x i 2) - (x j ν - x j 2))
      ((y i ν - y i 2) - (y j ν - y j 2))
    have h4 : |((x i ν - x i 2) - (x j ν - x j 2)) - ((y i ν - y i 2) - (y j ν - y j 2))|
        ≤ 4 * ρ := by
      rw [abs_le]
      constructor <;> linarith [(c i 2).1, (c i 2).2, (c j 2).1, (c j 2).2, (c i ν).1,
        (c i ν).2, (c j ν).1, (c j ν).2]
    have h5 := h2 ν hν
    linarith

/-- A generic configuration has gaps. -/
lemma exists_gaps {x : SpacetimeN k} (hx : Generic x) : ∃ g : ℝ, 0 < g ∧ Gaps g x := by
  have le_of : ∀ r : ℝ, r ≠ 0 → ∀ᶠ g : ℝ in 𝓝[>] 0, g ≤ |r| := fun r hr ↦
    ((gt_mem_nhds (abs_pos.mpr hr)).filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ le_of_lt h
  have h : ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ i j : Fin k, i ≠ j → g ≤ |x i 2 - x j 2| ∧
      ∀ ν, ν ≠ 2 → g ≤ |(x i ν - x i 2) - (x j ν - x j 2)| := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne ↦ absurd hij hne
    · obtain ⟨h1, h2⟩ := hx i j hij
      have h3 : ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ ν, ν ≠ 2 →
          g ≤ |(x i ν - x i 2) - (x j ν - x j 2)| := by
        refine eventually_all.mpr fun ν ↦ ?_
        by_cases hν : ν = 2
        · exact Eventually.of_forall fun _ hne ↦ absurd hν hne
        · refine (le_of _ fun h0 ↦ h2 ν hν ?_).mono fun _ h _ ↦ h
          have e : x i ν - x j ν = x i 2 - x j 2 := by linarith
          rw [e]
      filter_upwards [le_of _ (sub_ne_zero.mpr h1), h3] with g h4 h5 _
      exact ⟨h4, h5⟩
  obtain ⟨g, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨g, h2, h1⟩

lemma norm_act_le (g : SignedPerm4) (v : Spacetime4) : ‖(g • v : Spacetime4)‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ν ↦ ?_
  have h : |(if g.neg ν then (-1 : ℝ) else 1)| = 1 := by
    by_cases h : g.neg ν = true
    · rw [ite_eq_left h, abs_neg, abs_one]
    · rw [ite_eq_right h, abs_one]
  rw [SignedPerm4.smul_apply, Real.norm_eq_abs, abs_mul, h, one_mul]
  exact norm_le_pi_norm v (g.perm ν)

/-- **TWO POINTS HAVE THE GAPS AFTER A SIGNED PERMUTATION OF THE AXES**: the one that takes the
    largest coordinate of their difference to the second axis, with the other coordinates of the
    opposite sign. -/
lemma exists_act_gaps (x : SpacetimeN 2) :
    ∃ g : SignedPerm4, Gaps ‖x 0 - x 1‖ fun i ↦ (g • x i : Spacetime4) := by
  obtain ⟨d, hd⟩ : ∃ d, d = x 0 - x 1 := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ := Finite.exists_max fun ν ↦ |d ν|
  have hn : ‖x 0 - x 1‖ ≤ |d μ| := by
    rw [← hd]
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr hμ
  obtain ⟨g, hg1, hg2, hg3⟩ : ∃ g : SignedPerm4, g.perm 2 = μ ∧ g.neg 2 = decide (d μ < 0) ∧
      ∀ ν, ν ≠ 2 → g.neg ν = decide (0 < d (g.perm ν)) :=
    ⟨⟨Equiv.swap 2 μ, fun ν ↦ if ν = 2 then decide (d μ < 0)
      else decide (0 < d (Equiv.swap 2 μ ν))⟩, Equiv.swap_apply_left 2 μ,
      show (if (2 : Fin 4) = 2 then decide (d μ < 0) else decide (0 < d (Equiv.swap 2 μ 2)))
        = decide (d μ < 0) from ite_eq_left rfl, fun ν hν ↦ ite_eq_right hν⟩
  have e : ∀ ν, (g • x 0 : Spacetime4) ν - (g • x 1 : Spacetime4) ν
      = (if g.neg ν then (-1 : ℝ) else 1) * d (g.perm ν) := fun ν ↦ by
    rw [SignedPerm4.smul_apply, SignedPerm4.smul_apply, ← mul_sub, hd, Pi.sub_apply]
  have e2 : (g • x 0 : Spacetime4) 2 - (g • x 1 : Spacetime4) 2 = |d μ| := by
    rw [e, hg1, hg2]
    by_cases h : d μ < 0
    · rw [ite_eq_left (decide_eq_true h), abs_of_neg h, neg_one_mul]
    · rw [ite_eq_right fun h' ↦ h (of_decide_eq_true h'), one_mul,
        abs_of_nonneg (not_lt.mp h)]
  have eν : ∀ ν, ν ≠ 2 → (g • x 0 : Spacetime4) ν - (g • x 1 : Spacetime4) ν
      = -|d (g.perm ν)| := fun ν hν ↦ by
    rw [e, hg3 ν hν]
    by_cases h : 0 < d (g.perm ν)
    · rw [ite_eq_left (decide_eq_true h), abs_of_pos h, neg_one_mul]
    · rw [ite_eq_right fun h' ↦ h (of_decide_eq_true h'), one_mul,
        abs_of_nonpos (not_lt.mp h), neg_neg]
  have key : ∀ ν, ν ≠ 2 → |d μ| ≤ |((g • x 0 : Spacetime4) ν - (g • x 0 : Spacetime4) 2)
      - ((g • x 1 : Spacetime4) ν - (g • x 1 : Spacetime4) 2)| := fun ν hν ↦ by
    have h1 : ((g • x 0 : Spacetime4) ν - (g • x 0 : Spacetime4) 2)
        - ((g • x 1 : Spacetime4) ν - (g • x 1 : Spacetime4) 2)
          = -(|d (g.perm ν)| + |d μ|) := by
      linarith [e2, eν ν hν]
    rw [h1, abs_neg,
      abs_of_nonneg (add_nonneg (abs_nonneg (d (g.perm ν))) (abs_nonneg (d μ)))]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have two : ‖x 0 - x 1‖ ≤ |(g • x 0 : Spacetime4) 2 - (g • x 1 : Spacetime4) 2| := by
    rw [e2, abs_abs]
    exact hn
  refine ⟨g, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨two, fun ν hν ↦ hn.trans (key ν hν)⟩
  · exact ⟨two.trans (abs_sub_comm _ _).le, fun ν hν ↦
      (hn.trans (key ν hν)).trans (abs_sub_comm _ _).le⟩
  · exact absurd rfl hij

end Gaps

/-! ## 2. The cells of a configuration with gaps -/

section CellsOfGaps

variable {k : ℕ}

/-- The gaps of the midpoints are gaps of the cells. -/
lemma gap_of_gaps {a g : ℝ} (ha : 0 < a) {n : Fin k → Cell} (h : Gaps g (gridMidpointN a k n))
    {q : ℤ} (hq : (q : ℝ) * a ≤ g) : Gap q n := by
  have int_le : ∀ u : ℤ, g ≤ |(u : ℝ) * a| → q ≤ |u| := fun u hu ↦ by
    rw [abs_mul, abs_of_pos ha] at hu
    have h1 := le_of_mul_le_mul_right (hq.trans hu) ha
    exact_mod_cast h1
  intro i j hij
  obtain ⟨h1, h2⟩ := h i j hij
  have e2 : gridMidpointN a k n i 2 - gridMidpointN a k n j 2
      = ((n i 2 - n j 2 : ℤ) : ℝ) * a := by
    change ((n i 2 : ℝ) + 1 / 2) * a - ((n j 2 : ℝ) + 1 / 2) * a = _
    push_cast
    ring
  have eν : ∀ ν, (gridMidpointN a k n i ν - gridMidpointN a k n i 2)
      - (gridMidpointN a k n j ν - gridMidpointN a k n j 2)
        = (((n i ν - n i 2) - (n j ν - n j 2) : ℤ) : ℝ) * a := fun ν ↦ by
    change (((n i ν : ℝ) + 1 / 2) * a - ((n i 2 : ℝ) + 1 / 2) * a)
      - (((n j ν : ℝ) + 1 / 2) * a - ((n j 2 : ℝ) + 1 / 2) * a) = _
    push_cast
    ring
  have c : ∀ ν, ν ≠ 2 → q ≤ |(n i ν - n i 2) - (n j ν - n j 2)| := fun ν hν ↦
    int_le _ (by rw [← eν ν]; exact h2 ν hν)
  exact ⟨c 0 (by decide), c 1 (by decide), int_le _ (by rw [← e2]; exact h1), c 3 (by decide)⟩

/-- The cells of a word that are apart lie on a shell. -/
lemma onShell_of_apart {a δ R : ℝ} (ha : 0 < a) {n : Fin k → Cell} {M Λ : ℤ} (hδ : 0 ≤ δ)
    (hM : δ ≤ (M : ℝ) * a) (hΛ : ((Λ : ℝ) + 1) * a ≤ R) (hap : Apart M (cfg n))
    (hin : ∀ v ∈ cfg n, ∀ ν, |v ν| ≤ Λ) : OnShell a δ (2 * R) n := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hne : n i ≠ n j := fun h ↦ hij (Multiset.inj_on_of_nodup_map hap.1 i
      (Finset.mem_univ_val i) j (Finset.mem_univ_val j) h)
    obtain ⟨ν, hν⟩ := hap.2 _ (mem_cfg n i) _ (mem_cfg n j) hne
    have h1 : (M : ℝ) ≤ |((n i ν - n j ν : ℤ) : ℝ)| := by exact_mod_cast hν
    have e : (gridMidpointN a k n i - gridMidpointN a k n j) ν
        = ((n i ν - n j ν : ℤ) : ℝ) * a := by
      change ((n i ν : ℝ) + 1 / 2) * a - ((n j ν : ℝ) + 1 / 2) * a = _
      push_cast
      ring
    have h2 : δ ≤ |(gridMidpointN a k n i - gridMidpointN a k n j) ν| := by
      rw [e, abs_mul, abs_of_pos ha]
      exact hM.trans (mul_le_mul_of_nonneg_right h1 ha.le)
    calc δ ^ 2 ≤ |(gridMidpointN a k n i - gridMidpointN a k n j) ν| ^ 2 :=
          pow_le_pow_left₀ hδ h2 2
      _ = (gridMidpointN a k n i - gridMidpointN a k n j) ν ^ 2 := sq_abs _
      _ ≤ euclidNormSq4 (gridMidpointN a k n i - gridMidpointN a k n j) :=
          Finset.single_le_sum
            (f := fun μ ↦ (gridMidpointN a k n i - gridMidpointN a k n j) μ ^ 2)
            (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ ν)
  · have h0 : (0 : ℝ) ≤ Λ := by
      exact_mod_cast (abs_nonneg (n i 0)).trans (hin _ (mem_cfg n i) 0)
    have hR : 0 ≤ R := (mul_nonneg (by linarith) ha.le).trans hΛ
    have h1 : ‖gridMidpointN a k n i‖ ≤ R := by
      refine (pi_norm_le_iff_of_nonneg hR).mpr fun ν ↦ ?_
      have h3 : |(n i ν : ℝ)| ≤ Λ := by exact_mod_cast hin _ (mem_cfg n i) ν
      change |((n i ν : ℝ) + 1 / 2) * a| ≤ R
      rw [abs_mul, abs_of_pos ha]
      refine (mul_le_mul_of_nonneg_right ?_ ha.le).trans hΛ
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    exact (euclidNormSq4_le_of_norm_le h1).trans (le_of_eq (by ring))

lemma mirrors_mono {C : Multiset Cell → ℝ} {Λ Λ' : ℤ} {κ : ℕ} {ε : ℝ} (h : Mirrors C Λ κ ε)
    (hΛ : Λ' ≤ Λ) : Mirrors C Λ' κ ε where
  shift := h.shift
  perm := h.perm
  refl := h.refl
  nonneg := h.nonneg
  site w a hc hA ha := h.site w a hc
    (fun i v hv ↦ ⟨fun ν ↦ ((hA i v hv).1 ν).trans hΛ, (hA i v hv).2⟩) ha
  layer w a hc hA ha := h.layer w a hc
    (fun i v hv ↦ ⟨fun ν ↦ ((hA i v hv).1 ν).trans hΛ, (hA i v hv).2⟩) ha
  exch w a hc hA ha := h.exch w a hc
    (fun i v hv ↦ ⟨fun ν ↦ ((hA i v hv).1 ν).trans hΛ, (hA i v hv).2⟩) ha

end CellsOfGaps

/-! ## 3. The common modulus at the configurations with gaps -/

section Modulus

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- The bound of `Mirrors.move`, in the letters of a spacing. -/
lemma move_bound_le {k t M : ℕ} {B a g η ε loss p : ℝ} (ha : 0 < a) (hg : 0 < g) (hB : 0 ≤ B)
    (hl : 0 ≤ loss) (hM0 : (0 : ℝ) < M) (ht : (t : ℝ) * a ≤ η) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hηε : η * (1792 * (k * B + 1)) ≤ ε * g) (hM1 : g / 16 ≤ (M : ℝ) * a)
    (hM2 : ((M : ℝ) + 1) * a ≤ g + 1) (hp : a⁻¹ ^ 2 = p)
    (hloss : 7 / 2 * k * (g + 1) * (p * loss) ≤ ε / 2) :
    (k : ℝ) * (7 * t * (2 * (4 * B / M + loss * (M + 1) / 4))) ≤ ε := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha' : a ≠ 0 := ha.ne'
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have q1 : (t : ℝ) / M ≤ 16 * η / g := by
    rw [div_le_div_iff₀ hM0 hg]
    calc (t : ℝ) * g ≤ t * (16 * (M * a)) := mul_le_mul_of_nonneg_left (by linarith) ht0
      _ = 16 * (t * a) * M := by ring
      _ ≤ 16 * η * M := by gcongr
  have q2 : (k : ℝ) * B * η ≤ ε * g / 1792 := by
    have h1 : η * (k * B + 1) ≤ ε * g / 1792 := by linarith
    nlinarith
  have h1 : (k : ℝ) * (7 * t * (2 * (4 * B / M))) ≤ ε / 2 := by
    calc (k : ℝ) * (7 * t * (2 * (4 * B / M))) = 56 * (k * B) * (t / M) := by ring
      _ ≤ 56 * (k * B) * (16 * η / g) := mul_le_mul_of_nonneg_left q1 (by positivity)
      _ = 896 * (k * B * η) / g := by ring
      _ ≤ 896 * (ε * g / 1792) / g := by gcongr
      _ = ε / 2 := by
        rw [div_eq_iff hg.ne']
        ring
  have q3 : (t : ℝ) * (M + 1) ≤ (g + 1) * p := by
    have h2 : (t * a) * ((M + 1) * a) ≤ 1 * (g + 1) :=
      mul_le_mul (ht.trans hη1) hM2 (by positivity) zero_le_one
    calc (t : ℝ) * (M + 1) = (t * a) * ((M + 1) * a) * a⁻¹ ^ 2 := by
          field_simp
      _ ≤ 1 * (g + 1) * a⁻¹ ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (g + 1) * p := by rw [hp, one_mul]
  have h2 : (k : ℝ) * (7 * t * (2 * (loss * (M + 1) / 4))) ≤ ε / 2 := by
    calc (k : ℝ) * (7 * t * (2 * (loss * (M + 1) / 4)))
        = 7 / 2 * k * loss * (t * (M + 1)) := by ring
      _ ≤ 7 / 2 * k * loss * ((g + 1) * p) := mul_le_mul_of_nonneg_left q3 (by positivity)
      _ = 7 / 2 * k * (g + 1) * (p * loss) := by ring
      _ ≤ ε / 2 := hloss
  calc (k : ℝ) * (7 * t * (2 * (4 * B / M + loss * (M + 1) / 4)))
      = k * (7 * t * (2 * (4 * B / M))) + k * (7 * t * (2 * (loss * (M + 1) / 4))) := by ring
    _ ≤ ε := by linarith

/-- **THE COMMON MODULUS OF THE CORRELATORS OF THE RUNGS AT THE CONFIGURATIONS WITH GAPS**, along a
    cold schedule, from their bounds on the shells at up to `2 k` points. -/
theorem exists_modulus_of_gaps (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ}
    [NeZero M₁] {b : ℝ} {e : ℕ → ℝ} (hcs : ColdSchedule F M₁ b e) {K : ℕ → ℕ}
    (hK : ∀ m, m ≤ K m) {k : ℕ}
    (hb : ∀ k' : ℕ, k' ≤ 2 * k → ShellBound (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k'))
    {g R : ℝ} (hg : 0 < g) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ m in atTop, ∀ n n' : Fin k → Cell,
      Gaps g (gridMidpointN (twoLoopSpacing ℓ M₁ m) k n) →
      ‖gridMidpointN (twoLoopSpacing ℓ M₁ m) k n‖ ≤ R →
      ‖gridMidpointN (twoLoopSpacing ℓ M₁ m) k n'
        - gridMidpointN (twoLoopSpacing ℓ M₁ m) k n‖ ≤ η →
      |rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k m n'
        - rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k m n| ≤ ε := by
  obtain ⟨β, hβ⟩ : ∃ β, β = faithfulTwoLoopBetaSchedule F b e := ⟨_, rfl⟩
  rw [← hβ] at hb ⊢
  obtain ⟨hpos, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  -- one bound at all lengths of the words
  obtain ⟨R', hR'⟩ : ∃ R', R' = 3 * R + 2 * g + 47 := ⟨_, rfl⟩
  have hR'0 : 0 < R' := by rw [hR']; linarith
  have hδ0 : 0 < g / 16 := by positivity
  have hS0 : 0 < 2 * (R' + 1) := by linarith
  choose! C hC using fun k' (hk' : k' ≤ 2 * k) ↦ hb k' hk' hδ0 hS0
  obtain ⟨B, hBdef⟩ : ∃ B, B = ∑ k' ∈ Finset.range (2 * k + 1), |C k'| := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hBk : ∀ k' ≤ 2 * k, C k' ≤ B := fun k' hk' ↦ by
    rw [hBdef]
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k' ↦ |C k'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk')))
  have hBm : ∀ᶠ m in atTop, ∀ k' ∈ Finset.range (2 * k + 1), ∀ n : Fin k' → Cell,
      OnShell (twoLoopSpacing ℓ M₁ m) (g / 16) (2 * (R' + 1)) n →
        |rungCorr F ℓ M₁ K β k' m n| ≤ B := by
    refine (Finset.eventually_all _).mpr fun k' hk' ↦ ?_
    have hk2 : k' ≤ 2 * k := Nat.le_of_lt_succ (Finset.mem_range.mp hk')
    filter_upwards [hC k' hk2] with m hm n hn
    exact (hm n hn).trans (hBk k' hk2)
  -- the move
  have hkB : 0 < 1792 * ((k : ℝ) * B + 1) := by positivity
  obtain ⟨η, hη⟩ : ∃ η, η = min (min 1 (g / 128)) (ε * g / (1792 * ((k : ℝ) * B + 1))) :=
    ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hη1 : η ≤ 1 := by
    rw [hη]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hηg : η ≤ g / 128 := by
    rw [hη]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hηε : η * (1792 * ((k : ℝ) * B + 1)) ≤ ε * g := by
    rw [← le_div_iff₀ hkB, hη]
    exact min_le_right _ _
  -- the loss
  have hloss : ∀ᶠ m in atTop, 7 / 2 * k * (g + 1) *
      ((4 : ℝ) ^ m * ((M₁ : ℝ) / ℓ) ^ 2 * rungLoss F ℓ M₁ K k m) ≤ ε / 2 := by
    have h1 := (tendsto_rungLoss F ℓ M₁ hK k (D := 4) (by norm_num)).const_mul
      (7 / 2 * k * (g + 1) * ((M₁ : ℝ) / ℓ) ^ 2)
    rw [mul_zero] at h1
    filter_upwards [h1.eventually_lt_const (half_pos hε)] with m hm
    refine (le_of_eq ?_).trans hm.le
    ring
  refine ⟨η, hη0, ?_⟩
  have hsmall : (0 : ℝ) < min 1 (g / 80) := lt_min one_pos (by positivity)
  filter_upwards [hBm, eventually_le_rungRadius hℓ M₁ hK R', hloss,
    ha0.eventually (gt_mem_nhds hsmall), eventually_ge_atTop 1] with m h1 h2 h3 h4 h5 n n' hgap
      hnR hnn
  obtain ⟨a, hadef⟩ : ∃ a, a = twoLoopSpacing ℓ M₁ m := ⟨_, rfl⟩
  have ha : 0 < a := by rw [hadef]; exact hpos m
  have ha' : a ≠ 0 := ha.ne'
  have hinv : a⁻¹ ^ 2 = (4 : ℝ) ^ m * ((M₁ : ℝ) / ℓ) ^ 2 := by
    rw [hadef]
    unfold twoLoopSpacing dyadicConfBase
    rw [inv_div, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
    push_cast
    ring
  rw [← hadef] at h1 h2 h4 hgap hnR hnn
  have ha1 : a ≤ 1 := (h4.trans_le (min_le_left _ _)).le
  have hag : a ≤ g / 80 := (h4.trans_le (min_le_right _ _)).le
  -- the three integers
  obtain ⟨t, ht⟩ : ∃ t, t = ⌊η / a⌋₊ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ⌊g / (8 * a)⌋₊ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ⌊R / a⌋ + 1 := ⟨_, rfl⟩
  have ht1 : (t : ℝ) * a ≤ η := by
    rw [ht, ← le_div_iff₀ ha]
    exact Nat.floor_le (by positivity)
  have e8 : g / (8 * a) * a = g / 8 := by field_simp
  have hM1 : (M : ℝ) * a ≤ g / 8 := by
    have h := mul_le_mul_of_nonneg_right
      (Nat.floor_le (by positivity : 0 ≤ g / (8 * a))) ha.le
    rwa [← hM, e8] at h
  have hM2 : g / 8 < ((M : ℝ) + 1) * a := by
    have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (g / (8 * a))) ha
    rwa [← hM, e8] at h
  have hM3 : g / 16 ≤ (M : ℝ) * a := by linarith
  have hM0 : (0 : ℝ) < M := by
    by_contra hcon
    have h := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) ha.le
    linarith
  have hr1 : (r : ℝ) * a ≤ R + a := by
    have h := mul_le_mul_of_nonneg_right (Int.floor_le (R / a)) ha.le
    have e9 : R / a * a = R := by field_simp
    rw [e9] at h
    rw [hr]
    push_cast
    linarith
  -- the cells
  have ht2 : ∀ i ν, |n' i ν - n i ν| ≤ (t : ℤ) := fun i ν ↦ by
    obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (abs_nonneg (n' i ν - n i ν))
    have h6 : |((n' i ν - n i ν : ℤ) : ℝ)| * a ≤ η := by
      have h7 := coord_le hnn i ν
      have e7 : gridMidpointN a k n' i ν - gridMidpointN a k n i ν
          = ((n' i ν - n i ν : ℤ) : ℝ) * a := by
        change ((n' i ν : ℝ) + 1 / 2) * a - ((n i ν : ℝ) + 1 / 2) * a = _
        push_cast
        ring
      rwa [e7, abs_mul, abs_of_pos ha] at h7
    have h8 : (v : ℝ) ≤ η / a := by
      rw [le_div_iff₀ ha]
      have h9 : |((n' i ν - n i ν : ℤ) : ℝ)| = v := by exact_mod_cast hv
      rwa [h9] at h6
    rw [hv, ht]
    exact_mod_cast Nat.le_floor h8
  have hin : ∀ i ν, |n i ν| ≤ r := fun i ν ↦ by
    have h6 : |((n i ν : ℝ) + 1 / 2) * a| ≤ R :=
      ((norm_le_pi_norm (gridMidpointN a k n i) ν).trans
        (norm_le_pi_norm (gridMidpointN a k n) i)).trans hnR
    rw [abs_mul, abs_of_pos ha, ← le_div_iff₀ ha] at h6
    have h7 : |(n i ν : ℝ)| ≤ |(n i ν : ℝ) + 1 / 2| + 1 / 2 := by
      have h8 := abs_add_le ((n i ν : ℝ) + 1 / 2) (-(1 / 2))
      rw [add_neg_cancel_right, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h8
      exact h8
    have h9 : |n i ν| - 1 ≤ ⌊R / a⌋ := by
      rw [Int.le_floor]
      push_cast
      linarith
    rw [hr]
    linarith
  have hgap' : Gap (4 * M + 32 * t + 20) n := by
    refine gap_of_gaps ha hgap ?_
    push_cast
    linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℤ, Λ = 3 * (r + 7 * t + 1) + 10 * M + 20 := ⟨_, rfl⟩
  have hΛa : (Λ : ℝ) * a ≤ R' := by
    rw [hΛ, hR']
    push_cast
    linarith
  have hΛr : Λ ≤ rungRadius M₁ K m := by
    have h6 : (Λ : ℝ) ≤ (rungRadius M₁ K m : ℝ) := ((le_div_iff₀ ha).mpr hΛa).trans h2
    exact_mod_cast h6
  have hmir := mirrors_mono (mirrors_of_rung F ℓ hcs K m (h5.trans (hK m)) k) hΛr
  rw [← hβ] at hmir
  have key := hmir.move (M := M) (by exact_mod_cast hM0) (B := B) (fun w hw hap hwin ↦ by
      obtain ⟨n₀, hn₀⟩ := exists_cfg w
      rw [← hn₀] at hap hwin ⊢
      rw [wordCorr_cfg]
      exact h1 w.card (Finset.mem_range.mpr (Nat.lt_succ_of_le hw)) n₀
        (onShell_of_apart ha hδ0.le (by exact_mod_cast hM3) (by linarith) hap hwin))
    (le_of_eq (Fintype.card_fin k)) ht2 hin hgap' hΛ.ge
  rw [wordCorr_cfg, wordCorr_cfg, Fintype.card_fin] at key
  exact key.trans (move_bound_le ha hg hB0 hmir.nonneg hM0 ht1 hη0.le hη1 hηε hM3
    (by linarith) hinv h3)

/-- **THE COMMON MODULUS ON THE SHELLS AT TWO POINTS**: the hypothesis `ShellModulus` at `k = 2` is
    a consequence of the bounds on the shells at up to four points along a cold schedule. -/
theorem shellModulus_two (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ}
    [NeZero M₁] {b : ℝ} {e : ℕ → ℝ} (hcs : ColdSchedule F M₁ b e) {K : ℕ → ℕ}
    (hK : ∀ m, m ≤ K m)
    (hb : ∀ k' : ℕ, k' ≤ 2 * 2 → ShellBound (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k')) :
    ShellModulus (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) 2) := by
  intro δ R hδ hR ε hε
  obtain ⟨η, hη, h⟩ := exists_modulus_of_gaps F hℓ hcs hK hb (half_pos hδ) hR hε
  refine ⟨η, hη, ?_⟩
  filter_upwards [h] with m hm n n' hn _ hnn
  obtain ⟨g, hg⟩ := exists_act_gaps (gridMidpointN (twoLoopSpacing ℓ M₁ m) 2 n)
  have h1 : Gaps (δ / 2) (gridMidpointN (twoLoopSpacing ℓ M₁ m) 2 fun l ↦ actIdx g (n l)) := by
    rw [gridMidpointN_actIdx]
    exact hg.mono (half_le_norm hδ (hn.1 0 1 (by decide)))
  have h2 : ‖gridMidpointN (twoLoopSpacing ℓ M₁ m) 2 fun l ↦ actIdx g (n l)‖ ≤ R := by
    rw [gridMidpointN_actIdx]
    refine (pi_norm_le_iff_of_nonneg hR.le).mpr fun l ↦ (norm_act_le g _).trans ?_
    exact (sq_le_sq₀ (norm_nonneg _) hR.le).mp ((norm_sq_le_sum_sq _).trans (hn.2 l))
  have h3 : ‖gridMidpointN (twoLoopSpacing ℓ M₁ m) 2 (fun l ↦ actIdx g (n' l))
      - gridMidpointN (twoLoopSpacing ℓ M₁ m) 2 fun l ↦ actIdx g (n l)‖ ≤ η := by
    rw [gridMidpointN_actIdx, gridMidpointN_actIdx]
    refine (pi_norm_le_iff_of_nonneg hη.le).mpr fun l ↦ ?_
    refine (norm_act_sub g _ _).le.trans ?_
    exact (norm_le_pi_norm (gridMidpointN (twoLoopSpacing ℓ M₁ m) 2 n'
      - gridMidpointN (twoLoopSpacing ℓ M₁ m) 2 n) l).trans hnn
  have key := hm _ _ h1 h2 h3
  rw [rungCorr_act, rungCorr_act, abs_sub_comm] at key
  exact key

end Modulus

/-! ## 4. Limits along an ultrafilter at the generic configurations -/

section Limits

variable {k : ℕ}

/-- **A LIMIT ALONG A FILTER OF THE RUNGS AT THE GENERIC CONFIGURATIONS**, along all cells whose
    midpoints tend to the configuration. -/
def GenericLimit (a : ℕ → ℝ) (S : ℕ → (Fin k → Cell) → ℝ) (U : Filter ℕ)
    (H : SpacetimeN k → ℝ) : Prop :=
  ∀ x : SpacetimeN k, Generic x → ∀ n : ℕ → Fin k → Cell,
    Tendsto (fun m ↦ gridMidpointN (a m) k (n m)) U (𝓝 x) →
      Tendsto (fun m ↦ S m (n m)) U (𝓝 (H x))

/-- **THE COMMON MODULUS AT EVERY GENERIC CONFIGURATION.** -/
def GenericModulus (a : ℕ → ℝ) (S : ℕ → (Fin k → Cell) → ℝ) : Prop :=
  ∀ x : SpacetimeN k, Generic x → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m in atTop,
    ∀ n n' : Fin k → Cell, ‖gridMidpointN (a m) k n - x‖ ≤ η →
      ‖gridMidpointN (a m) k n' - x‖ ≤ η → |S m n - S m n'| ≤ ε

/-- With a bound on the shells and the modulus there is a limit along every ultrafilter. -/
theorem exists_genericLimit {a : ℕ → ℝ} (ha : ∀ m, 0 < a m) (ha0 : Tendsto a atTop (𝓝 0))
    {S : ℕ → (Fin k → Cell) → ℝ} (hb : ShellBound a S) (hmod : GenericModulus a S)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ H : SpacetimeN k → ℝ, GenericLimit a S U H ∧ ∀ x, ¬Generic x → H x = 0 := by
  have haU : Tendsto a U (𝓝 0) := ha0.mono_left hU
  have hex : ∀ x : SpacetimeN k, ∃ y : ℝ,
      (Generic x → Tendsto (fun m ↦ S m (cellIdx (a m) k x)) U (𝓝 y)) ∧
        (¬Generic x → y = 0) := by
    intro x
    by_cases hx : Generic x
    · obtain ⟨δ, R, hδ, hR, hxδ, hxR⟩ := exists_shell_of_injective hx.injective
      obtain ⟨C, hC⟩ := hb (half_pos hδ) (by linarith : (0 : ℝ) < R + 1)
      have h1 : Set.Icc (-C) C ∈ U.map fun m ↦ S m (cellIdx (a m) k x) := by
        have h2 : ∀ᶠ m in (U : Filter ℕ), S m (cellIdx (a m) k x) ∈ Set.Icc (-C) C := by
          filter_upwards [hU hC, eventually_onShell hδ hR hxδ hxR (tendsto_midpoint ha haU x)]
            with m h3 h4
          exact abs_le.mp (h3 _ h4)
        exact h2
      obtain ⟨y, _, hy⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h1
      exact ⟨y, fun _ ↦ hy, fun h ↦ absurd hx h⟩
    · exact ⟨0, fun h ↦ absurd h hx, fun _ ↦ rfl⟩
  choose H hH h0 using hex
  refine ⟨H, fun x hx n hn ↦ ?_, h0⟩
  have hcell := tendsto_midpoint ha haU x
  have hsub : Tendsto (fun m ↦ S m (n m) - S m (cellIdx (a m) k x)) U (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη, hm⟩ := hmod x hx (ε / 2) (half_pos hε)
    filter_upwards [hU hm,
      (tendsto_iff_norm_sub_tendsto_zero.mp hn).eventually (gt_mem_nhds hη),
      (tendsto_iff_norm_sub_tendsto_zero.mp hcell).eventually (gt_mem_nhds hη)] with m h1 h2 h3
    rw [Real.dist_eq, sub_zero]
    exact (h1 _ _ h2.le h3.le).trans_lt (half_lt_self hε)
  have h := hsub.add (hH x hx)
  rw [zero_add] at h
  exact h.congr fun m ↦ sub_add_cancel _ _

/-- A limit is continuous at the generic configurations. -/
theorem GenericLimit.continuousAt {a : ℕ → ℝ} (ha : ∀ m, 0 < a m)
    (ha0 : Tendsto a atTop (𝓝 0)) {S : ℕ → (Fin k → Cell) → ℝ} (hmod : GenericModulus a S)
    {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop) {H : SpacetimeN k → ℝ}
    (hH : GenericLimit a S U H) {x : SpacetimeN k} (hx : Generic x) : ContinuousAt H x := by
  have haU : Tendsto a U (𝓝 0) := ha0.mono_left hU
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨η, hη, hm⟩ := hmod x hx (ε / 2) (half_pos hε)
  filter_upwards [hx.eventually, Metric.ball_mem_nhds x (half_pos hη)] with y hy hyx
  have h1 : ‖y - x‖ < η / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hyx
  have hcx := tendsto_midpoint ha haU x
  have hcy := tendsto_midpoint ha haU y
  have hle : |H y - H x| ≤ ε / 2 := by
    refine le_of_tendsto ((hH y hy _ hcy).sub (hH x hx _ hcx)).abs ?_
    filter_upwards [hU hm,
      (tendsto_iff_norm_sub_tendsto_zero.mp hcx).eventually (gt_mem_nhds hη),
      (tendsto_iff_norm_sub_tendsto_zero.mp hcy).eventually (gt_mem_nhds (half_pos hη))]
      with m h2 h3 h4
    refine h2 _ _ ?_ h3.le
    calc ‖gridMidpointN (a m) k (cellIdx (a m) k y) - x‖
        ≤ ‖gridMidpointN (a m) k (cellIdx (a m) k y) - y‖ + ‖y - x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η := by linarith
  rw [Real.dist_eq]
  exact hle.trans_lt (half_lt_self hε)

/-- **THE SUMS IN A MIRROR PASS TO THE LIMITS**: off the diagonal the values of the rungs converge,
    and on the diagonal the values of the rungs and of the limit are at most the bound of the rungs
    at half the separation. -/
theorem mirrorSums_of_rungs {a : ℕ → ℝ} (ha : ∀ m, 0 < a m) (ha0 : Tendsto a atTop (𝓝 0))
    {S : ∀ k : ℕ, ℕ → (Fin k → Cell) → ℝ} {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop)
    {H : ∀ k, SpacetimeN k → ℝ} (hH : ∀ k, GenericLimit a (S k) U (H k))
    (h0 : ∀ (k : ℕ) (x : SpacetimeN k), ¬Generic x → H k x = 0) {B : ℕ → ℝ → ℝ}
    (hB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ → ∀ {R : ℝ}, 0 < R → ∀ᶠ m in atTop,
      ∀ n : Fin k → Cell, OnShell (a m) δ R n → |S k m n| ≤ B k δ)
    (g : SignedPerm4) (A : Set Spacetime4)
    (hpos : ∀ {I : Type} (T : Finset I) (κ : I → ℕ) (w : ∀ i, SpacetimeN (κ i)) (c : I → ℝ),
      (∀ i ∈ T, ∀ l, w i l ∈ A) → ∃ e : ℕ → ℝ, Tendsto e U (𝓝 0) ∧ ∀ᶠ m in U,
        -(e m) ≤ ∑ i ∈ T, ∑ j ∈ T, c i * c j * S (κ i + κ j) m
          (Fin.append (fun l ↦ actIdx g (cellIdx (a m) (κ i) (w i) l))
            (cellIdx (a m) (κ j) (w j)))) :
    MirrorSums H (fun k δ ↦ 2 * |B k (δ / 2)|) (fun v ↦ (g • v : Spacetime4)) A := by
  classical
  intro I T κ w δ c hA hG hδ hsep
  obtain ⟨e, he0, he⟩ := hpos T κ w c hA
  have haU : Tendsto a U (𝓝 0) := ha0.mono_left hU
  obtain ⟨V, hV⟩ : ∃ V : I → I → ℕ → ℝ, ∀ i j m, V i j m = S (κ i + κ j) m
      (Fin.append (fun l ↦ actIdx g (cellIdx (a m) (κ i) (w i) l))
        (cellIdx (a m) (κ j) (w j))) := ⟨_, fun _ _ _ ↦ rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : I → I → ℝ, ∀ i j, W i j = H (κ i + κ j)
      (Fin.append (fun l ↦ (g • w i l : Spacetime4)) (w j)) := ⟨_, fun _ _ ↦ rfl⟩
  have hcell : ∀ i, Tendsto (fun m ↦ gridMidpointN (a m) (κ i) (cellIdx (a m) (κ i) (w i))) U
      (𝓝 (w i)) := fun i ↦ tendsto_midpoint ha haU (w i)
  have hpair : ∀ i j, Tendsto (fun m ↦ gridMidpointN (a m) (κ i + κ j)
      (Fin.append (fun l ↦ actIdx g (cellIdx (a m) (κ i) (w i) l))
        (cellIdx (a m) (κ j) (w j)))) U
      (𝓝 (Fin.append (fun l ↦ (g • w i l : Spacetime4)) (w j))) := fun i j ↦
    tendsto_midpoint_append (tendsto_midpoint_act g (hcell i)) (hcell j)
  have hdiag : ∀ i ∈ T, ∀ᶠ m in U, |V i i m| ≤ |B (κ i + κ i) (δ i / 2)| := by
    intro i hi
    have hx : (Fin.append (fun l ↦ (g • w i l : Spacetime4)) (w i)
        : SpacetimeN (κ i + κ i)) ∈ offDiagShell4D (κ i + κ i) (δ i) := fun p q hpq ↦
      (pow_le_pow_left₀ (hδ i hi).le (hsep i hi p q hpq) 2).trans (norm_sq_le_sum_sq _)
    obtain ⟨_, R, -, hR, -, hxR⟩ :=
      exists_shell_of_injective (injective_of_mem_offDiagShell4D (hδ i hi) hx)
    filter_upwards [eventually_onShell (hδ i hi) hR hx hxR (hpair i i),
      hU (hB (κ i + κ i) (half_pos (hδ i hi)) (by linarith : (0 : ℝ) < R + 1))] with m h1 h2
    rw [hV]
    exact (h2 _ h1).trans (le_abs_self _)
  have hWd : ∀ i ∈ T, -|B (κ i + κ i) (δ i / 2)| ≤ W i i := by
    intro i hi
    rw [hW]
    by_cases hx : Generic (k := κ i + κ i) (Fin.append (fun l ↦ (g • w i l : Spacetime4)) (w i))
    · have h1 := (hH _ _ hx _ (hpair i i)).abs
      refine neg_le_of_abs_le (le_of_tendsto h1 ?_)
      filter_upwards [hdiag i hi] with m hm
      rwa [hV] at hm
    · rw [h0 _ _ hx]
      exact neg_nonpos.mpr (abs_nonneg _)
  have hoff : Tendsto (fun m ↦ ∑ i ∈ T, ∑ j ∈ T.erase i, c i * c j * V i j m) U
      (𝓝 (∑ i ∈ T, ∑ j ∈ T.erase i, c i * c j * W i j)) := by
    refine tendsto_finsetSum _ fun i hi ↦ tendsto_finsetSum _ fun j hj ↦ ?_
    simp only [hV, hW]
    exact (hH _ _ (hG i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm) _
      (hpair i j)).const_mul _
  have split : ∀ f : I → I → ℝ, ∑ i ∈ T, ∑ j ∈ T, f i j
      = ∑ i ∈ T, f i i + ∑ i ∈ T, ∑ j ∈ T.erase i, f i j := fun f ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ (Finset.add_sum_erase T (f i) hi).symm
  have h1 : -∑ i ∈ T, c i ^ 2 * |B (κ i + κ i) (δ i / 2)|
      ≤ ∑ i ∈ T, ∑ j ∈ T.erase i, c i * c j * W i j := by
    have hlow : Tendsto (fun m ↦ -(e m) - ∑ i ∈ T, c i ^ 2 * |B (κ i + κ i) (δ i / 2)|) U
        (𝓝 (-∑ i ∈ T, c i ^ 2 * |B (κ i + κ i) (δ i / 2)|)) := by
      have h := he0.neg.sub_const (∑ i ∈ T, c i ^ 2 * |B (κ i + κ i) (δ i / 2)|)
      rwa [neg_zero, zero_sub] at h
    refine le_of_tendsto_of_tendsto hlow hoff ?_
    filter_upwards [he, (Finset.eventually_all T).mpr hdiag] with m h2 h3
    simp only [← hV] at h2
    rw [split] at h2
    have h4 : ∑ i ∈ T, c i * c i * V i i m
        ≤ ∑ i ∈ T, c i ^ 2 * |B (κ i + κ i) (δ i / 2)| := Finset.sum_le_sum fun i hi ↦ by
      rw [← sq]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h3 i hi)) (sq_nonneg _)
    linarith
  have h5 : -∑ i ∈ T, c i ^ 2 * |B (κ i + κ i) (δ i / 2)| ≤ ∑ i ∈ T, c i * c i * W i i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← sq, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (hWd i hi) (sq_nonneg _)
  have h6 : ∑ i ∈ T, c i ^ 2 * (2 * |B (κ i + κ i) (δ i / 2)|)
      = 2 * ∑ i ∈ T, c i ^ 2 * |B (κ i + κ i) (δ i / 2)| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  change -∑ i ∈ T, c i ^ 2 * (2 * |B (κ i + κ i) (δ i / 2)|) ≤ ∑ i ∈ T, ∑ j ∈ T, c i * c j
    * H (κ i + κ j) (Fin.append (fun l ↦ (g • w i l : Spacetime4)) (w j))
  simp only [← hW]
  rw [h6, split]
  linarith

end Limits

/-! ## 5. The limits of the correlators of the rungs -/

section Rungs

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- **THE CORRELATORS OF THE RUNGS HAVE A COMMON MODULUS AT EVERY GENERIC CONFIGURATION**, along a
    cold schedule, from their bounds on the shells. -/
theorem genericModulus_rungCorr (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ}
    [NeZero M₁] {b : ℝ} {e : ℕ → ℝ} (hcs : ColdSchedule F M₁ b e) {K : ℕ → ℕ}
    (hK : ∀ m, m ≤ K m) {k : ℕ}
    (hb : ∀ k' : ℕ, k' ≤ 2 * k → ShellBound (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k')) :
    GenericModulus (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) := by
  intro x hx ε hε
  obtain ⟨g, hg, hxg⟩ := exists_gaps hx
  obtain ⟨η₀, hη₀, h⟩ := exists_modulus_of_gaps F hℓ hcs hK hb (half_pos hg)
    (R := ‖x‖ + 1) (by positivity) hε
  obtain ⟨η, hη⟩ : ∃ η, η = min (min (g / 8) 1) (η₀ / 2) := ⟨_, rfl⟩
  have h1 : η ≤ g / 8 := by
    rw [hη]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have h2 : η ≤ 1 := by
    rw [hη]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have h3 : η ≤ η₀ / 2 := by
    rw [hη]
    exact min_le_right _ _
  refine ⟨η, by rw [hη]; exact lt_min (lt_min (by positivity) one_pos) (half_pos hη₀), ?_⟩
  filter_upwards [h] with m hm n n' hn hn'
  rw [abs_sub_comm]
  refine hm n n' ((hxg.near hn).mono (by linarith)) ?_ ?_
  · have h4 := norm_add_le (gridMidpointN (twoLoopSpacing ℓ M₁ m) k n - x) x
    rw [sub_add_cancel] at h4
    linarith
  · have h4 := norm_sub_le_norm_sub_add_norm_sub (gridMidpointN (twoLoopSpacing ℓ M₁ m) k n') x
      (gridMidpointN (twoLoopSpacing ℓ M₁ m) k n)
    rw [norm_sub_rev x] at h4
    linarith

variable (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
  (β : ℕ → ℝ) {k : ℕ} {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop)

include hℓ hU

/-- A limit at the generic configurations is invariant under the moves of the space. -/
theorem genericLimit_add {H : SpacetimeN k → ℝ}
    (hH : GenericLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β k) U H) (v : Spacetime4)
    {x : SpacetimeN k} (hx : Generic x) : H (fun i ↦ x i + v) = H x := by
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
  exact tendsto_nhds_unique (hH _ (hx.add v) _ hmid)
    ((hH x hx _ hcell).congr fun m ↦ (rungCorr_shift F ℓ M₁ K β k m _ _).symm)

/-- It is invariant under the signed permutations of the axes that keep the second axis. -/
theorem genericLimit_act {H : SpacetimeN k → ℝ}
    (hH : GenericLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β k) U H) (g : SignedPerm4)
    (hg : g.perm 2 = 2) {x : SpacetimeN k} (hx : Generic x) : H (fun i ↦ g • x i) = H x := by
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hcell := tendsto_midpoint ha (ha0.mono_left hU) x
  exact tendsto_nhds_unique (hH _ (hx.act hg) _ (tendsto_midpoint_act g hcell))
    ((hH x hx _ hcell).congr fun m ↦ (rungCorr_act F ℓ M₁ K β k m g _).symm)

omit [T2Space G] [SecondCountableTopology G] in
/-- It is invariant under the order of the points. -/
theorem genericLimit_perm {H : SpacetimeN k → ℝ}
    (hH : GenericLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β k) U H)
    (π : Equiv.Perm (Fin k)) {x : SpacetimeN k} (hx : Generic x) :
    H (fun i ↦ x (π i)) = H x := by
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hcell := tendsto_midpoint ha (ha0.mono_left hU) x
  have hp : Tendsto (fun m ↦ gridMidpointN (twoLoopSpacing ℓ M₁ m) k fun i ↦
      cellIdx (twoLoopSpacing ℓ M₁ m) k x (π i)) U (𝓝 fun i ↦ x (π i)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mp hcell (π i)
  exact tendsto_nhds_unique (hH _ (hx.comp π.injective) _ hp)
    ((hH x hx _ hcell).congr fun m ↦ (rungCorr_perm F ℓ M₁ K β k m π _).symm)

/-- **THE SUMS IN THE MIRROR OF THE TIME** for the limits at the generic configurations. -/
theorem time_mirrorSums (hK : Tendsto K atTop atTop) {H : ∀ k, SpacetimeN k → ℝ}
    (hH : ∀ k, GenericLimit (twoLoopSpacing ℓ M₁) (rungCorr F ℓ M₁ K β k) U (H k))
    (h0 : ∀ (k : ℕ) (x : SpacetimeN k), ¬Generic x → H k x = 0) {B : ℕ → ℝ → ℝ}
    (hB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ → ∀ {R : ℝ}, 0 < R → ∀ᶠ m in atTop, ∀ n : Fin k → Cell,
      OnShell (twoLoopSpacing ℓ M₁ m) δ R n → |rungCorr F ℓ M₁ K β k m n| ≤ B k δ) :
    MirrorSums H (fun k δ ↦ 2 * |B k (δ / 2)|) (fun v ↦ (reflAxis 0 • v : Spacetime4))
      {v | 0 < v 0} := by
  obtain ⟨ha, hprod, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  refine mirrorSums_of_rungs ha ha0 hU hH h0 hB (reflAxis 0) _ fun {I} T κ w c hA ↦
    ⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩
  have hside : Tendsto (fun m ↦ (2 : ℝ) ^ K m * ℓ) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hK).atTop_mul_const hℓ
  have hev : ∀ᶠ m in atTop, ∀ i ∈ T, ∀ l,
      0 ≤ cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l 0 ∧
        cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l 0
          < (2 ^ K m * dyadicConfBase M₁ m : ℕ) := by
    refine (Finset.eventually_all T).mpr fun i hi ↦ eventually_all.mpr fun l ↦ ?_
    filter_upwards [hside.eventually_gt_atTop (w i l 0)] with m hm
    have ht : 0 < w i l 0 := hA i hi l
    refine ⟨Int.floor_nonneg.mpr (div_nonneg ht.le (ha m).le), ?_⟩
    rw [cellIdx, Int.floor_lt, div_lt_iff₀ (ha m)]
    push_cast
    rw [mul_assoc, hprod m]
    exact hm
  filter_upwards [hU hev] with m hm
  exact (neg_nonpos.mpr le_rfl).trans (time_mirror_at_rung F ℓ M₁ K β m T κ _ c hm)

end Rungs

section Schedule

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- **THE SUMS IN THE MIRROR OF THE EXCHANGE** for the limits at the generic configurations, along a
    cold schedule. -/
theorem exchange_mirrorSums (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ}
    [NeZero M₁] {b : ℝ} {e : ℕ → ℝ} (hcs : ColdSchedule F M₁ b e) {K : ℕ → ℕ}
    (hK : ∀ m, m ≤ K m) {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop) {H : ∀ k, SpacetimeN k → ℝ}
    (hH : ∀ k, GenericLimit (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) U (H k))
    (h0 : ∀ (k : ℕ) (x : SpacetimeN k), ¬Generic x → H k x = 0) {B : ℕ → ℝ → ℝ}
    (hB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ → ∀ {R : ℝ}, 0 < R → ∀ᶠ m in atTop, ∀ n : Fin k → Cell,
      OnShell (twoLoopSpacing ℓ M₁ m) δ R n →
        |rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k m n| ≤ B k δ) :
    MirrorSums H (fun k δ ↦ 2 * |B k (δ / 2)|) (fun v ↦ (exch • v : Spacetime4))
      {v | v 1 < v 0} := by
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  refine mirrorSums_of_rungs ha ha0 hU hH h0 hB exch _ fun {I} T κ w c hA ↦
    ⟨_, (tendsto_loss F ℓ M₁ hK T κ c).mono_left hU, ?_⟩
  have hev : ∀ᶠ m in atTop, ∀ i ∈ T, ∀ l, (∀ ν,
      1 ≤ cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l ν
          + (2 ^ (K m - 1) * dyadicConfBase M₁ m / 2 : ℕ) ∧
        cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l ν
          + (2 ^ (K m - 1) * dyadicConfBase M₁ m / 2 : ℕ) + 1
          ≤ (2 ^ (K m - 1) * dyadicConfBase M₁ m - 1 : ℕ)) ∧
      cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l 1 + 3
        ≤ cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l 0 :=
    (Finset.eventually_all T).mpr fun i hi ↦ eventually_all.mpr fun l ↦
      (eventually_all.mpr fun ν ↦ eventually_in_corner hℓ M₁ hK (w i l ν)).and
        (eventually_ahead hℓ M₁ (hA i hi l))
  filter_upwards [hU hev, hU (eventually_ge_atTop 1)] with m hm hm1
  have hq : 0 < 2 ^ (K m - 1) * dyadicConfBase M₁ m :=
    Nat.mul_pos (Nat.two_pow_pos _) (dyadicConfBase_pos (NeZero.pos M₁) m)
  have h1 := exchange_mirror_at_rung F ℓ hcs K m (hm1.trans (hK m))
    (r := 2 ^ (K m - 1) * dyadicConfBase M₁ m - 1) (by omega) T κ
    (fun i l ↦ cellIdx (twoLoopSpacing ℓ M₁ m) (κ i) (w i) l
      + fun _ ↦ ((2 ^ (K m - 1) * dyadicConfBase M₁ m / 2 : ℕ) : ℤ)) c fun i hi l ↦
      ⟨fun ν ↦ (hm i hi l).1 ν, by
        have h := (hm i hi l).2
        simp only [Pi.add_apply]
        linarith⟩
  refine h1.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [← rungCorr_shift F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) (κ i + κ j) m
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

/-- **THE PRODUCT BOUND PASSES TO THE LIMITS** at the generic configurations. -/
theorem productBound_genericLimit {k : ℕ} {a : ℕ → ℝ} (ha : ∀ m, 0 < a m)
    (ha0 : Tendsto a atTop (𝓝 0)) {S : ℕ → (Fin k → Cell) → ℝ} {s K₀ : ℝ}
    (h : ProductBound a S s K₀) {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop)
    {H : SpacetimeN k → ℝ} (hH : GenericLimit a S U H) {x : SpacetimeN k} (hx : Generic x) :
    |H x| ≤ K₀ ^ k * ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ (-s)) := by
  obtain ⟨δ, R, hδ, hR, hxδ, hxR⟩ := exists_shell_of_injective hx.injective
  have hn := tendsto_midpoint ha (ha0.mono_left hU) x
  have h2 : Tendsto (fun m ↦ K₀ ^ k * ∏ i, (1 + ∑ j ∈ Finset.univ.erase i,
      ‖gridMidpointN (a m) k (cellIdx (a m) k x) i
        - gridMidpointN (a m) k (cellIdx (a m) k x) j‖ ^ (-s))) U
      (𝓝 (K₀ ^ k * ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ (-s)))) := by
    refine Tendsto.const_mul _ (tendsto_finsetProd _ fun i _ ↦ Tendsto.const_add _
      (tendsto_finsetSum _ fun j hj ↦ ?_))
    have h3 := tendsto_pi_nhds.mp hn
    refine ((h3 i).sub (h3 j)).norm.rpow_const (Or.inl ?_)
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦
      Finset.ne_of_mem_erase hj (hx.injective h).symm)
  refine le_of_tendsto_of_tendsto (hH x hx _ hn).abs h2 ?_
  filter_upwards [hU (h (half_pos hδ) (by linarith : (0 : ℝ) < R + 1)),
    eventually_onShell hδ hR hxδ hxR hn] with m g1 g2
  exact g1 _ g2

/-- **THE LIMITS OF THE CORRELATORS OF THE RUNGS ARE A FAMILY WITH TWO MIRRORS OFF A NULL SET**,
    along a cold schedule and every ultrafilter of the rungs, from the bound off the diagonal at
    every number of points, the law of the two-point functions near the axis of the time and the
    product bound from three points on. No modulus is among the hypotheses. -/
theorem exists_genericFamily (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ}
    [NeZero M₁] {b : ℝ} {e : ℕ → ℝ} (hcs : ColdSchedule F M₁ b e) {K : ℕ → ℕ}
    (hK : ∀ m, m ≤ K m) {B : ℕ → ℝ → ℝ}
    (hoff : ∀ (k : ℕ) {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) →
      |siteCorr F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
          (faithfulTwoLoopBetaSchedule F b e m)
          (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ B k δ)
    {C₁ : ℝ} {N : ℕ} (hB : ∀ δ : ℝ, 0 < δ → B 2 (δ / 2) ≤ C₁ * (1 + ((δ ^ 2) ^ N)⁻¹))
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
    {s K₀ : ℝ} (hs4 : 4 ≤ s) (hK₀ : 0 ≤ K₀)
    (hb : ∀ k : ℕ, 3 ≤ k → ProductBound (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) s K₀)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ (H : ∀ k, SpacetimeN k → ℝ) (K₁ : ℝ) (D : ℕ → ℝ → ℝ),
      (∀ k, GenericLimit (twoLoopSpacing ℓ M₁)
        (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) U (H k)) ∧
          GenericFamily H s K₁ D := by
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have haU : Tendsto (twoLoopSpacing ℓ M₁) U (𝓝 0) := ha0.mono_left hU
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  have hshell : ∀ k, ShellBound (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) := fun k ↦
    shellBound_rungCorr_of_offDiag_bound F hℓ M₁ hKtop (faithfulTwoLoopBetaSchedule F b e) k
      (fun {_} hδ ↦ hoff k hδ)
  have hmod : ∀ k, GenericModulus (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) := fun k ↦
    genericModulus_rungCorr F hℓ hcs hK fun k' _ ↦ hshell k'
  choose H hH h0 using fun k ↦ exists_genericLimit ha ha0 (hshell k) (hmod k) U hU
  -- two points
  obtain ⟨G₂, hG₂⟩ := exists_filterLimit ha ha0 (hshell 2)
    (shellModulus_two F hℓ hcs hK fun k' _ ↦ hshell k') U hU
  obtain ⟨C, hC⟩ := (twoMirrorPositive_sepFun F hℓ hcs hK (fun {_} hδ ↦ hoff 2 hδ) hB hc hlat
    hU hG₂).bound
  have hC' : ∀ v : Spacetime4, v ≠ 0 →
      |sepFun G₂ v| ≤ |C| * (1 + ((∑ μ, v μ ^ 2) ^ 4)⁻¹) := fun v hv ↦
    (hC v hv).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hK₁ : K₀ ≤ K₀ + 2 * |C| + 1 := by linarith [abs_nonneg C]
  have hK₁0 : 0 ≤ K₀ + 2 * |C| + 1 := by linarith [abs_nonneg C]
  have hK2 : 2 * |C| ≤ (K₀ + 2 * |C| + 1) ^ 2 := by nlinarith [abs_nonneg C]
  have hprod : ∀ (k : ℕ) (x : SpacetimeN k),
      0 ≤ ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ (-s)) := fun k x ↦
    Finset.prod_nonneg fun i _ ↦ add_nonneg zero_le_one
      (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hzero : ∀ x : SpacetimeN 0, H 0 x = 1 := fun x ↦
    tendsto_nhds_unique (hH 0 x (fun i ↦ i.elim0) _ (tendsto_midpoint ha haU x))
      (tendsto_const_nhds.congr fun m ↦ (rungCorr_zero F ℓ M₁ K _ m _).symm)
  have hbound : ∀ (k : ℕ) (x : SpacetimeN k), Generic x →
      |H k x| ≤ (K₀ + 2 * |C| + 1) ^ k *
        ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ (-s)) := by
    intro k
    match k with
    | 0 =>
      intro x _
      rw [hzero, abs_one, pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty]
    | 1 =>
      intro x hx
      have h2 : H 1 x = 0 := tendsto_nhds_unique (hH 1 x hx _ (tendsto_midpoint ha haU x))
        (tendsto_const_nhds.congr fun m ↦ (rungCorr_one F ℓ M₁ K _ m _).symm)
      rw [h2, abs_zero]
      exact mul_nonneg (pow_nonneg hK₁0 1) (hprod 1 x)
    | 2 =>
      intro x hx
      have hne : x 0 ≠ x 1 := fun h ↦ absurd (hx.injective h) (by decide)
      have e0 : H 2 x = G₂ x := tendsto_nhds_unique (hH 2 x hx _ (tendsto_midpoint ha haU x))
        (hG₂ x hx.injective _ (tendsto_midpoint ha haU x))
      have e1 : x = ![x 0, x 1] := by
        funext i
        fin_cases i <;> rfl
      have h1 : H 2 x = sepFun G₂ (x 1 - x 0) :=
        e0.trans ((congrArg G₂ e1).trans (limit_eq_sepFun F hℓ M₁ K _ hU hG₂ hne))
      have hv : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have h2 := two_point_product_form (abs_nonneg C) hs4 hC' hv
      have hq : 0 ≤ ‖x 1 - x 0‖ ^ (-s) := Real.rpow_nonneg (norm_nonneg _) _
      have hq0 : ‖x 1 - x 0‖ ^ (-s) ≤
          ∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖x 0 - x j‖ ^ (-s) := by
        rw [norm_sub_rev (x 1) (x 0)]
        exact Finset.single_le_sum (f := fun j ↦ ‖x 0 - x j‖ ^ (-s))
          (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (1 : Fin 2)⟩)
      have hq1 : ‖x 1 - x 0‖ ^ (-s) ≤
          ∑ j ∈ Finset.univ.erase (1 : Fin 2), ‖x 1 - x j‖ ^ (-s) :=
        Finset.single_le_sum (f := fun j ↦ ‖x 1 - x j‖ ^ (-s))
          (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (0 : Fin 2)⟩)
      have hsq : 0 ≤ (1 + ‖x 1 - x 0‖ ^ (-s)) * (1 + ‖x 1 - x 0‖ ^ (-s)) :=
        mul_nonneg (by linarith) (by linarith)
      rw [h1, Fin.prod_univ_two]
      calc |sepFun G₂ (x 1 - x 0)|
          ≤ 2 * |C| * ((1 + ‖x 1 - x 0‖ ^ (-s)) * (1 + ‖x 1 - x 0‖ ^ (-s))) := h2
        _ ≤ (K₀ + 2 * |C| + 1) ^ 2 *
              ((1 + ‖x 1 - x 0‖ ^ (-s)) * (1 + ‖x 1 - x 0‖ ^ (-s))) :=
            mul_le_mul_of_nonneg_right hK2 hsq
        _ ≤ (K₀ + 2 * |C| + 1) ^ 2 *
              ((1 + ∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖x 0 - x j‖ ^ (-s)) *
                (1 + ∑ j ∈ Finset.univ.erase (1 : Fin 2), ‖x 1 - x j‖ ^ (-s))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
              (sq_nonneg _)
    | k + 3 =>
      intro x hx
      have h1 := productBound_genericLimit ha ha0 (@hb (k + 3) (by omega)) hU (hH (k + 3)) hx
      exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK₀ hK₁ _) (hprod _ x))
  have hBk : ∀ (k : ℕ) {δ : ℝ}, 0 < δ → ∀ {R : ℝ}, 0 < R → ∀ᶠ m in atTop,
      ∀ n : Fin k → Cell, OnShell (twoLoopSpacing ℓ M₁ m) δ R n →
        |rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k m n| ≤ B k δ :=
    fun k {_} hδ {_} hR ↦ uniform_shell_bound_of_offDiag_bound F hℓ M₁ hKtop
      (faithfulTwoLoopBetaSchedule F b e) k (fun {_} hδ' ↦ hoff k hδ') hδ hR
  exact ⟨H, K₀ + 2 * |C| + 1, fun k δ ↦ 2 * |B k (δ / 2)|, hH,
    { cont := fun k _ hx ↦ (hH k).continuousAt ha ha0 (hmod k) hU hx
      off := h0
      zero := hzero
      add := fun k _ v hx ↦ genericLimit_add F hℓ M₁ K _ hU (hH k) v hx
      act := fun k g _ hg hx ↦ genericLimit_act F hℓ M₁ K _ hU (hH k) g hg hx
      perm := fun k π _ hx ↦ genericLimit_perm F hℓ M₁ K _ hU (hH k) π hx
      time := time_mirrorSums F hℓ M₁ K _ hU hKtop hH h0 hBk
      exch := exchange_mirrorSums F hℓ hcs hK hU hH h0 hBk
      nonneg := hK₁0
      bound := hbound }⟩

/-- **THE CORRELATORS OF THE RUNGS AND THEIR TURNS HAVE ONE LIMIT**: at a generic configuration over
    distinct places of the plane of the time and the first axis whose turn is generic, the
    difference of the values of the rungs at the two configurations tends to zero ALONG THE FULL
    SEQUENCE of the rungs. No modulus is among the hypotheses. -/
theorem tendsto_turn_sub (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ}
    [NeZero M₁] {b : ℝ} {e : ℕ → ℝ} (hcs : ColdSchedule F M₁ b e) {K : ℕ → ℕ}
    (hK : ∀ m, m ≤ K m) {B : ℕ → ℝ → ℝ}
    (hoff : ∀ (k : ℕ) {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ M₁ m / 4) →
      |siteCorr F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m)
          (faithfulTwoLoopBetaSchedule F b e m)
          (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ B k δ)
    {C₁ : ℝ} {N : ℕ} (hB : ∀ δ : ℝ, 0 < δ → B 2 (δ / 2) ≤ C₁ * (1 + ((δ ^ 2) ^ N)⁻¹))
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
    {s K₀ : ℝ} (hs4 : 4 ≤ s) (hs5 : s < 5) (hK₀ : 0 ≤ K₀)
    (hb : ∀ k : ℕ, 3 ≤ k → ProductBound (twoLoopSpacing ℓ M₁)
      (rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k) s K₀)
    {k : ℕ} {x : SpacetimeN k} (θ : ℝ) (hx : Generic x)
    (hx' : Generic (rotPlane (0 : Fin 4) 1 θ x))
    (hp : Function.Injective fun j ↦ under (x j)) :
    Tendsto (fun m ↦ rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k m
        (cellIdx (twoLoopSpacing ℓ M₁ m) k (rotPlane (0 : Fin 4) 1 θ x))
      - rungCorr F ℓ M₁ K (faithfulTwoLoopBetaSchedule F b e) k m
        (cellIdx (twoLoopSpacing ℓ M₁ m) k x)) atTop (𝓝 0) := by
  obtain ⟨ha, -, -, ha0⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun U hU ↦ ?_
  have haU : Tendsto (twoLoopSpacing ℓ M₁) U (𝓝 0) := ha0.mono_left hU
  obtain ⟨H, K₁, D, hH, hF⟩ := exists_genericFamily F hℓ hcs hK hoff hB hc hlat hs4 hK₀ hb U hU
  have h := (hH k _ hx' _ (tendsto_midpoint ha haU _)).sub
    (hH k x hx _ (tendsto_midpoint ha haU x))
  rwa [hF.turn_invariant (by linarith) hs5 θ hx hx' hp, sub_self] at h

end Schedule

end

end Aperanton.LimitsOfTheCorrelatorsWithNoModulus4D
