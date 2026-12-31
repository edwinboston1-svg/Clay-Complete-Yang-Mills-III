/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.IndependentStatesOfTheScalarFieldFromPowersOfTheLatticeLaplacianAlongASchedule4D

/-!
# Powers of the lattice Laplacian in the rows of words and loops, and their families

Namespace `Aperanton.FamiliesOfRows4D`.

A row of the lattice renormalization package holds an operator (a word of displaced plaquettes or a
monomial of closed loops) with coefficient one and a list of lower operators with coefficients. Here
the lists hold the steps of the powers of the lattice Laplacian of the plaquette. The raw field of
the row is then the field of the operator plus a multiple of a power of the lattice Laplacian of the
scalar field, exactly, at every spacing and every field; and one choice of the coefficients zero or
one makes a whole family of rows independent.

## What it proves

1. `lapSteps j`: the steps of the `j`-th power of the lattice Laplacian of `ℤ⁴` with their
   coefficients. Their absolute coefficients add up to `16 ^ j` (`sum_abs_lapSteps`), they reach at
   most the distance `j` (`reach_lapSteps`), and their sum over the 384 signed permutations is the
   power of the Laplacian (`sum_lapSteps_turn`).
2. `lapWords j κ`, `lapLoops j κ`: these steps as entries of the row of a word and of a loop. They
   are admitted at every word and loop whose reach is larger than theirs
   (`tunedPlaqSubValid_append_lapWords`, `tunedLoopSubValid_append_lapLoops`).
   `displacedPlaqCombo_append_lapWords`, `closedLoopPolyCombo_append_lapLoops`: they add to the
   combination of the row `κ · 384 s(1)` times the `j`-th power of the lattice Laplacian of the cube
   field.
3. `centredShiftScale_lapField_iterate`: centring and scaling commute with the powers of the
   Laplacian. `wordRowField_add_lap`, `loopRowField_add_lap`: THE FIELD OF THE ROW with the
   entries is the field of the row without them plus `c` times the field of the `j`-th power of the
   Laplacian of the scalar field in units of the spacing.
4. `exists_zero_or_one_det`: for two square matrices `X`, `E` of the size `D` there are coefficients
   `c i`, each zero or one, with `|det E| ≤ 2 ^ D |det (X i + c i E i)|`.
5. `AlignedFamily`, `exists_alignedFamily`, `family_floor_of_aligned`: hence for ANY fields `X i`
   there are such coefficients at every rung for which the channels with the raw fields
   `X i + c i` (power `i` of the Laplacian of the scalar field) have a floor of the determinant of
   their overlaps with the scalar channel, as soon as the powers themselves have one (root 2756).
6. `famWord`, `famLoop`: in every dimension `D` a family of `D` words of `D + 1` plaquettes and a
   family of `D` products of `D + 1` plaquette loops, at different places on the time axis, all
   different (`famWord_injective`, `famLoop_injective`), proper and not constant (`famWord_proper`,
   `famLoop_nontrivial`), with the order `i` of the power their rows carry (`wordOrder`,
   `loopOrder`).

## The constants at the values the hypotheses force

With the multiplier `Z = ζ a⁻ᴾ` of a row the coefficient of the entries is
`κ = c k a^(P - 4 - 2 j) / (384 s(1) ζ)`, `k` the constant of the scale of the scalar field
(`mul_lapCoefficient`, `lapCoefficient_poly`). At the families of 6 the exponent `P` is at least
`4 (D + 1)` and `j < D`: the coefficients of the entries fall at least like `a²`, while the operator
of the row keeps the coefficient one.

## The controls

With `j = 0` the entries are the single plaquette of root 2735. The number `16 ^ j` of 1 is
reached by the alternating field; `8 ^ j` in its place is false: that is the forged claim. For a
matrix `E` with two equal rows the determinant of `E` is zero and 4 claims nothing.

## The field it works towards

The independent families of channels (`ChannelFamiliesOfTheTowerAtTheLatticeHyp`) in the third
premise of the end theorems of SU(2).
-/

set_option autoImplicit false

namespace Aperanton.FamiliesOfRows4D

noncomputable section

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TunedTowerWithLoopSubtractions4D
open Aperanton.QuotientCoverAndUVEquiv4D
  (continuous_displacedPlaqCombo continuous_closedLoopPolyCombo)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.ChannelFamiliesFromLatticeOverlaps4D
open Aperanton.AlignedRows4D
open Aperanton.IndependentScalarStates4D

/-! ## Section 1. The steps of the powers of the lattice Laplacian -/

section Steps

/-- The linear part of the action of a signed permutation on a displacement. -/
def turn (g : SignedPerm4) (δ : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun α ↦ if g.neg α then -δ (g.perm α) else δ (g.perm α)

/-- The linear part is additive. -/
theorem turn_add (g : SignedPerm4) (δ δ' : Fin 4 → ℤ) :
    turn g (δ + δ') = turn g δ + turn g δ' := by
  funext α
  simp only [turn, Pi.add_apply]
  split_ifs
  · ring
  · rfl

/-- The linear part respects differences. -/
theorem turn_sub (g : SignedPerm4) (δ δ' : Fin 4 → ℤ) :
    turn g (δ - δ') = turn g δ - turn g δ' := by
  funext α
  simp only [turn, Pi.sub_apply]
  split_ifs
  · ring
  · rfl

/-- The linear part fixes the zero displacement. -/
theorem turn_zero (g : SignedPerm4) : turn g 0 = 0 := by
  funext α
  simp [turn]

/-- The image of a unit step is a unit step along the image axis, forwards or backwards. -/
theorem turn_single (g : SignedPerm4) (μ : Fin 4) :
    turn g (Pi.single μ 1) =
      if g.neg (g.perm⁻¹ μ) then -Pi.single (g.perm⁻¹ μ) 1 else Pi.single (g.perm⁻¹ μ) 1 := by
  have hc : ∀ α : Fin 4, g.perm α = μ ↔ α = g.perm⁻¹ μ := fun α ↦ by
    rw [Equiv.Perm.eq_inv_iff_eq]
  funext α
  unfold turn
  by_cases h : α = g.perm⁻¹ μ
  · subst h
    have h1 : g.perm (g.perm⁻¹ μ) = μ := (hc _).2 rfl
    rw [h1, Pi.single_eq_same]
    split_ifs <;> simp
  · have h1 : g.perm α ≠ μ := fun h2 ↦ h ((hc α).1 h2)
    rw [Pi.single_eq_of_ne h1, neg_zero, ite_self]
    split_ifs
    · rw [Pi.neg_apply, Pi.single_eq_of_ne h, neg_zero]
    · rw [Pi.single_eq_of_ne h]

variable {N : Fin 4 → ℕ}

/-- The site of a sum of displacements. -/
theorem idxSite_add (δ δ' : Fin 4 → ℤ) : idxSite N (δ + δ') = idxSite N δ + idxSite N δ' := by
  funext μ
  simp [idxSite]

/-- The site of a difference of displacements. -/
theorem idxSite_sub (δ δ' : Fin 4 → ℤ) : idxSite N (δ - δ') = idxSite N δ - idxSite N δ' := by
  funext μ
  simp [idxSite]

/-- The site of the negative of a displacement. -/
theorem idxSite_neg (δ : Fin 4 → ℤ) : idxSite N (-δ) = -idxSite N δ := by
  funext μ
  simp [idxSite]

/-- The site of the zero displacement. -/
theorem idxSite_zero : idxSite N 0 = 0 := by
  funext μ
  simp [idxSite]

/-- The site of a unit step. -/
theorem idxSite_single (μ : Fin 4) : idxSite N (Pi.single μ 1) = Pi.single μ 1 := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [idxSite]
  · simp [idxSite, h]

/-- **THE NEIGHBOURS OF A SITE ARE PERMUTED BY A SIGNED PERMUTATION.** -/
theorem sum_neighbours (g : SignedPerm4) (φ : Site4D N → ℝ) (y : Site4D N) :
    ∑ μ : Fin 4, (φ (y + idxSite N (turn g (Pi.single μ 1))) +
        φ (y - idxSite N (turn g (Pi.single μ 1)))) =
      ∑ μ : Fin 4, (φ (y + Pi.single μ 1) + φ (y - Pi.single μ 1)) := by
  refine (Finset.sum_congr rfl fun μ _ ↦ ?_).trans (Equiv.sum_comp g.perm⁻¹ fun μ : Fin 4 ↦
    φ (y + Pi.single μ 1) + φ (y - Pi.single μ 1))
  rw [turn_single]
  split_ifs
  · rw [idxSite_neg, idxSite_single, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  · rw [idxSite_single]

/-- The sum over a list of lists. -/
theorem sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (F : β → ℝ) :
    ((l.flatMap f).map F).sum = (l.map fun a ↦ ((f a).map F).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons]

/-- **THE STEPS OF THE `j`-TH POWER OF THE LATTICE LAPLACIAN** with their coefficients. -/
def lapSteps : ℕ → List (ℝ × (Fin 4 → ℤ))
  | 0 => [(1, 0)]
  | j + 1 => (lapSteps j).flatMap fun r ↦ (-8 * r.1, r.2) ::
      (List.finRange 4).flatMap fun μ ↦
        [(r.1, r.2 + Pi.single μ 1), (r.1, r.2 - Pi.single μ 1)]

/-- The sum over the steps of the next power. -/
theorem sum_lapSteps_succ (F : ℝ × (Fin 4 → ℤ) → ℝ) (j : ℕ) :
    ((lapSteps (j + 1)).map F).sum = ((lapSteps j).map fun r ↦ F (-8 * r.1, r.2) +
      ∑ μ : Fin 4, (F (r.1, r.2 + Pi.single μ 1) + F (r.1, r.2 - Pi.single μ 1))).sum := by
  have h : lapSteps (j + 1) = (lapSteps j).flatMap fun r ↦ (-8 * r.1, r.2) ::
      (List.finRange 4).flatMap fun μ ↦
        [(r.1, r.2 + Pi.single μ 1), (r.1, r.2 - Pi.single μ 1)] := rfl
  rw [h, sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
  rw [List.map_cons, List.sum_cons, sum_map_flatMap, Fin.sum_univ_def]
  refine congrArg (fun q : ℝ ↦ F (-8 * r.1, r.2) + q)
    (congrArg List.sum (List.map_congr_left fun μ _ ↦ ?_))
  simp

/-- **THE STEPS GIVE THE POWER OF THE LAPLACIAN**, whichever signed permutation turns them. -/
theorem sum_lapSteps_turn (g : SignedPerm4) (j : ℕ) : ∀ (φ : Site4D N → ℝ) (x : Site4D N),
    ((lapSteps j).map fun r ↦ r.1 * φ (x + idxSite N (turn g r.2))).sum =
      (siteLap^[j] φ) x := by
  induction j with
  | zero =>
      intro φ x
      simp [lapSteps, turn_zero, idxSite_zero]
  | succ j ih =>
      intro φ x
      rw [sum_lapSteps_succ, Function.iterate_succ_apply, ← ih (siteLap φ) x]
      refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
      dsimp only
      have h1 : ∑ μ : Fin 4, (r.1 * φ (x + idxSite N (turn g (r.2 + Pi.single μ 1))) +
          r.1 * φ (x + idxSite N (turn g (r.2 - Pi.single μ 1)))) =
          r.1 * ∑ μ : Fin 4, (φ (x + idxSite N (turn g r.2) + Pi.single μ 1) +
            φ (x + idxSite N (turn g r.2) - Pi.single μ 1)) := by
        rw [← sum_neighbours g, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [turn_add, turn_sub, idxSite_add, idxSite_sub, ← add_assoc, ← add_sub_assoc, mul_add]
      rw [h1]
      unfold siteLap
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

/-- The sum of the absolute coefficients of the steps. -/
theorem sum_abs_lapSteps (j : ℕ) : ((lapSteps j).map fun r ↦ |r.1|).sum = 16 ^ j := by
  induction j with
  | zero => simp [lapSteps]
  | succ j ih =>
      rw [sum_lapSteps_succ, pow_succ, ← ih, ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul]
      norm_num
      ring

/-- The steps of the `j`-th power reach at most the distance `j`. -/
theorem reach_lapSteps (j : ℕ) : ∀ r ∈ lapSteps j, ∑ μ : Fin 4, (r.2 μ).natAbs ≤ j := by
  have hstep : ∀ (δ : Fin 4 → ℤ) (μ : Fin 4),
      ∑ ν : Fin 4, ((δ + Pi.single μ 1 : Fin 4 → ℤ) ν).natAbs ≤
          (∑ ν : Fin 4, (δ ν).natAbs) + 1 ∧
        ∑ ν : Fin 4, ((δ - Pi.single μ 1 : Fin 4 → ℤ) ν).natAbs ≤
          (∑ ν : Fin 4, (δ ν).natAbs) + 1 := by
    intro δ μ
    have h1 : (∑ ν : Fin 4, (δ ν).natAbs) + 1 =
        ∑ ν : Fin 4, ((δ ν).natAbs + if ν = μ then 1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ μ fun _ ↦ 1]
      simp
    rw [h1]
    constructor <;> refine Finset.sum_le_sum fun ν _ ↦ ?_ <;> by_cases h : ν = μ
    · subst h; simp only [Pi.add_apply, Pi.single_eq_same, ↓reduceIte]; omega
    · simp [h]
    · subst h; simp only [Pi.sub_apply, Pi.single_eq_same, ↓reduceIte]; omega
    · simp [h]
  induction j with
  | zero =>
      intro r hr
      rw [show lapSteps 0 = [(1, 0)] from rfl, List.mem_singleton] at hr
      rw [hr]
      simp
  | succ j ih =>
      intro r hr
      rw [show lapSteps (j + 1) = (lapSteps j).flatMap fun r ↦ (-8 * r.1, r.2) ::
        (List.finRange 4).flatMap fun μ ↦
          [(r.1, r.2 + Pi.single μ 1), (r.1, r.2 - Pi.single μ 1)] from rfl,
        List.mem_flatMap] at hr
      obtain ⟨r', hr', h⟩ := hr
      rcases List.mem_cons.1 h with h | h
      · rw [h]
        exact (ih r' hr').trans (Nat.le_succ j)
      · obtain ⟨μ, _, h⟩ := List.mem_flatMap.1 h
        rcases List.mem_cons.1 h with h | h
        · rw [h]
          exact ((hstep r'.2 μ).1).trans (Nat.succ_le_succ (ih r' hr'))
        · rw [List.mem_singleton] at h
          rw [h]
          exact ((hstep r'.2 μ).2).trans (Nat.succ_le_succ (ih r' hr'))

/-- The powers of the Laplacian of a sum. -/
theorem siteLap_iterate_sum {ι : Type*} (s : Finset ι) (j : ℕ) : ∀ (F : ι → Site4D N → ℝ),
    (siteLap^[j] fun y ↦ ∑ i ∈ s, F i y) = fun x ↦ ∑ i ∈ s, (siteLap^[j] (F i)) x := by
  have h1 : ∀ F : ι → Site4D N → ℝ,
      (siteLap fun y ↦ ∑ i ∈ s, F i y) = fun x ↦ ∑ i ∈ s, siteLap (F i) x := by
    intro F
    funext x
    unfold siteLap
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  induction j with
  | zero => exact fun _ ↦ rfl
  | succ j ih =>
      intro F
      rw [Function.iterate_succ_apply, h1, ih]
      rfl

/-- The powers of the Laplacian of a multiple. -/
theorem siteLap_iterate_const_mul (c : ℝ) (j : ℕ) : ∀ φ : Site4D N → ℝ,
    (siteLap^[j] fun y ↦ c * φ y) = fun x ↦ c * (siteLap^[j] φ) x := by
  have h1 : ∀ φ : Site4D N → ℝ, (siteLap fun y ↦ c * φ y) = fun x ↦ c * siteLap φ x := by
    intro φ
    funext x
    unfold siteLap
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  induction j with
  | zero => exact fun _ ↦ rfl
  | succ j ih =>
      intro φ
      rw [Function.iterate_succ_apply, h1, ih]
      rfl

/-- A sum over a list of sums over a finite set. -/
theorem list_sum_comm {α ι : Type*} (l : List α) (s : Finset ι) (F : α → ι → ℝ) :
    (l.map fun a ↦ ∑ i ∈ s, F a i).sum = ∑ i ∈ s, (l.map fun a ↦ F a i).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, Finset.sum_add_distrib]

end Steps

/-! ## Section 2. The lists of the powers, and their sums over the signed permutations -/

section Lists

/-- **THE PLAQUETTE ENTRIES OF THE `j`-TH POWER OF THE LAPLACIAN**, with the coefficient `κ`. -/
def lapWords (j : ℕ) (κ : ℝ) : List (ℝ × DisplacedPlaqMonomial4D) :=
  (lapSteps j).map fun r ↦ (κ * r.1, [(r.2, 0, 1)])

/-- **THE PLAQUETTE LOOPS OF THE `j`-TH POWER OF THE LAPLACIAN**, with the coefficient `κ`. -/
def lapLoops (j : ℕ) (κ : ℝ) : List (ℝ × ClosedLoopPoly4D) :=
  (lapSteps j).map fun r ↦ (κ * r.1, [(r.2, icnrPlaqSteps 0 1, false)])

/-- The sum of the absolute coefficients of the plaquette entries. -/
theorem sum_abs_lapWords (j : ℕ) (κ : ℝ) :
    ((lapWords j κ).map fun r ↦ |r.1|).sum = 16 ^ j * |κ| := by
  unfold lapWords
  rw [List.map_map, ← sum_abs_lapSteps, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
  change |κ * r.1| = |r.1| * |κ|
  rw [abs_mul, mul_comm]

/-- The sum of the absolute coefficients of the plaquette loops. -/
theorem sum_abs_lapLoops (j : ℕ) (κ : ℝ) :
    ((lapLoops j κ).map fun r ↦ |r.1|).sum = 16 ^ j * |κ| := by
  unfold lapLoops
  rw [List.map_map, ← sum_abs_lapSteps, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
  change |κ * r.1| = |r.1| * |κ|
  rw [abs_mul, mul_comm]

/-- **THE PLAQUETTE ENTRIES ARE VALID SUBTRACTIONS** at every word that is not empty and has radius
at least `j + 1`. -/
theorem tunedPlaqSubValid_append_lapWords {w : DisplacedPlaqMonomial4D} (hw : w ≠ []) {j : ℕ}
    (hj : j + 1 ≤ plaqWordRadius w) (l : List (ℝ × DisplacedPlaqMonomial4D)) (κ : ℝ) :
    tunedPlaqSubValid w (l ++ lapWords j κ) = tunedPlaqSubValid w l ++ lapWords j κ := by
  have h : tunedPlaqSubValid w (lapWords j κ) = lapWords j κ := by
    unfold tunedPlaqSubValid
    refine List.filter_eq_self.2 fun r hr ↦ decide_eq_true ?_
    unfold lapWords at hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
    refine ⟨List.length_pos_iff.2 hw, le_trans ?_ hj⟩
    have h1 := reach_lapSteps j r' hr'
    unfold plaqWordRadius
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    exact max_le (Nat.succ_le_succ h1) (Nat.succ_le_succ (Nat.zero_le j))
  unfold tunedPlaqSubValid at h ⊢
  rw [List.filter_append, h]

/-- **THE PLAQUETTE LOOPS ARE VALID SUBTRACTIONS** at every loop monomial that is not empty and has
radius at least `j + 5`. -/
theorem tunedLoopSubValid_append_lapLoops {p : ClosedLoopPoly4D} (hp : p ≠ []) {j : ℕ}
    (hj : j + 5 ≤ loopPolyRadius p) (l : List (ℝ × ClosedLoopPoly4D)) (κ : ℝ) :
    tunedLoopSubValid p (l ++ lapLoops j κ) = tunedLoopSubValid p l ++ lapLoops j κ := by
  have h : tunedLoopSubValid p (lapLoops j κ) = lapLoops j κ := by
    unfold tunedLoopSubValid
    refine List.filter_eq_self.2 fun r hr ↦ decide_eq_true ?_
    unfold lapLoops at hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
    refine ⟨List.length_pos_iff.2 hp, le_trans ?_ hj⟩
    have h1 := reach_lapSteps j r' hr'
    have h2 : (icnrPlaqSteps 0 1).length = 4 := rfl
    unfold loopPolyRadius
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h2]
    exact max_le (by omega) (by omega)
  unfold tunedLoopSubValid at h ⊢
  rw [List.filter_append, h]

variable {G : Type*} [Group G] {N : Fin 4 → ℕ}

/-- The image of a displaced plaquette is the image of the plaquette, displaced by the turned
step. -/
theorem word_displaced (s : G → ℝ) (g : SignedPerm4) (δ : Fin 4 → ℤ) (x : Site4D N)
    (U : Link4D N → G) :
    displacedPlaqMonomial s (actCellPlaqWord g [(δ, 0, 1)]) x U =
      displacedPlaqMonomial s (actCellPlaqWord g [(0, 0, 1)]) (x + idxSite N (turn g δ)) U := by
  have h1 : (actCellPlaqItem g (δ, (0 : Fin 4), (1 : Fin 4))).1 =
      turn g δ + (actCellPlaqItem g ((0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4))).1 := by
    funext α
    change (if g.neg α then (if g.perm α = 0 ∨ g.perm α = 1 then -δ (g.perm α)
        else 1 - δ (g.perm α)) else δ (g.perm α)) =
      (if g.neg α then -δ (g.perm α) else δ (g.perm α)) +
        (if g.neg α then (if g.perm α = 0 ∨ g.perm α = 1 then -(0 : ℤ) else 1 - 0) else 0)
    split_ifs <;> ring
  change s (orientedPlaqHolonomy4D U
      (x + idxSite N (actCellPlaqItem g (δ, (0 : Fin 4), (1 : Fin 4))).1)
        (g.perm⁻¹ 0) (g.perm⁻¹ 1)) * 1 =
    s (orientedPlaqHolonomy4D U (x + idxSite N (turn g δ) +
      idxSite N (actCellPlaqItem g ((0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4))).1)
        (g.perm⁻¹ 0) (g.perm⁻¹ 1)) * 1
  rw [h1, idxSite_add, add_assoc]

/-- The image of a displaced loop is the image of the loop, displaced by the turned step. -/
theorem loop_displaced [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) (g : SignedPerm4)
    (steps : List (Fin 4 × Bool)) (im : Bool) (δ : Fin 4 → ℤ) (x : Site4D N)
    (U : Link4D N → G) :
    closedLoopMonomial R (actCellClosedLoopPoly g [(δ, steps, im)]) x U =
      closedLoopMonomial R (actCellClosedLoopPoly g [(0, steps, im)])
        (x + idxSite N (turn g δ)) U := by
  have h1 : (actCellLoopItem g (δ, steps, im)).1 =
      turn g δ + (actCellLoopItem g ((0 : Fin 4 → ℤ), steps, im)).1 := by
    funext α
    change (if g.neg α then 1 - δ (g.perm α) else δ (g.perm α)) =
      (if g.neg α then -δ (g.perm α) else δ (g.perm α)) + (if g.neg α then 1 - (0 : ℤ) else 0)
    split_ifs <;> ring
  change closedLoopTraceObs R (actCellLoopItem g (δ, steps, im)).1
      (actCellLoopItem g (δ, steps, im)).2.1 im x U * 1 =
    closedLoopTraceObs R (actCellLoopItem g ((0 : Fin 4 → ℤ), steps, im)).1
      (actCellLoopItem g (δ, steps, im)).2.1 im (x + idxSite N (turn g δ)) U * 1
  unfold closedLoopTraceObs
  rw [h1, idxSite_add, add_assoc]

/-- The sum over an expanded list of words is the sum of the orbit sums. -/
theorem sum_expandSignedPermPlaq_eq (s : G → ℝ) (l : List (ℝ × DisplacedPlaqMonomial4D))
    (x : Site4D N) (U : Link4D N → G) :
    ((expandSignedPermPlaqList l).map fun q ↦ q.1 * displacedPlaqMonomial s q.2 x U).sum =
      (l.map fun r ↦ r.1 *
        ∑ g : SignedPerm4, displacedPlaqMonomial s (actCellPlaqWord g r.2) x U).sum := by
  induction l with
  | nil => rfl
  | cons r rest ih =>
      have h2 : ((Finset.univ : Finset SignedPerm4).toList.map
          fun g ↦ (r.1, actCellPlaqWord g r.2)).map
            (fun q ↦ q.1 * displacedPlaqMonomial s q.2 x U) =
          (Finset.univ : Finset SignedPerm4).toList.map
            fun g ↦ r.1 * displacedPlaqMonomial s (actCellPlaqWord g r.2) x U := by
        simp only [List.map_map, Function.comp_def]
      rw [expandSignedPermPlaqList, List.map_append, List.sum_append, ih, h2,
        Finset.sum_map_toList (Finset.univ : Finset SignedPerm4)
          (fun g ↦ r.1 * displacedPlaqMonomial s (actCellPlaqWord g r.2) x U),
        ← Finset.mul_sum, List.map_cons, List.sum_cons]

/-- The orbit sums of the steps of a power: the power of the Laplacian of the orbit sum. -/
theorem orbit_sum_lapSteps (P : SignedPerm4 → Site4D N → ℝ) {c : ℝ} {ψ : Site4D N → ℝ}
    (hP : ∀ x, ∑ g : SignedPerm4, P g x = c * ψ x) (j : ℕ) (κ : ℝ) (x : Site4D N) :
    ((lapSteps j).map fun r ↦ κ * r.1 *
      ∑ g : SignedPerm4, P g (x + idxSite N (turn g r.2))).sum =
      κ * c * (siteLap^[j] ψ) x := by
  have h1 : (fun r : ℝ × (Fin 4 → ℤ) ↦ κ * r.1 *
      ∑ g : SignedPerm4, P g (x + idxSite N (turn g r.2))) =
      fun r ↦ ∑ g : SignedPerm4, κ * (r.1 * P g (x + idxSite N (turn g r.2))) := by
    funext r
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  rw [h1, list_sum_comm]
  have h2 : ∀ g : SignedPerm4,
      ((lapSteps j).map fun r ↦ κ * (r.1 * P g (x + idxSite N (turn g r.2)))).sum =
        κ * (siteLap^[j] (P g)) x := by
    intro g
    rw [List.sum_map_mul_left, sum_lapSteps_turn]
  rw [Finset.sum_congr rfl fun g _ ↦ h2 g, ← Finset.mul_sum, mul_assoc]
  refine congrArg (fun q : ℝ ↦ κ * q) ?_
  have h3 := congrFun (siteLap_iterate_sum (N := N) Finset.univ j P) x
  rw [← h3, show (fun y ↦ ∑ g : SignedPerm4, P g y) = fun y ↦ c * ψ y from funext hP]
  exact congrFun (siteLap_iterate_const_mul (N := N) c j ψ) x

/-- **THE WORD COMBINATION WITH THE ENTRIES OF A POWER**: the entries, taken over their images, add
`κ · 384 s(1)` times the power of the Laplacian of the cube field. -/
theorem displacedPlaqCombo_append_lapWords {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hs1 : s 1 ≠ 0) (w : DisplacedPlaqMonomial4D) (A : List (ℝ × DisplacedPlaqMonomial4D))
    (j : ℕ) (κ : ℝ) (x : Site4D N) (U : Link4D N → G) :
    displacedPlaqCombo s w (A ++ expandSignedPermPlaqList (lapWords j κ)) x U =
      displacedPlaqCombo s w A x U +
        κ * (384 * s 1) * (lapField^[j] (plaqCubeCellField s)) x U := by
  have h1 : ((expandSignedPermPlaqList (lapWords j κ)).map
      fun q ↦ q.1 * displacedPlaqMonomial s q.2 x U).sum =
      κ * (384 * s 1) * (lapField^[j] (plaqCubeCellField s)) x U := by
    rw [sum_expandSignedPermPlaq_eq, lapField_iterate_apply]
    unfold lapWords
    rw [List.map_map]
    refine Eq.trans ?_ (orbit_sum_lapSteps
      (fun g y ↦ displacedPlaqMonomial s (actCellPlaqWord g [(0, 0, 1)]) y U)
      (fun y ↦ sum_word_orbit hs_inv hs1 y U) j κ x)
    refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
    exact congrArg (fun q : ℝ ↦ κ * r.1 * q)
      (Finset.sum_congr rfl fun g _ ↦ word_displaced s g r.2 x U)
  unfold displacedPlaqCombo
  rw [List.map_append, List.sum_append, h1, add_assoc]

/-- **THE LOOP COMBINATION WITH THE ENTRIES OF A POWER.** -/
theorem closedLoopPolyCombo_append_lapLoops [TopologicalSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (hs1 : C.wilsonPlaq 1 ≠ 0) (p : ClosedLoopPoly4D)
    (A : List (ℝ × ClosedLoopPoly4D)) (j : ℕ) (κ : ℝ) (x : Site4D N) (U : Link4D N → G) :
    closedLoopPolyCombo C.rep p (A ++ expandSignedPermLoopList (lapLoops j κ)) x U =
      closedLoopPolyCombo C.rep p A x U +
        κ * (384 * C.wilsonPlaq 1) * (lapField^[j] (plaqCubeCellField C.wilsonPlaq)) x U := by
  have h1 : ((expandSignedPermLoopList (lapLoops j κ)).map
      fun q ↦ q.1 * closedLoopMonomial C.rep q.2 x U).sum =
      κ * (384 * C.wilsonPlaq 1) * (lapField^[j] (plaqCubeCellField C.wilsonPlaq)) x U := by
    rw [sum_expandSignedPermLoop_eq, lapField_iterate_apply]
    unfold lapLoops
    rw [List.map_map]
    refine Eq.trans ?_ (orbit_sum_lapSteps
      (fun g y ↦ closedLoopMonomial C.rep (actCellClosedLoopPoly g plaqLoop) y U)
      (fun y ↦ sum_loop_orbit C hs1 y U) j κ x)
    refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
    exact congrArg (fun q : ℝ ↦ κ * r.1 * q)
      (Finset.sum_congr rfl fun g _ ↦ loop_displaced C.rep g _ _ r.2 x U)
  unfold closedLoopPolyCombo
  rw [List.map_append, List.sum_append, h1, add_assoc]

end Lists

/-! ## Section 3. The rows with the entries of a power -/

section Centred

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] in
/-- The Laplacian of a field that moves with the links moves with the links. -/
theorem cov_lapField {N : Fin 4 → ℕ} {ψ : Site4D N → (Link4D N → G) → ℝ}
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), ψ (x + v) (shiftConfig v U) = ψ x U)
    (x v : Site4D N) (U : Link4D N → G) :
    lapField ψ (x + v) (shiftConfig v U) = lapField ψ x U := by
  unfold lapField siteLap
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [add_right_comm x v, add_sub_right_comm x v]
  dsimp only
  rw [hcov, hcov, hcov]

/-- **CENTRING AND SCALING COMMUTE WITH THE LAPLACIAN**: the Laplacian of a field that moves with
the links has the mean zero. -/
theorem centredShiftScale_lapField {s : G → ℝ} (hs : Continuous s) (Z β : ℝ) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {ψ : Site4D N → (Link4D N → G) → ℝ} (hψ : ∀ x, Continuous (ψ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), ψ (x + v) (shiftConfig v U) = ψ x U) :
    centredShiftScale s Z β N (lapField ψ) = lapField (centredShiftScale s Z β N ψ) := by
  have hm : ∀ y : Site4D N, ymExpect4D G s β N (ψ y) = fieldMean s β N ψ := fun y ↦
    mean_site β hcov y
  have h0 : fieldMean s β N (lapField ψ) = 0 := by
    unfold fieldMean
    have h1 : (lapField ψ 0) = fun U : Link4D N → G ↦ ∑ μ : Fin 4,
        (ψ (0 + Pi.single μ 1) U + ψ (0 - Pi.single μ 1) U - 2 * ψ 0 U) := rfl
    rw [h1]
    refine (ymExpect4D_sum hs β Finset.univ (fun (μ : Fin 4) (U : Link4D N → G) ↦
      ψ (0 + Pi.single μ 1) U + ψ (0 - Pi.single μ 1) U - 2 * ψ 0 U)
      fun μ _ ↦ ((hψ _).add (hψ _)).sub (continuous_const.mul (hψ 0))).trans ?_
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    refine (WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N
      ((hψ _).add (hψ _)) (continuous_const.mul (hψ 0))).trans ?_
    refine (congrArg₂ (fun u v : ℝ ↦ u - v)
      (WilsonTimeSymmetries4D.ymExpect4D_add G hs β N (hψ _) (hψ _))
      (WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N 2 _)).trans ?_
    rw [hm, hm, hm]
    ring
  funext x U
  unfold centredShiftScale aff
  rw [h0]
  unfold lapField siteLap
  rw [sub_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- The same for the powers of the Laplacian. -/
theorem centredShiftScale_lapField_iterate {s : G → ℝ} (hs : Continuous s) (Z β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (j : ℕ) :
    ∀ {ψ : Site4D N → (Link4D N → G) → ℝ}, (∀ x, Continuous (ψ x)) →
      (∀ (x v : Site4D N) (U : Link4D N → G), ψ (x + v) (shiftConfig v U) = ψ x U) →
      centredShiftScale s Z β N (lapField^[j] ψ) = lapField^[j] (centredShiftScale s Z β N ψ) := by
  induction j with
  | zero => exact fun _ _ ↦ rfl
  | succ j ih =>
      intro ψ hψ hcov
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        ih (continuous_lapField hψ) (cov_lapField hcov), centredShiftScale_lapField hs Z β hψ hcov]

end Centred

section Rows

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (L : IsCompactConnectedSimpleLieGroup G) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
  (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)

/-- The cube field with a power of the Laplacian, centred and scaled as the scalar field, is the
field of the power times the power of the spacing. -/
theorem centred_lap_cube (j m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
    (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) :
    ((twoLoopSpacing ℓ_conf M₁ m ^ 2) ^ j)⁻¹ *
        centredShiftScale L.carrier.wilsonPlaq
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
          (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
          (lapField^[j] (plaqCubeCellField L.carrier.wilsonPlaq)) x U =
      lapRowField L ℓ_conf M₁ β_cross δβ K j m x U := by
  rw [centredShiftScale_lapField_iterate L.carrier.continuous_wilsonPlaq _ _ j
    (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y)
    (plaqCubeCellField_shift L.carrier.wilsonPlaq)]
  rfl

/-- **THE ROW OF A WORD WITH THE ENTRIES OF A POWER** is the row plus a multiple of the field of the
power of the Laplacian of the scalar field. -/
theorem wordRowField_add_lap {b b' : CurvatureRenormTower4D} {w : DisplacedPlaqMonomial4D}
    {j m : ℕ} {κ c : ℝ}
    (hZ : b'.Z_poly w m = b.Z_poly w m)
    (hmix : b'.polyMix w m = b.polyMix w m ++ expandSignedPermPlaqList (lapWords j κ))
    (hκ : b.Z_poly w m * (κ * (384 * L.carrier.wilsonPlaq 1)) =
      c * ((twoLoopSpacing ℓ_conf M₁ m ^ 2) ^ j)⁻¹ *
        canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m) :
    wordRowField L M₁ β_cross δβ K b' w m = fun x U ↦
      wordRowField L M₁ β_cross δβ K b w m x U +
        c * lapRowField L ℓ_conf M₁ β_cross δβ K j m x U := by
  have h1 : displacedPlaqCombo L.carrier.wilsonPlaq w (b'.polyMix w m) =
      fun (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) ↦
        displacedPlaqCombo L.carrier.wilsonPlaq w (b.polyMix w m) x U +
          κ * (384 * L.carrier.wilsonPlaq 1) *
            (lapField^[j] (plaqCubeCellField L.carrier.wilsonPlaq)) x U := by
    funext x U
    rw [hmix]
    exact displacedPlaqCombo_append_lapWords L.carrier.wilsonPlaq_inv
      (wilsonPlaq_one_pos L.carrier).ne' w _ j κ x U
  unfold wordRowField
  rw [h1, hZ, centredShiftScale_add L.carrier.continuous_wilsonPlaq _
    (fun x ↦ continuous_displacedPlaqCombo L.carrier.continuous_wilsonPlaq w _ x)
    (continuous_lapField_iterate
      (fun x ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x) j) hκ]
  funext x U
  rw [mul_assoc c, centred_lap_cube L ℓ_conf M₁ β_cross δβ K j m]

/-- **THE ROW OF A LOOP MONOMIAL WITH THE ENTRIES OF A POWER.** -/
theorem loopRowField_add_lap {b b' : CurvatureRenormTower4D} {p : ClosedLoopPoly4D}
    {j m : ℕ} {κ c : ℝ}
    (hZ : b'.Z_loopPoly p m = b.Z_loopPoly p m)
    (hmix : b'.loopPolyMix p m = b.loopPolyMix p m ++ expandSignedPermLoopList (lapLoops j κ))
    (hκ : b.Z_loopPoly p m * (κ * (384 * L.carrier.wilsonPlaq 1)) =
      c * ((twoLoopSpacing ℓ_conf M₁ m ^ 2) ^ j)⁻¹ *
        canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m) :
    loopRowField L M₁ β_cross δβ K b' p m = fun x U ↦
      loopRowField L M₁ β_cross δβ K b p m x U +
        c * lapRowField L ℓ_conf M₁ β_cross δβ K j m x U := by
  have h1 : closedLoopPolyCombo L.carrier.rep p (b'.loopPolyMix p m) =
      fun (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) ↦
        closedLoopPolyCombo L.carrier.rep p (b.loopPolyMix p m) x U +
          κ * (384 * L.carrier.wilsonPlaq 1) *
            (lapField^[j] (plaqCubeCellField L.carrier.wilsonPlaq)) x U := by
    funext x U
    rw [hmix]
    exact closedLoopPolyCombo_append_lapLoops L.carrier (wilsonPlaq_one_pos L.carrier).ne' p _ j κ
      x U
  unfold loopRowField
  rw [h1, hZ, centredShiftScale_add L.carrier.continuous_wilsonPlaq _
    (fun x ↦ continuous_closedLoopPolyCombo L.carrier.rep p _ x)
    (continuous_lapField_iterate
      (fun x ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x) j) hκ]
  funext x U
  rw [mul_assoc c, centred_lap_cube L ℓ_conf M₁ β_cross δβ K j m]

end Rows

/-! ## Section 4. Coefficients that are zero or one, for a family of rows -/

/-- **ZERO OR ONE, FOR A DETERMINANT.** For two square matrices `X` and `E` there are coefficients,
each zero or one, such that the determinant of the matrix with the rows `X i + c i · E i` has at
least the part `2⁻ᴰ` of the absolute value of the determinant of `E`. -/
theorem exists_zero_or_one_det {D : ℕ} (X E : Matrix (Fin D) (Fin D) ℂ) :
    ∃ c : Fin D → ℝ, (∀ i, c i = 0 ∨ c i = 1) ∧
      ‖E.det‖ ≤ 2 ^ D * ‖(Matrix.of fun i j ↦ X i j + (c i : ℂ) * E i j).det‖ := by
  have key : ∀ S : Finset (Fin D), ∃ c : Fin D → ℝ, (∀ i, c i = 0 ∨ c i = 1) ∧
      ‖E.det‖ ≤ 2 ^ S.card *
        ‖(Matrix.of fun i j ↦ if i ∈ S then X i j + (c i : ℂ) * E i j else E i j).det‖ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        refine ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl, ?_⟩
        rw [Finset.card_empty, pow_zero, one_mul]
        refine le_of_eq (congrArg (fun A : Matrix (Fin D) (Fin D) ℂ ↦ ‖A.det‖) ?_)
        ext i j
        simp
    | insert a S ha ih =>
        obtain ⟨c, hc, h⟩ := ih
        obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin D) (Fin D) ℂ,
          A = Matrix.of fun i j ↦ if i ∈ S then X i j + (c i : ℂ) * E i j else E i j := ⟨_, rfl⟩
        rw [← hA] at h
        obtain ⟨t, ht, h'⟩ := exists_zero_or_one (A.updateRow a (X a)).det A.det
        refine ⟨Function.update c a t, fun i ↦ ?_, ?_⟩
        · by_cases hi : i = a
          · subst hi
            rw [Function.update_self]
            exact ht
          · rw [Function.update_of_ne hi]
            exact hc i
        · have h1 : (Matrix.of fun i j ↦ if i ∈ insert a S then
              X i j + ((Function.update c a t i : ℝ) : ℂ) * E i j else E i j) =
              A.updateRow a (X a + (t : ℂ) • E a) := by
            ext i j
            by_cases hi : i = a
            · subst hi
              simp
            · rw [Matrix.updateRow_ne hi, hA]
              simp [hi]
          have h2 : A.updateRow a (E a) = A := by
            ext i j
            by_cases hi : i = a
            · subst hi
              rw [Matrix.updateRow_self, hA]
              simp [ha]
            · rw [Matrix.updateRow_ne hi]
          rw [h1, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, h2,
            Finset.card_insert_of_notMem ha, pow_succ, mul_assoc]
          refine h.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg zero_le_two _))
          linarith
  obtain ⟨c, hc, h⟩ := key Finset.univ
  refine ⟨c, hc, ?_⟩
  rw [Finset.card_univ, Fintype.card_fin] at h
  simpa using h

section Family

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (L : IsCompactConnectedSimpleLieGroup G) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
  (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)

/-- **AN ALIGNED FAMILY OF COEFFICIENTS.** Coefficients that are zero or one at every rung, such
that the determinant of the pairs of the fields `X i`, plus the coefficient times the field of the
`i`-th power of the Laplacian, with the scalar field has at least the part `2⁻ᴰ` of the absolute
value of the determinant of the pairs of the powers. -/
def AlignedFamily {D : ℕ} (X : Fin D → RungField G M₁ K)
    (Fs : Fin D → SchwartzMap (SpacetimeN 2) ℂ) (c : ℕ → Fin D → ℝ) : Prop :=
  ∀ m : ℕ, (∀ i, c m i = 0 ∨ c m i = 1) ∧
    ‖(Matrix.of fun i j : Fin D ↦ rungPair L ℓ_conf M₁ β_cross δβ K
        (lapRowField L ℓ_conf M₁ β_cross δβ K i) (scalarField L ℓ_conf M₁ β_cross δβ K)
          (Fs j) m).det‖ ≤
      2 ^ D * ‖(Matrix.of fun i j : Fin D ↦ rungPair L ℓ_conf M₁ β_cross δβ K (X i)
          (scalarField L ℓ_conf M₁ β_cross δβ K) (Fs j) m +
        (c m i : ℂ) * rungPair L ℓ_conf M₁ β_cross δβ K
          (lapRowField L ℓ_conf M₁ β_cross δβ K i) (scalarField L ℓ_conf M₁ β_cross δβ K)
            (Fs j) m).det‖

/-- **EVERY FAMILY OF FIELDS HAS AN ALIGNED FAMILY OF COEFFICIENTS.** -/
theorem exists_alignedFamily {D : ℕ} (X : Fin D → RungField G M₁ K)
    (Fs : Fin D → SchwartzMap (SpacetimeN 2) ℂ) :
    ∃ c : ℕ → Fin D → ℝ, AlignedFamily L ℓ_conf M₁ β_cross δβ K X Fs c := by
  have h := fun m : ℕ ↦ exists_zero_or_one_det
    (Matrix.of fun i j : Fin D ↦ rungPair L ℓ_conf M₁ β_cross δβ K (X i)
      (scalarField L ℓ_conf M₁ β_cross δβ K) (Fs j) m)
    (Matrix.of fun i j : Fin D ↦ rungPair L ℓ_conf M₁ β_cross δβ K
      (lapRowField L ℓ_conf M₁ β_cross δβ K i) (scalarField L ℓ_conf M₁ β_cross δβ K) (Fs j) m)
  choose c hc using h
  exact ⟨c, hc⟩

variable {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)

/-- **THE FLOOR OF AN ALIGNED FAMILY OF ROWS.** Let `f` and `g j` be time-positive test functions at
which the determinant of the pairs of the powers of the Laplacian of the scalar field with the
scalar field stays at or above `v > 0` at all large rungs, `X i` fields at every rung with an
aligned family `c` of coefficients, and let the scaled raw field of the channel `αs i` of the tower
`b'` be `X i + c i` times the field of the `i`-th power at all large rungs. Then the family `αs`,
against the scalar channel at the `g j`, has a floor of its overlaps at the lattice. -/
theorem family_floor_of_aligned {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hℓ : 0 < ℓ_conf)
    (b' : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) {D : ℕ}
    (αs : Fin D → FullChannelIdx4D) {R t v : ℝ} (hR : 0 < R) (ht : 0 < t)
    {f : SchwartzMap Spacetime4 ℂ} (hf : TimePositive R t f)
    {gs : Fin D → SchwartzMap Spacetime4 ℂ} (hgs : ∀ j, TimePositive R t (gs j)) (hv : 0 < v)
    (hfl : ∀ᶠ m : ℕ in atTop, v ≤ ‖(Matrix.of fun i j : Fin D ↦
      rungPair L ℓ_conf M₁ β_cross δβ K (lapRowField L ℓ_conf M₁ β_cross δβ K i)
        (scalarField L ℓ_conf M₁ β_cross δβ K) (reflPairOf hR ht hf (hgs j)).1 m).det‖)
    {X : Fin D → RungField G M₁ K} (hX : ∀ i m x, Continuous (X i m x)) {c : ℕ → Fin D → ℝ}
    (hc : AlignedFamily L ℓ_conf M₁ β_cross δβ K X
      (fun j ↦ (reflPairOf hR ht hf (hgs j)).1) c)
    (hadd : ∀ i : Fin D, ∀ᶠ m : ℕ in atTop,
      centredShiftScale L.carrier.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
        (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b') p_uv (αs i) m) =
      fun x U ↦ X i m x U + c m i * lapRowField L ℓ_conf M₁ β_cross δβ K i m x U) :
    ChannelOverlapFloorOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b' p_uv
      αs := by
  have h2D : (0 : ℝ) < 2 ^ D := pow_pos zero_lt_two D
  refine ⟨R, t, v / 2 ^ D, hR, ht, f, hf, fun _ ↦ embedTag4D .scalar0pp, gs, hgs,
    div_pos hv h2D, ?_⟩
  filter_upwards [hfl, eventually_all.2 hadd, eventually_ge_atTop (idcSwitchLevel
    (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b') (embedTag4D .scalar0pp))] with m h1 h2 h3
  rw [div_le_iff₀' h2D]
  refine (h1.trans (hc m).2).trans (le_of_eq ?_)
  refine congrArg (fun A : Matrix (Fin D) (Fin D) ℂ ↦ 2 ^ D * ‖A.det‖) ?_
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, hplaq, h2 i,
    raw_scalar L ℓ_conf M₁ β_cross δβ K F_faith hℓ b' p_uv h3,
    latticeMixedSchwinger_add_mul L.carrier.continuous_wilsonPlaq _ _ (hX i m)
      (continuous_lapRowField L ℓ_conf M₁ β_cross δβ K i m)
      (continuous_scalarField L ℓ_conf M₁ β_cross δβ K m)]
  rfl

/-- **THE COEFFICIENT OF THE ENTRIES OF A POWER**: the number `κ` with `Z κ · 384 s(1) = c a⁻²ʲ`
times the scale of the scalar field. -/
def lapCoefficient (j : ℕ) (Z c : ℝ) (m : ℕ) : ℝ :=
  entryCoefficient L ℓ_conf M₁ (Z * (twoLoopSpacing ℓ_conf M₁ m ^ 2) ^ j) c m

omit [NeZero M₁] in
/-- The defining relation of the coefficient of the entries of a power. -/
theorem mul_lapCoefficient {Z : ℝ} (hZ : Z ≠ 0) (j : ℕ) (c : ℝ) {m : ℕ}
    (ha : twoLoopSpacing ℓ_conf M₁ m ≠ 0) :
    Z * (lapCoefficient L ℓ_conf M₁ j Z c m * (384 * L.carrier.wilsonPlaq 1)) =
      c * ((twoLoopSpacing ℓ_conf M₁ m ^ 2) ^ j)⁻¹ *
        canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m := by
  have hp : (twoLoopSpacing ℓ_conf M₁ m ^ 2) ^ j ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ha)
  have h := mul_entryCoefficient L ℓ_conf M₁ (mul_ne_zero hZ hp) c m
  unfold lapCoefficient
  rw [mul_right_comm c, ← h]
  field_simp

/-- The coefficient of the entries of a power is at most a power of the inverse spacing, for
coefficients `c` that are zero or one, when the inverse of the multiplier is. -/
theorem lapCoefficient_poly (hℓ : 0 < ℓ_conf) (j : ℕ) {Z : ℕ → ℝ} (hZ : ∀ m, 0 < Z m)
    (hZinv : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m,
      (Z m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    {c : ℕ → ℝ} (hc : ∀ m, c m = 0 ∨ c m = 1) :
    ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m,
      |lapCoefficient L ℓ_conf M₁ j (Z m) (c m) m| ≤
        C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  obtain ⟨C, q, hC, h⟩ := hZinv
  refine entryCoefficient_poly L ℓ_conf M₁ hℓ
    (Z := fun m ↦ Z m * (twoLoopSpacing ℓ_conf M₁ m ^ 2) ^ j)
    (fun m ↦ mul_pos (hZ m) (pow_pos (pow_pos (ha m) 2) j)) ⟨C, q + 2 * j, hC, fun m ↦ ?_⟩ hc
  rw [mul_inv, pow_add, ← mul_assoc, pow_mul, inv_pow, inv_pow, inv_pow]
  exact mul_le_mul_of_nonneg_right ((h m).trans_eq (by rw [inv_pow]))
    (inv_nonneg.2 (pow_nonneg (pow_nonneg (ha m).le 2) j))

end Family

/-! ## Section 5. The families of words and of loops -/

section Families

/-- **THE WORD OF THE INDEX `(D, i)`**: `D + 1` plaquettes, all displaced by `i` in time. -/
def famWord (i : Σ D : ℕ, Fin D) : DisplacedPlaqMonomial4D :=
  List.replicate (i.1 + 1) (Pi.single 0 ((i.2 : ℕ) : ℤ), 0, 1)

/-- **THE LOOP MONOMIAL OF THE INDEX `(D, i)`**: the power `D + 1` of the trace of the plaquette
displaced by `i` in time. -/
def famLoop (i : Σ D : ℕ, Fin D) : ClosedLoopPoly4D :=
  List.replicate (i.1 + 1) (Pi.single 0 ((i.2 : ℕ) : ℤ), icnrPlaqSteps 0 1, false)

/-- The word determines its index. -/
theorem famWord_injective : Function.Injective famWord := by
  rintro ⟨D, i⟩ ⟨D', i'⟩ h
  have h1 : D + 1 = D' + 1 := by simpa [famWord] using congrArg List.length h
  obtain rfl : D = D' := Nat.succ.inj h1
  have h2 := (List.replicate_right_inj (Nat.succ_ne_zero D)).1 h
  have h3 := congrFun (congrArg Prod.fst h2) 0
  dsimp only at h3
  rw [Pi.single_eq_same, Pi.single_eq_same] at h3
  rw [Fin.ext (Int.ofNat.inj h3)]

/-- The loop monomial determines its index. -/
theorem famLoop_injective : Function.Injective famLoop := by
  rintro ⟨D, i⟩ ⟨D', i'⟩ h
  have h1 : D + 1 = D' + 1 := by simpa [famLoop] using congrArg List.length h
  obtain rfl : D = D' := Nat.succ.inj h1
  have h2 := (List.replicate_right_inj (Nat.succ_ne_zero D)).1 h
  have h3 := congrFun (congrArg Prod.fst h2) 0
  dsimp only at h3
  rw [Pi.single_eq_same, Pi.single_eq_same] at h3
  rw [Fin.ext (Int.ofNat.inj h3)]

/-- The reach of a displacement in time. -/
theorem reach_time (i : ℕ) :
    ∑ μ : Fin 4, ((Pi.single 0 (i : ℤ) : Fin 4 → ℤ) μ).natAbs = i := by
  rw [Fin.sum_univ_four]
  simp

/-- **THE ORDER OF A WORD**: `i` at the word of the index `(D, i)`, zero at every other word. -/
def wordOrder : DisplacedPlaqMonomial4D → ℕ := Function.extend famWord (fun i ↦ (i.2 : ℕ)) 0

/-- **THE ORDER OF A LOOP MONOMIAL.** -/
def loopOrder : ClosedLoopPoly4D → ℕ := Function.extend famLoop (fun i ↦ (i.2 : ℕ)) 0

/-- The order of a word of a family. -/
theorem wordOrder_famWord (i : Σ D : ℕ, Fin D) : wordOrder (famWord i) = i.2 :=
  famWord_injective.extend_apply _ _ i

/-- The order of a loop monomial of a family. -/
theorem loopOrder_famLoop (i : Σ D : ℕ, Fin D) : loopOrder (famLoop i) = i.2 :=
  famLoop_injective.extend_apply _ _ i

/-- The order of every other word. -/
theorem wordOrder_of_ne {w : DisplacedPlaqMonomial4D} (h : ¬ ∃ i, famWord i = w) :
    wordOrder w = 0 :=
  Function.extend_apply' _ _ _ h

/-- The order of every other loop monomial. -/
theorem loopOrder_of_ne {p : ClosedLoopPoly4D} (h : ¬ ∃ i, famLoop i = p) : loopOrder p = 0 :=
  Function.extend_apply' _ _ _ h

/-- The entries of the order of a word fit into its radius. -/
theorem wordOrder_succ_le (w : DisplacedPlaqMonomial4D) :
    wordOrder w + 1 ≤ plaqWordRadius w := by
  by_cases h : ∃ i, famWord i = w
  · obtain ⟨i, rfl⟩ := h
    rw [wordOrder_famWord]
    refine le_trans (le_of_eq ?_) (le_foldr_max
      (fun it : (Fin 4 → ℤ) × Fin 4 × Fin 4 ↦ (∑ μ : Fin 4, (it.1 μ).natAbs) + 1)
      (List.mem_replicate.2 ⟨Nat.succ_ne_zero i.1, rfl⟩))
    dsimp only
    rw [reach_time]
  · rw [wordOrder_of_ne h, zero_add]
    exact one_le_foldr_max _ w

/-- The entries of the order of a loop monomial fit into its radius. -/
theorem loopOrder_add_five_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {p : ClosedLoopPoly4D} (hp : IsNontrivialClosedLoopPoly4D R p) :
    loopOrder p + 5 ≤ loopPolyRadius p := by
  by_cases h : ∃ i, famLoop i = p
  · obtain ⟨i, rfl⟩ := h
    rw [loopOrder_famLoop]
    refine le_trans (le_of_eq ?_) (le_foldr_max
      (fun it : (Fin 4 → ℤ) × List (Fin 4 × Bool) × Bool ↦
        (∑ μ : Fin 4, (it.1 μ).natAbs) + it.2.1.length + 1)
      (List.mem_replicate.2 ⟨Nat.succ_ne_zero i.1, rfl⟩))
    dsimp only
    rw [reach_time]
    rfl
  · rw [loopOrder_of_ne h, zero_add]
    exact five_le_loopPolyRadius R hp

/-- The words of a family are proper. -/
theorem famWord_proper (i : Σ D : ℕ, Fin D) : IsProperPlaqWord4D (famWord i) := by
  refine ⟨fun h ↦ ?_, fun item hitem ↦ ?_⟩
  · exact Nat.succ_ne_zero i.1 (List.replicate_eq_nil_iff _ |>.1 h)
  · rw [(List.mem_replicate.1 hitem).2]
    exact zero_ne_one

/-- The loop monomials of a family are no heads: they have at least two factors. -/
theorem famLoop_not_head (i : Σ D : ℕ, Fin D) : ¬ IsLoopHead (famLoop i) := by
  have h1 : (famLoop i).length = i.1 + 1 := List.length_replicate
  have h2 : 0 < i.1 := Nat.zero_lt_of_lt i.2.2
  rintro (⟨a, b, c, d', h, -⟩ | ⟨j, k, l, h, -⟩)
  · rw [h, show (figEightHead a b c d').length = 1 from rfl] at h1
    omega
  · rw [h, show (emCovDerivHead j k l).length = 1 from rfl] at h1
    omega

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] in
/-- The holonomy of a walk moves with the links. -/
theorem pathHolonomy_shift {N : Fin 4 → ℕ} (v : Site4D N) (steps : List (Fin 4 × Bool))
    (U : Link4D N → G) (y : Site4D N) :
    pathHolonomy4D (shiftConfig v U) (y + v) steps = pathHolonomy4D U y steps := by
  induction steps generalizing y with
  | nil => rfl
  | cons st rest ih =>
      have h1 : stepLinkElem4D (shiftConfig v U) (y + v) st = stepLinkElem4D U y st := by
        unfold stepLinkElem4D
        split_ifs
        · exact shiftConfig_apply v U y st.1
        · rw [show y + v - Pi.single st.1 1 = (y - Pi.single st.1 1) + v by abel,
            shiftConfig_apply]
      have h2 : stepSite4D (y + v) st = stepSite4D y st + v := by
        unfold stepSite4D
        split_ifs
        · exact add_right_comm y v _
        · abel
      change stepLinkElem4D (shiftConfig v U) (y + v) st *
        pathHolonomy4D (shiftConfig v U) (stepSite4D (y + v) st) rest =
          stepLinkElem4D U y st * pathHolonomy4D U (stepSite4D y st) rest
      rw [h1, h2, ih]

/-- **THE LOOP MONOMIALS OF A FAMILY ARE NOT CONSTANT.** -/
theorem famLoop_nontrivial (L : IsCompactConnectedSimpleLieGroup G) (i : Σ D : ℕ, Fin D) :
    IsNontrivialClosedLoopPoly4D L.carrier.rep (famLoop i) := by
  obtain ⟨⟨_, hact⟩, M, U₁, U₂, hne⟩ :=
    (proper_and_nontrivial_power_sequences L (Nat.succ_le_succ (Nat.zero_le i.1))).2.1
  have h0 := hact _ (List.mem_replicate.2 ⟨Nat.succ_ne_zero i.1, rfl⟩)
  refine ⟨⟨fun h ↦ Nat.succ_ne_zero i.1 (List.replicate_eq_nil_iff _ |>.1 h),
    fun item hitem ↦ ?_⟩, M,
    shiftConfig (idxSite (cube4 (M + 1)) (Pi.single 0 ((i.2 : ℕ) : ℤ))) U₁,
    shiftConfig (idxSite (cube4 (M + 1)) (Pi.single 0 ((i.2 : ℕ) : ℤ))) U₂, ?_⟩
  · rw [(List.mem_replicate.1 hitem).2]
    exact h0
  · have key : ∀ U : Link4D (cube4 (M + 1)) → G,
        closedLoopMonomial L.carrier.rep (famLoop i) 0
          (shiftConfig (idxSite (cube4 (M + 1)) (Pi.single 0 ((i.2 : ℕ) : ℤ))) U) =
        closedLoopMonomial L.carrier.rep (nontrivialLoopPowerPoly (i.1 + 1)) 0 U := by
      intro U
      unfold closedLoopMonomial famLoop nontrivialLoopPowerPoly
      rw [List.map_replicate, List.map_replicate]
      refine congrArg (fun q : ℝ ↦ (List.replicate (i.1 + 1) q).prod) ?_
      unfold closedLoopTraceObs
      dsimp only
      rw [pathHolonomy_shift, idxSite_zero, add_zero]
      rfl
    rw [key, key]
    exact hne

end Families

end

end Aperanton.FamiliesOfRows4D
