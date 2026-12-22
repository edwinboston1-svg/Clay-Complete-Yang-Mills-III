/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanOfTheCharacterOfASquareOfSU2OnTheSliceGivenTheLinksOffIt4D
import Aperanton.FactorForEveryLinkOfAWordOfSU2OneLinkAtATimeOverAnySetOfLinks4D

/-!
# The bound of a walk of SU(2) in the character of every spin, and the second moment of a walk

## What it binds
`Slot`, `wordProd`, `SlotsOver`, `MatCont`, `MatFree`, `ScaledUnitary`, `linkMean`,
`norm_integral_wordProd_le_pow` of root 1979; `MutuallyFree`, `condLink`, `linkTotal`, `starW`
of root 1978; `su2_exists_link_tilt`, `linkMean_conjTranspose` of root 1981; `card_starSet_le`
of root 1983; `spinRep`, `spinChar`, `spinLevel`, `spin_tilted_link`, `spinRep_char` of
root 1989; `spinLevel_one_le`, `spinLevel_two_le`, `abs_spinLevel_le` of root 1999;
`ballot_tab` of root 2005; `slotRho` of root 1998; `su2_char_eq` of root 1985; `spatW` of
`Aperanton.BondMoveDecimation4D`; `wilsonP` of `Aperanton.LayerBlockSplit4D`.

## The statement it supplies
Lemma F (b) of `hand_20261210b/d2_1221/PROOF.md` (section 2) is in the kernel for the defining
representation (roots 1979 to 1985). Here it is stated for the character of every spin and for
a walk: a list of links with directions. For a walk `g` with different links, a mutually free
set `T` of links of the walk and a continuous `Φ` free of `T`, the integral against the weight
of the slice of the character of the spin `m / 2` at the member along `g` times `Φ` is at most
`(m + 1) u ^ card T` times the integral of `|Φ|`, with `u` a bound of the level of that spin on
`[0, 4 β]`. Since `χ² = 1 + χ_1`, the second moment of the trace of a walk against a
non-negative `Φ` free of `T` is at most `1 + 3 u ^ card T` times the integral of `Φ`, with `u`
a bound of the level of the spin one; on the window `0.32956 ≤ β ≤ 0.32957` the level of the
spin one on `[0, 4 β]` is at most `0.2035`, so a walk with two free links has the second moment
at most `1.1243` in the place of `4`. The line works toward the hypothesis `h` of
`su2_first_rung_from_tenth_of_centred` (root 1976) and its form with the bar `1/50`
(root 1994): the second moments of the families of closed walks in the sum over pairs and in
the remainder of the expansion of the layer.

## What it proves
* `dirRho`, `dirRho_unitary`, `dirRho_cont`, `dirRho_eq`, `dirVal`, `dirRho_eq_rho_dirVal`,
  `continuous_dirVal`, `walkVal`, `walkVal_cons`, `continuous_walkVal`, `walkMat`,
  `walkMat_cons`, `walkMat_eq_rho`: a walk in a group and in a representation.
* `splitPre`, `splitSlots`, `splitPre_cons_mem`, `splitPre_cons_not_mem`,
  `splitSlots_cons_mem`, `splitSlots_cons_not_mem`, `walkMat_eq_split`, `matCont_splitPre`,
  `matFree_splitPre`, `splitPre_unitary`, `slotsOver_splitSlots`, `splitSlots_rho`,
  `splitSlots_unitary`, `splitSlots_links`, `length_filter_mem_eq_card`: the matrix of a walk
  as a word over the links of the walk in `T`.
* `su2_spin_linkMean_eq`, `su2_spin_scaledUnitary_linkMean`: the mean of a link of SU(2) in
  the spin `m / 2`.
* `su2_norm_integral_spin_walkMat_le`, `trace_walkMat_spin`,
  `su2_abs_integral_spinChar_walk_le`: Lemma F (b) in every spin.
* `charPlaq_sq_eq`, `su2_integral_walk_sq_le`: the second moment of a walk.
* `level_one_four_le`, `level_two_four_le`, `level_three_four_le`, `level_four_four_le`: the
  levels of the spins to two on `[0, 4 β]` on the window.
* `slotRho_prod_eq`, `trace_slotRho_prod_re`, `su2_integral_walk_sq_le_window`,
  `su2_integral_trace_sq_le_window`: the second moment on the window, in the two forms.

## From which hypotheses
The sides of the slice are even; `β ≥ 0`, and `32956/100000 ≤ β ≤ 32957/100000` in the
statements on the window; the links of the walk are different and the set `T` is mutually free.

## The domain of the theorems
Every group with a topology and every continuous unitary representation in the sections 1 and
2; SU(2) at Wilson's weight in the sections 3 to 5.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.WordOfMutuallyFreeLinks4D
open Aperanton.LinkOfSU2OnTheSlice4D (su2_exists_link_tilt linkMean_conjTranspose)
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab continuous_wilsonP)
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos su2_char_eq)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (slotRho)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. A walk in a group and in a representation -/

section Walks

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Fin 3 → ℕ} {d : ℕ}

/-- The matrix of a link in a direction: `ρ(g)`, or its conjugate transpose for the opposite
direction. -/
def dirRho (R : ContUnitaryRep G d) : Bool → G → Matrix (Fin d) (Fin d) ℂ
  | false, g => R.ρ g
  | true, g => (R.ρ g)ᴴ

theorem dirRho_unitary (R : ContUnitaryRep G d) (b : Bool) (g : G) :
    dirRho R b g * (dirRho R b g)ᴴ = 1 := by
  cases b
  · exact R.ρ_unitary g
  · change (R.ρ g)ᴴ * ((R.ρ g)ᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact R.ρ_conjTranspose_mul g

theorem dirRho_cont (R : ContUnitaryRep G d) (b : Bool) :
    ∀ i j, Continuous fun g : G ↦ dirRho R b g i j := by
  intro i j
  cases b
  · exact R.ρ_cont i j
  · change Continuous fun g : G ↦ star (R.ρ g j i)
    exact continuous_star.comp (R.ρ_cont j i)

theorem dirRho_eq (R : ContUnitaryRep G d) (b : Bool) :
    dirRho R b = R.ρ ∨ dirRho R b = fun g ↦ (R.ρ g)ᴴ := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A member of the group in a direction: the member, or its inverse for the opposite
direction. -/
def dirVal : Bool → G → G
  | false, g => g
  | true, g => g⁻¹

theorem dirRho_eq_rho_dirVal (R : ContUnitaryRep G d) (b : Bool) (g : G) :
    dirRho R b g = R.ρ (dirVal b g) := by
  cases b
  · rfl
  · exact (R.ρ_inv g).symm

theorem continuous_dirVal [IsTopologicalGroup G] (b : Bool) :
    Continuous (dirVal b : G → G) := by
  cases b
  · exact continuous_id
  · exact continuous_inv

/-- The member of the group along a walk: the product of its links, each in its direction. -/
def walkVal (g : List (Link3D M × Bool)) (V : Link3D M → G) : G :=
  (g.map fun x ↦ dirVal x.2 (V x.1)).prod

omit [TopologicalSpace G] in
theorem walkVal_cons (x : Link3D M × Bool) (g : List (Link3D M × Bool)) (V : Link3D M → G) :
    walkVal (x :: g) V = dirVal x.2 (V x.1) * walkVal g V := by
  unfold walkVal
  rw [List.map_cons, List.prod_cons]

theorem continuous_walkVal [IsTopologicalGroup G] (g : List (Link3D M × Bool)) :
    Continuous fun V : Link3D M → G ↦ walkVal g V := by
  induction g with
  | nil => exact continuous_const
  | cons x g ih =>
      have hv : (fun V : Link3D M → G ↦ walkVal (x :: g) V) =
          fun V ↦ dirVal x.2 (V x.1) * walkVal g V := funext fun V ↦ walkVal_cons x g V
      rw [hv]
      exact ((continuous_dirVal x.2).comp (continuous_apply x.1)).mul ih

/-- The matrix of a walk in a representation: the product of the matrices of its links, each in
its direction. -/
def walkMat (R : ContUnitaryRep G d) (g : List (Link3D M × Bool)) (V : Link3D M → G) :
    Matrix (Fin d) (Fin d) ℂ :=
  (g.map fun x ↦ dirRho R x.2 (V x.1)).prod

theorem walkMat_cons (R : ContUnitaryRep G d) (x : Link3D M × Bool)
    (g : List (Link3D M × Bool)) (V : Link3D M → G) :
    walkMat R (x :: g) V = dirRho R x.2 (V x.1) * walkMat R g V := by
  unfold walkMat
  rw [List.map_cons, List.prod_cons]

/-- The matrix of a walk is the matrix of the member along the walk. -/
theorem walkMat_eq_rho (R : ContUnitaryRep G d) (g : List (Link3D M × Bool))
    (V : Link3D M → G) : walkMat R g V = R.ρ (walkVal g V) := by
  induction g with
  | nil => exact R.ρ_one.symm
  | cons x g ih =>
      rw [walkMat_cons, walkVal_cons, R.ρ_mul, ih, dirRho_eq_rho_dirVal]

end Walks

/-! ## Section 2. The matrix of a walk as a word over its links in a set -/

section Split

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Fin 3 → ℕ} {d : ℕ}

/-- The matrix of the links of a walk before its first link in `T`. -/
def splitPre (R : ContUnitaryRep G d) (T : Finset (Link3D M)) :
    List (Link3D M × Bool) → (Link3D M → G) → Matrix (Fin d) (Fin d) ℂ
  | [], _ => 1
  | x :: g, V => if x.1 ∈ T then 1 else dirRho R x.2 (V x.1) * splitPre R T g V

/-- The slots of the links of a walk in `T`, each with the matrix of the links that follow it
up to the next link in `T`. -/
def splitSlots (R : ContUnitaryRep G d) (T : Finset (Link3D M)) :
    List (Link3D M × Bool) → List (Slot G M d)
  | [] => []
  | x :: g =>
      if x.1 ∈ T then (x.1, dirRho R x.2, splitPre R T g) :: splitSlots R T g
      else splitSlots R T g

theorem splitPre_cons_mem (R : ContUnitaryRep G d) (T : Finset (Link3D M))
    {x : Link3D M × Bool} (h : x.1 ∈ T) (g : List (Link3D M × Bool)) (V : Link3D M → G) :
    splitPre R T (x :: g) V = 1 := by
  simp [splitPre, h]

theorem splitPre_cons_not_mem (R : ContUnitaryRep G d) (T : Finset (Link3D M))
    {x : Link3D M × Bool} (h : x.1 ∉ T) (g : List (Link3D M × Bool)) (V : Link3D M → G) :
    splitPre R T (x :: g) V = dirRho R x.2 (V x.1) * splitPre R T g V := by
  simp [splitPre, h]

theorem splitSlots_cons_mem (R : ContUnitaryRep G d) (T : Finset (Link3D M))
    {x : Link3D M × Bool} (h : x.1 ∈ T) (g : List (Link3D M × Bool)) :
    splitSlots R T (x :: g) = (x.1, dirRho R x.2, splitPre R T g) :: splitSlots R T g := by
  simp [splitSlots, h]

theorem splitSlots_cons_not_mem (R : ContUnitaryRep G d) (T : Finset (Link3D M))
    {x : Link3D M × Bool} (h : x.1 ∉ T) (g : List (Link3D M × Bool)) :
    splitSlots R T (x :: g) = splitSlots R T g := by
  simp [splitSlots, h]

/-- **The matrix of a walk is the word of its links in `T`**, with the matrices of the other
links between them. -/
theorem walkMat_eq_split (R : ContUnitaryRep G d) (T : Finset (Link3D M))
    (g : List (Link3D M × Bool)) (V : Link3D M → G) :
    walkMat R g V = splitPre R T g V * wordProd G (splitSlots R T g) V := by
  induction g with
  | nil =>
      change (1 : Matrix (Fin d) (Fin d) ℂ) = 1 * 1
      rw [Matrix.one_mul]
  | cons x g ih =>
      rw [walkMat_cons, ih]
      by_cases h : x.1 ∈ T
      · rw [splitPre_cons_mem R T h, splitSlots_cons_mem R T h, Matrix.one_mul]
        change _ = dirRho R x.2 (V x.1) * splitPre R T g V * wordProd G (splitSlots R T g) V
        rw [Matrix.mul_assoc]
      · rw [splitPre_cons_not_mem R T h, splitSlots_cons_not_mem R T h, Matrix.mul_assoc]

theorem matCont_splitPre (R : ContUnitaryRep G d) (T : Finset (Link3D M))
    (g : List (Link3D M × Bool)) : MatCont (splitPre R T g) := by
  induction g with
  | nil => exact fun i j ↦ continuous_const
  | cons x g ih =>
      by_cases h : x.1 ∈ T
      · have e : splitPre R T (x :: g) = fun _ ↦ 1 :=
          funext fun V ↦ splitPre_cons_mem R T h g V
        rw [e]
        exact fun i j ↦ continuous_const
      · have e : splitPre R T (x :: g) = fun V ↦ dirRho R x.2 (V x.1) * splitPre R T g V :=
          funext fun V ↦ splitPre_cons_not_mem R T h g V
        rw [e]
        exact matCont_mul (matCont_link (dirRho_cont R x.2) x.1) ih

theorem matFree_splitPre (R : ContUnitaryRep G d) (T : Finset (Link3D M))
    (g : List (Link3D M × Bool)) : MatFree T (splitPre R T g) := by
  induction g with
  | nil => exact fun _ _ _ _ ↦ rfl
  | cons x g ih =>
      intro e he V y
      by_cases h : x.1 ∈ T
      · rw [splitPre_cons_mem R T h, splitPre_cons_mem R T h]
      · have hne : x.1 ≠ e := fun h' ↦ h (by rw [h']; exact he)
        rw [splitPre_cons_not_mem R T h, splitPre_cons_not_mem R T h,
          Function.update_of_ne hne, ih e he V y]

theorem splitPre_unitary (R : ContUnitaryRep G d) (T : Finset (Link3D M))
    (g : List (Link3D M × Bool)) (V : Link3D M → G) :
    splitPre R T g V * (splitPre R T g V)ᴴ = 1 := by
  induction g with
  | nil =>
      change (1 : Matrix (Fin d) (Fin d) ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1
      rw [Matrix.conjTranspose_one, Matrix.one_mul]
  | cons x g ih =>
      by_cases h : x.1 ∈ T
      · rw [splitPre_cons_mem R T h, Matrix.conjTranspose_one, Matrix.one_mul]
      · rw [splitPre_cons_not_mem R T h]
        exact unitary_mul (dirRho_unitary R x.2 (V x.1)) ih

theorem slotsOver_splitSlots (R : ContUnitaryRep G d) (T : Finset (Link3D M))
    (g : List (Link3D M × Bool)) : SlotsOver G T (splitSlots R T g) := by
  induction g with
  | nil =>
      intro s hs
      cases hs
  | cons x g ih =>
      by_cases h : x.1 ∈ T
      · rw [splitSlots_cons_mem R T h]
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact ⟨h, dirRho_cont R x.2, matCont_splitPre R T g, matFree_splitPre R T g⟩
        · exact ih s hs'
      · rw [splitSlots_cons_not_mem R T h]
        exact ih

theorem splitSlots_rho (R : ContUnitaryRep G d) (T : Finset (Link3D M))
    (g : List (Link3D M × Bool)) :
    ∀ s ∈ splitSlots R T g, s.2.1 = R.ρ ∨ s.2.1 = fun g ↦ (R.ρ g)ᴴ := by
  induction g with
  | nil =>
      intro s hs
      cases hs
  | cons x g ih =>
      by_cases h : x.1 ∈ T
      · rw [splitSlots_cons_mem R T h]
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact dirRho_eq R x.2
        · exact ih s hs'
      · rw [splitSlots_cons_not_mem R T h]
        exact ih

theorem splitSlots_unitary (R : ContUnitaryRep G d) (T : Finset (Link3D M))
    (g : List (Link3D M × Bool)) :
    ∀ s ∈ splitSlots R T g, ∀ V : Link3D M → G, s.2.2 V * (s.2.2 V)ᴴ = 1 := by
  induction g with
  | nil =>
      intro s hs
      cases hs
  | cons x g ih =>
      by_cases h : x.1 ∈ T
      · rw [splitSlots_cons_mem R T h]
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact fun V ↦ splitPre_unitary R T g V
        · exact ih s hs'
      · rw [splitSlots_cons_not_mem R T h]
        exact ih

/-- The links in the slots are the links of the walk in `T`, in the order of the walk. -/
theorem splitSlots_links (R : ContUnitaryRep G d) (T : Finset (Link3D M))
    (g : List (Link3D M × Bool)) :
    (splitSlots R T g).map Prod.fst = (g.map Prod.fst).filter (· ∈ T) := by
  induction g with
  | nil => rfl
  | cons x g ih =>
      by_cases h : x.1 ∈ T
      · rw [splitSlots_cons_mem R T h, List.map_cons, ih]
        simp [h]
      · rw [splitSlots_cons_not_mem R T h, ih]
        simp [h]

/-- A list of different members that holds every member of `T` has `card T` members in
`T`. -/
theorem length_filter_mem_eq_card {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {T : Finset α} (hT : ∀ e ∈ T, e ∈ l) : (l.filter (· ∈ T)).length = T.card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext e
  rw [List.mem_toFinset, List.mem_filter]
  constructor
  · rintro ⟨_, h⟩
    simpa using h
  · intro h
    exact ⟨hT e h, by simpa using h⟩

end Split

/-! ## Section 3. The mean of a link of SU(2) in every spin -/

section Link

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The mean of the matrix of a link of SU(2) at Wilson's weight in the spin `m / 2`** is the
level of that spin at `κ = β r` times the matrix of a member, with `0 ≤ κ ≤ β` times the number
of squares that hold the link. -/
theorem su2_spin_linkMean_eq (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (e : Link3D M)
    (V : Link3D M → SU2Group) :
    ∃ (κ : ℝ) (u : SU2Group), 0 ≤ κ ∧ κ ≤ β * (starSet e).card ∧
      linkMean SU2Group (wilsonP χ β) (spinRep m).ρ e V =
        ((spinLevel m κ : ℝ) : ℂ) • (spinRep m).ρ u⁻¹ := by
  obtain ⟨r, u, hr, hrc, hstar⟩ := su2_exists_link_tilt hM β e V
  refine ⟨β * r, u, mul_nonneg hβ hr, mul_le_mul_of_nonneg_left hrc hβ, ?_⟩
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hZ : 0 < tiltZ χ (β * r) := tiltZ_pos hχc (β * r)
  have hden : ∫ x, Real.exp (β * r * χ (x * u)) ∂(probHaar SU2Group) = tiltZ χ (β * r) :=
    integral_mul_right_eq_self (μ := probHaar SU2Group)
      (fun g : SU2Group ↦ Real.exp (β * r * χ g)) u
  ext i j
  have key := spin_tilted_link m (β * r) u 1 1 i j
  simp only [Matrix.one_mul, Matrix.mul_one] at key
  have hint : ∫ x, (spinRep m).ρ x i j * ((Real.exp (β * r * χ (x * u)) : ℝ) : ℂ)
        ∂(probHaar SU2Group) =
      ((spinLevel m (β * r) * tiltZ χ (β * r) : ℝ) : ℂ) * (spinRep m).ρ u⁻¹ i j := by
    rw [← key]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact mul_comm _ _
  change condLink SU2Group (wilsonP χ β) e (fun V ↦ (spinRep m).ρ (V e) i j) V =
    (((spinLevel m (β * r) : ℝ) : ℂ) • (spinRep m).ρ u⁻¹) i j
  unfold condLink linkTotal
  simp only [Function.update_self, hstar]
  rw [Matrix.smul_apply, smul_eq_mul, hden, hint, Complex.ofReal_mul]
  have hZc : ((tiltZ χ (β * r) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  field_simp

/-- **The one-link means of SU(2) at Wilson's weight in the spin `m / 2` are scalars times
unitary matrices**, for `u` a bound of the level of that spin on `[0, 4 β]`. -/
theorem su2_spin_scaledUnitary_linkMean (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ)
    (e : Link3D M) (V : Link3D M → SU2Group) {u : ℝ}
    (hu : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 4 * β → |spinLevel m κ| ≤ u) :
    ScaledUnitary u (linkMean SU2Group (wilsonP χ β) (spinRep m).ρ e V) ∧
      ScaledUnitary u
        (linkMean SU2Group (wilsonP χ β) (fun g ↦ ((spinRep m).ρ g)ᴴ) e V) := by
  obtain ⟨κ, g, hκ0, hκ, hmean⟩ := su2_spin_linkMean_eq hM hβ m e V
  have h4 : ((starSet e).card : ℝ) ≤ 4 := by exact_mod_cast card_starSet_le e
  have hκ4 : κ ≤ 4 * β := by
    have h5 := mul_le_mul_of_nonneg_left h4 hβ
    linarith
  have hc : ‖((spinLevel m κ : ℝ) : ℂ)‖ ≤ u := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hu κ hκ0 hκ4
  refine ⟨⟨_, (spinRep m).ρ g⁻¹, (spinRep m).ρ_unitary g⁻¹, hc, hmean⟩,
    ⟨star ((spinLevel m κ : ℝ) : ℂ), ((spinRep m).ρ g⁻¹)ᴴ, ?_, ?_, ?_⟩⟩
  · rw [Matrix.conjTranspose_conjTranspose]
    exact (spinRep m).ρ_conjTranspose_mul g⁻¹
  · rw [norm_star]
    exact hc
  · rw [linkMean_conjTranspose, hmean, Matrix.conjTranspose_smul]

end Link

/-! ## Section 4. Lemma F (b) in every spin, and the second moment of a walk -/

section Bound

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **Lemma F (b) in the spin `m / 2`, for a walk.** On a slice of even sides at Wilson's
weight with `β ≥ 0`, for `u` a bound of the level of the spin `m / 2` on `[0, 4 β]`: for a walk
with different links, a mutually free set `T` and a continuous `Φ` free of the links of `T`,
the integral of the trace of the walk in the spin `m / 2` times `Φ` against the weight of the
slice is at most `u ^ k (m + 1)` times the integral of `‖Φ‖` against the weight, `k` the
number of the links of the walk in `T`. -/
theorem su2_norm_integral_spin_walkMat_le (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ)
    {T : Finset (Link3D M)} (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : (g.map Prod.fst).Nodup) {Φ : (Link3D M → SU2Group) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) {u : ℝ}
    (hu : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 4 * β → |spinLevel m κ| ≤ u) :
    ‖∫ V, (walkMat (spinRep m) g V).trace * Φ V *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
      u ^ ((g.map Prod.fst).filter (· ∈ T)).length * ((m + 1 : ℕ) : ℝ) *
        ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hnd' : ((splitSlots (spinRep m) T g).map Prod.fst).Nodup := by
    rw [splitSlots_links]
    exact hnd.filter _
  have h := norm_integral_wordProd_le_pow SU2Group hM hw hpos hT hΦc hΦ
    (splitSlots (spinRep m) T g) hnd' (slotsOver_splitSlots (spinRep m) T g)
    (A := splitPre (spinRep m) T g) (matCont_splitPre (spinRep m) T g)
    (matFree_splitPre (spinRep m) T g) (splitPre_unitary (spinRep m) T g) (u := u)
    (fun s hs V ↦ by
      rcases splitSlots_rho (spinRep m) T g s hs with h | h
      · rw [h]
        exact (su2_spin_scaledUnitary_linkMean hM hβ m s.1 V hu).1
      · rw [h]
        exact (su2_spin_scaledUnitary_linkMean hM hβ m s.1 V hu).2)
    (splitSlots_unitary (spinRep m) T g)
  have hlen : (splitSlots (spinRep m) T g).length =
      ((g.map Prod.fst).filter (· ∈ T)).length := by
    rw [← splitSlots_links (spinRep m) T g, List.length_map]
  rw [hlen] at h
  simp only [← walkMat_eq_split] at h
  exact h

omit [∀ a, NeZero (M a)] in
/-- The trace of a walk in the spin `m / 2` is the character of that spin at the member along
the walk. -/
theorem trace_walkMat_spin (m : ℕ) (g : List (Link3D M × Bool)) (V : Link3D M → SU2Group) :
    (walkMat (spinRep m) g V).trace = ((spinChar m (walkVal g V) : ℝ) : ℂ) := by
  rw [walkMat_eq_rho]
  exact spinRep_char m (walkVal g V)

/-- **Lemma F (b) for the character of the spin `m / 2` of a walk.** For a walk with different
links that holds every link of a mutually free set `T`, and a continuous real `Φ` free of the
links of `T`: the integral of the character of the spin `m / 2` at the member along the walk
times `Φ` against the weight of the slice is at most `u ^ card T (m + 1)` times the integral of
`|Φ|`, with `u` a bound of the level of that spin on `[0, 4 β]`. -/
theorem su2_abs_integral_spinChar_walk_le (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ)
    {T : Finset (Link3D M)} (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : (g.map Prod.fst).Nodup) (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) {u : ℝ}
    (hu : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 4 * β → |spinLevel m κ| ≤ u) :
    |∫ V, spinChar m (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M)| ≤
      u ^ T.card * ((m : ℝ) + 1) *
        ∫ V, |Φ V| * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have h : ‖∫ V, (walkMat (spinRep m) g V).trace * ((Φ V : ℝ) : ℂ) *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
      u ^ ((g.map Prod.fst).filter (· ∈ T)).length * ((m + 1 : ℕ) : ℝ) *
        ∫ V, ‖((Φ V : ℝ) : ℂ)‖ * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) :=
    su2_norm_integral_spin_walkMat_le hM hβ m hT hnd
      (Φ := fun V ↦ ((Φ V : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hΦc)
      (fun e he V x ↦ by simp only [hΦ e he V x]) hu
  have e1 : ∫ V, (walkMat (spinRep m) g V).trace * ((Φ V : ℝ) : ℂ) *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M) =
      ((∫ V, spinChar m (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change (walkMat (spinRep m) g V).trace * ((Φ V : ℝ) : ℂ) *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) =
      ((spinChar m (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
    rw [trace_walkMat_spin, Complex.ofReal_mul, Complex.ofReal_mul]
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
    push_cast
    ring
  rw [e1, Complex.norm_real, Real.norm_eq_abs, length_filter_mem_eq_card hnd hTg, hcast] at h
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- The square of the character of the defining representation is one plus the character of
the spin one. -/
theorem charPlaq_sq_eq (u : SU2Group) : χ u ^ 2 = 1 + spinChar 2 u := by
  have h := charPlaq_mul_spinChar 0 u
  rw [spinChar_one, spinChar_zero] at h
  rw [pow_two, h]
  ring

/-- **The second moment of a walk through free links.** For a walk with different links that
holds every link of a mutually free set `T`, and a continuous `Φ ≥ 0` free of the links of
`T`: the integral of the square of the character at the member along the walk times `Φ`
against the weight of the slice is at most `1 + 3 u ^ card T` times the integral of `Φ`, with
`u` a bound of the level of the spin one on `[0, 4 β]`. -/
theorem su2_integral_walk_sq_le (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β)
    {T : Finset (Link3D M)} (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : (g.map Prod.fst).Nodup) (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) {u : ℝ}
    (hu : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 4 * β → |spinLevel 2 κ| ≤ u) :
    ∫ V, χ (walkVal g V) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) ≤
      (1 + 3 * u ^ T.card) *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hS : Continuous fun V : Link3D M → SU2Group ↦ spinChar 2 (walkVal g V) :=
    (continuous_spinChar 2).comp (continuous_walkVal g)
  have h := su2_abs_integral_spinChar_walk_le hM hβ 2 hT hnd hTg hΦc hΦ hu
  have habs : (fun V : Link3D M → SU2Group ↦ |Φ V| * spatW SU2Group (wilsonP χ β) V) =
      fun V ↦ Φ V * spatW SU2Group (wilsonP χ β) V := by
    funext V
    rw [abs_of_nonneg (hΦ0 V)]
  rw [habs] at h
  have i1 : Integrable (fun V : Link3D M → SU2Group ↦
      Φ V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
    (hΦc.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun V : Link3D M → SU2Group ↦
      spinChar 2 (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M) :=
    ((hS.mul hΦc).mul hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : ∫ V, χ (walkVal g V) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) =
      ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        ∫ V, spinChar 2 (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change χ (walkVal g V) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V =
      Φ V * spatW SU2Group (wilsonP χ β) V +
        spinChar 2 (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
    rw [charPlaq_sq_eq]
    ring
  have h' : |∫ V, spinChar 2 (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M)| ≤
      u ^ T.card * 3 *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    refine h.trans (le_of_eq ?_)
    norm_num
  rw [hsplit]
  linarith [(abs_le.mp h').2]

end Bound

/-! ## Section 5. The second moment on the window of the first rung -/

section Window

theorem level_one_four_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 131828 / 100000) :
    spinLevel 1 κ ≤ 5251 / 10000 :=
  spinLevel_one_le (K := 14) h0 h (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

theorem level_two_four_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 131828 / 100000) :
    |spinLevel 2 κ| ≤ 2035 / 10000 :=
  spinLevel_two_le (K := 14) h0 h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

theorem level_three_four_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 131828 / 100000) :
    |spinLevel 3 κ| ≤ 134 / 1000 :=
  (abs_spinLevel_le 3 (K := 12) h0 h (by norm_num)).trans (by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

theorem level_four_four_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 131828 / 100000) :
    |spinLevel 4 κ| ≤ 34 / 1000 :=
  (abs_spinLevel_le 4 (K := 12) h0 h (by norm_num)).trans (by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

omit [∀ a, NeZero (M a)] in
/-- The product of the matrices of the links of a walk in the defining representation, in the
form of root 1998, is the matrix of the walk. -/
theorem slotRho_prod_eq (g : List (Link3D M × Bool)) (V : Link3D M → SU2Group) :
    (g.map fun x ↦ slotRho x.2 (V x.1)).prod = walkMat su2FundRep g V := by
  have hs : ∀ (b : Bool) (u : SU2Group), slotRho b u = dirRho su2FundRep b u := fun b u ↦ by
    cases b <;> rfl
  unfold walkMat
  simp only [hs]

omit [∀ a, NeZero (M a)] in
/-- The real part of the trace of a walk in the defining representation is the character at
the member along the walk. -/
theorem trace_slotRho_prod_re (g : List (Link3D M × Bool)) (V : Link3D M → SU2Group) :
    ((g.map fun x ↦ slotRho x.2 (V x.1)).prod).trace.re = χ (walkVal g V) := by
  rw [slotRho_prod_eq, walkMat_eq_rho]
  have h : (su2FundRep.ρ (walkVal g V)).trace = ((χ (walkVal g V) : ℝ) : ℂ) :=
    su2_char_eq (walkVal g V)
  rw [h, Complex.ofReal_re]

/-- **The second moment of a walk on the window of the first rung.** For SU(2) at Wilson's
weight with `0.32956 ≤ β ≤ 0.32957` on a slice of even sides: for a walk with different links
that holds every link of a mutually free set `T`, and a continuous `Φ ≥ 0` free of the links
of `T`, the integral of the square of the character at the member along the walk times `Φ` is
at most `1 + 3 (0.2035) ^ card T` times the integral of `Φ`. -/
theorem su2_integral_walk_sq_le_window (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)} (hnd : (g.map Prod.fst).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) {Φ : (Link3D M → SU2Group) → ℝ}
    (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) :
    ∫ V, χ (walkVal g V) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) ≤
      (1 + 3 * (2035 / 10000) ^ T.card) *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
  su2_integral_walk_sq_le hM (by linarith) hT hnd hTg hΦc hΦ hΦ0
    fun κ h0 h4 ↦ level_two_four_le h0 (by linarith)

/-- **The second moment of the trace of a walk on the window**, in the form of roots 1998 and
2010: the square of the real part of the trace of the product of the matrices of the links. -/
theorem su2_integral_trace_sq_le_window (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)} (hnd : (g.map Prod.fst).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) {Φ : (Link3D M → SU2Group) → ℝ}
    (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) :
    ∫ V, ((g.map fun x ↦ slotRho x.2 (V x.1)).prod).trace.re ^ 2 * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      (1 + 3 * (2035 / 10000) ^ T.card) *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  simp only [trace_slotRho_prod_re]
  exact su2_integral_walk_sq_le_window hM hβ1 hβ2 hT hnd hTg hΦc hΦ hΦ0

end Window

end

end Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
