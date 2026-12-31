/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
import Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D
/-!
# The new pair in a window of a block step has a clean field and is paid at its wall

Namespace `Aperanton.TheNewPairInAWindowOfABlockStepHasACleanFieldAndIsPaidAtItsWall4D`.

## What it binds

The mesh of a field with a middle of any size and new products on its coarse edges (`MeshWith`, root
2978), the new pair of field and frames that is made from it (`NewPair`, root 2998), and the clean
fields of a box of the torus (`CleanOn`, `placeBox`, set 1222tw).

## What it proves

1. `size_le_of_small`, `mesh_defect_le`: THE PLAQUETTES OF A MESH ROUND A FIELD WITH SMALL
   PLAQUETTES ARE SMALL: at most `180 C s` in the shells and `2 C / L ^ 2` in the cells of the
   middle, whatever the products of the coarse edges are.
2. `place_of_mem`, `next_place`, `corners_mem`, `defect_reading_le`: the places of a box, and the
   reading of a clean field on the lattice.
3. `newPair_clean`: THE NEW FIELD OF A WINDOW IS CLEAN if the old one is.
4. `exists_mesh_position_le`: root 2999's choice of the position, with the mesh in its conclusion.
5. `exists_clean_position_le`: THE NEW PAIR IS PAID BY THE WALL AND ITS FIELD IS CLEAN: one new pair
   has in the window at most `C` times the energy of the old pair near the wall and `C t ^ 2` for
   every coarse place of the middle, and its field is `K (s + 1 / L ^ 2)`-clean.

## The proof

In the shell with cells of the side `2 ^ i` the mesh has plaquettes of at most `C / 4 ^ i` times the
size of the old field near them at that scale, and this size is at most `180 s 4 ^ i`. In a cell of
the middle the products round its squares are at most two.

## The row

In the energy of a pair that cannot save (root 2999) the action was the energy itself, which
compares any two fields. The action of a later level compares clean fields (set 1222tw), so the
competitor has to be clean.

## The constants at the values the hypotheses force

`C` and `K` are absolute numbers. With the side `L` the exponential of the square root of the
logarithm of the coupling, `1 / L ^ 2` is below every negative power of that root, so a field that
is clean with a small multiple of a threshold has a competitor that is clean with the threshold.

## The controls

For the coarse field one and the old field one, `s = t = 0`: the new field has the plaquettes of a
mesh of the unit field, at most `K / L ^ 2`. The forged claim leaves this term out.

## The field it works towards

The chance of a rough place at the next level and the exchange of outsides (roots 2982, 3002) in the
second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`size_le_of_small`; `mesh_defect_le`; `place_of_mem`; `pt_mem_place`; `next_place`; `corners_mem`;
`defect_reading_le`; `newPair_clean`; `exists_mesh_position_le`; `exists_clean_position_le`.

## The domain of the statements

SU(2) in four dimensions; every side `2 ^ J` with `J` positive, every torus with room for the
window, every coarse field with plaquettes of at most `t` in the middle; every box of the fine torus
that holds the window with two blocks round its middle and is smaller than the torus.
-/

set_option autoImplicit false

namespace Aperanton.TheNewPairInAWindowOfABlockStepHasACleanFieldAndIsPaidAtItsWall4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne cell)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
open Aperanton.MovingMirror4D (loop)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D (CleanOn)
open Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
  (cell_eq_loop)
open Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D (placeBox)

/-! ## Section 1. The plaquettes of a mesh round a field with small plaquettes -/

section Mesh

open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D
open Aperanton.AGradedMeshWithAMiddleOfAnySizeAndNewProductsOnItsCoarseEdges4D

variable {C s : ℝ} {M J : ℕ} {U h W : Field4}

/-- The size of a field near a site where its plaquettes are at most `s`. -/
theorem size_le_of_small {x : Fin 4 → ℤ} {i : ℕ} (hs : 0 ≤ s)
    (hsm : ∀ y ∈ sitesNear x (2 * 2 ^ i), ∀ a b, a ≠ b → defect U y a b ≤ s) :
    dev (2 ^ i) (2 ^ (i - 1)) U x ≤ 180 * s * ((2 ^ i : ℕ) : ℝ) ^ 2 := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((2 ^ i : ℕ) : ℝ) := ⟨_, rfl⟩
  have h1 := near_le_of_small hsm
  unfold dev
  rw [← hP] at h1 ⊢
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (min_le_right _ _).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg P)).trans (le_of_eq ?_)
  ring

/-- **THE PLAQUETTES OF A MESH ROUND A FIELD WITH SMALL PLAQUETTES ARE SMALL.** If those of the old
    field are at most `s` in the box that is two cells larger than the middle, then those of the
    mesh in its first box are at most `180 C s` and `2 C` over the square of the side of the
    cells. -/
theorem mesh_defect_le (hC : 0 < C) (hs : 0 ≤ s) (hM : 2 ^ J ∣ M) (hU : UnitField U)
    (hh : UnitField h) (hW : MeshWith C M J U h W)
    (hsm : ∀ y : Fin 4 → ℤ, (∀ i, -(2 * ((2 ^ J : ℕ) : ℤ)) ≤ y i ∧
      y i ≤ M + 2 * ((2 ^ J : ℕ) : ℤ)) → ∀ a b, a ≠ b → defect U y a b ≤ s)
    {x : Fin 4 → ℤ} {μ ν : Fin 4} (hx : InMesh M J 0 x μ ν) :
    defect W x μ ν ≤ 180 * C * s + 2 * C / ((2 ^ J : ℕ) : ℝ) ^ 2 := by
  have h4 : ∃ i ≤ J, InMesh M J i x μ ν ∧ (i < J → ¬InMesh M J (i + 1) x μ ν) := by
    by_contra hcon
    push Not at hcon
    have h5 : ∀ i ≤ J, InMesh M J i x μ ν := by
      intro i
      induction i with
      | zero => exact fun _ ↦ hx
      | succ n ih =>
        intro hn
        exact (hcon n (by omega) (ih (by omega))).2
    exact absurd (hcon J le_rfl (h5 J le_rfl)).1 (lt_irrefl _)
  obtain ⟨i, hi, h5, h6⟩ := h4
  have hPJ : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) ^ 2 := by positivity
  have t1 : 0 ≤ 180 * C * s := by positivity
  have t2 : 0 ≤ 2 * C / ((2 ^ J : ℕ) : ℝ) ^ 2 := by positivity
  rcases Nat.lt_or_ge i J with hi' | hi'
  · have hP0 : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) ^ 2 := by positivity
    have h8 := hW.shell i hi' x μ ν h5 (h6 hi')
    have h9 : dev (2 ^ i) (2 ^ (i - 1)) U x ≤ 180 * s * ((2 ^ i : ℕ) : ℝ) ^ 2 := by
      refine size_le_of_small hs fun y hy a b hab ↦ hsm y (fun k ↦ ?_) a b hab
      have q1 := mem_sitesNear.mp hy k
      have q2 := (inMesh_iff.mp h5).2.1 k
      have q3 := lo_add_side (M := M) hi
      have q4 : lo J i = 2 * ((2 ^ i : ℕ) : ℤ) - 2 * ((2 ^ J : ℕ) : ℤ) := rfl
      have q5 : ((2 * 2 ^ i : ℕ) : ℤ) = 2 * ((2 ^ i : ℕ) : ℤ) := Nat.cast_mul 2 (2 ^ i)
      rw [q5] at q1
      obtain ⟨P, hP⟩ : ∃ P : ℤ, P = ((2 ^ i : ℕ) : ℤ) := ⟨_, rfl⟩
      obtain ⟨T, hT⟩ : ∃ T : ℤ, T = ((2 ^ J : ℕ) : ℤ) := ⟨_, rfl⟩
      rw [← hP] at q1 q3 q4
      rw [← hT] at q3 q4 ⊢
      obtain ⟨b, hb⟩ : ∃ b : ℤ, b = lo J i + (side M J i : ℤ) := ⟨_, rfl⟩
      rw [← hb] at q2 q3
      omega
    have h10 : ((2 ^ i : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤
        ((2 ^ i : ℕ) : ℝ) ^ 2 * (180 * C * s) := by
      refine h8.trans ((mul_le_mul_of_nonneg_left h9 hC.le).trans (le_of_eq ?_))
      ring
    exact (le_of_mul_le_mul_left h10 hP0).trans (le_add_of_nonneg_right t2)
  · have e : i = J := le_antisymm hi hi'
    rw [e] at h5
    have h7 : PlaqIn (0 : Fin 4 → ℤ) M univ x μ ν := by
      unfold InMesh at h5
      rwa [cor_last, side_last] at h5
    obtain ⟨z, hz, hzR, h8⟩ := exists_cell (L := 2 ^ J) (by positivity)
      (fun k ↦ dvd_zero (((2 ^ J : ℕ) : ℤ))) hM h7
    have hzR' : ∀ k, 0 ≤ z k ∧ z k + ((2 ^ J : ℕ) : ℤ) ≤ M := by
      intro k
      have q1 := hzR k
      exact ⟨q1.1, q1.2.trans (zero_add (M : ℤ)).le⟩
    have h9 := hW.cell z 2 (by norm_num) hz hzR'
      (fun z' a b _ _ ↦ edgeSquare_le_two hU hh z' a b) (fun _ ↦ dev_le_two _ _ U z) x μ ν h8
    refine le_trans ?_ (le_add_of_nonneg_left t1)
    rw [le_div_iff₀ hPJ]
    linarith only [h9]

end Mesh

/-! ## Section 2. The new field of a window is clean -/

section Torus

open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D (defect)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (Field4 defect_eq_of_not_in)
open Aperanton.AGradedMeshWithAMiddleOfAnySizeAndNewProductsOnItsCoarseEdges4D (MeshWith InMesh)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (intAt
  reads_cell fieldAt unit_fieldAt reads_fieldAt)
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Room
  NewPair products unit_products baseAt)

section Places

variable {N : Fin 4 → ℕ} {v : Site4D N} {lo hi : ℕ}

theorem place_of_mem {x : Site4D N} (hx : x ∈ placeBox v lo hi) :
    ∃ a : Fin 4 → ℕ, (∀ μ, lo ≤ a μ ∧ a μ < hi) ∧ x = pt v a := by
  choose a ha using hx
  exact ⟨a, fun μ ↦ (ha μ).1, funext fun μ ↦ (ha μ).2⟩

theorem pt_mem_place {a : Fin 4 → ℕ} (h : ∀ μ, lo ≤ a μ ∧ a μ < hi) : pt v a ∈ placeBox v lo hi :=
  fun κ ↦ ⟨a κ, h κ, rfl⟩

/-- If a step from a place of a box that is smaller than the torus stays in the box, the height
    stays below the wall. -/
theorem next_place (hhi : ∀ μ, hi < N μ) {a : Fin 4 → ℕ} (ha : ∀ μ, lo ≤ a μ ∧ a μ < hi) {μ : Fin 4}
    (h : shiftSite4D (pt v a) μ ∈ placeBox v lo hi) : a μ + 1 < hi := by
  obtain ⟨b, hb, h1⟩ := h μ
  rw [shift_pt] at h1
  have h2 : v μ + ((a μ + 1 : ℕ) : ZMod (N μ)) = v μ + (b : ZMod (N μ)) := by
    rw [← h1]
    change _ = v μ + ((Function.update a μ (a μ + 1) μ : ℕ) : ZMod (N μ))
    rw [Function.update_self]
  have h3 := (ZMod.natCast_eq_natCast_iff' (a μ + 1) b (N μ)).mp (add_left_cancel h2)
  have h4 := hhi μ
  have h5 := (ha μ).2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  omega

/-- The four corners of a square with its first corner below the walls. -/
theorem corners_mem {a : Fin 4 → ℕ} (ha : ∀ μ, lo ≤ a μ ∧ a μ + 1 < hi) {α β : Fin 4}
    (hab : α ≠ β) : pt v a ∈ placeBox v lo hi ∧ shiftSite4D (pt v a) α ∈ placeBox v lo hi ∧
      shiftSite4D (pt v a) β ∈ placeBox v lo hi ∧
        shiftSite4D (shiftSite4D (pt v a) α) β ∈ placeBox v lo hi := by
  have h1 : ∀ γ κ, lo ≤ Function.update a γ (a γ + 1) κ ∧
      Function.update a γ (a γ + 1) κ < hi := by
    intro γ κ
    by_cases h : κ = γ
    · subst h
      rw [Function.update_self]
      have h2 := ha κ
      omega
    · rw [Function.update_of_ne h]
      have h2 := ha κ
      omega
  refine ⟨pt_mem_place fun κ ↦ ⟨(ha κ).1, (Nat.lt_succ_self _).trans (ha κ).2⟩, ?_, ?_, ?_⟩
  · rw [shift_pt]
    exact pt_mem_place (h1 α)
  · rw [shift_pt]
    exact pt_mem_place (h1 β)
  · rw [shift_pt, shift_pt]
    refine pt_mem_place fun κ ↦ ?_
    by_cases h : κ = β
    · subst h
      rw [Function.update_self, Function.update_of_ne hab.symm]
      have h2 := ha κ
      omega
    · rw [Function.update_of_ne h]
      exact h1 α κ

end Places

variable {Nf Nc : Fin 4 → ℕ} {lo hi : ℕ} {s : ℝ}

/-- The reading of a field that is clean in a box has small plaquettes there. -/
theorem defect_reading_le {x₀ : Site4D Nf} {b : Fin 4 → ℤ} {U : Link4D Nf → SU2Group}
    (hhi : ∀ μ, hi < Nf μ) (hU : CleanOn (offOne quatHom) s (placeBox x₀ lo hi) U)
    {y : Fin 4 → ℤ} (hy : ∀ i, (lo : ℤ) ≤ y i + b i ∧ y i + b i + 1 < hi) {α β : Fin 4}
    (hab : α ≠ β) : defect (fieldAt x₀ b U) y α β ≤ s := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 4 → ℕ, ∀ i, ((a i : ℕ) : ℤ) = y i + b i :=
    ⟨fun i ↦ (y i + b i).toNat, fun i ↦ Int.toNat_of_nonneg (by
      have h1 := (hy i).1
      omega)⟩
  have h1 : intAt a b = y := funext fun i ↦ by
    change ((a i : ℕ) : ℤ) - b i = y i
    rw [ha, add_sub_cancel_right]
  have h2 : ∀ i, lo ≤ a i ∧ a i + 1 < hi := fun i ↦ by
    have h3 := hy i
    rw [← ha] at h3
    omega
  have h4 : ∀ i, a i + 1 < Nf i := fun i ↦ (h2 i).2.trans (hhi i)
  have h5 := reads_cell (reads_fieldAt x₀ b U) (fun i ↦ (Nat.lt_succ_self _).trans (h4 i)) (h4 α)
    (h4 β)
  rw [h1] at h5
  rw [← h5, cell_eq_loop]
  obtain ⟨m1, m2, m3, m4⟩ := corners_mem (v := x₀) h2 hab
  exact hU (pt x₀ a) α β hab m1 m2 m3 m4

/-- **THE NEW FIELD OF A WINDOW IS CLEAN.** If the old field is `s`-clean in a box that holds the
    window with two blocks round its middle, the new one is clean there with `(1 + 180 C) s` and
    `2 C / L ^ 2`. -/
theorem newPair_clean {L c₀ c₁ J : ℕ} {C : ℝ} {U U' : Link4D Nf → SU2Group}
    {r r' : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group} {y₀ : Site4D Nc}
    {w : Fin 4 → ℕ} {W : Field4} (hC : 0 < C) (hLJ : L = 2 ^ J) (hR : Room L Nf Nc c₀ c₁)
    (hw : ∀ i, w i < L)
    (hW : MeshWith C (L * (c₁ - c₀)) J (fieldAt (blockBase L y₀) (baseAt L c₀ w) U)
      (products L c₀ r V y₀ w) W) (hP : NewPair L c₀ c₁ U r V y₀ w W U' r')
    (hlo : lo + 2 * L ≤ L * c₀) (hhi : L * c₁ + 3 * L + 2 ≤ hi) (hhi' : ∀ μ, hi < Nf μ)
    (hs : 0 ≤ s) (hU : CleanOn (offOne quatHom) s (placeBox (blockBase L y₀) lo hi) U) :
    CleanOn (offOne quatHom) ((1 + 180 * C) * s + 2 * C / (L : ℝ) ^ 2)
      (placeBox (blockBase L y₀) lo hi) U' := by
  intro x μ ν hμν h1 h2 h3 h4
  obtain ⟨a, ha, rfl⟩ := place_of_mem h1
  have hμ := next_place hhi' ha h2
  have hν := next_place hhi' ha h3
  have haN : ∀ κ, a κ < Nf κ := fun κ ↦ (ha κ).2.trans (hhi' κ)
  have hs' : s ≤ (1 + 180 * C) * s + 2 * C / (L : ℝ) ^ 2 := by
    have t1 : 0 ≤ 180 * C * s := by positivity
    have t2 : 0 ≤ 2 * C / (L : ℝ) ^ 2 := by positivity
    linarith only [t1, t2]
  have e1 := reads_cell hP.reads haN (hμ.trans (hhi' μ)) (hν.trans (hhi' ν))
  rw [← cell_eq_loop, e1]
  by_cases hin : InMesh (L * (c₁ - c₀)) J 0 (intAt a (baseAt L c₀ w)) μ ν
  · have hMd : 2 ^ J ∣ L * (c₁ - c₀) := hLJ ▸ Dvd.intro _ rfl
    have h5 := mesh_defect_le hC hs hMd (unit_fieldAt (blockBase L y₀) (baseAt L c₀ w) U)
      (unit_products L c₀ r V y₀ w) hW (fun y hy α β hab ↦ by
        refine defect_reading_le hhi' hU (fun i ↦ ?_) hab
        have q1 := hy i
        have q2 := hw i
        have q3 : L * (c₁ - c₀) + L * c₀ = L * c₁ := by
          rw [← Nat.mul_add]
          congr 1
          have h6 := hR.lt
          omega
        have q4 : baseAt L c₀ w i = ((L * c₀ + w i : ℕ) : ℤ) := rfl
        rw [← hLJ] at q1
        rw [q4]
        obtain ⟨A, hA⟩ : ∃ A, A = L * c₀ := ⟨_, rfl⟩
        obtain ⟨B, hB⟩ : ∃ B, B = L * c₁ := ⟨_, rfl⟩
        obtain ⟨M, hM⟩ : ∃ M, M = L * (c₁ - c₀) := ⟨_, rfl⟩
        rw [← hM] at q1 q3
        rw [← hA] at q3 hlo ⊢
        rw [← hB] at q3 hhi
        omega) hin
    rw [← hLJ] at h5
    refine h5.trans ?_
    linarith only [hs]
  · rw [defect_eq_of_not_in hW.out hμν hin]
    have e2 := reads_cell (reads_fieldAt (blockBase L y₀) (baseAt L c₀ w) U) haN
      (hμ.trans (hhi' μ)) (hν.trans (hhi' ν))
    rw [← e2, cell_eq_loop]
    exact (hU _ μ ν hμν h1 h2 h3 h4).trans hs'

end Torus
/-! ## Section 3. A position at which the new pair is paid by the wall, with its mesh -/

section Choice

open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (TwoSided along along_zero along_succ
  offOne_nonneg cell_nonneg squareHol squareHol_one)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D (UnitField defect defect_comm next run
  run_succ up up_self up_ne)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (Field4 shiftField Active active_link cor lo
  FaceOf)
open Aperanton.AGradedMeshWithAMiddleOfAnySizeAndNewProductsOnItsCoarseEdges4D (side lo_add_side
  MeshWith edge edgeSquare norm_edge exists_mesh_with_edges)
open Aperanton.ThePlaquettesOfAGradedMeshOnThePlanesThroughItsCornersInTheMeanOverItsPlaces4D
  (offsets mem_offsets card_offsets fieldSum fieldSum_nonneg region mem_region layer mem_layer
  cells mem_cells onPlanes mem_onPlanes sum_planes_mesh_le)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  coarseOf NearBlock cubeLinks blockWeight blockWeight_nonneg)
open Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D
  renaming sum_ite_le → sum_if_le
open Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D

/-- **THE ENERGY OF THE WINDOW FOR ONE NEW PAIR IS PAID BY THE WALL**, with the mesh from which the
    new pair is made. The proof is that of root 2999 (`exists_position_le`); the mesh of the
    position stands in the conclusion. -/
theorem exists_mesh_position_le {α₁ α₂ : ℝ} (ha₁ : 0 < α₁) (ha₂ : 0 < α₂) :
    ∃ C Cm : ℝ, 1 ≤ C ∧ 0 < Cm ∧
    ∀ (J c₀ c₁ : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
      (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (t : ℝ), 0 < J →
      Room (2 ^ J) Nf Nc c₀ c₁ →
      (∀ d ∈ Win c₀ c₁, ∀ κ i, cell quatHom V (pt y₀ d) κ i ≤ t) → 0 ≤ t →
      ∃ w W U' r', (∀ i, w i < 2 ^ J) ∧
        MeshWith Cm (2 ^ J * (c₁ - c₀)) J (fieldAt (blockBase (2 ^ J) y₀) (baseAt (2 ^ J) c₀ w) U)
          (products (2 ^ J) c₀ r V y₀ w) W ∧
        NewPair (2 ^ J) c₀ c₁ U r V y₀ w W U' r' ∧
        ∑ c ∈ Win (c₀ - 6) (c₁ + 6), siteEnergy α₁ α₂ (2 ^ J) U' r' V (pt y₀ c) ≤
          C * (∑ c ∈ Shell c₀ c₁ 6 5, siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c) +
            t ^ 2 * ((c₁ - c₀ : ℕ) : ℝ) ^ 4) := by
  classical
  obtain ⟨Cm, hCm, hmesh⟩ := exists_mesh_with_edges
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 9307872 + 2 / α₁ + 1064 / α₂ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : ℝ, Q₁ = 36 ^ 4 * (1 + 640 * Cm ^ 2) := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂ : ℝ, Q₂ = 512 * Cm ^ 2 := ⟨_, rfl⟩
  have hQ₁0 : 0 ≤ Q₁ := by
    rw [hQ₁]
    positivity
  have hQ₂0 : 0 ≤ Q₂ := by
    rw [hQ₂]
    positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 81 + 2916 * α₁ + 236196 * α₂ := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  refine ⟨1 + 16 * E * (Q₁ + 165888 * B * Q₂ + 2 * Q₂) + 8 * α₁ * B, Cm, ?_, hCm, ?_⟩
  · have h1 : 0 ≤ 16 * E * (Q₁ + 165888 * B * Q₂ + 2 * Q₂) := by positivity
    have h2 : 0 ≤ 8 * α₁ * B := by positivity
    linarith
  intro J c₀ c₁ Nf Nc _ _ U r V y₀ t hJ hR ht ht0
  obtain ⟨L, hLJ⟩ : ∃ L, L = 2 ^ J := ⟨_, rfl⟩
  rw [← hLJ] at hR ⊢
  have hL := hR.pos
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h7 := hR.low
  have hlt := hR.lt
  have hMd : 2 ^ J ∣ L * (c₁ - c₀) := hLJ ▸ Dvd.intro _ rfl
  -- the meshes and the new pairs of all positions
  choose W hW using fun w : Fin 4 → ℕ ↦ hmesh (L * (c₁ - c₀)) J
    (fieldAt (blockBase L y₀) (baseAt L c₀ w) U) (products L c₀ r V y₀ w) hJ hMd
    (unit_fieldAt _ _ U) (unit_products L c₀ r V y₀ w)
  have hpair : ∀ w : Fin 4 → ℕ, ∃ p : (Link4D Nf → SU2Group) × (Site4D Nc × Site4D Nf → SU2Group),
      (∀ i, w i < L) → NewPair L c₀ c₁ U r V y₀ w (W w) p.1 p.2 := by
    intro w
    by_cases hw : ∀ i, w i < L
    · obtain ⟨U', r', h1⟩ := exists_newPair hLJ hR U r V y₀ hw (hW w)
      exact ⟨(U', r'), fun _ ↦ h1⟩
    · exact ⟨(U, r), fun h ↦ absurd h hw⟩
  choose p hp using hpair
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ c ∈ Shell c₀ c₁ 6 5, siteEnergy α₁ α₂ L U r V (pt y₀ c) :=
    ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ c ∈ Shell c₀ c₁ 4 0, ∑ ν, linkCost L U r V y₀ c ν := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = t ^ 2 * ((c₁ - c₀ : ℕ) : ℝ) ^ 4 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    positivity
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun c _ ↦ siteEnergy_nonneg ha₁.le ha₂.le L U r V _
  -- the costs of the links near the wall
  have hKS : K ≤ B * S := by
    rw [hK, hS, hB]
    refine sum_linkCost_le hL hR.fine y₀ (Z' := Shell c₀ c₁ 5 1) (fun c hc μ ↦ ?_)
      (fun c hc μ ↦ ?_) (fun c hc ↦ ?_) (fun c hc ν ↦ ?_) (fun c hc c' hcc ↦ ?_)
      (fun c hc μ ↦ ?_) ha₁ ha₂ U r V
    · have h1 := (mem_shell.mp hc).1 μ
      omega
    · have h1 := (mem_shell.mp hc).1 μ
      have h2 := hR.high μ
      omega
    · obtain ⟨h1, i, h2⟩ := mem_shell.mp hc
      refine mem_shell.mpr ⟨fun μ ↦ ?_, i, ?_⟩
      · have h3 := h1 μ
        omega
      · omega
    · obtain ⟨h1, i, h2⟩ := mem_shell.mp hc
      have hstep : ∀ μ, c μ ≤ Function.update c ν (c ν + 1) μ ∧
          Function.update c ν (c ν + 1) μ ≤ c μ + 1 := fun μ ↦ by
        by_cases hμ : μ = ν
        · subst hμ
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hμ]
          omega
      refine mem_shell.mpr ⟨fun μ ↦ ?_, i, ?_⟩
      · have h3 := h1 μ
        have h4 := hstep μ
        omega
      · have h4 := hstep i
        omega
    · obtain ⟨h1, i, h2⟩ := mem_shell.mp hc
      refine mem_shell.mpr ⟨fun μ ↦ ?_, i, ?_⟩
      · have h3 := h1 μ
        have h4 := hcc μ
        omega
      · have h4 := hcc i
        omega
    · have h1 := (mem_shell.mp hc).1 μ
      have h2 := hR.high μ
      omega
  have hlin : ∑ c ∈ Shell c₀ c₁ 4 0, ∑ ν, lineSpread L U r V y₀ c ν ≤ K := by
    rw [hK]
    refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun ν _ ↦ ?_
    unfold linkCost
    exact le_add_of_nonneg_right (div_nonneg (add_nonneg (cornerEnergy_nonneg L U r _)
      (cornerEnergy_nonneg L U r _)) (sq_nonneg _))
  -- the plane sums over the positions
  obtain ⟨U₀, hU₀⟩ : ∃ U₀, U₀ = fieldAt (blockBase L y₀) (baseAt L c₀ fun _ ↦ 0) U := ⟨_, rfl⟩
  have hbase : ∀ v ∈ offsets L, shiftField U₀ v =
      fieldAt (blockBase L y₀) (baseAt L c₀ fun i ↦ (v i).toNat) U := by
    intro v hv
    have h1 : baseAt L c₀ (fun _ ↦ 0) + v = baseAt L c₀ fun i ↦ (v i).toNat := funext fun i ↦ by
      have h2 := mem_offsets.mp hv i
      change ((L * c₀ + 0 : ℕ) : ℤ) + v i = ((L * c₀ + (v i).toNat : ℕ) : ℤ)
      omega
    rw [hU₀, shiftField_fieldAt, h1]
  have hlayer : fieldSum (layer (L * (c₁ - c₀)) L) U₀ ≤ S := by
    rw [hU₀, hS]
    refine (layer_le hR U y₀).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    unfold siteEnergy
    have h1 := mul_nonneg ha₁.le (siteNoise_nonneg L U r V (pt y₀ c))
    have h2 := mul_nonneg ha₂.le (div_nonneg (frameExcess_nonneg L U r (pt y₀ c))
      (sq_nonneg (L : ℝ)))
    linarith
  have hcells : ∑ w ∈ spots L, ∑ z ∈ cells (L * (c₁ - c₀)) L,
      (t + 4 * slipSum L c₀ c₁ U r V y₀ w (placeOf L c₀ z)) ^ 2 ≤
      (L : ℝ) ^ 4 * (2 * Y + 165888 * K) := by
    refine (Finset.sum_le_sum fun w _ ↦ sum_cells_le hR U r V y₀ w t).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, card_spots, nsmul_eq_mul, ← Finset.mul_sum,
      Nat.cast_pow]
    have h1 : ∑ w ∈ spots L, ∑ d ∈ Shell c₀ c₁ 4 0, ∑ ν, slip L c₀ c₁ U r V y₀ w d ν ^ 2 ≤
        (L : ℝ) ^ 4 * K := by
      rw [Finset.sum_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlin (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum fun ν _ ↦ sum_slip_le hL U r V y₀ d ν
    rw [hY]
    linarith
  have hplane : ∀ Z : Finset (Fin 4), ∑ w ∈ spots L, planeSum L c₀ c₁ (W w) Z ≤
      (L : ℝ) ^ 4 * (Q₁ * S + Q₂ * (2 * Y + 165888 * K)) := by
    intro Z
    have h1 : ∑ v ∈ offsets (2 ^ J), ((2 ^ J : ℕ) : ℝ) ^ Z.card * fieldSum (onPlanes (2 ^ J) Z
        (region (L * (c₁ - c₀)) (2 ^ J))) (W fun i ↦ (v i).toNat) ≤
        36 ^ 4 * (1 + 640 * Cm ^ 2) * ((2 ^ J : ℕ) : ℝ) ^ 4 *
          fieldSum (layer (L * (c₁ - c₀)) (2 ^ J)) U₀ +
          512 * Cm ^ 2 * ∑ v ∈ offsets (2 ^ J), ∑ z ∈ cells (L * (c₁ - c₀)) (2 ^ J),
            (t + 4 * slipSum L c₀ c₁ U r V y₀ (fun i ↦ (v i).toNat) (placeOf L c₀ z)) ^ 2 := by
      refine sum_planes_mesh_le (C := Cm) hMd U₀
        (h := fun v ↦ products L c₀ r V y₀ fun i ↦ (v i).toNat)
        (W := fun v ↦ W fun i ↦ (v i).toNat)
        (s := fun v z ↦ t + 4 * slipSum L c₀ c₁ U r V y₀ (fun i ↦ (v i).toNat) (placeOf L c₀ z))
        (fun v hv ↦ ?_) (fun v z ↦ ?_) (fun v hv z hz z' i k hik hf ↦ ?_) Z
      · rw [← hLJ] at hv
        rw [hbase v hv]
        exact hW _
      · have h2 := slipSum_nonneg L c₀ c₁ U r V y₀ (fun i ↦ (v i).toNat) (placeOf L c₀ z)
        linarith
      · rw [← hLJ] at hv hz hf ⊢
        rw [hbase v hv]
        obtain ⟨h2, h3⟩ := grid_placeOf hR hz
        rw [← h2] at hf
        exact edgeSquare_le hR U r (fun i ↦ by
          have h4 := mem_offsets.mp hv i
          omega) ht h3 hik hf
    rw [← hLJ, ← hQ₁, ← hQ₂] at h1
    rw [sum_offsets L fun w ↦ ∑ z ∈ cells (L * (c₁ - c₀)) L,
      (t + 4 * slipSum L c₀ c₁ U r V y₀ w (placeOf L c₀ z)) ^ 2] at h1
    have h2 : ∑ w ∈ spots L, planeSum L c₀ c₁ (W w) Z = ∑ v ∈ offsets L, (L : ℝ) ^ Z.card *
        fieldSum (onPlanes L Z (region (L * (c₁ - c₀)) L)) (W fun i ↦ (v i).toNat) :=
      (sum_offsets L fun w ↦ planeSum L c₀ c₁ (W w) Z).symm
    rw [h2]
    refine h1.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hlayer (show 0 ≤ Q₁ * (L : ℝ) ^ 4 by positivity)
    have h4 := mul_le_mul_of_nonneg_left hcells hQ₂0
    linarith
  -- the slips and the spreads near the wall over the positions
  obtain ⟨T, hT⟩ : ∃ T : (Fin 4 → ℕ) → ℝ, ∀ w, T w = ∑ c ∈ Shell c₀ c₁ 4 0, ∑ ν,
      (slip L c₀ c₁ U r V y₀ w c ν ^ 2 + 2 * (lineSpread L U r V y₀ c ν +
        frameSlip L U r y₀ w c + frameSlip L U r y₀ w (Function.update c ν (c ν + 1)))) :=
    ⟨_, fun _ ↦ rfl⟩
  have hrim : ∑ w ∈ spots L, T w ≤ (L : ℝ) ^ 4 * (8 * K) := by
    simp only [hT]
    rw [Finset.sum_comm, hK, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun ν _ ↦ sum_rim_le hR U r V y₀ hc ν
  -- all positions together
  obtain ⟨R, hRdef⟩ : ∃ R, R = (1 + 16 * E * (Q₁ + 165888 * B * Q₂ + 2 * Q₂) + 8 * α₁ * B) *
      (S + Y) := ⟨_, rfl⟩
  have hsum : ∑ w ∈ spots L, ∑ c ∈ Win (c₀ - 6) (c₁ + 6),
      siteEnergy α₁ α₂ L (p w).1 (p w).2 V (pt y₀ c) ≤ ∑ _w ∈ spots L, R := by
    have h1 : ∑ w ∈ spots L, ∑ c ∈ Win (c₀ - 6) (c₁ + 6),
        siteEnergy α₁ α₂ L (p w).1 (p w).2 V (pt y₀ c) ≤
        ∑ w ∈ spots L, (S + E * ∑ Z, planeSum L c₀ c₁ (W w) Z + α₁ * T w) := by
      refine Finset.sum_le_sum fun w hw ↦ ?_
      rw [hS, hE, hT]
      exact pair_energy_le hR (hp w (mem_spots.mp hw)) (mem_spots.mp hw) ha₁.le ha₂.le
    refine h1.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      card_spots, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm,
      Nat.cast_pow]
    have h2 : ∑ Z : Finset (Fin 4), ∑ w ∈ spots L, planeSum L c₀ c₁ (W w) Z ≤
        16 * ((L : ℝ) ^ 4 * (Q₁ * S + Q₂ * (2 * Y + 165888 * K))) := by
      refine (Finset.sum_le_sum fun Z _ ↦ hplane Z).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have h3 := mul_le_mul_of_nonneg_left h2 hE0
    have h4 := mul_le_mul_of_nonneg_left hrim ha₁.le
    have h5 : S + E * (16 * (Q₁ * S + Q₂ * (2 * Y + 165888 * K))) + α₁ * (8 * K) ≤ R := by
      have h6 := mul_le_mul_of_nonneg_left hKS
        (show 0 ≤ E * (16 * (Q₂ * 165888)) + α₁ * 8 by positivity)
      have h8 : 0 ≤ Y + 16 * E * (Q₁ + 165888 * B * Q₂) * Y + 32 * E * Q₂ * S +
          8 * α₁ * B * Y := by positivity
      rw [hRdef]
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (L : ℝ) ^ 4 by positivity)
    linarith
  have hne : (spots L).Nonempty := ⟨fun _ ↦ 0, mem_spots.mpr fun _ ↦ hL⟩
  obtain ⟨w, hw, h1⟩ := Finset.exists_le_of_sum_le hne hsum
  refine ⟨w, W w, (p w).1, (p w).2, mem_spots.mp hw, hW w, hp w (mem_spots.mp hw), ?_⟩
  rw [← hS, ← hY, ← hRdef]
  exact h1

/-- **THE NEW PAIR IS PAID BY THE WALL AND ITS FIELD IS CLEAN.** There are constants `C` and `K` for
    all steps, windows, fields, frames and coarse fields: if the old field is `s`-clean in a box
    that holds the window with two blocks round its middle, then one new pair has a field that is
    `K (s + 1 / L ^ 2)`-clean there, and its energy in the window is paid by the wall and the
    coarse plaquettes. -/
theorem exists_clean_position_le {α₁ α₂ : ℝ} (ha₁ : 0 < α₁) (ha₂ : 0 < α₂) :
    ∃ C K : ℝ, 1 ≤ C ∧ 1 ≤ K ∧
    ∀ (J c₀ c₁ : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
      (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (t s : ℝ) (lo hi : ℕ), 0 < J →
      Room (2 ^ J) Nf Nc c₀ c₁ →
      (∀ d ∈ Win c₀ c₁, ∀ κ i, cell quatHom V (pt y₀ d) κ i ≤ t) → 0 ≤ t → 0 ≤ s →
      lo + 2 * 2 ^ J ≤ 2 ^ J * c₀ → 2 ^ J * c₁ + 3 * 2 ^ J + 2 ≤ hi → (∀ μ, hi < Nf μ) →
      CleanOn (offOne quatHom) s (placeBox (blockBase (2 ^ J) y₀) lo hi) U →
      ∃ w W U' r', NewPair (2 ^ J) c₀ c₁ U r V y₀ w W U' r' ∧
        CleanOn (offOne quatHom) (K * (s + 1 / ((2 ^ J : ℕ) : ℝ) ^ 2))
          (placeBox (blockBase (2 ^ J) y₀) lo hi) U' ∧
        ∑ c ∈ Win (c₀ - 6) (c₁ + 6), siteEnergy α₁ α₂ (2 ^ J) U' r' V (pt y₀ c) ≤
          C * (∑ c ∈ Shell c₀ c₁ 6 5, siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c) +
            t ^ 2 * ((c₁ - c₀ : ℕ) : ℝ) ^ 4) := by
  obtain ⟨C, Cm, hC1, hCm, h⟩ := exists_mesh_position_le ha₁ ha₂
  refine ⟨C, 1 + 180 * Cm, hC1, by linarith only [hCm], ?_⟩
  intro J c₀ c₁ Nf Nc _ _ U r V y₀ t s lo hi hJ hR ht ht0 hs hlo hhi hhi' hU
  obtain ⟨w, W, U', r', hw, hW, hP, hE⟩ := h J c₀ c₁ Nf Nc U r V y₀ t hJ hR ht ht0
  refine ⟨w, W, U', r', hP, ?_, hE⟩
  have h1 := newPair_clean hCm rfl hR hw hW hP hlo hhi hhi' hs hU
  intro x μ ν hμν m1 m2 m3 m4
  refine (h1 x μ ν hμν m1 m2 m3 m4).trans ?_
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 / ((2 ^ J : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    positivity
  have h2 : 2 * Cm / ((2 ^ J : ℕ) : ℝ) ^ 2 = 2 * Cm * q := by
    rw [hq, mul_one_div]
  rw [h2, ← hq]
  have h3 : 0 ≤ Cm * q := mul_nonneg hCm.le hq0
  linarith only [h3, hq0]

end Choice

end

end Aperanton.TheNewPairInAWindowOfABlockStepHasACleanFieldAndIsPaidAtItsWall4D
