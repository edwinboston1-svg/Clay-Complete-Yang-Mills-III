/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PropagationOfLocalReflectionsInWilsonAnnuli4D
import Aperanton.WilsonTimeSymmetries4D

/-!
# Paired Wilson projections on a rectangular torus

The two inputs of a branch have the same sequence of signs and the same
original field. An odd branch contains the original product. The adjoint
recursion folds both branches into one field before any cut is conditioned.
All pairings use the normalized Wilson measure. No decay is assumed.
-/

namespace Aperanton.WilsonRectanglePairedCollarIncrements4D

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.RegionConditionalExpectation4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (cont)
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.WilsonTimeSymmetries4D (ymExpect4D_const_mul ymExpect4D_add)

set_option autoImplicit false
noncomputable section

abbrev Obs (N : Fin 4 → ℕ) := C((Link4D N → SU2Group), ℝ)

variable {N : Fin 4 → ℕ}

def radius (e : Link4D N) : ℕ :=
  Finset.univ.sup (fun μ : Fin 4 ↦ torusCoordDist (N μ) 0 (e.1 μ))

/-- True on the links redrawn. Collar zero retains radii two and three. -/
def free (i : ℕ) (e : Link4D N) : Prop :=
  ¬∃ k : ℕ, k % 2 = i % 2 ∧ 1 + 2*k < radius e ∧ radius e ≤ 1 + 2*k + 2

theorem cube_free (M : ℕ) [NeZero M] (i : ℕ) :
    free (N := cube4 M) i =
      Aperanton.PropagationOfLocalReflectionsInWilsonAnnuli4D.mask M 1 i := rfl

theorem covered (i : ℕ) (e : Link4D N) : free i e ∨ free (i+1) e := by
  unfold free
  by_cases h : ∃ k : ℕ, k % 2 = i % 2 ∧ 1 + 2*k < radius e ∧ radius e ≤ 1 + 2*k + 2
  · obtain ⟨k, hk, ha, hb⟩ := h
    right
    rintro ⟨j, hj, hc, hd⟩
    omega
  · exact Or.inl h

def exterior (D : Link4D N → Prop) (X : Obs N) : Prop :=
  ∀ U V, (∀ e, ¬D e → U e = V e) → X U = X V

variable [∀ μ, NeZero (N μ)]

def cell (t : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Obs N :=
  ⟨fun U ↦ plaqCubeCellField chi 0 U -
    ymExpect4D SU2Group chi t N (plaqCubeCellField chi 0),
    (continuous_plaqCubeCellField cont (0 : Site4D N)).sub continuous_const⟩

def bracket (t : ℝ) (X Y : Obs N) : ℝ :=
  ymExpect4D SU2Group chi t N (fun U ↦ X U * Y U)

open Classical in
def redraw (t : ℝ) (D : Link4D N → Prop) (X : Obs N) : Obs N :=
  ⟨regionCondExpect SU2Group chi t D X,
   (continuous_regionCondExpect SU2Group cont t D X.continuous).2⟩

variable (t : ℝ) (D : Link4D N → Prop) (X Y Z : Obs N)

theorem symmetry : bracket t X Y = bracket t Y X := by
  unfold bracket
  simp only [mul_comm]

theorem positive : 0 ≤ bracket t X X := by
  simpa only [bracket, sq] using ymExpect4D_sq_nonneg SU2Group cont t N X

theorem sub_left : bracket t (X - Y) Z = bracket t X Z - bracket t Y Z := by
  simp only [bracket, ContinuousMap.sub_apply, sub_mul]
  exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub SU2Group cont t N
    (X.continuous.mul Z.continuous) (Y.continuous.mul Z.continuous)

theorem sub_right : bracket t X (Y - Z) = bracket t X Y - bracket t X Z := by
  rw [symmetry, sub_left, symmetry t Y X, symmetry t Z X]

theorem add_right : bracket t X (Y + Z) = bracket t X Y + bracket t X Z := by
  simp only [bracket, ContinuousMap.add_apply, mul_add]
  exact ymExpect4D_add SU2Group cont t N
    (X.continuous.mul Y.continuous) (X.continuous.mul Z.continuous)

theorem scale_right (c : ℝ) : bracket t X (c • Y) = c * bracket t X Y := by
  have hm (U : Link4D N → SU2Group) : X U * (c * Y U) = c * (X U * Y U) :=
    mul_left_comm _ _ _
  simp only [bracket, ContinuousMap.smul_apply, smul_eq_mul, hm]
  exact ymExpect4D_const_mul SU2Group chi t N c (fun U ↦ X U * Y U)

open Classical in
theorem exterior_redraw : exterior D (redraw t D X) :=
  fun _ _ h ↦ regionCondExpect_congr_exterior SU2Group chi t D X h

theorem keep (h : exterior D X) : bracket t X (redraw t D Y) = bracket t X Y := by
  classical
  exact (ymExpect4D_mul_regionCondExpect_eq SU2Group cont t D
    X.continuous Y.continuous h).symm

theorem move : bracket t (redraw t D X) Y = bracket t X (redraw t D Y) := by
  calc
    _ = bracket t (redraw t D X) (redraw t D Y) :=
      (keep t D _ Y (exterior_redraw t D X)).symm
    _ = _ := by
      rw [symmetry, keep t D _ X (exterior_redraw t D Y), symmetry]

theorem move_loss : bracket t (X - redraw t D X) Y =
    bracket t X (Y - redraw t D Y) := by rw [sub_left, sub_right, move]

/-- The contact survives even when the two redraw means vanish. -/
theorem contact : bracket t (X - redraw t D X) (Y - redraw t D Y) =
    bracket t X Y - bracket t (redraw t D X) (redraw t D Y) := by
  have h := keep t D _ Y (exterior_redraw t D X)
  rw [sub_left, sub_right, sub_right, ← move t D X Y]
  linarith

theorem loss_le : bracket t (X - redraw t D X) (X - redraw t D X) ≤ bracket t X X := by
  rw [contact]
  exact sub_le_self _ (positive t _)

/-- A one-link contact orthogonal to all observables off this link
can only pair with the lost part of a covered collar. -/
theorem link_contact (e : Link4D N) (i : ℕ)
    (hz : ∀ W : Obs N, exterior (fun a ↦ a = e) W → bracket t W Z = 0) :
    ∃ j ∈ ({i, i + 1} : Finset ℕ), free j e ∧
      bracket t X Z = bracket t (X - redraw t (free j) X) Z := by
  obtain ⟨j, hj, he⟩ : ∃ j ∈ ({i, i + 1} : Finset ℕ), free j e := by
    rcases covered i e with h | h
    · exact ⟨i, by simp, h⟩
    · exact ⟨i + 1, by simp, h⟩
  refine ⟨j, hj, he, ?_⟩
  have hw : exterior (fun a ↦ a = e) (redraw t (free j) X) := by
    intro U V h
    apply exterior_redraw t (free j) X U V
    intro a ha
    apply h a
    intro ha'
    exact ha (ha'.symm ▸ he)
  rw [sub_left, hz _ hw, sub_zero]

/-- Future pairings, starting after the previous sign. A change updates the
count on both inputs together. The next conditional is indexed by i. -/
def branches (t : ℝ) (w : ℕ → ℝ) :
    ℕ → ℕ → Bool → ℕ → Obs N → Obs N → ℝ
  | 0, _, _, v, X, Y => w v * bracket t X Y
  | k+1, i, a, v, X, Y =>
    let R := redraw (N := N) t (free i)
    branches t w k (i+1) true (if a then v else v+1) (R X) (R Y) +
    branches t w k (i+1) false (if a then v+1 else v) (X - R X) (Y - R Y)

/-- Adjoint recursion. At the last split use the same redraw going back. -/
def back (t : ℝ) (w : ℕ → ℝ) : ℕ → ℕ → Bool → ℕ → Obs N → Obs N
  | 0, _, _, v, Y => w v • Y
  | k+1, i, a, v, Y =>
    let R := redraw (N := N) t (free i)
    let T := back t w k (i+1) false (if a then v+1 else v) (Y - R Y)
    R (back t w k (i+1) true (if a then v else v+1) (R Y)) + (T - R T)

variable (w : ℕ → ℝ) (k i : ℕ) (a : Bool) (v : ℕ)

theorem backward : branches t w k i a v X Y = bracket t X (back t w k i a v Y) := by
  induction k generalizing i a v X Y with
  | zero => rw [branches, back, scale_right]
  | succ k ih =>
    simp only [branches, back, ih, move_loss, move, add_right]

theorem conserved : branches t (fun _ ↦ 1) k i a v X Y = bracket t X Y := by
  induction k generalizing i a v X Y with
  | zero => rw [branches, one_mul]
  | succ k ih =>
    simp only [branches, ih, contact]
    ring

theorem monotone_count (w' : ℕ → ℝ) (h : ∀ m, w m ≤ w' m) :
    branches t w k i a v X X ≤ branches t w' k i a v X X := by
  induction k generalizing i a v X with
  | zero =>
    rw [branches, branches]
    exact mul_le_mul_of_nonneg_right (h _) (positive t X)
  | succ k ih =>
    simp only [branches]
    exact add_le_add (ih _ _ _ _) (ih _ _ _ _)

theorem signed_count (w' : ℕ → ℝ) :
    branches t (fun m ↦ w m - w' m) k i a v X Y =
      branches t w k i a v X Y - branches t w' k i a v X Y := by
  induction k generalizing i a v X Y with
  | zero => simp only [branches, sub_mul]
  | succ k ih =>
    simp only [branches, ih]
    ring

def folded (t : ℝ) (w : ℕ → ℝ) (n : ℕ) (Y : Obs N) : Obs N :=
  redraw t (free 0) (back t w n 1 true 0 (redraw t (free 0) Y))

theorem paired : bracket t X (folded t w k Y) =
    branches t w k 1 true 0 (redraw t (free 0) X) (redraw t (free 0) Y) := by
  rw [folded, ← move, backward]

theorem diagonal_cap (h : ∀ m, w m ≤ 1) :
    bracket t X (folded t w k X) ≤ bracket t X X := by
  rw [paired]
  apply le_trans (monotone_count t _ w k 1 true 0 (fun _ ↦ 1) h)
  rw [conserved]
  have hp := positive t (X - redraw t (free 0) X)
  rw [contact] at hp
  exact sub_nonneg.mp hp

end
end Aperanton.WilsonRectanglePairedCollarIncrements4D
