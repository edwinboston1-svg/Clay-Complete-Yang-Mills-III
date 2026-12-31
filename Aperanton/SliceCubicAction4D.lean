/-
  Aperanton/SliceCubicAction4D.lean -- THE CUBIC GROUP OF SPACE ON THE TIME SLICES: the 48 signed
  permutations of the axes that fix the time axis act on the slice configurations of a cubic
  spatial torus, and the slices of a transformed configuration are the transformed slices.

  Built on lane G1's `WilsonLatticeGroup4D` (the action `actConf` of all the signed permutations
  on the configurations of compatible lattices) and lane B2's `SignedPermGroup4D`.

  What is proved, for every side `S` of the spatial torus, every time extent `L` and every group:
   1. `consCompat`: an element of `axis0Fix` maps the lattice `(L, S, S, S)` to itself.
   2. `actSite_consSite4D`: its action on a site keeps the time coordinate and acts on the
      spatial part by `site3`.
   3. `sliceAct`, `sliceAt_actConf`: **the slice at the time `t` of the transformed configuration
      is `sliceAct g` of the slice at the time `t`**; `sliceAct g` does not depend on `t` nor on
      `L`.
   4. `sliceAct_one`, `sliceAct_mul`: a left action of the group `axis0Fix`.
   5. `continuous_sliceAct`; `sliceAct_gauge3D`: it carries gauge transformations to gauge
      transformations.

  Nothing here is about a measure.  No proof holes, no added postulates, no kernel-bypass
  evaluators.
-/
import Aperanton.WilsonLatticeGroup4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology

namespace Aperanton.SliceCubicAction4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4

noncomputable section

/-! ## Part 1. The spatial data of an element that fixes the time axis -/

/-- The cubic spatial sides. -/
abbrev cube3 (S : ℕ) : Fin 3 → ℕ := fun _ ↦ S

lemma perm_zero (g : axis0Fix) : g.1.perm 0 = 0 := ((mem_axis0Fix g.1).mp g.2).1

lemma neg_zero (g : axis0Fix) : g.1.neg 0 = false := ((mem_axis0Fix g.1).mp g.2).2

lemma perm_succ_ne_zero (g : axis0Fix) (a : Fin 3) : g.1.perm (Fin.succ a) ≠ 0 := fun e ↦
  Fin.succ_ne_zero a (g.1.perm.injective (e.trans (perm_zero g).symm))

/-- The permutation of the three spatial axes. -/
def spPerm (g : axis0Fix) (a : Fin 3) : Fin 3 :=
  (g.1.perm (Fin.succ a)).pred (perm_succ_ne_zero g a)

lemma succ_spPerm (g : axis0Fix) (a : Fin 3) : Fin.succ (spPerm g a) = g.1.perm (Fin.succ a) :=
  Fin.succ_pred _ _

lemma spPerm_inv_spPerm (g : axis0Fix) (a : Fin 3) : spPerm g⁻¹ (spPerm g a) = a := by
  apply Fin.succ_injective
  rw [succ_spPerm, succ_spPerm]
  show g.1.perm⁻¹ (g.1.perm (Fin.succ a)) = Fin.succ a
  simp

lemma spPerm_spPerm_inv (g : axis0Fix) (a : Fin 3) : spPerm g (spPerm g⁻¹ a) = a := by
  have h := spPerm_inv_spPerm g⁻¹ a
  rwa [inv_inv] at h

lemma neg_inv_succ (g : axis0Fix) (a : Fin 3) :
    (g⁻¹).1.neg (Fin.succ (spPerm g a)) = g.1.neg (Fin.succ a) := by
  rw [succ_spPerm]
  show g.1.neg (g.1.perm⁻¹ (g.1.perm (Fin.succ a))) = g.1.neg (Fin.succ a)
  simp

/-- An element of `axis0Fix` maps the lattice `(L, S, S, S)` to itself. -/
lemma consCompat (k : axis0Fix) (L S : ℕ) :
    ∀ μ, cons4 L (cube3 S) (k.1.perm μ) = cons4 L (cube3 S) μ := by
  intro μ
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨a, rfl⟩
  · rw [perm_zero k]
  · rw [← succ_spPerm k a]
    rfl

/-- A cast of a coordinate read at an index that equals another index. -/
lemma zmodCast_at {N : Fin 4 → ℕ} (x : Site4D N) {μ' μ : Fin 4} (e : μ' = μ) {n : ℕ}
    (h : N μ' = n) (h' : N μ = n) : zmodCast h (x μ') = zmodCast h' (x μ) := by
  subst e
  rfl

/-- The action on the spatial part of a site. -/
def site3 {S : ℕ} (k : axis0Fix) (y : Site3D (cube3 S)) : Site3D (cube3 S) :=
  fun a ↦ if k.1.neg (Fin.succ a) then -y (spPerm k a) else y (spPerm k a)

/-- **The action on a site keeps the time coordinate and acts on the spatial part.** -/
theorem actSite_consSite4D (k : axis0Fix) (L S : ℕ) (t : ZMod L) (y : Site3D (cube3 S)) :
    actSite k.1 (consCompat k L S) (consSite4D t y) = consSite4D t (site3 k y) := by
  funext μ
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨a, rfl⟩
  · rw [actSite_apply, neg_zero k]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have key : zmodCast (consCompat k L S 0) (consSite4D t y (k.1.perm 0)) = t :=
      zmodCast_at (consSite4D t y) (perm_zero k) _ rfl
    rw [key]
    rfl
  · rw [actSite_apply]
    have key : zmodCast (consCompat k L S (Fin.succ a)) (consSite4D t y (k.1.perm (Fin.succ a))) =
        y (spPerm k a) :=
      zmodCast_at (consSite4D t y) (succ_spPerm k a).symm _ rfl
    rw [key]
    rfl

lemma backSite_consSite4D {L : ℕ} {Ms : Fin 3 → ℕ} (t : ZMod L) (y : Site3D Ms) (b : Fin 3) :
    backSite (consSite4D t y) (Fin.succ b) = consSite4D t (Function.update y b (y b - 1)) := by
  funext μ
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨a, rfl⟩
  · unfold backSite
    rw [Function.update_of_ne (Fin.succ_ne_zero b).symm]
    rfl
  · unfold backSite
    by_cases hab : a = b
    · subst hab
      rw [Function.update_self]
      show consSite4D t y (Fin.succ a) - 1 = Function.update y a (y a - 1) a
      rw [Function.update_self]
      rfl
    · have hne : Fin.succ a ≠ Fin.succ b := fun e ↦ hab (Fin.succ_injective _ e)
      rw [Function.update_of_ne hne]
      show consSite4D t y (Fin.succ a) = Function.update y b (y b - 1) a
      rw [Function.update_of_ne hab]
      rfl

/-- The pull-back of a spatial link of the slice at the time `t` is a spatial link of the same
slice. -/
theorem pullLink_slice (g : axis0Fix) (L S : ℕ) (t : ZMod L) (y : Site3D (cube3 S)) (j : Fin 3) :
    pullLink g.1 (consCompat g L S) (consSite4D t y, Fin.succ j) =
      (consSite4D t (if g.1.neg (Fin.succ j) then
          Function.update (site3 g⁻¹ y) (spPerm g j) (site3 g⁻¹ y (spPerm g j) - 1)
        else site3 g⁻¹ y), Fin.succ (spPerm g j)) := by
  have hx : actSite g.1⁻¹ (invCompat (consCompat g L S)) (consSite4D t y) =
      consSite4D t (site3 g⁻¹ y) := actSite_consSite4D g⁻¹ L S t y
  unfold pullLink
  dsimp only
  rw [hx, ← succ_spPerm g j]
  by_cases hneg : g.1.neg (Fin.succ j) = true
  · rw [ite_eq_left hneg, ite_eq_left hneg, backSite_consSite4D]
  · rw [ite_eq_right hneg, ite_eq_right hneg]

/-! ## Part 2. The action on the slices -/

/-- **THE ACTION OF AN ELEMENT OF `axis0Fix` ON THE CONFIGURATIONS OF A SLICE.** -/
def sliceAct {S : ℕ} {G : Type*} [Group G] (g : axis0Fix) (V : Link3D (cube3 S) → G) :
    Link3D (cube3 S) → G :=
  fun e ↦ if g.1.neg (Fin.succ e.2) then
      (V (Function.update (site3 g⁻¹ e.1) (spPerm g e.2) (site3 g⁻¹ e.1 (spPerm g e.2) - 1),
        spPerm g e.2))⁻¹
    else V (site3 g⁻¹ e.1, spPerm g e.2)

/-- **THE SLICES OF THE TRANSFORMED CONFIGURATION ARE THE TRANSFORMED SLICES.** -/
theorem sliceAt_actConf (g : axis0Fix) (L S : ℕ) {G : Type*} [Group G] (t : ZMod L)
    (U : Link4D (cons4 L (cube3 S)) → G) :
    sliceAt t (actConf g.1 (consCompat g L S) U) = sliceAct g (sliceAt t U) := by
  funext e
  obtain ⟨y, j⟩ := e
  show actConf g.1 (consCompat g L S) U (consSite4D t y, Fin.succ j) =
    sliceAct g (sliceAt t U) (y, j)
  unfold actConf sliceAct
  dsimp only
  rw [pullLink_slice]
  by_cases hneg : g.1.neg (Fin.succ j) = true
  · rw [ite_eq_left hneg, ite_eq_left hneg, ite_eq_left hneg]
    rfl
  · rw [ite_eq_right hneg, ite_eq_right hneg, ite_eq_right hneg]
    rfl

/-- The configuration that is the slice `V` at every time, with the unit on the time links. -/
def cyl {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [One G] (V : Link3D Ms → G) :
    Link4D (cons4 L Ms) → G :=
  fun e ↦ Fin.cases (motive := fun _ ↦ G) 1 (fun j ↦ V (Fin.tail e.1, j)) e.2

lemma sliceAt_cyl {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [One G] (t : ZMod L)
    (V : Link3D Ms → G) : sliceAt t (cyl (L := L) V) = V := by
  funext e
  obtain ⟨y, j⟩ := e
  show Fin.cases (motive := fun _ ↦ G) 1 (fun j ↦ V (Fin.tail (consSite4D t y), j)) (Fin.succ j) =
    V (y, j)
  rw [Fin.cases_succ, tail_consSite4D]

theorem sliceAct_one {S : ℕ} {G : Type*} [Group G] (V : Link3D (cube3 S) → G) :
    sliceAct (1 : axis0Fix) V = V := by
  have h := sliceAt_actConf (1 : axis0Fix) 1 S (0 : ZMod 1) (cyl (L := 1) V)
  rw [sliceAt_cyl] at h
  rw [← h]
  have e : actConf (1 : axis0Fix).1 (consCompat 1 1 S) (cyl (L := 1) V) = cyl (L := 1) V :=
    actConf_one (consCompat 1 1 S) _
  rw [e, sliceAt_cyl]

/-- **A LEFT ACTION OF THE GROUP.** -/
theorem sliceAct_mul {S : ℕ} {G : Type*} [Group G] (g k : axis0Fix) (V : Link3D (cube3 S) → G) :
    sliceAct (g * k) V = sliceAct g (sliceAct k V) := by
  have h := sliceAt_actConf (g * k) 1 S (0 : ZMod 1) (cyl (L := 1) V)
  rw [sliceAt_cyl] at h
  rw [← h]
  have e : actConf (g * k).1 (consCompat (g * k) 1 S) (cyl (L := 1) V) =
      actConf g.1 (consCompat g 1 S) (actConf k.1 (consCompat k 1 S) (cyl (L := 1) V)) :=
    actConf_mul g.1 k.1 (consCompat k 1 S) (consCompat g 1 S) _
  rw [e, sliceAt_actConf, sliceAt_actConf, sliceAt_cyl]

theorem sliceAct_inv_cancel {S : ℕ} {G : Type*} [Group G] (g : axis0Fix)
    (V : Link3D (cube3 S) → G) : sliceAct g (sliceAct g⁻¹ V) = V := by
  rw [← sliceAct_mul, mul_inv_cancel, sliceAct_one]

theorem continuous_sliceAct {S : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g : axis0Fix) :
    Continuous (sliceAct g : (Link3D (cube3 S) → G) → (Link3D (cube3 S) → G)) := by
  refine continuous_pi fun e ↦ ?_
  by_cases hneg : g.1.neg (Fin.succ e.2) = true
  · have hfn : (fun V : Link3D (cube3 S) → G ↦ sliceAct g V e) = fun V ↦
        (V (Function.update (site3 g⁻¹ e.1) (spPerm g e.2) (site3 g⁻¹ e.1 (spPerm g e.2) - 1),
          spPerm g e.2))⁻¹ := by
      funext V
      unfold sliceAct
      rw [ite_eq_left hneg]
    rw [hfn]
    exact (continuous_apply _).inv
  · have hfn : (fun V : Link3D (cube3 S) → G ↦ sliceAct g V e) = fun V ↦
        V (site3 g⁻¹ e.1, spPerm g e.2) := by
      funext V
      unfold sliceAct
      rw [ite_eq_right hneg]
    rw [hfn]
    exact continuous_apply _

/-! ## Part 3. Gauge transformations -/

/-- The spatial site action carries the forward step along `j` to the forward or the backward
step along the image axis, according to the sign. -/
lemma site3_inv_shift {S : ℕ} (g : axis0Fix) (y : Site3D (cube3 S)) (j : Fin 3) :
    site3 g⁻¹ (shiftSite3D y j) =
      if g.1.neg (Fin.succ j) then
        Function.update (site3 g⁻¹ y) (spPerm g j) (site3 g⁻¹ y (spPerm g j) - 1)
      else shiftSite3D (site3 g⁻¹ y) (spPerm g j) := by
  funext a
  by_cases hab : a = spPerm g j
  · subst hab
    have hn := neg_inv_succ g j
    have hp := spPerm_inv_spPerm g j
    by_cases hneg : g.1.neg (Fin.succ j) = true
    · rw [ite_eq_left hneg, Function.update_self]
      unfold site3
      rw [hn, ite_eq_left hneg, ite_eq_left hneg, hp]
      unfold shiftSite3D
      rw [Function.update_self]
      ring
    · rw [ite_eq_right hneg]
      unfold shiftSite3D
      rw [Function.update_self]
      unfold site3
      rw [hn, ite_eq_right hneg, ite_eq_right hneg, hp, Function.update_self]
  · have hne : spPerm g⁻¹ a ≠ j := by
      intro e
      apply hab
      rw [← e, spPerm_spPerm_inv]
    have hval : site3 g⁻¹ (shiftSite3D y j) a = site3 g⁻¹ y a := by
      unfold site3 shiftSite3D
      rw [Function.update_of_ne hne]
    rw [hval]
    by_cases hneg : g.1.neg (Fin.succ j) = true
    · rw [ite_eq_left hneg, Function.update_of_ne hab]
    · rw [ite_eq_right hneg]
      unfold shiftSite3D
      rw [Function.update_of_ne hab]

/-- **THE ACTION CARRIES GAUGE TRANSFORMATIONS TO GAUGE TRANSFORMATIONS.** -/
theorem sliceAct_gauge3D {S : ℕ} {G : Type*} [Group G] (g : axis0Fix)
    (γ : Site3D (cube3 S) → G) (V : Link3D (cube3 S) → G) :
    sliceAct g (gauge3D γ V) = gauge3D (fun y ↦ γ (site3 g⁻¹ y)) (sliceAct g V) := by
  funext e
  obtain ⟨y, j⟩ := e
  have hsh := site3_inv_shift g y j
  unfold sliceAct gauge3D
  dsimp only
  by_cases hneg : g.1.neg (Fin.succ j) = true
  · rw [ite_eq_left hneg] at hsh
    rw [ite_eq_left hneg, ite_eq_left hneg, hsh]
    have hback : shiftSite3D (Function.update (site3 g⁻¹ y) (spPerm g j)
        (site3 g⁻¹ y (spPerm g j) - 1)) (spPerm g j) = site3 g⁻¹ y := by
      funext a
      unfold shiftSite3D
      by_cases hab : a = spPerm g j
      · subst hab
        rw [Function.update_self, Function.update_self]
        ring
      · rw [Function.update_of_ne hab, Function.update_of_ne hab]
    rw [hback]
    group
  · rw [ite_eq_right hneg] at hsh
    rw [ite_eq_right hneg, ite_eq_right hneg, hsh]

end

end Aperanton.SliceCubicAction4D

#print axioms Aperanton.SliceCubicAction4D.actSite_consSite4D
#print axioms Aperanton.SliceCubicAction4D.sliceAt_actConf
#print axioms Aperanton.SliceCubicAction4D.sliceAct_mul
#print axioms Aperanton.SliceCubicAction4D.continuous_sliceAct
#print axioms Aperanton.SliceCubicAction4D.sliceAct_gauge3D
