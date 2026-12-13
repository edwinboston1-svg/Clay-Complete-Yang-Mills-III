/-
  Aperanton/CubeFieldHalfSupport4D.lean

  A HALF AT ANY DEPTH: THE CUBE FIELD OF A CELL OF TIME `0 ≤ k < q` READS NO LINK OF THE
  NEGATIVE HALF AT DEPTH `q`

  The Clay spec page, section 107, rows HS1 and HS2 (staked alone, 2da8a2c36b, 2026-11-19
  07:34 EST, before any line of this file).  For the record's 5.1 (ii) and nothing else.

  WHAT IT PROVES.  On a box `N` and for a depth `q < N 0`:

    HS1  `not_isNegHalfLink_of_time_lt`: a link whose base site has the time `k`, `0 ≤ k ≤ q`,
         and which has a time side only if `k < q`, is not in `isNegHalfLink q`;
    HS2  `plaqCubeCellField_notNegHalf`: the cube field of a cell of time `0 ≤ k < q` takes the
         same value on two configurations that agree outside `isNegHalfLink q`.

  WHY A SEPARATE MODULE.  Seat `iii-44`'s `SiteReflectionSchwarz4D` holds these two statements
  at the depth of the site reflection (`N 0 = 2 n`, the predicate at the same `n`: its RS4 and
  RS5).  Their proofs use `N 0 = 2 n` in one place only, to read the value of a cast, and that
  place needs `q < N 0` and nothing else.  Under that hypothesis both boxes are instances: the
  site reflection (`q = n`, `N 0 = 2 n`) and the reflection through a layer (`q = m`,
  `N 0 = 2 (m + 1)`, the half of `LayerReflectionConfig4D`).  This module imports the cube
  field's module and nothing of that seat, so that its module can import this one and hold one
  proof.  The proof below is that seat's proof of RS4 and RS5 with the one hypothesis changed.

  WHAT IT REFUSES.  At a cell of time `q` the statement is false (the cube reads the links with
  a time side based at the time `q`), and the hypothesis `k < q` cannot be weakened.  It proves
  nothing about a measure.  It shortens no statement of the record's 5.1.
-/
import Aperanton.ContinuumO4Restoration4D
import Aperanton.ContinuumRungBridge4D

set_option linter.style.header false
set_option linter.style.setOption false

namespace Aperanton.CubeFieldHalfSupport4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D

/-- **HS1.** A link whose base site has the time `k`, `0 ≤ k ≤ q`, and which has a time side
only if `k < q`, is not in the negative half at depth `q`, on every box with `q < N 0`. -/
lemma not_isNegHalfLink_of_time_lt {N : Fin 4 → ℕ} {q : ℕ} (hq : q < N 0) {e : Link4D N}
    {k : ℤ} (hk0 : 0 ≤ k) (hkq : k ≤ q) (hk : e.1 0 = ((k : ℤ) : ZMod (N 0)))
    (htl : e.2 = 0 → k < q) : ¬ isNegHalfLink q e := by
  have : NeZero (N 0) := ⟨by omega⟩
  have hq' : (q : ℤ) < (N 0 : ℤ) := by exact_mod_cast hq
  have hval : ((e.1 0).val : ℤ) = k := by
    rw [hk, ZMod.val_intCast]
    apply Int.emod_eq_of_lt
    · exact hk0
    · linarith
  unfold isNegHalfLink
  split_ifs with h0
  · intro hcon
    have h : (q : ℤ) ≤ ((e.1 0).val : ℤ) := by exact_mod_cast hcon
    have h' : k < q := htl h0
    linarith
  · intro hcon
    have h : (q : ℤ) < ((e.1 0).val : ℤ) := by exact_mod_cast hcon
    linarith

/-- The time of a corner of the cube over a site of time `k`. -/
private lemma cubeShiftSite_time {N : Fin 4 → ℕ} {x : Site4D N} {k : ℤ}
    (hx : x 0 = ((k : ℤ) : ZMod (N 0))) (ε : Fin 4 → Bool) :
    cubeShiftSite x ε 0 = ((k + (if ε 0 then 1 else 0) : ℤ) : ZMod (N 0)) := by
  rw [cubeShiftSite_apply, hx]
  by_cases h : ε 0 = true
  · simp [h]
  · simp [h]

/-- **HS2. THE CUBE FIELD AT A CELL OF TIME `0 ≤ k < q` DOES NOT READ THE NEGATIVE HALF AT
DEPTH `q`.**  The cube over the site `x` reads the links of space of the slices `k` and `k + 1`
and the links with a time side based at the slice `k`, and no other. -/
theorem plaqCubeCellField_notNegHalf {G : Type*} [Group G] (s : G → ℝ) {N : Fin 4 → ℕ}
    {q : ℕ} (hq : q < N 0) {x : Site4D N} {k : ℤ} (hk0 : 0 ≤ k) (hkq : k < q)
    (hx : x 0 = ((k : ℤ) : ZMod (N 0))) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, ¬ isNegHalfLink q e → U e = V e) :
    plaqCubeCellField s x U = plaqCubeCellField s x V := by
  have hkq' : k + 1 ≤ (q : ℤ) := by omega
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  congr 1
  rcases f with ⟨⟨ε, ⟨⟨a, b⟩, hab⟩⟩, ha, hb⟩
  have ha' : ε a = false := ha
  have hab' : a < b := hab
  have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hab')
  have hy := cubeShiftSite_time hx ε
  have hj0 : (0 : ℤ) ≤ (if ε 0 then 1 else 0) := by split_ifs <;> norm_num
  have hj1 : (if ε 0 then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> norm_num
  simp only [plaquetteHolonomy4D]
  by_cases ha0 : a = 0
  · subst ha0
    have hy0 : cubeShiftSite x ε 0 = ((k : ℤ) : ZMod (N 0)) := by
      rw [cubeShiftSite_apply, hx]
      simp [ha']
    have ht2 : shiftSite4D (cubeShiftSite x ε) 0 0 = ((k + 1 : ℤ) : ZMod (N 0)) := by
      unfold shiftSite4D
      rw [Function.update_self, hy0, Int.cast_add, Int.cast_one]
    have ht3 : shiftSite4D (cubeShiftSite x ε) b 0 = ((k : ℤ) : ZMod (N 0)) := by
      unfold shiftSite4D
      rw [Function.update_of_ne (Ne.symm hb0), hy0]
    have h1 : ¬ isNegHalfLink q ((cubeShiftSite x ε, (0 : Fin 4)) : Link4D N) :=
      not_isNegHalfLink_of_time_lt hq (k := k) hk0 hkq.le hy0 (fun _ ↦ hkq)
    have h2 : ¬ isNegHalfLink q ((shiftSite4D (cubeShiftSite x ε) 0, b) : Link4D N) :=
      not_isNegHalfLink_of_time_lt hq (k := k + 1) (by linarith) hkq' ht2
        (fun h ↦ absurd h hb0)
    have h3 : ¬ isNegHalfLink q ((shiftSite4D (cubeShiftSite x ε) b, (0 : Fin 4)) : Link4D N) :=
      not_isNegHalfLink_of_time_lt hq (k := k) hk0 hkq.le ht3 (fun _ ↦ hkq)
    have h4 : ¬ isNegHalfLink q ((cubeShiftSite x ε, b) : Link4D N) :=
      not_isNegHalfLink_of_time_lt hq (k := k) hk0 hkq.le hy0 (fun h ↦ absurd h hb0)
    rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]
  · have ht2 : shiftSite4D (cubeShiftSite x ε) a 0 =
        ((k + (if ε 0 then 1 else 0) : ℤ) : ZMod (N 0)) := by
      unfold shiftSite4D
      rw [Function.update_of_ne (Ne.symm ha0), hy]
    have ht3 : shiftSite4D (cubeShiftSite x ε) b 0 =
        ((k + (if ε 0 then 1 else 0) : ℤ) : ZMod (N 0)) := by
      unfold shiftSite4D
      rw [Function.update_of_ne (Ne.symm hb0), hy]
    have h1 : ¬ isNegHalfLink q ((cubeShiftSite x ε, a) : Link4D N) :=
      not_isNegHalfLink_of_time_lt hq (k := k + (if ε 0 then 1 else 0)) (by linarith)
        (by linarith) hy (fun h ↦ absurd h ha0)
    have h2 : ¬ isNegHalfLink q ((shiftSite4D (cubeShiftSite x ε) a, b) : Link4D N) :=
      not_isNegHalfLink_of_time_lt hq (k := k + (if ε 0 then 1 else 0)) (by linarith)
        (by linarith) ht2 (fun h ↦ absurd h hb0)
    have h3 : ¬ isNegHalfLink q ((shiftSite4D (cubeShiftSite x ε) b, a) : Link4D N) :=
      not_isNegHalfLink_of_time_lt hq (k := k + (if ε 0 then 1 else 0)) (by linarith)
        (by linarith) ht3 (fun h ↦ absurd h ha0)
    have h4 : ¬ isNegHalfLink q ((cubeShiftSite x ε, b) : Link4D N) :=
      not_isNegHalfLink_of_time_lt hq (k := k + (if ε 0 then 1 else 0)) (by linarith)
        (by linarith) hy (fun h ↦ absurd h hb0)
    rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]

end Aperanton.CubeFieldHalfSupport4D

#print axioms Aperanton.CubeFieldHalfSupport4D.not_isNegHalfLink_of_time_lt
#print axioms Aperanton.CubeFieldHalfSupport4D.plaqCubeCellField_notNegHalf
