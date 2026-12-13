/-
# CubicColdBoxCriterion4D: the kernel's defect is at most a quantity of cubes alone

Staked before its code on the slope page, section 146 (commit `37a9aa1c12`, 2026-11-22).

The kernel's defect `swapDefect4D` at the side `N` compares the half box `(N, 2N, 2N, 2N)` with the
full box `(2N)⁴`.  A statement made on cubes alone cannot be set against it as it stands.  This module
gives the comparison in one direction.

For a box with sides `2 ^ (b μ) * N` write `g b = log Z` at ONE coupling, and for the doubling of the
axis `i` write `Dⁱ(b) = 2 g(b) − g(b + eᵢ)` (`SwapDefectSpine.boxDefect`).  Doubling the cube one axis
at a time gives, for ANY function `g` on boxes,

    16 g(0,0,0,0) − g(1,1,1,1) = 8 D⁰(0,0,0,0) + 4 D¹(1,0,0,0) + 2 D²(1,1,0,0) + D³(1,1,1,0).

For the Wilson partition function each `Dⁱ(b)` is the axis-0 defect of a permuted box and is
non-negative at a coupling `β ≥ 0` (`exactAxis0Defect_bounds`, the positivity of the transfer matrix
along that axis), and `D³(1,1,1,0)` is the kernel's defect at the side `N`.  Hence

    swapDefect4D ≤ cubicDefect = 16 log Z(N⁴) − log Z((2N)⁴).

## Rows (slope page 146.3)

* `CC1` `cubic_eq_sum_boxDefect`, `boxDefect_le_cubic`: the identity and the bound for any `g`.
* `CC2` `sideOf`, `logZBox`, `logZBox_symBox`, `boxDefect_logZBox_eq_exactAxis0Defect`,
  `boxDefect_logZBox_nonneg`: the kernel's box function as public declarations (they are locals of the
  proof of `LatticeGaugeModel4D.interfaceICrit_swapDefect4D_char`), its symmetry, its box defects.
* `CC3` `swapDefect4D_eq_boxDefect_logZBox`: the kernel's defect is the box defect `D³(1,1,1,0)`.
* `CC4` `cubicDefect`, `cubicDefect_eq_logZBox`, `swapDefect4D_le_cubicDefect`: THE BOUND.
* `CC5` `cubicDefect_nonneg`, `cubicDefect_eq_sum`.
* `CC6` `swapDefect4D_le_of_cubicDefect_le`, `unboundedCold_of_cubicDefect`.

## What this file does not prove

No cold box at any coupling.  No bound of `cubicDefect` from above.  No converse: nothing here bounds
`cubicDefect` by `swapDefect4D`.  Every statement holds for every compact group and every continuous
unitary representation, the circle included, so nothing here separates a theory with a gap from one
without.  `unboundedCold_of_cubicDefect` takes cold cube pairs at couplings as large as asked as its
hypothesis; that hypothesis is at least as strong as `UnboundedCold (swapDefect4D ..)` and is open.
(UNB) is not proved.  The four-dimensional continuum gap is not proved.
-/
import Aperanton.UnboundedColdCouplings4D
import Aperanton.LatticeSchwingerO4

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Aperanton.CubicColdBoxCriterion4D

open SwapDefectSpine (Box bump boxDefect SymBox boxDefect_perm box4)
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe (cube4)
open Aperanton.UnboundedCold (UnboundedCold)

noncomputable section

/-! ## CC1. The staircase from the cube to the doubled cube, for any function on boxes -/

/-- First step of the staircase: the axis `0` of the cube `(0,0,0,0)` is doubled. -/
theorem bump_box4_step0 : bump (box4 0 0 0 0) 0 1 = box4 1 0 0 0 := by
  ext μ
  fin_cases μ <;> rfl

/-- Second step of the staircase: the axis `1` of the box `(1,0,0,0)` is doubled. -/
theorem bump_box4_step1 : bump (box4 1 0 0 0) 1 1 = box4 1 1 0 0 := by
  ext μ
  fin_cases μ <;> rfl

/-- Third step of the staircase: the axis `2` of the box `(1,1,0,0)` is doubled. -/
theorem bump_box4_step2 : bump (box4 1 1 0 0) 2 1 = box4 1 1 1 0 := by
  ext μ
  fin_cases μ <;> rfl

/-- Fourth step of the staircase: the axis `3` of the box `(1,1,1,0)` is doubled. -/
theorem bump_box4_step3 : bump (box4 1 1 1 0) 3 1 = box4 1 1 1 1 := by
  ext μ
  fin_cases μ <;> rfl

/-- **`CC1`, the staircase identity.**  For any function `g` on boxes, sixteen times its value on the
    cube `(0,0,0,0)` minus its value on the doubled cube `(1,1,1,1)` is the weighted sum of the four
    box defects met when the cube is doubled one axis at a time. -/
theorem cubic_eq_sum_boxDefect (g : Box 4 → ℝ) :
    16 * g (box4 0 0 0 0) - g (box4 1 1 1 1) =
      8 * boxDefect g 0 (box4 0 0 0 0) + 4 * boxDefect g 1 (box4 1 0 0 0) +
        2 * boxDefect g 2 (box4 1 1 0 0) + boxDefect g 3 (box4 1 1 1 0) := by
  unfold boxDefect
  rw [bump_box4_step0, bump_box4_step1, bump_box4_step2, bump_box4_step3]
  ring

/-- **`CC1`, the bound.**  If every box defect of `g` is non-negative, the last defect of the staircase
    is at most the quantity of the two cubes.  No symmetry of `g` is used. -/
theorem boxDefect_le_cubic (g : Box 4 → ℝ)
    (hpos : ∀ (i : Fin 4) (s : Box 4), 0 ≤ boxDefect g i s) :
    boxDefect g 3 (box4 1 1 1 0) ≤ 16 * g (box4 0 0 0 0) - g (box4 1 1 1 1) := by
  rw [cubic_eq_sum_boxDefect g]
  have h0 := hpos 0 (box4 0 0 0 0)
  have h1 := hpos 1 (box4 1 0 0 0)
  have h2 := hpos 2 (box4 1 1 0 0)
  linarith

/-! ## CC2. The kernel's box function at one coupling -/

/-- The sides of the box with exponents `b` over the base side `N`: `2 ^ (b μ) * N` along the axis `μ`. -/
def sideOf (N : ℕ) (b : Box 4) (μ : Fin 4) : ℕ := 2 ^ (b μ) * N

instance instNeZeroSideOf (N : ℕ) [NeZero N] (b : Box 4) (μ : Fin 4) : NeZero (sideOf N b μ) :=
  ⟨by unfold sideOf; exact mul_ne_zero (pow_ne_zero (b μ) two_ne_zero) (NeZero.ne N)⟩

/-- The three sides of the box `b` that are transverse to the axis `i`, listed as `Equiv.swap 0 i`
    lists them once the axis `i` has been brought to the first place. -/
def transverseOf (N : ℕ) (b : Box 4) (i : Fin 4) (a : Fin 3) : ℕ :=
  sideOf N (b ∘ Equiv.swap 0 i) (Fin.succ a)

instance instNeZeroTransverseOf (N : ℕ) [NeZero N] (b : Box 4) (i : Fin 4) (a : Fin 3) :
    NeZero (transverseOf N b i a) :=
  instNeZeroSideOf N (b ∘ Equiv.swap 0 i) (Fin.succ a)

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The box function of the Wilson theory with the character action at ONE coupling: `log Z` on the
    periodic box with the sides `sideOf N b`. -/
def logZBox {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ) [NeZero N] (b : Box 4) : ℝ :=
  Real.log (wilsonPartition4D G (charPlaq G R) β (sideOf N b))

/-- **`CC2`, symmetry.**  The box function does not change when the axes are permuted. -/
theorem logZBox_symBox {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ) [NeZero N] :
    SymBox (logZBox G R β N) := by
  intro σ b
  unfold logZBox
  refine congrArg Real.log ?_
  exact wilsonPartition4D_perm_axes G (charPlaq_inv G R) β (sideOf N b) σ

/-- **`CC2`, every box defect is an axis-0 defect.**  The defect of doubling the axis `i` of the box
    `b` is the kernel's exact axis-0 defect of the box with the axis `i` brought to the first place. -/
theorem boxDefect_logZBox_eq_exactAxis0Defect {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (N : ℕ) [NeZero N] (i : Fin 4) (b : Box 4) :
    boxDefect (logZBox G R β N) i b =
      exactAxis0Defect G R β (sideOf N b i) (transverseOf N b i) := by
  have hb0 : (b ∘ Equiv.swap 0 i) 0 = b i := by simp
  have hperm : boxDefect (logZBox G R β N) 0 (b ∘ Equiv.swap 0 i) =
      boxDefect (logZBox G R β N) i b := by
    have hp := boxDefect_perm (logZBox_symBox G R β N) (Equiv.swap 0 i) 0 b
    rwa [Equiv.swap_apply_left] at hp
  rw [← hperm]
  unfold boxDefect exactAxis0Defect
  unfold logZBox
  have h2L : NeZero (2 * sideOf N b i) := ⟨mul_ne_zero two_ne_zero (NeZero.ne _)⟩
  have hside1 : sideOf N (b ∘ Equiv.swap 0 i) = cons4 (sideOf N b i) (transverseOf N b i) := by
    ext μ
    refine Fin.cases ?_ (fun a ↦ rfl) μ
    simp [sideOf]
  have hside2 : sideOf N (bump (b ∘ Equiv.swap 0 i) 0 1) =
      cons4 (2 * sideOf N b i) (transverseOf N b i) := by
    ext μ
    refine Fin.cases ?_ (fun a ↦ ?_) μ
    · simp only [sideOf, bump, Function.update_self, cons4_zero, hb0, pow_add, pow_one]
      ring
    · simp [sideOf, bump, transverseOf]
  rw [wilsonPartition4D_congr_sides G hside1, wilsonPartition4D_congr_sides G hside2]

/-- **`CC2`, positivity.**  At a coupling `β ≥ 0` every box defect of the box function is non-negative:
    the positivity of the transfer matrix along the doubled axis. -/
theorem boxDefect_logZBox_nonneg {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (i : Fin 4) (b : Box 4) :
    0 ≤ boxDefect (logZBox G R β N) i b := by
  rw [boxDefect_logZBox_eq_exactAxis0Defect G R β N i b]
  exact (exactAxis0Defect_bounds G R hβ (sideOf N b i)
    (Nat.pos_of_ne_zero (NeZero.ne (sideOf N b i))) (transverseOf N b i)).1

/-! ## CC3. The kernel's defect is the last box defect of the staircase -/

/-- **`CC3`.**  At a coupling `β ≥ 0` and a side `N > 0` the kernel's defect `swapDefect4D` is the box
    defect of doubling the axis `3` of the box `(1,1,1,0)`. -/
theorem swapDefect4D_eq_boxDefect_logZBox {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] :
    swapDefect4D G (charPlaq G R) β N = boxDefect (logZBox G R β N) 3 (box4 1 1 1 0) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold swapDefect4D
  simp only [hN, ↓reduceDIte]
  rw [max_eq_left hβ]
  unfold boxDefect
  unfold logZBox
  have hhalf : wilsonPartition4D G (charPlaq G R) β (boxHalf4D N) =
      wilsonPartition4D G (charPlaq G R) β (sideOf N (box4 1 1 1 0)) := by
    have heq_perm : (sideOf N (box4 1 1 1 0)) ∘ Equiv.swap 0 3 = boxHalf4D N := by
      ext μ
      fin_cases μ <;>
        simp [Function.comp_apply, sideOf, box4, boxHalf4D, Equiv.swap_apply_def]
    have hinst : ∀ μ : Fin 4, NeZero (((sideOf N (box4 1 1 1 0)) ∘ Equiv.swap 0 3) μ) :=
      fun μ ↦ instNeZeroSideOf N (box4 1 1 1 0) (Equiv.swap 0 3 μ)
    have hp := wilsonPartition4D_perm_axes G (charPlaq_inv G R) β
      (sideOf N (box4 1 1 1 0)) (Equiv.swap 0 3)
    exact (wilsonPartition4D_congr_sides G heq_perm.symm).trans hp
  have hfull_eq : boxFull4D N = sideOf N (bump (box4 1 1 1 0) 3 1) := by
    rw [bump_box4_step3]
    ext μ
    fin_cases μ <;> simp [sideOf, box4, boxFull4D]
  rw [hhalf, wilsonPartition4D_congr_sides G hfull_eq]

/-! ## CC4. The cubic defect and the bound -/

/-- **`CC4`, the cubic defect.**  For `N > 0`: sixteen times `log Z` on the cube of side `N` minus
    `log Z` on the cube of side `2 * N`, both at the coupling `β`; `0` at `N = 0`.  It needs the
    partition function on two cubes and on no other box. -/
def cubicDefect {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ) : ℝ :=
  if hN : 0 < N then
    letI : NeZero N := ⟨hN.ne'⟩
    letI : NeZero (2 * N) := ⟨(Nat.mul_pos two_pos hN).ne'⟩
    16 * Real.log (wilsonPartition4D G (charPlaq G R) β (cube4 N)) -
      Real.log (wilsonPartition4D G (charPlaq G R) β (cube4 (2 * N)))
  else 0

/-- **`CC4`, the cubic defect in the box function.**  It is sixteen times the box function on the cube
    `(0,0,0,0)` minus the box function on the doubled cube `(1,1,1,1)`. -/
theorem cubicDefect_eq_logZBox {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ) [NeZero N] :
    cubicDefect G R β N =
      16 * logZBox G R β N (box4 0 0 0 0) - logZBox G R β N (box4 1 1 1 1) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h2N : NeZero (2 * N) := ⟨(Nat.mul_pos two_pos hN).ne'⟩
  unfold cubicDefect
  simp only [hN, ↓reduceDIte]
  unfold logZBox
  have h0 : cube4 N = sideOf N (box4 0 0 0 0) := by
    ext μ
    fin_cases μ <;> simp [cube4, sideOf, box4]
  have h1 : cube4 (2 * N) = sideOf N (box4 1 1 1 1) := by
    ext μ
    fin_cases μ <;> simp [cube4, sideOf, box4]
  rw [wilsonPartition4D_congr_sides G h0, wilsonPartition4D_congr_sides G h1]

/-- **`CC4`, THE BOUND.**  At a coupling `β ≥ 0` and a side `N > 0` the kernel's defect is at most the
    cubic defect: a quantity of the cube of side `N` and the cube of side `2 * N` at that coupling. -/
theorem swapDefect4D_le_cubicDefect {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} (hN : 0 < N) :
    swapDefect4D G (charPlaq G R) β N ≤ cubicDefect G R β N := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [swapDefect4D_eq_boxDefect_logZBox G R hβ N, cubicDefect_eq_logZBox G R β N]
  exact boxDefect_le_cubic (logZBox G R β N) (boxDefect_logZBox_nonneg G R hβ N)

/-! ## CC5. The cubic defect is non-negative, and what it is made of -/

/-- **`CC5`, the parts of the cubic defect.**  It is the kernel's defect plus three weighted defects of
    the smaller boxes of the staircase. -/
theorem cubicDefect_eq_sum {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] :
    cubicDefect G R β N =
      8 * boxDefect (logZBox G R β N) 0 (box4 0 0 0 0) +
        4 * boxDefect (logZBox G R β N) 1 (box4 1 0 0 0) +
        2 * boxDefect (logZBox G R β N) 2 (box4 1 1 0 0) +
        swapDefect4D G (charPlaq G R) β N := by
  rw [swapDefect4D_eq_boxDefect_logZBox G R hβ N, cubicDefect_eq_logZBox G R β N]
  exact cubic_eq_sum_boxDefect (logZBox G R β N)

/-- **`CC5`, positivity.**  At a coupling `β ≥ 0` the cubic defect is non-negative at every side. -/
theorem cubicDefect_nonneg {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    0 ≤ cubicDefect G R β N := by
  by_cases hN : 0 < N
  · have : NeZero N := ⟨hN.ne'⟩
    rw [cubicDefect_eq_logZBox G R β N, cubic_eq_sum_boxDefect]
    have h0 := boxDefect_logZBox_nonneg G R hβ N 0 (box4 0 0 0 0)
    have h1 := boxDefect_logZBox_nonneg G R hβ N 1 (box4 1 0 0 0)
    have h2 := boxDefect_logZBox_nonneg G R hβ N 2 (box4 1 1 0 0)
    have h3 := boxDefect_logZBox_nonneg G R hβ N 3 (box4 1 1 1 0)
    linarith
  · have hN0 : N = 0 := by omega
    subst hN0
    simp [cubicDefect]

/-! ## CC6. A cold pair of cubes gives a cold box -/

/-- **`CC6`.**  A pair of cubes with cubic defect at most `1 / 80` gives a cold box of the kernel. -/
theorem swapDefect4D_le_of_cubicDefect_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} (hN : 0 < N) (h : cubicDefect G R β N ≤ 1 / 80) :
    swapDefect4D G (charPlaq G R) β N ≤ 1 / 80 :=
  (swapDefect4D_le_cubicDefect G R hβ hN).trans h

/-- **`CC6`, the criterion in cubes.**  If pairs of cubes with cubic defect at most `1 / 80` exist at
    couplings as large as asked, then the kernel's defect has cold boxes at couplings as large as
    asked.  The hypothesis is open; it is at least as strong as the conclusion. -/
theorem unboundedCold_of_cubicDefect {d : ℕ} (R : ContUnitaryRep G d)
    (h : UnboundedCold (cubicDefect G R)) :
    UnboundedCold (swapDefect4D G (charPlaq G R)) := by
  intro B
  obtain ⟨β, hBβ, N, hN, hle⟩ := h (max B 0)
  have hβ : 0 ≤ β := (le_max_right B 0).trans hBβ
  exact ⟨β, (le_max_left B 0).trans hBβ, N, hN,
    swapDefect4D_le_of_cubicDefect_le G R hβ hN hle⟩

end

end Aperanton.CubicColdBoxCriterion4D
