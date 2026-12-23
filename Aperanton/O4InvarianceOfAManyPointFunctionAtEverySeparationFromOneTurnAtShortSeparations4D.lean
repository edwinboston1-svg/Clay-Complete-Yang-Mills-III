/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ContinuumO4Restoration4D
import Aperanton.RotationInvarianceOfAManyPointFunctionFromSeparateAnalyticityInEachDirection4D

/-!
# `O(4)` invariance of a many-point function at every separation, from one turn at short separations

WHAT IT BINDS. A real function `S` of a configuration `x : SpacetimeN k` of `k` points of
`ℝ⁴` (`SpacetimeN k = Fin k → Fin 4 → ℝ`), the action `o4EquivN k Q` of
`Q : Matrix.orthogonalGroup (Fin 4) ℝ` on the configurations, the 24 permutations of the axes
`SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)` and the rotation
`rot01Orthogonal (3 / 5) (4 / 5) _` of the module `ContinuumO4Restoration4D`; `scaleCoord`,
`rotPlane` and `strip` of the two roots it imports.

WHAT IT PROVES.
* `o4EquivN_rot01Orthogonal`: the rotation with cosine `cos θ` and sine `sin θ` in the plane of
  the axes `0`, `1` acts on a configuration as `rotPlane 0 1 θ`.
* `symmetrySubmonoid S`: the elements of `O(4)` that are symmetries of `S` at the configurations
  of distinct points; `isClosed_symmetrySubmonoid`: it is closed when `S` is continuous on the
  configurations of distinct points.
* `o4_invariant_of_one_turn_at_short_separations`: `O(4)` INVARIANCE AT EVERY SEPARATION.
  `S (o4EquivN k Q x) = S x` for every `Q` of `O(4)` and every configuration `x` of distinct
  points.
* `zeroOnCoincidences S`: `S` at the configurations of distinct points and `0` at the others;
  `zeroOnCoincidences_o4_invariant`: it is invariant under `O(4)` at EVERY configuration, the
  form in which the midpoint statement asks the invariance of its kernels.

FROM WHICH HYPOTHESES (of `o4_invariant_of_one_turn_at_short_separations`).
* `hC`: `S` is continuous on the configurations of distinct points.
* `hperm`: `S` is invariant under the 24 permutations of the axes at every configuration of
  distinct points (on Wilson's lattice the permutations of the axes are exact symmetries).
* `hA1`: for the axes `j = 2, 3` and every configuration `x` of distinct points,
  `c ↦ S (scaleCoord j c x)` is analytic on the positive half line.
* `hE1`, `hE2`: at every configuration of distinct points the scaling of the axis `0` and the
  scaling of the axis `1` each extend to the strip `|Im z| < ρ` of the logarithmic scale, with
  bounds uniform on the bounded sets of the two scales.
* `hR`: for ONE angle `θ` with `cos θ = 3 / 5` and `sin θ = 4 / 5`, the turn by `θ` in the plane
  of the axes `0`, `1` is a symmetry of `S` at the configurations of distinct points all of
  whose coordinates are under `r₁` in absolute value.

THE PROOF. The root `RotationInvarianceOfAManyPointFunctionFromSeparateAnalyticityInEachDirection4D`
gives the turn by `θ` at every configuration of distinct points. The symmetries of `S` form a
submonoid of `O(4)`; it is closed, because `S` is continuous on the configurations of distinct
points and `O(4)` maps them to themselves; it holds the 24 permutations of the axes and that one
rotation. `closedSubmonoid_perm_and_rot01_eq_top` of `ContinuumO4Restoration4D`: such a
submonoid is all of `O(4)`.

THE FIELD IT WORKS TOWARDS. The second conjunct of `CoverSpanningCutSetLayer2AHyp` (the midpoint
statement; in its form with no test function `TestFreeOffDiagMidpointHyp`): its kernels are asked
invariant under `O(4)` at every configuration, for every number `k ≥ 2` of points, every
separation `δ` and every radius `R_s`. For a limit `S` of the `k`-point functions the kernel
`zeroOnCoincidences S` has that invariance from the invariance of `S` under one turn at short
separations.

THE CONTROLS. `rot_eq_cannot_drop_planar_analyticity` of the root
`RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D` (`hE1`, `hE2`
cannot be dropped) and `taxicab_not_radial` of `OneRotationRadial` (the permutations of the axes
alone do not give the rotations).

ENTERED ON THE FAST PATH (the order of 2026-12-22): PROBE AND FORGED CLAIM OWED. The module is a
root without its probe and its forged claim; both are owed.
-/

set_option autoImplicit false

namespace Aperanton.O4InvarianceOfAManyPointFunctionAtEverySeparationFromOneTurnAtShortSeparations4D

open Set Filter Topology
open Aperanton.ClayYangMillsDefs (Spacetime4 SpacetimeN o4Equiv4 o4EquivN)
open Aperanton.ContinuumO4Restoration4D (rot01Matrix rot01Orthogonal
  closedSubmonoid_perm_and_rot01_eq_top)
open Aperanton.LatticeGroup4D (SignedPerm4)
open Aperanton.RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D
open Aperanton.RotationInvarianceOfAManyPointFunctionFromSeparateAnalyticityInEachDirection4D

noncomputable section

/-! ## The action of `O(4)` on the configurations -/

theorem o4EquivN_one_apply {k : ℕ} (x : SpacetimeN k) : o4EquivN k 1 x = x := by
  funext i
  change Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) (x i) = x i
  exact Matrix.one_mulVec _

theorem o4EquivN_mul_apply {k : ℕ} (A B : Matrix.orthogonalGroup (Fin 4) ℝ)
    (x : SpacetimeN k) : o4EquivN k (A * B) x = o4EquivN k A (o4EquivN k B x) := by
  funext i
  change Matrix.mulVec (A.1 * B.1) (x i) = Matrix.mulVec A.1 (Matrix.mulVec B.1 (x i))
  rw [Matrix.mulVec_mulVec]

/-- `O(4)` maps the configurations of distinct points to themselves. -/
theorem injective_o4EquivN {k : ℕ} (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {x : SpacetimeN k}
    (hx : Function.Injective x) : Function.Injective (o4EquivN k Q x) :=
  (o4Equiv4 Q).injective.comp hx

theorem injective_of_injective_o4EquivN {k : ℕ} (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    {x : SpacetimeN k} (h : Function.Injective (o4EquivN k Q x)) : Function.Injective x := by
  intro i j hij
  refine h ?_
  change o4Equiv4 Q (x i) = o4Equiv4 Q (x j)
  rw [hij]

/-- The image of one configuration is continuous in the element of `O(4)`. -/
theorem continuous_o4EquivN_left {k : ℕ} (x : SpacetimeN k) :
    Continuous fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ o4EquivN k Q x := by
  refine continuous_pi fun i ↦ continuous_pi fun m ↦ ?_
  change Continuous fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ ∑ j : Fin 4, Q.1 m j * x i j
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact (Continuous.matrix_elem continuous_subtype_val m j).mul continuous_const

/-- The rotation with cosine `cos θ` and sine `sin θ` in the plane of the axes `0`, `1` acts on
    a configuration as `rotPlane 0 1 θ`. -/
theorem o4EquivN_rot01Orthogonal {k : ℕ} {c s θ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hc : Real.cos θ = c) (hs : Real.sin θ = s) (x : SpacetimeN k) :
    o4EquivN k (rot01Orthogonal c s hcs) x = rotPlane (0 : Fin 4) 1 θ x := by
  subst hc hs
  funext i m
  change Matrix.mulVec (rot01Matrix (Real.cos θ) (Real.sin θ)) (x i) m =
    rotPt (0 : Fin 4) 1 θ (x i) m
  fin_cases m <;>
    simp [rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, rotPt, sub_eq_add_neg]

/-! ## The symmetries of a function of the configurations -/

/-- The elements of `O(4)` that are symmetries of `S` at the configurations of distinct
    points. -/
def symmetrySubmonoid {k : ℕ} (S : SpacetimeN k → ℝ) :
    Submonoid (Matrix.orthogonalGroup (Fin 4) ℝ) where
  carrier := {Q | ∀ x : SpacetimeN k, Function.Injective x → S (o4EquivN k Q x) = S x}
  mul_mem' := by
    intro A B hA hB x hx
    rw [o4EquivN_mul_apply]
    exact (hA _ (injective_o4EquivN B hx)).trans (hB x hx)
  one_mem' := by
    intro x _
    rw [o4EquivN_one_apply]

theorem mem_symmetrySubmonoid {k : ℕ} {S : SpacetimeN k → ℝ}
    {Q : Matrix.orthogonalGroup (Fin 4) ℝ} :
    Q ∈ symmetrySubmonoid S ↔
      ∀ x : SpacetimeN k, Function.Injective x → S (o4EquivN k Q x) = S x :=
  Iff.rfl

/-- The symmetries of a function continuous on the configurations of distinct points form a
    closed set of `O(4)`. -/
theorem isClosed_symmetrySubmonoid {k : ℕ} {S : SpacetimeN k → ℝ}
    (hC : ContinuousOn S {x : SpacetimeN k | Function.Injective x}) :
    IsClosed (symmetrySubmonoid S : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) := by
  have hset : (symmetrySubmonoid S : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) =
      ⋂ (x : SpacetimeN k) (_ : Function.Injective x),
        {Q : Matrix.orthogonalGroup (Fin 4) ℝ | S (o4EquivN k Q x) = S x} := by
    ext Q
    simp only [mem_iInter]
    rfl
  rw [hset]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun hx ↦ isClosed_eq ?_ continuous_const
  exact hC.comp_continuous (continuous_o4EquivN_left x) fun Q ↦ injective_o4EquivN Q hx

/-! ## `O(4)` invariance at every separation -/

/-- `O(4)` INVARIANCE AT EVERY SEPARATION. Under `hC` (continuity), `hperm` (the 24 permutations
    of the axes), `hA1` (analyticity in the scaling of the axes `2`, `3`), `hE1`, `hE2` (the
    scalings of the axes `0`, `1` extend to a strip of the logarithmic scale, with bounds uniform
    on the bounded sets of the two scales) and `hR` (the turn by ONE angle of cosine `3 / 5` and
    sine `4 / 5` in the plane of the axes `0`, `1` is a symmetry at the configurations under
    `r₁`): every element of `O(4)` is a symmetry of `S` at every configuration of distinct
    points. -/
theorem o4_invariant_of_one_turn_at_short_separations {k : ℕ} {S : SpacetimeN k → ℝ}
    {r₁ ρ θ : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ)
    (hcos : Real.cos θ = 3 / 5) (hsin : Real.sin θ = 4 / 5)
    (hC : ContinuousOn S {x : SpacetimeN k | Function.Injective x})
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (x : SpacetimeN k), Function.Injective x →
      S (o4EquivN k (SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)) x) = S x)
    (hA1 : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 → ∀ x : SpacetimeN k, Function.Injective x →
      AnalyticOnNhd ℝ (fun c : ℝ ↦ S (scaleCoord j c x)) (Ioi 0))
    (hE1 : ∀ x : SpacetimeN k, Function.Injective x → ∀ T : ℝ, ∃ M : ℝ, ∀ w : ℝ, |w| ≤ T →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip ρ) ∧
        (∀ s : ℝ, F s =
          S (scaleCoord (0 : Fin 4) (Real.exp s) (scaleCoord (1 : Fin 4) (Real.exp w) x))) ∧
          ∀ z ∈ strip ρ, |z.re| ≤ T → ‖F z‖ ≤ M)
    (hE2 : ∀ x : SpacetimeN k, Function.Injective x → ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip ρ) ∧
        (∀ w : ℝ, F w =
          S (scaleCoord (0 : Fin 4) (Real.exp s) (scaleCoord (1 : Fin 4) (Real.exp w) x))) ∧
          ∀ z ∈ strip ρ, |z.re| ≤ T → ‖F z‖ ≤ M)
    (hR : ∀ x : SpacetimeN k, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S (rotPlane (0 : Fin 4) 1 θ x) = S x)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {x : SpacetimeN k} (hx : Function.Injective x) :
    S (o4EquivN k Q x) = S x := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have hturn : ∀ y : SpacetimeN k, Function.Injective y →
      S (rotPlane (0 : Fin 4) 1 θ y) = S y :=
    fun y hy ↦ rot_eq_of_strip_extensions_at_all h01 θ hr₁ hρ hA1 hE1 hE2 hC hR hy
  have hrot : rot01Orthogonal (3 / 5) (4 / 5) (by norm_num) ∈ symmetrySubmonoid S := by
    refine mem_symmetrySubmonoid.mpr fun y hy ↦ ?_
    rw [o4EquivN_rot01Orthogonal (by norm_num) hcos hsin y]
    exact hturn y hy
  have hM : symmetrySubmonoid S = ⊤ :=
    closedSubmonoid_perm_and_rot01_eq_top (symmetrySubmonoid S)
      (isClosed_symmetrySubmonoid hC) (fun σ ↦ mem_symmetrySubmonoid.mpr (hperm σ)) hrot
  have hQ : Q ∈ symmetrySubmonoid S := by
    rw [hM]
    exact Submonoid.mem_top Q
  exact mem_symmetrySubmonoid.mp hQ x hx

/-! ## The kernel at every configuration -/

open Classical in
/-- `S` at the configurations of distinct points, and `0` at the others. -/
def zeroOnCoincidences {k : ℕ} (S : SpacetimeN k → ℝ) (x : SpacetimeN k) : ℝ :=
  if Function.Injective x then S x else 0

open Classical in
/-- A function invariant under `O(4)` at the configurations of distinct points, set to `0` at
    the others, is invariant under `O(4)` at every configuration. -/
theorem zeroOnCoincidences_o4EquivN {k : ℕ} {S : SpacetimeN k → ℝ}
    (hS : ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k), Function.Injective x →
      S (o4EquivN k Q x) = S x)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k) :
    zeroOnCoincidences S (o4EquivN k Q x) = zeroOnCoincidences S x := by
  by_cases hx : Function.Injective x
  · have hQx : Function.Injective (o4EquivN k Q x) := injective_o4EquivN Q hx
    simp [zeroOnCoincidences, hx, hQx, hS Q x hx]
  · have hQx : ¬ Function.Injective (o4EquivN k Q x) :=
      fun h ↦ hx (injective_of_injective_o4EquivN Q h)
    simp [zeroOnCoincidences, hx, hQx]

/-- THE KERNEL OF THE MIDPOINT STATEMENT. Under the hypotheses of
    `o4_invariant_of_one_turn_at_short_separations`, the function `zeroOnCoincidences S` is
    invariant under `O(4)` at every configuration. -/
theorem zeroOnCoincidences_o4_invariant {k : ℕ} {S : SpacetimeN k → ℝ}
    {r₁ ρ θ : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ)
    (hcos : Real.cos θ = 3 / 5) (hsin : Real.sin θ = 4 / 5)
    (hC : ContinuousOn S {x : SpacetimeN k | Function.Injective x})
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (x : SpacetimeN k), Function.Injective x →
      S (o4EquivN k (SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)) x) = S x)
    (hA1 : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 → ∀ x : SpacetimeN k, Function.Injective x →
      AnalyticOnNhd ℝ (fun c : ℝ ↦ S (scaleCoord j c x)) (Ioi 0))
    (hE1 : ∀ x : SpacetimeN k, Function.Injective x → ∀ T : ℝ, ∃ M : ℝ, ∀ w : ℝ, |w| ≤ T →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip ρ) ∧
        (∀ s : ℝ, F s =
          S (scaleCoord (0 : Fin 4) (Real.exp s) (scaleCoord (1 : Fin 4) (Real.exp w) x))) ∧
          ∀ z ∈ strip ρ, |z.re| ≤ T → ‖F z‖ ≤ M)
    (hE2 : ∀ x : SpacetimeN k, Function.Injective x → ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip ρ) ∧
        (∀ w : ℝ, F w =
          S (scaleCoord (0 : Fin 4) (Real.exp s) (scaleCoord (1 : Fin 4) (Real.exp w) x))) ∧
          ∀ z ∈ strip ρ, |z.re| ≤ T → ‖F z‖ ≤ M)
    (hR : ∀ x : SpacetimeN k, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S (rotPlane (0 : Fin 4) 1 θ x) = S x)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k) :
    zeroOnCoincidences S (o4EquivN k Q x) = zeroOnCoincidences S x :=
  zeroOnCoincidences_o4EquivN
    (fun Q' _ hy ↦ o4_invariant_of_one_turn_at_short_separations hr₁ hρ hcos hsin hC hperm hA1
      hE1 hE2 hR Q' hy) Q x

end

end Aperanton.O4InvarianceOfAManyPointFunctionAtEverySeparationFromOneTurnAtShortSeparations4D
