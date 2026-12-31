/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# A field of SU(2) on the boundary of a cube extends to the cube at the size of its boundary

Namespace `Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D`.

## What it binds

SU(2) is read as the unit quaternions (`Metric.sphere` of the radius one in `ℍ`): `UnitField b` is
a field `b x μ` of quaternions of norm one on the links of `ι → ℤ`, for any finite set `ι` of axes;
the map `quat` of root 1899 carries a field of `SU2Group` to it. `defect b x μ ν` is `‖b x μ * b (x
+ μ) ν - b x ν * b (x + ν) μ‖`, the distance from the unit of the product round a plaquette. A cube
is given by a site `z`, a side `L` and a set `S` of axes (`InFace`); `RimLink`, `RimPlaq` are the
links and the plaquettes of its boundary, `PlaqIn` all its plaquettes.

## What it proves

1. THE FILLING OF A CUBE (`exists_filling`). For every `η₀` there is a number `C` such that the
   following holds for every side `L ≥ 1`, every cube of two, three or four axes, every field and
   every `η ≤ η₀`. Let the plaquettes of the boundary be within `η / L²` of the unit, and for two
   axes let the product round the square be within `η`. Then the field on the boundary extends to
   the cube with every plaquette within `C η / L²` of the unit. The links are arbitrary, no gauge is
   given, `η₀` is arbitrary.
2. ONE FIELD FOR EVERY SIZE (`exists_filling_all`). There is an increasing function `C` such that
   every field on the boundary of a cube has one extension with every plaquette within
   `C η · η / L²` of the unit, for every size `η` of the field on the boundary (`FillData`).
3. A GAUGE ON THE BOUNDARY (`exists_rim_gauge`): in this case there is a gauge in which every link
   of the boundary is within `C η / L` of the unit.
4. A MAP OF THE BOUNDARY OF A CUBE OF AT MOST THREE AXES INTO THE THREE-SPHERE
   (`exists_rim_extension`): if it changes by at most `M / L` along every link, it extends to the
   cube and changes by at most `C M / L` along every link, `C` a function of a bound of `M`.
5. A FORM ON THE BOUNDARY OF A CUBE (`exists_form`): a form at most `α` with a curl at most `β`
   extends to the cube with the bounds `5 ^ n α` and `5 ^ n (β + α / L)`, `n` the number of axes.

## The proof

Two sites of a cube are joined by moving one coordinate after the other, so a cube has a gauge in
which every link is within `n L` times the largest plaquette (`exists_comb`, by induction over the
axes with `norm_ladder_le` for one axis). The boundary of a cube is the bottom with the sides, and
the top; each has such a gauge (`carried_rim_le`), and on the boundary of the top the quotient of
the two gauges is a map into the three-sphere that changes by at most `7 η / L` along a link. The
boundary of the top has at most two dimensions, so the image falls into fewer classes of the size
`ε` than there are points of the sphere at mutual distances `3 ε` (`exists_missed`): it misses a
ball. In the chart `cay` that sends the centre of this ball to infinity the map has three real
coordinates, and each extends with its constant of Lipschitz (`exists_extension`). So the boundary
has one gauge with links within `C η / L` of the unit, their coordinates in the chart are a form
with a curl of the size `η / L²`, and this form is joined across the cube by straight lines between
opposite walls (`blend`, `exists_form`).

## The row

For the group U(1) the statement 1 with `η₀` arbitrary fails: a field on the boundary of a cube of
three axes whose fluxes add up to one turn of the circle has plaquettes of the size `1 / L²` and no
extension with small plaquettes. The place where SU(2) enters is `exists_missed`: the group has
dimension three and the boundary of a cube of three axes has dimension two. With five axes the
boundary of the cube has four dimensions, a field on it can have a charge, and no extension with
small plaquettes exists: the forged claim leaves out `S.card ≤ 4`.

## The constants at the values the hypotheses force

`C` is a number that depends on `η₀` alone: neither the side, nor the place, nor the field. AGAINST
THE QUANTITY IT STANDS BESIDE: the plaquettes of the extension are of the size of those of the
boundary, and the sum of their squares over the cube is at most a number times `η²`, whatever the
side is, in four axes.

## The controls

`L = 1`: a cube of the side one has no link outside its boundary. A field with trivial plaquettes on
the boundary (`η = 0`) extends to a field with trivial plaquettes. At `η` above `L²` the bound is
above two for a constant above two, the largest defect of any plaquette (`defect_le_two`).

## The field it works towards

The chance that a plaquette is far from the unit under Wilson's law of SU(2) at every outside of a
ball, and with it the rings of a ladder of block steps that are clean with a large chance, which the
statement on annulus orders (root 2371) and the second premise of the end theorem of SU(2) (root
2769) ask.

## The names it supplies

`next`; `up`; `next_self`; `next_ne`; `next_comm`; `up_self`; `up_ne`; `up_zero`; `next_up_self`;
`next_up`; `up_update`; `update_next_self`; `update_next`; `UnitField`; `defect`; `defect_comm`;
`defect_nonneg`; `defect_le_two`; `run`; `run_zero`; `run_succ`; `norm_run`; `norm_ladder_le`;
`carried`; `norm_carried`; `carried_axis`; `carried_side`; `InFace`; `LinkIn`; `PlaqIn`; `OnWall`;
`RimLink`; `RimPlaq`; `InFace.next`; `PlaqIn.swap`; `InFace.update`; `inFace_erase_iff`;
`exists_comb`; `norm_sq_eq`; `abs_re_le`; `abs_imI_le`; `abs_imJ_le`; `abs_imK_le`;
`norm_le_parts`; `cay`; `one_add_cay`; `cay_cay`; `norm_cay_sub`; `one_le_norm_one_add`;
`one_add_ne_zero`; `norm_cay`; `cay_re`; `exists_extension`; `gridPoint`; `norm_gridPoint`;
`le_norm_gridPoint_sub`; `exists_missed`; `Rim`; `norm_up_sub_le`; `norm_update_sub_le`;
`norm_sub_le_of_wall`; `rim_dist_le`; `part`; `abs_sub_le_of_part`; `exists_two_others`;
`dist_next_le`; `exists_rim_extension`; `ne_zero_of_norm_one`; `norm_quot_sub_le`;
`norm_run_gauge_le`; `carried_rim_le`; `exists_rim_gauge`; `curl`; `curl_swap`; `curl_add`;
`curl_sub`; `height`; `blend`; `height_mem`; `norm_combo_le`; `curl_blend`; `curl_blend_axis`;
`exists_form`; `cay_eq`; `norm_cay_le`; `norm_cay_sub_one_le`; `norm_cay_rest_le`;
`norm_defect_add_curl_le`; `PlaqIn.links`; `RimPlaq.links`; `defect_gauged`; `exists_filling`;
`FillData`; `norm_runs_sub_le_two`; `exists_filling_all`.

## The domain of the statements

Fields of unit quaternions on the links of `ι → ℤ` for a finite set `ι` of axes; cubes of two, three
or four axes, every side at least one. Every statement is one about finitely many links.
-/

set_option autoImplicit false

namespace Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D

open Finset
open scoped Quaternion BigOperators

noncomputable section

/-! ### 1. Fields of unit quaternions on the links of a lattice -/

variable {ι : Type*} [DecidableEq ι]

/-- The site one step from `x` along the axis `μ`. -/
def next (x : ι → ℤ) (μ : ι) : ι → ℤ := x + Pi.single μ 1

/-- The site `n` steps from `x` along the axis `μ`. -/
def up (x : ι → ℤ) (μ : ι) (n : ℕ) : ι → ℤ := x + Pi.single μ (n : ℤ)

theorem next_self (x : ι → ℤ) (μ : ι) : next x μ μ = x μ + 1 := by simp [next]

theorem next_ne (x : ι → ℤ) {μ i : ι} (h : i ≠ μ) : next x μ i = x i := by simp [next, h]

theorem next_comm (x : ι → ℤ) (μ ν : ι) : next (next x μ) ν = next (next x ν) μ :=
  add_right_comm _ _ _

theorem up_self (x : ι → ℤ) (μ : ι) (n : ℕ) : up x μ n μ = x μ + n := by simp [up]

theorem up_ne (x : ι → ℤ) {μ i : ι} (n : ℕ) (h : i ≠ μ) : up x μ n i = x i := by simp [up, h]

theorem up_zero (x : ι → ℤ) (μ : ι) : up x μ 0 = x := by simp [up]

theorem next_up_self (x : ι → ℤ) (μ : ι) (n : ℕ) : next (up x μ n) μ = up x μ (n + 1) := by
  funext i
  by_cases hi : i = μ
  · subst hi
    rw [next_self, up_self, up_self]
    push_cast
    ring
  · rw [next_ne _ hi, up_ne _ _ hi, up_ne _ _ hi]

theorem next_up (x : ι → ℤ) (μ ν : ι) (n : ℕ) : next (up x μ n) ν = up (next x ν) μ n :=
  add_right_comm _ _ _

theorem up_update {x : ι → ℤ} {k : ι} {c : ℤ} (h : c ≤ x k) :
    up (Function.update x k c) k (x k - c).toNat = x := by
  funext i
  by_cases hi : i = k
  · subst hi
    rw [up_self, Function.update_self, Int.toNat_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [up_ne _ _ hi, Function.update_of_ne hi]

theorem update_next_self (x : ι → ℤ) (k : ι) (c : ℤ) :
    Function.update (next x k) k c = Function.update x k c := by
  funext i
  by_cases hi : i = k
  · subst hi
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi, next_ne _ hi]

theorem update_next (x : ι → ℤ) {k μ : ι} (h : μ ≠ k) (c : ℤ) :
    Function.update (next x μ) k c = next (Function.update x k c) μ := by
  funext i
  by_cases hi : i = k
  · subst hi
    rw [Function.update_self, next_ne _ h.symm, Function.update_self]
  · rw [Function.update_of_ne hi]
    by_cases hm : i = μ
    · subst hm
      rw [next_self, next_self, Function.update_of_ne hi]
    · rw [next_ne _ hm, next_ne _ hm, Function.update_of_ne hi]

/-- A field of unit quaternions on the links. -/
def UnitField (b : (ι → ℤ) → ι → ℍ) : Prop := ∀ x μ, ‖b x μ‖ = 1

/-- **(1) `defect`.** The distance from the unit of the product round the plaquette at `x` in the
plane of `μ` and `ν`: the two ways to the opposite corner, one minus the other. -/
def defect (b : (ι → ℤ) → ι → ℍ) (x : ι → ℤ) (μ ν : ι) : ℝ :=
  ‖b x μ * b (next x μ) ν - b x ν * b (next x ν) μ‖

variable {b : (ι → ℤ) → ι → ℍ}

theorem defect_comm (b : (ι → ℤ) → ι → ℍ) (x : ι → ℤ) (μ ν : ι) :
    defect b x μ ν = defect b x ν μ := norm_sub_rev _ _

theorem defect_nonneg (b : (ι → ℤ) → ι → ℍ) (x : ι → ℤ) (μ ν : ι) : 0 ≤ defect b x μ ν :=
  norm_nonneg _

theorem defect_le_two (hb : UnitField b) (x : ι → ℤ) (μ ν : ι) : defect b x μ ν ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, hb, hb, hb, hb]
  norm_num

/-- The product of the field along `n` links of the axis `k` from `y`. -/
def run (b : (ι → ℤ) → ι → ℍ) (y : ι → ℤ) (k : ι) : ℕ → ℍ
  | 0 => 1
  | n + 1 => run b y k n * b (up y k n) k

theorem run_zero (b : (ι → ℤ) → ι → ℍ) (y : ι → ℤ) (k : ι) : run b y k 0 = 1 := rfl

theorem run_succ (b : (ι → ℤ) → ι → ℍ) (y : ι → ℤ) (k : ι) (n : ℕ) :
    run b y k (n + 1) = run b y k n * b (up y k n) k := rfl

theorem norm_run (hb : UnitField b) (y : ι → ℤ) (k : ι) (n : ℕ) : ‖run b y k n‖ = 1 := by
  induction n with
  | zero => exact norm_one
  | succ n ih => rw [run_succ, norm_mul, ih, hb, one_mul]

/-- **(1) `norm_ladder_le`.** A link carried along `n` links of the axis `k` differs from the link
at the start by the plaquettes that it sweeps. -/
theorem norm_ladder_le (hb : UnitField b) (y : ι → ℤ) (k μ : ι) {φ : ℝ} (n : ℕ)
    (h : ∀ s < n, defect b (up y k s) k μ ≤ φ) :
    ‖run b y k n * b (up y k n) μ - b y μ * run b (next y μ) k n‖ ≤ n * φ := by
  induction n with
  | zero => simp [run_zero, up_zero]
  | succ n ih =>
    have h1 := ih fun s hs ↦ h s (hs.trans n.lt_succ_self)
    have h2 : ‖b (up y k n) k * b (next (up y k n) k) μ -
        b (up y k n) μ * b (next (up y k n) μ) k‖ ≤ φ := h n n.lt_succ_self
    have e : run b y k (n + 1) * b (up y k (n + 1)) μ - b y μ * run b (next y μ) k (n + 1) =
        run b y k n * (b (up y k n) k * b (next (up y k n) k) μ -
          b (up y k n) μ * b (next (up y k n) μ) k) +
        (run b y k n * b (up y k n) μ - b y μ * run b (next y μ) k n) *
          b (next (up y k n) μ) k := by
      rw [run_succ, run_succ, next_up_self, next_up]
      noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_run hb, one_mul, norm_mul, hb, mul_one]
    push_cast
    linarith

/-- **(1) `carried`.** A gauge on the sites with `x k = c`, carried along the axis `k`. -/
def carried (b : (ι → ℤ) → ι → ℍ) (g : (ι → ℤ) → ℍ) (k : ι) (c : ℤ) (x : ι → ℤ) : ℍ :=
  g (Function.update x k c) * run b (Function.update x k c) k (x k - c).toNat

variable {g : (ι → ℤ) → ℍ} {k : ι} {c : ℤ}

theorem norm_carried (hb : UnitField b) (hg : ∀ x, ‖g x‖ = 1) (k : ι) (c : ℤ) (x : ι → ℤ) :
    ‖carried b g k c x‖ = 1 := by
  rw [carried, norm_mul, hg, norm_run hb, one_mul]

/-- The links of the axis `k` are trivial in the carried gauge. -/
theorem carried_axis {x : ι → ℤ} (h : c ≤ x k) :
    carried b g k c x * b x k = carried b g k c (next x k) := by
  have e : (next x k k - c).toNat = (x k - c).toNat + 1 := by
    rw [next_self]
    omega
  rw [carried, carried, update_next_self, e, run_succ, up_update h, mul_assoc]

/-- The other links differ from the link at the start by the plaquettes swept. -/
theorem carried_side (hb : UnitField b) (hg : ∀ x, ‖g x‖ = 1) {x : ι → ℤ} {μ : ι} (hμ : μ ≠ k)
    (h : c ≤ x k) {φ : ℝ}
    (hφ : ∀ s < (x k - c).toNat, defect b (up (Function.update x k c) k s) k μ ≤ φ) :
    ‖carried b g k c x * b x μ - carried b g k c (next x μ)‖ ≤ (x k - c).toNat * φ +
      ‖g (Function.update x k c) * b (Function.update x k c) μ -
        g (next (Function.update x k c) μ)‖ := by
  have h1 := norm_ladder_le hb (Function.update x k c) k μ (x k - c).toNat hφ
  rw [up_update h] at h1
  rw [carried, carried, update_next _ hμ, next_ne _ hμ.symm]
  generalize (x k - c).toNat = n at *
  generalize Function.update x k c = y at *
  have e : g y * run b y k n * b x μ - g (next y μ) * run b (next y μ) k n =
      g y * (run b y k n * b x μ - b y μ * run b (next y μ) k n) +
        (g y * b y μ - g (next y μ)) * run b (next y μ) k n := by
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hg, one_mul, norm_mul, norm_run hb, mul_one]
  exact add_le_add h1 le_rfl

/-! ### 2. The faces of a cube, and a gauge on a face -/

/-- **(2) `InFace`.** The closed cube of the side `L` at `z` in the axes of `S`. -/
def InFace (z : ι → ℤ) (L : ℕ) (S : Finset ι) (x : ι → ℤ) : Prop :=
  (∀ i ∈ S, z i ≤ x i ∧ x i ≤ z i + L) ∧ ∀ i ∉ S, x i = z i

/-- The link at `x` along `μ` lies in the cube. -/
structure LinkIn (z : ι → ℤ) (L : ℕ) (S : Finset ι) (x : ι → ℤ) (μ : ι) : Prop where
  axis : μ ∈ S
  site : InFace z L S x
  room : x μ < z μ + L

/-- The plaquette at `x` in the plane of `μ` and `ν` lies in the cube. -/
structure PlaqIn (z : ι → ℤ) (L : ℕ) (S : Finset ι) (x : ι → ℤ) (μ ν : ι) : Prop where
  left : μ ∈ S
  right : ν ∈ S
  ne : μ ≠ ν
  site : InFace z L S x
  room_left : x μ < z μ + L
  room_right : x ν < z ν + L

/-- The site `x` lies on one of the two walls across the axis `i`. -/
def OnWall (z : ι → ℤ) (L : ℕ) (x : ι → ℤ) (i : ι) : Prop := x i = z i ∨ x i = z i + L

/-- **(2) `RimLink`.** A link of the boundary of the cube. -/
def RimLink (z : ι → ℤ) (L : ℕ) (S : Finset ι) (x : ι → ℤ) (μ : ι) : Prop :=
  LinkIn z L S x μ ∧ ∃ i ∈ S, i ≠ μ ∧ OnWall z L x i

/-- **(2) `RimPlaq`.** A plaquette of the boundary of the cube. -/
def RimPlaq (z : ι → ℤ) (L : ℕ) (S : Finset ι) (x : ι → ℤ) (μ ν : ι) : Prop :=
  PlaqIn z L S x μ ν ∧ ∃ i ∈ S, i ≠ μ ∧ i ≠ ν ∧ OnWall z L x i

variable {z x : ι → ℤ} {L : ℕ} {S : Finset ι} {μ ν : ι}

theorem InFace.next (hμ : μ ∈ S) (h : InFace z L S x) (hr : x μ < z μ + L) :
    InFace z L S (next x μ) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases him : i = μ
    · subst him
      rw [next_self]
      have := h.1 i hi
      omega
    · rw [next_ne _ him]
      exact h.1 i hi
  · rw [next_ne _ (ne_of_mem_of_not_mem hμ hi).symm]
    exact h.2 i hi

omit [DecidableEq ι] in
theorem PlaqIn.swap (h : PlaqIn z L S x μ ν) : PlaqIn z L S x ν μ :=
  ⟨h.right, h.left, h.ne.symm, h.site, h.room_right, h.room_left⟩

/-- A site with a coordinate moved to a value inside the cube stays in the cube. -/
theorem InFace.update (h : InFace z L S x) {k : ι} (hk : k ∈ S) {c : ℤ} (h1 : z k ≤ c)
    (h2 : c ≤ z k + L) : InFace z L S (Function.update x k c) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hik : i = k
    · subst hik
      rw [Function.update_self]
      exact ⟨h1, h2⟩
    · rw [Function.update_of_ne hik]
      exact h.1 i hi
  · rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi).symm]
    exact h.2 i hi

/-- The wall of the cube across the axis `k` at its start is a cube in the other axes. -/
theorem inFace_erase_iff {k : ι} (hk : k ∈ S) {c : ℤ} (h1 : z k ≤ c) (h2 : c ≤ z k + L) :
    InFace (Function.update z k c) L (S.erase k) x ↔ InFace z L S x ∧ x k = c := by
  constructor
  · intro h
    have hxk : x k = c := by
      rw [h.2 k (Finset.notMem_erase k S), Function.update_self]
    refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, hxk⟩
    · by_cases hik : i = k
      · subst hik
        rw [hxk]
        exact ⟨h1, h2⟩
      · have := h.1 i (Finset.mem_erase.mpr ⟨hik, hi⟩)
        rwa [Function.update_of_ne hik] at this
    · have hik : i ≠ k := fun h' ↦ hi (h' ▸ hk)
      have := h.2 i fun h' ↦ hi (Finset.mem_of_mem_erase h')
      rwa [Function.update_of_ne hik] at this
  · rintro ⟨h, hxk⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      exact h.1 i (Finset.mem_of_mem_erase hi)
    · by_cases hik : i = k
      · subst hik
        rw [Function.update_self, hxk]
      · rw [Function.update_of_ne hik]
        exact h.2 i fun h' ↦ hi (Finset.mem_erase.mpr ⟨hik, h'⟩)

/-- **(2) `exists_comb`.** A GAUGE ON A CUBE: if every plaquette of the cube is within `φ` of the
unit, there is a gauge in which every link is within `L φ` times the number of the axes. -/
theorem exists_comb (hb : UnitField b) {φ : ℝ} (hφ : 0 ≤ φ) (L : ℕ) (S : Finset ι) :
    ∀ z : ι → ℤ, (∀ x μ ν, PlaqIn z L S x μ ν → defect b x μ ν ≤ φ) →
      ∃ g : (ι → ℤ) → ℍ, (∀ x, ‖g x‖ = 1) ∧
        ∀ x μ, LinkIn z L S x μ → ‖g x * b x μ - g (next x μ)‖ ≤ S.card * (L * φ) := by
  induction S using Finset.induction_on with
  | empty =>
    exact fun z _ ↦ ⟨fun _ ↦ 1, fun _ ↦ norm_one, fun x μ h ↦ absurd h.axis (Finset.notMem_empty μ)⟩
  | insert k S hk ih =>
    intro z hp
    have hsub : ∀ {x : ι → ℤ}, InFace z L S x → InFace z L (insert k S) x := by
      intro x h
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ h.2 i fun h' ↦ hi (Finset.mem_insert_of_mem h')⟩
      by_cases hiS : i ∈ S
      · exact h.1 i hiS
      · rw [h.2 i hiS]
        exact ⟨le_rfl, by omega⟩
    obtain ⟨g, hg, hl⟩ := ih z fun x μ ν h ↦ hp x μ ν
      ⟨Finset.mem_insert_of_mem h.left, Finset.mem_insert_of_mem h.right, h.ne, hsub h.site,
        h.room_left, h.room_right⟩
    refine ⟨carried b g k (z k), norm_carried hb hg k (z k), fun x μ h ↦ ?_⟩
    have hxk := h.site.1 k (Finset.mem_insert_self k S)
    have hcard : ((insert k S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hk]
      push_cast
      ring
    by_cases hμ : μ = k
    · subst hμ
      rw [carried_axis hxk.1, sub_self, norm_zero]
      positivity
    · have hμS : μ ∈ S := (Finset.mem_insert.mp h.axis).resolve_left hμ
      have hy : InFace z L S (Function.update x k (z k)) := by
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hk)]
          exact h.site.1 i (Finset.mem_insert_of_mem hi)
        · by_cases hik : i = k
          · subst hik
            rw [Function.update_self]
          · rw [Function.update_of_ne hik]
            exact h.site.2 i fun h' ↦ (Finset.mem_insert.mp h').elim hik hi
      have hyμ : Function.update x k (z k) μ = x μ := Function.update_of_ne hμ _ _
      have h1 := hl (Function.update x k (z k)) μ ⟨hμS, hy, by rw [hyμ]; exact h.room⟩
      have h2 := carried_side (φ := φ) hb hg hμ hxk.1 fun s hs ↦ by
        have hs' : (s : ℤ) < x k - z k := by omega
        refine hp _ k μ ⟨Finset.mem_insert_self k S, h.axis, fun h' ↦ hμ h'.symm,
          ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_, ?_⟩
        · by_cases hik : i = k
          · subst hik
            rw [up_self, Function.update_self]
            omega
          · rw [up_ne _ _ hik, Function.update_of_ne hik]
            exact h.site.1 i hi
        · have hik : i ≠ k := fun h' ↦ hi (h' ▸ Finset.mem_insert_self k S)
          rw [up_ne _ _ hik, Function.update_of_ne hik]
          exact h.site.2 i hi
        · rw [up_self, Function.update_self]
          omega
        · rw [up_ne _ _ hμ, hyμ]
          exact h.room
      have h3 : ((x k - z k).toNat : ℝ) ≤ L := by
        exact_mod_cast (by omega : (x k - z k).toNat ≤ L)
      have h4 := mul_le_mul_of_nonneg_right h3 hφ
      rw [hcard]
      linarith

/-! ### 3. A map into the three-sphere that misses a ball extends -/

theorem norm_sq_eq (q : ℍ) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

theorem abs_re_le (q : ℍ) : |q.re| ≤ ‖q‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg q)
  rw [norm_sq_eq]
  nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

theorem abs_imI_le (q : ℍ) : |q.imI| ≤ ‖q‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg q)
  rw [norm_sq_eq]
  nlinarith [sq_nonneg q.re, sq_nonneg q.imJ, sq_nonneg q.imK]

theorem abs_imJ_le (q : ℍ) : |q.imJ| ≤ ‖q‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg q)
  rw [norm_sq_eq]
  nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imK]

theorem abs_imK_le (q : ℍ) : |q.imK| ≤ ‖q‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg q)
  rw [norm_sq_eq]
  nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ]

theorem norm_le_parts (q : ℍ) : ‖q‖ ≤ |q.re| + |q.imI| + |q.imJ| + |q.imK| := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg q) (by positivity) two_ne_zero).mp ?_
  rw [norm_sq_eq, ← sq_abs q.re, ← sq_abs q.imI, ← sq_abs q.imJ, ← sq_abs q.imK]
  have h1 := abs_nonneg q.re
  have h2 := abs_nonneg q.imI
  have h3 := abs_nonneg q.imJ
  have h4 := abs_nonneg q.imK
  nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h2 h3,
    mul_nonneg h2 h4, mul_nonneg h3 h4]

/-- **(3) `cay`.** The chart of the unit quaternions other than `-1` by the quaternions with no real
part. It is its own inverse. -/
def cay (x : ℍ) : ℍ := (2 : ℝ) • (1 + x)⁻¹ - 1

theorem one_add_cay (x : ℍ) : 1 + cay x = (2 : ℝ) • (1 + x)⁻¹ := by
  rw [cay]
  abel

theorem cay_cay (x : ℍ) : cay (cay x) = x := by
  rw [cay, one_add_cay, smul_inv₀, inv_inv, smul_smul, mul_inv_cancel₀ (two_ne_zero' ℝ), one_smul,
    add_sub_cancel_left]

theorem norm_cay_sub {x y : ℍ} (hx : 1 + x ≠ 0) (hy : 1 + y ≠ 0) :
    ‖cay x - cay y‖ = 2 * (‖1 + x‖⁻¹ * ‖x - y‖ * ‖1 + y‖⁻¹) := by
  have e : cay x - cay y = (2 : ℝ) • ((1 + x)⁻¹ * (y - x) * (1 + y)⁻¹) := by
    rw [cay, cay, sub_sub_sub_cancel_right, ← smul_sub, inv_sub_inv' hx hy,
      add_sub_add_left_eq_sub]
  rw [e, norm_smul, norm_mul, norm_mul, norm_inv, norm_inv, Real.norm_ofNat, norm_sub_rev y x]

theorem one_le_norm_one_add {x : ℍ} (h : x.re = 0) : 1 ≤ ‖1 + x‖ := by
  have h1 := abs_re_le (1 + x)
  rwa [Quaternion.re_add, h, Quaternion.re_one, add_zero, abs_one] at h1

theorem one_add_ne_zero {x : ℍ} (h : x.re = 0) : 1 + x ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans_le (one_le_norm_one_add h))

theorem norm_cay {x : ℍ} (h : x.re = 0) : ‖cay x‖ = 1 := by
  have h0 := one_add_ne_zero h
  have e : cay x = (1 - x) * (1 + x)⁻¹ := by
    have h1 : (1 - x) = (2 : ℝ) • (1 : ℍ) - (1 + x) := by
      rw [two_smul]
      abel
    rw [cay, h1, sub_mul, mul_inv_cancel₀ h0, smul_mul_assoc, one_mul]
  have h2 : ‖1 - x‖ ^ 2 = ‖1 + x‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    simp [h]
  have h3 : ‖1 - x‖ = ‖1 + x‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  rw [e, norm_mul, norm_inv, h3, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0)]

theorem cay_re {x : ℍ} (h : ‖x‖ = 1) (h0 : 1 + x ≠ 0) : (cay x).re = 0 := by
  have h1 := norm_sq_eq x
  have h2 : Quaternion.normSq (1 + x) = 2 * (1 + x).re := by
    rw [Quaternion.normSq_def']
    rw [h] at h1
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, zero_add]
    linarith
  have h3 : Quaternion.normSq (1 + x) ≠ 0 := Quaternion.normSq_ne_zero.mpr h0
  have h4 : (1 + x).re ≠ 0 := fun h' ↦ h3 (by rw [h2, h', mul_zero])
  rw [cay, Quaternion.re_sub, Quaternion.re_smul, Quaternion.inv_def,
    Quaternion.re_smul, Quaternion.re_star, h2, Quaternion.re_one, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- **(3) `exists_extension`.** A MAP OF A SUBSET OF A METRIC SPACE INTO THE THREE-SPHERE THAT STAYS
AT THE DISTANCE `ε` FROM ONE POINT extends to the whole space, with its constant of Lipschitz times
`12 / ε²`: in the chart that sends this point to infinity it has three real coordinates. -/
theorem exists_extension {X : Type*} [PseudoMetricSpace X] {E : Set X} {v : X → ℍ}
    (hv : ∀ x ∈ E, ‖v x‖ = 1) {q : ℍ} (hq : ‖q‖ = 1) {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hmiss : ∀ x ∈ E, ε ≤ ‖q - v x‖)
    (hlip : ∀ x ∈ E, ∀ y ∈ E, ‖v x - v y‖ ≤ K * dist x y) :
    ∃ u : X → ℍ, (∀ x, ‖u x‖ = 1) ∧ (∀ x ∈ E, u x = v x) ∧
      ∀ x y, ‖u x - u y‖ ≤ 12 / ε ^ 2 * K * dist x y := by
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; exact one_ne_zero)
  have hw1 : ∀ x, 1 + -(q⁻¹ * v x) = q⁻¹ * (q - v x) := fun x ↦ by
    rw [mul_sub, inv_mul_cancel₀ hq0, sub_eq_add_neg]
  have hwn : ∀ x, ‖1 + -(q⁻¹ * v x)‖ = ‖q - v x‖ := fun x ↦ by
    rw [hw1, norm_mul, norm_inv, hq, inv_one, one_mul]
  have hw0 : ∀ x ∈ E, 1 + -(q⁻¹ * v x) ≠ 0 := fun x hx ↦
    norm_pos_iff.mp (by rw [hwn]; exact hε.trans_le (hmiss x hx))
  have hre : ∀ x ∈ E, (cay (-(q⁻¹ * v x))).re = 0 := fun x hx ↦
    cay_re (by rw [norm_neg, norm_mul, norm_inv, hq, inv_one, one_mul, hv x hx]) (hw0 x hx)
  have hd : ∀ x ∈ E, ∀ y ∈ E, ‖cay (-(q⁻¹ * v x)) - cay (-(q⁻¹ * v y))‖ ≤
      2 / ε ^ 2 * K * dist x y := by
    intro x hx y hy
    have e : -(q⁻¹ * v x) - -(q⁻¹ * v y) = -(q⁻¹ * (v x - v y)) := by
      rw [mul_sub]
      abel
    rw [norm_cay_sub (hw0 x hx) (hw0 y hy), hwn, hwn, e, norm_neg, norm_mul, norm_inv, hq, inv_one,
      one_mul]
    have h1 : ‖q - v x‖⁻¹ ≤ ε⁻¹ := inv_anti₀ hε (hmiss x hx)
    have h2 : ‖q - v y‖⁻¹ ≤ ε⁻¹ := inv_anti₀ hε (hmiss y hy)
    calc 2 * (‖q - v x‖⁻¹ * ‖v x - v y‖ * ‖q - v y‖⁻¹)
        ≤ 2 * (ε⁻¹ * (K * dist x y) * ε⁻¹) := by
          have h3 := hlip x hx y hy
          gcongr
      _ = 2 / ε ^ 2 * K * dist x y := by
          rw [sq, div_eq_mul_inv, mul_inv]
          ring
  have hK' : 0 ≤ 2 / ε ^ 2 * K := by positivity
  have hpart : ∀ p : ℍ → ℝ, (∀ a, |p a| ≤ ‖a‖) → (∀ a c, p (a - c) = p a - p c) →
      ∃ f : X → ℝ, LipschitzWith (2 / ε ^ 2 * K).toNNReal f ∧
        Set.EqOn (fun x ↦ p (cay (-(q⁻¹ * v x)))) f E := by
    intro p hp hps
    refine LipschitzOnWith.extend_real (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_)
    rw [Real.dist_eq, ← hps, Real.coe_toNNReal _ hK']
    exact (hp _).trans (hd x hx y hy)
  obtain ⟨f1, hf1, he1⟩ := hpart (fun a ↦ a.imI) abs_imI_le fun _ _ ↦ Quaternion.imI_sub _ _
  obtain ⟨f2, hf2, he2⟩ := hpart (fun a ↦ a.imJ) abs_imJ_le fun _ _ ↦ Quaternion.imJ_sub _ _
  obtain ⟨f3, hf3, he3⟩ := hpart (fun a ↦ a.imK) abs_imK_le fun _ _ ↦ Quaternion.imK_sub _ _
  have hYre : ∀ x, (⟨0, f1 x, f2 x, f3 x⟩ : ℍ).re = 0 := fun _ ↦ rfl
  refine ⟨fun x ↦ -(q * cay ⟨0, f1 x, f2 x, f3 x⟩), fun x ↦ ?_, fun x hx ↦ ?_, fun x y ↦ ?_⟩
  · rw [norm_neg, norm_mul, hq, norm_cay (hYre x), one_mul]
  · have e : (⟨0, f1 x, f2 x, f3 x⟩ : ℍ) = cay (-(q⁻¹ * v x)) :=
      Quaternion.ext _ _ (hre x hx).symm (he1 hx).symm (he2 hx).symm (he3 hx).symm
    beta_reduce
    rw [e, cay_cay, mul_neg, neg_neg, mul_inv_cancel_left₀ hq0]
  · have e : -(q * cay ⟨0, f1 x, f2 x, f3 x⟩) - -(q * cay ⟨0, f1 y, f2 y, f3 y⟩) =
        -(q * (cay ⟨0, f1 x, f2 x, f3 x⟩ - cay ⟨0, f1 y, f2 y, f3 y⟩)) := by
      rw [mul_sub]
      abel
    have hl : ∀ f : X → ℝ, LipschitzWith (2 / ε ^ 2 * K).toNNReal f →
        |f x - f y| ≤ 2 / ε ^ 2 * K * dist x y := fun f hf ↦ by
      have := hf.dist_le_mul x y
      rwa [Real.dist_eq, Real.coe_toNNReal _ hK'] at this
    have h1 : ‖(⟨0, f1 x, f2 x, f3 x⟩ : ℍ) - ⟨0, f1 y, f2 y, f3 y⟩‖ ≤
        3 * (2 / ε ^ 2 * K * dist x y) := by
      refine (norm_le_parts _).trans ?_
      rw [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]
      dsimp only
      rw [sub_self, abs_zero]
      linarith [hl f1 hf1, hl f2 hf2, hl f3 hf3]
    rw [e, norm_neg, norm_mul, hq, one_mul, norm_cay_sub (one_add_ne_zero (hYre x))
      (one_add_ne_zero (hYre y))]
    have h2 : ‖1 + (⟨0, f1 x, f2 x, f3 x⟩ : ℍ)‖⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_norm_one_add (hYre x))
    have h3 : ‖1 + (⟨0, f1 y, f2 y, f3 y⟩ : ℍ)‖⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_norm_one_add (hYre y))
    calc 2 * (‖1 + (⟨0, f1 x, f2 x, f3 x⟩ : ℍ)‖⁻¹ *
          ‖(⟨0, f1 x, f2 x, f3 x⟩ : ℍ) - ⟨0, f1 y, f2 y, f3 y⟩‖ *
            ‖1 + (⟨0, f1 y, f2 y, f3 y⟩ : ℍ)‖⁻¹)
        ≤ 2 * (1 * (3 * (2 / ε ^ 2 * K * dist x y)) * 1) := by gcongr
      _ = 12 / ε ^ 2 * K * dist x y := by ring

/-- Points of the three-sphere over a cubic grid of the size `δ`. -/
def gridPoint (δ : ℝ) {n : ℕ} (a : Fin 3 → Fin n) : ℍ :=
  ⟨Real.sqrt (1 - ((δ * a 0) ^ 2 + (δ * a 1) ^ 2 + (δ * a 2) ^ 2)), δ * a 0, δ * a 1, δ * a 2⟩

theorem norm_gridPoint {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 2 * (δ * n) ≤ 1) (a : Fin 3 → Fin n) :
    ‖gridPoint δ a‖ = 1 := by
  have h : ∀ i, (δ * a i) ^ 2 ≤ 1 / 4 := fun i ↦ by
    have h1 : δ * (a i : ℝ) ≤ δ * n :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (a i).isLt.le) hδ
    have h2 : 0 ≤ δ * (a i : ℝ) := by positivity
    nlinarith
  have h1 : 0 ≤ 1 - ((δ * a 0) ^ 2 + (δ * a 1) ^ 2 + (δ * a 2) ^ 2) := by
    linarith [h 0, h 1, h 2]
  refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp ?_
  rw [norm_sq_eq]
  dsimp only [gridPoint]
  rw [Real.sq_sqrt h1]
  ring

theorem le_norm_gridPoint_sub {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} {a c : Fin 3 → Fin n} (h : a ≠ c) :
    δ ≤ ‖gridPoint δ a - gridPoint δ c‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have h1 : δ ≤ |δ * (a i : ℝ) - δ * (c i : ℝ)| := by
    have h2 : (1 : ℝ) ≤ |((a i : ℕ) : ℝ) - ((c i : ℕ) : ℝ)| := by
      have h3 : ((a i : ℕ) : ℤ) - ((c i : ℕ) : ℤ) ≠ 0 := by
        have := fun h' ↦ hi (Fin.ext h')
        omega
      exact_mod_cast Int.one_le_abs h3
    rw [← mul_sub, abs_mul, abs_of_nonneg hδ]
    exact le_mul_of_one_le_right hδ h2
  refine h1.trans ?_
  fin_cases i
  · exact (le_of_eq (by simp [gridPoint])).trans (abs_imI_le _)
  · exact (le_of_eq (by simp [gridPoint])).trans (abs_imJ_le _)
  · exact (le_of_eq (by simp [gridPoint])).trans (abs_imK_le _)

/-- **(3) `exists_missed`.** A MAP WITH FEW VALUES UP TO `ε` MISSES A BALL OF THE THREE-SPHERE: if
the points fall into fewer than `n³` classes, the values of a class within `ε` of one another, and
`6 ε n ≤ 1`, there is a point of the sphere at the distance `ε` from all values. -/
theorem exists_missed {X J : Type*} [Fintype J] {E : Set X} {v : X → ℍ} {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 6 * ε * n ≤ 1) (hJ : Fintype.card J < n ^ 3) (c : X → J)
    (hc : ∀ x ∈ E, ∀ y ∈ E, c x = c y → ‖v x - v y‖ ≤ ε) :
    ∃ q : ℍ, ‖q‖ = 1 ∧ ∀ x ∈ E, ε ≤ ‖q - v x‖ := by
  by_contra H
  push Not at H
  have hδ : (0 : ℝ) ≤ 3 * ε := by positivity
  have hu : ∀ a : Fin 3 → Fin n, ‖gridPoint (3 * ε) a‖ = 1 :=
    norm_gridPoint hδ (by linarith)
  choose f hfE hf using fun a : Fin 3 → Fin n ↦ H (gridPoint (3 * ε) a) (hu a)
  obtain ⟨a, a', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun a ↦ c (f a))
    (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact hJ)
  have h1 := le_norm_gridPoint_sub hδ hne
  have h2 := hc _ (hfE a) _ (hfE a') he
  have h3 := hf a
  have h4 := hf a'
  rw [norm_sub_rev] at h4
  have h5 : ‖gridPoint (3 * ε) a - gridPoint (3 * ε) a'‖ ≤ ‖gridPoint (3 * ε) a - v (f a)‖ +
      ‖v (f a) - v (f a')‖ + ‖v (f a') - gridPoint (3 * ε) a'‖ := by
    refine le_trans (le_of_eq ?_) (norm_add₃_le (a := gridPoint (3 * ε) a - v (f a))
      (b := v (f a) - v (f a')) (c := v (f a') - gridPoint (3 * ε) a'))
    congr 1
    abel
  linarith

/-! ### 4. A map of the boundary of a cube into the three-sphere -/

/-- **(4) `Rim`.** The sites of the boundary of the cube. -/
def Rim (z : ι → ℤ) (L : ℕ) (S : Finset ι) (x : ι → ℤ) : Prop :=
  InFace z L S x ∧ ∃ i ∈ S, OnWall z L x i

variable {v : (ι → ℤ) → ℍ} {κ : ℝ}

theorem norm_up_sub_le (h : ∀ x μ, RimLink z L S x μ → ‖v x - v (next x μ)‖ ≤ κ) {i : ι}
    (hμ : μ ∈ S) (hi : i ∈ S) (hiμ : i ≠ μ) (hx : InFace z L S x) (hw : OnWall z L x i) (n : ℕ)
    (hr : x μ + n ≤ z μ + L) : ‖v x - v (up x μ n)‖ ≤ n * κ := by
  induction n with
  | zero => rw [up_zero, sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    push_cast at hr
    have h1 := ih (by omega)
    have hup : InFace z L S (up x μ n) := by
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · by_cases hjμ : j = μ
        · subst hjμ
          rw [up_self]
          have := hx.1 j hj
          omega
        · rw [up_ne _ _ hjμ]
          exact hx.1 j hj
      · rw [up_ne _ _ (ne_of_mem_of_not_mem hμ hj).symm]
        exact hx.2 j hj
    have h2 := h (up x μ n) μ ⟨⟨hμ, hup, by rw [up_self]; omega⟩, i, hi, hiμ, by
      rw [OnWall, up_ne _ _ hiμ]
      exact hw⟩
    rw [next_up_self] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (v x) (v (up x μ n)) (v (up x μ (n + 1)))
    push_cast
    linarith

/-- One coordinate moved inside a wall. -/
theorem norm_update_sub_le (h : ∀ x μ, RimLink z L S x μ → ‖v x - v (next x μ)‖ ≤ κ) {i : ι}
    (hμ : μ ∈ S) (hi : i ∈ S) (hiμ : i ≠ μ) (hx : InFace z L S x) (hw : OnWall z L x i) {c : ℤ}
    (h1 : z μ ≤ c) (h2 : c ≤ z μ + L) :
    ‖v x - v (Function.update x μ c)‖ ≤ |(x μ : ℝ) - c| * κ := by
  rcases le_total (x μ) c with hc | hc
  · have e : Function.update x μ c = up x μ (c - x μ).toNat := by
      funext j
      by_cases hj : j = μ
      · subst hj
        rw [Function.update_self, up_self]
        omega
      · rw [Function.update_of_ne hj, up_ne _ _ hj]
    have h3 := norm_up_sub_le h hμ hi hiμ hx hw (c - x μ).toNat (by omega)
    have h4 : ((c - x μ).toNat : ℤ) = c - x μ := Int.toNat_of_nonneg (by omega)
    have h5 : ((c - x μ).toNat : ℝ) = (c : ℝ) - x μ := by exact_mod_cast h4
    have h6 : (x μ : ℝ) ≤ c := by exact_mod_cast hc
    rw [e, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h6), ← h5]
    exact h3
  · have hy := hx.update hμ h1 h2
    have hwy : OnWall z L (Function.update x μ c) i := by
      rw [OnWall, Function.update_of_ne hiμ]
      exact hw
    have h3 := norm_up_sub_le h hμ hi hiμ hy hwy (x μ - c).toNat (by
      rw [Function.update_self]
      have := (hx.1 μ hμ).2
      omega)
    rw [up_update hc, norm_sub_rev] at h3
    have h4 : ((x μ - c).toNat : ℤ) = x μ - c := Int.toNat_of_nonneg (by omega)
    have h5 : ((x μ - c).toNat : ℝ) = (x μ : ℝ) - c := by exact_mod_cast h4
    have h6 : (c : ℝ) ≤ x μ := by exact_mod_cast hc
    rw [abs_of_nonneg (sub_nonneg.mpr h6), ← h5]
    exact h3

/-- **(4) `norm_sub_le_of_wall`.** Two sites of one wall: the coordinates are moved one after the
other inside the wall. -/
theorem norm_sub_le_of_wall (h : ∀ x μ, RimLink z L S x μ → ‖v x - v (next x μ)‖ ≤ κ)
    (hκ : 0 ≤ κ) {i : ι} (hi : i ∈ S) {y : ι → ℤ} (hx : InFace z L S x) (hy : InFace z L S y)
    (hw : OnWall z L x i) (hxy : x i = y i) :
    ‖v x - v y‖ ≤ (∑ μ ∈ S, |(x μ : ℝ) - y μ|) * κ := by
  have key : ∀ T : Finset ι, T ⊆ S.erase i → InFace z L S (T.piecewise y x) ∧
      ‖v x - v (T.piecewise y x)‖ ≤ (∑ μ ∈ T, |(x μ : ℝ) - y μ|) * κ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.piecewise_empty, sub_self, norm_zero, Finset.sum_empty, zero_mul]
      exact ⟨hx, le_rfl⟩
    | insert μ T hμ ih =>
      intro hT
      obtain ⟨h1, h2⟩ := ih fun j hj ↦ hT (Finset.mem_insert_of_mem hj)
      have hμS := Finset.mem_erase.mp (hT (Finset.mem_insert_self μ T))
      have hiT : i ∉ T := fun hj ↦ (Finset.mem_erase.mp (hT (Finset.mem_insert_of_mem hj))).1 rfl
      have hwT : OnWall z L (T.piecewise y x) i := by
        rw [OnWall, Finset.piecewise_eq_of_notMem _ _ _ hiT]
        exact hw
      have hyμ := hy.1 μ hμS.2
      rw [Finset.piecewise_insert, Finset.sum_insert hμ]
      refine ⟨h1.update hμS.2 hyμ.1 hyμ.2, ?_⟩
      have h3 := norm_update_sub_le h hμS.2 hi hμS.1.symm h1 hwT hyμ.1 hyμ.2
      rw [Finset.piecewise_eq_of_notMem _ _ _ hμ] at h3
      have h4 := norm_sub_le_norm_sub_add_norm_sub (v x) (v (T.piecewise y x))
        (v (Function.update (T.piecewise y x) μ (y μ)))
      rw [add_mul]
      linarith
  obtain ⟨-, h1⟩ := key (S.erase i) (Finset.Subset.refl _)
  have e : (S.erase i).piecewise y x = y := by
    funext j
    by_cases hj : j ∈ S.erase i
    · rw [Finset.piecewise_eq_of_mem _ _ _ hj]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]
      by_cases hji : j = i
      · rw [hji, hxy]
      · have hjS : j ∉ S := fun h' ↦ hj (Finset.mem_erase.mpr ⟨hji, h'⟩)
        rw [hx.2 j hjS, hy.2 j hjS]
  rw [e] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hκ)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _

/-- **(4) `rim_dist_le`.** A FUNCTION THAT CHANGES LITTLE ALONG THE LINKS OF THE BOUNDARY OF A CUBE
of two or more axes changes little between any two sites of the boundary: two walls that are
opposite to each other are joined over a third. -/
theorem rim_dist_le [Fintype ι] (h : ∀ x μ, RimLink z L S x μ → ‖v x - v (next x μ)‖ ≤ κ)
    (hκ : 0 ≤ κ) (hS : 2 ≤ S.card) {y : ι → ℤ} (hx : Rim z L S x) (hy : Rim z L S y) :
    ‖v x - v y‖ ≤ (S.card + 2) * κ * dist x y := by
  obtain ⟨hxf, i, hi, hwx⟩ := hx
  obtain ⟨hyf, j, hj, hwy⟩ := hy
  have hd : ∀ μ, |(x μ : ℝ) - y μ| ≤ dist x y := fun μ ↦ by
    have := dist_le_pi_dist x y μ
    rwa [Int.dist_eq] at this
  have hd0 : 0 ≤ κ * dist x y := mul_nonneg hκ dist_nonneg
  have hsum : ∀ w : ι → ℤ, (∀ μ ∈ S, |(w μ : ℝ) - y μ| ≤ dist x y) →
      (∑ μ ∈ S, |(w μ : ℝ) - y μ|) * κ ≤ S.card * (κ * dist x y) := by
    intro w hw
    have h1 := Finset.sum_le_card_nsmul S _ _ hw
    rw [nsmul_eq_mul] at h1
    calc (∑ μ ∈ S, |(w μ : ℝ) - y μ|) * κ ≤ S.card * dist x y * κ :=
          mul_le_mul_of_nonneg_right h1 hκ
      _ = S.card * (κ * dist x y) := by ring
  have hgoal : (S.card + 2) * κ * dist x y = S.card * (κ * dist x y) + 2 * (κ * dist x y) := by
    ring
  rw [hgoal]
  by_cases hij : i = j
  · subst hij
    by_cases hxy : x i = y i
    · have h1 := norm_sub_le_of_wall h hκ hi hxf hyf hwx hxy
      have h2 := hsum x fun μ _ ↦ hd μ
      linarith
    · have hL : (L : ℝ) ≤ dist x y := by
        refine le_trans (le_of_eq ?_) (hd i)
        rcases hwx with e1 | e1 <;> rcases hwy with e2 | e2
        · exact absurd (e1.trans e2.symm) hxy
        · rw [e1, e2, abs_sub_comm]
          push_cast
          rw [add_sub_cancel_left, Nat.abs_cast]
        · rw [e1, e2]
          push_cast
          rw [add_sub_cancel_left, Nat.abs_cast]
        · exact absurd (e1.trans e2.symm) hxy
      obtain ⟨l, hl, hli⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) i
      have hzl : z l ≤ z l + L := by omega
      have hyi := hyf.1 i hi
      have h1 := norm_update_sub_le h hl hi hli.symm hxf hwx le_rfl hzl
      have hw1 := hxf.update hl le_rfl hzl
      have hww1 : OnWall z L (Function.update x l (z l)) l := Or.inl (Function.update_self ..)
      have h2 := norm_update_sub_le h hi hl hli hw1 hww1 hyi.1 hyi.2
      have hw2 := hw1.update hi hyi.1 hyi.2
      have h3 := norm_sub_le_of_wall h hκ hi hw2 hyf
        (by rw [OnWall, Function.update_self]; exact hwy) (Function.update_self ..)
      have hsep : ∀ t ∈ S, ∀ s : ℤ, z t ≤ s → s ≤ z t + L → ∀ r : ℤ, z t ≤ r → r ≤ z t + L →
          |(s : ℝ) - r| ≤ dist x y := by
        intro t _ s hs1 hs2 r hr1 hr2
        refine le_trans ?_ hL
        have h4 : |s - r| ≤ (L : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast h4
      have h4 : (∑ μ ∈ S, |((Function.update (Function.update x l (z l)) i (y i) μ : ℤ) : ℝ) -
          y μ|) * κ ≤ S.card * (κ * dist x y) :=
        hsum _ fun μ hμ ↦ hsep μ hμ _ (hw2.1 μ hμ).1 (hw2.1 μ hμ).2 _ (hyf.1 μ hμ).1 (hyf.1 μ hμ).2
      have h5 : |(x l : ℝ) - (z l : ℤ)| * κ ≤ dist x y * κ :=
        mul_le_mul_of_nonneg_right
          (hsep l hl _ (hxf.1 l hl).1 (hxf.1 l hl).2 _ le_rfl hzl) hκ
      have h6 : |((Function.update x l (z l) i : ℤ) : ℝ) - y i| * κ ≤ dist x y * κ :=
        mul_le_mul_of_nonneg_right
          (hsep i hi _ (hw1.1 i hi).1 (hw1.1 i hi).2 _ hyi.1 hyi.2) hκ
      have h7 := norm_sub_le_norm_sub_add_norm_sub (v x) (v (Function.update x l (z l)))
        (v (Function.update (Function.update x l (z l)) i (y i)))
      have h8 := norm_sub_le_norm_sub_add_norm_sub (v x)
        (v (Function.update (Function.update x l (z l)) i (y i))) (v y)
      rw [mul_comm (dist x y) κ] at h5 h6
      linarith
  · have hyj := hyf.1 j hj
    have h1 := norm_update_sub_le h hj hi hij hxf hwx hyj.1 hyj.2
    have hw1 := hxf.update hj hyj.1 hyj.2
    have h2 := norm_sub_le_of_wall h hκ hj hw1 hyf
      (by rw [OnWall, Function.update_self]; exact hwy) (Function.update_self ..)
    have h3 := hsum (Function.update x j (y j)) fun μ _ ↦ by
      by_cases hμ : μ = j
      · subst hμ
        rw [Function.update_self, sub_self, abs_zero]
        exact dist_nonneg
      · rw [Function.update_of_ne hμ]
        exact hd μ
    have h4 : |(x j : ℝ) - y j| * κ ≤ dist x y * κ := mul_le_mul_of_nonneg_right (hd j) hκ
    have h5 := norm_sub_le_norm_sub_add_norm_sub (v x) (v (Function.update x j (y j))) (v y)
    rw [mul_comm (dist x y) κ] at h4
    linarith

/-- The part of the side of the cube, cut into `R` parts, that holds a coordinate. -/
def part (z : ι → ℤ) (L R : ℕ) (x : ι → ℤ) (i : ι) : Fin (R + 1) :=
  ⟨min ((x i - z i).toNat * R / L) R, Nat.lt_succ_of_le (min_le_right _ _)⟩

omit [DecidableEq ι] in
theorem abs_sub_le_of_part (hL : 0 < L) {R : ℕ} (hR : 0 < R) {y : ι → ℤ} (hx : InFace z L S x)
    (hy : InFace z L S y) {i : ι} (hi : i ∈ S) (h : part z L R x i = part z L R y i) :
    |(x i : ℝ) - y i| ≤ L / R := by
  have hxi := hx.1 i hi
  have hyi := hy.1 i hi
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxi.1)
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hyi.1)
  have ha' : a ≤ L := by omega
  have hc' : c ≤ L := by omega
  have hq : a * R / L = c * R / L := by
    have h1 := congrArg Fin.val h
    simp only [part, ha, hc, Int.toNat_natCast] at h1
    have h2 : a * R / L ≤ R := Nat.div_le_of_le_mul (Nat.mul_le_mul_right R ha')
    have h3 : c * R / L ≤ R := Nat.div_le_of_le_mul (Nat.mul_le_mul_right R hc')
    rwa [min_eq_left h2, min_eq_left h3] at h1
  have h1 := Nat.div_mul_le_self (a * R) L
  have h2 := Nat.div_mul_le_self (c * R) L
  have h3 := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self (a * R / L))
  have h4 := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self (c * R / L))
  rw [Nat.succ_mul] at h3 h4
  rw [hq] at h1 h3
  have h5 : a * R ≤ c * R + L := by omega
  have h6 : c * R ≤ a * R + L := by omega
  have h7 : (a : ℝ) * R ≤ c * R + L := by exact_mod_cast h5
  have h8 : (c : ℝ) * R ≤ a * R + L := by exact_mod_cast h6
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h9 : (x i : ℝ) - y i = a - c := by
    have : x i - y i = (a : ℤ) - c := by omega
    exact_mod_cast this
  rw [h9, le_div_iff₀ hR', ← abs_of_pos hR', ← abs_mul, abs_le]
  constructor <;> nlinarith

omit [DecidableEq ι] in
/-- A set of at most three axes is an axis and two more. -/
theorem exists_two_others (hS : S.card ≤ 3) {i : ι} (hi : i ∈ S) :
    ∃ a c : ι, ∀ j ∈ S, j = i ∨ j = a ∨ j = c := by
  classical
  have h1 : (S.erase i).card ≤ 2 := by
    rw [Finset.card_erase_of_mem hi]
    omega
  have h2 : ∀ a c : ι, S.erase i ⊆ {a, c} → ∀ j ∈ S, j = i ∨ j = a ∨ j = c := by
    intro a c h j hj
    by_cases hji : j = i
    · exact Or.inl hji
    · have h3 := h (Finset.mem_erase.mpr ⟨hji, hj⟩)
      rw [Finset.mem_insert, Finset.mem_singleton] at h3
      exact Or.inr h3
  rcases Nat.lt_or_ge (S.erase i).card 2 with h | h
  · rcases Nat.lt_or_ge (S.erase i).card 1 with h' | h'
    · refine ⟨i, i, h2 i i ?_⟩
      rw [Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h')]
      exact Finset.empty_subset _
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm (Nat.lt_succ_iff.mp h) h')
      refine ⟨a, a, h2 a a ?_⟩
      rw [ha]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  · obtain ⟨a, c, -, hac⟩ := Finset.card_eq_two.mp (le_antisymm h1 h)
    exact ⟨a, c, h2 a c (by rw [hac])⟩

theorem dist_next_le [Fintype ι] (x : ι → ℤ) (μ : ι) : dist x (next x μ) ≤ 1 := by
  refine (dist_pi_le_iff zero_le_one).mpr fun i ↦ ?_
  rw [Int.dist_eq]
  by_cases hi : i = μ
  · subst hi
    rw [next_self]
    push_cast
    rw [sub_add_cancel_left, abs_neg, abs_one]
  · rw [next_ne _ hi, sub_self, abs_zero]
    exact zero_le_one

/-- **(4) `exists_rim_extension`.** A MAP OF THE BOUNDARY OF A CUBE OF AT MOST THREE AXES INTO THE
THREE-SPHERE EXTENDS TO THE CUBE with a constant free of the side: if it changes by at most `M / L`
along each link, `L` the side, the extension changes by at most `C M / L`, `C` a function of a bound
of `M`. The boundary has at most two dimensions, so its image misses a ball of the sphere. -/
theorem exists_rim_extension [Finite ι] {M₀ : ℝ} (hM₀ : 0 ≤ M₀) : ∃ C : ℝ, 0 < C ∧
    ∀ (z : ι → ℤ) (L : ℕ) (S : Finset ι) (v : (ι → ℤ) → ℍ) (M : ℝ), 0 < L → S.card ≤ 3 →
      0 ≤ M → M ≤ M₀ → (∀ x, Rim z L S x → ‖v x‖ = 1) →
      (∀ x μ, RimLink z L S x μ → ‖v x - v (next x μ)‖ ≤ M / L) →
      (S.card ≤ 1 → ∀ x y, Rim z L S x → Rim z L S y → ‖v x - v y‖ ≤ M) →
      ∃ u : (ι → ℤ) → ℍ, (∀ x, ‖u x‖ = 1) ∧ (∀ x, Rim z L S x → u x = v x) ∧
        ∀ x μ, ‖u x - u (next x μ)‖ ≤ C * (M / L) := by
  have := Fintype.ofFinite ι
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 6 * (18 * M₀ + 3) ^ 2 < n := exists_nat_gt _
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by exact_mod_cast hn0 : 0 < n)
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℕ, 18 * n * M₀ < R ∧ (R : ℝ) ≤ 18 * n * M₀ + 1 :=
    ⟨⌊18 * n * M₀⌋₊ + 1, by exact_mod_cast Nat.lt_floor_add_one _, by
      push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ 18 * n * M₀)]⟩
  have hR0 : (0 : ℝ) < R := lt_of_le_of_lt (by positivity) hR1
  have hε : (0 : ℝ) < 1 / (6 * n) := by positivity
  refine ⟨12 / (1 / (6 * n)) ^ 2 * 5, by positivity, ?_⟩
  intro z L S v M hL hS hM hMM hv hl hone
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hκ : 0 ≤ M / L := by positivity
  -- the constant of Lipschitz
  have hlip : ∀ x ∈ {x | Rim z L S x}, ∀ y ∈ {x | Rim z L S x},
      ‖v x - v y‖ ≤ 5 * (M / L) * dist x y := by
    intro x hx y hy
    rcases Nat.lt_or_ge 1 S.card with hc | hc
    · refine (rim_dist_le hl hκ hc hx hy).trans ?_
      have h1 : (S.card : ℝ) ≤ 3 := by exact_mod_cast hS
      gcongr
      linarith
    · obtain ⟨hxf, i, hi, hwx⟩ := hx
      obtain ⟨hyf, j, hj, hwy⟩ := hy
      obtain rfl : i = j := Finset.card_le_one.mp hc i hi j hj
      by_cases hxy : x i = y i
      · have e : x = y := by
          funext t
          by_cases ht : t ∈ S
          · rw [Finset.card_le_one.mp hc t ht i hi, hxy]
          · rw [hxf.2 t ht, hyf.2 t ht]
        rw [e, sub_self, norm_zero]
        positivity
      · have h1 : (L : ℝ) ≤ dist x y := by
          have h2 := dist_le_pi_dist x y i
          rw [Int.dist_eq] at h2
          refine le_trans (le_of_eq ?_) h2
          rcases hwx with e1 | e1 <;> rcases hwy with e2 | e2
          · exact absurd (e1.trans e2.symm) hxy
          · rw [e1, e2, abs_sub_comm]
            push_cast
            rw [add_sub_cancel_left, Nat.abs_cast]
          · rw [e1, e2]
            push_cast
            rw [add_sub_cancel_left, Nat.abs_cast]
          · exact absurd (e1.trans e2.symm) hxy
        have h2 := hone hc x y ⟨hxf, i, hi, hwx⟩ ⟨hyf, i, hi, hwy⟩
        calc ‖v x - v y‖ ≤ M := h2
          _ = 1 * (M / L) * L := by rw [one_mul, div_mul_cancel₀ _ hL'.ne']
          _ ≤ 5 * (M / L) * dist x y := by gcongr; norm_num
  -- the image misses a ball
  choose i₀ hi₀ hw₀ using fun x : {x // Rim z L S x} ↦ x.2.2
  choose a₀ c₀ hac using fun i : {i // i ∈ S} ↦ exists_two_others hS i.2
  have hR0' : 0 < R := by exact_mod_cast hR0
  obtain ⟨q, hq, hmiss⟩ := exists_missed (X := {x // Rim z L S x}) (E := Set.univ)
    (v := fun x ↦ v x.1) (J := S × Bool × Fin (R + 1) × Fin (R + 1)) hε (n := n)
    (by rw [mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)])
    (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_coe]
      have h1 : (S.card : ℝ) ≤ 3 := by exact_mod_cast hS
      have h2 : (R : ℝ) + 1 ≤ n * (18 * M₀ + 3) := by nlinarith
      have h3 : ((R : ℝ) + 1) ^ 2 ≤ (n * (18 * M₀ + 3)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      have h4 : (S.card : ℝ) * (2 * ((R + 1) * (R + 1))) < n ^ 3 := by
        calc (S.card : ℝ) * (2 * ((R + 1) * (R + 1))) ≤ 3 * (2 * ((R + 1) * (R + 1))) := by gcongr
          _ = 6 * ((R : ℝ) + 1) ^ 2 := by ring
          _ ≤ 6 * (n * (18 * M₀ + 3)) ^ 2 := by linarith
          _ = n ^ 2 * (6 * (18 * M₀ + 3) ^ 2) := by ring
          _ < n ^ 2 * n := mul_lt_mul_of_pos_left hn (by positivity)
          _ = n ^ 3 := by ring
      exact_mod_cast h4)
    (fun x ↦ (⟨i₀ x, hi₀ x⟩, decide (x.1 (i₀ x) = z (i₀ x)),
      part z L R x.1 (a₀ ⟨i₀ x, hi₀ x⟩), part z L R x.1 (c₀ ⟨i₀ x, hi₀ x⟩)))
    (by
      intro x _ y _ hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      obtain ⟨h2, h3⟩ := Prod.mk.inj h2
      obtain ⟨h3, h4⟩ := Prod.mk.inj h3
      have hii : i₀ x = i₀ y := congrArg Subtype.val h1
      have hsame : x.1 (i₀ x) = y.1 (i₀ x) := by
        have h5 := hw₀ x
        have h6 := hw₀ y
        rw [← hii] at h2 h6
        have h7 := decide_eq_decide.mp h2
        rcases h5 with h5 | h5
        · rw [h5, h7.mp h5]
        · rcases h6 with h6 | h6
          · rw [h6, h7.mpr h6]
          · rw [h5, h6]
      rw [← h1] at h3 h4
      have hpt : ∀ μ ∈ S, |(x.1 μ : ℝ) - y.1 μ| ≤ L / R := by
        intro μ hμ
        rcases hac ⟨i₀ x, hi₀ x⟩ μ hμ with e | e | e
        · rw [e]
          change |(x.1 (i₀ x) : ℝ) - y.1 (i₀ x)| ≤ L / R
          rw [hsame, sub_self, abs_zero]
          positivity
        · exact abs_sub_le_of_part hL hR0' x.2.1 y.2.1 hμ (by rw [e]; exact h3)
        · exact abs_sub_le_of_part hL hR0' x.2.1 y.2.1 hμ (by rw [e]; exact h4)
      have h5 := norm_sub_le_of_wall hl hκ (hi₀ x) x.2.1 y.2.1 (hw₀ x) hsame
      have h6 := Finset.sum_le_card_nsmul S _ _ hpt
      rw [nsmul_eq_mul] at h6
      have h7 : (S.card : ℝ) ≤ 3 := by exact_mod_cast hS
      calc ‖v x.1 - v y.1‖ ≤ (∑ μ ∈ S, |(x.1 μ : ℝ) - y.1 μ|) * (M / L) := h5
        _ ≤ (3 * (L / R)) * (M / L) := by
            refine mul_le_mul_of_nonneg_right (h6.trans ?_) hκ
            gcongr
        _ = 3 * M / R := by
            field_simp
        _ ≤ 1 / (6 * n) := by
            rw [div_le_div_iff₀ hR0 (by positivity)]
            nlinarith)
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_extension (E := {x | Rim z L S x}) hv hq hε
    (K := 5 * (M / L)) (by positivity) (fun x hx ↦ hmiss ⟨x, hx⟩ trivial) hlip
  refine ⟨u, hu1, hu2, fun x μ ↦ (hu3 x (next x μ)).trans ?_⟩
  calc 12 / (1 / (6 * (n : ℝ))) ^ 2 * (5 * (M / L)) * dist x (next x μ)
      ≤ 12 / (1 / (6 * (n : ℝ))) ^ 2 * (5 * (M / L)) * 1 := by
        gcongr
        exact dist_next_le x μ
    _ = 12 / (1 / (6 * (n : ℝ))) ^ 2 * 5 * (M / L) := by ring

/-! ### 5. A gauge on the boundary of a cube -/

theorem ne_zero_of_norm_one {q : ℍ} (h : ‖q‖ = 1) : q ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)

/-- Two gauges in which one link is near the unit differ by little along the link. -/
theorem norm_quot_sub_le {a a' c c' : ℍ} (β : ℍ) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) :
    ‖a * c⁻¹ - a' * c'⁻¹‖ ≤ ‖a * β - a'‖ + ‖c * β - c'‖ := by
  have h0 := ne_zero_of_norm_one hc
  have h0' := ne_zero_of_norm_one hc'
  have e1 : a * c⁻¹ * (c * β - c') = a * β - a * c⁻¹ * c' := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel_right₀ h0]
  have e : a * c⁻¹ - a' * c'⁻¹ = ((a * β - a') - a * c⁻¹ * (c * β - c')) * c'⁻¹ := by
    rw [e1, sub_sub_sub_cancel_left, sub_mul, mul_inv_cancel_right₀ h0']
  rw [e, norm_mul, norm_inv, hc', inv_one, mul_one]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, ha, norm_inv, hc, inv_one, one_mul, one_mul]

theorem norm_run_gauge_le (hb : UnitField b) {i : ι} (y : ι → ℤ) {δ : ℝ} (n : ℕ)
    (h : ∀ s < n, ‖g (up y i s) * b (up y i s) i - g (up y i (s + 1))‖ ≤ δ) :
    ‖g y * run b y i n - g (up y i n)‖ ≤ n * δ := by
  induction n with
  | zero => rw [run_zero, up_zero, mul_one, sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    have h1 := ih fun s hs ↦ h s (hs.trans n.lt_succ_self)
    have h2 := h n n.lt_succ_self
    have e : g y * run b y i (n + 1) - g (up y i (n + 1)) =
        (g y * run b y i n - g (up y i n)) * b (up y i n) i +
          (g (up y i n) * b (up y i n) i - g (up y i (n + 1))) := by
      rw [run_succ]
      noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hb, mul_one]
    push_cast
    linarith

/-- The bottom gauge carried up is good on the bottom and on the sides of the cube. -/
theorem carried_rim_le (hb : UnitField b) (hg : ∀ x, ‖g x‖ = 1) (hk : k ∈ S) {φ : ℝ} (hφ : 0 ≤ φ)
    (hp : ∀ x μ ν, RimPlaq z L S x μ ν → defect b x μ ν ≤ φ)
    (hl : ∀ x μ, LinkIn z L (S.erase k) x μ →
      ‖g x * b x μ - g (next x μ)‖ ≤ (S.erase k).card * (L * φ))
    (hμ : μ ≠ k) (h : RimLink z L S x μ)
    (hw : x k = z k ∨ ∃ i ∈ S, i ≠ μ ∧ i ≠ k ∧ OnWall z L x i) :
    ‖carried b g k (z k) x * b x μ - carried b g k (z k) (next x μ)‖ ≤
      ((S.erase k).card + 1) * (L * φ) := by
  obtain ⟨hin, -⟩ := h
  have hxk := hin.site.1 k hk
  have hy : InFace z L (S.erase k) (Function.update x k (z k)) := by
    have := (inFace_erase_iff (x := Function.update x k (z k)) hk le_rfl (by omega)).mpr
      ⟨hin.site.update hk le_rfl (by omega), Function.update_self ..⟩
    rwa [Function.update_eq_self] at this
  have hyμ : Function.update x k (z k) μ = x μ := Function.update_of_ne hμ _ _
  have h1 := hl _ μ ⟨Finset.mem_erase.mpr ⟨hμ, hin.axis⟩, hy, by rw [hyμ]; exact hin.room⟩
  have h2 := carried_side (φ := φ) hb hg hμ hxk.1 fun s hs ↦ by
    have hs' : (s : ℤ) < x k - z k := by omega
    obtain ⟨i, hi, hiμ, hik, hwi⟩ : ∃ i ∈ S, i ≠ μ ∧ i ≠ k ∧ OnWall z L x i :=
      hw.resolve_left fun h' ↦ by omega
    refine hp _ k μ ⟨⟨hk, hin.axis, hμ.symm, ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, ?_, ?_⟩,
      i, hi, hik, hiμ, ?_⟩
    · by_cases hjk : j = k
      · subst hjk
        rw [up_self, Function.update_self]
        omega
      · rw [up_ne _ _ hjk, Function.update_of_ne hjk]
        exact hin.site.1 j hj
    · have hjk : j ≠ k := fun h' ↦ hj (h' ▸ hk)
      rw [up_ne _ _ hjk, Function.update_of_ne hjk]
      exact hin.site.2 j hj
    · rw [up_self, Function.update_self]
      omega
    · rw [up_ne _ _ hμ, hyμ]
      exact hin.room
    · rw [OnWall, up_ne _ _ hik, Function.update_of_ne hik]
      exact hwi
  have h3 : ((x k - z k).toNat : ℝ) ≤ L := by
    exact_mod_cast (by omega : (x k - z k).toNat ≤ L)
  have h4 := mul_le_mul_of_nonneg_right h3 hφ
  linarith

/-- **(5) `exists_rim_gauge`.** A GAUGE ON THE BOUNDARY OF A CUBE of two, three or four axes of the
side `L`: if the plaquettes of the boundary are within `η / L²` of the unit, and for two axes the
product round the square within `η`, there is a gauge in which every link of the boundary is within
`C η / L` of the unit, `C` a function of a bound of `η`. The bottom and the sides have one gauge,
the top has another, and their quotient on the boundary of the top extends to the top. -/
theorem exists_rim_gauge [Finite ι] {η₀ : ℝ} (hη₀ : 0 ≤ η₀) : ∃ C : ℝ, 0 < C ∧
    ∀ (b : (ι → ℤ) → ι → ℍ) (z : ι → ℤ) (L : ℕ) (S : Finset ι) (η : ℝ), UnitField b → 0 < L →
      2 ≤ S.card → S.card ≤ 4 → 0 ≤ η → η ≤ η₀ →
      (∀ x μ ν, RimPlaq z L S x μ ν → defect b x μ ν ≤ η / L ^ 2) →
      (S.card = 2 → ∀ i ∈ S, ∀ k ∈ S, i ≠ k →
        ‖run b z k L * run b (up z k L) i L - run b z i L * run b (up z i L) k L‖ ≤ η) →
      ∃ g : (ι → ℤ) → ℍ, (∀ x, ‖g x‖ = 1) ∧
        ∀ x μ, RimLink z L S x μ → ‖g x * b x μ - g (next x μ)‖ ≤ C * (η / L) := by
  obtain ⟨C', hC', hext⟩ := exists_rim_extension (ι := ι) (M₀ := 7 * η₀) (by positivity)
  refine ⟨4 + C' * 7, by positivity, ?_⟩
  intro b z L S η hb hL h2 h4 hη hηη hp hsq
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨k, hk⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hφ : 0 ≤ η / (L : ℝ) ^ 2 := by positivity
  have hLφ : (L : ℝ) * (η / (L : ℝ) ^ 2) = η / L := by
    field_simp
  have hηL : 0 ≤ η / (L : ℝ) := by positivity
  have hcard : (S.erase k).card + 1 = S.card := Finset.card_erase_add_one hk
  have hc3 : ((S.erase k).card : ℝ) ≤ 3 := by exact_mod_cast (by omega : (S.erase k).card ≤ 3)
  have hzk : z k ≤ z k + (L : ℤ) := by omega
  -- the bottom
  have hbot : ∀ {x : ι → ℤ}, InFace z L (S.erase k) x ↔ InFace z L S x ∧ x k = z k := by
    intro x
    have := inFace_erase_iff (x := x) hk (le_refl (z k)) hzk
    rwa [Function.update_eq_self] at this
  have htop : ∀ {x : ι → ℤ}, InFace (Function.update z k (z k + L)) L (S.erase k) x ↔
      InFace z L S x ∧ x k = z k + L := inFace_erase_iff hk hzk le_rfl
  obtain ⟨g₀, hg₀, hl₀⟩ := exists_comb hb hφ L (S.erase k) z fun x μ ν h ↦
    hp x μ ν ⟨⟨Finset.mem_of_mem_erase h.left, Finset.mem_of_mem_erase h.right, h.ne,
      (hbot.mp h.site).1, h.room_left, h.room_right⟩, k, hk,
      (Finset.ne_of_mem_erase h.left).symm, (Finset.ne_of_mem_erase h.right).symm,
      Or.inl (hbot.mp h.site).2⟩
  -- the top
  have hzμ : ∀ {μ : ι}, μ ≠ k → Function.update z k (z k + (L : ℤ)) μ = z μ := fun h ↦
    Function.update_of_ne h _ _
  obtain ⟨g₂, hg₂, hl₂⟩ := exists_comb hb hφ L (S.erase k) (Function.update z k (z k + L))
    fun x μ ν h ↦ hp x μ ν ⟨⟨Finset.mem_of_mem_erase h.left, Finset.mem_of_mem_erase h.right, h.ne,
      (htop.mp h.site).1, (hzμ (Finset.ne_of_mem_erase h.left)) ▸ h.room_left,
      (hzμ (Finset.ne_of_mem_erase h.right)) ▸ h.room_right⟩, k, hk,
      (Finset.ne_of_mem_erase h.left).symm, (Finset.ne_of_mem_erase h.right).symm,
      Or.inr (htop.mp h.site).2⟩
  have hg₁ := norm_carried hb hg₀ k (z k)
  have hlink₁ : ∀ x μ, μ ≠ k → RimLink z L S x μ →
      (x k = z k ∨ ∃ i ∈ S, i ≠ μ ∧ i ≠ k ∧ OnWall z L x i) →
      ‖carried b g₀ k (z k) x * b x μ - carried b g₀ k (z k) (next x μ)‖ ≤ 4 * (η / L) := by
    intro x μ hμ h hw
    refine (carried_rim_le hb hg₀ hk hφ hp hl₀ hμ h hw).trans ?_
    rw [hLφ]
    gcongr
    linarith
  have hlink₂ : ∀ x μ, LinkIn (Function.update z k (z k + L)) L (S.erase k) x μ →
      ‖g₂ x * b x μ - g₂ (next x μ)‖ ≤ 3 * (η / L) := by
    intro x μ h
    refine (hl₂ x μ h).trans ?_
    rw [hLφ]
    gcongr
  -- the quotient on the boundary of the top
  have hside : ∀ {x : ι → ℤ} {μ : ι}, RimLink (Function.update z k (z k + L)) L (S.erase k) x μ →
      μ ≠ k ∧ RimLink z L S x μ ∧ ∃ i ∈ S, i ≠ μ ∧ i ≠ k ∧ OnWall z L x i := by
    rintro x μ ⟨h, i, hi, hiμ, hwi⟩
    have hμk := Finset.ne_of_mem_erase h.axis
    have hik := Finset.ne_of_mem_erase hi
    have hwi' : OnWall z L x i := by
      rw [OnWall, hzμ hik] at hwi
      exact hwi
    exact ⟨hμk, ⟨⟨Finset.mem_of_mem_erase h.axis, (htop.mp h.site).1, (hzμ hμk) ▸ h.room⟩,
      i, Finset.mem_of_mem_erase hi, hiμ, hwi'⟩, i, Finset.mem_of_mem_erase hi, hiμ, hik, hwi'⟩
  obtain ⟨u, hu1, hu2, hu3⟩ := hext (Function.update z k (z k + L)) L (S.erase k)
    (fun x ↦ carried b g₀ k (z k) x * (g₂ x)⁻¹) (7 * η) hL (by omega) (by positivity)
    (by linarith)
    (fun x _ ↦ by rw [norm_mul, hg₁, norm_inv, hg₂, inv_one, one_mul])
    (fun x μ h ↦ by
      obtain ⟨hμk, hr, hw⟩ := hside h
      refine (norm_quot_sub_le (b x μ) (hg₁ x) (hg₂ x) (hg₂ _)).trans ?_
      have h5 := hlink₁ x μ hμk hr (Or.inr hw)
      have h6 := hlink₂ x μ h.1
      have h7 : 7 * η / (L : ℝ) = 7 * (η / L) := by ring
      rw [h7]
      linarith)
    (by
      intro hc1 x y hx hy
      have hS2 : S.card = 2 := by omega
      obtain ⟨i, hi⟩ : (S.erase k).Nonempty := Finset.card_pos.mp (by omega)
      have hik := Finset.ne_of_mem_erase hi
      have honly : ∀ t, t ≠ i → t ≠ k → t ∉ S := fun t ht htk h' ↦
        ht (Finset.card_le_one.mp hc1 t (Finset.mem_erase.mpr ⟨htk, h'⟩) i hi)
      -- the two corners
      have hcorner : ∀ x, Rim (Function.update z k (z k + L)) L (S.erase k) x →
          x = up z k L ∨ x = up (up z k L) i L := by
        rintro x ⟨hxf, j, hj, hwj⟩
        obtain rfl : j = i := Finset.card_le_one.mp hc1 j hj i hi
        obtain ⟨hxf', hxk⟩ := htop.mp hxf
        rw [OnWall, hzμ hik] at hwj
        rcases hwj with h | h
        · left
          funext t
          by_cases htk : t = k
          · subst htk
            rw [up_self, hxk]
          · rw [up_ne _ _ htk]
            by_cases hti : t = j
            · rw [hti, h]
            · exact hxf'.2 t (honly t hti htk)
        · right
          funext t
          by_cases hti : t = j
          · subst hti
            rw [up_self, up_ne _ _ hik, h]
          · rw [up_ne _ _ hti]
            by_cases htk : t = k
            · subst htk
              rw [up_self, hxk]
            · rw [up_ne _ _ htk]
              exact hxf'.2 t (honly t hti htk)
      -- the runs along the bottom and along the top
      have hr₀ : ‖g₀ z * run b z i L - g₀ (up z i L)‖ ≤ η := by
        have h5 := norm_run_gauge_le (g := g₀) hb (i := i) z (δ := η / L) L fun s hs ↦ by
          have h6 := hl₀ (up z i s) i ⟨hi, hbot.mpr ⟨⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, ?_⟩, ?_⟩
          · rw [hLφ, next_up_self] at h6
            refine h6.trans ?_
            have h7 : ((S.erase k).card : ℝ) ≤ 1 := by exact_mod_cast hc1
            calc ((S.erase k).card : ℝ) * (η / L) ≤ 1 * (η / L) := by gcongr
              _ = η / L := one_mul _
          · by_cases hti : t = i
            · subst hti
              rw [up_self]
              omega
            · rw [up_ne _ _ hti]
              omega
          · rw [up_ne _ _ (ne_of_mem_of_not_mem (Finset.mem_of_mem_erase hi) ht).symm]
          · rw [up_ne _ _ hik.symm]
          · rw [up_self]
            omega
        rwa [mul_div_cancel₀ _ hL'.ne'] at h5
      have hr₂ : ‖g₂ (up z k L) * run b (up z k L) i L - g₂ (up (up z k L) i L)‖ ≤ η := by
        have h5 := norm_run_gauge_le (g := g₂) hb (i := i) (up z k L) (δ := η / L) L fun s hs ↦ by
          have h6 := hl₂ (up (up z k L) i s) i
            ⟨hi, htop.mpr ⟨⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, ?_⟩, ?_⟩
          · rw [hLφ, next_up_self] at h6
            refine h6.trans ?_
            have h7 : ((S.erase k).card : ℝ) ≤ 1 := by exact_mod_cast hc1
            calc ((S.erase k).card : ℝ) * (η / L) ≤ 1 * (η / L) := by gcongr
              _ = η / L := one_mul _
          · by_cases hti : t = i
            · subst hti
              rw [up_self, up_ne _ _ hik]
              omega
            · rw [up_ne _ _ hti]
              by_cases htk : t = k
              · subst htk
                rw [up_self]
                omega
              · rw [up_ne _ _ htk]
                omega
          · rw [up_ne _ _ (ne_of_mem_of_not_mem (Finset.mem_of_mem_erase hi) ht).symm,
              up_ne _ _ (ne_of_mem_of_not_mem hk ht).symm]
          · rw [up_ne _ _ hik.symm, up_self]
          · rw [up_self, up_ne _ _ hik, hzμ hik]
            omega
        rwa [mul_div_cancel₀ _ hL'.ne'] at h5
      have hcar₀ : carried b g₀ k (z k) (up z k L) = g₀ z * run b z k L := by
        have e1 : Function.update (up z k L) k (z k) = z := by
          funext t
          by_cases ht : t = k
          · subst ht
            rw [Function.update_self]
          · rw [Function.update_of_ne ht, up_ne _ _ ht]
        have e2 : (up z k L k - z k).toNat = L := by
          rw [up_self]
          omega
        rw [carried, e1, e2]
      have hcar₁ : carried b g₀ k (z k) (up (up z k L) i L) =
          g₀ (up z i L) * run b (up z i L) k L := by
        have e1 : Function.update (up (up z k L) i L) k (z k) = up z i L := by
          funext t
          by_cases ht : t = k
          · subst ht
            rw [Function.update_self, up_ne _ _ hik.symm]
          · rw [Function.update_of_ne ht]
            by_cases hti : t = i
            · subst hti
              rw [up_self, up_self, up_ne _ _ ht]
            · rw [up_ne _ _ hti, up_ne _ _ hti, up_ne _ _ ht]
        have e2 : (up (up z k L) i L k - z k).toNat = L := by
          rw [up_ne _ _ hik.symm, up_self]
          omega
        rw [carried, e1, e2]
      have hpair : ‖carried b g₀ k (z k) (up z k L) * (g₂ (up z k L))⁻¹ -
          carried b g₀ k (z k) (up (up z k L) i L) * (g₂ (up (up z k L) i L))⁻¹‖ ≤ 7 * η := by
        refine (norm_quot_sub_le (run b (up z k L) i L) (hg₁ _) (hg₂ _) (hg₂ _)).trans ?_
        have h5 := hsq hS2 i (Finset.mem_of_mem_erase hi) k hk hik
        have h6 : ‖carried b g₀ k (z k) (up z k L) * run b (up z k L) i L -
            carried b g₀ k (z k) (up (up z k L) i L)‖ ≤ 2 * η := by
          have e : g₀ z * run b z k L * run b (up z k L) i L -
              g₀ (up z i L) * run b (up z i L) k L =
              g₀ z * (run b z k L * run b (up z k L) i L - run b z i L * run b (up z i L) k L) +
                (g₀ z * run b z i L - g₀ (up z i L)) * run b (up z i L) k L := by
            noncomm_ring
          rw [hcar₀, hcar₁, e]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, hg₀, one_mul, norm_mul, norm_run hb, mul_one]
          linarith
        linarith
      rcases hcorner x hx with rfl | rfl <;> rcases hcorner y hy with rfl | rfl
      · rw [sub_self, norm_zero]
        positivity
      · exact hpair
      · rw [norm_sub_rev]
        exact hpair
      · rw [sub_self, norm_zero]
        positivity)
  -- the gauge
  refine ⟨fun x ↦ if x k = z k + L then u x * g₂ x else carried b g₀ k (z k) x, fun x ↦ ?_,
    fun x μ h ↦ ?_⟩
  · beta_reduce
    split_ifs
    · rw [norm_mul, hu1, hg₂, one_mul]
    · exact hg₁ x
  · have hCη : 0 ≤ C' * (7 * η / L) := by positivity
    have hsum : (4 + C' * 7) * (η / L) = 4 * (η / L) + C' * (7 * η / L) := by ring
    beta_reduce
    rw [hsum]
    by_cases hμ : μ = k
    · subst hμ
      have hxk : x μ ≠ z μ + L := h.1.room.ne
      have hx1 := (h.1.site.1 μ hk).1
      rw [ite_eq_right hxk]
      have e : (if next x μ μ = z μ + (L : ℤ) then u (next x μ) * g₂ (next x μ)
          else carried b g₀ μ (z μ) (next x μ)) = carried b g₀ μ (z μ) (next x μ) := by
        split_ifs with hc
        · obtain ⟨hin, i, hi, hiμ, hwi⟩ := h
          have hr : Rim (Function.update z μ (z μ + L)) L (S.erase μ) (next x μ) :=
            ⟨htop.mpr ⟨hin.site.next hk hin.room, hc⟩, i, Finset.mem_erase.mpr ⟨hiμ, hi⟩, by
              rw [OnWall, hzμ hiμ, next_ne _ hiμ]
              exact hwi⟩
          rw [hu2 _ hr, inv_mul_cancel_right₀ (ne_zero_of_norm_one (hg₂ _))]
        · rfl
      rw [e, carried_axis hx1, sub_self, norm_zero]
      positivity
    · rw [next_ne _ (Ne.symm hμ)]
      split_ifs with hc
      · have hin : LinkIn (Function.update z k (z k + L)) L (S.erase k) x μ :=
          ⟨Finset.mem_erase.mpr ⟨hμ, h.1.axis⟩, htop.mpr ⟨h.1.site, hc⟩, by
            rw [hzμ hμ]
            exact h.1.room⟩
        have h5 := hlink₂ x μ hin
        have h6 := hu3 x μ
        have e : u x * g₂ x * b x μ - u (next x μ) * g₂ (next x μ) =
            u x * (g₂ x * b x μ - g₂ (next x μ)) + (u x - u (next x μ)) * g₂ (next x μ) := by
          noncomm_ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, hu1, one_mul, norm_mul, hg₂, mul_one]
        linarith
      · have h5 := hlink₁ x μ hμ h (by
          obtain ⟨-, i, hi, hiμ, hwi⟩ := h
          by_cases hik : i = k
          · subst hik
            exact Or.inl (hwi.resolve_right hc)
          · exact Or.inr ⟨i, hi, hiμ, hik, hwi⟩)
        linarith

/-! ### 6. A form on the boundary of a cube extends to the cube -/

/-- **(6) `curl`.** The sum of a form on the links round a plaquette. -/
def curl (a : (ι → ℤ) → ι → ℍ) (x : ι → ℤ) (μ ν : ι) : ℍ :=
  a x μ + a (next x μ) ν - a x ν - a (next x ν) μ

theorem curl_swap (a : (ι → ℤ) → ι → ℍ) (x : ι → ℤ) (μ ν : ι) : curl a x μ ν = -curl a x ν μ := by
  rw [curl, curl]
  abel

theorem curl_add (a c : (ι → ℤ) → ι → ℍ) (x : ι → ℤ) (μ ν : ι) :
    curl (fun x μ ↦ a x μ + c x μ) x μ ν = curl a x μ ν + curl c x μ ν := by
  rw [curl, curl, curl]
  abel

theorem curl_sub (a c : (ι → ℤ) → ι → ℍ) (x : ι → ℤ) (μ ν : ι) :
    curl (fun x μ ↦ a x μ - c x μ) x μ ν = curl a x μ ν - curl c x μ ν := by
  rw [curl, curl, curl]
  abel

/-- The place of a site between the two walls across the axis `i`, from zero to one. -/
def height (z : ι → ℤ) (L : ℕ) (i : ι) (x : ι → ℤ) : ℝ := ((x i - z i : ℤ) : ℝ) / L

/-- **(6) `blend`.** A form on the two walls across the axis `i`, joined by straight lines; it has
no part along the axis `i`. -/
def blend (r : (ι → ℤ) → ι → ℍ) (z : ι → ℤ) (L : ℕ) (i : ι) (x : ι → ℤ) (μ : ι) : ℍ :=
  if μ = i then 0 else (1 - height z L i x) • r (Function.update x i (z i)) μ +
    height z L i x • r (Function.update x i (z i + L)) μ

omit [DecidableEq ι] in
theorem height_mem (hL : 0 < L) {i : ι} (hi : i ∈ S) (hx : InFace z L S x) :
    0 ≤ height z L i x ∧ height z L i x ≤ 1 := by
  have h := hx.1 i hi
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : (0 : ℝ) ≤ ((x i - z i : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ x i - z i)
  have h2 : ((x i - z i : ℤ) : ℝ) ≤ L := by exact_mod_cast (by omega : x i - z i ≤ (L : ℤ))
  exact ⟨by unfold height; positivity, (div_le_one hL').mpr h2⟩

theorem norm_combo_le {s B : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {p q : ℍ} (hp : ‖p‖ ≤ B) (hq : ‖q‖ ≤ B) :
    ‖(1 - s) • p + s • q‖ ≤ B := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sub_nonneg.mpr h1)]
  nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h1), mul_le_mul_of_nonneg_left hq h0]

/-- The curl of the joined form in a plane without the axis `i`. -/
theorem curl_blend (r : (ι → ℤ) → ι → ℍ) (z : ι → ℤ) (L : ℕ) {i : ι} (x : ι → ℤ) (hμ : μ ≠ i)
    (hν : ν ≠ i) : curl (blend r z L i) x μ ν =
      (1 - height z L i x) • curl r (Function.update x i (z i)) μ ν +
        height z L i x • curl r (Function.update x i (z i + L)) μ ν := by
  have h1 : ∀ t, t ≠ i → height z L i (next x t) = height z L i x := fun t ht ↦ by
    rw [height, height, next_ne _ ht.symm]
  rw [curl, curl, curl]
  simp only [blend, ite_eq_right hμ, ite_eq_right hν, h1 μ hμ, h1 ν hν, update_next _ hμ,
    update_next _ hν, smul_sub, smul_add]
  abel

/-- The curl of the joined form in a plane with the axis `i`. -/
theorem curl_blend_axis (r : (ι → ℤ) → ι → ℍ) (z : ι → ℤ) (L : ℕ) {i : ι} (x : ι → ℤ)
    (hν : ν ≠ i) : curl (blend r z L i) x i ν =
      (1 / (L : ℝ)) • (r (Function.update x i (z i + L)) ν - r (Function.update x i (z i)) ν) := by
  have h1 : height z L i (next x i) = height z L i x + 1 / L := by
    rw [height, height, next_self, ← add_div]
    push_cast
    ring_nf
  rw [curl]
  simp only [blend, ite_eq_right hν, ite_true, h1, update_next_self]
  rw [zero_add, sub_zero, smul_sub, add_smul, sub_smul, sub_smul, add_smul, one_smul]
  abel

/-- **(6) `exists_form`.** A FORM ON THE BOUNDARY OF A CUBE EXTENDS TO THE CUBE: if the form is at
most `α` and its curl at most `β` on the boundary, the extension is at most `5 ^ n α` and its curl
at most `5 ^ n (β + α / L)`, `n` the number of the axes that are used. The walls are treated one
pair after the other. -/
theorem exists_form (hL : 0 < L) {a : (ι → ℤ) → ι → ℍ} (ha : ∀ x μ, (a x μ).re = 0) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h1 : ∀ x μ, RimLink z L S x μ → ‖a x μ‖ ≤ α)
    (h2 : ∀ x μ ν, RimPlaq z L S x μ ν → ‖curl a x μ ν‖ ≤ β) (T : Finset ι) : T ⊆ S →
    ∃ A : (ι → ℤ) → ι → ℍ, (∀ x μ, (A x μ).re = 0) ∧
      (∀ x μ, LinkIn z L S x μ → (∃ i ∈ T, i ≠ μ ∧ OnWall z L x i) → A x μ = a x μ) ∧
      (∀ x μ, LinkIn z L S x μ → ‖A x μ‖ ≤ 5 ^ T.card * α) ∧
      ∀ x μ ν, PlaqIn z L S x μ ν → ‖curl A x μ ν‖ ≤ 5 ^ T.card * (β + α / L) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ _ ↦ 0, fun _ _ ↦ rfl, fun x μ _ ⟨i, hi, _⟩ ↦ absurd hi (Finset.notMem_empty i),
      fun x μ _ ↦ ?_, fun x μ ν _ ↦ ?_⟩
    · rw [norm_zero]
      positivity
    · rw [curl, add_zero, sub_zero, sub_zero, norm_zero]
      positivity
  | insert i T hiT ih =>
    intro hT
    have hi : i ∈ S := hT (Finset.mem_insert_self i T)
    obtain ⟨A, hA0, hA1, hA2, hA3⟩ := ih fun j hj ↦ hT (Finset.mem_insert_of_mem hj)
    have hc1 : (1 : ℝ) ≤ 5 ^ T.card := one_le_pow₀ (by norm_num)
    have hcard : (5 : ℝ) ^ (insert i T).card = 5 * 5 ^ T.card := by
      rw [Finset.card_insert_of_notMem hiT, pow_succ]
      ring
    set c : ℝ := 5 ^ T.card with hc
    set r : (ι → ℤ) → ι → ℍ := fun x μ ↦ a x μ - A x μ with hr
    -- a link moved to a wall across `i`
    have hmove : ∀ {x μ} {t : ℤ}, LinkIn z L S x μ → μ ≠ i → (t = z i ∨ t = z i + L) →
        LinkIn z L S (Function.update x i t) μ ∧ OnWall z L (Function.update x i t) i := by
      intro x μ t h hμ ht
      refine ⟨⟨h.axis, h.site.update hi (by omega) (by omega), ?_⟩, ?_⟩
      · rw [Function.update_of_ne hμ]
        exact h.room
      · rw [OnWall, Function.update_self]
        exact ht
    have hr1 : ∀ {x μ} {t : ℤ}, LinkIn z L S x μ → μ ≠ i → (t = z i ∨ t = z i + L) →
        ‖r (Function.update x i t) μ‖ ≤ (1 + c) * α := by
      intro x μ t h hμ ht
      obtain ⟨h3, h4⟩ := hmove h hμ ht
      refine (norm_sub_le _ _).trans ?_
      have h5 := h1 _ _ ⟨h3, i, hi, hμ.symm, h4⟩
      have h6 := hA2 _ _ h3
      linarith
    have hr2 : ∀ {x μ ν} {t : ℤ}, PlaqIn z L S x μ ν → μ ≠ i → ν ≠ i → (t = z i ∨ t = z i + L) →
        ‖curl r (Function.update x i t) μ ν‖ ≤ (1 + c) * (β + α / L) := by
      intro x μ ν t h hμ hν ht
      have h3 : PlaqIn z L S (Function.update x i t) μ ν := by
        refine ⟨h.left, h.right, h.ne, h.site.update hi (by omega) (by omega), ?_, ?_⟩
        · rw [Function.update_of_ne hμ]
          exact h.room_left
        · rw [Function.update_of_ne hν]
          exact h.room_right
      have h4 : OnWall z L (Function.update x i t) i := by
        rw [OnWall, Function.update_self]
        exact ht
      rw [hr, curl_sub]
      refine (norm_sub_le _ _).trans ?_
      have h5 := h2 _ _ _ ⟨h3, i, hi, hμ.symm, hν.symm, h4⟩
      have h6 := hA3 _ _ _ h3
      have h7 : 0 ≤ α / L := by positivity
      linarith
    have hs := fun x (hx : InFace z L S x) ↦ height_mem hL hi hx
    refine ⟨fun x μ ↦ A x μ + blend r z L i x μ, fun x μ ↦ ?_, fun x μ h hw ↦ ?_, fun x μ h ↦ ?_,
      fun x μ ν h ↦ ?_⟩
    · beta_reduce
      rw [Quaternion.re_add, hA0, blend]
      split_ifs
      · rw [Quaternion.re_zero, add_zero]
      · simp [hr, ha, hA0]
    · beta_reduce
      by_cases hμ : μ = i
      · obtain ⟨j, hj, hjμ, hwj⟩ := hw
        have hjT : j ∈ T := (Finset.mem_insert.mp hj).resolve_left fun h' ↦ hjμ (h'.trans hμ.symm)
        rw [blend, ite_eq_left hμ, add_zero]
        exact hA1 x μ h ⟨j, hjT, hjμ, hwj⟩
      · rw [blend, ite_eq_right hμ]
        obtain ⟨j, hj, hjμ, hwj⟩ := hw
        rcases Finset.mem_insert.mp hj with hji | hjT
        · subst hji
          rcases hwj with e | e
          · have e1 : Function.update x j (z j) = x := by rw [← e, Function.update_eq_self]
            have e2 : height z L j x = 0 := by rw [height, e, sub_self, Int.cast_zero, zero_div]
            rw [e1, e2, sub_zero, one_smul, zero_smul, add_zero, hr]
            exact add_sub_cancel _ _
          · have e1 : Function.update x j (z j + L) = x := by rw [← e, Function.update_eq_self]
            have e2 : height z L j x = 1 := by
              rw [height, e, add_sub_cancel_left, Int.cast_natCast, div_self hL'.ne']
            rw [e1, e2, sub_self, zero_smul, one_smul, zero_add, hr]
            exact add_sub_cancel _ _
        · have hji : j ≠ i := fun h' ↦ hiT (h' ▸ hjT)
          have h3 : ∀ t : ℤ, (t = z i ∨ t = z i + L) → r (Function.update x i t) μ = 0 := by
            intro t ht
            have h4 := hA1 _ _ (hmove h hμ ht).1 ⟨j, hjT, hjμ, by
              rw [OnWall, Function.update_of_ne hji]
              exact hwj⟩
            rw [hr]
            exact sub_eq_zero.mpr h4.symm
          rw [h3 _ (Or.inl rfl), h3 _ (Or.inr rfl), smul_zero, smul_zero, add_zero, add_zero]
          exact hA1 x μ h ⟨j, hjT, hjμ, hwj⟩
    · rw [hcard]
      refine (norm_add_le _ _).trans ?_
      have h3 := hA2 x μ h
      have h4 : ‖blend r z L i x μ‖ ≤ (1 + c) * α := by
        rw [blend]
        split_ifs with hμ
        · rw [norm_zero]
          positivity
        · exact norm_combo_le (hs x h.site).1 (hs x h.site).2 (hr1 h hμ (Or.inl rfl))
            (hr1 h hμ (Or.inr rfl))
      nlinarith
    · have hαL : 0 ≤ α / L := by positivity
      have hax : ∀ ν, PlaqIn z L S x i ν →
          ‖curl (blend r z L i) x i ν‖ ≤ 2 * (1 + c) * (β + α / L) := by
        intro ν h
        have hν := h.ne.symm
        have hl : LinkIn z L S x ν := ⟨h.right, h.site, h.room_right⟩
        rw [curl_blend_axis r z L x hν, norm_smul, Real.norm_of_nonneg (by positivity)]
        have h3 := norm_sub_le (r (Function.update x i (z i + L)) ν)
          (r (Function.update x i (z i)) ν)
        have h4 := hr1 hl hν (Or.inl rfl)
        have h5 := hr1 hl hν (Or.inr rfl)
        calc 1 / (L : ℝ) * ‖r (Function.update x i (z i + L)) ν - r (Function.update x i (z i)) ν‖
            ≤ 1 / (L : ℝ) * (2 * ((1 + c) * α)) := by gcongr; linarith
          _ = 2 * (1 + c) * (α / L) := by ring
          _ ≤ 2 * (1 + c) * (β + α / L) := by gcongr; linarith
      have h3 := hA3 x μ ν h
      have h4 : ‖curl (blend r z L i) x μ ν‖ ≤ 2 * (1 + c) * (β + α / L) := by
        by_cases hμ : μ = i
        · subst hμ
          exact hax ν h
        · by_cases hν : ν = i
          · subst hν
            rw [curl_swap, norm_neg]
            exact hax μ h.swap
          · rw [curl_blend r z L x hμ hν]
            refine (norm_combo_le (hs x h.site).1 (hs x h.site).2 (hr2 h hμ hν (Or.inl rfl))
              (hr2 h hμ hν (Or.inr rfl))).trans ?_
            have h5 : 0 ≤ (1 + c) * (β + α / L) := by positivity
            linarith
      rw [curl_add, hcard]
      refine (norm_add_le _ _).trans ?_
      have h5 : 0 ≤ β + α / L := by positivity
      nlinarith

/-! ### 7. The filling of a cube -/

theorem cay_eq {x : ℍ} (h0 : 1 + x ≠ 0) : cay x = (1 - x) * (1 + x)⁻¹ := by
  have h1 : (1 - x) = (2 : ℝ) • (1 : ℍ) - (1 + x) := by
    rw [two_smul]
    abel
  rw [cay, h1, sub_mul, mul_inv_cancel₀ h0, smul_mul_assoc, one_mul]

theorem norm_cay_le {w : ℍ} (h : ‖w - 1‖ ≤ 1) : 1 + w ≠ 0 ∧ ‖cay w‖ ≤ ‖w - 1‖ := by
  have h1 : 1 ≤ ‖1 + w‖ := by
    have h2 := abs_re_le (w - 1)
    have h3 := abs_re_le (1 + w)
    rw [Quaternion.re_sub, Quaternion.re_one] at h2
    rw [Quaternion.re_add, Quaternion.re_one] at h3
    have h4 := (abs_le.mp h2).1
    have h5 := le_abs_self (1 + w.re)
    linarith
  have h0 : 1 + w ≠ 0 := norm_pos_iff.mp (one_pos.trans_le h1)
  refine ⟨h0, ?_⟩
  rw [cay_eq h0, norm_mul, norm_inv, norm_sub_rev]
  exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ h1)

theorem norm_cay_sub_one_le {x : ℍ} (h : x.re = 0) : ‖cay x - 1‖ ≤ 2 * ‖x‖ := by
  have h0 := one_add_ne_zero h
  have e : cay x - 1 = -((2 : ℝ) • (x * (1 + x)⁻¹)) := by
    have h1 : (1 + x)⁻¹ = 1 - x * (1 + x)⁻¹ := by
      have h2 : (1 + x) * (1 + x)⁻¹ = 1 := mul_inv_cancel₀ h0
      rw [add_mul, one_mul] at h2
      exact eq_sub_of_add_eq h2
    rw [cay]
    nth_rw 1 [h1]
    rw [smul_sub, two_smul ℝ (1 : ℍ)]
    abel
  rw [e, norm_neg, norm_smul, norm_mul, norm_inv, Real.norm_ofNat]
  have h1 := mul_le_of_le_one_right (norm_nonneg x)
    (inv_le_one_of_one_le₀ (one_le_norm_one_add h))
  linarith

theorem norm_cay_rest_le {x : ℍ} (h : x.re = 0) : ‖cay x - 1 + (2 : ℝ) • x‖ ≤ 2 * ‖x‖ ^ 2 := by
  have h0 := one_add_ne_zero h
  have e : cay x - 1 + (2 : ℝ) • x = (2 : ℝ) • (x * x * (1 + x)⁻¹) := by
    have h1 : x * x * (1 + x)⁻¹ = (1 + x)⁻¹ - 1 + x := by
      refine mul_right_cancel₀ h0 ?_
      rw [inv_mul_cancel_right₀ h0, add_mul, sub_mul, inv_mul_cancel₀ h0]
      noncomm_ring
    rw [h1, cay, smul_add, smul_sub, two_smul ℝ (1 : ℍ)]
    abel
  rw [e, norm_smul, norm_mul, norm_mul, norm_inv, Real.norm_ofNat]
  have h1 := mul_le_of_le_one_right (by positivity : 0 ≤ ‖x‖ * ‖x‖)
    (inv_le_one_of_one_le₀ (one_le_norm_one_add h))
  rw [sq]
  linarith

/-- **(7) `norm_defect_add_curl_le`.** The product round a plaquette against the curl of the form in
the chart. -/
theorem norm_defect_add_curl_le {a : (ι → ℤ) → ι → ℍ} (ha : ∀ x μ, (a x μ).re = 0) {m : ℝ}
    (h1 : ‖a x μ‖ ≤ m) (h2 : ‖a (next x μ) ν‖ ≤ m) (h3 : ‖a x ν‖ ≤ m) (h4 : ‖a (next x ν) μ‖ ≤ m) :
    ‖cay (a x μ) * cay (a (next x μ) ν) - cay (a x ν) * cay (a (next x ν) μ) +
      (2 : ℝ) • curl a x μ ν‖ ≤ 16 * m ^ 2 := by
  have hm : 0 ≤ m := (norm_nonneg _).trans h1
  have hP : ∀ {y : ℍ}, y.re = 0 → ‖y‖ ≤ m → ‖cay y - 1‖ ≤ 2 * m := fun hy hy' ↦
    (norm_cay_sub_one_le hy).trans (by linarith)
  have hR : ∀ {y : ℍ}, y.re = 0 → ‖y‖ ≤ m → ‖cay y - 1 + (2 : ℝ) • y‖ ≤ 2 * m ^ 2 := fun hy hy' ↦
    (norm_cay_rest_le hy).trans (by gcongr)
  rw [curl]
  have p1 := hP (ha _ _) h1
  have p2 := hP (ha _ _) h2
  have p3 := hP (ha _ _) h3
  have p4 := hP (ha _ _) h4
  have r1 := hR (ha _ _) h1
  have r2 := hR (ha _ _) h2
  have r3 := hR (ha _ _) h3
  have r4 := hR (ha _ _) h4
  generalize a x μ = X1 at *
  generalize a (next x μ) ν = X2 at *
  generalize a x ν = X3 at *
  generalize a (next x ν) μ = X4 at *
  have e : cay X1 * cay X2 - cay X3 * cay X4 + (2 : ℝ) • (X1 + X2 - X3 - X4) =
      (cay X1 - 1 + (2 : ℝ) • X1) + (cay X2 - 1 + (2 : ℝ) • X2) - (cay X3 - 1 + (2 : ℝ) • X3) -
        (cay X4 - 1 + (2 : ℝ) • X4) + (cay X1 - 1) * (cay X2 - 1) -
          (cay X3 - 1) * (cay X4 - 1) := by
    simp only [smul_sub, smul_add, sub_mul, mul_sub, one_mul, mul_one]
    abel
  have q1 : ‖(cay X1 - 1) * (cay X2 - 1)‖ ≤ 2 * m * (2 * m) := by
    rw [norm_mul]
    exact mul_le_mul p1 p2 (norm_nonneg _) (by positivity)
  have q2 : ‖(cay X3 - 1) * (cay X4 - 1)‖ ≤ 2 * m * (2 * m) := by
    rw [norm_mul]
    exact mul_le_mul p3 p4 (norm_nonneg _) (by positivity)
  rw [e]
  generalize cay X1 - 1 + (2 : ℝ) • X1 = R1 at *
  generalize cay X2 - 1 + (2 : ℝ) • X2 = R2 at *
  generalize cay X3 - 1 + (2 : ℝ) • X3 = R3 at *
  generalize cay X4 - 1 + (2 : ℝ) • X4 = R4 at *
  generalize (cay X1 - 1) * (cay X2 - 1) = Q1 at *
  generalize (cay X3 - 1) * (cay X4 - 1) = Q2 at *
  have t1 := norm_sub_le (R1 + R2 - R3 - R4 + Q1) Q2
  have t2 := norm_add_le (R1 + R2 - R3 - R4) Q1
  have t3 := norm_sub_le (R1 + R2 - R3) R4
  have t4 := norm_sub_le (R1 + R2) R3
  have t5 := norm_add_le R1 R2
  nlinarith

/-- The four links of a plaquette of the cube lie in the cube. -/
theorem PlaqIn.links (h : PlaqIn z L S x μ ν) : LinkIn z L S x μ ∧ LinkIn z L S (next x μ) ν ∧
    LinkIn z L S x ν ∧ LinkIn z L S (next x ν) μ :=
  ⟨⟨h.left, h.site, h.room_left⟩,
    ⟨h.right, h.site.next h.left h.room_left, by
      rw [next_ne _ h.ne.symm]
      exact h.room_right⟩,
    ⟨h.right, h.site, h.room_right⟩,
    ⟨h.left, h.site.next h.right h.room_right, by
      rw [next_ne _ h.ne]
      exact h.room_left⟩⟩

theorem RimPlaq.links (h : RimPlaq z L S x μ ν) : RimLink z L S x μ ∧ RimLink z L S (next x μ) ν ∧
    RimLink z L S x ν ∧ RimLink z L S (next x ν) μ := by
  obtain ⟨hp, i, hi, hiμ, hiν, hw⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := hp.links
  refine ⟨⟨h1, i, hi, hiμ, hw⟩, ⟨h2, i, hi, hiν, ?_⟩, ⟨h3, i, hi, hiν, hw⟩, ⟨h4, i, hi, hiμ, ?_⟩⟩
  · rw [OnWall, next_ne _ hiμ]
    exact hw
  · rw [OnWall, next_ne _ hiν]
    exact hw

/-- **(7) `defect_gauged`.** The plaquettes do not see a gauge. -/
theorem defect_gauged (hg : ∀ x, ‖g x‖ = 1) (w : (ι → ℤ) → ι → ℍ) (x : ι → ℤ) (μ ν : ι) :
    defect (fun x μ ↦ (g x)⁻¹ * w x μ * g (next x μ)) x μ ν = defect w x μ ν := by
  have h0 : ∀ x, g x ≠ 0 := fun x ↦ ne_zero_of_norm_one (hg x)
  have e : ∀ p q r s : ℍ, ∀ y, g y ≠ 0 → (g x)⁻¹ * p * g y * ((g y)⁻¹ * q * r) =
      (g x)⁻¹ * (p * q) * r := by
    intro p q r _ y hy
    simp only [mul_assoc, mul_inv_cancel_left₀ hy]
  rw [defect, defect, e _ _ _ 0 _ (h0 _), e _ _ _ 0 _ (h0 _), next_comm x ν μ, ← sub_mul, ← mul_sub,
    norm_mul, norm_mul, norm_inv, hg, hg, inv_one, one_mul, mul_one]

/-- **(7) `exists_filling`.** THE FILLING OF A CUBE FOR SU(2). Let a field of unit quaternions be
given on the links of the boundary of a cube of two, three or four axes of the side `L`, its
plaquettes on the boundary within `η / L²` of the unit, and for two axes the product round the
square within `η`. Then it extends to the cube with all plaquettes within `C η / L²` of the unit,
`C` a function of a bound of `η`. The bound `η` need not be small, and nothing is asked of the
links. -/
theorem exists_filling [Finite ι] {η₀ : ℝ} (hη₀ : 0 ≤ η₀) : ∃ C : ℝ, 0 < C ∧
    ∀ (b : (ι → ℤ) → ι → ℍ) (z : ι → ℤ) (L : ℕ) (S : Finset ι) (η : ℝ), UnitField b → 0 < L →
      2 ≤ S.card → S.card ≤ 4 → 0 ≤ η → η ≤ η₀ →
      (∀ x μ ν, RimPlaq z L S x μ ν → defect b x μ ν ≤ η / L ^ 2) →
      (S.card = 2 → ∀ i ∈ S, ∀ k ∈ S, i ≠ k →
        ‖run b z k L * run b (up z k L) i L - run b z i L * run b (up z i L) k L‖ ≤ η) →
      ∃ u : (ι → ℤ) → ι → ℍ, UnitField u ∧ (∀ x μ, RimLink z L S x μ → u x μ = b x μ) ∧
        ∀ x μ ν, PlaqIn z L S x μ ν → defect u x μ ν ≤ C * (η / L ^ 2) := by
  classical
  obtain ⟨C₅, hC₅, hgauge⟩ := exists_rim_gauge (ι := ι) hη₀
  refine ⟨1250 * ((1 + 16 * (C₅ ^ 2 * η₀)) / 2 + C₅) + 16 * 625 ^ 2 * (C₅ ^ 2 * η₀) +
    2 * (C₅ ^ 2 * η₀), by positivity, ?_⟩
  intro b z L S η hb hL h2 h4 hη hηη hp hsq
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hφ : 0 ≤ η / (L : ℝ) ^ 2 := by positivity
  set φ : ℝ := η / (L : ℝ) ^ 2 with hφd
  set α : ℝ := C₅ * (η / L) with hα
  have hα0 : 0 ≤ α := by positivity
  have hα2 : α ^ 2 ≤ C₅ ^ 2 * η₀ * φ := by
    have e : α ^ 2 = C₅ ^ 2 * η * φ := by
      rw [hα, hφd]
      field_simp
    rw [e]
    gcongr
  have hαL : α / L = C₅ * φ := by
    rw [hα, hφd]
    field_simp
  have hE : 0 ≤ C₅ ^ 2 * η₀ * φ := by positivity
  rcases le_or_gt α 1 with hα1 | hα1
  swap
  · refine ⟨b, hb, fun _ _ _ ↦ rfl, fun x μ ν _ ↦ (defect_le_two hb x μ ν).trans ?_⟩
    have h5 : 1 ≤ α ^ 2 := one_le_pow₀ hα1.le
    have h6 : 0 ≤ C₅ * φ := by positivity
    nlinarith
  obtain ⟨g, hg, hgl⟩ := hgauge b z L S η hb hL h2 h4 hη hηη hp hsq
  have h0 : ∀ x, g x ≠ 0 := fun x ↦ ne_zero_of_norm_one (hg x)
  set w : (ι → ℤ) → ι → ℍ := fun x μ ↦ g x * b x μ * (g (next x μ))⁻¹ with hw
  have hw1 : ∀ x μ, RimLink z L S x μ → ‖w x μ - 1‖ ≤ α := by
    intro x μ h
    have e : w x μ - 1 = (g x * b x μ - g (next x μ)) * (g (next x μ))⁻¹ := by
      rw [sub_mul, mul_inv_cancel₀ (h0 _)]
    rw [e, norm_mul, norm_inv, hg, inv_one, mul_one]
    exact hgl x μ h
  have hwu : ∀ x μ, ‖w x μ‖ = 1 := fun x μ ↦ by
    rw [hw]
    simp only [norm_mul, norm_inv, hg, hb x μ, inv_one, mul_one]
  set a : (ι → ℤ) → ι → ℍ := fun x μ ↦ if RimLink z L S x μ then cay (w x μ) else 0 with ha
  have hae : ∀ {x μ}, RimLink z L S x μ → a x μ = cay (w x μ) := fun h ↦ ite_eq_left h
  have hcay : ∀ {x μ}, RimLink z L S x μ → cay (a x μ) = w x μ := fun h ↦ by
    rw [hae h, cay_cay]
  have ha0 : ∀ x μ, (a x μ).re = 0 := by
    intro x μ
    rw [ha]
    beta_reduce
    split_ifs with h
    · exact cay_re (hwu x μ) (norm_cay_le ((hw1 _ _ h).trans hα1)).1
    · rfl
  have ha1 : ∀ x μ, RimLink z L S x μ → ‖a x μ‖ ≤ α := fun x μ h ↦ by
    rw [hae h]
    exact (norm_cay_le ((hw1 _ _ h).trans hα1)).2.trans (hw1 _ _ h)
  have hwb : ∀ x μ ν, defect w x μ ν = defect b x μ ν := by
    intro x μ ν
    have h5 := defect_gauged hg w x μ ν
    rw [← h5]
    congr 1
    funext x μ
    rw [hw]
    simp only [mul_assoc, inv_mul_cancel₀ (h0 _), mul_one, inv_mul_cancel_left₀ (h0 _)]
  have ha2 : ∀ x μ ν, RimPlaq z L S x μ ν → ‖curl a x μ ν‖ ≤ (φ + 16 * α ^ 2) / 2 := by
    intro x μ ν h
    obtain ⟨l1, l2, l3, l4⟩ := h.links
    have h5 := norm_defect_add_curl_le ha0 (ha1 _ _ l1) (ha1 _ _ l2) (ha1 _ _ l3) (ha1 _ _ l4)
    rw [hcay l1, hcay l2, hcay l3, hcay l4] at h5
    have h6 : ‖w x μ * w (next x μ) ν - w x ν * w (next x ν) μ‖ ≤ φ := by
      have h7 := hwb x μ ν
      rw [defect] at h7
      rw [h7]
      exact hp x μ ν h
    have h7 : ‖(2 : ℝ) • curl a x μ ν‖ ≤ φ + 16 * α ^ 2 := by
      have e : (2 : ℝ) • curl a x μ ν = (w x μ * w (next x μ) ν - w x ν * w (next x ν) μ +
          (2 : ℝ) • curl a x μ ν) - (w x μ * w (next x μ) ν - w x ν * w (next x ν) μ) := by
        abel
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
    rw [norm_smul, Real.norm_ofNat] at h7
    linarith
  obtain ⟨A, hA0, hA1, hA2, hA3⟩ := exists_form hL ha0 hα0 (by positivity) ha1 ha2 S
    (Finset.Subset.refl S)
  have h5c : (5 : ℝ) ^ S.card ≤ 625 := by
    calc (5 : ℝ) ^ S.card ≤ 5 ^ 4 := pow_le_pow_right₀ (by norm_num) h4
      _ = 625 := by norm_num
  refine ⟨fun x μ ↦ (g x)⁻¹ * cay (A x μ) * g (next x μ), fun x μ ↦ ?_, fun x μ h ↦ ?_,
    fun x μ ν h ↦ ?_⟩
  · rw [norm_mul, norm_mul, norm_inv, hg, hg, norm_cay (hA0 x μ), inv_one, one_mul, one_mul]
  · beta_reduce
    rw [hA1 x μ h.1 h.2, hcay h, hw]
    simp only [mul_assoc, inv_mul_cancel₀ (h0 _), mul_one, inv_mul_cancel_left₀ (h0 _)]
  · rw [defect_gauged hg (fun x μ ↦ cay (A x μ)) x μ ν]
    obtain ⟨l1, l2, l3, l4⟩ := h.links
    have hA2' : ∀ {x μ}, LinkIn z L S x μ → ‖A x μ‖ ≤ 625 * α := fun h ↦
      (hA2 _ _ h).trans (by gcongr)
    have h5 := norm_defect_add_curl_le hA0 (hA2' l1) (hA2' l2) (hA2' l3) (hA2' l4)
    have h6 : ‖curl A x μ ν‖ ≤ 625 * ((φ + 16 * α ^ 2) / 2 + α / L) :=
      (hA3 x μ ν h).trans (by gcongr)
    have h7 : defect (fun x μ ↦ cay (A x μ)) x μ ν ≤
        16 * (625 * α) ^ 2 + 2 * ‖curl A x μ ν‖ := by
      rw [defect]
      have e : cay (A x μ) * cay (A (next x μ) ν) - cay (A x ν) * cay (A (next x ν) μ) =
          (cay (A x μ) * cay (A (next x μ) ν) - cay (A x ν) * cay (A (next x ν) μ) +
            (2 : ℝ) • curl A x μ ν) - (2 : ℝ) • curl A x μ ν := by
        abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_ofNat]
      linarith
    rw [hαL] at h6
    nlinarith

/-! ### 8. One filling for every size of the boundary -/

/-- **(8) `FillData`.** The field `b` on the boundary of the cube has the size `η`: its plaquettes
are within `η / L²` of the unit, and for two axes the product round the square is within `η`. -/
def FillData (b : (ι → ℤ) → ι → ℍ) (z : ι → ℤ) (L : ℕ) (S : Finset ι) (η : ℝ) : Prop :=
  (∀ x μ ν, RimPlaq z L S x μ ν → defect b x μ ν ≤ η / L ^ 2) ∧
    (S.card = 2 → ∀ i ∈ S, ∀ k ∈ S, i ≠ k →
      ‖run b z k L * run b (up z k L) i L - run b z i L * run b (up z i L) k L‖ ≤ η)

/-- Two products of unit quaternions differ by at most two. -/
theorem norm_runs_sub_le_two (hb : UnitField b) (y y' w w' : ι → ℤ) (i j i' j' : ι) (n : ℕ) :
    ‖run b y i n * run b y' j n - run b w i' n * run b w' j' n‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_run hb, norm_run hb, norm_run hb, norm_run hb]
  norm_num

/-- **(8) `exists_filling_all`.** THE FILLING WITH ONE FIELD FOR EVERY SIZE: there is an increasing
function `C` such that every field on the boundary of a cube of two, three or four axes has ONE
extension whose plaquettes are within `C η · η / L²` of the unit for every size `η` of the field on
the boundary. -/
theorem exists_filling_all [Finite ι] : ∃ C : ℝ → ℝ, (∀ η, 0 < C η) ∧ Monotone C ∧
    ∀ (b : (ι → ℤ) → ι → ℍ) (z : ι → ℤ) (L : ℕ) (S : Finset ι), UnitField b → 0 < L →
      2 ≤ S.card → S.card ≤ 4 →
      ∃ u : (ι → ℤ) → ι → ℍ, UnitField u ∧ (∀ x μ, RimLink z L S x μ → u x μ = b x μ) ∧
        ∀ η, 0 ≤ η → FillData b z L S η →
          ∀ x μ ν, PlaqIn z L S x μ ν → defect u x μ ν ≤ C η * (η / L ^ 2) := by
  choose c hc hfill using fun n : ℕ ↦ exists_filling (ι := ι) (η₀ := (n : ℝ)) n.cast_nonneg
  have hmono : ∀ {m n : ℕ}, m ≤ n →
      ∑ k ∈ Finset.range (m + 1), c k ≤ ∑ k ∈ Finset.range (n + 1), c k := fun h ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      fun k _ _ ↦ (hc k).le
  refine ⟨fun η ↦ ∑ k ∈ Finset.range (⌈η⌉₊ + 1), c k, fun η ↦ ?_, fun η η' h ↦ ?_, ?_⟩
  · exact Finset.sum_pos (fun k _ ↦ hc k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  · exact hmono (Nat.ceil_mono h)
  · intro b z L S hb hL h2 h4
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hne : ({η | 0 ≤ η ∧ FillData b z L S η} : Set ℝ).Nonempty := by
      refine ⟨2 * (L : ℝ) ^ 2, by positivity, fun x μ ν _ ↦ ?_, fun _ i _ k _ _ ↦ ?_⟩
      · rw [mul_div_cancel_right₀ _ (by positivity)]
        exact defect_le_two hb x μ ν
      · refine (norm_runs_sub_le_two hb _ _ _ _ _ _ _ _ _).trans ?_
        nlinarith
    have hbdd : BddBelow ({η | 0 ≤ η ∧ FillData b z L S η} : Set ℝ) := ⟨0, fun η h ↦ h.1⟩
    set s := sInf ({η | 0 ≤ η ∧ FillData b z L S η} : Set ℝ) with hs
    have hs0 : 0 ≤ s := le_csInf hne fun η h ↦ h.1
    have hsd : FillData b z L S s := by
      refine ⟨fun x μ ν h ↦ ?_, fun hS i hi k hk hik ↦ ?_⟩
      · rw [le_div_iff₀ (by positivity)]
        refine le_csInf hne fun η hη ↦ ?_
        exact (le_div_iff₀ (by positivity)).mp (hη.2.1 x μ ν h)
      · exact le_csInf hne fun η hη ↦ hη.2.2 hS i hi k hk hik
    obtain ⟨u, hu, hub, hup⟩ := hfill ⌈s⌉₊ b z L S s hb hL h2 h4 hs0 (Nat.le_ceil s) hsd.1 hsd.2
    refine ⟨u, hu, hub, fun η hη hd x μ ν h ↦ (hup x μ ν h).trans ?_⟩
    have h5 : s ≤ η := csInf_le hbdd ⟨hη, hd⟩
    have h6 : c ⌈s⌉₊ ≤ ∑ k ∈ Finset.range (⌈η⌉₊ + 1), c k :=
      (Finset.single_le_sum (fun k _ ↦ (hc k).le)
        (Finset.mem_range.mpr (Nat.lt_succ_self ⌈s⌉₊))).trans (hmono (Nat.ceil_mono h5))
    have h7 : 0 ≤ s / (L : ℝ) ^ 2 := by positivity
    exact mul_le_mul h6 (by gcongr) h7 ((hc _).le.trans h6)

end

end Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
