/-
  Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D
  The reading of the stapled block map at the identity, with the floor of its rung: on the
  coarse link `(y, μ)` the reading is one eighth of the sum of the field of the direction `μ`
  over the sixteen sites of the block, plus the mean over the eight wires and the 24 orders
  of the fields of the path out at `2y` minus the same at `2y + 2e_μ`. The second part is
  bounded by the flat form with the constant `16`, and
  `min 1 (min (a/8) (1/256)) ‖X‖² ≤ flat form of X + a Σ_{y, μ} ‖reading (y, μ)‖²`
  on every periodic box of four dimensions with even sides.
-/
import Aperanton.FloorOfTheRungUnderABlockSumReadingPlusAFlatBoundedPart4D

set_option linter.style.header false

/-!
# The stapled block reading at the identity and the floor of its rung

## What it binds
Root 1347's flat form `flatFeynmanForm`, its norm `linkL2NormSq`, its blocks of sixteen sites
(`blockSiteEquiv`), its step `stepTorus`; root 1515's `flat_blockSum_perturbed_floor`. The
map read is root 469's stapled block map: its link action is the mean over the eight wires
`η` (the corners of the block with `η μ = false`) and the 24 orders `σ` of the holonomy of the
path out from `2y` to `2y + η` along the axes `σ 0, σ 1, σ 2, σ 3`, two steps along `μ`, and
the same path back from `2y + 2e_μ + η` (`stapledPathHolonomy`, `stapledLinkAct`).

## The statement it supplies
The hypothesis `hτ` of root 1515's `flat_blockSum_perturbed_floor`, the bound of the second
part of the reading by the flat form, for the stapled map, with the number `C = 1024` in the
normalisation of that root; with it the lower bound of the rung `H₀ + a P₀† P₀` uniform in
the box, which root 1262 names among the statements the block step asks, for the stapled map.

## What it proves
* `SR1` (`blockCoord1D_succ`, `blockSiteEquiv_step`, `sum_blockCorner_le`). The corner `ε` of
  the block of the coarse neighbour of `y` along `α` is two steps along `α` from the corner
  `ε` of the block of `y`; the sum of a nonnegative function over one corner of every block
  is at most its sum over the box.
* `SR2` (`frobNormSqC_real_smul`, `frobNormSqC_sum_le`, `frobNormSqC_sub_le`). The squared
  norm of a real multiple, of a finite sum (at most the number of terms times the sum of the
  squared norms), and of a difference through a middle term.
* `SR3` (`pathCorner`, `transportTerm`, `stapledTransport`, `stapledReading`, `flatPart`).
  The corner reached after the first `k` steps of the path; one term of the transport, the
  field of the link `σ k` at that corner of the block of `y` minus the same at the block of
  the neighbour along `μ`; the transport part, the mean of the terms over the eight wires and
  the 24 orders; the reading; the part of the flat form of one direction and one step.
* `SR4` (`sum_twoStep_le`, `sum_stapledTransport_le`). THE TRANSPORT PART IS BOUNDED BY THE
  FLAT FORM: `Σ_{y, μ} ‖stapledTransport X y μ‖² ≤ 16 · flatFeynmanForm X`.
* `SR5` (`flat_stapled_floor`). THE FLOOR OF THE STAPLED RUNG, UNIFORM IN THE BOX: for
  `a ≥ 0`: `min 1 (min (a/8) (1/256)) ‖X‖² ≤ flatFeynmanForm X + a Σ_{y, μ} ‖reading‖²`.
* `SR6` (`sum_blockMean_le`). The part of the reading along the direction has the weight
  one quarter: `Σ_{y, μ} ‖(1/8) Σ_ε X (2y + ε, μ)‖² ≤ (1/4) ‖X‖²`.

## From which hypotheses
`SR5`: `a ≥ 0`. The others: none beyond what each names.

## How it meets the other roots
Root 1512 holds the floor for the path block map of root 458 and root 1515 the floor for a
block sum with a flat-bounded part; this module defines the reading of root 469's stapled map
at the identity and gives root 1515 its number. The weight of `SR6` is inside the window of
root 1511 (`p < 1`).

## The domain of the theorems
Every periodic box of four dimensions with even sides, every matrix size.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.FloorOfTheRungUnderABlockSumReadingPlusAFlatBoundedPart4D

namespace Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D

/-! ## SR1. Blocks and steps -/

/-- `SR1` (`blockCoord1D_succ`). In one dimension the coordinate `2 (y + 1) + b` is two steps
from `2 y + b`. -/
theorem blockCoord1D_succ {m : ℕ} [NeZero m] (y : ZMod m) (b : Bool) :
    blockCoord1D (y + 1, b) = blockCoord1D (y, b) + 1 + 1 := by
  have h2 : ((2 * (y + 1).val : ℕ) : ZMod (2 * m))
      = ((2 * (y.val + 1) : ℕ) : ZMod (2 * m)) := by
    rw [ZMod.natCast_eq_natCast_iff', ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  simp only [blockCoord1D, Equiv.coe_fn_mk]
  rw [Nat.cast_add, Nat.cast_add, h2]
  push_cast
  ring

/-- `SR1` (`blockSiteEquiv_step`). The corner `ε` of the block of the coarse neighbour along
`α` is two steps along `α` from the corner `ε` of the block. -/
theorem blockSiteEquiv_step {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    (y : Torus4D N) (ε : Cube 4) (α : Fin 4) :
    blockSiteEquiv (stepTorus y α, ε)
      = stepTorus (stepTorus (blockSiteEquiv (y, ε)) α) α := by
  funext β
  by_cases h : β = α
  · subst h
    simp only [stepTorus, blockSiteEquiv, Equiv.coe_fn_mk, Function.update_self]
    exact blockCoord1D_succ _ _
  · simp [stepTorus, blockSiteEquiv, h]

/-- `SR1` (`sum_blockCorner_le`). The sum of a nonnegative function over one corner of every
block is at most its sum over the box. -/
theorem sum_blockCorner_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    (f : Torus4D (fun μ ↦ 2 * N μ) → ℝ) (hf : ∀ x, 0 ≤ f x) (ε : Cube 4) :
    ∑ y : Torus4D N, f (blockSiteEquiv (y, ε)) ≤ ∑ x : Torus4D (fun μ ↦ 2 * N μ), f x := by
  rw [← Equiv.sum_comp (blockSiteEquiv (N := N)) f, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun y _ ↦
    Finset.single_le_sum (f := fun ε' : Cube 4 ↦ f (blockSiteEquiv (y, ε')))
      (fun _ _ ↦ hf _) (Finset.mem_univ ε)

/-! ## SR2. The squared norm -/

/-- `SR2` (`frobNormSqC_real_smul`). The squared norm of a real multiple. -/
theorem frobNormSqC_real_smul {d : ℕ} (r : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNormSqC ((r : ℂ) • A) = r ^ 2 * frobNormSqC A := by
  unfold frobNormSqC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- `SR2` (`frobNormSqC_sum_le`). The squared norm of a finite sum is at most the number of
terms times the sum of the squared norms. -/
theorem frobNormSqC_sum_le {ι : Type*} {d : ℕ} (s : Finset ι)
    (A : ι → Matrix (Fin d) (Fin d) ℂ) :
    frobNormSqC (∑ i ∈ s, A i) ≤ (s.card : ℝ) * ∑ i ∈ s, frobNormSqC (A i) := by
  unfold frobNormSqC
  have hR : (s.card : ℝ) * ∑ i ∈ s, ∑ a : Fin d, ∑ b : Fin d,
      ((A i a b).re ^ 2 + (A i a b).im ^ 2)
      = ∑ a : Fin d, ∑ b : Fin d, ((s.card : ℝ) * ∑ i ∈ s, (A i a b).re ^ 2
          + (s.card : ℝ) * ∑ i ∈ s, (A i a b).im ^ 2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_add_distrib, mul_add]
  rw [hR]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  have h1 : (∑ i ∈ s, (A i a b).re) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (A i a b).re ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h2 : (∑ i ∈ s, (A i a b).im) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (A i a b).im ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  simp only [Matrix.sum_apply, Complex.re_sum, Complex.im_sum]
  linarith

/-- `SR2` (`frobNormSqC_sub_le`). `‖u − w‖² ≤ 2 ‖v − u‖² + 2 ‖w − v‖²`. -/
theorem frobNormSqC_sub_le {d : ℕ} (u v w : Matrix (Fin d) (Fin d) ℂ) :
    frobNormSqC (u - w) ≤ 2 * frobNormSqC (v - u) + 2 * frobNormSqC (w - v) := by
  unfold frobNormSqC
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (((v i j).re - (u i j).re) - ((w i j).re - (v i j).re)),
    sq_nonneg (((v i j).im - (u i j).im) - ((w i j).im - (v i j).im))]

/-! ## SR3. The reading -/

/-- `SR3` (`pathCorner`). The corner of the block reached after the first `k` steps of the
path to the wire `η` along the axes `σ 0, σ 1, σ 2, σ 3`: the direction `ν` is stepped when
`η ν` holds and `ν` is one of `σ 0, …, σ (k − 1)`. -/
def pathCorner (η : Cube 4) (σ : Equiv.Perm (Fin 4)) (k : Fin 4) : Cube 4 :=
  fun ν ↦ η ν && decide ((σ.symm ν).val < k.val)

/-- `SR3` (`transportTerm`). One term of the transport: the field of the link of the
direction `σ k` at the corner `pathCorner η σ k` of the block of `y`, minus the field of the
same link of the block of the coarse neighbour along `μ`; zero when the path does not step
along `σ k`. -/
def transportTerm {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) (η : Cube 4) (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    Matrix (Fin d) (Fin d) ℂ :=
  if η (σ k) = true then
    X (blockSiteEquiv (y, pathCorner η σ k), σ k)
      - X (blockSiteEquiv (stepTorus y μ, pathCorner η σ k), σ k)
  else 0

/-- `SR3` (`stapledTransport`). The transport part of the reading of the stapled block map at
the identity: the mean over the eight wires and the 24 orders of the fields of the path out
at `2y` minus the fields of the path back at `2y + 2e_μ`. -/
noncomputable def stapledTransport {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η μ = false),
    ∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4, transportTerm X y μ η σ k

/-- `SR3` (`stapledReading`). The reading of the stapled block map at the identity on the
coarse link `(y, μ)`: one eighth of the sum of the field of the direction `μ` over the
sixteen sites of the block, plus the transport part. -/
noncomputable def stapledReading {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 / 8 : ℝ) : ℂ) • (∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ)) + stapledTransport X y μ

/-- `SR3` (`flatPart`). The part of the flat form with the field of the direction `ν` stepped
along `α`. -/
def flatPart {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : LinkTorus4D N → Matrix (Fin d) (Fin d) ℂ) (ν α : Fin 4) : ℝ :=
  ∑ x : Torus4D N, frobNormSqC (X (stepTorus x α, ν) - X (x, ν))

/-! ## SR4. The transport part is bounded by the flat form -/

/-- `SR4` (`sum_twoStep_le`). For a corner `ζ` with `ζ μ = false`: the sum over the blocks of
the squared difference of the field of the direction `ν` at the corner `ζ` of the block and
of the neighbour along `μ` is at most four times the part of the flat form of `ν` stepped
along `μ`. -/
theorem sum_twoStep_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] {d : ℕ}
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) (μ ν : Fin 4)
    (ζ : Cube 4) (hζ : ζ μ = false) :
    ∑ y : Torus4D N, frobNormSqC (X (blockSiteEquiv (y, ζ), ν)
        - X (blockSiteEquiv (stepTorus y μ, ζ), ν)) ≤ 4 * flatPart X ν μ := by
  have hB1 := sum_blockCorner_le (N := N)
    (fun x ↦ frobNormSqC (X (stepTorus x μ, ν) - X (x, ν)))
    (fun _ ↦ frobNormSqC_nonneg _) ζ
  have hB2 := sum_blockCorner_le (N := N)
    (fun x ↦ frobNormSqC (X (stepTorus x μ, ν) - X (x, ν)))
    (fun _ ↦ frobNormSqC_nonneg _) (Function.update ζ μ true)
  have hpt : ∀ y : Torus4D N, frobNormSqC (X (blockSiteEquiv (y, ζ), ν)
        - X (blockSiteEquiv (stepTorus y μ, ζ), ν))
      ≤ 2 * frobNormSqC (X (stepTorus (blockSiteEquiv (y, ζ)) μ, ν)
            - X (blockSiteEquiv (y, ζ), ν))
        + 2 * frobNormSqC (X (stepTorus (blockSiteEquiv (y, Function.update ζ μ true)) μ, ν)
            - X (blockSiteEquiv (y, Function.update ζ μ true), ν)) := by
    intro y
    have h1 : stepTorus (blockSiteEquiv (y, ζ)) μ
        = blockSiteEquiv (y, Function.update ζ μ true) :=
      stepTorus_blockSite_false y ζ μ hζ
    have h2 : stepTorus (blockSiteEquiv (y, Function.update ζ μ true)) μ
        = blockSiteEquiv (stepTorus y μ, ζ) := by
      rw [blockSiteEquiv_step, h1]
    rw [h2, h1]
    exact frobNormSqC_sub_le _ _ _
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset (Torus4D N))) ↦ hpt y
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  unfold flatPart
  linarith

/-- The parts of the flat form are nonnegative. -/
theorem flatPart_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : LinkTorus4D N → Matrix (Fin d) (Fin d) ℂ) (ν α : Fin 4) : 0 ≤ flatPart X ν α :=
  Finset.sum_nonneg fun _ _ ↦ frobNormSqC_nonneg _

/-- `SR4` (`sum_stapledTransport_le`). THE TRANSPORT PART OF THE STAPLED READING IS BOUNDED BY
THE FLAT FORM, with the constant `16`. -/
theorem sum_stapledTransport_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    [∀ μ, NeZero (2 * N μ)] {d : ℕ}
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (stapledTransport X y μ)
      ≤ 16 * flatFeynmanForm X := by
  have hμ : ∀ μ : Fin 4, ∑ y : Torus4D N, frobNormSqC (stapledTransport X y μ)
      ≤ 16 * ∑ ν : Fin 4, flatPart X ν μ := by
    intro μ
    have hface : ((Finset.univ : Finset (Cube 4)).filter (fun η ↦ η μ = false)).card = 8 := by
      fin_cases μ <;> decide
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rfl
    have hpt : ∀ y : Torus4D N, frobNormSqC (stapledTransport X y μ)
        ≤ 1 / 48 * ∑ η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η μ = false),
          ∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4,
            frobNormSqC (transportTerm X y μ η σ k) := by
      intro y
      unfold stapledTransport
      rw [frobNormSqC_real_smul]
      have h1 := frobNormSqC_sum_le
        ((Finset.univ : Finset (Cube 4)).filter (fun η ↦ η μ = false))
        (fun η ↦ ∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4, transportTerm X y μ η σ k)
      have h2 : ∀ η : Cube 4,
          frobNormSqC (∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4, transportTerm X y μ η σ k)
            ≤ 24 * ∑ σ : Equiv.Perm (Fin 4),
              frobNormSqC (∑ k : Fin 4, transportTerm X y μ η σ k) := by
        intro η
        have h := frobNormSqC_sum_le (Finset.univ : Finset (Equiv.Perm (Fin 4)))
          (fun σ ↦ ∑ k : Fin 4, transportTerm X y μ η σ k)
        rw [hperm] at h
        exact_mod_cast h
      have h3 : ∀ (η : Cube 4) (σ : Equiv.Perm (Fin 4)),
          frobNormSqC (∑ k : Fin 4, transportTerm X y μ η σ k)
            ≤ 4 * ∑ k : Fin 4, frobNormSqC (transportTerm X y μ η σ k) := by
        intro η σ
        have h := frobNormSqC_sum_le (Finset.univ : Finset (Fin 4))
          (fun k ↦ transportTerm X y μ η σ k)
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact_mod_cast h
      rw [hface] at h1
      have h4 : ∑ η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η μ = false),
          frobNormSqC (∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4, transportTerm X y μ η σ k)
          ≤ ∑ η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η μ = false),
            24 * ∑ σ : Equiv.Perm (Fin 4),
              4 * ∑ k : Fin 4, frobNormSqC (transportTerm X y μ η σ k) :=
        Finset.sum_le_sum fun η _ ↦ (h2 η).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ h3 η σ) (by norm_num))
      simp only [← Finset.mul_sum] at h4
      have hc : ((1 : ℝ) / 192) ^ 2 = 1 / 36864 := by norm_num
      rw [hc]
      push_cast at h1
      linarith
    have hstep : ∀ (η : Cube 4), η μ = false → ∀ (σ : Equiv.Perm (Fin 4)) (k : Fin 4),
        ∑ y : Torus4D N, frobNormSqC (transportTerm X y μ η σ k)
          ≤ 4 * flatPart X (σ k) μ := by
      intro η hη σ k
      by_cases hk : η (σ k) = true
      · have e : ∀ y : Torus4D N, transportTerm X y μ η σ k
            = X (blockSiteEquiv (y, pathCorner η σ k), σ k)
              - X (blockSiteEquiv (stepTorus y μ, pathCorner η σ k), σ k) := by
          intro y
          simp [transportTerm, hk]
        simp only [e]
        exact sum_twoStep_le X μ (σ k) (pathCorner η σ k) (by simp [pathCorner, hη])
      · have e : ∀ y : Torus4D N, frobNormSqC (transportTerm X y μ η σ k) = 0 := by
          intro y
          simp [transportTerm, hk, frobNormSqC]
        simp only [e, Finset.sum_const_zero]
        exact mul_nonneg (by norm_num) (flatPart_nonneg X _ _)
    have hk4 : ∀ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4, 4 * flatPart X (σ k) μ
        = 4 * ∑ ν : Fin 4, flatPart X ν μ := by
      intro σ
      rw [← Finset.mul_sum, Equiv.sum_comp σ (fun ν ↦ flatPart X ν μ)]
    calc ∑ y : Torus4D N, frobNormSqC (stapledTransport X y μ)
        ≤ ∑ y : Torus4D N, 1 / 48
            * ∑ η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η μ = false),
              ∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4,
                frobNormSqC (transportTerm X y μ η σ k) :=
          Finset.sum_le_sum fun y _ ↦ hpt y
      _ = 1 / 48 * ∑ η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η μ = false),
            ∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4,
              ∑ y : Torus4D N, frobNormSqC (transportTerm X y μ η σ k) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
      _ ≤ 1 / 48 * ∑ η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η μ = false),
            ∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4, 4 * flatPart X (σ k) μ := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦
            Finset.sum_le_sum fun k _ ↦ hstep η (Finset.mem_filter.mp hη).2 σ k
      _ = 16 * ∑ ν : Fin 4, flatPart X ν μ := by
          simp only [hk4, Finset.sum_const, hface, hperm, nsmul_eq_mul]
          push_cast
          ring
  calc ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (stapledTransport X y μ)
      = ∑ μ : Fin 4, ∑ y : Torus4D N, frobNormSqC (stapledTransport X y μ) :=
        Finset.sum_comm
    _ ≤ ∑ μ : Fin 4, 16 * ∑ ν : Fin 4, flatPart X ν μ :=
        Finset.sum_le_sum fun μ _ ↦ hμ μ
    _ = 16 * flatFeynmanForm X := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        rfl

/-! ## SR5, SR6. The floor of the stapled rung and the weight of the mean part -/

/-- `SR5` (`flat_stapled_floor`). THE FLOOR OF THE RUNG OF THE STAPLED BLOCK MAP, UNIFORM IN
THE BOX: `min 1 (min (a/8) (1/256)) ‖X‖² ≤ flatFeynmanForm X + a Σ ‖stapledReading‖²`. -/
theorem flat_stapled_floor {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    {d : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    min 1 (min (a / 8) (1 / 256)) * linkL2NormSq X
      ≤ flatFeynmanForm X
        + a * ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (stapledReading X y μ) := by
  have hτ : ∑ y : Torus4D N, ∑ μ : Fin 4,
      frobNormSqC (((8 : ℝ) : ℂ) • stapledTransport X y μ) ≤ 1024 * flatFeynmanForm X := by
    simp only [frobNormSqC_real_smul, ← Finset.mul_sum]
    have h := sum_stapledTransport_le X
    have h64 : (8 : ℝ) ^ 2 = 64 := by norm_num
    rw [h64]
    linarith
  have h := flat_blockSum_perturbed_floor (a := a / 64) (C := 1024) (by positivity)
    (by norm_num) X (fun y μ ↦ ((8 : ℝ) : ℂ) • stapledTransport X y μ) hτ
  have hR : ∀ (y : Torus4D N) (μ : Fin 4), frobNormSqC (stapledReading X y μ)
      = 1 / 64 * frobNormSqC ((∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ))
          + ((8 : ℝ) : ℂ) • stapledTransport X y μ) := by
    intro y μ
    have e : stapledReading X y μ = ((1 / 8 : ℝ) : ℂ)
        • ((∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ))
          + ((8 : ℝ) : ℂ) • stapledTransport X y μ) := by
      unfold stapledReading
      have h18 : ((1 / 8 : ℝ) : ℂ) * ((8 : ℝ) : ℂ) = 1 := by
        push_cast
        norm_num
      rw [smul_add, smul_smul, h18, one_smul]
    rw [e, frobNormSqC_real_smul]
    norm_num
  simp only [hR, ← Finset.mul_sum]
  have h8 : 8 * (a / 64) = a / 8 := by ring
  have h4 : (4 : ℝ) / 1024 = 1 / 256 := by norm_num
  rw [h8, h4] at h
  linarith

/-- `SR6` (`sum_blockMean_le`). The part of the stapled reading along the direction has the
weight one quarter. -/
theorem sum_blockMean_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    {d : ℕ} (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    ∑ y : Torus4D N, ∑ μ : Fin 4,
        frobNormSqC (((1 / 8 : ℝ) : ℂ) • ∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ))
      ≤ 1 / 4 * linkL2NormSq X := by
  have hL2 : linkL2NormSq X = ∑ y : Torus4D N, ∑ μ : Fin 4, ∑ ε : Cube 4,
      frobNormSqC (X (blockSiteEquiv (y, ε), μ)) := by
    unfold linkL2NormSq
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp (blockSiteEquiv (N := N)),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
  rw [hL2, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  rw [frobNormSqC_real_smul]
  have h := frobNormSqC_sum_le (Finset.univ : Finset (Cube 4))
    (fun ε ↦ X (blockSiteEquiv (y, ε), μ))
  have hc : (Finset.univ : Finset (Cube 4)).card = 16 := by decide
  rw [hc] at h
  push_cast at h
  have h64 : ((1 : ℝ) / 8) ^ 2 = 1 / 64 := by norm_num
  rw [h64]
  linarith

end Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D
