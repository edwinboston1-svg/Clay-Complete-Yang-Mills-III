/-
  Aperanton/SlabPolynomialAlgebra4D.lean -- THE ALGEBRA OF SLAB POLYNOMIALS, AND THE CLUSTER
  INEQUALITY AT A POSITION OF THE TIME CIRCLE.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 55 (staked at 6a159e4fa2, before any code and before any run).  The lattice half of (T),
  sixth module.

  `SlabPolynomialCluster4D` reads the cluster inequality of the cold cube on ONE object: a finite
  combination of slab monomials of one width at the position `0`.  The polynomial of a chain of
  the cube field is a product of sums of affine functions of plaquette variables, at the time
  sites `k₀ ≥ 1`.  This module closes the slab polynomials under the operations those
  polynomials are made of, and moves the pair from the position `0` to a position `k₀`.

  WHAT IS PROVED.
   SA1.  `shift0Conf_reflLinkConfig0`: `shift0Conf k (reflLinkConfig0 U) =
         reflLinkConfig0 (shift0Conf (-k) U)` on every periodic lattice.
   SA2.  `wordProd_slabAdd`, `slabC_slabAdd`: two slabs of one width with their exponents added.
   SA3.  `sliceGen σ w k`, `layerGen τ w k`: the slab of width `w` whose only exponents are `σ`
         on the slice `k`, or `τ` on the layer `k`; their word products, widths and constants.
   SA4.  `IsWinPoly R β k₀ w C F`, with `const`, `add`, `smul`, `mul`, `mono`, `sum`, `prod`.
   SA5.  `isWinPoly_slicePlaq`, `isWinPoly_layerPlaq`: every plaquette variable of the window.
   SA6.  `IsWinPoly.abs_le`: `|F U| ≤ C` at `β ≥ 0`.
   SA7.  `ymExpect4D_pair_at`: for EVERY function `P` of the configuration,
         `E[P (shift k₀ (θU)) · P (shift k₀ (shift j U))] = E[P (θU) · P (shift (2 k₀ + j) U)]`.
   SA8.  `coldCube_winPoly_variance_cluster`: one cold box `N₀`, the torus of side `2^(k+1) N₀`,
         `F` with `IsWinPoly (k₀' + 1) w C`:
           `|E[F (θU) F (shift j U)] - E[F]^2| ≤
              (17/20)^(j / N₀) * max (E[F (θU) F U] - E[F]^2) 0 + 12 C^2 (17/20)^(2^k)`.

  WHAT IS NOT PROVED.  That the polynomial of a chain of the cube field is an `IsWinPoly` (the next
  module).  `MeshContraction`.  (UNB), (V), `hoffB`, `hrot`, `hUrsell4_lb`.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SlabPolynomialCluster4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.SlabPolynomialAlgebra4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D Aperanton.WeightedGramBlocks
open Aperanton.WeightedSliceTrace4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WordVarianceCluster4D Aperanton.ColdCubeVarianceRate4D
open Aperanton.SlabPolynomialCluster4D

noncomputable section

/-! ## Part 1. The reflection and the shift -/

/-- **SA1.** The site reflection turns a time shift into the opposite shift. -/
theorem shift0Conf_reflLinkConfig0 {N : Fin 4 → ℕ} {G : Type*} [Group G] (k : ℤ)
    (U : Link4D N → G) :
    shift0Conf k (reflLinkConfig0 U) = reflLinkConfig0 (shift0Conf (-k) U) := by
  funext e
  rcases e with ⟨x, μ⟩
  have hsite0 : Function.update (shift0Site k x) 0 (-(shift0Site k x) 0 - 1) =
      shift0Site (-k) (Function.update x 0 (-x 0 - 1)) := by
    funext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [shift0Site, Function.update_self, Int.cast_neg]
      ring
    · simp only [shift0Site, Function.update_of_ne hν]
  have hsite : reflSite0 (shift0Site k x) = shift0Site (-k) (reflSite0 x) := by
    funext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, shift0Site, Function.update_self, Int.cast_neg]
      ring
    · simp only [reflSite0, shift0Site, Function.update_of_ne hν]
  by_cases hμ : μ = 0
  · subst hμ
    show reflLinkConfig0 U (shift0Site k x, 0) = reflLinkConfig0 (shift0Conf (-k) U) (x, 0)
    simp only [reflLinkConfig0, reflLinkPerm0_apply, ↓reduceIte, shift0Conf]
    rw [hsite0]
  · show reflLinkConfig0 U (shift0Site k x, μ) = reflLinkConfig0 (shift0Conf (-k) U) (x, μ)
    simp only [reflLinkConfig0, reflLinkPerm0_apply, hμ, ↓reduceIte, shift0Conf]
    rw [hsite]

/-! ## Part 2. Slabs of one width -/

section Slabs

variable {L : ℕ} {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

lemma sliceProd_add (x : Plaquette4D (cons4 L Ms) → ℝ) (t : ZMod L)
    (sp sp' : Plaquette3D Ms → ℕ) :
    sliceProd x t (sp + sp') = sliceProd x t sp * sliceProd x t sp' := by
  unfold sliceProd
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun q _ ↦ pow_add _ _ _

lemma layerProd_add (x : Plaquette4D (cons4 L Ms) → ℝ) (t : ZMod L) (tl tl' : Link3D Ms → ℕ) :
    layerProd x t (tl + tl') = layerProd x t tl * layerProd x t tl' := by
  unfold layerProd
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ ↦ pow_add _ _ _

lemma sliceProd_single [DecidableEq (Plaquette3D Ms)] (x : Plaquette4D (cons4 L Ms) → ℝ)
    (t : ZMod L) (q : Plaquette3D Ms) :
    sliceProd x t (Pi.single q 1) = x (plaqSplitEquiv L Ms (Sum.inr (t, q))) := by
  unfold sliceProd
  rw [Finset.prod_eq_single q]
  · rw [Pi.single_eq_same, pow_one]
  · intro q' _ hq'
    rw [Pi.single_eq_of_ne hq', pow_zero]
  · intro h
    exact absurd (Finset.mem_univ q) h

lemma layerProd_single [DecidableEq (Link3D Ms)] (x : Plaquette4D (cons4 L Ms) → ℝ)
    (t : ZMod L) (e : Link3D Ms) :
    layerProd x t (Pi.single e 1) = x (plaqSplitEquiv L Ms (Sum.inl (t, e))) := by
  unfold layerProd
  rw [Finset.prod_eq_single e]
  · rw [Pi.single_eq_same, pow_one]
  · intro e' _ he'
    rw [Pi.single_eq_of_ne he', pow_zero]
  · intro h
    exact absurd (Finset.mem_univ e) h

lemma tailProd_zero (x : Plaquette4D (cons4 L Ms) → ℝ) (w : ℕ) :
    ∀ t : ZMod L,
      tailProd x t (List.replicate w ((0 : Link3D Ms → ℕ), (0 : Plaquette3D Ms → ℕ))) = 1 := by
  induction w with
  | zero =>
    intro t
    rfl
  | succ w ih =>
    intro t
    show layerProd x t (0 : Link3D Ms → ℕ) * sliceProd x (t + 1) (0 : Plaquette3D Ms → ℕ) *
      tailProd x (t + 1) (List.replicate w ((0 : Link3D Ms → ℕ), (0 : Plaquette3D Ms → ℕ))) = 1
    rw [layerProd_zero, sliceProd_zero, ih, one_mul, one_mul]

/-- The slab of width `w` with no exponent. -/
def zeroSlab (w : ℕ) : SlabTail Ms × (Plaquette3D Ms → ℕ) :=
  (List.replicate w ((0 : Link3D Ms → ℕ), (0 : Plaquette3D Ms → ℕ)), 0)

omit [∀ a, NeZero (Ms a)] in
lemma zeroSlab_length (w : ℕ) : (zeroSlab (Ms := Ms) w).1.length = w :=
  List.length_replicate

lemma wordProd_zeroSlab (x : Plaquette4D (cons4 L Ms) → ℝ) (w : ℕ) (t : ZMod L) :
    wordProd x t (slabWord (zeroSlab (Ms := Ms) w).1 (zeroSlab (Ms := Ms) w).2) = 1 := by
  rw [wordProd_slabWord]
  show sliceProd x t (0 : Plaquette3D Ms → ℕ) *
    tailProd x t (List.replicate w ((0 : Link3D Ms → ℕ), (0 : Plaquette3D Ms → ℕ))) = 1
  rw [sliceProd_zero, tailProd_zero, one_mul]

/-- The exponents of two tails added, layer by layer and slice by slice. -/
def tailAdd (l l' : SlabTail Ms) : SlabTail Ms :=
  List.zipWith (fun p p' ↦ (p.1 + p'.1, p.2 + p'.2)) l l'

omit [∀ a, NeZero (Ms a)] in
lemma tailAdd_length (l l' : SlabTail Ms) (h : l.length = l'.length) :
    (tailAdd l l').length = l.length := by
  unfold tailAdd
  rw [List.length_zipWith, h, Nat.min_self]

lemma tailProd_tailAdd (x : Plaquette4D (cons4 L Ms) → ℝ) :
    ∀ (l l' : SlabTail Ms), l.length = l'.length → ∀ t : ZMod L,
      tailProd x t (tailAdd l l') = tailProd x t l * tailProd x t l' := by
  intro l
  induction l with
  | nil =>
    intro l' h t
    cases l' with
    | nil =>
      show (1 : ℝ) = 1 * 1
      rw [one_mul]
    | cons p' l' => exact absurd h (by simp)
  | cons p l ih =>
    intro l' h t
    cases l' with
    | nil => exact absurd h (by simp)
    | cons p' l' =>
      have h' : l.length = l'.length := by simpa using h
      show layerProd x t (p.1 + p'.1) * sliceProd x (t + 1) (p.2 + p'.2) *
          tailProd x (t + 1) (tailAdd l l') =
        layerProd x t p.1 * sliceProd x (t + 1) p.2 * tailProd x (t + 1) l *
          (layerProd x t p'.1 * sliceProd x (t + 1) p'.2 * tailProd x (t + 1) l')
      rw [layerProd_add, sliceProd_add, ih l' h' (t + 1)]
      ring

/-- **SA2.** The slab with the exponents of two slabs added. -/
def slabAdd (s s' : SlabTail Ms × (Plaquette3D Ms → ℕ)) : SlabTail Ms × (Plaquette3D Ms → ℕ) :=
  (tailAdd s.1 s'.1, s.2 + s'.2)

omit [∀ a, NeZero (Ms a)] in
lemma slabAdd_length (s s' : SlabTail Ms × (Plaquette3D Ms → ℕ))
    (h : s.1.length = s'.1.length) : (slabAdd s s').1.length = s.1.length :=
  tailAdd_length s.1 s'.1 h

/-- **SA2.** The word product of the sum of two slabs of one width is the product. -/
theorem wordProd_slabAdd (x : Plaquette4D (cons4 L Ms) → ℝ)
    (s s' : SlabTail Ms × (Plaquette3D Ms → ℕ)) (h : s.1.length = s'.1.length) (t : ZMod L) :
    wordProd x t (slabWord (slabAdd s s').1 (slabAdd s s').2) =
      wordProd x t (slabWord s.1 s.2) * wordProd x t (slabWord s'.1 s'.2) := by
  rw [wordProd_slabWord, wordProd_slabWord, wordProd_slabWord]
  show sliceProd x t (s.2 + s'.2) * tailProd x t (tailAdd s.1 s'.1) =
    sliceProd x t s.2 * tailProd x t s.1 * (sliceProd x t s'.2 * tailProd x t s'.1)
  rw [sliceProd_add, tailProd_tailAdd x s.1 s'.1 h t]
  ring

/-- The slab of width `w` whose only exponents are `σ` on the slice `k` (arguments `k`, `w`). -/
def sliceGenAux (σ : Plaquette3D Ms → ℕ) : ℕ → ℕ → SlabTail Ms × (Plaquette3D Ms → ℕ)
  | 0, w => (List.replicate w ((0 : Link3D Ms → ℕ), (0 : Plaquette3D Ms → ℕ)), σ)
  | _ + 1, 0 => ([], 0)
  | k + 1, w + 1 =>
    (((0 : Link3D Ms → ℕ), (sliceGenAux σ k w).2) :: (sliceGenAux σ k w).1, 0)

/-- **SA3.** The slab of width `w` whose only exponents are `σ` on the slice `k`. -/
def sliceGen (σ : Plaquette3D Ms → ℕ) (w k : ℕ) : SlabTail Ms × (Plaquette3D Ms → ℕ) :=
  sliceGenAux σ k w

omit [∀ a, NeZero (Ms a)] in
lemma sliceGenAux_length (σ : Plaquette3D Ms → ℕ) :
    ∀ k w : ℕ, (sliceGenAux σ k w).1.length = w := by
  intro k
  induction k with
  | zero =>
    intro w
    exact List.length_replicate
  | succ k ih =>
    intro w
    cases w with
    | zero => rfl
    | succ w =>
      show (sliceGenAux σ k w).1.length + 1 = w + 1
      rw [ih w]

omit [∀ a, NeZero (Ms a)] in
lemma sliceGen_length (σ : Plaquette3D Ms → ℕ) (w k : ℕ) : (sliceGen σ w k).1.length = w :=
  sliceGenAux_length σ k w

lemma wordProd_sliceGenAux (x : Plaquette4D (cons4 L Ms) → ℝ) (σ : Plaquette3D Ms → ℕ) :
    ∀ k w : ℕ, k ≤ w → ∀ t : ZMod L,
      wordProd x t (slabWord (sliceGenAux σ k w).1 (sliceGenAux σ k w).2) =
        sliceProd x (t + (k : ZMod L)) σ := by
  intro k
  induction k with
  | zero =>
    intro w _ t
    rw [wordProd_slabWord]
    show sliceProd x t σ *
      tailProd x t (List.replicate w ((0 : Link3D Ms → ℕ), (0 : Plaquette3D Ms → ℕ))) =
        sliceProd x (t + ((0 : ℕ) : ZMod L)) σ
    rw [tailProd_zero, mul_one, Nat.cast_zero, add_zero]
  | succ k ih =>
    intro w hk t
    cases w with
    | zero => exact absurd hk (by omega)
    | succ w =>
      show stepProd x t (0 : Step Ms) *
        wordProd x (t + 1) (slabWord (sliceGenAux σ k w).1 (sliceGenAux σ k w).2) =
          sliceProd x (t + ((k + 1 : ℕ) : ZMod L)) σ
      rw [stepProd_zero, one_mul, ih w (by omega) (t + 1)]
      congr 1
      push_cast
      ring

/-- **SA3.** The word product of the slab with exponents on one slice. -/
theorem wordProd_sliceGen (x : Plaquette4D (cons4 L Ms) → ℝ) (σ : Plaquette3D Ms → ℕ)
    {w k : ℕ} (hk : k ≤ w) (t : ZMod L) :
    wordProd x t (slabWord (sliceGen σ w k).1 (sliceGen σ w k).2) =
      sliceProd x (t + (k : ZMod L)) σ :=
  wordProd_sliceGenAux x σ k w hk t

/-- The slab of width `w` whose only exponents are `τ` on the layer `k` (arguments `k`, `w`). -/
def layerGenAux (τ : Link3D Ms → ℕ) : ℕ → ℕ → SlabTail Ms × (Plaquette3D Ms → ℕ)
  | _, 0 => ([], 0)
  | 0, w + 1 =>
    ((τ, (0 : Plaquette3D Ms → ℕ)) ::
      List.replicate w ((0 : Link3D Ms → ℕ), (0 : Plaquette3D Ms → ℕ)), 0)
  | k + 1, w + 1 =>
    (((0 : Link3D Ms → ℕ), (layerGenAux τ k w).2) :: (layerGenAux τ k w).1, 0)

/-- **SA3.** The slab of width `w` whose only exponents are `τ` on the layer `k`. -/
def layerGen (τ : Link3D Ms → ℕ) (w k : ℕ) : SlabTail Ms × (Plaquette3D Ms → ℕ) :=
  layerGenAux τ k w

omit [∀ a, NeZero (Ms a)] in
lemma layerGenAux_length (τ : Link3D Ms → ℕ) :
    ∀ k w : ℕ, (layerGenAux τ k w).1.length = w := by
  intro k
  induction k with
  | zero =>
    intro w
    cases w with
    | zero => rfl
    | succ w =>
      show (List.replicate w ((0 : Link3D Ms → ℕ), (0 : Plaquette3D Ms → ℕ))).length + 1 = w + 1
      rw [List.length_replicate]
  | succ k ih =>
    intro w
    cases w with
    | zero => rfl
    | succ w =>
      show (layerGenAux τ k w).1.length + 1 = w + 1
      rw [ih w]

omit [∀ a, NeZero (Ms a)] in
lemma layerGen_length (τ : Link3D Ms → ℕ) (w k : ℕ) : (layerGen τ w k).1.length = w :=
  layerGenAux_length τ k w

lemma wordProd_layerGenAux (x : Plaquette4D (cons4 L Ms) → ℝ) (τ : Link3D Ms → ℕ) :
    ∀ k w : ℕ, k < w → ∀ t : ZMod L,
      wordProd x t (slabWord (layerGenAux τ k w).1 (layerGenAux τ k w).2) =
        layerProd x (t + (k : ZMod L)) τ := by
  intro k
  induction k with
  | zero =>
    intro w hk t
    cases w with
    | zero => exact absurd hk (by omega)
    | succ w =>
      show stepProd x t ((0 : Plaquette3D Ms → ℕ), τ) *
        wordProd x (t + 1) (slabWord (zeroSlab (Ms := Ms) w).1 (zeroSlab (Ms := Ms) w).2) =
          layerProd x (t + ((0 : ℕ) : ZMod L)) τ
      rw [wordProd_zeroSlab, mul_one, Nat.cast_zero, add_zero]
      show sliceProd x t (0 : Plaquette3D Ms → ℕ) * layerProd x t τ = layerProd x t τ
      rw [sliceProd_zero, one_mul]
  | succ k ih =>
    intro w hk t
    cases w with
    | zero => exact absurd hk (by omega)
    | succ w =>
      show stepProd x t (0 : Step Ms) *
        wordProd x (t + 1) (slabWord (layerGenAux τ k w).1 (layerGenAux τ k w).2) =
          layerProd x (t + ((k + 1 : ℕ) : ZMod L)) τ
      rw [stepProd_zero, one_mul, ih w (by omega) (t + 1)]
      congr 1
      push_cast
      ring

/-- **SA3.** The word product of the slab with exponents on one layer. -/
theorem wordProd_layerGen (x : Plaquette4D (cons4 L Ms) → ℝ) (τ : Link3D Ms → ℕ)
    {w k : ℕ} (hk : k < w) (t : ZMod L) :
    wordProd x t (slabWord (layerGen τ w k).1 (layerGen τ w k).2) =
      layerProd x (t + (k : ZMod L)) τ :=
  wordProd_layerGenAux x τ k w hk t

end Slabs

/-! ### The constants -/

section Constants

variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

lemma slabC_nonneg {β : ℝ} (hβ : 0 ≤ β) (d : ℕ) (l : SlabTail Ms) :
    ∀ o : Plaquette3D Ms → ℕ, 0 ≤ slabC β d l o := by
  induction l with
  | nil =>
    intro o
    exact sliceB_nonneg hβ d o
  | cons p l ih =>
    intro o
    exact mul_nonneg (mul_nonneg (sliceB_nonneg hβ d o) (layerB_nonneg hβ d p.1)) (ih p.2)

theorem slabC_slabAdd (β : ℝ) (d : ℕ) (s s' : SlabTail Ms × (Plaquette3D Ms → ℕ))
    (h : s.1.length = s'.1.length) :
    slabC β d (slabAdd s s').1 (slabAdd s s').2 = slabC β d s.1 s.2 * slabC β d s'.1 s'.2 := by
  rw [← wordProd_const_slabWord (L := 1) β d (slabAdd s s').1 (slabAdd s s').2 0,
    ← wordProd_const_slabWord (L := 1) β d s.1 s.2 0,
    ← wordProd_const_slabWord (L := 1) β d s'.1 s'.2 0]
  exact wordProd_slabAdd _ s s' h 0

lemma slabC_zeroSlab (β : ℝ) (d : ℕ) (w : ℕ) :
    slabC β d (zeroSlab (Ms := Ms) w).1 (zeroSlab (Ms := Ms) w).2 = 1 := by
  rw [← wordProd_const_slabWord (L := 1) β d (zeroSlab (Ms := Ms) w).1 (zeroSlab (Ms := Ms) w).2 0]
  exact wordProd_zeroSlab _ w 0

lemma slabC_sliceGen (β : ℝ) (d : ℕ) (σ : Plaquette3D Ms → ℕ) {w k : ℕ} (hk : k ≤ w) :
    slabC β d (sliceGen σ w k).1 (sliceGen σ w k).2 = sliceB β d σ := by
  rw [← wordProd_const_slabWord (L := 1) β d (sliceGen σ w k).1 (sliceGen σ w k).2 0,
    wordProd_sliceGen _ σ hk 0]
  rfl

lemma slabC_layerGen (β : ℝ) (d : ℕ) (τ : Link3D Ms → ℕ) {w k : ℕ} (hk : k < w) :
    slabC β d (layerGen τ w k).1 (layerGen τ w k).2 = layerB β d τ := by
  rw [← wordProd_const_slabWord (L := 1) β d (layerGen τ w k).1 (layerGen τ w k).2 0,
    wordProd_layerGen _ τ hk 0]
  rfl

lemma sliceB_single [DecidableEq (Plaquette3D Ms)] (β : ℝ) (d : ℕ) (q : Plaquette3D Ms) :
    sliceB β d (Pi.single q 1) = β * (2 * (d : ℝ) + 1) := by
  unfold sliceB
  rw [Finset.prod_eq_single q]
  · rw [Pi.single_eq_same, pow_one]
  · intro q' _ hq'
    rw [Pi.single_eq_of_ne hq', pow_zero]
  · intro h
    exact absurd (Finset.mem_univ q) h

lemma layerB_single [DecidableEq (Link3D Ms)] (β : ℝ) (d : ℕ) (e : Link3D Ms) :
    layerB β d (Pi.single e 1) = β * (2 * (d : ℝ) + 1) := by
  unfold layerB
  rw [Finset.prod_eq_single e]
  · rw [Pi.single_eq_same, pow_one]
  · intro e' _ he'
    rw [Pi.single_eq_of_ne he', pow_zero]
  · intro h
    exact absurd (Finset.mem_univ e) h

end Constants

/-! ## Part 3. Polynomials of a time window -/

section WinPoly

variable (G : Type*) [Group G] [TopologicalSpace G]

variable {L : ℕ} [NeZero L] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d : ℕ}

lemma slabMono_eq_wordProd (R : ContUnitaryRep G d) (β : ℝ)
    (s : SlabTail Ms × (Plaquette3D Ms → ℕ)) (hlen : s.1.length + 1 ≤ L)
    (V : Link4D (cons4 L Ms) → G) :
    slabMono G R β s V = wordProd (plaqW G R β V) 0 (slabWord s.1 s.2) :=
  plaqMono_wordIdx_eq_wordProd G R β (slabWord s.1 s.2) (by rw [slabWord_length]; exact hlen) V

lemma slabMono_slabAdd (R : ContUnitaryRep G d) (β : ℝ)
    (s s' : SlabTail Ms × (Plaquette3D Ms → ℕ)) (h : s.1.length = s'.1.length)
    (hlen : s.1.length + 1 ≤ L) (V : Link4D (cons4 L Ms) → G) :
    slabMono G R β (slabAdd s s') V = slabMono G R β s V * slabMono G R β s' V := by
  rw [slabMono_eq_wordProd G R β (slabAdd s s') (by rw [slabAdd_length s s' h]; exact hlen),
    slabMono_eq_wordProd G R β s hlen, slabMono_eq_wordProd G R β s' (by rw [← h]; exact hlen)]
  exact wordProd_slabAdd _ s s' h 0

lemma slabMono_zeroSlab (R : ContUnitaryRep G d) (β : ℝ) (w : ℕ) (hwL : w + 1 ≤ L)
    (V : Link4D (cons4 L Ms) → G) : slabMono G R β (zeroSlab (Ms := Ms) w) V = 1 := by
  rw [slabMono_eq_wordProd G R β _ (by rw [zeroSlab_length]; exact hwL)]
  exact wordProd_zeroSlab _ w 0

/-- **SA4. A POLYNOMIAL OF A TIME WINDOW**: for a finite family of slabs of width `w` whose
constants weigh at most `C`, the slab polynomial read `k₀` slices up. -/
def IsWinPoly (R : ContUnitaryRep G d) (β : ℝ) (k₀ w : ℕ) (C : ℝ)
    (F : (Link4D (cons4 L Ms) → G) → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ),
    (∀ i, (sl i).1.length = w) ∧ (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) ≤ C ∧
      ∀ U, F U = slabPoly G R β sl a (shift0Conf (k₀ : ℤ) U)

variable {G}

theorem IsWinPoly.mono {R : ContUnitaryRep G d} {β : ℝ} {k₀ w : ℕ} {C C' : ℝ}
    {F : (Link4D (cons4 L Ms) → G) → ℝ} (h : IsWinPoly G R β k₀ w C F) (hC : C ≤ C') :
    IsWinPoly G R β k₀ w C' F := by
  obtain ⟨ι, _, sl, a, hw, hS, hF⟩ := h
  exact ⟨ι, inferInstance, sl, a, hw, hS.trans hC, hF⟩

theorem IsWinPoly.const (R : ContUnitaryRep G d) (β : ℝ) (k₀ w : ℕ) (hwL : w + 1 ≤ L) (c : ℝ) :
    IsWinPoly G R β k₀ w |c| (fun _ : Link4D (cons4 L Ms) → G ↦ c) := by
  refine ⟨Unit, inferInstance, fun _ ↦ zeroSlab w, fun _ ↦ c, fun _ ↦ zeroSlab_length w, ?_,
    fun U ↦ ?_⟩
  · refine le_of_eq ?_
    show ∑ _i : Unit, |c| * slabC β d (zeroSlab (Ms := Ms) w).1 (zeroSlab (Ms := Ms) w).2 = |c|
    rw [Fintype.sum_unique, slabC_zeroSlab, mul_one]
  · show c = ∑ _i : Unit, c * slabMono G R β (zeroSlab (Ms := Ms) w) (shift0Conf (k₀ : ℤ) U)
    rw [Fintype.sum_unique, slabMono_zeroSlab G R β w hwL, mul_one]

theorem IsWinPoly.add {R : ContUnitaryRep G d} {β : ℝ} {k₀ w : ℕ} {C C' : ℝ}
    {F F' : (Link4D (cons4 L Ms) → G) → ℝ} (h : IsWinPoly G R β k₀ w C F)
    (h' : IsWinPoly G R β k₀ w C' F') :
    IsWinPoly G R β k₀ w (C + C') (fun U ↦ F U + F' U) := by
  obtain ⟨ι, _, sl, a, hw, hS, hF⟩ := h
  obtain ⟨κ, _, sl', a', hw', hS', hF'⟩ := h'
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim sl sl', Sum.elim a a', ?_, ?_, fun U ↦ ?_⟩
  · rintro (i | j)
    · exact hw i
    · exact hw' j
  · rw [Fintype.sum_sum_type]
    exact add_le_add hS hS'
  · show F U + F' U = ∑ z : ι ⊕ κ,
      Sum.elim a a' z * slabMono G R β (Sum.elim sl sl' z) (shift0Conf (k₀ : ℤ) U)
    rw [Fintype.sum_sum_type, hF U, hF' U]
    rfl

theorem IsWinPoly.smul {R : ContUnitaryRep G d} {β : ℝ} {k₀ w : ℕ} {C : ℝ}
    {F : (Link4D (cons4 L Ms) → G) → ℝ} (c : ℝ) (h : IsWinPoly G R β k₀ w C F) :
    IsWinPoly G R β k₀ w (|c| * C) (fun U ↦ c * F U) := by
  obtain ⟨ι, _, sl, a, hw, hS, hF⟩ := h
  refine ⟨ι, inferInstance, sl, fun i ↦ c * a i, hw, ?_, fun U ↦ ?_⟩
  · calc ∑ i, |c * a i| * slabC β d (sl i).1 (sl i).2
        = |c| * ∑ i, |a i| * slabC β d (sl i).1 (sl i).2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul]
          ring
      _ ≤ |c| * C := mul_le_mul_of_nonneg_left hS (abs_nonneg c)
  · show c * F U = ∑ i, c * a i * slabMono G R β (sl i) (shift0Conf (k₀ : ℤ) U)
    rw [hF U]
    show c * ∑ i, a i * slabMono G R β (sl i) (shift0Conf (k₀ : ℤ) U) =
      ∑ i, c * a i * slabMono G R β (sl i) (shift0Conf (k₀ : ℤ) U)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem IsWinPoly.mul {R : ContUnitaryRep G d} {β : ℝ} (hβ : 0 ≤ β) {k₀ w : ℕ}
    (hwL : w + 1 ≤ L) {C C' : ℝ} {F F' : (Link4D (cons4 L Ms) → G) → ℝ}
    (h : IsWinPoly G R β k₀ w C F) (h' : IsWinPoly G R β k₀ w C' F') :
    IsWinPoly G R β k₀ w (C * C') (fun U ↦ F U * F' U) := by
  obtain ⟨ι, _, sl, a, hw, hS, hF⟩ := h
  obtain ⟨κ, _, sl', a', hw', hS', hF'⟩ := h'
  have hlen : ∀ (i : ι) (j : κ), (sl i).1.length = (sl' j).1.length := fun i j ↦ by
    rw [hw i, hw' j]
  have hS0 : 0 ≤ ∑ i, |a i| * slabC β d (sl i).1 (sl i).2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (slabC_nonneg hβ d _ _)
  have hS0' : 0 ≤ ∑ j, |a' j| * slabC β d (sl' j).1 (sl' j).2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (slabC_nonneg hβ d _ _)
  refine ⟨ι × κ, inferInstance, fun z ↦ slabAdd (sl z.1) (sl' z.2), fun z ↦ a z.1 * a' z.2,
    ?_, ?_, fun U ↦ ?_⟩
  · intro z
    rw [slabAdd_length _ _ (hlen z.1 z.2), hw z.1]
  · calc ∑ z : ι × κ, |a z.1 * a' z.2| *
          slabC β d (slabAdd (sl z.1) (sl' z.2)).1 (slabAdd (sl z.1) (sl' z.2)).2
        = (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) *
            ∑ j, |a' j| * slabC β d (sl' j).1 (sl' j).2 := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          show |a i * a' j| * slabC β d (slabAdd (sl i) (sl' j)).1 (slabAdd (sl i) (sl' j)).2 =
            |a i| * slabC β d (sl i).1 (sl i).2 * (|a' j| * slabC β d (sl' j).1 (sl' j).2)
          rw [abs_mul, slabC_slabAdd β d (sl i) (sl' j) (hlen i j)]
          ring
      _ ≤ C * C' := mul_le_mul hS hS' hS0' (le_trans hS0 hS)
  · show F U * F' U = ∑ z : ι × κ, a z.1 * a' z.2 *
      slabMono G R β (slabAdd (sl z.1) (sl' z.2)) (shift0Conf (k₀ : ℤ) U)
    rw [hF U, hF' U]
    show (∑ i, a i * slabMono G R β (sl i) (shift0Conf (k₀ : ℤ) U)) *
        (∑ j, a' j * slabMono G R β (sl' j) (shift0Conf (k₀ : ℤ) U)) =
      ∑ z : ι × κ, a z.1 * a' z.2 *
        slabMono G R β (slabAdd (sl z.1) (sl' z.2)) (shift0Conf (k₀ : ℤ) U)
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    show a i * slabMono G R β (sl i) (shift0Conf (k₀ : ℤ) U) *
        (a' j * slabMono G R β (sl' j) (shift0Conf (k₀ : ℤ) U)) =
      a i * a' j * slabMono G R β (slabAdd (sl i) (sl' j)) (shift0Conf (k₀ : ℤ) U)
    rw [slabMono_slabAdd G R β (sl i) (sl' j) (hlen i j) (by rw [hw i]; exact hwL)]
    ring

theorem IsWinPoly.sum (R : ContUnitaryRep G d) (β : ℝ) (k₀ w : ℕ) (hwL : w + 1 ≤ L)
    {κ : Type*} (s : Finset κ) (C : κ → ℝ) (F : κ → (Link4D (cons4 L Ms) → G) → ℝ)
    (h : ∀ j ∈ s, IsWinPoly G R β k₀ w (C j) (F j)) :
    IsWinPoly G R β k₀ w (∑ j ∈ s, C j) (fun U ↦ ∑ j ∈ s, F j U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := IsWinPoly.const (G := G) (L := L) (Ms := Ms) R β k₀ w hwL 0
    rw [abs_zero] at h0
    have hfun : (fun U : Link4D (cons4 L Ms) → G ↦ ∑ j ∈ (∅ : Finset κ), F j U) = fun _ ↦ 0 := by
      funext U
      rw [Finset.sum_empty]
    rw [Finset.sum_empty, hfun]
    exact h0
  | @insert j s hj ih =>
    have hfun : (fun U : Link4D (cons4 L Ms) → G ↦ ∑ i ∈ insert j s, F i U) =
        fun U ↦ F j U + ∑ i ∈ s, F i U := by
      funext U
      rw [Finset.sum_insert hj]
    rw [Finset.sum_insert hj, hfun]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem IsWinPoly.prod {R : ContUnitaryRep G d} {β : ℝ} (hβ : 0 ≤ β) {k₀ w : ℕ}
    (hwL : w + 1 ≤ L) :
    ∀ (r : ℕ) (C : Fin r → ℝ) (F : Fin r → (Link4D (cons4 L Ms) → G) → ℝ),
      (∀ i, IsWinPoly G R β k₀ w (C i) (F i)) →
        IsWinPoly G R β k₀ w (∏ i, C i) (fun U ↦ ∏ i, F i U) := by
  intro r
  induction r with
  | zero =>
    intro C F _
    have h1 := IsWinPoly.const (G := G) (L := L) (Ms := Ms) R β k₀ w hwL 1
    rw [abs_one] at h1
    have hfun : (fun U : Link4D (cons4 L Ms) → G ↦ ∏ i : Fin 0, F i U) = fun _ ↦ 1 := by
      funext U
      rw [Fin.prod_univ_zero]
    rw [Fin.prod_univ_zero, hfun]
    exact h1
  | succ r ih =>
    intro C F h
    have hfun : (fun U : Link4D (cons4 L Ms) → G ↦ ∏ i : Fin (r + 1), F i U) =
        fun U ↦ F 0 U * ∏ i : Fin r, F i.succ U := by
      funext U
      rw [Fin.prod_univ_succ]
    rw [Fin.prod_univ_succ, hfun]
    exact (h 0).mul hβ hwL (ih (fun i ↦ C i.succ) (fun i ↦ F i.succ) fun i ↦ h i.succ)

/-- **SA5.** A plaquette variable of a slice of the window. -/
theorem isWinPoly_slicePlaq (R : ContUnitaryRep G d) (β : ℝ) (k₀ : ℕ) {w k : ℕ} (hk : k ≤ w)
    (hwL : w + 1 ≤ L) (q : Plaquette3D Ms) :
    IsWinPoly G R β k₀ w (β * (2 * (d : ℝ) + 1))
      (fun U : Link4D (cons4 L Ms) → G ↦
        plaqW G R β U (plaqSplitEquiv L Ms (Sum.inr (((k₀ + k : ℕ) : ZMod L), q)))) := by
  classical
  refine ⟨Unit, inferInstance, fun _ ↦ sliceGen (Pi.single q 1) w k, fun _ ↦ 1,
    fun _ ↦ sliceGen_length _ w k, ?_, fun U ↦ ?_⟩
  · refine le_of_eq ?_
    show ∑ _i : Unit, |(1 : ℝ)| * slabC β d (sliceGen (Pi.single q 1) w k).1
      (sliceGen (Pi.single q 1) w k).2 = β * (2 * (d : ℝ) + 1)
    rw [Fintype.sum_unique, abs_one, one_mul, slabC_sliceGen β d _ hk, sliceB_single]
  · show plaqW G R β U (plaqSplitEquiv L Ms (Sum.inr (((k₀ + k : ℕ) : ZMod L), q))) =
      ∑ _i : Unit, 1 * slabMono G R β (sliceGen (Pi.single q 1) w k) (shift0Conf (k₀ : ℤ) U)
    have e : (0 : ZMod L) + (k : ZMod L) + (((k₀ : ℕ) : ℤ) : ZMod L) =
        ((k₀ + k : ℕ) : ZMod L) := by
      push_cast
      ring
    rw [Fintype.sum_unique, one_mul,
      slabMono_eq_wordProd G R β _ (by rw [sliceGen_length]; exact hwL),
      wordProd_sliceGen _ _ hk 0, plaqW_shift0Conf, sliceProd_shift, sliceProd_single, e]

/-- **SA5.** A plaquette variable of a layer of the window. -/
theorem isWinPoly_layerPlaq (R : ContUnitaryRep G d) (β : ℝ) (k₀ : ℕ) {w k : ℕ} (hk : k < w)
    (hwL : w + 1 ≤ L) (e : Link3D Ms) :
    IsWinPoly G R β k₀ w (β * (2 * (d : ℝ) + 1))
      (fun U : Link4D (cons4 L Ms) → G ↦
        plaqW G R β U (plaqSplitEquiv L Ms (Sum.inl (((k₀ + k : ℕ) : ZMod L), e)))) := by
  classical
  refine ⟨Unit, inferInstance, fun _ ↦ layerGen (Pi.single e 1) w k, fun _ ↦ 1,
    fun _ ↦ layerGen_length _ w k, ?_, fun U ↦ ?_⟩
  · refine le_of_eq ?_
    show ∑ _i : Unit, |(1 : ℝ)| * slabC β d (layerGen (Pi.single e 1) w k).1
      (layerGen (Pi.single e 1) w k).2 = β * (2 * (d : ℝ) + 1)
    rw [Fintype.sum_unique, abs_one, one_mul, slabC_layerGen β d _ hk, layerB_single]
  · show plaqW G R β U (plaqSplitEquiv L Ms (Sum.inl (((k₀ + k : ℕ) : ZMod L), e))) =
      ∑ _i : Unit, 1 * slabMono G R β (layerGen (Pi.single e 1) w k) (shift0Conf (k₀ : ℤ) U)
    have e0 : (0 : ZMod L) + (k : ZMod L) + (((k₀ : ℕ) : ℤ) : ZMod L) =
        ((k₀ + k : ℕ) : ZMod L) := by
      push_cast
      ring
    rw [Fintype.sum_unique, one_mul,
      slabMono_eq_wordProd G R β _ (by rw [layerGen_length]; exact hwL),
      wordProd_layerGen _ _ hk 0, plaqW_shift0Conf, layerProd_shift, layerProd_single, e0]

/-- **SA6.** The sup bound of a polynomial of a window. -/
theorem IsWinPoly.abs_le {R : ContUnitaryRep G d} {β : ℝ} (hβ : 0 ≤ β) {k₀ w : ℕ}
    (hwL : w + 1 ≤ L) {C : ℝ} {F : (Link4D (cons4 L Ms) → G) → ℝ}
    (h : IsWinPoly G R β k₀ w C F) (U : Link4D (cons4 L Ms) → G) : |F U| ≤ C := by
  obtain ⟨ι, _, sl, a, hw, hS, hF⟩ := h
  rw [hF U]
  exact (abs_slabPoly_le G R hβ sl a hw hwL _).trans hS

end WinPoly

/-! ## Part 4. The pair at a position, and the cluster inequality -/

section Pair

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **SA7. THE PAIR AT A POSITION.**  For every function of the configuration read `k₀` slices
up: its reflected pair at the shift `j` is the pair of the function at the shift `2 k₀ + j`. -/
theorem ymExpect4D_pair_at (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (P : (Link4D N → G) → ℝ) (k₀ j : ℕ) :
    ymExpect4D G s β N (fun U ↦
        P (shift0Conf (k₀ : ℤ) (reflLinkConfig0 U)) *
          P (shift0Conf (k₀ : ℤ) (shift0Conf (j : ℤ) U))) =
      ymExpect4D G s β N (fun U ↦
        P (reflLinkConfig0 U) * P (shift0Conf ((2 * k₀ + j : ℕ) : ℤ) U)) := by
  have hfun : (fun U : Link4D N → G ↦
      P (shift0Conf (k₀ : ℤ) (reflLinkConfig0 U)) *
        P (shift0Conf (k₀ : ℤ) (shift0Conf (j : ℤ) U))) =
      fun U ↦ (fun V : Link4D N → G ↦
        P (reflLinkConfig0 V) * P (shift0Conf ((2 * k₀ + j : ℕ) : ℤ) V))
          (shift0Conf (-(k₀ : ℤ)) U) := by
    funext U
    show P (shift0Conf (k₀ : ℤ) (reflLinkConfig0 U)) *
        P (shift0Conf (k₀ : ℤ) (shift0Conf (j : ℤ) U)) =
      P (reflLinkConfig0 (shift0Conf (-(k₀ : ℤ)) U)) *
        P (shift0Conf ((2 * k₀ + j : ℕ) : ℤ) (shift0Conf (-(k₀ : ℤ)) U))
    have e : ((2 * k₀ + j : ℕ) : ℤ) + -(k₀ : ℤ) = (k₀ : ℤ) + (j : ℤ) := by
      push_cast
      ring
    rw [shift0Conf_reflLinkConfig0, shift0Conf_shift0Conf, shift0Conf_shift0Conf, e]
  rw [hfun]
  exact ymExpect4D_shift0Conf G s β N (-(k₀ : ℤ))
    (fun V : Link4D N → G ↦
      P (reflLinkConfig0 V) * P (shift0Conf ((2 * k₀ + j : ℕ) : ℤ) V))

/-- **SA8. THE CLUSTER INEQUALITY OF THE COLD CUBE AT A POSITION.**  One cold box `N₀`, the torus
of side `2^(k+1) N₀`, a polynomial of the window that starts at the slice `k₀' + 1`: its reflected
pair at the shift `j` against its reflected pair at the shift `0`, at the rate of the cold
side. -/
theorem coldCube_winPoly_variance_cluster {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) {k₀' w : ℕ} {C : ℝ}
    {F : (Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) → ℝ}
    (hF : IsWinPoly G R β (k₀' + 1) w C F) (j g' : ℕ)
    (hL : 2 * (w + 1) + (2 * k₀' + 1) + j + g' = 2 * M) (hg' : M ≤ g' + 1) :
    |ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (fun U ↦
          F (reflLinkConfig0 U) * F (shift0Conf (j : ℤ) U)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) F ^ 2| ≤
      (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) *
          max (ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (fun U ↦
              F (reflLinkConfig0 U) * F U) -
            ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) F ^ 2) 0 +
        12 * C ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) := by
  obtain ⟨ι, _, sl, a, hw, hS, hFU⟩ := hF
  have hFfun : F = fun U ↦ slabPoly G R β sl a (shift0Conf ((k₀' + 1 : ℕ) : ℤ) U) := funext hFU
  have hmean : ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) F =
      ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
        (slabPoly G R β sl a) := by
    rw [hFfun]
    exact ymExpect4D_shift0Conf G (charPlaq G R) β _ _ (slabPoly G R β sl a)
  have hpair : ∀ i : ℕ,
      ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (fun U ↦
          F (reflLinkConfig0 U) * F (shift0Conf (i : ℤ) U)) =
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (fun U ↦
          slabPoly G R β sl a (reflLinkConfig0 U) *
            slabPoly G R β sl a (shift0Conf ((2 * (k₀' + 1) + i : ℕ) : ℤ) U)) := by
    intro i
    have hfun : (fun U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G ↦
        F (reflLinkConfig0 U) * F (shift0Conf (i : ℤ) U)) =
        fun U ↦ slabPoly G R β sl a (shift0Conf ((k₀' + 1 : ℕ) : ℤ) (reflLinkConfig0 U)) *
          slabPoly G R β sl a
            (shift0Conf ((k₀' + 1 : ℕ) : ℤ) (shift0Conf (i : ℤ) U)) := by
      funext U
      rw [hFU, hFU]
    rw [hfun]
    exact ymExpect4D_pair_at G (charPlaq G R) β _ (slabPoly G R β sl a) (k₀' + 1) i
  have hpair0 : ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (fun U ↦
        F (reflLinkConfig0 U) * F U) =
      ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (fun U ↦
        slabPoly G R β sl a (reflLinkConfig0 U) *
          slabPoly G R β sl a (shift0Conf ((2 * (k₀' + 1) : ℕ) : ℤ) U)) := by
    have h0 := hpair 0
    have hfun0 : (fun U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G ↦
        F (reflLinkConfig0 U) * F (shift0Conf ((0 : ℕ) : ℤ) U)) =
        fun U ↦ F (reflLinkConfig0 U) * F U := by
      funext U
      rw [Nat.cast_zero, shift0Conf_zero]
    rw [hfun0, Nat.add_zero] at h0
    exact h0
  have hcl := coldCube_slabPoly_variance_cluster G R hβ hN₀ hcold k M hM sl a w hw
    (2 * k₀' + 1) j g' hL hg'
  have e1 : 2 * k₀' + 1 + j + 1 = 2 * (k₀' + 1) + j := by ring
  have e2 : 2 * k₀' + 1 + 1 = 2 * (k₀' + 1) := by ring
  rw [e1, e2] at hcl
  rw [hpair j, hpair0, hmean]
  have hS0 : 0 ≤ ∑ i, |a i| * slabC β d (sl i).1 (sl i).2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (slabC_nonneg hβ d _ _)
  have hsq : (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ hS0 hS 2
  have hρ : (0 : ℝ) ≤ (17 / 20 : ℝ) ^ (2 ^ k) := by positivity
  have hlast : 12 * (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) ≤
      12 * C ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hρ
  exact hcl.trans (add_le_add le_rfl hlast)

end Pair

end

end Aperanton.SlabPolynomialAlgebra4D
