/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
import Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D
/-!
# A link in the gauge of a comb near the unit is a sum of links up to a square

Namespace `Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D`.

## What it binds

Fields of SU(2) on a torus whose links are near the unit, read as unit quaternions: `dev g` is the
quaternion of `g` less one. `Second s m g v` says that `g` is a word of `m` letters of the size `s`
and `v` the sum of the letters with their signs: `g` is within `m s` of the unit, and `g` and its
inverse differ from `v` and `- v` by at most `(m s) ^ 2`. `combLink U x₀ w z i` is the link of the
field `U` at the place `z` of the box at `x₀`, carried to the start `w` along the paths of the comb
to its two ends. `combSum A` is the same loop for a field `A` of an additive group: the sum of the
links with their signs.

## What it proves

1. `norm_dev_inv_add`: the inverse is the negative up to the square. `second_mul`, `second_inv`,
   `second_letter`: words are closed under products and inverses, with the sum of the numbers of
   letters.
2. `second_comb`, `second_combLink`: THE PATH OF A COMB, AND A LINK IN ITS GAUGE, IS THE SUM OF ITS
   LINKS UP TO A SQUARE, with at most `17 n` letters in a box of `n` places. `second_pullBack`,
   `second_plaquette`: the same for the pull-back by a move of the torus and for a plaquette.
3. `comb_gauge`, `combLink_gauge`: a gauge transformation turns a comb at its two ends and a link in
   the gauge of the comb at the start alone. `combSum_grad`: so THE LINEAR PART DOES NOT SEE A
   GRADIENT. `comb_map`, `combSum_map`, `pullBack_map`: images under a homomorphism.
4. `norm_sum_dev_conj`: the length of a weighted sum of links in the gauge of one comb does not
   change under gauge transformations. `norm_sum_dev_sub_le`, `abs_sq_sum_dev_sub_le`: such a sum,
   and the square of its length, to the second order.

## The proof

For a product `dev (g h) = dev g + dev h + dev g dev h`; the last term is at most the product of the
two sizes, and `(m + m') ^ 2` has room for it twice. The linear part is the same product of links in
the additive group, so its gauge covariance is that of the comb in a commutative group.

## The row

The action of a level is compared with a sum of squares of weighted sums of links, each in the gauge
of a comb of its own box. These squares have to be gauge invariant, to see a clean field through its
plaquettes, and to have the second derivatives of the action at the unit field. This module gives
the three properties for one square.

## The constants at the values the hypotheses force

With links of the size `s` in a box of `n` places the error of a link in the gauge of the comb is
`(17 n s) ^ 2`. For `n` a power of the logarithm of the side and `s` below every inverse power of it
this is small against `s`.

## The controls

`s = 0`: all links are the unit and both sides are zero. The forged claim says that a weighted sum
of words is the weighted sum of the letters: false for two letters that do not commute.

## The field it works towards

The comparison of the action of a level with its quadratic part on clean fields, for the chance of a
rough place at the next level and the exchange of outsides (roots 2982, 3002) in the second
hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`dev`; `dev_one`; `norm_dev_eq`; `norm_dev_inv`; `dev_mul`; `norm_dev_mul_le`; `norm_dev_inv_add`;
`Second`; `second_one`; `second_letter`; `second_inv`; `second_mul`; `second_mono`;
`second_norm_le`; `sumField`; `combLink`; `second_line`; `second_seg`; `second_comb`;
`second_combLink`; `second_pullBack`; `second_plaquette`; `wire_gauge`; `seg_gauge`; `comb_gauge`;
`combLink_gauge`; `lineHol_map`; `comb_map`; `combLink_map`; `pullBack_map`; `combSum`;
`combSum_grad`; `combSum_map`; `dev_conj`; `norm_sum_dev_conj`; `norm_sum_dev_sub_le`;
`abs_sq_sum_dev_sub_le`.

## The domain of the statements

Every torus in four dimensions, every start and place of a box; the statements on gauge
transformations and homomorphisms hold for every group and every field.
-/

set_option autoImplicit false

namespace Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (TwoSided offOne along along_zero)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ, lineHol_gauge → axisHol_gauge
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt along_pt
  shift_pt wire seg mix mix_succ mix_four update_mix_self comb comb_succ quatHom twoSided_quatHom
  offOne_inv_eq)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D (isoMap)

/-! ## Section 1. Products of unit quaternions near the unit, to the second order -/

section Products

/-- What an element of SU(2) is beside the unit, as a quaternion. -/
def dev (g : SU2Group) : ℍ := quat g - 1

theorem dev_one : dev 1 = 0 := by
  unfold dev
  rw [quat_one, sub_self]

theorem norm_dev_eq (g : SU2Group) : ‖dev g‖ = offOne quatHom g := rfl

theorem norm_dev_inv (g : SU2Group) : ‖dev g⁻¹‖ = ‖dev g‖ :=
  offOne_inv_eq twoSided_quatHom g

theorem dev_mul (g h : SU2Group) : dev (g * h) = dev g + dev h + dev g * dev h := by
  unfold dev
  rw [quat_mul]
  noncomm_ring

theorem norm_dev_mul_le (g h : SU2Group) : ‖dev (g * h)‖ ≤ ‖dev g‖ + ‖dev h‖ := by
  have h1 : dev (g * h) = quat g * dev h + dev g := by
    unfold dev
    rw [quat_mul]
    noncomm_ring
  rw [h1]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_quat, one_mul, add_comm]

/-- **THE INVERSE IS THE NEGATIVE UP TO THE SQUARE.** -/
theorem norm_dev_inv_add (g : SU2Group) : ‖dev g⁻¹ + dev g‖ = ‖dev g‖ ^ 2 := by
  have h1 := dev_mul g g⁻¹
  rw [mul_inv_cancel, dev_one] at h1
  have h2 : dev g⁻¹ + dev g = -(dev g * dev g⁻¹) := by
    rw [eq_neg_iff_add_eq_zero, h1]
    abel
  rw [h2, norm_neg, norm_mul, norm_dev_inv, sq]

/-- **A WORD TO THE SECOND ORDER**: `g` is a word of `m` letters of the size `s`, `v` the sum of the
    letters with their signs. The word is within `m s` of the unit, and it and its inverse differ
    from `v` and `-v` by at most the square of `m s`. -/
structure Second (s : ℝ) (m : ℕ) (g : SU2Group) (v : ℍ) : Prop where
  near : ‖dev g‖ ≤ m * s
  out : ‖dev g - v‖ ≤ (m * s) ^ 2
  back : ‖dev g⁻¹ + v‖ ≤ (m * s) ^ 2

variable {s : ℝ} {m m' : ℕ} {g g' : SU2Group} {v v' : ℍ}

theorem second_one (s : ℝ) : Second s 0 1 0 where
  near := by rw [dev_one, norm_zero, Nat.cast_zero, zero_mul]
  out := by rw [dev_one, sub_zero, norm_zero]; positivity
  back := by rw [inv_one, dev_one, add_zero, norm_zero]; positivity

theorem second_letter (h : ‖dev g‖ ≤ s) : Second s 1 g (dev g) where
  near := by rwa [Nat.cast_one, one_mul]
  out := by rw [sub_self, norm_zero]; positivity
  back := by
    rw [norm_dev_inv_add, Nat.cast_one, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem second_inv (h : Second s m g v) : Second s m g⁻¹ (-v) where
  near := by
    rw [norm_dev_inv]
    exact h.near
  out := by
    rw [sub_neg_eq_add]
    exact h.back
  back := by
    rw [inv_inv, ← sub_eq_add_neg]
    exact h.out

theorem second_mul (h : Second s m g v) (h' : Second s m' g' v') :
    Second s (m + m') (g * g') (v + v') := by
  have h1 : 0 ≤ (m : ℝ) * s := (norm_nonneg _).trans h.near
  have h2 : 0 ≤ (m' : ℝ) * s := (norm_nonneg _).trans h'.near
  have e : (((m + m' : ℕ) : ℝ) * s) ^ 2 =
      ((m : ℝ) * s) ^ 2 + ((m' : ℝ) * s) ^ 2 + 2 * ((m : ℝ) * s * ((m' : ℝ) * s)) := by
    push_cast
    ring
  have h3 : (m : ℝ) * s * ((m' : ℝ) * s) ≤ 2 * ((m : ℝ) * s * ((m' : ℝ) * s)) := by
    have h4 := mul_nonneg h1 h2
    linarith only [h4]
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_dev_mul_le g g').trans ((add_le_add h.near h'.near).trans (le_of_eq ?_))
    push_cast
    ring
  · have e1 : dev (g * g') - (v + v') = dev g - v + (dev g' - v') + dev g * dev g' := by
      rw [dev_mul]
      abel
    rw [e1, e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h.out h'.out)) (le_trans ?_ h3))
    rw [norm_mul]
    exact mul_le_mul h.near h'.near (norm_nonneg _) h1
  · have e1 : dev (g * g')⁻¹ + (v + v') =
        dev g⁻¹ + v + (dev g'⁻¹ + v') + dev g'⁻¹ * dev g⁻¹ := by
      rw [mul_inv_rev, dev_mul]
      abel
    rw [e1, e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h.back h'.back)) (le_trans ?_ h3))
    rw [norm_mul, norm_dev_inv, norm_dev_inv, mul_comm]
    exact mul_le_mul h.near h'.near (norm_nonneg _) h1

theorem second_mono (hm : m ≤ m') (hs : 0 ≤ s) (h : Second s m g v) : Second s m' g v := by
  have h1 : (m : ℝ) * s ≤ m' * s := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hs
  have h2 : ((m : ℝ) * s) ^ 2 ≤ (m' * s) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg m) hs) h1 2
  exact ⟨h.near.trans h1, h.out.trans h2, h.back.trans h2⟩

/-- The size of the sum of the letters. -/
theorem second_norm_le (h : Second s m g v) : ‖v‖ ≤ m * s + (m * s) ^ 2 := by
  have h1 : v = dev g - (dev g - v) := by abel
  rw [h1]
  exact (norm_sub_le _ _).trans (add_le_add h.near h.out)

end Products

/-! ## Section 2. The paths of a comb through a field and through its linear part -/

section Paths

variable {N : Fin 4 → ℕ}

/-- **THE LINEAR PART AS A LINK FIELD OF A GROUP**: the values with their sum. All the products of
    links along paths are also defined for it, and they are the sums with the signs. -/
def sumField {M : Type*} (A : Link4D N → M) : Link4D N → Multiplicative M :=
  fun e ↦ Multiplicative.ofAdd (A e)

/-- The link carried to the start of the comb along the paths to its two ends. -/
def combLink {G : Type*} [Group G] (U : Link4D N → G) (x₀ : Site4D N) (w z : Fin 4 → ℕ)
    (i : Fin 4) : G :=
  comb U x₀ w z 4 * U (pt x₀ z, i) * (comb U x₀ w (Function.update z i (z i + 1)) 4)⁻¹

variable {s : ℝ} {V : Link4D N → SU2Group} {A : Link4D N → ℍ}

theorem second_line (hV : ∀ e, Second s 1 (V e) (A e)) (x : Site4D N) (μ : Fin 4) (n : ℕ) :
    Second s n (axisHol V x μ n) (axisHol (sumField A) x μ n).toAdd := by
  induction n with
  | zero => exact second_one s
  | succ n ih =>
    have h := second_mul ih (hV (along x μ n, μ))
    rw [axisHol_succ, axisHol_succ]
    exact h

theorem second_seg (hV : ∀ e, Second s 1 (V e) (A e)) (x₀ : Site4D N) (a : Fin 4 → ℕ) (k : Fin 4)
    (p q : ℕ) : Second s (p + q) (seg V x₀ a k p q) (seg (sumField A) x₀ a k p q).toAdd :=
  second_mul (second_inv (second_line hV _ k p)) (second_line hV _ k q)

/-- **THE PATH OF A COMB TO THE SECOND ORDER.** -/
theorem second_comb (hs : 0 ≤ s) (hV : ∀ e, Second s 1 (V e) (A e)) (x₀ : Site4D N) {n : ℕ}
    {w z : Fin 4 → ℕ} (hw : ∀ μ, w μ ≤ n) (hz : ∀ μ, z μ ≤ n) (k : ℕ) :
    Second s (2 * n * k) (comb V x₀ w z k) (comb (sumField A) x₀ w z k).toAdd := by
  induction k with
  | zero => exact second_one s
  | succ k ih =>
    by_cases hk : k < 4
    · have h1 := second_mul ih (second_mono (m' := 2 * n) (by
        have h2 := hw ⟨k, hk⟩
        have h3 := hz ⟨k, hk⟩
        omega) hs (second_seg hV x₀ (mix k z w) ⟨k, hk⟩ (w ⟨k, hk⟩) (z ⟨k, hk⟩)))
      have e1 : comb V x₀ w z (k + 1) =
          comb V x₀ w z k * seg V x₀ (mix k z w) ⟨k, hk⟩ (w ⟨k, hk⟩) (z ⟨k, hk⟩) :=
        comb_succ V x₀ w z ⟨k, hk⟩
      have e2 : comb (sumField A) x₀ w z (k + 1) = comb (sumField A) x₀ w z k *
          seg (sumField A) x₀ (mix k z w) ⟨k, hk⟩ (w ⟨k, hk⟩) (z ⟨k, hk⟩) :=
        comb_succ (sumField A) x₀ w z ⟨k, hk⟩
      rw [e1, e2]
      exact h1
    · have e1 : comb V x₀ w z (k + 1) = comb V x₀ w z k := by
        simp only [comb, hk, ↓reduceDIte, mul_one]
      have e2 : comb (sumField A) x₀ w z (k + 1) = comb (sumField A) x₀ w z k := by
        simp only [comb, hk, ↓reduceDIte, mul_one]
      rw [e1, e2]
      exact second_mono (Nat.mul_le_mul_left _ (Nat.le_succ k)) hs ih

/-- **A LINK IN THE GAUGE OF A COMB TO THE SECOND ORDER.** -/
theorem second_combLink (hs : 0 ≤ s) (hV : ∀ e, Second s 1 (V e) (A e)) (x₀ : Site4D N) {n : ℕ}
    {w z : Fin 4 → ℕ} (hw : ∀ μ, w μ ≤ n) (hz : ∀ μ, z μ ≤ n) {i : Fin 4} (hi : z i + 1 ≤ n) :
    Second s (17 * n) (combLink V x₀ w z i) (combLink (sumField A) x₀ w z i).toAdd := by
  have hz' : ∀ μ, Function.update z i (z i + 1) μ ≤ n := by
    intro μ
    by_cases h : μ = i
    · rw [h, Function.update_self]
      exact hi
    · rw [Function.update_of_ne h]
      exact hz μ
  have h1 := second_mul (second_mul (second_comb hs hV x₀ hw hz 4) (hV (pt x₀ z, i)))
    (second_inv (second_comb hs hV x₀ hw hz' 4))
  exact second_mono (by omega) hs h1

/-- **THE PULL-BACK BY A MOVE TO THE SECOND ORDER**: a link that is run through backwards has the
    negative linear part. -/
theorem second_pullBack (hV : ∀ e, Second s 1 (V e) (A e)) (σ : Fin 4 → Bool) (v : Site4D N)
    (e : Link4D N) :
    Second s 1 (pullBack (isoMap σ v) V e) (pullBack (isoMap σ v) (sumField A) e).toAdd := by
  obtain ⟨x, μ⟩ := e
  change Second s 1
    (moveVal V (if σ μ then Move.up else Move.down) (onSites (isoMap σ v) x)
      (onSites (isoMap σ v) (shiftSite4D x μ)) μ)
    (moveVal (sumField A) (if σ μ then Move.up else Move.down) (onSites (isoMap σ v) x)
      (onSites (isoMap σ v) (shiftSite4D x μ)) μ).toAdd
  rcases Bool.eq_false_or_eq_true (σ μ) with hσ | hσ
  · simp only [hσ, ↓reduceIte]
    exact hV _
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte]
    exact second_inv (hV _)

/-- **A PLAQUETTE TO THE SECOND ORDER.** -/
theorem second_plaquette (hV : ∀ e, Second s 1 (V e) (A e)) (p : Plaquette4D N) :
    Second s 4 (plaquetteHolonomy4D V p) (plaquetteHolonomy4D (sumField A) p).toAdd :=
  second_mul (second_mul (second_mul (hV _) (hV _)) (second_inv (hV _))) (second_inv (hV _))

end Paths

/-! ## Section 3. Combs of gauge transforms and of images under a homomorphism -/

section Gauge

variable {N : Fin 4 → ℕ} {G G' : Type*} [Group G] [Group G']

theorem wire_gauge (g : Site4D N → G) (U : Link4D N → G) (x₀ : Site4D N) (a : Fin 4 → ℕ)
    (k : Fin 4) (m : ℕ) : wire (gaugeTransform4D g U) x₀ a k m =
      g (pt x₀ (Function.update a k 0)) * wire U x₀ a k m *
        (g (pt x₀ (Function.update a k m)))⁻¹ := by
  unfold wire
  rw [axisHol_gauge, along_pt, Function.update_self, zero_add, Function.update_idem]

theorem seg_gauge (g : Site4D N → G) (U : Link4D N → G) (x₀ : Site4D N) (a : Fin 4 → ℕ)
    (k : Fin 4) (p q : ℕ) : seg (gaugeTransform4D g U) x₀ a k p q =
      g (pt x₀ (Function.update a k p)) * seg U x₀ a k p q *
        (g (pt x₀ (Function.update a k q)))⁻¹ := by
  unfold seg
  rw [wire_gauge, wire_gauge]
  group

/-- **THE COMB OF A GAUGE TRANSFORM** is turned at its two ends. -/
theorem comb_gauge (g : Site4D N → G) (U : Link4D N → G) (x₀ : Site4D N) (w z : Fin 4 → ℕ)
    (k : ℕ) (hk : k ≤ 4) : comb (gaugeTransform4D g U) x₀ w z k =
      g (pt x₀ w) * comb U x₀ w z k * (g (pt x₀ (mix k z w)))⁻¹ := by
  induction k with
  | zero =>
    have h : mix 0 z w = w := funext fun μ ↦ ite_eq_right (Nat.not_lt_zero _)
    rw [h]
    change (1 : G) = g (pt x₀ w) * 1 * (g (pt x₀ w))⁻¹
    rw [mul_one, mul_inv_cancel]
  | succ k ih =>
    obtain ⟨κ, rfl⟩ : ∃ κ : Fin 4, (κ : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
    rw [comb_succ, comb_succ, ih (Nat.le_of_succ_le hk), seg_gauge, update_mix_self, ← mix_succ]
    group

/-- **A LINK IN THE GAUGE OF A COMB** is turned at the start of the comb by a gauge
    transformation. -/
theorem combLink_gauge (g : Site4D N → G) (U : Link4D N → G) (x₀ : Site4D N) (w z : Fin 4 → ℕ)
    (i : Fin 4) : combLink (gaugeTransform4D g U) x₀ w z i =
      g (pt x₀ w) * combLink U x₀ w z i * (g (pt x₀ w))⁻¹ := by
  unfold combLink
  rw [comb_gauge _ _ _ _ _ 4 le_rfl, comb_gauge _ _ _ _ _ 4 le_rfl, mix_four, mix_four, ← shift_pt]
  change g (pt x₀ w) * comb U x₀ w z 4 * (g (pt x₀ z))⁻¹ *
      (g (pt x₀ z) * U (pt x₀ z, i) * (g (shiftSite4D (pt x₀ z) i))⁻¹) *
        (g (pt x₀ w) * comb U x₀ w (Function.update z i (z i + 1)) 4 *
          (g (shiftSite4D (pt x₀ z) i))⁻¹)⁻¹ = _
  group

theorem lineHol_map (f : G →* G') (U : Link4D N → G) (x : Site4D N) (μ : Fin 4) (n : ℕ) :
    axisHol (fun e ↦ f (U e)) x μ n = f (axisHol U x μ n) := by
  induction n with
  | zero => rw [axisHol_zero, axisHol_zero, map_one]
  | succ n ih => rw [axisHol_succ, axisHol_succ, ih, map_mul]

theorem comb_map (f : G →* G') (U : Link4D N → G) (x₀ : Site4D N) (w z : Fin 4 → ℕ) (k : ℕ) :
    comb (fun e ↦ f (U e)) x₀ w z k = f (comb U x₀ w z k) := by
  induction k with
  | zero => exact (map_one f).symm
  | succ k ih =>
    by_cases hk : k < 4
    · simp only [comb, hk, ↓reduceDIte, ih, seg, wire, lineHol_map, map_mul, map_inv]
    · simp only [comb, hk, ↓reduceDIte, ih, mul_one]

theorem combLink_map (f : G →* G') (U : Link4D N → G) (x₀ : Site4D N) (w z : Fin 4 → ℕ)
    (i : Fin 4) : combLink (fun e ↦ f (U e)) x₀ w z i = f (combLink U x₀ w z i) := by
  unfold combLink
  rw [comb_map, comb_map, map_mul, map_mul, map_inv]

theorem pullBack_map {N' : Fin 4 → ℕ} (f : G →* G') (φ : CoordMap N' N) (U : Link4D N → G)
    (e : Link4D N') : pullBack φ (fun e ↦ f (U e)) e = f (pullBack φ U e) := by
  obtain ⟨x, μ⟩ := e
  change moveVal (fun e ↦ f (U e)) (φ.dir μ (x μ)) (onSites φ x) (onSites φ (shiftSite4D x μ)) μ =
    f (moveVal U (φ.dir μ (x μ)) (onSites φ x) (onSites φ (shiftSite4D x μ)) μ)
  cases φ.dir μ (x μ) with
  | up => rfl
  | stay => exact (map_one f).symm
  | down => exact (map_inv f _).symm

end Gauge

/-! ## Section 4. Weighted sums of links in the gauge of a comb -/

section Rows

variable {N : Fin 4 → ℕ} {M M' : Type*} [AddCommGroup M] [AddCommGroup M']

/-- The linear part of a link in the gauge of a comb: the sum of `A` round the loop of the link. -/
def combSum (A : Link4D N → M) (x₀ : Site4D N) (w z : Fin 4 → ℕ) (i : Fin 4) : M :=
  (combLink (sumField A) x₀ w z i).toAdd

/-- **THE LINEAR PART DOES NOT SEE A GRADIENT.** -/
theorem combSum_grad (A : Link4D N → M) (f : Site4D N → M) (x₀ : Site4D N) (w z : Fin 4 → ℕ)
    (i : Fin 4) : combSum (fun e ↦ f e.1 + A e - f (shiftSite4D e.1 e.2)) x₀ w z i =
      combSum A x₀ w z i := by
  have h : (sumField fun e : Link4D N ↦ f e.1 + A e - f (shiftSite4D e.1 e.2)) =
      gaugeTransform4D (fun x ↦ Multiplicative.ofAdd (f x)) (sumField A) :=
    funext fun e ↦ congrArg Multiplicative.ofAdd (sub_eq_add_neg _ _)
  unfold combSum
  rw [h, combLink_gauge, mul_inv_cancel_comm]

theorem combSum_map (f : M →+ M') (A : Link4D N → M) (x₀ : Site4D N) (w z : Fin 4 → ℕ)
    (i : Fin 4) : combSum (fun e ↦ f (A e)) x₀ w z i = f (combSum A x₀ w z i) :=
  congrArg Multiplicative.toAdd (combLink_map (AddMonoidHom.toMultiplicative f) (sumField A)
    x₀ w z i)

theorem dev_conj (h g : SU2Group) : dev (h * g * h⁻¹) = quat h * dev g * quat h⁻¹ := by
  have h1 : quat h * quat h⁻¹ = 1 := by rw [← quat_mul, mul_inv_cancel, quat_one]
  unfold dev
  rw [quat_mul, quat_mul, mul_sub, sub_mul, mul_one, h1]

/-- **THE LENGTH OF A WEIGHTED SUM DOES NOT SEE A COMMON TURN.** -/
theorem norm_sum_dev_conj {ι : Type*} (S : Finset ι) (c : ι → ℝ) (g : ι → SU2Group)
    (h : SU2Group) :
    ‖∑ i ∈ S, c i • dev (h * g i * h⁻¹)‖ = ‖∑ i ∈ S, c i • dev (g i)‖ := by
  have h1 : ∑ i ∈ S, c i • dev (h * g i * h⁻¹) =
      quat h * (∑ i ∈ S, c i • dev (g i)) * quat h⁻¹ := by
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [dev_conj, mul_smul_comm, smul_mul_assoc]
  rw [h1, norm_mul, norm_mul, norm_quat, norm_quat, one_mul, mul_one]

/-- **A WEIGHTED SUM OF WORDS TO THE SECOND ORDER.** -/
theorem norm_sum_dev_sub_le {ι : Type*} (S : Finset ι) (c : ι → ℝ) {g : ι → SU2Group} {v : ι → ℍ}
    {s : ℝ} {m : ℕ} (h : ∀ i ∈ S, Second s m (g i) (v i)) :
    ‖∑ i ∈ S, c i • dev (g i) - ∑ i ∈ S, c i • v i‖ ≤ (∑ i ∈ S, |c i|) * (m * s) ^ 2 := by
  rw [← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h i hi).out (abs_nonneg _)

/-- The square of the length of a weighted sum of words, against that of its linear part. -/
theorem abs_sq_sum_dev_sub_le {ι : Type*} (S : Finset ι) (c : ι → ℝ) {g : ι → SU2Group}
    {v : ι → ℍ} {s : ℝ} {m : ℕ} (hm : (m : ℝ) * s ≤ 1)
    (h : ∀ i ∈ S, Second s m (g i) (v i)) :
    |‖∑ i ∈ S, c i • dev (g i)‖ ^ 2 - ‖∑ i ∈ S, c i • v i‖ ^ 2| ≤
      3 * (∑ i ∈ S, |c i|) ^ 2 * (m * s) ^ 3 := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ i ∈ S, |c i| := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact sum_nonneg fun i _ ↦ abs_nonneg _
  have h1 := norm_sum_dev_sub_le S c h
  rw [← hC] at h1 ⊢
  by_cases hS : S.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hS
    have hs : 0 ≤ (m : ℝ) * s := (norm_nonneg _).trans (h i₀ hi₀).near
    have h2 : ‖∑ i ∈ S, c i • dev (g i)‖ ≤ C * (m * s) := by
      rw [hC, sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h i hi).near (abs_nonneg _)
    have h3 : (m * s : ℝ) ^ 2 ≤ m * s := by
      rw [sq]
      exact mul_le_of_le_one_left hs hm
    have h4 : ‖∑ i ∈ S, c i • v i‖ ≤ 2 * (C * (m * s)) := by
      have h5 := norm_sub_norm_le (∑ i ∈ S, c i • v i) (∑ i ∈ S, c i • dev (g i))
      rw [norm_sub_rev] at h5
      have h6 : C * (m * s : ℝ) ^ 2 ≤ C * (m * s) := mul_le_mul_of_nonneg_left h3 hC0
      linarith only [h1, h2, h5, h6]
    have h7 := abs_norm_sub_norm_le (∑ i ∈ S, c i • dev (g i)) (∑ i ∈ S, c i • v i)
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine (mul_le_mul (add_le_add h2 h4) (h7.trans h1) (abs_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    ring
  · rw [not_nonempty_iff_eq_empty] at hS
    have hC1 : C = 0 := by rw [hC, hS, sum_empty]
    rw [hS, hC1, sum_empty, sum_empty, sub_self, abs_zero]
    norm_num

end Rows

end

end Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D
