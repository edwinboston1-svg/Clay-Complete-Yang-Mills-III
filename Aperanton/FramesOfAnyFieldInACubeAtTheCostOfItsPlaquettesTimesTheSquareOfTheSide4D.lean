/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D
import Aperanton.TheEnergyOfAChainOfBlockAveragesPaysForItsCoarsestFieldWithANumberFreeOfTheLevels4D
/-!
# Every field has frames in a cube at the cost of its plaquettes times the square of the side

Namespace `Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D`.

## What it binds

`along`, `lineHol`, `squareHol`, `offOne`, `cell`, `TwoSided` (the module
`TheEnergyOfAChainOfBlockAveragesPaysForItsCoarsestFieldWithANumberFreeOfTheLevels4D`): straight
lines and squares of a lattice field, and the distance of an element from the unit under a
homomorphism into the elements of a normed ring that raise no norm; `quat` (the module
`CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D`): the unit quaternion of an
element of SU(2); `charPlaq_eq_two_sub`: `2 - Re tr g = ‖quat g - 1‖ ^ 2`.

## What it proves

1. `offOne_loop_le`: THE LOOP OF A LINK THROUGH COMB PATHS. For every start `w` in the coordinates
   of a cube let the path from `w` to `z` run along the four axes in their order (`comb`). The loop
   that goes from `w` to a link, over it and back is within the sum of the plaquettes of at most
   three strips of the unit, for every field, every start and every link.
2. `sq_loop_le`, `sum_sweep`, `sum_strips_le`: the square of the loop costs `3 n` times the square
   of each plaquette of its strips, or a fixed price as soon as one of them lies in a set `Bad`; and
   over all starts and all links of a cube with `n` sites a side every plaquette of the cube is used
   at most `n ^ 5` times.
3. `exists_frames`: EVERY FIELD HAS FRAMES IN A CUBE AT THE COST OF ITS PLAQUETTES TIMES THE SQUARE
   OF THE SIDE. For every field `U`, every cube with `n` sites a side in a torus with sides at least
   `n` and EVERY set `Bad` of plaquettes there are elements at the sites such that the links of the
   cube read in them have squares of distances from the unit with a sum of at most `3 n ^ 2` times
   that of the plaquettes of the cube off `Bad` and `4 n` for each plaquette of the cube in `Bad`
   (`‖1‖ = 1`).
4. `su2_exists_frames`: the same for SU(2) in Wilson's trace:
   `∑ (2 - Re tr U_e) ≤ 3 n ^ 2 ∑ (2 - Re tr U_p) + 4 n |Bad|`, the links on the left read in the
   frames, the sum on the right over the plaquettes off `Bad`.

## The proof

One step of a ladder over two neighbouring lines costs one plaquette, so a link carried along an
axis moves by at most the plaquettes between. The comb path of the far end of a link along the axis
`i` differs from that of the near end by the link itself up to the axis `i`, and the later axes
`k > i` carry the link over the strips in the planes of `i` and `k`. The strip in the plane of `i`
and `k` stands at the coordinates of the link before `k` and at those of the start after `k`: the
exchange of the first coordinates of the two points is a bijection of the pairs, which counts the
uses of a plaquette. One start is as good as the mean over all starts.

## The row

`UVContractibleAxialGaugeAndPyramidCollar4D` (its statement UCPC1) fixes the comb gauge from a
corner of the box and bounds every link by `3 R` times the sum over all plaquettes of the box. In
the sum of the squares over a cube the start at a corner uses a plaquette near it by `n ^ 4` links;
the mean over the starts brings this to `n`, which is what one coarse step of side `n` can pay.

## The constants at the values the hypotheses force

`3 n ^ 2` and `4 n`, free of the field, of the torus and of the set `Bad`. AGAINST THE QUANTITY IT
STANDS BESIDE: for a field of constant small curvature the least energy of frames is a number times
`n ^ 2` times the energy of its plaquettes, so the power is the right one; the program
`comb_frame.cjs` (section 11.12 of the page named below) reads at most `.223 n ^ 2` for the mean
over the starts on cubes with 3 to 6 sites. For a step of side `L` with frames on cubes of `3 L`
sites the bound is `27 L ^ 2`, and the healing of the coarse plaquette divides by `L` under the
root, so the side leaves the product.

## The controls

`Bad` empty and all plaquettes one: the energy of the frames is zero, the field is a pure gauge in
the cube. `n = 1`: both sums are empty. The forged claim lets the cube be larger than the torus: a
flat field with a winding line of another value than one refutes it.

## The field it works towards

The statement on rough places of the step of side `L` with random frames (lemma 8 of section 11.12
of the page
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`),
which takes the place of the statement on groups of block steps in the class of the weights of the
levels, for the orders of the annulus means (root 2371) in the second hypothesis of the end theorem
of SU(2) (root 2935).

## The names it supplies

`norm_sub_mul_mul_le`; `norm_sub_le_offOne`; `offOne_inv_eq`; `offOne_le_two`; `cell_eq_plaq`; `pt`;
`along_pt`; `shift_pt`; `wire`; `wire_succ`; `seg`; `seg_succ`; `norm_rung_succ_sub_le`;
`norm_ladder_sub_le`; `mix`; `mix_succ`; `mix_apply_self`; `update_mix_self`; `mix_four`; `comb`;
`comb_succ`; `comb_congr`; `strip`; `strip_nonneg`; `norm_loop_le`; `offOne_loop_le`; `price`;
`price_nonneg`; `planePrice`; `planePrice_eq`; `planePrice_nonneg`; `card_above_le`; `sq_loop_le`;
`num`; `num_lt`; `num_injective`; `num_update`; `num_mix`; `sum_update`; `sum_mix`; `sum_sweep`;
`inside`; `inside_nonneg`; `sum_strip_le`; `sum_strips_le`; `sum_pairs`; `innerLinks`; `innerPlaqs`;
`rel`; `rel_pt`; `pt_num_injective`; `sum_innerLinks`; `sum_innerPlaqs`; `exists_start`;
`exists_frames`; `quatHom`; `twoSided_quatHom`; `sq_offOne_quatHom`; `su2_exists_frames`.

## The domain of the statements

Items 1 to 3: every group with a homomorphism into the elements of a normed ring that raise no norm
from either side, every torus of four dimensions with sides at least `n`, every field. Item 4: SU(2)
with the trace of its fundamental representation.
-/

set_option autoImplicit false

namespace Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.SwapDefectEnlargement
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltRungLadderCrossoverAndWeakStep4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D

noncomputable section

open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (TwoSided along along_one offOne
  offOne_nonneg squareHol squareHol_one cell cell_nonneg)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (charPlaq_eq_two_sub)

/-! ## Section 1. Distances under a homomorphism into contractions -/

section Norms

variable {G : Type*} [Group G] {M : Type*} [NormedRing M] {ρ : G →* M}

theorem norm_sub_mul_mul_le (hρ : ∀ g, TwoSided (ρ g)) (a b g h : G) :
    ‖ρ (a * g * b) - ρ (a * h * b)‖ ≤ ‖ρ g - ρ h‖ := by
  have e : ρ (a * g * b) - ρ (a * h * b) = ρ a * (ρ g - ρ h) * ρ b := by
    simp only [map_mul, mul_sub, sub_mul]
  rw [e]
  exact ((hρ b).2 _).trans ((hρ a).1 _)

theorem norm_sub_le_offOne (hρ : ∀ g, TwoSided (ρ g)) (g h : G) :
    ‖ρ g - ρ h‖ ≤ offOne ρ (g * h⁻¹) := by
  have e : ρ g - ρ h = (ρ (g * h⁻¹) - 1) * ρ h := by
    rw [sub_mul, one_mul, ← map_mul, inv_mul_cancel_right]
  rw [e]
  exact (hρ h).2 _

theorem offOne_inv_eq (hρ : ∀ g, TwoSided (ρ g)) (g : G) : offOne ρ g⁻¹ = offOne ρ g := by
  have h : ∀ g, offOne ρ g⁻¹ ≤ offOne ρ g := fun g ↦ by
    have e : ρ g⁻¹ - 1 = ρ g⁻¹ * (1 - ρ g) := by
      rw [mul_sub, mul_one, ← map_mul, inv_mul_cancel, map_one]
    unfold offOne
    rw [e, norm_sub_rev (ρ g) 1]
    exact (hρ g⁻¹).1 _
  refine le_antisymm (h g) ?_
  have h2 := h g⁻¹
  rwa [inv_inv] at h2

theorem offOne_le_two (hρ : ∀ g, TwoSided (ρ g)) (g : G) : offOne ρ g ≤ 2 * ‖(1 : M)‖ := by
  have h1 := (hρ g).1 1
  rw [mul_one] at h1
  have h2 := norm_sub_le (ρ g) 1
  unfold offOne
  linarith

/-- The distance of a plaquette from the unit, its axes taken in the other order. -/
theorem cell_eq_plaq (hρ : ∀ g, TwoSided (ρ g)) {N : Fin 4 → ℕ} (U : Link4D N → G)
    (x : Site4D N) {κ i : Fin 4} (h : i < κ) :
    cell ρ U x κ i = offOne ρ (plaquetteHolonomy4D U (x, ⟨(i, κ), h⟩)) := by
  unfold cell
  rw [← offOne_inv_eq hρ (squareHol U x κ i 1), squareHol_one]
  congr 1
  change (U (x, κ) * U (shiftSite4D x κ, i) * (U (shiftSite4D x i, κ))⁻¹ * (U (x, i))⁻¹)⁻¹ =
    U (x, i) * U (shiftSite4D x i, κ) * (U (shiftSite4D x κ, i))⁻¹ * (U (x, κ))⁻¹
  group

end Norms

/-! ## Section 2. The coordinates of a cube and the transport along one axis -/

section Ladder

variable {N : Fin 4 → ℕ} {G : Type*} [Group G]

/-- **(1) `pt`.** The site with the coordinates `a` from the base site `x₀`. -/
def pt (x₀ : Site4D N) (a : Fin 4 → ℕ) : Site4D N := fun μ ↦ x₀ μ + (a μ : ZMod (N μ))

theorem along_pt (x₀ : Site4D N) (a : Fin 4 → ℕ) (k : Fin 4) (m : ℕ) :
    along (pt x₀ a) k m = pt x₀ (Function.update a k (a k + m)) := by
  funext μ
  change x₀ μ + (a μ : ZMod (N μ)) + (Pi.single k (m : ZMod (N k)) : Site4D N) μ =
    x₀ μ + ((Function.update a k (a k + m) μ : ℕ) : ZMod (N μ))
  by_cases h : μ = k
  · subst h
    rw [Pi.single_eq_same, Function.update_self, Nat.cast_add, add_assoc]
  · rw [Pi.single_eq_of_ne h, Function.update_of_ne h, add_zero]

theorem shift_pt (x₀ : Site4D N) (a : Fin 4 → ℕ) (k : Fin 4) :
    shiftSite4D (pt x₀ a) k = pt x₀ (Function.update a k (a k + 1)) := by
  rw [← along_one, along_pt]

/-- **(1) `wire`.** The product of the field along the axis `k` from the coordinate `0` to the
    coordinate `m`, at the other coordinates of `a`. -/
def wire (U : Link4D N → G) (x₀ : Site4D N) (a : Fin 4 → ℕ) (k : Fin 4) (m : ℕ) : G :=
  axisHol U (pt x₀ (Function.update a k 0)) k m

theorem wire_succ (U : Link4D N → G) (x₀ : Site4D N) (a : Fin 4 → ℕ) (k : Fin 4) (m : ℕ) :
    wire U x₀ a k (m + 1) = wire U x₀ a k m * U (pt x₀ (Function.update a k m), k) := by
  unfold wire
  rw [axisHol_succ, along_pt, Function.update_self, zero_add, Function.update_idem]

/-- **(1) `seg`.** The transport along the axis `k` from the coordinate `p` to the coordinate `q`,
    for `p ≤ q` and for `q ≤ p` alike. -/
def seg (U : Link4D N → G) (x₀ : Site4D N) (a : Fin 4 → ℕ) (k : Fin 4) (p q : ℕ) : G :=
  (wire U x₀ a k p)⁻¹ * wire U x₀ a k q

theorem seg_succ (U : Link4D N → G) (x₀ : Site4D N) (a : Fin 4 → ℕ) (k : Fin 4) (p q : ℕ) :
    seg U x₀ a k p (q + 1) = seg U x₀ a k p q * U (pt x₀ (Function.update a k q), k) := by
  unfold seg
  rw [wire_succ, mul_assoc]

variable {M : Type*} [NormedRing M] {ρ : G →* M}

/-- One step of the ladder over two neighbouring lines of the axis `k` costs one plaquette. -/
theorem norm_rung_succ_sub_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (x₀ : Site4D N)
    (a : Fin 4 → ℕ) {i k : Fin 4} (hik : i ≠ k) (j : ℕ) :
    ‖ρ (wire U x₀ a k (j + 1) * U (pt x₀ (Function.update a k (j + 1)), i) *
        (wire U x₀ (Function.update a i (a i + 1)) k (j + 1))⁻¹) -
      ρ (wire U x₀ a k j * U (pt x₀ (Function.update a k j), i) *
        (wire U x₀ (Function.update a i (a i + 1)) k j)⁻¹)‖ ≤
      cell ρ U (pt x₀ (Function.update a k j)) k i := by
  obtain ⟨x, hx⟩ : ∃ x, x = pt x₀ (Function.update a k j) := ⟨_, rfl⟩
  have h1 : pt x₀ (Function.update a k (j + 1)) = shiftSite4D x k := by
    rw [hx, shift_pt, Function.update_self, Function.update_idem]
  have h2 : pt x₀ (Function.update (Function.update a i (a i + 1)) k j) = shiftSite4D x i := by
    rw [hx, shift_pt, Function.update_of_ne hik, Function.update_comm hik]
  obtain ⟨A, hA⟩ : ∃ A, A = wire U x₀ a k j := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = wire U x₀ (Function.update a i (a i + 1)) k j := ⟨_, rfl⟩
  rw [wire_succ, wire_succ, h1, h2, ← hx, ← hA, ← hB]
  have e : A * U (x, k) * U (shiftSite4D x k, i) * (B * U (shiftSite4D x i, k))⁻¹ =
      A * (U (x, k) * U (shiftSite4D x k, i) * (U (shiftSite4D x i, k))⁻¹) * B⁻¹ := by group
  rw [e]
  refine (norm_sub_mul_mul_le hρ _ _ _ _).trans ((norm_sub_le_offOne hρ _ _).trans (le_of_eq ?_))
  unfold cell
  rw [squareHol_one]

/-- **(1) `norm_ladder_sub_le`.** A LINK CARRIED ALONG AN AXIS costs the plaquettes between: the
    link in the direction `i` at the coordinate `q` of the axis `k`, carried to the coordinate `p`
    along the two lines through its ends, is within their sum of the link there. -/
theorem norm_ladder_sub_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (x₀ : Site4D N)
    (a : Fin 4 → ℕ) {i k : Fin 4} (hik : i ≠ k) (p q : ℕ) :
    ‖ρ (seg U x₀ a k p q * U (pt x₀ (Function.update a k q), i) *
        (seg U x₀ (Function.update a i (a i + 1)) k p q)⁻¹) -
      ρ (U (pt x₀ (Function.update a k p), i))‖ ≤
      ∑ j ∈ Finset.Ico (min p q) (max p q), cell ρ U (pt x₀ (Function.update a k j)) k i := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → G, ∀ j, f j = wire U x₀ a k j *
      U (pt x₀ (Function.update a k j), i) *
        (wire U x₀ (Function.update a i (a i + 1)) k j)⁻¹ := ⟨_, fun _ ↦ rfl⟩
  have h1 : ∀ j, dist (ρ (f j)) (ρ (f (j + 1))) ≤
      cell ρ U (pt x₀ (Function.update a k j)) k i := fun j ↦ by
    rw [dist_comm, dist_eq_norm, hf, hf]
    exact norm_rung_succ_sub_le hρ U x₀ a hik j
  have h2 : ∀ m n : ℕ, m ≤ n → dist (ρ (f m)) (ρ (f n)) ≤
      ∑ j ∈ Finset.Ico m n, cell ρ U (pt x₀ (Function.update a k j)) k i := fun m n hmn ↦
    dist_le_Ico_sum_of_dist_le (f := fun j ↦ ρ (f j)) hmn fun _ _ ↦ h1 _
  have h3 : ‖ρ (f q) - ρ (f p)‖ ≤
      ∑ j ∈ Finset.Ico (min p q) (max p q), cell ρ U (pt x₀ (Function.update a k j)) k i := by
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_right h, ← dist_eq_norm, dist_comm]
      exact h2 p q h
    · rw [min_eq_right h, max_eq_left h, ← dist_eq_norm]
      exact h2 q p h
  have e1 : seg U x₀ a k p q * U (pt x₀ (Function.update a k q), i) *
      (seg U x₀ (Function.update a i (a i + 1)) k p q)⁻¹ =
      (wire U x₀ a k p)⁻¹ * f q * wire U x₀ (Function.update a i (a i + 1)) k p := by
    rw [hf]
    unfold seg
    group
  have e2 : (wire U x₀ a k p)⁻¹ * f p * wire U x₀ (Function.update a i (a i + 1)) k p =
      U (pt x₀ (Function.update a k p), i) := by
    rw [hf]
    group
  rw [e1, ← e2]
  exact (norm_sub_mul_mul_le hρ _ _ _ _).trans h3

end Ladder

/-! ## Section 3. The comb path from any start and the loop of a link -/

section Comb

/-- **(1) `mix`.** The first `k` coordinates of `z` and the others of `w`. -/
def mix {α : Type*} (k : ℕ) (z w : Fin 4 → α) : Fin 4 → α :=
  fun μ ↦ if (μ : ℕ) < k then z μ else w μ

theorem mix_succ {α : Type*} (k : Fin 4) (z w : Fin 4 → α) :
    mix ((k : ℕ) + 1) z w = Function.update (mix k z w) k (z k) := by
  funext μ
  by_cases h : μ = k
  · rw [h, Function.update_self]
    unfold mix
    simp only [Nat.lt_add_one, ↓reduceIte]
  · have h1 : (μ : ℕ) ≠ k := fun h2 ↦ h (Fin.ext h2)
    have h2 : (μ : ℕ) < (k : ℕ) + 1 ↔ (μ : ℕ) < k := by omega
    rw [Function.update_of_ne h]
    unfold mix
    simp only [h2]

theorem mix_apply_self {α : Type*} (k : Fin 4) (z w : Fin 4 → α) : mix (k : ℕ) z w k = w k := by
  unfold mix
  simp only [lt_self_iff_false, ↓reduceIte]

theorem update_mix_self {α : Type*} (k : Fin 4) (z w : Fin 4 → α) :
    Function.update (mix (k : ℕ) z w) k (w k) = mix (k : ℕ) z w := by
  have h := Function.update_eq_self k (mix (k : ℕ) z w)
  rwa [mix_apply_self] at h

theorem mix_four {α : Type*} (z w : Fin 4 → α) : mix 4 z w = z := funext fun μ ↦ by
  have h : (μ : ℕ) < 4 := μ.2
  unfold mix
  simp only [h, ↓reduceIte]

variable {N : Fin 4 → ℕ} {G : Type*} [Group G]

/-- **(1) `comb`.** The product along the path from `w` to `z` that runs along the axes in their
    order, up to the first `k` axes. -/
def comb (U : Link4D N → G) (x₀ : Site4D N) (w z : Fin 4 → ℕ) : ℕ → G
  | 0 => 1
  | k + 1 => comb U x₀ w z k *
      if h : k < 4 then seg U x₀ (mix k z w) ⟨k, h⟩ (w ⟨k, h⟩) (z ⟨k, h⟩) else 1

theorem comb_succ (U : Link4D N → G) (x₀ : Site4D N) (w z : Fin 4 → ℕ) (k : Fin 4) :
    comb U x₀ w z ((k : ℕ) + 1) =
      comb U x₀ w z k * seg U x₀ (mix (k : ℕ) z w) k (w k) (z k) := by
  have h : (k : ℕ) < 4 := k.2
  simp only [comb, h, ↓reduceDIte, Fin.eta]

/-- The first `k` axes of the path read the first `k` coordinates of its end. -/
theorem comb_congr (U : Link4D N → G) (x₀ : Site4D N) (w : Fin 4 → ℕ) {z z' : Fin 4 → ℕ} (k : ℕ)
    (h : ∀ μ : Fin 4, (μ : ℕ) < k → z μ = z' μ) : comb U x₀ w z k = comb U x₀ w z' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := ih fun μ hμ ↦ h μ (Nat.lt_succ_of_lt hμ)
    have h2 : mix k z w = mix k z' w := funext fun μ ↦ by
      unfold mix
      split_ifs with h3
      · exact h μ (Nat.lt_succ_of_lt h3)
      · rfl
    simp only [comb, h1, h2]
    by_cases h3 : k < 4
    · simp only [h3, ↓reduceDIte]
      rw [h ⟨k, h3⟩ (Nat.lt_add_one k)]
    · simp only [h3, ↓reduceDIte]

variable {M : Type*} [NormedRing M] {ρ : G →* M}

/-- **(1) `strip`.** The plaquettes between the start and the link along the axis `κ`. -/
def strip (ρ : G →* M) (U : Link4D N → G) (x₀ : Site4D N) (i : Fin 4) (w z : Fin 4 → ℕ)
    (κ : Fin 4) : ℝ :=
  ∑ j ∈ Finset.Ico (min (w κ) (z κ)) (max (w κ) (z κ)),
    cell ρ U (pt x₀ (Function.update (mix (κ : ℕ) z w) κ j)) κ i

theorem strip_nonneg (ρ : G →* M) (U : Link4D N → G) (x₀ : Site4D N) (i : Fin 4)
    (w z : Fin 4 → ℕ) (κ : Fin 4) : 0 ≤ strip ρ U x₀ i w z κ :=
  Finset.sum_nonneg fun _ _ ↦ cell_nonneg _ _ _ _ _

/-- The loop of a link through the comb paths of its two ends, up to the first `k` axes. -/
theorem norm_loop_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (x₀ : Site4D N) (i : Fin 4)
    (w z : Fin 4 → ℕ) (k : ℕ) (hk : (i : ℕ) + 1 ≤ k) (hk4 : k ≤ 4) :
    ‖ρ (comb U x₀ w z k * U (pt x₀ (mix k z w), i) *
        (comb U x₀ w (Function.update z i (z i + 1)) k)⁻¹) - 1‖ ≤
      ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ ∧ (κ : ℕ) < k),
        strip ρ U x₀ i w z κ := by
  obtain ⟨z', hz'⟩ : ∃ z', z' = Function.update z i (z i + 1) := ⟨_, rfl⟩
  have hi : z' i = z i + 1 := by rw [hz', Function.update_self]
  have hne : ∀ μ, μ ≠ i → z' μ = z μ := fun μ h ↦ by rw [hz', Function.update_of_ne h]
  rw [← hz']
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : comb U x₀ w z' i = comb U x₀ w z i := comb_congr U x₀ w i fun μ hμ ↦
      hne μ fun h ↦ by
        rw [h] at hμ
        exact lt_irrefl _ hμ
    have h2 : mix (i : ℕ) z' w = mix (i : ℕ) z w := funext fun μ ↦ by
      unfold mix
      split_ifs with h
      · refine hne μ fun h3 ↦ ?_
        rw [h3] at h
        exact lt_irrefl _ h
      · rfl
    have e : comb U x₀ w z ((i : ℕ) + 1) * U (pt x₀ (mix ((i : ℕ) + 1) z w), i) *
        (comb U x₀ w z' ((i : ℕ) + 1))⁻¹ = 1 := by
      rw [comb_succ, comb_succ, h1, h2, hi, seg_succ, mix_succ]
      group
    rw [e, map_one, sub_self, norm_zero]
    exact Finset.sum_nonneg fun κ _ ↦ strip_nonneg _ _ _ _ _ _ _
  | succ k hk ih =>
    obtain ⟨κ, rfl⟩ : ∃ κ : Fin 4, (κ : ℕ) = k := ⟨⟨k, hk4⟩, rfl⟩
    have ih' := ih (Nat.le_of_succ_le hk4)
    have hlt : (i : ℕ) < κ := hk
    have hiκ : i ≠ κ := fun h ↦ by
      rw [h] at hlt
      exact lt_irrefl _ hlt
    have h1 : mix (κ : ℕ) z w i = z i := by
      unfold mix
      simp only [hlt, ↓reduceIte]
    have h2 : mix (κ : ℕ) z' w =
        Function.update (mix (κ : ℕ) z w) i (mix (κ : ℕ) z w i + 1) := by
      rw [h1]
      funext μ
      by_cases h : μ = i
      · rw [h, Function.update_self]
        unfold mix
        simp only [hlt, ↓reduceIte, hi]
      · rw [Function.update_of_ne h]
        simp only [mix, hne μ h]
    have h3 : z' κ = z κ := hne κ hiκ.symm
    have hL := norm_ladder_sub_le hρ U x₀ (mix (κ : ℕ) z w) hiκ (w κ) (z κ)
    rw [update_mix_self κ z w, ← mix_succ κ z w, ← h2] at hL
    have e : comb U x₀ w z ((κ : ℕ) + 1) * U (pt x₀ (mix ((κ : ℕ) + 1) z w), i) *
        (comb U x₀ w z' ((κ : ℕ) + 1))⁻¹ =
        comb U x₀ w z κ * (seg U x₀ (mix (κ : ℕ) z w) κ (w κ) (z κ) *
          U (pt x₀ (mix ((κ : ℕ) + 1) z w), i) *
            (seg U x₀ (mix (κ : ℕ) z' w) κ (w κ) (z κ))⁻¹) * (comb U x₀ w z' κ)⁻¹ := by
      rw [comb_succ, comb_succ, h3]
      group
    have h5 := (norm_sub_mul_mul_le hρ (comb U x₀ w z κ) (comb U x₀ w z' κ)⁻¹ _ _).trans hL
    rw [← e] at h5
    have h6 : (Finset.univ.filter fun κ' : Fin 4 ↦ i < κ' ∧ (κ' : ℕ) < (κ : ℕ) + 1) =
        insert κ (Finset.univ.filter fun κ' : Fin 4 ↦ i < κ' ∧ (κ' : ℕ) < κ) := by
      ext κ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h7, h8⟩
        by_cases h : κ' = κ
        · exact Or.inl h
        · have h9 : (κ' : ℕ) ≠ κ := fun h10 ↦ h (Fin.ext h10)
          exact Or.inr ⟨h7, by omega⟩
      · rintro (h | ⟨h7, h8⟩)
        · rw [h]
          exact ⟨Fin.lt_def.mpr hlt, Nat.lt_add_one _⟩
        · exact ⟨h7, Nat.lt_succ_of_lt h8⟩
    have h7 : κ ∉ Finset.univ.filter fun κ' : Fin 4 ↦ i < κ' ∧ (κ' : ℕ) < κ := fun h ↦
      lt_irrefl _ (Finset.mem_filter.mp h).2.2
    rw [h6, Finset.sum_insert h7]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h5 ih')

/-- **(1) `offOne_loop_le`.** THE LOOP OF A LINK THROUGH THE COMB PATHS OF ITS TWO ENDS is within
    the sum of the plaquettes of three strips of the unit, for every start and every field. -/
theorem offOne_loop_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (x₀ : Site4D N) (i : Fin 4)
    (w z : Fin 4 → ℕ) :
    offOne ρ (comb U x₀ w z 4 * U (pt x₀ z, i) *
        (comb U x₀ w (Function.update z i (z i + 1)) 4)⁻¹) ≤
      ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ), strip ρ U x₀ i w z κ := by
  have h := norm_loop_le hρ U x₀ i w z 4 i.2 le_rfl
  have h1 : (Finset.univ.filter fun κ : Fin 4 ↦ i < κ ∧ (κ : ℕ) < 4) =
      Finset.univ.filter fun κ : Fin 4 ↦ i < κ :=
    Finset.filter_congr fun κ _ ↦ and_iff_left κ.2
  rw [mix_four, h1] at h
  exact h

end Comb

/-! ## Section 4. The square of the loop with a set of plaquettes left out -/

section Square

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {M : Type*} [NormedRing M] {ρ : G →* M}

/-- **(2) `price`.** The price of a plaquette: the number `B` on the set `Bad`, and off it `A` times
    the square of its distance from the unit. -/
def price (ρ : G →* M) (U : Link4D N → G) (Bad : Finset (Plaquette4D N)) (A B : ℝ)
    (p : Plaquette4D N) : ℝ :=
  if p ∈ Bad then B else A * offOne ρ (plaquetteHolonomy4D U p) ^ 2

theorem price_nonneg (ρ : G →* M) (U : Link4D N → G) (Bad : Finset (Plaquette4D N)) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (p : Plaquette4D N) : 0 ≤ price ρ U Bad A B p := by
  unfold price
  split_ifs
  · exact hB
  · exact mul_nonneg hA (sq_nonneg _)

/-- **(2) `planePrice`.** The price of the plaquette at `x` in the plane of the axes `i < κ`. -/
def planePrice (ρ : G →* M) (U : Link4D N → G) (Bad : Finset (Plaquette4D N)) (A B : ℝ)
    (x : Site4D N) (κ i : Fin 4) : ℝ :=
  if h : i < κ then price ρ U Bad A B (x, ⟨(i, κ), h⟩) else 0

theorem planePrice_eq (ρ : G →* M) (U : Link4D N → G) (Bad : Finset (Plaquette4D N)) (A B : ℝ)
    (x : Site4D N) {κ i : Fin 4} (h : i < κ) :
    planePrice ρ U Bad A B x κ i = price ρ U Bad A B (x, ⟨(i, κ), h⟩) := by
  unfold planePrice
  simp only [h, ↓reduceDIte]

theorem planePrice_nonneg (ρ : G →* M) (U : Link4D N → G) (Bad : Finset (Plaquette4D N))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (x : Site4D N) (κ i : Fin 4) :
    0 ≤ planePrice ρ U Bad A B x κ i := by
  unfold planePrice
  split_ifs
  · exact price_nonneg ρ U Bad hA hB _
  · exact le_rfl

theorem card_above_le (i : Fin 4) : (Finset.univ.filter fun κ : Fin 4 ↦ i < κ).card ≤ 3 := by
  revert i
  decide

/-- **(2) `sq_loop_le`.** The square of the loop of a link in a cube with `n` sites a side costs the
    prices of the plaquettes of its strips, `3 n` times the square for a plaquette off `Bad` and
    `4 ‖1‖ ^ 2` for one of `Bad`, whatever the field is there. -/
theorem sq_loop_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (x₀ : Site4D N)
    (Bad : Finset (Plaquette4D N)) {n : ℕ} (i : Fin 4) {w z : Fin 4 → ℕ} (hw : ∀ μ, w μ < n)
    (hz : ∀ μ, z μ < n) :
    offOne ρ (comb U x₀ w z 4 * U (pt x₀ z, i) *
        (comb U x₀ w (Function.update z i (z i + 1)) 4)⁻¹) ^ 2 ≤
      ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ),
        ∑ j ∈ Finset.Ico (min (w κ) (z κ)) (max (w κ) (z κ)),
          planePrice ρ U Bad (3 * n) (4 * ‖(1 : M)‖ ^ 2)
            (pt x₀ (Function.update (mix (κ : ℕ) z w) κ j)) κ i := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ((_ : Fin 4) × ℕ), S =
      (Finset.univ.filter fun κ : Fin 4 ↦ i < κ).sigma
        fun κ ↦ Finset.Ico (min (w κ) (z κ)) (max (w κ) (z κ)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ((_ : Fin 4) × ℕ) → ℝ, ∀ s, c s =
      cell ρ U (pt x₀ (Function.update (mix (s.1 : ℕ) z w) s.1 s.2)) s.1 i := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ((_ : Fin 4) × ℕ) → ℝ, ∀ s, P s =
      planePrice ρ U Bad (3 * n) (4 * ‖(1 : M)‖ ^ 2)
        (pt x₀ (Function.update (mix (s.1 : ℕ) z w) s.1 s.2)) s.1 i := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = comb U x₀ w z 4 * U (pt x₀ z, i) *
      (comb U x₀ w (Function.update z i (z i + 1)) 4)⁻¹ := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) ≤ 3 * n := by positivity
  have hB0 : (0 : ℝ) ≤ 4 * ‖(1 : M)‖ ^ 2 := by positivity
  have hP0 : ∀ s ∈ S, 0 ≤ P s := fun s _ ↦ by
    rw [hP]
    exact planePrice_nonneg ρ U Bad hn0 hB0 _ _ _
  have hlt : ∀ s ∈ S, i < s.1 := fun s hs ↦ by
    rw [hS] at hs
    exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2
  have h1 : offOne ρ g ≤ ∑ s ∈ S, c s := by
    have h := offOne_loop_le hρ U x₀ i w z
    simp only [hc]
    rw [hg, hS]
    exact h.trans (le_of_eq (Finset.sum_sigma (Finset.univ.filter fun κ : Fin 4 ↦ i < κ)
      (fun κ ↦ Finset.Ico (min (w κ) (z κ)) (max (w κ) (z κ))) fun s ↦
        cell ρ U (pt x₀ (Function.update (mix (s.1 : ℕ) z w) s.1 s.2)) s.1 i).symm)
  have h2 : (S.card : ℝ) ≤ 3 * n := by
    have h3 : S.card ≤ 3 * n := by
      rw [hS, Finset.card_sigma]
      calc ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ),
            (Finset.Ico (min (w κ) (z κ)) (max (w κ) (z κ))).card
          ≤ ∑ _κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ), n :=
            Finset.sum_le_sum fun κ _ ↦ by
              have h4 := hw κ
              have h5 := hz κ
              rw [Nat.card_Ico]
              omega
        _ = (Finset.univ.filter fun κ : Fin 4 ↦ i < κ).card * n := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 3 * n := Nat.mul_le_mul_right n (card_above_le i)
    exact_mod_cast h3
  have h5 : ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ),
      ∑ j ∈ Finset.Ico (min (w κ) (z κ)) (max (w κ) (z κ)),
        planePrice ρ U Bad (3 * n) (4 * ‖(1 : M)‖ ^ 2)
          (pt x₀ (Function.update (mix (κ : ℕ) z w) κ j)) κ i = ∑ s ∈ S, P s := by
    simp only [hP]
    rw [hS]
    exact (Finset.sum_sigma (Finset.univ.filter fun κ : Fin 4 ↦ i < κ)
      (fun κ ↦ Finset.Ico (min (w κ) (z κ)) (max (w κ) (z κ))) fun s ↦
        planePrice ρ U Bad (3 * n) (4 * ‖(1 : M)‖ ^ 2)
          (pt x₀ (Function.update (mix (s.1 : ℕ) z w) s.1 s.2)) s.1 i).symm
  rw [h5, ← hg]
  by_cases hb : ∃ s ∈ S, ∃ h : i < s.1,
      ((pt x₀ (Function.update (mix (s.1 : ℕ) z w) s.1 s.2), ⟨(i, s.1), h⟩) : Plaquette4D N) ∈ Bad
  · obtain ⟨s, hs, h, hbs⟩ := hb
    have h6 : P s = 4 * ‖(1 : M)‖ ^ 2 := by
      rw [hP, planePrice_eq ρ U Bad _ _ _ h]
      unfold price
      simp only [hbs, ↓reduceIte]
    calc offOne ρ g ^ 2 ≤ (2 * ‖(1 : M)‖) ^ 2 :=
          pow_le_pow_left₀ (offOne_nonneg ρ g) (offOne_le_two hρ g) 2
      _ = P s := by
          rw [h6]
          ring
      _ ≤ ∑ s ∈ S, P s := Finset.single_le_sum hP0 hs
  · have h6 : ∀ s ∈ S, P s = 3 * n * c s ^ 2 := by
      intro s hs
      have h := hlt s hs
      have h7 : ((pt x₀ (Function.update (mix (s.1 : ℕ) z w) s.1 s.2), ⟨(i, s.1), h⟩) :
          Plaquette4D N) ∉ Bad := fun h8 ↦ hb ⟨s, hs, h, h8⟩
      rw [hP, hc, planePrice_eq ρ U Bad _ _ _ h, cell_eq_plaq hρ U _ h]
      unfold price
      simp only [h7, ↓reduceIte]
    rw [Finset.sum_congr rfl h6, ← Finset.mul_sum]
    calc offOne ρ g ^ 2 ≤ (∑ s ∈ S, c s) ^ 2 := pow_le_pow_left₀ (offOne_nonneg ρ g) h1 2
      _ ≤ S.card * ∑ s ∈ S, c s ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ 3 * n * ∑ s ∈ S, c s ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)

end Square

/-! ## Section 5. Every place is swept the same number of times -/

section Count

variable {n : ℕ}

/-- The coordinates of a point of a cube with `n` sites a side, as natural numbers. -/
def num (t : Fin 4 → Fin n) : Fin 4 → ℕ := fun μ ↦ (t μ : ℕ)

theorem num_lt (t : Fin 4 → Fin n) (μ : Fin 4) : num t μ < n := (t μ).2

theorem num_injective : Function.Injective (num (n := n)) := fun _ _ h ↦
  funext fun μ ↦ Fin.ext (congrFun h μ)

theorem num_update (t : Fin 4 → Fin n) (κ : Fin 4) (j : Fin n) :
    num (Function.update t κ j) = Function.update (num t) κ (j : ℕ) := by
  funext μ
  change ((Function.update t κ j μ : Fin n) : ℕ) = _
  by_cases h : μ = κ
  · rw [h, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    rfl

theorem num_mix (k : ℕ) (z w : Fin 4 → Fin n) : num (mix k z w) = mix k (num z) (num w) := by
  funext μ
  change (((if (μ : ℕ) < k then z μ else w μ) : Fin n) : ℕ) =
    if (μ : ℕ) < k then ((z μ : Fin n) : ℕ) else ((w μ : Fin n) : ℕ)
  split_ifs <;> rfl

/-- One coordinate of a point put anew runs over the cube `n` times. -/
theorem sum_update (κ : Fin 4) (g : (Fin 4 → Fin n) → ℝ) :
    ∑ a : Fin 4 → Fin n, ∑ j : Fin n, g (Function.update a κ j) = n * ∑ a, g a := by
  have hinv : Function.Involutive fun p : (Fin 4 → Fin n) × Fin n ↦
      ((Function.update p.1 κ p.2, p.1 κ) : (Fin 4 → Fin n) × Fin n) := by
    rintro ⟨a, j⟩
    refine Prod.ext ?_ ?_
    · change Function.update (Function.update a κ j) κ (a κ) = a
      rw [Function.update_idem, Function.update_eq_self]
    · change Function.update a κ j κ = j
      rw [Function.update_self]
  have h := Equiv.sum_comp (hinv.toPerm _) fun p : (Fin 4 → Fin n) × Fin n ↦ g p.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  refine h.trans ?_
  change ∑ a : Fin 4 → Fin n, ∑ _j : Fin n, g a = n * ∑ a, g a
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

/-- The first `k` coordinates of one point and the others of another run over the cube `n ^ 4`
    times. -/
theorem sum_mix (k : ℕ) (F : (Fin 4 → Fin n) → ℝ) :
    ∑ w : Fin 4 → Fin n, ∑ z : Fin 4 → Fin n, F (mix k z w) = (n : ℝ) ^ 4 * ∑ a, F a := by
  have hinv : Function.Involutive fun p : (Fin 4 → Fin n) × (Fin 4 → Fin n) ↦
      ((mix k p.2 p.1, mix k p.1 p.2) : (Fin 4 → Fin n) × (Fin 4 → Fin n)) := by
    rintro ⟨w, z⟩
    refine Prod.ext (funext fun μ ↦ ?_) (funext fun μ ↦ ?_)
    · change mix k (mix k w z) (mix k z w) μ = w μ
      unfold mix
      by_cases h : (μ : ℕ) < k
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
    · change mix k (mix k z w) (mix k w z) μ = z μ
      unfold mix
      by_cases h : (μ : ℕ) < k
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
  have h := Equiv.sum_comp (hinv.toPerm _) fun p : (Fin 4 → Fin n) × (Fin 4 → Fin n) ↦ F p.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  refine h.trans ?_
  change ∑ w : Fin 4 → Fin n, ∑ _z : Fin 4 → Fin n, F w = (n : ℝ) ^ 4 * ∑ a, F a
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Finset.mul_sum]

/-- **(2) `sum_sweep`.** EVERY PLACE IS SWEPT EQUALLY: over all starts `w`, all ends `z` and all
    values `j` of one coordinate, the points of the comb paths along one axis run over the cube
    `n ^ 5` times. -/
theorem sum_sweep (κ : Fin 4) (g : (Fin 4 → Fin n) → ℝ) :
    ∑ w : Fin 4 → Fin n, ∑ z : Fin 4 → Fin n, ∑ j : Fin n,
      g (Function.update (mix (κ : ℕ) z w) κ j) = (n : ℝ) ^ 5 * ∑ y, g y := by
  refine (sum_mix (κ : ℕ) fun a ↦ ∑ j : Fin n, g (Function.update a κ j)).trans ?_
  rw [sum_update]
  ring

/-- A function of the plaquettes, kept where the plaquette lies in the cube. -/
def inside (n : ℕ) (g : (Fin 4 → ℕ) → Fin 4 → Fin 4 → ℝ) (y : Fin 4 → ℕ) (κ i : Fin 4) : ℝ :=
  if y i + 1 < n ∧ y κ + 1 < n then g y κ i else 0

theorem inside_nonneg {g : (Fin 4 → ℕ) → Fin 4 → Fin 4 → ℝ} (hg : ∀ y κ i, 0 ≤ g y κ i)
    (y : Fin 4 → ℕ) (κ i : Fin 4) : 0 ≤ inside n g y κ i := by
  unfold inside
  split_ifs
  · exact hg y κ i
  · exact le_rfl

/-- The strip of one axis within the cube. -/
theorem sum_strip_le {g : (Fin 4 → ℕ) → Fin 4 → Fin 4 → ℝ} (hg : ∀ y κ i, 0 ≤ g y κ i)
    (w z : Fin 4 → Fin n) {i κ : Fin 4} (hi : i < κ) (hz : num z i + 1 < n) :
    ∑ j ∈ Finset.Ico (min (num w κ) (num z κ)) (max (num w κ) (num z κ)),
        g (Function.update (mix (κ : ℕ) (num z) (num w)) κ j) κ i ≤
      ∑ j : Fin n, inside n g (num (Function.update (mix (κ : ℕ) z w) κ j)) κ i := by
  have h4 := num_lt w κ
  have h5 := num_lt z κ
  have h2 : ∀ j : ℕ, Function.update (mix (κ : ℕ) (num z) (num w)) κ j i = num z i := fun j ↦ by
    have h3 : (i : ℕ) < κ := hi
    rw [Function.update_of_ne (ne_of_lt hi)]
    unfold mix
    simp only [h3, ↓reduceIte]
  have h6 : ∑ j : Fin n, inside n g (num (Function.update (mix (κ : ℕ) z w) κ j)) κ i =
      ∑ j ∈ Finset.range n,
        inside n g (Function.update (mix (κ : ℕ) (num z) (num w)) κ j) κ i := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [num_update, num_mix]
  rw [h6]
  calc ∑ j ∈ Finset.Ico (min (num w κ) (num z κ)) (max (num w κ) (num z κ)),
        g (Function.update (mix (κ : ℕ) (num z) (num w)) κ j) κ i
      = ∑ j ∈ Finset.Ico (min (num w κ) (num z κ)) (max (num w κ) (num z κ)),
          inside n g (Function.update (mix (κ : ℕ) (num z) (num w)) κ j) κ i := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have h3 := (Finset.mem_Ico.mp hj).2
        have h7 : j + 1 < n := by omega
        unfold inside
        rw [h2 j, Function.update_self]
        simp only [hz, h7, and_self, ↓reduceIte]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_range.mpr (by
          have h3 := (Finset.mem_Ico.mp hj).2
          omega)) fun j _ _ ↦ inside_nonneg hg _ _ _

/-- **(2) `sum_strips_le`.** THE STRIPS OF ALL LINKS OVER ALL STARTS use every plaquette of the cube
    at most `n ^ 5` times. -/
theorem sum_strips_le {g : (Fin 4 → ℕ) → Fin 4 → Fin 4 → ℝ} (hg : ∀ y κ i, 0 ≤ g y κ i) :
    ∑ w : Fin 4 → Fin n, ∑ i : Fin 4, ∑ z : Fin 4 → Fin n, (if num z i + 1 < n then
      ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ),
        ∑ j ∈ Finset.Ico (min (num w κ) (num z κ)) (max (num w κ) (num z κ)),
          g (Function.update (mix (κ : ℕ) (num z) (num w)) κ j) κ i else 0) ≤
      (n : ℝ) ^ 5 * ∑ i : Fin 4, ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ),
        ∑ y : Fin 4 → Fin n, inside n g (num y) κ i := by
  calc _ ≤ ∑ w : Fin 4 → Fin n, ∑ i : Fin 4, ∑ z : Fin 4 → Fin n,
        ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ), ∑ j : Fin n,
          inside n g (num (Function.update (mix (κ : ℕ) z w) κ j)) κ i := by
        refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun z _ ↦ ?_
        split_ifs with hz
        · exact Finset.sum_le_sum fun κ hκ ↦ sum_strip_le hg w z (Finset.mem_filter.mp hκ).2 hz
        · exact Finset.sum_nonneg fun κ _ ↦ Finset.sum_nonneg fun j _ ↦ inside_nonneg hg _ _ _
    _ = ∑ i : Fin 4, ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ),
          ∑ w : Fin 4 → Fin n, ∑ z : Fin 4 → Fin n, ∑ j : Fin n,
            inside n g (num (Function.update (mix (κ : ℕ) z w) κ j)) κ i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦
          (Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ i : Fin 4, ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ),
          (n : ℝ) ^ 5 * ∑ y : Fin 4 → Fin n, inside n g (num y) κ i :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun κ _ ↦
          sum_sweep κ fun y ↦ inside n g (num y) κ i
    _ = _ := by simp only [Finset.mul_sum]

/-- The sum over the planes as a sum over the ordered pairs of axes. -/
theorem sum_pairs (H : Fin 4 → Fin 4 → ℝ) :
    ∑ i : Fin 4, ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ), H i κ =
      ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, H d.1.1 d.1.2 := by
  have h : ∑ d ∈ Finset.univ.filter (fun d : Fin 4 × Fin 4 ↦ d.1 < d.2), H d.1 d.2 =
      ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, H d.1.1 d.1.2 :=
    Finset.sum_subtype (Finset.univ.filter fun d : Fin 4 × Fin 4 ↦ d.1 < d.2)
      (fun d ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).2,
        fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ d, h⟩⟩) fun d : Fin 4 × Fin 4 ↦ H d.1 d.2
  refine Eq.trans ?_ h
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_filter _ _

end Count

/-! ## Section 6. Frames of any field in a cube -/

section Frames

variable {N : Fin 4 → ℕ} {G : Type*} [Group G]

/-- **(3) `innerLinks`.** The links with both ends in the cube with `n` sites a side at `x₀`. -/
def innerLinks (x₀ : Site4D N) (n : ℕ) : Finset (Link4D N) :=
  ((Finset.univ : Finset ((Fin 4 → Fin n) × Fin 4)).filter
    fun q ↦ num q.1 q.2 + 1 < n).image fun q ↦ (pt x₀ (num q.1), q.2)

/-- **(3) `innerPlaqs`.** The plaquettes with all corners in the cube with `n` sites a side at
    `x₀`. -/
def innerPlaqs (x₀ : Site4D N) (n : ℕ) : Finset (Plaquette4D N) :=
  ((Finset.univ : Finset ((Fin 4 → Fin n) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })).filter
    fun q ↦ num q.1 q.2.1.1 + 1 < n ∧ num q.1 q.2.1.2 + 1 < n).image
      fun q ↦ (pt x₀ (num q.1), q.2)

/-- The coordinates of a site from the base site `x₀`. -/
def rel (x₀ x : Site4D N) : Fin 4 → ℕ := fun μ ↦ (x μ - x₀ μ).val

theorem rel_pt (x₀ : Site4D N) {a : Fin 4 → ℕ} (h : ∀ μ, a μ < N μ) : rel x₀ (pt x₀ a) = a :=
  funext fun μ ↦ by
    change (x₀ μ + (a μ : ZMod (N μ)) - x₀ μ).val = a μ
    rw [add_sub_cancel_left]
    exact ZMod.val_natCast_of_lt (h μ)

theorem pt_num_injective (x₀ : Site4D N) {n : ℕ} (hN : ∀ μ, n ≤ N μ) :
    Function.Injective fun t : Fin 4 → Fin n ↦ pt x₀ (num t) := fun s t h ↦ by
  have h1 : pt x₀ (num s) = pt x₀ (num t) := h
  have h2 := congrArg (rel x₀) h1
  rw [rel_pt x₀ fun μ ↦ (num_lt s μ).trans_le (hN μ),
    rel_pt x₀ fun μ ↦ (num_lt t μ).trans_le (hN μ)] at h2
  exact num_injective h2

theorem sum_innerLinks (x₀ : Site4D N) {n : ℕ} (hN : ∀ μ, n ≤ N μ) (F : Link4D N → ℝ) :
    ∑ e ∈ innerLinks x₀ n, F e =
      ∑ i : Fin 4, ∑ z : Fin 4 → Fin n,
        if num z i + 1 < n then F (pt x₀ (num z), i) else 0 := by
  have hinj : Function.Injective fun q : (Fin 4 → Fin n) × Fin 4 ↦
      ((pt x₀ (num q.1), q.2) : Link4D N) := by
    rintro ⟨s, i⟩ ⟨t, k⟩ h
    have h1 : pt x₀ (num s) = pt x₀ (num t) := congrArg Prod.fst h
    have h2 : i = k := congrArg Prod.snd h
    rw [h2, pt_num_injective x₀ hN h1]
  unfold innerLinks
  refine (Finset.sum_image hinj.injOn).trans ((Finset.sum_filter _ _).trans ?_)
  exact Fintype.sum_prod_type_right _

theorem sum_innerPlaqs (x₀ : Site4D N) {n : ℕ} (hN : ∀ μ, n ≤ N μ) (F : Plaquette4D N → ℝ) :
    ∑ p ∈ innerPlaqs x₀ n, F p =
      ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ y : Fin 4 → Fin n,
        if num y d.1.1 + 1 < n ∧ num y d.1.2 + 1 < n then F (pt x₀ (num y), d) else 0 := by
  have hinj : Function.Injective fun q : (Fin 4 → Fin n) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦
      ((pt x₀ (num q.1), q.2) : Plaquette4D N) := by
    rintro ⟨s, i⟩ ⟨t, k⟩ h
    have h1 : pt x₀ (num s) = pt x₀ (num t) := congrArg Prod.fst h
    have h2 : i = k := congrArg Prod.snd h
    rw [h2, pt_num_injective x₀ hN h1]
  unfold innerPlaqs
  refine (Finset.sum_image hinj.injOn).trans ((Finset.sum_filter _ _).trans ?_)
  exact Fintype.sum_prod_type_right _

variable {M : Type*} [NormedRing M] {ρ : G →* M}

/-- The mean over all starts: one start is as good as the mean. -/
theorem exists_start (hρ : ∀ g, TwoSided (ρ g)) {n : ℕ} (hn : 0 < n) (hN : ∀ μ, n ≤ N μ)
    (U : Link4D N → G) (x₀ : Site4D N) (Bad : Finset (Plaquette4D N)) :
    ∃ w : Fin 4 → Fin n, ∑ i : Fin 4, ∑ z : Fin 4 → Fin n, (if num z i + 1 < n then
      offOne ρ (comb U x₀ (num w) (num z) 4 * U (pt x₀ (num z), i) *
        (comb U x₀ (num w) (Function.update (num z) i (num z i + 1)) 4)⁻¹) ^ 2 else 0) ≤
      n * ∑ p ∈ innerPlaqs x₀ n, price ρ U Bad (3 * n) (4 * ‖(1 : M)‖ ^ 2) p := by
  obtain ⟨T, hT⟩ : ∃ T, T =
      ∑ p ∈ innerPlaqs x₀ n, price ρ U Bad (3 * n) (4 * ‖(1 : M)‖ ^ 2) p := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) ≤ 3 * n := by positivity
  have hB0 : (0 : ℝ) ≤ 4 * ‖(1 : M)‖ ^ 2 := by positivity
  obtain ⟨g, hg⟩ : ∃ g : (Fin 4 → ℕ) → Fin 4 → Fin 4 → ℝ, ∀ y κ i, g y κ i =
      planePrice ρ U Bad (3 * n) (4 * ‖(1 : M)‖ ^ 2) (pt x₀ y) κ i := ⟨_, fun _ _ _ ↦ rfl⟩
  have hg0 : ∀ y κ i, 0 ≤ g y κ i := fun y κ i ↦ by
    rw [hg]
    exact planePrice_nonneg ρ U Bad hn0 hB0 _ _ _
  have h1 : ∑ i : Fin 4, ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ),
      ∑ y : Fin 4 → Fin n, inside n g (num y) κ i = T := by
    refine (sum_pairs fun i κ ↦ ∑ y : Fin 4 → Fin n, inside n g (num y) κ i).trans ?_
    rw [hT, sum_innerPlaqs x₀ hN]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have h2 : g (num y) d.1.2 d.1.1 =
        price ρ U Bad (3 * n) (4 * ‖(1 : M)‖ ^ 2) (pt x₀ (num y), d) :=
      (hg _ _ _).trans (planePrice_eq ρ U Bad _ _ _ d.2)
    unfold inside
    rw [h2]
  have hne : (Finset.univ : Finset (Fin 4 → Fin n)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hn⟩, Finset.mem_univ _⟩
  have h2 : ∑ _w : Fin 4 → Fin n, (n : ℝ) * T = (n : ℝ) ^ 5 * T := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    ring
  have h3 := sum_strips_le (n := n) hg0
  rw [h1, ← h2] at h3
  rw [← hT]
  have h4 : ∑ w : Fin 4 → Fin n, ∑ i : Fin 4, ∑ z : Fin 4 → Fin n, (if num z i + 1 < n then
      offOne ρ (comb U x₀ (num w) (num z) 4 * U (pt x₀ (num z), i) *
        (comb U x₀ (num w) (Function.update (num z) i (num z i + 1)) 4)⁻¹) ^ 2 else 0) ≤
      ∑ _w : Fin 4 → Fin n, (n : ℝ) * T := by
    refine h3.trans' ?_
    refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun z _ ↦ ?_
    split_ifs with hz
    · simp only [hg]
      exact sq_loop_le hρ U x₀ Bad i (num_lt w) (num_lt z)
    · exact le_rfl
  obtain ⟨w, _, hw⟩ := Finset.exists_le_of_sum_le hne h4
  exact ⟨w, hw⟩

/-- **(3) `exists_frames`.** EVERY FIELD HAS FRAMES IN A CUBE AT THE COST OF ITS PLAQUETTES TIMES
    THE SQUARE OF THE SIDE, AND OF A FIXED PRICE FOR EACH PLAQUETTE LEFT OUT. For a homomorphism `ρ`
    into contractions, every cube with `n` sites a side in a torus with sides at least `n`, every
    field `U` and every set `Bad` of plaquettes there are elements `r x` at the sites such that the
    links of the cube read in them have squares of distances from the unit with a sum of at most
    `3 n ^ 2` times that of the plaquettes of the cube off `Bad` and `4 ‖1‖ ^ 2 n` for each
    plaquette of the cube in `Bad`. The numbers read neither the field nor the torus. -/
theorem exists_frames (hρ : ∀ g, TwoSided (ρ g)) {n : ℕ} (hn : 0 < n) (hN : ∀ μ, n ≤ N μ)
    (U : Link4D N → G) (x₀ : Site4D N) (Bad : Finset (Plaquette4D N)) :
    ∃ r : Site4D N → G, ∑ e ∈ innerLinks x₀ n,
      offOne ρ ((r e.1)⁻¹ * U e * r (shiftSite4D e.1 e.2)) ^ 2 ≤
        3 * n ^ 2 * ∑ p ∈ (innerPlaqs x₀ n).filter (· ∉ Bad),
          offOne ρ (plaquetteHolonomy4D U p) ^ 2 +
        4 * ‖(1 : M)‖ ^ 2 * n * ((innerPlaqs x₀ n).filter (· ∈ Bad)).card := by
  obtain ⟨w, hw⟩ := exists_start hρ hn hN U x₀ Bad
  refine ⟨fun x ↦ (comb U x₀ (num w) (rel x₀ x) 4)⁻¹, ?_⟩
  rw [sum_innerLinks x₀ hN]
  have h1 : ∀ (i : Fin 4) (z : Fin 4 → Fin n), num z i + 1 < n →
      ((comb U x₀ (num w) (rel x₀ (pt x₀ (num z))) 4)⁻¹)⁻¹ * U (pt x₀ (num z), i) *
        (comb U x₀ (num w) (rel x₀ (shiftSite4D (pt x₀ (num z)) i)) 4)⁻¹ =
      comb U x₀ (num w) (num z) 4 * U (pt x₀ (num z), i) *
        (comb U x₀ (num w) (Function.update (num z) i (num z i + 1)) 4)⁻¹ := by
    intro i z hz
    have h2 : ∀ μ, Function.update (num z) i (num z i + 1) μ < N μ := fun μ ↦ by
      by_cases h : μ = i
      · rw [h, Function.update_self]
        exact hz.trans_le (hN i)
      · rw [Function.update_of_ne h]
        exact (num_lt z μ).trans_le (hN μ)
    rw [rel_pt x₀ fun μ ↦ (num_lt z μ).trans_le (hN μ), shift_pt, rel_pt x₀ h2, inv_inv]
  have h3 : ∑ i : Fin 4, ∑ z : Fin 4 → Fin n, (if num z i + 1 < n then
      offOne ρ (((comb U x₀ (num w) (rel x₀ (pt x₀ (num z))) 4)⁻¹)⁻¹ * U (pt x₀ (num z), i) *
        (comb U x₀ (num w) (rel x₀ (shiftSite4D (pt x₀ (num z)) i)) 4)⁻¹) ^ 2 else 0) ≤
      n * ∑ p ∈ innerPlaqs x₀ n, price ρ U Bad (3 * n) (4 * ‖(1 : M)‖ ^ 2) p := by
    refine le_trans (le_of_eq ?_) hw
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with hz
    · rw [h1 i z hz]
    · rfl
  refine h3.trans (le_of_eq ?_)
  unfold price
  rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

end Frames

/-! ## Section 7. SU(2) with Wilson's trace -/

section Quaternions

/-- **(4) `quatHom`.** The unit quaternion of an element of SU(2) as a homomorphism. -/
def quatHom : SU2Group →* ℍ where
  toFun := quat
  map_one' := quat_one
  map_mul' := quat_mul

theorem twoSided_quatHom (g : SU2Group) : TwoSided (quatHom g) := by
  have h : ‖quatHom g‖ = 1 := norm_quat g
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · exact le_of_eq (by rw [norm_mul, h, one_mul])
  · exact le_of_eq (by rw [norm_mul, h, mul_one])

theorem sq_offOne_quatHom (g : SU2Group) :
    offOne quatHom g ^ 2 = 2 - charPlaq SU2Group su2FundRep g := by
  rw [charPlaq_eq_two_sub, sub_sub_cancel]
  rfl

/-- **(4) `su2_exists_frames`.** EVERY FIELD OF SU(2) HAS FRAMES IN A CUBE AT THE COST OF ITS
    PLAQUETTES TIMES THE SQUARE OF THE SIDE: for every cube with `n` sites a side in a torus with
    sides at least `n`, every field `U` and every set `Bad` of plaquettes there are elements `r x`
    with `∑ (2 - Re tr (r(x)⁻¹ U_e r(x'))) ≤ 3 n ^ 2 ∑ (2 - Re tr U_p) + 4 n |Bad|`, the first sum
    over the links of the cube, the second over its plaquettes off `Bad`. -/
theorem su2_exists_frames {N : Fin 4 → ℕ} {n : ℕ} (hn : 0 < n) (hN : ∀ μ, n ≤ N μ)
    (U : Link4D N → SU2Group) (x₀ : Site4D N) (Bad : Finset (Plaquette4D N)) :
    ∃ r : Site4D N → SU2Group, ∑ e ∈ innerLinks x₀ n,
      (2 - charPlaq SU2Group su2FundRep ((r e.1)⁻¹ * U e * r (shiftSite4D e.1 e.2))) ≤
        3 * n ^ 2 * ∑ p ∈ (innerPlaqs x₀ n).filter (· ∉ Bad),
          (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) +
        4 * n * ((innerPlaqs x₀ n).filter (· ∈ Bad)).card := by
  obtain ⟨r, hr⟩ := exists_frames twoSided_quatHom hn hN U x₀ Bad
  refine ⟨r, ?_⟩
  simp only [sq_offOne_quatHom, norm_one, one_pow, mul_one] at hr
  exact hr

end Quaternions

end

end Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
