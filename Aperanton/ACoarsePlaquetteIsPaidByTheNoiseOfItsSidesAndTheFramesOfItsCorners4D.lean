/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
import Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
/-!
# A coarse plaquette is paid by the noise of its sides and the frames of its corners

Namespace `Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D`.

## What it binds

`frameEnergy`, `framedLine`, `linePull`, `cubeLinks`, `blockWeight` (the module
`ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D`): the kernel of one block step
of any side `L` with frames drawn at random; `pt`, `mix`, `innerLinks`, `sum_sweep`, `quatHom` (the
module `FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D`): the coordinates
of a cube, its links and the count of the comb paths; `lineHol`, `along`, `offOne`: straight lines
and the distance from the unit; `quat`, `charPlaq_eq_two_sub`: `2 - Re tr g = ‖quat g - 1‖ ^ 2`.

## What it proves

1. `norm_between_sub_le`, `norm_line_sub_le`: two families of frames `r`, `r'` of one field. The
   change `r (x) ^ (-1) r' (x)` from one to the other moves along a link by at most the two readings
   of the link, and a straight line read in `r` at its start and in `r'` at its end is near this
   change.
2. `sum_pairs_sub_le`: THE INEQUALITY OF POINCARE IN THE MEAN. Over all pairs of sites of a cube
   with `n` sites a side the differences of a function add up to at most `n ^ 5` times the sum of
   its changes along the links of the cube.
3. `sum_norm_lineMean_sub_le`, `exists_common_site`: ONE SITE SERVES THE FOUR SIDES of a coarse
   plaquette. For weights of the starts of at most `W / n ^ 4` there is a site at which the changes
   between the frames of the corners are within `(2 W / n)` times the roots of the frame energies of
   the means of the lines of all four sides.
4. `noise`, `linePull_eq`: the law of a coarse link, given the fine field and the frames, has the
   density `exp (-2 a noise)` up to its normalisation, `noise ≥ 0` the norm of the mean less its
   inner product with the link.
5. `su2_coarse_plaquette_le`, `su2_block_plaquette_le`: HEALING IN ONE STEP. For the step of side
   `L` with the blocks of side `L` and the frames on the cubes of side `3 L`, for EVERY fine field,
   ALL frames and EVERY coarse field `V`: the distance of the quaternion of a coarse plaquette of
   `V` from one is at most the sum over its four sides of the roots of `2 noise`, and `128 / L`
   times the sum over its four corners of the roots of the energies of their frames.

## The proof

At one site the four changes between the frames of the corners close to one, whatever the frames
are. The mean of the lines of a side is near the change at every site of the common cube, in the
mean over the site: a line read in the frames of its start is within the sum of its links of the
unit, and the change moves by the readings of the links, which the inequality of Poincare adds up. A
unit quaternion is within the root of `2 noise` and the distance of the mean from the unit sphere of
the mean. So the four links of `V` are near four elements whose loop is one.

## The row

Root 2920 gives the healing of the coarse field through many block steps near the unit, with a
constant that reads the number of levels. Here one step of any side does it, at every fine field, at
every value of the frames and at every coarse field, with `128 / L`.

## The constants at the values the hypotheses force

`W = 16`, `n = 2 L` for the blocks, so `16 W / n = 128 / L`. AGAINST THE QUANTITY IT STANDS BESIDE:
the energy of the best frames on a cube of `3 L` sites is at most `27 L ^ 2` times the energy of its
plaquettes off a set and `12 L` for each plaquette of the set (`su2_exists_frames`), so for a fine
field with plaquettes of total energy `E` in the cube the second summand is at most
`512 · 6 · E ^ (1/2)`, free of `L`, and one plaquette left out costs a number times `L ^ (-1/2)`.
The program `one_step_healing.cjs` (section 11.12 of the page named below) reads a ratio of the two
sides of at most `.05` for `L = 2, 4`.

## The controls

All frames and all links one, `V` one: both sides are zero. A coarse field with noise zero over a
pure gauge with its own frames: the loop is one. The forged claim leaves out that the links of the
cube are read by the frames of the third corner: frames there that turn from site to site then cost
nothing, their mean lines are zero, and `V` is free.

## The field it works towards

The statement on rough places of the step of side `L` with random frames (lemma 9 and the recursion
of section 11.12 of the page
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`),
which takes the place of the statement on groups of block steps in the class of the weights of the
levels, for the orders of the annulus means (root 2371) in the second hypothesis of the end theorem
of SU(2) (root 2935).

## The names it supplies

`framedLink`; `between`; `offOne_one`; `norm_mul_mul_sub_le`; `offOne_mul_le_add`;
`norm_between_sub_le`; `offOne_line_le`; `norm_line_sub_le`; `frameSum`; `frameSum_nonneg`;
`offOne_loop_four_le`; `norm_axis_sub_le`; `norm_walk_sub_le`; `mem_innerLinks`;
`card_innerLinks_le`; `sum_innerLinks_le_sqrt`; `sum_inj_le`; `along_pt_injective`; `update_num_lt`;
`sum_line_links_le`; `sum_line_ends_le`; `sum_axis_le`; `sum_walks_le`; `sum_pairs_sub_le`;
`CubeWeight`; `cubeWeight_bound_nonneg`; `cubeWeight_size_nonneg`; `cubeWeight_sum_mul_le`;
`lineMean`; `norm_lineMean_sub_le`; `sum_norm_lineMean_sub_le`; `exists_common_site`; `noise`;
`noise_nonneg`; `norm_sub_le_noise`; `su2_loop_le`; `charPlaq_mul_inv`; `charPlaq_one_eq`;
`stepMean`; `linePull_eq`; `cornerEnergy`; `frameEnergy_eq`; `sum_innerLinks_le_cornerEnergy`;
`su2_coarse_plaquette_le`; `blockBase`; `coarseOf_pt`; `eq_pt_of_coarseOf`;
`sum_blockWeight_eq_one`; `cubeWeight_block`; `innerLinks_subset_cubeLinks`;
`su2_block_plaquette_le`.

## The domain of the statements

Items 1 to 3: every group with a homomorphism into the elements of a normed ring that raise no norm,
every torus of four dimensions with sides at least `n`. Items 4 and 5: SU(2) with the trace of its
fundamental representation; the last statement for tori whose sides are `L` times the sides of the
coarse torus, with at least two blocks a side.
-/

set_option autoImplicit false

namespace Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D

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
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (TwoSided along along_zero along_succ
  along_injective offOne offOne_nonneg)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (charPlaq_eq_two_sub)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (frameEnergy
  framedLine linePull coarseOf NearBlock cubeLinks blockWeight blockWeight_nonneg)

/-! ## Section 1. Two families of frames of one field -/

section Pair

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {M : Type*} [NormedRing M] {ρ : G →* M}

/-- **(1) `framedLink`.** The link `e` of a field read in the frames `r` at its two ends. -/
def framedLink (U : Link4D N → G) (r : Site4D N → G) (e : Link4D N) : G :=
  (r e.1)⁻¹ * U e * r (shiftSite4D e.1 e.2)

/-- **(1) `between`.** The change from the frames `r` to the frames `r'` at the site `x`. -/
def between (r r' : Site4D N → G) (x : Site4D N) : G := (r x)⁻¹ * r' x

theorem offOne_one (ρ : G →* M) : offOne ρ 1 = 0 := by
  unfold offOne
  rw [map_one, sub_self, norm_zero]

theorem norm_mul_mul_sub_le (hρ : ∀ g, TwoSided (ρ g)) (a g b : G) :
    ‖ρ (a * g * b) - ρ g‖ ≤ offOne ρ a + offOne ρ b := by
  have h1 : ‖ρ (a * g * b) - ρ (a * g)‖ ≤ offOne ρ b := by
    have e : ρ (a * g * b) - ρ (a * g) = ρ (a * g) * (ρ b - 1) := by
      rw [map_mul ρ (a * g) b, mul_sub, mul_one]
    rw [e]
    exact (hρ (a * g)).1 _
  have h2 : ‖ρ (a * g) - ρ g‖ ≤ offOne ρ a := by
    have e : ρ (a * g) - ρ g = (ρ a - 1) * ρ g := by
      rw [map_mul, sub_mul, one_mul]
    rw [e]
    exact (hρ g).2 _
  have h3 := norm_sub_le_norm_sub_add_norm_sub (ρ (a * g * b)) (ρ (a * g)) (ρ g)
  linarith

theorem offOne_mul_le_add (hρ : ∀ g, TwoSided (ρ g)) (a b : G) :
    offOne ρ (a * b) ≤ offOne ρ a + offOne ρ b := by
  have h := norm_mul_mul_sub_le hρ a 1 b
  rw [mul_one, map_one] at h
  exact h

/-- Along a link the change between two families of frames moves by at most the two readings of the
    link. -/
theorem norm_between_sub_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (r r' : Site4D N → G)
    (x : Site4D N) (κ : Fin 4) :
    ‖ρ (between r r' (shiftSite4D x κ)) - ρ (between r r' x)‖ ≤
      offOne ρ (framedLink U r (x, κ)) + offOne ρ (framedLink U r' (x, κ)) := by
  have e : between r r' x =
      framedLink U r (x, κ) * between r r' (shiftSite4D x κ) * (framedLink U r' (x, κ))⁻¹ := by
    change (r x)⁻¹ * r' x = (r x)⁻¹ * U (x, κ) * r (shiftSite4D x κ) *
      ((r (shiftSite4D x κ))⁻¹ * r' (shiftSite4D x κ)) *
        ((r' x)⁻¹ * U (x, κ) * r' (shiftSite4D x κ))⁻¹
    group
  have h := norm_mul_mul_sub_le hρ (framedLink U r (x, κ)) (between r r' (shiftSite4D x κ))
    (framedLink U r' (x, κ))⁻¹
  rw [← e, offOne_inv_eq hρ, norm_sub_rev] at h
  exact h

/-- A straight line read in the frames at its two ends is within the sum of its links of the
    unit. -/
theorem offOne_line_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (r : Site4D N → G)
    (x : Site4D N) (ν : Fin 4) (L : ℕ) :
    offOne ρ ((r x)⁻¹ * axisHol U x ν L * r (along x ν L)) ≤
      ∑ j ∈ Finset.range L, offOne ρ (framedLink U r (along x ν j, ν)) := by
  induction L with
  | zero =>
    exact le_of_eq (by
      rw [axisHol_zero, along_zero, mul_one, inv_mul_cancel, offOne_one, Finset.sum_range_zero])
  | succ L ih =>
    have e : (r x)⁻¹ * axisHol U x ν (L + 1) * r (along x ν (L + 1)) =
        (r x)⁻¹ * axisHol U x ν L * r (along x ν L) * framedLink U r (along x ν L, ν) := by
      rw [axisHol_succ, along_succ]
      change _ = (r x)⁻¹ * axisHol U x ν L * r (along x ν L) *
        ((r (along x ν L))⁻¹ * U (along x ν L, ν) * r (shiftSite4D (along x ν L) ν))
      group
    rw [e, Finset.sum_range_succ]
    exact (offOne_mul_le_add hρ _ _).trans (add_le_add ih le_rfl)

/-- A line read in the frames `r` at its start and `r'` at its end, against the change between the
    two families at a site `y`. -/
theorem norm_line_sub_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (r r' : Site4D N → G)
    (x : Site4D N) (ν : Fin 4) (L : ℕ) (y : Site4D N) :
    ‖ρ ((r x)⁻¹ * axisHol U x ν L * r' (along x ν L)) - ρ (between r r' y)‖ ≤
      offOne ρ ((r x)⁻¹ * axisHol U x ν L * r (along x ν L)) +
        ‖ρ (between r r' (along x ν L)) - ρ (between r r' y)‖ := by
  have e : (r x)⁻¹ * axisHol U x ν L * r' (along x ν L) =
      (r x)⁻¹ * axisHol U x ν L * r (along x ν L) * between r r' (along x ν L) := by
    unfold between
    group
  have h := norm_mul_mul_sub_le hρ ((r x)⁻¹ * axisHol U x ν L * r (along x ν L))
    (between r r' (along x ν L)) 1
  rw [mul_one, ← e, offOne_one, add_zero] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h le_rfl)

/-- **(1) `frameSum`.** The sum of the distances from the unit of the links of a cube read in the
    frames `r`. -/
def frameSum (ρ : G →* M) (U : Link4D N → G) (x₀ : Site4D N) (n : ℕ) (r : Site4D N → G) : ℝ :=
  ∑ e ∈ innerLinks x₀ n, offOne ρ (framedLink U r e)

theorem frameSum_nonneg (ρ : G →* M) (U : Link4D N → G) (x₀ : Site4D N) (n : ℕ)
    (r : Site4D N → G) : 0 ≤ frameSum ρ U x₀ n r :=
  Finset.sum_nonneg fun _ _ ↦ offOne_nonneg ρ _

/-- Four elements against four others whose loop closes. -/
theorem offOne_loop_four_le (hρ : ∀ g, TwoSided (ρ g)) (v b : Fin 4 → G)
    (hb : b 0 * b 1 * (b 2)⁻¹ * (b 3)⁻¹ = 1) :
    offOne ρ (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹) ≤ ∑ a : Fin 4, ‖ρ (v a) - ρ (b a)‖ := by
  have hm : ∀ g h g' h' : G, ‖ρ (g * h) - ρ (g' * h')‖ ≤ ‖ρ g - ρ g'‖ + ‖ρ h - ρ h'‖ := by
    intro g h g' h'
    have h1 := norm_sub_mul_mul_le hρ 1 h g g'
    have h2 := norm_sub_mul_mul_le hρ g' 1 h h'
    rw [one_mul, one_mul] at h1
    rw [mul_one, mul_one] at h2
    exact (norm_sub_le_norm_sub_add_norm_sub _ (ρ (g' * h)) _).trans (add_le_add h1 h2)
  have hi : ∀ g h : G, ‖ρ g⁻¹ - ρ h⁻¹‖ ≤ ‖ρ g - ρ h‖ := by
    intro g h
    have h1 := norm_sub_mul_mul_le hρ g⁻¹ h⁻¹ h g
    have e1 : g⁻¹ * h * h⁻¹ = g⁻¹ := by group
    have e2 : g⁻¹ * g * h⁻¹ = h⁻¹ := by group
    rw [e1, e2, norm_sub_rev (ρ h) (ρ g)] at h1
    exact h1
  have h1 := hm (v 0 * v 1 * (v 2)⁻¹) (v 3)⁻¹ (b 0 * b 1 * (b 2)⁻¹) (b 3)⁻¹
  have h2 := hm (v 0 * v 1) (v 2)⁻¹ (b 0 * b 1) (b 2)⁻¹
  have h3 := hm (v 0) (v 1) (b 0) (b 1)
  have h4 := hi (v 2) (b 2)
  have h5 := hi (v 3) (b 3)
  rw [hb, map_one] at h1
  rw [Fin.sum_univ_four]
  unfold offOne
  linarith

end Pair

/-! ## Section 2. A function of the sites along the walks of a cube -/

section Walks

variable {N : Fin 4 → ℕ} {E : Type*} [SeminormedAddCommGroup E]

theorem norm_axis_sub_le {F : Site4D N → E} {h : Link4D N → ℝ}
    (hF : ∀ x κ, ‖F (shiftSite4D x κ) - F x‖ ≤ h (x, κ)) (x₀ : Site4D N) (a : Fin 4 → ℕ)
    (κ : Fin 4) (p q : ℕ) :
    ‖F (pt x₀ (Function.update a κ q)) - F (pt x₀ (Function.update a κ p))‖ ≤
      ∑ j ∈ Finset.Ico (min p q) (max p q), h (pt x₀ (Function.update a κ j), κ) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → E, ∀ j, f j = F (pt x₀ (Function.update a κ j)) :=
    ⟨_, fun _ ↦ rfl⟩
  have h1 : ∀ j, dist (f j) (f (j + 1)) ≤ h (pt x₀ (Function.update a κ j), κ) := fun j ↦ by
    have h2 := hF (pt x₀ (Function.update a κ j)) κ
    rw [shift_pt, Function.update_self, Function.update_idem] at h2
    rw [dist_comm, dist_eq_norm, hf, hf]
    exact h2
  have h2 : ∀ m n : ℕ, m ≤ n → dist (f m) (f n) ≤
      ∑ j ∈ Finset.Ico m n, h (pt x₀ (Function.update a κ j), κ) := fun m n hmn ↦
    dist_le_Ico_sum_of_dist_le (f := f) hmn fun _ _ ↦ h1 _
  rw [← hf, ← hf]
  rcases le_total p q with h3 | h3
  · rw [min_eq_left h3, max_eq_right h3, ← dist_eq_norm, dist_comm]
    exact h2 p q h3
  · rw [min_eq_right h3, max_eq_left h3, ← dist_eq_norm]
    exact h2 q p h3

/-- **(2) `norm_walk_sub_le`.** A FUNCTION OF THE SITES between two sites of a cube: its difference
    is within the sum of its changes along the links of the walk that runs along the axes in their
    order. -/
theorem norm_walk_sub_le {F : Site4D N → E} {h : Link4D N → ℝ}
    (hF : ∀ x κ, ‖F (shiftSite4D x κ) - F x‖ ≤ h (x, κ)) (x₀ : Site4D N) (w z : Fin 4 → ℕ) :
    ‖F (pt x₀ z) - F (pt x₀ w)‖ ≤
      ∑ κ : Fin 4, ∑ j ∈ Finset.Ico (min (w κ) (z κ)) (max (w κ) (z κ)),
        h (pt x₀ (Function.update (mix (κ : ℕ) z w) κ j), κ) := by
  have h1 : dist (F (pt x₀ (mix 0 z w))) (F (pt x₀ (mix 4 z w))) ≤
      ∑ i ∈ Finset.range 4, dist (F (pt x₀ (mix i z w))) (F (pt x₀ (mix (i + 1) z w))) :=
    dist_le_range_sum_dist (fun k ↦ F (pt x₀ (mix k z w))) 4
  have h0 : mix 0 z w = w := funext fun μ ↦ by
    simp only [mix, Nat.not_lt_zero, ↓reduceIte]
  rw [mix_four, h0, dist_comm, dist_eq_norm, Finset.sum_range] at h1
  refine h1.trans (Finset.sum_le_sum fun κ _ ↦ ?_)
  have h2 := norm_axis_sub_le hF x₀ (mix (κ : ℕ) z w) κ (w κ) (z κ)
  rw [update_mix_self κ z w, ← mix_succ κ z w] at h2
  rw [dist_comm, dist_eq_norm]
  exact h2

end Walks

/-! ## Section 3. Sums over a cube -/

section Sums

variable {N : Fin 4 → ℕ} {n : ℕ}

theorem mem_innerLinks (x₀ : Site4D N) {a : Fin 4 → ℕ} (ha : ∀ μ, a μ < n) {κ : Fin 4}
    (h : a κ + 1 < n) : (pt x₀ a, κ) ∈ innerLinks x₀ n := by
  unfold innerLinks
  exact Finset.mem_image.mpr ⟨(fun μ ↦ ⟨a μ, ha μ⟩, κ),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem card_innerLinks_le (x₀ : Site4D N) (n : ℕ) :
    ((innerLinks x₀ n).card : ℝ) ≤ 4 * (n : ℝ) ^ 4 := by
  have h1 : (innerLinks x₀ n).card ≤ n ^ 4 * 4 := by
    unfold innerLinks
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (le_of_eq ?_))
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h2 : ((innerLinks x₀ n).card : ℝ) ≤ (n : ℝ) ^ 4 * 4 := by exact_mod_cast h1
  linarith

/-- The sum over the links of a cube by the root of the sum of the squares. -/
theorem sum_innerLinks_le_sqrt (x₀ : Site4D N) (n : ℕ) (δ : Link4D N → ℝ) :
    ∑ e ∈ innerLinks x₀ n, δ e ≤ 2 * (n : ℝ) ^ 2 * √(∑ e ∈ innerLinks x₀ n, δ e ^ 2) := by
  have h0 : 0 ≤ ∑ e ∈ innerLinks x₀ n, δ e ^ 2 := Finset.sum_nonneg fun e _ ↦ sq_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : (2 * (n : ℝ) ^ 2 * √(∑ e ∈ innerLinks x₀ n, δ e ^ 2)) ^ 2 =
      4 * (n : ℝ) ^ 4 * ∑ e ∈ innerLinks x₀ n, δ e ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h0]
    ring
  rw [h1]
  exact sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_right (card_innerLinks_le x₀ n) h0)

theorem sum_inj_le {ι β : Type*} {s : Finset ι} {T : Finset β} {f : ι → β}
    (hf : Function.Injective f) (hT : ∀ i ∈ s, f i ∈ T) {φ : β → ℝ} (hφ : ∀ b, 0 ≤ φ b) :
    ∑ i ∈ s, φ (f i) ≤ ∑ b ∈ T, φ b := by
  classical
  have h : ∑ b ∈ s.image f, φ b = ∑ i ∈ s, φ (f i) := Finset.sum_image hf.injOn
  rw [← h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hT) fun b _ _ ↦ hφ b

theorem along_pt_injective (x₀ : Site4D N) (hN : ∀ μ, n ≤ N μ) (ν : Fin 4) (j : ℕ) :
    Function.Injective fun t : Fin 4 → Fin n ↦ along (pt x₀ (num t)) ν j := fun _ _ h ↦
  pt_num_injective x₀ hN (along_injective ν j h)

theorem update_num_lt (t : Fin 4 → Fin n) {ν : Fin 4} {m : ℕ} (hm : m < n) (μ : Fin 4) :
    Function.update (num t) ν m μ < n := by
  by_cases h : μ = ν
  · rw [h, Function.update_self]
    exact hm
  · rw [Function.update_of_ne h]
    exact num_lt t μ

/-- Over the starts of the lines of length `L` within a cube, the links in one place of the lines
    are links of the cube, each once. -/
theorem sum_line_links_le (x₀ : Site4D N) (hN : ∀ μ, n ≤ N μ) (ν : Fin 4) {L j : ℕ} (hj : j < L)
    {δ : Link4D N → ℝ} (hδ : ∀ e, 0 ≤ δ e) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin 4 → Fin n ↦ num t ν + L < n),
      δ (along (pt x₀ (num t)) ν j, ν) ≤ ∑ e ∈ innerLinks x₀ n, δ e := by
  have hinj : Function.Injective fun t : Fin 4 → Fin n ↦
      ((along (pt x₀ (num t)) ν j, ν) : Link4D N) := fun s t h ↦
    along_pt_injective x₀ hN ν j (congrArg Prod.fst h)
  refine sum_inj_le hinj (fun t ht ↦ ?_) hδ
  have h1 := (Finset.mem_filter.mp ht).2
  change (along (pt x₀ (num t)) ν j, ν) ∈ innerLinks x₀ n
  rw [along_pt]
  refine mem_innerLinks x₀ (update_num_lt t (by omega)) ?_
  rw [Function.update_self]
  omega

/-- Over the starts of the lines of length `L` within a cube, their ends are sites of the cube,
    each once. -/
theorem sum_line_ends_le (x₀ : Site4D N) (hN : ∀ μ, n ≤ N μ) (ν : Fin 4) (L : ℕ)
    {φ : Site4D N → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin 4 → Fin n ↦ num t ν + L < n),
      φ (along (pt x₀ (num t)) ν L) ≤ ∑ t : Fin 4 → Fin n, φ (pt x₀ (num t)) := by
  have h1 : ∑ t : Fin 4 → Fin n, φ (pt x₀ (num t)) =
      ∑ x ∈ Finset.univ.image fun t : Fin 4 → Fin n ↦ pt x₀ (num t), φ x :=
    (Finset.sum_image (pt_num_injective x₀ hN).injOn).symm
  rw [h1]
  refine sum_inj_le (along_pt_injective x₀ hN ν L) (fun t ht ↦ ?_) hφ
  have h2 := (Finset.mem_filter.mp ht).2
  refine Finset.mem_image.mpr ⟨fun μ ↦ ⟨Function.update (num t) ν (num t ν + L) μ,
    update_num_lt t h2 μ⟩, Finset.mem_univ _, ?_⟩
  exact (along_pt x₀ (num t) ν L).symm

theorem sum_axis_le {g : (Fin 4 → ℕ) → ℝ} (hg : ∀ y, 0 ≤ g y) (w z : Fin 4 → Fin n) (κ : Fin 4) :
    ∑ j ∈ Finset.Ico (min (num w κ) (num z κ)) (max (num w κ) (num z κ)),
        g (Function.update (mix (κ : ℕ) (num z) (num w)) κ j) ≤
      ∑ j : Fin n, (fun y : Fin 4 → Fin n ↦ if num y κ + 1 < n then g (num y) else 0)
        (Function.update (mix (κ : ℕ) z w) κ j) := by
  have h4 := num_lt w κ
  have h5 := num_lt z κ
  have h6 : ∑ j : Fin n, (fun y : Fin 4 → Fin n ↦ if num y κ + 1 < n then g (num y) else 0)
        (Function.update (mix (κ : ℕ) z w) κ j) =
      ∑ j ∈ Finset.range n, if j + 1 < n then
        g (Function.update (mix (κ : ℕ) (num z) (num w)) κ j) else 0 := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if num (Function.update (mix (κ : ℕ) z w) κ j) κ + 1 < n then
      g (num (Function.update (mix (κ : ℕ) z w) κ j)) else 0) = _
    rw [num_update, num_mix, Function.update_self]
  rw [h6]
  calc ∑ j ∈ Finset.Ico (min (num w κ) (num z κ)) (max (num w κ) (num z κ)),
        g (Function.update (mix (κ : ℕ) (num z) (num w)) κ j)
      = ∑ j ∈ Finset.Ico (min (num w κ) (num z κ)) (max (num w κ) (num z κ)),
          if j + 1 < n then g (Function.update (mix (κ : ℕ) (num z) (num w)) κ j) else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have h3 := (Finset.mem_Ico.mp hj).2
        have h7 : j + 1 < n := by omega
        simp only [h7, ↓reduceIte]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_range.mpr (by
          have h3 := (Finset.mem_Ico.mp hj).2
          omega)) fun j _ _ ↦ by
          split_ifs
          · exact hg _
          · exact le_rfl

/-- **(3) `sum_walks_le`.** THE WALKS BETWEEN ALL PAIRS OF SITES of a cube with `n` sites a side use
    every link of the cube at most `n ^ 5` times. -/
theorem sum_walks_le (x₀ : Site4D N) (hN : ∀ μ, n ≤ N μ) {h : Link4D N → ℝ} (hh : ∀ e, 0 ≤ h e) :
    ∑ w : Fin 4 → Fin n, ∑ z : Fin 4 → Fin n, ∑ κ : Fin 4,
      ∑ j ∈ Finset.Ico (min (num w κ) (num z κ)) (max (num w κ) (num z κ)),
        h (pt x₀ (Function.update (mix (κ : ℕ) (num z) (num w)) κ j), κ) ≤
      (n : ℝ) ^ 5 * ∑ e ∈ innerLinks x₀ n, h e := by
  obtain ⟨g, hg⟩ : ∃ g : Fin 4 → (Fin 4 → Fin n) → ℝ, ∀ κ y, g κ y =
      if num y κ + 1 < n then h (pt x₀ (num y), κ) else 0 := ⟨_, fun _ _ ↦ rfl⟩
  calc _ ≤ ∑ w : Fin 4 → Fin n, ∑ z : Fin 4 → Fin n, ∑ κ : Fin 4, ∑ j : Fin n,
        g κ (Function.update (mix (κ : ℕ) z w) κ j) := by
        refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun z _ ↦
          Finset.sum_le_sum fun κ _ ↦ ?_
        simp only [hg]
        exact sum_axis_le (g := fun y ↦ h (pt x₀ y, κ)) (fun y ↦ hh _) w z κ
    _ = ∑ κ : Fin 4, ∑ w : Fin 4 → Fin n, ∑ z : Fin 4 → Fin n, ∑ j : Fin n,
          g κ (Function.update (mix (κ : ℕ) z w) κ j) :=
        (Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ κ : Fin 4, (n : ℝ) ^ 5 * ∑ y, g κ y :=
        Finset.sum_congr rfl fun κ _ ↦ sum_sweep κ (g κ)
    _ = (n : ℝ) ^ 5 * ∑ e ∈ innerLinks x₀ n, h e := by
        rw [sum_innerLinks x₀ hN, ← Finset.mul_sum]
        simp only [hg]

/-- **(3) `sum_pairs_sub_le`.** THE INEQUALITY OF POINCARÉ IN THE MEAN: over all pairs of sites of a
    cube the differences of a function add up to at most `n ^ 5` times the sum of its changes
    along the links of the cube. -/
theorem sum_pairs_sub_le {E : Type*} [SeminormedAddCommGroup E] {F : Site4D N → E}
    {h : Link4D N → ℝ} (hh : ∀ e, 0 ≤ h e) (hF : ∀ x κ, ‖F (shiftSite4D x κ) - F x‖ ≤ h (x, κ))
    (x₀ : Site4D N) (hN : ∀ μ, n ≤ N μ) :
    ∑ w : Fin 4 → Fin n, ∑ z : Fin 4 → Fin n, ‖F (pt x₀ (num w)) - F (pt x₀ (num z))‖ ≤
      (n : ℝ) ^ 5 * ∑ e ∈ innerLinks x₀ n, h e := by
  refine (sum_walks_le x₀ hN hh).trans' ?_
  refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
  rw [norm_sub_rev]
  exact norm_walk_sub_le hF x₀ (num w) (num z)

end Sums

/-! ## Section 4. The mean of the lines of a side against the frames at one site -/

section Mean

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n L : ℕ}

/-- **(4) `CubeWeight`.** The weights of the starts of the lines along the axis `ν`: they are
    nonnegative and add up to one, none is above `W / n ^ 4`, and every line of length `L` that
    starts where the weight is not zero lies in the cube with `n` sites a side at `x₀`. -/
structure CubeWeight (x₀ : Site4D N) (n L : ℕ) (ν : Fin 4) (W : ℝ) (w : Site4D N → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ w z
  le : ∀ z, w z ≤ W / (n : ℝ) ^ 4
  sum_one : ∑ z, w z = 1
  supp : ∀ z, w z ≠ 0 → ∃ t : Fin 4 → Fin n, z = pt x₀ (num t) ∧ num t ν + L < n

theorem cubeWeight_bound_nonneg {x₀ : Site4D N} {ν : Fin 4} {W : ℝ} {w : Site4D N → ℝ}
    (hw : CubeWeight x₀ n L ν W w) : 0 ≤ W / (n : ℝ) ^ 4 := (hw.nonneg x₀).trans (hw.le x₀)

theorem cubeWeight_size_nonneg {x₀ : Site4D N} {ν : Fin 4} {W : ℝ} {w : Site4D N → ℝ}
    (hw : CubeWeight x₀ n L ν W w) (hn : 0 < n) : 0 ≤ W := by
  have h6 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hn) 4
  have h7 := mul_nonneg (cubeWeight_bound_nonneg hw) h6.le
  rwa [div_mul_cancel₀ _ h6.ne'] at h7

/-- A mean with the weights of a cube by the plain sum over the starts within the cube. -/
theorem cubeWeight_sum_mul_le {x₀ : Site4D N} {ν : Fin 4} {W : ℝ} {w : Site4D N → ℝ}
    (hw : CubeWeight x₀ n L ν W w) (hN : ∀ μ, n ≤ N μ) {K : Site4D N → ℝ} (hK : ∀ z, 0 ≤ K z) :
    ∑ z, w z * K z ≤ W / (n : ℝ) ^ 4 *
      ∑ t ∈ Finset.univ.filter (fun t : Fin 4 → Fin n ↦ num t ν + L < n), K (pt x₀ (num t)) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (Site4D N), S =
      (Finset.univ.filter fun t : Fin 4 → Fin n ↦ num t ν + L < n).image
        fun t ↦ pt x₀ (num t) := ⟨_, rfl⟩
  have h1 : ∑ z ∈ S, w z * K z = ∑ z, w z * K z := by
    refine Finset.sum_subset (Finset.subset_univ S) fun z _ hz ↦ ?_
    have h2 : w z = 0 := by
      by_contra h3
      obtain ⟨t, ht, htL⟩ := hw.supp z h3
      rw [hS] at hz
      exact hz (Finset.mem_image.mpr
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, htL⟩, ht.symm⟩)
    rw [h2, zero_mul]
  have h2 : ∑ z ∈ S, K z =
      ∑ t ∈ Finset.univ.filter (fun t : Fin 4 → Fin n ↦ num t ν + L < n), K (pt x₀ (num t)) := by
    rw [hS]
    exact Finset.sum_image (pt_num_injective x₀ hN).injOn
  rw [← h1, ← h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (hw.le z) (hK z)

variable {G : Type*} [Group G] {M : Type*} [NormedRing M] [NormedSpace ℝ M] {ρ : G →* M}

/-- **(4) `lineMean`.** The mean of the straight lines of `L` links along the axis `ν`, read in the
    frames `r` at their starts and `r'` at their ends. -/
def lineMean (ρ : G →* M) (w : Site4D N → ℝ) (U : Link4D N → G) (r r' : Site4D N → G) (ν : Fin 4)
    (L : ℕ) : M :=
  ∑ z, w z • ρ ((r z)⁻¹ * axisHol U z ν L * r' (along z ν L))

theorem norm_lineMean_sub_le {w : Site4D N → ℝ} (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1)
    (U : Link4D N → G) (r r' : Site4D N → G) (ν : Fin 4) (L : ℕ) (b : M) :
    ‖lineMean ρ w U r r' ν L - b‖ ≤
      ∑ z, w z * ‖ρ ((r z)⁻¹ * axisHol U z ν L * r' (along z ν L)) - b‖ := by
  have h1 : lineMean ρ w U r r' ν L - b =
      ∑ z, w z • (ρ ((r z)⁻¹ * axisHol U z ν L * r' (along z ν L)) - b) := by
    unfold lineMean
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, hw1, one_smul]
  rw [h1]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ ↦ ?_))
  rw [norm_smul, Real.norm_of_nonneg (hw0 z)]

/-- **(4) `sum_norm_lineMean_sub_le`.** THE MEAN OF A SIDE AGAINST THE FRAMES AT ONE SITE. Over all
    sites of the cube the distances of the mean of the lines from the change between the frames of
    the two ends add up to at most `W n` times the sums of the two readings of the links. -/
theorem sum_norm_lineMean_sub_le (hρ : ∀ g, TwoSided (ρ g)) (hN : ∀ μ, n ≤ N μ) {x₀ : Site4D N}
    {ν : Fin 4} {W : ℝ} {w : Site4D N → ℝ} (hw : CubeWeight x₀ n L ν W w) (hL : L ≤ n)
    (U : Link4D N → G) (r r' : Site4D N → G) :
    ∑ s : Fin 4 → Fin n, ‖lineMean ρ w U r r' ν L - ρ (between r r' (pt x₀ (num s)))‖ ≤
      W / (n : ℝ) ^ 4 * ((n : ℝ) ^ 5 *
        (2 * frameSum ρ U x₀ n r + frameSum ρ U x₀ n r')) := by
  obtain ⟨T, hT⟩ : ∃ T : Site4D N → ℝ, ∀ z, T z =
      offOne ρ ((r z)⁻¹ * axisHol U z ν L * r (along z ν L)) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Site4D N → ℝ, ∀ x, Φ x =
      ∑ s : Fin 4 → Fin n, ‖ρ (between r r' x) - ρ (between r r' (pt x₀ (num s)))‖ :=
    ⟨_, fun _ ↦ rfl⟩
  have hT0 : ∀ z, 0 ≤ T z := fun z ↦ by
    rw [hT]
    exact offOne_nonneg ρ _
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x ↦ by
    rw [hΦ]
    exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hc : ∑ _s : Fin 4 → Fin n, (1 : ℝ) = (n : ℝ) ^ 4 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, mul_one]
  have h1 : ∑ s : Fin 4 → Fin n, ‖lineMean ρ w U r r' ν L - ρ (between r r' (pt x₀ (num s)))‖ ≤
      ∑ z, w z * ((n : ℝ) ^ 4 * T z + Φ (along z ν L)) := by
    calc _ ≤ ∑ s : Fin 4 → Fin n, ∑ z, w z * (T z * 1 +
          ‖ρ (between r r' (along z ν L)) - ρ (between r r' (pt x₀ (num s)))‖) := by
          refine Finset.sum_le_sum fun s _ ↦
            (norm_lineMean_sub_le hw.nonneg hw.sum_one U r r' ν L _).trans
              (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (hw.nonneg z))
          rw [hT, mul_one]
          exact norm_line_sub_le hρ U r r' z ν L _
      _ = ∑ z, ∑ s : Fin 4 → Fin n, w z * (T z * 1 +
          ‖ρ (between r r' (along z ν L)) - ρ (between r r' (pt x₀ (num s)))‖) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hc, hΦ,
            mul_comm (T z)]
  have h2 := cubeWeight_sum_mul_le hw hN (K := fun z ↦ (n : ℝ) ^ 4 * T z + Φ (along z ν L)) fun z ↦
    add_nonneg (mul_nonneg (by positivity) (hT0 z)) (hΦ0 _)
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left ?_ (cubeWeight_bound_nonneg hw)))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 : ∑ t ∈ Finset.univ.filter (fun t : Fin 4 → Fin n ↦ num t ν + L < n),
      T (pt x₀ (num t)) ≤ n * frameSum ρ U x₀ n r := by
    calc _ ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin 4 → Fin n ↦ num t ν + L < n),
          ∑ j ∈ Finset.range L, offOne ρ (framedLink U r (along (pt x₀ (num t)) ν j, ν)) :=
          Finset.sum_le_sum fun t _ ↦ by
            rw [hT]
            exact offOne_line_le hρ U r _ ν L
      _ = ∑ j ∈ Finset.range L, ∑ t ∈ Finset.univ.filter
            (fun t : Fin 4 → Fin n ↦ num t ν + L < n),
              offOne ρ (framedLink U r (along (pt x₀ (num t)) ν j, ν)) := Finset.sum_comm
      _ ≤ ∑ _j ∈ Finset.range L, frameSum ρ U x₀ n r :=
          Finset.sum_le_sum fun j hj ↦ sum_line_links_le x₀ hN ν (Finset.mem_range.mp hj)
            (δ := fun e ↦ offOne ρ (framedLink U r e)) fun _ ↦ offOne_nonneg ρ _
      _ = L * frameSum ρ U x₀ n r := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ n * frameSum ρ U x₀ n r :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) (frameSum_nonneg ρ U x₀ n r)
  have h4 : ∑ t ∈ Finset.univ.filter (fun t : Fin 4 → Fin n ↦ num t ν + L < n),
      Φ (along (pt x₀ (num t)) ν L) ≤
        (n : ℝ) ^ 5 * (frameSum ρ U x₀ n r + frameSum ρ U x₀ n r') := by
    refine (sum_line_ends_le x₀ hN ν L hΦ0).trans ?_
    simp only [hΦ]
    refine (sum_pairs_sub_le (F := fun x ↦ ρ (between r r' x))
      (h := fun e ↦ offOne ρ (framedLink U r e) + offOne ρ (framedLink U r' e))
      (fun e ↦ add_nonneg (offOne_nonneg ρ _) (offOne_nonneg ρ _))
      (norm_between_sub_le hρ U r r') x₀ hN).trans (le_of_eq ?_)
    unfold frameSum
    rw [Finset.sum_add_distrib]
  have h5 : (n : ℝ) ^ 4 * ∑ t ∈ Finset.univ.filter (fun t : Fin 4 → Fin n ↦ num t ν + L < n),
      T (pt x₀ (num t)) ≤ (n : ℝ) ^ 4 * (n * frameSum ρ U x₀ n r) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  calc _ ≤ (n : ℝ) ^ 4 * (n * frameSum ρ U x₀ n r) +
        (n : ℝ) ^ 5 * (frameSum ρ U x₀ n r + frameSum ρ U x₀ n r') := add_le_add h5 h4
    _ = _ := by ring

/-- **(4) `exists_common_site`.** ONE SITE SERVES FOUR SIDES. The four sides `a` join the corners
    `src a` and `tgt a`; there is a site of the cube at which the changes between the frames are
    near the means of the lines of all four sides, within `(2 W / n)` times the roots of the frame
    energies of the ends. -/
theorem exists_common_site (hρ : ∀ g, TwoSided (ρ g)) (hn : 0 < n) (hN : ∀ μ, n ≤ N μ)
    {x₀ : Site4D N} {W : ℝ} {dir : Fin 4 → Fin 4} {w : Fin 4 → Site4D N → ℝ}
    (hw : ∀ a, CubeWeight x₀ n L (dir a) W (w a)) (hL : L ≤ n) (U : Link4D N → G)
    (r : Fin 4 → Site4D N → G) (src tgt : Fin 4 → Fin 4) :
    ∃ x : Site4D N, ∑ a : Fin 4,
      ‖lineMean ρ (w a) U (r (src a)) (r (tgt a)) (dir a) L -
        ρ (between (r (src a)) (r (tgt a)) x)‖ ≤
      2 * W / n * ∑ a : Fin 4,
        (2 * √(∑ e ∈ innerLinks x₀ n, offOne ρ (framedLink U (r (src a)) e) ^ 2) +
          √(∑ e ∈ innerLinks x₀ n, offOne ρ (framedLink U (r (tgt a)) e) ^ 2)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 4 → ℝ, ∀ c, Q c =
      √(∑ e ∈ innerLinks x₀ n, offOne ρ (framedLink U (r c) e) ^ 2) := ⟨_, fun _ ↦ rfl⟩
  simp only [← hQ]
  have hn1 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hW : 0 ≤ W / (n : ℝ) ^ 4 := cubeWeight_bound_nonneg (hw 0)
  have e1 : W / (n : ℝ) ^ 4 * (n : ℝ) ^ 5 = W * n := by
    have h : (n : ℝ) ^ 5 = (n : ℝ) ^ 4 * n := by ring
    rw [h, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 4 hn1)]
  have e2 : 2 * W / n * (n : ℝ) ^ 4 = 2 * W * (n : ℝ) ^ 3 := by
    have h : (n : ℝ) ^ 4 = n * (n : ℝ) ^ 3 := by ring
    rw [h, ← mul_assoc, div_mul_cancel₀ _ hn1]
  have hS : ∀ c, frameSum ρ U x₀ n (r c) ≤ 2 * (n : ℝ) ^ 2 * Q c := fun c ↦ by
    rw [hQ]
    exact sum_innerLinks_le_sqrt x₀ n fun e ↦ offOne ρ (framedLink U (r c) e)
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * W / n * ∑ a : Fin 4, (2 * Q (src a) + Q (tgt a)) := ⟨_, rfl⟩
  have h1 : ∑ s : Fin 4 → Fin n, ∑ a : Fin 4,
      ‖lineMean ρ (w a) U (r (src a)) (r (tgt a)) (dir a) L -
        ρ (between (r (src a)) (r (tgt a)) (pt x₀ (num s)))‖ ≤ ∑ _s : Fin 4 → Fin n, B := by
    calc _ = ∑ a : Fin 4, ∑ s : Fin 4 → Fin n,
          ‖lineMean ρ (w a) U (r (src a)) (r (tgt a)) (dir a) L -
            ρ (between (r (src a)) (r (tgt a)) (pt x₀ (num s)))‖ := Finset.sum_comm
      _ ≤ ∑ a : Fin 4, W / (n : ℝ) ^ 4 * ((n : ℝ) ^ 5 *
          (2 * (2 * (n : ℝ) ^ 2 * Q (src a)) + 2 * (n : ℝ) ^ 2 * Q (tgt a))) :=
          Finset.sum_le_sum fun a _ ↦
            (sum_norm_lineMean_sub_le hρ hN (hw a) hL U (r (src a)) (r (tgt a))).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_left (hS (src a)) zero_le_two) (hS (tgt a)))
                (by positivity)) hW)
      _ = (n : ℝ) ^ 4 * B := by
          rw [hB, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          linear_combination
            (2 * (2 * (n : ℝ) ^ 2 * Q (src a)) + 2 * (n : ℝ) ^ 2 * Q (tgt a)) * e1 -
              (2 * Q (src a) + Q (tgt a)) * e2
      _ = ∑ _s : Fin 4 → Fin n, B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hne : (Finset.univ : Finset (Fin 4 → Fin n)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_sum_le hne h1
  rw [hB] at hs
  exact ⟨pt x₀ (num s), hs⟩

end Mean

/-! ## Section 5. SU(2): the loop of a coarse plaquette -/

section Loop

/-- **(5) `noise`.** What a unit quaternion `q` loses against the mean `m`: the norm of `m` less the
    real part of `m` times the conjugate of `q`. -/
def noise (m q : ℍ) : ℝ := ‖m‖ - inner ℝ m q

theorem noise_nonneg {m q : ℍ} (hq : ‖q‖ = 1) : 0 ≤ noise m q := by
  have h := real_inner_le_norm m q
  rw [hq, mul_one] at h
  exact sub_nonneg.mpr h

/-- A unit quaternion is near every unit quaternion that is near the mean, up to the root of its
    noise. -/
theorem norm_sub_le_noise {q m u : ℍ} (hq : ‖q‖ = 1) (hu : ‖u‖ = 1) :
    ‖q - u‖ ≤ 2 * ‖m - u‖ + √(2 * noise m q) := by
  have h0 := noise_nonneg (m := m) hq
  have h1 : ‖m - q‖ ^ 2 = (‖m‖ - 1) ^ 2 + 2 * noise m q := by
    rw [norm_sub_sq_real, hq]
    unfold noise
    ring
  have h2 : |‖m‖ - 1| ≤ ‖m - u‖ := by
    have h := abs_norm_sub_norm_le m u
    rwa [hu] at h
  have h3 : ‖m - q‖ ≤ ‖m - u‖ + √(2 * noise m q) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h4 : √(2 * noise m q) ^ 2 = 2 * noise m q := Real.sq_sqrt (mul_nonneg zero_le_two h0)
    have h5 : (‖m‖ - 1) ^ 2 ≤ ‖m - u‖ ^ 2 := by
      rw [← sq_abs (‖m‖ - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h6 : 0 ≤ ‖m - u‖ * √(2 * noise m q) := by positivity
    rw [h1, add_sq, h4]
    linarith
  have h4 := norm_sub_le_norm_sub_add_norm_sub q m u
  rw [norm_sub_rev q m] at h4
  linarith

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n L : ℕ}

/-- **(5) `su2_loop_le`.** HEALING IN ONE STEP. Let the four corners `c` of a coarse plaquette carry
    frames `r c` on a cube with `n` sites a side, and its four sides (`0 → 1`, `1 → 2`, `3 → 2`,
    `0 → 3`, along `i, k, i, k`) means of lines of the fine field with weights of the cube, none
    above `W / n ^ 4`. For EVERY fine field, EVERY frames and all elements `v a` of the sides, the
    distance of the loop of `v` from the unit is at most the roots of the noises of the four sides
    and `(16 W / n)` times the roots of the four frame energies in the cube. -/
theorem su2_loop_le (hn : 0 < n) (hN : ∀ μ, n ≤ N μ) (hL : L ≤ n) (U : Link4D N → SU2Group)
    {x₀ : Site4D N} {W : ℝ} (r : Fin 4 → Site4D N → SU2Group) (i k : Fin 4)
    {w : Fin 4 → Site4D N → ℝ} (hw : ∀ a, CubeWeight x₀ n L (![i, k, i, k] a) W (w a))
    (v : Fin 4 → SU2Group) :
    offOne quatHom (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹) ≤
      ∑ a : Fin 4, √(2 * noise (lineMean quatHom (w a) U (r (![0, 1, 3, 0] a))
        (r (![1, 2, 2, 3] a)) (![i, k, i, k] a) L) (quat (v a))) +
      16 * W / n * ∑ c : Fin 4,
        √(∑ e ∈ innerLinks x₀ n, (2 - charPlaq SU2Group su2FundRep (framedLink U (r c) e))) := by
  obtain ⟨x, hx⟩ := exists_common_site twoSided_quatHom hn hN hw hL U r ![0, 1, 3, 0] ![1, 2, 2, 3]
  simp only [sq_offOne_quatHom] at hx
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 4 → ℝ, ∀ c, Q c =
      √(∑ e ∈ innerLinks x₀ n, (2 - charPlaq SU2Group su2FundRep (framedLink U (r c) e))) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Fin 4 → ℍ, ∀ a, m a = lineMean quatHom (w a) U (r (![0, 1, 3, 0] a))
      (r (![1, 2, 2, 3] a)) (![i, k, i, k] a) L := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → SU2Group, ∀ a, b a =
      between (r (![0, 1, 3, 0] a)) (r (![1, 2, 2, 3] a)) x := ⟨_, fun _ ↦ rfl⟩
  simp only [← hQ, ← hm, ← hb] at hx
  simp only [← hQ, ← hm]
  have h1 : b 0 * b 1 * (b 2)⁻¹ * (b 3)⁻¹ = 1 := by
    rw [hb, hb, hb, hb]
    change (r 0 x)⁻¹ * r 1 x * ((r 1 x)⁻¹ * r 2 x) * ((r 3 x)⁻¹ * r 2 x)⁻¹ *
      ((r 0 x)⁻¹ * r 3 x)⁻¹ = 1
    group
  have h2 := offOne_loop_four_le twoSided_quatHom v b h1
  have h3 : ∀ a, ‖quatHom (v a) - quatHom (b a)‖ ≤
      2 * ‖m a - quatHom (b a)‖ + √(2 * noise (m a) (quat (v a))) := fun a ↦
    norm_sub_le_noise (norm_quat (v a)) (norm_quat (b a))
  have h4 : ∑ a : Fin 4, (2 * Q (![0, 1, 3, 0] a) + Q (![1, 2, 2, 3] a)) ≤ 4 * ∑ c, Q c := by
    have h5 : ∀ c, 0 ≤ Q c := fun c ↦ by
      rw [hQ]
      exact Real.sqrt_nonneg _
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change 2 * Q 0 + Q 1 + (2 * Q 1 + Q 2) + (2 * Q 3 + Q 2) + (2 * Q 0 + Q 3) ≤
      4 * (Q 0 + Q 1 + Q 2 + Q 3)
    linarith [h5 0, h5 1, h5 2, h5 3]
  have hW : 0 ≤ W := cubeWeight_size_nonneg (hw 0) hn
  have h5 : 2 * W / n * ∑ a : Fin 4, (2 * Q (![0, 1, 3, 0] a) + Q (![1, 2, 2, 3] a)) ≤
      2 * W / n * (4 * ∑ c, Q c) := mul_le_mul_of_nonneg_left h4 (by positivity)
  calc _ ≤ ∑ a : Fin 4, ‖quatHom (v a) - quatHom (b a)‖ := h2
    _ ≤ ∑ a : Fin 4, (2 * ‖m a - quatHom (b a)‖ + √(2 * noise (m a) (quat (v a)))) :=
        Finset.sum_le_sum fun a _ ↦ h3 a
    _ = ∑ a : Fin 4, √(2 * noise (m a) (quat (v a))) +
          2 * ∑ a : Fin 4, ‖m a - quatHom (b a)‖ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_comm]
    _ ≤ ∑ a : Fin 4, √(2 * noise (m a) (quat (v a))) + 2 * (2 * W / n * (4 * ∑ c, Q c)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hx.trans h5) zero_le_two)
    _ = _ := by ring

end Loop

/-! ## Section 6. The coarse plaquette of the step with random frames -/

section Step

/-- The trace of a product with an inverse is twice the inner product of the quaternions. -/
theorem charPlaq_mul_inv (g v : SU2Group) :
    charPlaq SU2Group su2FundRep (g * v⁻¹) = 2 * inner ℝ (quat g) (quat v) := by
  have h1 : ‖quat (g * v⁻¹) - 1‖ = ‖quat g - quat v‖ := by
    have h2 : quat (g * v⁻¹) - 1 = (quat g - quat v) * quat v⁻¹ := by
      rw [sub_mul, ← quat_mul, ← quat_mul, mul_inv_cancel, quat_one]
    rw [h2, norm_mul, norm_quat, mul_one]
  rw [charPlaq_eq_two_sub, h1, norm_sub_sq_real, norm_quat, norm_quat]
  ring

theorem charPlaq_one_eq : charPlaq SU2Group su2FundRep 1 = 2 := by
  rw [charPlaq_eq_two_sub, quat_one, sub_self, norm_zero]
  norm_num

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]

/-- **(6) `stepMean`.** The mean of the framed lines of the coarse link `ℓ`, a quaternion of norm at
    most one. -/
def stepMean (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc) : ℍ :=
  ∑ z, w ℓ z • quat (framedLine L U r ℓ z)

/-- **(6) `linePull_eq`.** The pull of the step on an element `v` of a coarse link is twice the norm
    of the mean less twice the noise of `v`. So the law of the link given the fine field and the
    frames has the density `exp (- 2 a noise)` up to its normalisation. -/
theorem linePull_eq (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc) (v : SU2Group) :
    linePull (charPlaq SU2Group su2FundRep) L w U r ℓ v =
      2 * ‖stepMean L w U r ℓ‖ - 2 * noise (stepMean L w U r ℓ) (quat v) := by
  have h : linePull (charPlaq SU2Group su2FundRep) L w U r ℓ v =
      2 * inner ℝ (stepMean L w U r ℓ) (quat v) := by
    unfold linePull stepMean
    simp only [charPlaq_mul_inv]
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [real_inner_smul_left]
    ring
  rw [h]
  unfold noise
  ring

/-- **(6) `cornerEnergy`.** The energy of the frames of one coarse site. -/
def cornerEnergy (B : Site4D Nc → Finset (Link4D Nf)) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) : ℝ :=
  ∑ e ∈ B y, (charPlaq SU2Group su2FundRep 1 -
    charPlaq SU2Group su2FundRep ((r (y, e.1))⁻¹ * U e * r (y, shiftSite4D e.1 e.2)))

omit [∀ μ, NeZero (Nf μ)] in
/-- The energy of the frames of the step is the sum of the energies of the coarse sites. -/
theorem frameEnergy_eq [∀ μ, NeZero (Nc μ)] (B : Site4D Nc → Finset (Link4D Nf))
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) :
    frameEnergy (charPlaq SU2Group su2FundRep) B U r = ∑ y, cornerEnergy B U r y := rfl

omit [∀ μ, NeZero (Nf μ)] in
theorem sum_innerLinks_le_cornerEnergy {x₀ : Site4D Nf} {n : ℕ}
    {B : Site4D Nc → Finset (Link4D Nf)} {y : Site4D Nc} (hB : innerLinks x₀ n ⊆ B y)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) :
    ∑ e ∈ innerLinks x₀ n,
      (2 - charPlaq SU2Group su2FundRep (framedLink U (fun z ↦ r (y, z)) e)) ≤
      cornerEnergy B U r y := by
  unfold cornerEnergy
  rw [charPlaq_one_eq]
  refine Finset.sum_le_sum_of_subset_of_nonneg hB fun e _ _ ↦ ?_
  rw [← sq_offOne_quatHom]
  exact sq_nonneg _

/-- **(6) `su2_coarse_plaquette_le`.** A COARSE PLAQUETTE OF THE STEP IS PAID BY THE NOISES OF ITS
    SIDES AND THE FRAMES OF ITS CORNERS. For the coarse plaquette at `y` in the plane of the axes
    `i < k`, a cube with `n` sites a side whose links lie in the sets `B` of the four corners, and
    weights of the four sides that are weights of the cube, none above `W / n ^ 4`: for EVERY fine
    field `U`, ALL frames `r` and EVERY coarse field `V` the distance of the quaternion of the
    plaquette of `V` from one is at most the four roots `√(2 noise)` and `(16 W / n)` times the
    four roots of the frame energies of the corners. -/
theorem su2_coarse_plaquette_le {n L : ℕ} (hn : 0 < n) (hN : ∀ μ, n ≤ Nf μ) (hL : L ≤ n)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) {w : Link4D Nc → Site4D Nf → ℝ} {W : ℝ} {x₀ : Site4D Nf}
    (y : Site4D Nc) {i k : Fin 4} (hik : i < k) (h0 : CubeWeight x₀ n L i W (w (y, i)))
    (h1 : CubeWeight x₀ n L k W (w (shiftSite4D y i, k)))
    (h2 : CubeWeight x₀ n L i W (w (shiftSite4D y k, i))) (h3 : CubeWeight x₀ n L k W (w (y, k)))
    {B : Site4D Nc → Finset (Link4D Nf)} (b0 : innerLinks x₀ n ⊆ B y)
    (b1 : innerLinks x₀ n ⊆ B (shiftSite4D y i))
    (b2 : innerLinks x₀ n ⊆ B (shiftSite4D (shiftSite4D y i) k))
    (b3 : innerLinks x₀ n ⊆ B (shiftSite4D y k)) :
    ‖quat (plaquetteHolonomy4D V (y, ⟨(i, k), hik⟩)) - 1‖ ≤
      (√(2 * noise (stepMean L w U r (y, i)) (quat (V (y, i)))) +
        √(2 * noise (stepMean L w U r (shiftSite4D y i, k)) (quat (V (shiftSite4D y i, k)))) +
        √(2 * noise (stepMean L w U r (shiftSite4D y k, i)) (quat (V (shiftSite4D y k, i)))) +
        √(2 * noise (stepMean L w U r (y, k)) (quat (V (y, k))))) +
      16 * W / n * (√(cornerEnergy B U r y) + √(cornerEnergy B U r (shiftSite4D y i)) +
        √(cornerEnergy B U r (shiftSite4D (shiftSite4D y i) k)) +
        √(cornerEnergy B U r (shiftSite4D y k))) := by
  have hw : ∀ a : Fin 4, CubeWeight x₀ n L (![i, k, i, k] a) W
      (![w (y, i), w (shiftSite4D y i, k), w (shiftSite4D y k, i), w (y, k)] a) := by
    intro a
    fin_cases a
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hW : 0 ≤ W := cubeWeight_size_nonneg h0 hn
  have e0 : ‖quat (plaquetteHolonomy4D V (y, ⟨(i, k), hik⟩)) - 1‖ =
      offOne quatHom (V (y, i) * V (shiftSite4D y i, k) * (V (shiftSite4D y k, i))⁻¹ *
        (V (y, k))⁻¹) := rfl
  rw [e0]
  have h := su2_loop_le hn hN hL U
    (fun c z ↦ r (![y, shiftSite4D y i, shiftSite4D (shiftSite4D y i) k, shiftSite4D y k] c, z))
    i k hw ![V (y, i), V (shiftSite4D y i, k), V (shiftSite4D y k, i), V (y, k)]
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at h
  have e : shiftSite4D (shiftSite4D y k) i = shiftSite4D (shiftSite4D y i) k :=
    shiftSite4D_comm y hik.ne'
  have s2 : √(2 * noise (lineMean quatHom (w (shiftSite4D y k, i)) U
      (fun z ↦ r (shiftSite4D y k, z)) (fun z ↦ r (shiftSite4D (shiftSite4D y i) k, z)) i L)
        (quat (V (shiftSite4D y k, i)))) =
      √(2 * noise (stepMean L w U r (shiftSite4D y k, i)) (quat (V (shiftSite4D y k, i)))) := by
    rw [← e]
    rfl
  refine h.trans (add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl s2) rfl
  · exact add_le_add (add_le_add (add_le_add
      (Real.sqrt_le_sqrt (sum_innerLinks_le_cornerEnergy b0 U r))
      (Real.sqrt_le_sqrt (sum_innerLinks_le_cornerEnergy b1 U r)))
      (Real.sqrt_le_sqrt (sum_innerLinks_le_cornerEnergy b2 U r)))
      (Real.sqrt_le_sqrt (sum_innerLinks_le_cornerEnergy b3 U r))

end Step

/-! ## Section 7. The blocks of side `L` and the cubes of side `3 L` -/

section Blocks

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- **(7) `blockBase`.** The first fine site of the block of a coarse site. -/
def blockBase (L : ℕ) (y : Site4D Nc) : Site4D Nf := fun μ ↦ ((L * (y μ).val : ℕ) : ZMod (Nf μ))

omit [∀ μ, NeZero (Nf μ)] in
theorem coarseOf_pt (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y : Site4D Nc) (a : Fin 4 → ℕ)
    (μ : Fin 4) : (coarseOf L (pt (blockBase L y : Site4D Nf) a) : Site4D Nc) μ =
      y μ + ((a μ / L : ℕ) : ZMod (Nc μ)) := by
  have h1 : (pt (blockBase L y : Site4D Nf) a) μ =
      ((L * (y μ).val + a μ : ℕ) : ZMod (Nf μ)) := by
    change ((L * (y μ).val : ℕ) : ZMod (Nf μ)) + (a μ : ZMod (Nf μ)) = _
    rw [Nat.cast_add]
  have h2 : ((pt (blockBase L y : Site4D Nf) a) μ).val / L =
      ((y μ).val + a μ / L) % Nc μ := by
    rw [h1, ZMod.val_natCast, hNf μ, Nat.mod_mul_right_div_self, Nat.mul_add_div hL]
  change ((((pt (blockBase L y : Site4D Nf) a) μ).val / L : ℕ) : ZMod (Nc μ)) = _
  rw [h2, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]

/-- A fine site by the block it lies in and its place in the block. -/
theorem eq_pt_of_coarseOf (hNf : ∀ μ, Nf μ = L * Nc μ) (y : Site4D Nc) (ε : Fin 4 → ℕ)
    {z : Site4D Nf} (h : ∀ μ, (coarseOf L z : Site4D Nc) μ = y μ + ((ε μ : ℕ) : ZMod (Nc μ))) :
    z = pt (blockBase L y) fun μ ↦ L * ε μ + (z μ).val % L := by
  funext μ
  have h1 : (((z μ).val / L : ℕ) : ZMod (Nc μ)) = (((y μ).val + ε μ : ℕ) : ZMod (Nc μ)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    exact h μ
  have h0 : ∀ q : ℕ, ((q : ℕ) : ZMod (Nc μ)) = (((y μ).val + ε μ : ℕ) : ZMod (Nc μ)) →
      L * q ≡ L * ((y μ).val + ε μ) [MOD Nf μ] := fun q hq ↦ by
    rw [hNf μ]
    exact Nat.ModEq.mul_left' L ((ZMod.natCast_eq_natCast_iff _ _ _).mp hq)
  have h2 : L * ((z μ).val / L) ≡ L * ((y μ).val + ε μ) [MOD Nf μ] := h0 _ h1
  have h3 : ((L * ((z μ).val / L) : ℕ) : ZMod (Nf μ)) =
      ((L * ((y μ).val + ε μ) : ℕ) : ZMod (Nf μ)) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2
  calc z μ = (((z μ).val : ℕ) : ZMod (Nf μ)) := (ZMod.natCast_zmod_val (z μ)).symm
    _ = ((L * ((z μ).val / L) + (z μ).val % L : ℕ) : ZMod (Nf μ)) := by rw [Nat.div_add_mod]
    _ = ((L * ((y μ).val + ε μ) : ℕ) : ZMod (Nf μ)) + (((z μ).val % L : ℕ) : ZMod (Nf μ)) := by
        rw [Nat.cast_add, h3]
    _ = ((L * (y μ).val : ℕ) : ZMod (Nf μ)) +
          ((L * ε μ + (z μ).val % L : ℕ) : ZMod (Nf μ)) := by
        rw [Nat.mul_add, Nat.cast_add, Nat.cast_add, add_assoc]

/-- The weights of a block add up to one. -/
theorem sum_blockWeight_eq_one (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (ℓ : Link4D Nc) :
    ∑ z : Site4D Nf, blockWeight L ℓ z = 1 := by
  have hN : ∀ μ, L ≤ Nf μ := fun μ ↦ by
    rw [hNf μ]
    exact Nat.le_mul_of_pos_right L (Nat.pos_of_ne_zero (NeZero.ne (Nc μ)))
  have h1 : (Finset.univ.filter fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc) = ℓ.1) =
      Finset.univ.image fun t : Fin 4 → Fin L ↦ pt (blockBase L ℓ.1) (num t) := by
    ext z
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, hz⟩
      refine ⟨fun μ ↦ ⟨(z μ).val % L, Nat.mod_lt _ hL⟩, Finset.mem_univ _, ?_⟩
      have h : z = pt (blockBase L ℓ.1) (fun μ ↦ L * 0 + (z μ).val % L) :=
        eq_pt_of_coarseOf hNf ℓ.1 (fun _ ↦ 0) fun μ ↦ by
          simp only [hz, Nat.cast_zero, add_zero]
      have e : (fun μ ↦ L * 0 + (z μ).val % L) = fun μ ↦ (z μ).val % L :=
        funext fun μ ↦ by rw [Nat.mul_zero, Nat.zero_add]
      rw [e] at h
      exact h.symm
    · rintro ⟨t, _, rfl⟩
      refine ⟨Finset.mem_univ _, funext fun μ ↦ ?_⟩
      rw [coarseOf_pt hL hNf, Nat.div_eq_of_lt (num_lt t μ), Nat.cast_zero, add_zero]
  have hL0 : ((L : ℝ) ^ 4) ≠ 0 := pow_ne_zero 4 (Nat.cast_pos.mpr hL).ne'
  unfold blockWeight
  rw [← Finset.sum_filter, h1, Finset.sum_const,
    Finset.card_image_of_injective _ (pt_num_injective _ hN), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_inv_cancel₀ hL0]

/-- **(7) `cubeWeight_block`.** THE WEIGHTS OF THE BLOCKS ARE WEIGHTS OF THE CUBE of side `2 L` at
    `y`, for every coarse link that starts at a corner `y + ε` of the coarse unit cube with no step
    along its own axis. -/
theorem cubeWeight_block (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y : Site4D Nc)
    (ℓ : Link4D Nc) {ε : Fin 4 → ℕ} (hε : ∀ μ, ε μ ≤ 1) (hν : ε ℓ.2 = 0)
    (h : ∀ μ, ℓ.1 μ = y μ + ((ε μ : ℕ) : ZMod (Nc μ))) :
    CubeWeight (blockBase L y : Site4D Nf) (2 * L) L ℓ.2 16 (blockWeight L ℓ) where
  nonneg := blockWeight_nonneg L ℓ
  le z := by
    have e : (16 : ℝ) / ((2 * L : ℕ) : ℝ) ^ 4 = ((L : ℝ) ^ 4)⁻¹ := by
      have e1 : ((2 * L : ℕ) : ℝ) ^ 4 = 16 * (L : ℝ) ^ 4 := by
        push_cast
        ring
      rw [e1, ← div_div, div_self (by norm_num : (16 : ℝ) ≠ 0), one_div]
    rw [e]
    unfold blockWeight
    split_ifs
    · exact le_rfl
    · positivity
  sum_one := sum_blockWeight_eq_one hL hNf ℓ
  supp z hz := by
    have h1 : (coarseOf L z : Site4D Nc) = ℓ.1 := by
      by_contra h2
      apply hz
      unfold blockWeight
      simp only [h2, ↓reduceIte]
    have h2 : ∀ μ, (coarseOf L z : Site4D Nc) μ = y μ + ((ε μ : ℕ) : ZMod (Nc μ)) := fun μ ↦ by
      rw [h1]
      exact h μ
    have h3 : ∀ μ, L * ε μ + (z μ).val % L < 2 * L := fun μ ↦ by
      have h4 := Nat.mod_lt (z μ).val hL
      have h5 := Nat.mul_le_mul_left L (hε μ)
      omega
    refine ⟨fun μ ↦ ⟨L * ε μ + (z μ).val % L, h3 μ⟩, eq_pt_of_coarseOf hNf y ε h2, ?_⟩
    change L * ε ℓ.2 + (z ℓ.2).val % L + L < 2 * L
    have h4 := Nat.mod_lt (z ℓ.2).val hL
    rw [hν, Nat.mul_zero]
    omega

/-- **(7) `innerLinks_subset_cubeLinks`.** The cube of side `2 L` at `y` lies in the cube of side
    `3 L` about every corner `y + ε` of the coarse unit cube. -/
theorem innerLinks_subset_cubeLinks (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y c : Site4D Nc)
    {ε : Fin 4 → ℕ} (hε : ∀ μ, ε μ ≤ 1) (h : ∀ μ, c μ = y μ + ((ε μ : ℕ) : ZMod (Nc μ))) :
    innerLinks (blockBase L y : Site4D Nf) (2 * L) ⊆ cubeLinks L c := by
  classical
  have hnear : ∀ a : Fin 4 → ℕ, (∀ μ, a μ < 2 * L) →
      NearBlock L c (pt (blockBase L y : Site4D Nf) a) := by
    intro a ha
    have h1 : ∀ μ, a μ / L ≤ 1 := fun μ ↦ by
      have h2 := (Nat.div_lt_iff_lt_mul hL).mpr (ha μ)
      omega
    refine ⟨fun μ ↦ ⟨a μ / L + 1 - ε μ, by have h2 := h1 μ; omega⟩, fun μ ↦ ?_⟩
    change (coarseOf L (pt (blockBase L y : Site4D Nf) a) : Site4D Nc) μ + 1 =
      c μ + ((a μ / L + 1 - ε μ : ℕ) : ZMod (Nc μ))
    have h2 : ε μ + (a μ / L + 1 - ε μ) = a μ / L + 1 := by
      exact Nat.add_sub_cancel' (le_trans (hε μ) (Nat.le_add_left 1 (a μ / L)))
    rw [coarseOf_pt hL hNf, h μ, add_assoc, add_assoc, ← Nat.cast_add, h2, Nat.cast_add,
      Nat.cast_one]
  intro e he
  unfold innerLinks at he
  obtain ⟨⟨t, κ⟩, ht, rfl⟩ := Finset.mem_image.mp he
  have h1 : num t κ + 1 < 2 * L := (Finset.mem_filter.mp ht).2
  unfold cubeLinks
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnear (num t) (num_lt t), ?_⟩
  change NearBlock L c (shiftSite4D (pt (blockBase L y : Site4D Nf) (num t)) κ)
  rw [shift_pt]
  exact hnear _ (update_num_lt t h1)

/-- **(7) `su2_block_plaquette_le`.** THE COARSE PLAQUETTE OF THE STEP OF SIDE `L`. For the blocks
    of side `L`, the frames on the cubes of side `3 L` and every torus with at least two blocks a
    side: for EVERY fine field, ALL frames and EVERY coarse field the distance of the quaternion
    of a coarse plaquette from one is at most the four roots `√(2 noise)` of its sides and `128 / L`
    times the four roots of the frame energies of its corners. -/
theorem su2_block_plaquette_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hNc : ∀ μ, 2 ≤ Nc μ)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group)
    (y : Site4D Nc) {i k : Fin 4} (hik : i < k) :
    ‖quat (plaquetteHolonomy4D V (y, ⟨(i, k), hik⟩)) - 1‖ ≤
      (√(2 * noise (stepMean L (blockWeight L) U r (y, i)) (quat (V (y, i)))) +
        √(2 * noise (stepMean L (blockWeight L) U r (shiftSite4D y i, k))
          (quat (V (shiftSite4D y i, k)))) +
        √(2 * noise (stepMean L (blockWeight L) U r (shiftSite4D y k, i))
          (quat (V (shiftSite4D y k, i)))) +
        √(2 * noise (stepMean L (blockWeight L) U r (y, k)) (quat (V (y, k))))) +
      128 / L * (√(cornerEnergy (cubeLinks L) U r y) +
        √(cornerEnergy (cubeLinks L) U r (shiftSite4D y i)) +
        √(cornerEnergy (cubeLinks L) U r (shiftSite4D (shiftSite4D y i) k)) +
        √(cornerEnergy (cubeLinks L) U r (shiftSite4D y k))) := by
  have hN : ∀ μ, 2 * L ≤ Nf μ := fun μ ↦ by
    rw [hNf μ, Nat.mul_comm 2 L]
    exact Nat.mul_le_mul_left L (hNc μ)
  have hs : ∀ (x : Site4D Nc) (j μ : Fin 4), shiftSite4D x j μ =
      x μ + (((if μ = j then 1 else 0 : ℕ)) : ZMod (Nc μ)) := by
    intro x j μ
    unfold shiftSite4D
    by_cases h : μ = j
    · subst h
      rw [Function.update_self]
      simp only [↓reduceIte, Nat.cast_one]
    · rw [Function.update_of_ne h]
      simp only [h, ↓reduceIte, Nat.cast_zero, add_zero]
  have hone : ∀ j μ : Fin 4, (if μ = j then 1 else 0 : ℕ) ≤ 1 := fun j μ ↦ by
    split_ifs <;> omega
  have htwo : ∀ μ : Fin 4, (if μ = i then 1 else 0 : ℕ) + (if μ = k then 1 else 0 : ℕ) ≤ 1 := by
    intro μ
    by_cases h : μ = i
    · have h2 : μ ≠ k := fun h3 ↦ hik.ne (h ▸ h3)
      simp only [h2, ↓reduceIte, Nat.add_zero]
      exact hone i μ
    · simp only [h, ↓reduceIte, Nat.zero_add]
      exact hone k μ
  have h00 : ∀ x : Site4D Nc, ∀ μ, x μ = x μ + ((0 : ℕ) : ZMod (Nc μ)) := fun x μ ↦ by
    rw [Nat.cast_zero, add_zero]
  have h22 : ∀ μ, shiftSite4D (shiftSite4D y i) k μ =
      y μ + (((if μ = i then 1 else 0 : ℕ) + (if μ = k then 1 else 0 : ℕ) : ℕ) :
        ZMod (Nc μ)) := fun μ ↦ by
    rw [hs, hs, Nat.cast_add, add_assoc]
  have w0 := cubeWeight_block (Nf := Nf) hL hNf y (y, i) (ε := fun _ ↦ 0) (fun _ ↦ Nat.zero_le 1)
    rfl (h00 y)
  have w1 := cubeWeight_block (Nf := Nf) hL hNf y (shiftSite4D y i, k)
    (ε := fun μ ↦ if μ = i then 1 else 0) (hone i) (by simp only [hik.ne', ↓reduceIte]) (hs y i)
  have w2 := cubeWeight_block (Nf := Nf) hL hNf y (shiftSite4D y k, i)
    (ε := fun μ ↦ if μ = k then 1 else 0) (hone k) (by simp only [hik.ne, ↓reduceIte]) (hs y k)
  have w3 := cubeWeight_block (Nf := Nf) hL hNf y (y, k) (ε := fun _ ↦ 0) (fun _ ↦ Nat.zero_le 1)
    rfl (h00 y)
  have b0 := innerLinks_subset_cubeLinks (Nf := Nf) hL hNf y y (ε := fun _ ↦ 0)
    (fun _ ↦ Nat.zero_le 1) (h00 y)
  have b1 := innerLinks_subset_cubeLinks (Nf := Nf) hL hNf y (shiftSite4D y i) (hone i) (hs y i)
  have b2 := innerLinks_subset_cubeLinks (Nf := Nf) hL hNf y (shiftSite4D (shiftSite4D y i) k)
    htwo h22
  have b3 := innerLinks_subset_cubeLinks (Nf := Nf) hL hNf y (shiftSite4D y k) (hone k) (hs y k)
  have h := su2_coarse_plaquette_le (by omega) hN (by omega) U r V y hik w0 w1 w2 w3 b0 b1 b2 b3
  have e : 16 * (16 : ℝ) / ((2 * L : ℕ) : ℝ) = 128 / L := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← div_div]
    norm_num
  rw [e] at h
  exact h

end Blocks

end

end Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
