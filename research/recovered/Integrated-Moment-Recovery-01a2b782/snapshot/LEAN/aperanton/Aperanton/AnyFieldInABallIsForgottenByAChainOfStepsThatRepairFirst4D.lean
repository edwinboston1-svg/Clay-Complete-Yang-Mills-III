/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D
import Aperanton.ConesThatMeetNoRepairAndTheDecayOfSquaresAroundASmallRegion4D

/-!
# Any field in a ball is forgotten by a chain of steps that repair first

Namespace `Aperanton.AnyFieldInABallIsForgottenByAChainOfStepsThatRepairFirst4D`.

## What it binds

From `ConesThatMeetNoRepairAndTheDecayOfSquaresAroundASmallRegion4D`: `calm_le`, `calm_sum_le`,
`level_sq_le`, `cone_dist`. From `RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D`:
`drawn_eq_of_far`, `drawn_clean_or_untouched`, the rule `cubesOf`. From root 2904: `level_chain`,
`chainSteps_of_framed`, `FramedAverage`. The number of the sites of a ball (root 2019).

## What it holds

A chain of boxes `N j`, `N (j + 1) = 2 N j`, the level `0` the coarsest. `W j` is the drawn field of
the level `j` and `X j` the field that the next average reads, `W j` after its repairs. `W j` is
drawn near an average of `X (j + 1)` over paths with one frame at every site.

1. THE RULE OF ONE REPAIR (`RepairRule`): a link is changed only within `s + 1` of a plaquette above
   `r / 2`; and a region whose plaquettes above `r' / 2` lie close together is untouched, with no
   plaquette above `r` if they lie within `s / 2` of a site, or clean at `rc` after the repair. The
   cubes about the isolated places, read from marks drawn at random, are such a rule at every draw
   that can occur (`repairRule_of_draw`; `conjLength_offOne`, `cell_le_of_plaquettes`,
   `plaquette_le_of_cells`).
2. THE NOISE is asked only where the finer field is clean (`NoiseWhereClean`): at the links of the
   region with `Q j` whose finer plaquettes within `w₀` of the doubled site are at most `r`, the
   distance of `W j` from the average of `X (j + 1)` is at most `n j` beyond the square of the
   spread of the paths: the average is not in the group, and its distance from the group is of the
   second order in the plaquettes. In the theorem `Q` is
   `NoiseNeeded`: the places off the ball whose radius is halved in every step, the last `n₁ + k₁`
   levels, and the levels coarser than a level whose repaired field is clean in the region. In the
   ball at the finer levels nothing is asked.
3. OFF THE HOLE (`off_hole`): if the finest field has a small energy off a ball of the radius `2 ^
   n₀`, then at every level the energy off a ball, whose radius is halved in every step down to a
   fixed size (`radius`, `radius_small`, `radius_top`), is at most a number times the sum of the
   finest energy and of the squares of the noises.
4. BELOW A CLEAN LEVEL (`below_clean`): once the repaired field of a level is clean in the region,
   no plaquette of a coarser level is above `r / 2` there and nothing more is repaired.
5. THE LAST LEVELS (`last_levels`, `calm_level_le`): if the fields of `t` levels are at most `r` and
   small off a ball of a fixed size, the ball is forgotten by the squares of the side `2 ^ t`.
6. THE THEOREM (`healed`). Let the energy of the finest field off the ball of the radius `2 ^ n₀` be
   at most `ε` and let the squares of the noises of 2. add up to at most `ε`. For `m ≥ n₀ + n₁ + k₁`
   levels every plaquette of the region of the level `0` is at most `r / 2`, WHATEVER THE FINEST
   FIELD IS IN THE BALL. The numbers `r`, `r'`, `ε`, `n₁`, `k₁` (`HealingNumbers`, `coneNum`) read
   neither `m` nor `n₀`, and they exist for every `r` below a number (`exists_healingNumbers`).

The helpers: the cells at a site and the links that they read (`cell_congr`, `cellEnergyAt_congr`,
`cell_le_of_energy`, `cellEnergyAt_le`, `linkSum_le_all`, `cell_le_of_offBall`); the regions
(`region`, `offBall`, `mem_region`, `mem_offBall`, `sum_split_le`, `cone_inside`, `dbl_dist`,
`region_pow`); the choice of the numbers (`exists_share`, `exists_energy_share`,
`exists_last_power`, `healing_energy`, `healing_off`, `healing_clean`, `healing_top`,
`healing_noise`, `healing_second`, `le_one_of_mul_le`); numbers (`two_le_pow`, `radius_pow_le`,
`far_of_far`, `far_or_rim`, `inside_of_inside`, `inside_rim`, `sum_shift_le`); the cones that meet
no repair (`calm_of`).

## From which hypotheses

A unitary representation of the group in a normed algebra; averages whose paths are near the two
links (`FramedAverage.Near`); points `c j` that are the blocks of `c (j + 1)`; the numbers
`2 w₀ + 18 ≤ s`, `2 (s + w₀ + 10) ≤ q`, `s + w₀ + 10 ≤ β`, `β + s + w₀ + 10 + q ≤ 2 A`,
`s + w₀ + 10 ≤ 2 ^ n₁`. No measure enters: the statement holds for every family of fields.

## The names that this module holds

`cell_congr`; `cellEnergyAt_congr`; `cell_le_of_energy`; `cellEnergyAt_le`; `linkSum_le_all`;
`radius`; `radius_small`; `radius_top`; `radius_pow_le`; `two_le_pow`; `far_of_far`; `far_or_rim`;
`inside_of_inside`; `inside_rim`; `region_pow`; `sum_shift_le`; `region`; `offBall`; `mem_region`;
`mem_offBall`; `sum_split_le`; `dbl_dist`; `cone_inside`; `NoiseWhereClean`; `calm_of`;
`cell_le_of_offBall`; `off_hole`; `below_clean`; `calm_level_le`; `last_levels`; `RepairRule`;
`coneNum`; `HealingNumbers`; `NoiseNeeded`; `healed`; `exists_share`; `exists_energy_share`;
`exists_last_power`; `healing_energy`; `healing_off`; `healing_clean`; `healing_top`;
`healing_noise`; `healing_second`; `le_one_of_mul_le`; `exists_healingNumbers`;
`conjLength_offOne`; `cell_le_of_plaquettes`; `plaquette_le_of_cells`; `repairRule_of_draw`.

## The domain of the statement

Every chain of boxes with doubled sides, every number of levels `m ≥ n₀ + n₁ + k₁`, every finest
field.

## The proof

Off the hole nothing is repaired, and the chain inequality of root 2904 pays every plaquette whose
cone misses the hole; so the hole shrinks by the factor two in every step until it has a fixed size.
Then there are two cases. If the repaired field of some level is clean in the region, the same
inequality from this level down keeps every plaquette below the threshold of a repair. If not, the
places near the hole are untouched at every level, the hole shrinks to a size below `s / 2`, and no
plaquette of these levels is above `r`; then the products round the squares of the side `2 ^ k₁`
read the ball with the factor `4 ^ (-k₁)` (`level_sq_le`), and the noise and the terms of the second
order are small.

## The constants at the values the hypotheses force

`rc = (1 + 17 (2 (s + 1))²) r'`. With `w₀ = 3` one may take `s = 24`, `q = 74`, `β = 37`, `A = 74`,
`n₁ = 6`: then `rc = 42501 r'`. AGAINST THE QUANTITY THEY ARE DIVIDED BY: `r` is a fixed number
below `2 ^ (-26) / K₂`, `K₂ = (2 (w₀ + 9) + 1)⁴`, that is `3.8 · 10 ^ (-14)`, and `ε` is a fixed
multiple of `r²`: for a unit of the norm one the proof gives `r' = 10 ^ (-35) r` and
`ε = 10 ^ (-127) r²`, with `k₁ = 37`.

THE CHANCE OF THE NOISE, by hand, for SU(2) and links drawn with the weight `exp(a ⟨M, W⟩)`, `M = t
V` the average of the paths and `V` in the group. The distances `|W - V|` serve as the noises,
because `1 - t ≤ 1 - t²` is at most the square of the spread. Given the finer field the links are
independent, and `E exp(k |W - V|² / 4) ≤ 2 √2` for `k = a t`; so the squares of `|W - V|` over
`N'` links pass `ε` with a chance of at most `(2 √2) ^ N' exp(-k ε / 4)`, whatever the finer field
is. The region has at most `7.6 · 10 ^ 59 · 16 ^ n₀` links at `m = n₀ + 43` levels: the chance is
small when `a r²` is above a number of the order `10 ^ 188 · 16 ^ n₀`, which reads neither the level
nor the volume.

## The controls

The unit field at every level: every plaquette is zero. One bound for each noise in the place of the
sum of their squares does not serve: coherent noises add up over the levels
(`FluxAtTheTopOfAChainFromTheFinestFluxesAndTheSumOfTheSquaresOfItsNoises4D`, `coherentChain`). The
forged claim asks nothing of the finest field off the ball: false for a field that is rough
everywhere.

## The row

Root 2904 pays the coarsest field by the energy of the whole finest field, with a number free of the
levels. Here a ball of the finest field may hold any energy.

## The field it works towards

The recursion for the chance of a rough place of a level at every outside
(`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`,
statement H), read as `hσ` by the one-step theorem (root 2900), for the second premise of the end
theorem of SU(2) (root 2769).
-/

set_option autoImplicit false

namespace Aperanton.AnyFieldInABallIsForgottenByAChainOfStepsThatRepairFirst4D

open Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle
    siteInfDist_shiftSite4D_le_one)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
  (siteInfDist_le_two_mul_fineBlock4D_add_one)
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
  (siteInfDist_fineBlock4D_le_half_add_one)
open Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D
  (card_ball_siteInfDist_le)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (UnitaryHom)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D
open Aperanton.ConesThatMeetNoRepairAndTheDecayOfSquaresAroundASmallRegion4D
open Aperanton.RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D (ConjLength)
open Aperanton.KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D
open Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D

noncomputable section

/-! ## Section 1. The cells at a site -/

section Cells

variable {N₀ : Fin 4 → ℕ} {G : Type*} [Group G] {M : Type*} [NormedRing M] {ρ : G →* M}

/-- A cell reads the links at its site and at the sites one step away. -/
theorem cell_congr [∀ μ, NeZero (N₀ μ)] {U U' : Link4D N₀ → G} {z : Site4D N₀}
    (h : ∀ e : Link4D N₀, siteInfDist e.1 z ≤ 1 → U e = U' e) (κ κ' : Fin 4) :
    cell ρ U z κ κ' = cell ρ U' z κ κ' := by
  have h0 : ∀ κ, U (z, κ) = U' (z, κ) := fun κ ↦ h (z, κ) (by
    change siteInfDist z z ≤ 1
    rw [siteInfDist_self]
    exact Nat.zero_le 1)
  have h1 : ∀ κ κ', U (shiftSite4D z κ, κ') = U' (shiftSite4D z κ, κ') := fun κ κ' ↦
    h (shiftSite4D z κ, κ')
      ((siteInfDist_symm _ _).trans_le (siteInfDist_shiftSite4D_le_one z κ))
  unfold cell
  rw [squareHol_one, squareHol_one, h0 κ, h0 κ', h1 κ κ', h1 κ' κ]

theorem cellEnergyAt_congr [∀ μ, NeZero (N₀ μ)] {U U' : Link4D N₀ → G} {z : Site4D N₀}
    (h : ∀ e : Link4D N₀, siteInfDist e.1 z ≤ 1 → U e = U' e) :
    cellEnergyAt ρ U z = cellEnergyAt ρ U' z := by
  unfold cellEnergyAt
  exact Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun κ' _ ↦ by
    rw [cell_congr h κ κ']

theorem cell_le_of_energy {U : Link4D N₀ → G} {z : Site4D N₀} {a : ℝ} (ha : 0 ≤ a)
    (h : cellEnergyAt ρ U z ≤ a ^ 2) (κ κ' : Fin 4) : cell ρ U z κ κ' ≤ a := by
  have k1 : cell ρ U z κ κ' ^ 2 ≤ ∑ κ' : Fin 4, cell ρ U z κ κ' ^ 2 :=
    Finset.single_le_sum (f := fun κ' ↦ cell ρ U z κ κ' ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ κ')
  have k2 : ∑ κ' : Fin 4, cell ρ U z κ κ' ^ 2 ≤ cellEnergyAt ρ U z :=
    Finset.single_le_sum (f := fun κ ↦ ∑ κ' : Fin 4, cell ρ U z κ κ' ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ κ)
  have k3 := Real.le_sqrt_of_sq_le ((k1.trans k2).trans h)
  rwa [Real.sqrt_sq ha] at k3

theorem cellEnergyAt_le {U : Link4D N₀ → G} {z : Site4D N₀} {a : ℝ}
    (h : ∀ κ κ', cell ρ U z κ κ' ≤ a) : cellEnergyAt ρ U z ≤ 16 * a ^ 2 := by
  have k : ∀ κ κ' : Fin 4, cell ρ U z κ κ' ^ 2 ≤ a ^ 2 := fun κ κ' ↦
    pow_le_pow_left₀ (cell_nonneg _ _ _ _ _) (h κ κ') 2
  have k2 : cellEnergyAt ρ U z ≤ ∑ _κ : Fin 4, ∑ _κ' : Fin 4, a ^ 2 :=
    Finset.sum_le_sum fun κ _ ↦ Finset.sum_le_sum fun κ' _ ↦ k κ κ'
  refine k2.trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem linkSum_le_all [∀ μ, NeZero (N₀ μ)] (R : Finset (Site4D N₀)) {f : Link4D N₀ → ℝ}
    (hf : ∀ e, 0 ≤ f e) : linkSum R f ≤ ∑ e, f e := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun x _ _ ↦
    Finset.sum_nonneg fun κ _ ↦ hf (x, κ)

end Cells

/-! ## Section 2. The radii of the hole -/

/-- **(2) `radius`.** The radius of the hole at the level `i`: it is halved in every step down from
    the level `T`, up to the width `w`. -/
def radius (n T w i : ℕ) : ℕ := 2 ^ (n + i - T) + w

theorem radius_small {n T w i : ℕ} (h : n + i ≤ T) : radius n T w i = w + 1 := by
  unfold radius
  rw [Nat.sub_eq_zero_of_le h, pow_zero, Nat.add_comm]

theorem radius_top (n T w : ℕ) : radius n T w T = 2 ^ n + w := by
  unfold radius
  rw [Nat.add_sub_cancel]

theorem radius_pow_le (n i k T : ℕ) : 2 ^ (n + (i + k) - T) ≤ 2 ^ k * 2 ^ (n + i - T) := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right two_pos (by omega)

theorem two_le_pow {k : ℕ} (h : k ≠ 0) : 2 ≤ 2 ^ k :=
  (pow_one (2 : ℕ)).symm.le.trans (Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.2 h))

/-- A place that is far from the hole at one level stays far at the finer ones. -/
theorem far_of_far {p q Q d w x g : ℕ} (hp : 2 ≤ p) (hQ : Q ≤ p * q) (hd : q + w < d)
    (hw : g + 7 ≤ w) (hx : p * d + 6 ≤ x + 7 * p) : Q + w + g < x := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ w by omega)
  have h1 : p * (q + 7 + u) ≤ p * d := Nat.mul_le_mul_left p (by omega)
  have h2 : 2 * u ≤ p * u := Nat.mul_le_mul_right u hp
  have e : p * (q + 7 + u) = p * q + 7 * p + p * u := by ring
  omega

/-- A place off the hole at one level has its cone off the smaller hole of the finer ones, or at its
    rim. -/
theorem far_or_rim {p q Q d w x : ℕ} (hp : 1 ≤ p) (hQ : Q ≤ p * q) (hd : q + w < d) (hw : 6 ≤ w)
    (hx : p * d + 6 ≤ x + 7 * p) : Q + w ≤ x := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hw
  have h1 : p * (q + 7 + u) ≤ p * d := Nat.mul_le_mul_left p (by omega)
  have h2 : 1 * u ≤ p * u := Nat.mul_le_mul_right u hp
  have e : p * (q + 7 + u) = p * q + 7 * p + p * u := by ring
  omega

/-- A place inside the region at one level has its cone inside the region of the finer ones, with a
    margin. -/
theorem inside_of_inside {p d β a x g w₀ : ℕ} (hp : 2 ≤ p) (hβ : g + w₀ + 8 ≤ β)
    (hd : d + β ≤ a) (hx : x + 6 ≤ p * (d + 7) + w₀) : x + β + g ≤ p * a := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ β by omega)
  have h1 : p * (d + 7 + v) ≤ p * a := Nat.mul_le_mul_left p (by omega)
  have h2 : 2 * v ≤ p * v := Nat.mul_le_mul_right v hp
  have e : p * (d + 7 + v) = p * (d + 7) + p * v := by ring
  omega

theorem inside_rim {p d β a x : ℕ} (hp : 1 ≤ p) (hβ : 7 ≤ β) (hd : d + β ≤ a)
    (hx : x + 6 ≤ p * (d + 7)) : x + β ≤ p * a + 1 := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hβ
  have h1 : p * (d + 7 + v) ≤ p * a := Nat.mul_le_mul_left p (by omega)
  have h2 : 1 * v ≤ p * v := Nat.mul_le_mul_right v hp
  have e : p * (d + 7 + v) = p * (d + 7) + p * v := by ring
  omega

theorem region_pow (A i k : ℕ) : A * 2 ^ (i + k) = 2 ^ k * (A * 2 ^ i) := by
  rw [pow_add]
  ring

theorem sum_shift_le {F : ℕ → ℝ} (hF : ∀ j, 0 ≤ F j) {i t m : ℕ} (h : i + t ≤ m) :
    ∑ k ∈ Finset.range t, F (i + k) ≤ ∑ j ∈ Finset.range m, F j := by
  have e := Finset.sum_Ico_eq_sum_range F i (i + t)
  rw [Nat.add_sub_cancel_left] at e
  rw [← e]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ hF j
  rw [Finset.mem_Ico] at hj
  rw [Finset.mem_range]
  omega

section Regions

variable {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)]

/-- **(2) `region`.** The region of the level `j` about the point `c j`. -/
def region (c : (j : ℕ) → Site4D (N j)) (A β j : ℕ) : Finset (Site4D (N j)) :=
  Finset.univ.filter fun z ↦ siteInfDist z (c j) + β ≤ A * 2 ^ j

/-- **(2) `offBall`.** The part of the region off the ball of the radius `R`. -/
def offBall (c : (j : ℕ) → Site4D (N j)) (A β R j : ℕ) : Finset (Site4D (N j)) :=
  Finset.univ.filter fun z ↦ R < siteInfDist z (c j) ∧ siteInfDist z (c j) + β ≤ A * 2 ^ j

variable {c : (j : ℕ) → Site4D (N j)}

theorem mem_region {A β j : ℕ} {z : Site4D (N j)} :
    z ∈ region c A β j ↔ siteInfDist z (c j) + β ≤ A * 2 ^ j := by
  unfold region
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ z, h⟩⟩

theorem mem_offBall {A β R j : ℕ} {z : Site4D (N j)} :
    z ∈ offBall c A β R j ↔ R < siteInfDist z (c j) ∧ siteInfDist z (c j) + β ≤ A * 2 ^ j := by
  unfold offBall
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ z, h⟩⟩

/-- A sum over the region is at most the sum off a ball and the number of the sites of the ball
    times a bound of the terms. -/
theorem sum_split_le {A B R j : ℕ} (E : Site4D (N j) → ℝ) {a e : ℝ} (ha : 0 ≤ a)
    (h1 : ∀ z ∈ region c A B j, E z ≤ a) (h2 : ∑ z ∈ offBall c A B R j, E z ≤ e) :
    ∑ z ∈ region c A B j, E z ≤ e + (2 * (R : ℝ) + 1) ^ 4 * a := by
  rw [← Finset.sum_filter_add_sum_filter_not (region c A B j) (fun z ↦ R < siteInfDist z (c j))]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq ?_) h2
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext z
    rw [Finset.mem_filter, mem_region, mem_offBall]
    exact and_comm
  · refine (Finset.sum_le_card_nsmul _ _ a fun z hz ↦ h1 z (Finset.mem_filter.1 hz).1).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ ha
    refine le_trans (Nat.cast_le.2 ((Finset.card_le_card fun z hz ↦ ?_).trans
      (card_ball_siteInfDist_le (c j) R))) (le_of_eq (by norm_num))
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ z, ?_⟩
    rw [siteInfDist_symm]
    exact Nat.le_of_not_lt (Finset.mem_filter.1 hz).2

/-- The sites near the doubled site of a site: their distance from the next point. -/
theorem dbl_dist (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ)
    (hc : ∀ j, fineBlock4D (hN j) (c (j + 1)) = c j) (j : ℕ) (y : Site4D (N j)) {w₀ : ℕ}
    {z : Site4D (N (j + 1))} (hz : siteInfDist z (dblSite4D (Nf := N (j + 1)) y) ≤ w₀) :
    2 * siteInfDist y (c j) ≤ siteInfDist z (c (j + 1)) + w₀ + 1 ∧
      siteInfDist z (c (j + 1)) ≤ 2 * siteInfDist y (c j) + 1 + w₀ := by
  have k1 := siteInfDist_le_two_mul_fineBlock4D_add_one (hN j)
    (dblSite4D (Nf := N (j + 1)) y) (c (j + 1))
  have k2 := siteInfDist_fineBlock4D_le_half_add_one (hN j)
    (dblSite4D (Nf := N (j + 1)) y) (c (j + 1))
  rw [fineBlock4D_dblSite4D, hc j] at k1 k2
  have t1 := siteInfDist_triangle z (dblSite4D (Nf := N (j + 1)) y) (c (j + 1))
  have t2 := siteInfDist_triangle (dblSite4D (Nf := N (j + 1)) y) z (c (j + 1))
  rw [siteInfDist_symm (dblSite4D (Nf := N (j + 1)) y) z] at t2
  omega

/-- The cone of a site of the region lies in the region of the finer level, with a margin. -/
theorem cone_inside (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ)
    (hc : ∀ j, fineBlock4D (hN j) (c (j + 1)) = c j) {A β b i t : ℕ} (hβ : b + 9 ≤ β) (t0 : t ≠ 0)
    {P : Site4D (N i)} (hP : siteInfDist P (c i) + β ≤ A * 2 ^ i) {z : Site4D (N (i + t))}
    (hz : z ∈ cone (fun k ↦ N (i + k)) P t 0) :
    siteInfDist z (c (i + t)) + (β + b + 1) ≤ A * 2 ^ (i + t) := by
  have k := (Finset.mem_filter.1 hz).2
  rw [pow_zero] at k
  have h1 := (cone_dist hN hc i P t (y := z) (by omega)).1
  have h2 := inside_of_inside (g := b + 1) (w₀ := 0) (two_le_pow t0) (by omega) hP h1
  rw [region_pow]
  omega

end Regions

/-! ## Section 3. The noise where the finer field is clean, and the cones that meet no repair -/

section Noise

variable {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)] {G : Type*} [Group G] {M : Type*}
  [NormedRing M] [NormedAlgebra ℝ M] {ρ : G →* M}

/-- **(3) `NoiseWhereClean`.** At a link of the region with `Q j` the distance of the drawn field
    `W j` from the average of the repaired field `X (j + 1)` is at most `n j` beyond the square of
    the spread of the paths, if the plaquettes of `X (j + 1)` within `w₀` of the doubled site are at
    most `r`. Nothing is asked at the other links. -/
def NoiseWhereClean (Av : (j : ℕ) → FramedAverage G (N j) (N (j + 1))) (ρ : G →* M)
    (W X : (j : ℕ) → Link4D (N j) → G) (n : (j : ℕ) → Link4D (N j) → ℝ)
    (c : (j : ℕ) → Site4D (N j)) (A β w₀ m : ℕ) (r : ℝ) (Q : (j : ℕ) → Site4D (N j) → Prop) :
    Prop :=
  ∀ j < m, ∀ e : Link4D (N j), siteInfDist e.1 (c j) + β ≤ A * 2 ^ j + 1 → Q j e.1 →
    (∀ z : Site4D (N (j + 1)), siteInfDist z (dblSite4D (Nf := N (j + 1)) e.1) ≤ w₀ →
      ∀ κ κ', cell ρ (X (j + 1)) z κ κ' ≤ r) →
    ‖ρ (W j e) - (Av j).mean ρ (X (j + 1)) e‖ ≤ n j e + spread ρ (X (j + 1)) e ^ 2

/-- **(3) `calm_of`.** A CONE MEETS NO REPAIR if in the region, at the places of a family `F` of
    sets that holds the cone, the links are kept and the repaired fields are clean. -/
theorem calm_of (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {c : (j : ℕ) → Site4D (N j)}
    (hc : ∀ j, fineBlock4D (hN j) (c (j + 1)) = c j)
    {Av : (j : ℕ) → FramedAverage G (N j) (N (j + 1))} {W X : (j : ℕ) → Link4D (N j) → G}
    {n : (j : ℕ) → Link4D (N j) → ℝ} {A β b w₀ m : ℕ} {r : ℝ}
    {Q : (j : ℕ) → Site4D (N j) → Prop}
    (hno : NoiseWhereClean Av ρ W X n c A β w₀ m r Q) (hβ : b + w₀ + 9 ≤ β) {i t : ℕ}
    (ht : i + t ≤ m) (F : (j : ℕ) → Site4D (N j) → Prop)
    (hXW : ∀ k, k ≠ 0 → k < t → ∀ e : Link4D (N (i + k)), F (i + k) e.1 →
      siteInfDist e.1 (c (i + k)) + β + b ≤ A * 2 ^ (i + k) → X (i + k) e = W (i + k) e)
    (hcl : ∀ k < t, ∀ z : Site4D (N (i + k + 1)), F (i + k + 1) z →
      siteInfDist z (c (i + k + 1)) + β + b + 1 ≤ A * 2 ^ (i + k + 1) →
      ∀ κ κ', cell ρ (X (i + k + 1)) z κ κ' ≤ r)
    {P : Site4D (N i)} (hP : siteInfDist P (c i) + β ≤ A * 2 ^ i)
    (hF1 : ∀ k, k ≠ 0 → k < t → ∀ y : Site4D (N (i + k)),
      2 ^ k * siteInfDist P (c i) + 6 ≤ siteInfDist y (c (i + k)) + 7 * 2 ^ k → F (i + k) y)
    (hF2 : ∀ k < t, ∀ z : Site4D (N (i + k + 1)),
      2 ^ (k + 1) * siteInfDist P (c i) + 6 ≤
        siteInfDist z (c (i + k + 1)) + w₀ + 7 * 2 ^ (k + 1) → F (i + k + 1) z)
    (hQ : ∀ k < t, ∀ y : Site4D (N (i + k)),
      2 ^ k * siteInfDist P (c i) + 6 ≤ siteInfDist y (c (i + k)) + 7 * 2 ^ k → Q (i + k) y) :
    Calm Av ρ W X n i t P := by
  intro k hk e he
  obtain ⟨h1, h2⟩ := cone_dist hN hc i P k he
  have p1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  constructor
  · intro k0
    refine hXW k k0 hk e (hF1 k k0 hk e.1 h2) ?_
    rw [region_pow]
    exact inside_of_inside (w₀ := 0) (two_le_pow k0) (by omega) hP h1
  · refine hno (i + k) (by omega) e ?_ (hQ k hk e.1 h2) fun z hz ↦ ?_
    · rw [region_pow]
      exact inside_rim p1 (by omega) hP h1
    · obtain ⟨d1, d2⟩ := dbl_dist hN hc (i + k) e.1 hz
      have p3 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      refine hcl k hk z (hF2 k hk z ?_) ?_
      · have e1 : 2 ^ (k + 1) * siteInfDist P (c i) = 2 * (2 ^ k * siteInfDist P (c i)) := by
          rw [p3]
          ring
        rw [e1, p3]
        omega
      · have e2 : A * 2 ^ (i + k + 1) = 2 ^ (k + 1) * (A * 2 ^ i) := region_pow A i (k + 1)
        have e3 : 2 ^ (k + 1) * (siteInfDist P (c i) + 7) =
            2 * (2 ^ k * (siteInfDist P (c i) + 7)) := by
          rw [p3]
          ring
        have h3 : siteInfDist z (c (i + k + 1)) + 6 ≤
            2 ^ (k + 1) * (siteInfDist P (c i) + 7) + w₀ := by
          rw [e3]
          omega
        have h4 := inside_of_inside (g := b + 1) (two_le_pow (Nat.succ_ne_zero k)) (by omega) hP h3
        rw [e2]
        omega

end Noise

/-! ## Section 4. Off the hole the fields of all levels are small -/

section Healing

variable {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)] {G : Type*} [Group G] {M : Type*}
  [NormedRing M] {ρ : G →* M} {c : (j : ℕ) → Site4D (N j)}

theorem cell_le_of_offBall {A β R j : ℕ} {U : Link4D (N j) → G} {a : ℝ} (ha : 0 ≤ a)
    (h : ∑ z ∈ offBall c A β R j, cellEnergyAt ρ U z ≤ a ^ 2) {z : Site4D (N j)}
    (h1 : R < siteInfDist z (c j)) (h2 : siteInfDist z (c j) + β ≤ A * 2 ^ j) (κ κ' : Fin 4) :
    cell ρ U z κ κ' ≤ a :=
  cell_le_of_energy ha ((Finset.single_le_sum (f := cellEnergyAt ρ U)
    (fun _ _ ↦ cellEnergyAt_nonneg _ _ _) (mem_offBall.2 ⟨h1, h2⟩)).trans h) κ κ'

variable [TopologicalSpace G] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  [StarModule ℝ M]

/-- **(4) `off_hole`.** OFF THE HOLE THE FIELDS OF ALL LEVELS ARE SMALL, whatever stands in it. Let
    the energy of the drawn field of the level `T` off the ball of the radius `2 ^ n₀ + w` be at
    most `ε₀`, and the squares of the noises of all links add up to at most `ε`. Let the repairs
    change a link of a level, whose field is at most `r / 2` off the hole, only within `b'` of the
    hole or within `b` of the boundary of the region. Then at every level `i ≤ T` the energy off the
    ball of the radius `2 ^ (n₀ + i - T) + w` is at most `13 ^ 4 C₁ (ε₀ + ε)`. -/
theorem off_hole (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ)
    (hc : ∀ j, fineBlock4D (hN j) (c (j + 1)) = c j)
    {Av : (j : ℕ) → FramedAverage G (N j) (N (j + 1))} (hAv : ∀ j, (Av j).Near ρ)
    {W X : (j : ℕ) → Link4D (N j) → G} {n : (j : ℕ) → Link4D (N j) → ℝ}
    {A β b b' w w₀ m n₀ T : ℕ} {r ε₀ ε : ℝ} (hr : 0 ≤ r) {Q : (j : ℕ) → Site4D (N j) → Prop}
    (hno : NoiseWhereClean Av ρ W X n c A β w₀ m r Q)
    (hQ : ∀ j < T, ∀ y : Site4D (N j), radius n₀ T w j ≤ siteInfDist y (c j) → Q j y)
    (hβ : b + w₀ + 9 ≤ β) (hw : b' + w₀ + 8 ≤ w) (hT : T ≤ m)
    (hX : ∀ i, i ≠ 0 → i ≤ T →
      (∀ z : Site4D (N i), radius n₀ T w i < siteInfDist z (c i) →
        siteInfDist z (c i) + β ≤ A * 2 ^ i → ∀ κ κ', cell ρ (W i) z κ κ' ≤ r / 2) →
      ∀ e : Link4D (N i), radius n₀ T w i + b' < siteInfDist e.1 (c i) →
        siteInfDist e.1 (c i) + β + b ≤ A * 2 ^ i → X i e = W i e)
    (hn : ∑ j ∈ Finset.range m, ∑ e : Link4D (N j), n j e ^ 2 ≤ ε)
    (hstart : ∑ z ∈ offBall c A β (radius n₀ T w T) T, cellEnergyAt ρ (W T) z ≤ ε₀)
    (hsmall : 13 ^ 4 * (2 ^ 66 * (1 + ‖(1 : M)‖ ^ 2)) * (ε₀ + ε) ≤ (r / 2) ^ 2) :
    ∀ i ≤ T, ∑ z ∈ offBall c A β (radius n₀ T w i) i, cellEnergyAt ρ (W i) z ≤
      13 ^ 4 * (2 ^ 66 * (1 + ‖(1 : M)‖ ^ 2)) * (ε₀ + ε) := by
  have hε₀ : 0 ≤ ε₀ := (Finset.sum_nonneg fun _ _ ↦ cellEnergyAt_nonneg _ _ _).trans hstart
  have hε : 0 ≤ ε :=
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hn
  have hr2 : 0 ≤ r / 2 := by linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 13 ^ 4 * (2 ^ 66 * (1 + ‖(1 : M)‖ ^ 2)) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by
    rw [hC]
    nlinarith [sq_nonneg ‖(1 : M)‖]
  rw [← hC] at hsmall ⊢
  have key : ∀ t i, i + t = T → ∑ z ∈ offBall c A β (radius n₀ T w i) i, cellEnergyAt ρ (W i) z ≤
      C * (ε₀ + ε) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro i hi
      subst hi
      by_cases t0 : t = 0
      · subst t0
        refine le_trans hstart ?_
        have h := mul_le_mul_of_nonneg_right hC1 (add_nonneg hε₀ hε)
        linarith
      have hcell : ∀ k, k ≠ 0 → k ≤ t → ∀ z : Site4D (N (i + k)),
          radius n₀ (i + t) w (i + k) < siteInfDist z (c (i + k)) →
          siteInfDist z (c (i + k)) + β ≤ A * 2 ^ (i + k) →
          ∀ κ κ', cell ρ (W (i + k)) z κ κ' ≤ r / 2 := fun k k0 hk z h1 h2 κ κ' ↦
        cell_le_of_offBall hr2 ((ih (t - k) (by omega) (i + k) (by omega)).trans hsmall) h1 h2 κ κ'
      have hXW : ∀ k, k ≠ 0 → k ≤ t → ∀ e : Link4D (N (i + k)),
          radius n₀ (i + t) w (i + k) + b' < siteInfDist e.1 (c (i + k)) →
          siteInfDist e.1 (c (i + k)) + β + b ≤ A * 2 ^ (i + k) →
          X (i + k) e = W (i + k) e := fun k k0 hk ↦
        hX (i + k) (by omega) (by omega) (hcell k k0 hk)
      have hsame : ∀ k, k ≠ 0 → k ≤ t → ∀ z : Site4D (N (i + k)),
          radius n₀ (i + t) w (i + k) + (b' + 1) < siteInfDist z (c (i + k)) →
          siteInfDist z (c (i + k)) + β + b + 1 ≤ A * 2 ^ (i + k) →
          ∀ e : Link4D (N (i + k)), siteInfDist e.1 z ≤ 1 → X (i + k) e = W (i + k) e := by
        intro k k0 hk z h1 h2 e he
        have t1 := siteInfDist_triangle e.1 z (c (i + k))
        have t2 := siteInfDist_triangle z e.1 (c (i + k))
        rw [siteInfDist_symm z e.1] at t2
        exact hXW k k0 hk e (by omega) (by omega)
      have hcalm : ∀ P ∈ offBall c A β (radius n₀ (i + t) w i) i, Calm Av ρ W X n i t P := by
        intro P hP
        obtain ⟨hP1, hP2⟩ := mem_offBall.1 hP
        refine calm_of hN hc hno hβ hT
          (fun j z ↦ radius n₀ (i + t) w j + (b' + 1) < siteInfDist z (c j)) ?_ ?_ hP2 ?_ ?_ ?_
        · intro k k0 hk e h1 h2
          refine hXW k k0 hk.le e ?_ h2
          have h3 : radius n₀ (i + t) w (i + k) + (b' + 1) < siteInfDist e.1 (c (i + k)) := h1
          omega
        · intro k hk z h1 h2 κ κ'
          have h0 : radius n₀ (i + t) w (i + k + 1) + (b' + 1) <
            siteInfDist z (c (i + k + 1)) := h1
          have h3 : ∀ e : Link4D (N (i + k + 1)), siteInfDist e.1 z ≤ 1 →
              X (i + k + 1) e = W (i + k + 1) e :=
            hsame (k + 1) (Nat.succ_ne_zero k) hk z h0 h2
          have h4 : cell ρ (W (i + k + 1)) z κ κ' ≤ r / 2 :=
            hcell (k + 1) (Nat.succ_ne_zero k) hk z
              (show radius n₀ (i + t) w (i + k + 1) < siteInfDist z (c (i + k + 1)) by omega)
              (show siteInfDist z (c (i + k + 1)) + β ≤ A * 2 ^ (i + k + 1) by omega) κ κ'
          rw [cell_congr h3 κ κ']
          linarith
        · intro k k0 _ y hy
          exact far_of_far (p := 2 ^ k) (q := 2 ^ (n₀ + i - (i + t))) (w := w) (g := b' + 1)
            (two_le_pow k0) (radius_pow_le n₀ i k (i + t)) hP1 (by omega) hy
        · intro k _ z hz
          have h3 := far_of_far (p := 2 ^ (k + 1)) (q := 2 ^ (n₀ + i - (i + t))) (w := w)
            (g := b' + 1 + w₀) (two_le_pow (Nat.succ_ne_zero k))
            (radius_pow_le n₀ i (k + 1) (i + t)) hP1 (by omega) hz
          have h4 : 2 ^ (n₀ + (i + (k + 1)) - (i + t)) + w + (b' + 1) <
              siteInfDist z (c (i + k + 1)) := by omega
          exact h4
        · intro k hk y hy
          exact hQ (i + k) (by omega) y (far_or_rim (p := 2 ^ k) (q := 2 ^ (n₀ + i - (i + t)))
            (w := w) Nat.one_le_two_pow (radius_pow_le n₀ i k (i + t)) hP1 (by omega) hy)
      obtain ⟨S', hS'⟩ : ∃ S' : Finset (Site4D (N (i + t))),
          S' = offBall c A (β + b + 1) (radius n₀ (i + t) w (i + t) + (b' + 1)) (i + t) :=
        ⟨_, rfl⟩
      have hin : ∀ P ∈ offBall c A β (radius n₀ (i + t) w i) i,
          ∀ z ∈ cone (fun k ↦ N (i + k)) P t 0, z ∈ S' := by
        intro P hP z hz
        obtain ⟨hP1, hP2⟩ := mem_offBall.1 hP
        have k := (Finset.mem_filter.1 hz).2
        rw [pow_zero] at k
        have h2 := (cone_dist hN hc i P t (y := z) (by omega)).2
        have h3 := far_of_far (p := 2 ^ t) (q := 2 ^ (n₀ + i - (i + t))) (w := w) (g := b' + 1)
          (two_le_pow t0) (radius_pow_le n₀ i t (i + t)) hP1 (by omega) h2
        rw [hS']
        exact mem_offBall.2 ⟨h3, cone_inside hN hc (by omega) t0 hP2 hz⟩
      have hsum : ∑ z ∈ S', cellEnergyAt ρ (X (i + t)) z ≤ ε₀ := by
        refine le_trans ?_ hstart
        have e1 : ∀ z ∈ S', cellEnergyAt ρ (X (i + t)) z = cellEnergyAt ρ (W (i + t)) z :=
          fun z hz ↦ by
            rw [hS', mem_offBall] at hz
            exact cellEnergyAt_congr (hsame t t0 le_rfl z hz.1 (by omega))
        rw [Finset.sum_congr rfl e1]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun _ _ _ ↦
          cellEnergyAt_nonneg _ _ _
        rw [hS', mem_offBall] at hz
        exact mem_offBall.2 ⟨by omega, by omega⟩
      have hfin := calm_sum_le hN hρ hAv t0 hcalm hin
      have hnoise : ∑ k ∈ Finset.range t, ∑ e : Link4D (N (i + k)), n (i + k) e ^ 2 ≤ ε :=
        (sum_shift_le (F := fun j ↦ ∑ e : Link4D (N j), n j e ^ 2)
          (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hT).trans hn
      rw [← hC] at hfin
      exact hfin.trans (mul_le_mul_of_nonneg_left (add_le_add hsum hnoise) (by linarith))
  intro i hi
  exact key (T - i) i (by omega)

/-- **(4) `below_clean`.** BELOW A LEVEL WHOSE REPAIRED FIELD IS CLEAN IN THE REGION NOTHING IS
    REPAIRED ANY MORE, and every plaquette of the region is at most `r / 2` at every coarser level.
    The region of the repaired field may hold any energy `E` with `C₁ (E + ε) ≤ (r / 2)²`. -/
theorem below_clean (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ)
    (hc : ∀ j, fineBlock4D (hN j) (c (j + 1)) = c j)
    {Av : (j : ℕ) → FramedAverage G (N j) (N (j + 1))} (hAv : ∀ j, (Av j).Near ρ)
    {W X : (j : ℕ) → Link4D (N j) → G} {n : (j : ℕ) → Link4D (N j) → ℝ}
    {A β b w₀ m i₀ : ℕ} {r E ε : ℝ} (hr : 0 ≤ r) {Q : (j : ℕ) → Site4D (N j) → Prop}
    (hno : NoiseWhereClean Av ρ W X n c A β w₀ m r Q)
    (hQ : ∀ j < i₀, ∀ y : Site4D (N j), Q j y) (hβ : b + w₀ + 9 ≤ β) (hi₀ : i₀ ≤ m)
    (hX : ∀ i, i ≠ 0 → i < i₀ →
      (∀ z : Site4D (N i), siteInfDist z (c i) + β ≤ A * 2 ^ i →
        ∀ κ κ', cell ρ (W i) z κ κ' ≤ r / 2) →
      ∀ e : Link4D (N i), siteInfDist e.1 (c i) + β + b ≤ A * 2 ^ i → X i e = W i e)
    (hcl : ∀ z : Site4D (N i₀), siteInfDist z (c i₀) + β + b + 1 ≤ A * 2 ^ i₀ →
      ∀ κ κ', cell ρ (X i₀) z κ κ' ≤ r)
    (hE : ∑ z ∈ region c A (β + b + 1) i₀, cellEnergyAt ρ (X i₀) z ≤ E)
    (hn : ∑ j ∈ Finset.range m, ∑ e : Link4D (N j), n j e ^ 2 ≤ ε)
    (hsmall : 2 ^ 66 * (1 + ‖(1 : M)‖ ^ 2) * (E + ε) ≤ (r / 2) ^ 2) :
    ∀ i < i₀, ∀ z : Site4D (N i), siteInfDist z (c i) + β ≤ A * 2 ^ i →
      ∀ κ κ', cell ρ (W i) z κ κ' ≤ r / 2 := by
  have key : ∀ t, t ≠ 0 → ∀ i, i + t = i₀ → ∀ z : Site4D (N i),
      siteInfDist z (c i) + β ≤ A * 2 ^ i → ∀ κ κ', cell ρ (W i) z κ κ' ≤ r / 2 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro t0 i hi P hP
      subst hi
      have hcell : ∀ k, k ≠ 0 → k < t → ∀ z : Site4D (N (i + k)),
          siteInfDist z (c (i + k)) + β ≤ A * 2 ^ (i + k) →
          ∀ κ κ', cell ρ (W (i + k)) z κ κ' ≤ r / 2 := fun k k0 hk ↦
        ih (t - k) (by omega) (by omega) (i + k) (by omega)
      have hXW : ∀ k, k ≠ 0 → k < t → ∀ e : Link4D (N (i + k)),
          siteInfDist e.1 (c (i + k)) + β + b ≤ A * 2 ^ (i + k) →
          X (i + k) e = W (i + k) e := fun k k0 hk ↦
        hX (i + k) (by omega) (by omega) (hcell k k0 hk)
      have hclean : ∀ k < t, ∀ z : Site4D (N (i + k + 1)),
          siteInfDist z (c (i + k + 1)) + β + b + 1 ≤ A * 2 ^ (i + k + 1) →
          ∀ κ κ', cell ρ (X (i + k + 1)) z κ κ' ≤ r := by
        intro k hk z hz κ κ'
        by_cases hk1 : k + 1 = t
        · subst hk1
          exact hcl z hz κ κ'
        · have h3 : ∀ e : Link4D (N (i + k + 1)), siteInfDist e.1 z ≤ 1 →
              X (i + k + 1) e = W (i + k + 1) e := fun e he ↦ by
            have t1 := siteInfDist_triangle e.1 z (c (i + k + 1))
            exact hXW (k + 1) (Nat.succ_ne_zero k) (by omega) e
              (show siteInfDist e.1 (c (i + k + 1)) + β + b ≤ A * 2 ^ (i + k + 1) by omega)
          have h4 : cell ρ (W (i + k + 1)) z κ κ' ≤ r / 2 :=
            hcell (k + 1) (Nat.succ_ne_zero k) (by omega) z
              (show siteInfDist z (c (i + k + 1)) + β ≤ A * 2 ^ (i + k + 1) by omega) κ κ'
          rw [cell_congr h3 κ κ']
          linarith
      have hcalm : Calm Av ρ W X n i t P :=
        calm_of hN hc hno hβ hi₀ (fun _ _ ↦ True) (fun k k0 hk e _ h ↦ hXW k k0 hk e h)
          (fun k hk z _ h ↦ hclean k hk z h) hP (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
          fun k hk y _ ↦ hQ (i + k) (by omega) y
      have h5 := calm_le hN hρ hAv t0 hcalm
      have h6 : ∑ z ∈ cone (fun k ↦ N (i + k)) P t 0, cellEnergyAt ρ (X (i + t)) z ≤ E :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun z hz ↦ mem_region.2 (cone_inside hN hc (by omega) t0 hP hz)) fun _ _ _ ↦
            cellEnergyAt_nonneg _ _ _).trans hE
      have h8 : ∀ k ∈ Finset.range t, linkSum (wide (fun k ↦ N (i + k)) P k)
          (fun e ↦ n (i + k) e ^ 2) ≤ ∑ e : Link4D (N (i + k)), n (i + k) e ^ 2 := fun k _ ↦
        linkSum_le_all (f := fun e ↦ n (i + k) e ^ 2) _ fun _ ↦ sq_nonneg _
      have h9 : ∑ k ∈ Finset.range t, ∑ e : Link4D (N (i + k)), n (i + k) e ^ 2 ≤ ε :=
        (sum_shift_le (F := fun j ↦ ∑ e : Link4D (N j), n j e ^ 2)
          (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hi₀).trans hn
      have h7 := (Finset.sum_le_sum h8).trans h9
      have hC0 : (0 : ℝ) ≤ 2 ^ 66 * (1 + ‖(1 : M)‖ ^ 2) := by positivity
      exact cell_le_of_energy (by linarith)
        ((h5.trans (mul_le_mul_of_nonneg_left (add_le_add h6 h7) hC0)).trans hsmall)
  intro i hi
  exact key (i₀ - i) (by omega) i (by omega)

/-! ## Section 5. The last levels: a small region is forgotten by the squares around it -/

/-- **(5) `calm_level_le`.** A plaquette whose cone meets no repair is at most the mean square of
    the products round the squares of the side `2 ^ t` of the repaired field `t` levels finer, plus
    the noise of the levels between and the terms of the second order. -/
theorem calm_level_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ)
    {Av : (j : ℕ) → FramedAverage G (N j) (N (j + 1))} (hAv : ∀ j, (Av j).Near ρ)
    {W X : (j : ℕ) → Link4D (N j) → G} {n : (j : ℕ) → Link4D (N j) → ℝ} {j t : ℕ} (t0 : t ≠ 0)
    {P : Site4D (N j)} (h : Calm Av ρ W X n j t P) (μ ν : Fin 4) :
    cell ρ (W j) P μ ν ≤ level (fun k ↦ N (j + k)) ρ (fun k ↦ X (j + k)) P t t μ ν +
      ∑ i ∈ Finset.range t, (4 * (1 / 2) ^ i * Real.sqrt
          (linkSum (wide (fun k ↦ N (j + k)) P i) fun e ↦ n (j + i) e ^ 2) +
        131072 * (3 / 4) ^ i * ∑ z ∈ cone (fun k ↦ N (j + k)) P (i + 1) 0,
          cellEnergyAt ρ (X (j + (i + 1))) z) := by
  obtain ⟨Z, hZ⟩ : ∃ Z : (k : ℕ) → Link4D (N (j + k)) → G,
      Z = fun k ↦ if k = 0 then W (j + k) else X (j + k) := ⟨_, rfl⟩
  have Z0 : Z 0 = W j := by
    rw [hZ]
    rfl
  have Zs : ∀ k, k ≠ 0 → Z k = X (j + k) := fun k hk ↦ by
    rw [hZ]
    exact ite_eq_right hk
  have hN' : ∀ k μ, N (j + (k + 1)) μ = 2 * N (j + k) μ := fun k ↦ hN (j + k)
  have hs : ChainSteps (N := fun k ↦ N (j + k)) ρ Z
      (fun k e ↦ max 0 (‖ρ (Z k e) - (Av (j + k)).mean ρ (Z (k + 1)) e‖ -
        spread ρ (Z (k + 1)) e ^ 2)) (fun k ↦ spread ρ (Z (k + 1))) t :=
    chainSteps_of_framed (N := fun k ↦ N (j + k)) hN' hρ (fun k ↦ Av (j + k))
      (fun k ↦ hAv (j + k)) fun _ _ _ ↦ sub_le_iff_le_add.1 (le_max_right _ _)
  have h1 := level_chain (N := fun k ↦ N (j + k)) hN' hs P μ ν 0 t (Nat.zero_add t).le
  simp only [Nat.zero_add] at h1
  have h2 : cell ρ (W j) P μ ν ≤ level (fun k ↦ N (j + k)) ρ Z P 0 0 μ ν := by
    unfold level
    refine Real.le_sqrt_of_sq_le ?_
    rw [pow_zero, one_mul]
    have hP : P ∈ cone (fun k ↦ N (j + k)) P 0 0 := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      change siteInfDist P P + 5 * 2 ^ 0 + 1 ≤ 6 * 2 ^ 0
      rw [siteInfDist_self]
      norm_num
    have k1 := Finset.single_le_sum
      (f := fun y ↦ offOne ρ (squareHol (Z 0) y μ ν (2 ^ 0)) ^ 2) (fun _ _ ↦ sq_nonneg _) hP
    refine le_trans (le_of_eq ?_) k1
    change offOne ρ (squareHol (W j) P μ ν 1) ^ 2 = offOne ρ (squareHol (Z 0) P μ ν (2 ^ 0)) ^ 2
    rw [Z0, pow_zero]
  have h3 : level (fun k ↦ N (j + k)) ρ Z P t t μ ν =
      level (fun k ↦ N (j + k)) ρ (fun k ↦ X (j + k)) P t t μ ν := by
    unfold level squares
    rw [Zs t t0]
  rw [h3] at h1
  refine (h2.trans h1).trans (add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ ?_))
  have hi' := Finset.mem_range.1 hi
  have h4 : noise (fun k ↦ N (j + k))
      (fun k e ↦ max 0 (‖ρ (Z k e) - (Av (j + k)).mean ρ (Z (k + 1)) e‖ -
        spread ρ (Z (k + 1)) e ^ 2)) P i ≤
        linkSum (wide (fun k ↦ N (j + k)) P i) fun e ↦ n (j + i) e ^ 2 := by
    unfold noise linkSum
    refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun κ _ ↦ ?_
    have hw := (Finset.mem_filter.1 hx).2
    obtain ⟨q1, q2⟩ := h i hi' (x, κ) hw
    change max 0 (‖ρ (Z i (x, κ)) - (Av (j + i)).mean ρ (Z (i + 1)) (x, κ)‖ -
      spread ρ (Z (i + 1)) (x, κ) ^ 2) ^ 2 ≤ n (j + i) (x, κ) ^ 2
    have q3 : Z i (x, κ) = W (j + i) (x, κ) := by
      by_cases i0 : i = 0
      · subst i0
        rw [Z0]
        rfl
      · rw [Zs i i0]
        exact q1 i0
    rw [q3, Zs (i + 1) (Nat.succ_ne_zero i)]
    exact excess_sq_le q2
  have h5 : plaqs (fun k ↦ N (j + k)) ρ Z P (i + 1) =
      ∑ z ∈ cone (fun k ↦ N (j + k)) P (i + 1) 0, cellEnergyAt ρ (X (j + (i + 1))) z := by
    unfold plaqs
    rw [Zs (i + 1) (Nat.succ_ne_zero i)]
    rfl
  rw [h5]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) (by positivity)) le_rfl

/-- **(5) `last_levels`.** THE LAST LEVELS. Let the fields of `t` levels be at most `r` in the
    region and nothing be repaired there, and let the field of the finest of them have at most the
    energy `E₂` off the ball of the radius `w₂`. If `4 ‖1‖ (2 w₂ + 1) ^ 4 r / 4 ^ t + E₂ ≤ (r /
    8)²`, and the noise and the terms of the second order are small, every plaquette of the region
    of the coarsest level is at most `r / 2`. -/
theorem last_levels (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ)
    (hc : ∀ j, fineBlock4D (hN j) (c (j + 1)) = c j)
    {Av : (j : ℕ) → FramedAverage G (N j) (N (j + 1))} (hAv : ∀ j, (Av j).Near ρ)
    {W X : (j : ℕ) → Link4D (N j) → G} {n : (j : ℕ) → Link4D (N j) → ℝ}
    {A β b w₀ w₂ m i t : ℕ} {r E₂ E₃ ε : ℝ} (hr : 0 ≤ r) {Q : (j : ℕ) → Site4D (N j) → Prop}
    (hno : NoiseWhereClean Av ρ W X n c A β w₀ m r Q)
    (hQ : ∀ k < t, ∀ y : Site4D (N (i + k)), Q (i + k) y) (hβ : b + w₀ + 9 ≤ β) (t0 : t ≠ 0)
    (ht : i + t ≤ m)
    (hXW : ∀ k, k ≠ 0 → k < t → ∀ e : Link4D (N (i + k)),
      siteInfDist e.1 (c (i + k)) + β + b ≤ A * 2 ^ (i + k) → X (i + k) e = W (i + k) e)
    (hcl : ∀ k, k ≠ 0 → k ≤ t → ∀ z : Site4D (N (i + k)),
      siteInfDist z (c (i + k)) + (β + b + 1) ≤ A * 2 ^ (i + k) →
      ∀ κ κ', cell ρ (X (i + k)) z κ κ' ≤ r)
    (hE : ∀ k, k ≠ 0 → k ≤ t →
      ∑ z ∈ region c A (β + b + 1) (i + k), cellEnergyAt ρ (X (i + k)) z ≤ E₃)
    (hoff : ∑ z ∈ offBall c A (β + b + 1) w₂ (i + t), cellEnergyAt ρ (X (i + t)) z ≤ E₂)
    (hw₂ : w₂ + (β + b + 1) ≤ A * 2 ^ (i + t))
    (hn : ∑ j ∈ Finset.range m, ∑ e : Link4D (N j), n j e ^ 2 ≤ ε)
    (h1 : 4 * ‖(1 : M)‖ * ((2 * (w₂ : ℝ) + 1) ^ 4 * r) * (1 / 4) ^ t + E₂ ≤ (r / 8) ^ 2)
    (h2 : Real.sqrt ε ≤ r / 64) (h3 : 524288 * E₃ ≤ r / 4) {P : Site4D (N i)}
    (hP : siteInfDist P (c i) + β ≤ A * 2 ^ i) (μ ν : Fin 4) : cell ρ (W i) P μ ν ≤ r / 2 := by
  have hcalm : Calm Av ρ W X n i t P :=
    calm_of hN hc hno hβ ht (fun _ _ ↦ True) (fun k k0 hk e _ h ↦ hXW k k0 hk e h)
      (fun k hk z _ h ↦ hcl (k + 1) (Nat.succ_ne_zero k) hk z
        (show siteInfDist z (c (i + k + 1)) + (β + b + 1) ≤ A * 2 ^ (i + k + 1) by omega)) hP
      (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) fun k hk y _ ↦ hQ k hk y
  have h4 := calm_level_le hN hρ hAv t0 hcalm μ ν
  have h5 : level (fun k ↦ N (i + k)) ρ (fun k ↦ X (i + k)) P t t μ ν ≤ r / 8 := by
    obtain ⟨S, hS⟩ : ∃ S : Finset (Site4D (N (i + t))),
        S = Finset.univ.filter fun z ↦ siteInfDist (c (i + t)) z ≤ w₂ := ⟨_, rfl⟩
    have hmem : ∀ z, z ∈ S ↔ siteInfDist z (c (i + t)) ≤ w₂ := fun z ↦ by
      rw [hS, Finset.mem_filter, siteInfDist_symm]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ z, h⟩⟩
    have a1 : ∑ z ∈ S, cell ρ (X (i + t)) z μ ν ≤ (2 * (w₂ : ℝ) + 1) ^ 4 * r := by
      have b1 : ∀ z ∈ S, cell ρ (X (i + t)) z μ ν ≤ r := fun z hz ↦ by
        have b0 := (hmem z).1 hz
        exact hcl t t0 le_rfl z (by omega) μ ν
      refine (Finset.sum_le_card_nsmul S _ r b1).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hr
      have b2 := card_ball_siteInfDist_le (c (i + t)) w₂
      rw [← hS] at b2
      exact_mod_cast b2
    have a2 : ∑ z ∈ (cone (fun k ↦ N (i + k)) P t 0).filter (fun z ↦ z ∉ S),
        cell ρ (X (i + t)) z μ ν ^ 2 ≤ E₂ := by
      refine le_trans ?_ hoff
      refine le_trans (Finset.sum_le_sum fun z _ ↦ ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun _ _ _ ↦
          cellEnergyAt_nonneg _ _ _)
      · exact (Finset.single_le_sum (f := fun κ' ↦ cell ρ (X (i + t)) z μ κ' ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ν)).trans
            (Finset.single_le_sum (f := fun κ ↦ ∑ κ' : Fin 4, cell ρ (X (i + t)) z κ κ' ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ μ))
      · obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
        refine mem_offBall.2 ⟨Nat.lt_of_not_le fun h ↦ hz2 ((hmem z).2 h), ?_⟩
        exact cone_inside hN hc (by omega) t0 hP hz1
    have a3 := level_sq_le (N := fun k ↦ N (i + k)) hρ (fun k ↦ X (i + k)) P t t μ ν a1 a2
    have a4 := Real.le_sqrt_of_sq_le (a3.trans h1)
    have a5 : 0 ≤ r / 8 := by linarith
    rwa [Real.sqrt_sq a5] at a4
  have e1 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have h6 : ∀ k ∈ Finset.range t, 4 * (1 / 2 : ℝ) ^ k * Real.sqrt
      (linkSum (wide (fun k ↦ N (i + k)) P k) fun e ↦ n (i + k) e ^ 2) +
        131072 * (3 / 4) ^ k * ∑ z ∈ cone (fun k ↦ N (i + k)) P (k + 1) 0,
          cellEnergyAt ρ (X (i + (k + 1))) z ≤
      4 * Real.sqrt ε * (1 / 2) ^ k + 131072 * E₃ * (3 / 4) ^ k := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have a1 : linkSum (wide (fun k ↦ N (i + k)) P k) (fun e ↦ n (i + k) e ^ 2) ≤ ε :=
      ((linkSum_le_all (f := fun e ↦ n (i + k) e ^ 2) _ fun _ ↦ sq_nonneg _).trans
        (Finset.single_le_sum (f := fun j ↦ ∑ e : Link4D (N j), n j e ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_range.2 (by omega : i + k < m)))).trans hn
    have a2 := Real.sqrt_le_sqrt a1
    have a3 : ∑ z ∈ cone (fun k ↦ N (i + k)) P (k + 1) 0,
        cellEnergyAt ρ (X (i + (k + 1))) z ≤ E₃ :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun z hz ↦ mem_region.2 (cone_inside hN hc (by omega) (Nat.succ_ne_zero k) hP hz))
          fun _ _ _ ↦ cellEnergyAt_nonneg _ _ _).trans (hE (k + 1) (Nat.succ_ne_zero k) hk')
    have p1 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    have p2 : (0 : ℝ) ≤ (3 / 4) ^ k := by positivity
    have q1 := mul_le_mul_of_nonneg_left a2 p1
    have q2 := mul_le_mul_of_nonneg_left a3 p2
    linarith
  have h7 := Finset.sum_le_sum h6
  have h8 : ∑ k ∈ Finset.range t, (4 * Real.sqrt ε * (1 / 2 : ℝ) ^ k +
      131072 * E₃ * (3 / 4) ^ k) = 4 * Real.sqrt ε * ∑ k ∈ Finset.range t, (1 / 2 : ℝ) ^ k +
        131072 * E₃ * ∑ k ∈ Finset.range t, (3 / 4 : ℝ) ^ k := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have h9 := h4.trans (add_le_add h5 h7)
  rw [h8] at h9
  have e2 : 0 ≤ E₃ :=
    (Finset.sum_nonneg fun _ _ ↦ cellEnergyAt_nonneg _ _ _).trans (hE t t0 le_rfl)
  have q1 := mul_le_mul_of_nonneg_left (sum_half_le t) e1
  have q2 := mul_le_mul_of_nonneg_left (sum_three_quarters_le t) e2
  linarith

/-! ## Section 6. The rule of the repairs, and the theorem -/

/-- **(6) `RepairRule`.** WHAT IS ASKED OF THE REPAIR OF ONE FIELD `U` INTO `U'`. A link is changed
    only within `s + 1` of a plaquette above `r / 2`. If the plaquettes above `r' / 2` within `R` of
    a site lie within `ρ₀` of it, `2 ρ₀ ≤ q` and `ρ₀ + q ≤ R`, then either no link of the region is
    changed, and for `2 ρ₀ ≤ s` no plaquette of the region is above `r`; or every plaquette of the
    region is at most `rc` after the repair. -/
structure RepairRule {N₀ : Fin 4 → ℕ} {G M : Type*} [Group G] [NormedRing M] (ρ : G →* M)
    (s q : ℕ) (r r' rc : ℝ) (U U' : Link4D N₀ → G) : Prop where
  far : ∀ e : Link4D N₀, (∀ z, siteInfDist z e.1 ≤ s + 1 → ∀ κ κ', cell ρ U z κ κ' ≤ r / 2) →
    U' e = U e
  split : ∀ (c₀ : Site4D N₀) (ρ₀ R : ℕ), 2 * ρ₀ ≤ q → ρ₀ + q ≤ R →
    (∀ z, siteInfDist z c₀ ≤ R → ρ₀ < siteInfDist z c₀ → ∀ κ κ', cell ρ U z κ κ' ≤ r' / 2) →
    ((∀ e : Link4D N₀, siteInfDist e.1 c₀ + (s + 1) ≤ R → U' e = U e) ∧
      (2 * ρ₀ ≤ s → ∀ z, siteInfDist z c₀ ≤ R → ∀ κ κ', cell ρ U z κ κ' ≤ r)) ∨
      ∀ z, siteInfDist z c₀ ≤ R → ∀ κ κ', cell ρ U' z κ κ' ≤ rc

/-- The number of root 2904 for a set of sites, `x` the norm of the unit. -/
def coneNum (x : ℝ) : ℝ := 13 ^ 4 * (2 ^ 66 * (1 + x ^ 2))

/-- **(6) `HealingNumbers`.** The inequalities between the thresholds `r`, `r'`, the bound `rc`
    after a repair, the number `ε` that bounds the energy off the hole and the noise, and the number
    `k₁` of the last levels. None of them reads the number of the levels or the size of the hole. -/
structure HealingNumbers (x : ℝ) (s w₀ k₁ : ℕ) (r r' rc ε : ℝ) : Prop where
  pos : 0 < r
  low : 0 ≤ r'
  low_le : r' ≤ r
  rc_le : rc ≤ r
  off : coneNum x * (coneNum x * (ε + ε) + ε) ≤ (r' / 2) ^ 2
  clean : 2 ^ 66 * (1 + x ^ 2) * (coneNum x * (ε + ε) +
    (2 * ((2 * s + w₀ + 12 : ℕ) : ℝ) + 1) ^ 4 * (16 * rc ^ 2) + ε) ≤ (r / 2) ^ 2
  top : 4 * x * ((2 * ((w₀ + 9 : ℕ) : ℝ) + 1) ^ 4 * r) * (1 / 4) ^ k₁ +
    coneNum x * (coneNum x * (ε + ε) + ε) ≤ (r / 8) ^ 2
  noise : Real.sqrt ε ≤ r / 64
  second : 524288 * (coneNum x * (coneNum x * (ε + ε) + ε) +
    (2 * ((w₀ + 9 : ℕ) : ℝ) + 1) ^ 4 * (16 * r ^ 2)) ≤ r / 4

/-- **(6) `NoiseNeeded`.** THE PLACES WHERE THE THEOREM READS THE NOISE of the level `j`: off the
    ball whose radius is halved in every step down to `w + 1`; anywhere at the last `t₀` levels; and
    anywhere at the levels coarser than a level whose repaired field is clean at `rc` in the region.
    In the ball at the finer levels nothing is asked. -/
def NoiseNeeded (ρ : G →* M) (X : (j : ℕ) → Link4D (N j) → G) (c : (j : ℕ) → Site4D (N j))
    (A β n₀ m w t₀ : ℕ) (rc : ℝ) (j : ℕ) (y : Site4D (N j)) : Prop :=
  radius n₀ m w j ≤ siteInfDist y (c j) ∨ j < t₀ ∨
    ∃ i, j < i ∧ n₀ + i ≤ m ∧ ∀ z : Site4D (N i), siteInfDist z (c i) + β ≤ A * 2 ^ i →
      ∀ κ κ', cell ρ (X i) z κ κ' ≤ rc

/-- **(6) `healed`.** ANY FIELD IN A BALL IS FORGOTTEN BY A CHAIN OF STEPS THAT REPAIR FIRST. Boxes
    of `m` levels, the level `0` the coarsest; `W j` the drawn fields, `X j` the repaired ones
    (`RepairRule`), `W j` near an average of `X (j + 1)` over paths with one frame at every site.
    Let the energy of the finest field in the region off the ball of the radius `2 ^ n₀` be at most
    `ε`, and let the squares of the noises at the places of `NoiseNeeded` where the finer field is
    clean add up to at most `ε`. If
    `n₀ + n₁ + k₁ ≤ m`, every plaquette of the region of the level `0` is at most `r / 2`. Nothing
    is asked of the finest field in the ball. -/
theorem healed (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ)
    (hc : ∀ j, fineBlock4D (hN j) (c (j + 1)) = c j)
    {Av : (j : ℕ) → FramedAverage G (N j) (N (j + 1))} (hAv : ∀ j, (Av j).Near ρ)
    {W X : (j : ℕ) → Link4D (N j) → G} {n : (j : ℕ) → Link4D (N j) → ℝ}
    {s q w₀ A β n₀ n₁ k₁ m : ℕ} {r r' rc ε : ℝ} (hs : 2 * w₀ + 18 ≤ s)
    (hq : 2 * (s + w₀ + 10) ≤ q) (hβ : s + w₀ + 10 ≤ β) (hA : β + (s + w₀ + 10) + q ≤ 2 * A)
    (hn₁ : s + w₀ + 10 ≤ 2 ^ n₁) (hk₁ : k₁ ≠ 0) (hm : n₀ + n₁ + k₁ ≤ m)
    (hnum : HealingNumbers ‖(1 : M)‖ s w₀ k₁ r r' rc ε)
    (hR : ∀ j, j ≠ 0 → j ≤ m → RepairRule ρ s q r r' rc (W j) (X j))
    (hno : NoiseWhereClean Av ρ W X n c A β w₀ m r
      (NoiseNeeded ρ X c A β n₀ m (s + w₀ + 9) (n₁ + k₁) rc))
    (hn : ∑ j ∈ Finset.range m, ∑ e : Link4D (N j), n j e ^ 2 ≤ ε)
    (hE : ∑ z ∈ offBall c A β (2 ^ n₀) m, cellEnergyAt ρ (W m) z ≤ ε) {P : Site4D (N 0)}
    (hP : siteInfDist P (c 0) + β ≤ A) (μ ν : Fin 4) : cell ρ (W 0) P μ ν ≤ r / 2 := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = coneNum ‖(1 : M)‖ := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by
    rw [hC]
    unfold coneNum
    nlinarith [sq_nonneg ‖(1 : M)‖]
  have hC' : 13 ^ 4 * (2 ^ 66 * (1 + ‖(1 : M)‖ ^ 2)) = C := hC.symm
  have hε : 0 ≤ ε :=
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hn
  have hr := hnum.pos
  have hr' := hnum.low
  have hrr := hnum.low_le
  have num1 := hnum.off
  have num2 := hnum.clean
  have num3 := hnum.top
  have num4 := hnum.second
  rw [← hC] at num1 num2 num3 num4
  have hC0 : 0 ≤ C := by linarith
  have hE0 : C * (ε + ε) ≤ (r' / 2) ^ 2 := by
    have h0 : 0 ≤ C * (ε + ε) + ε := by positivity
    have h1 := mul_le_mul_of_nonneg_right hC1 h0
    linarith
  have hsq : (r' / 2) ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hreg : ∀ i, i ≠ 0 → β + (s + w₀ + 10) + q ≤ A * 2 ^ i := fun i hi ↦ by
    have h1 : A * 2 ≤ A * 2 ^ i := Nat.mul_le_mul_left A (two_le_pow hi)
    omega
  -- the hole shrinks to a fixed size
  have g1 : ∀ i ≤ m, ∑ z ∈ offBall c A β (radius n₀ m (s + w₀ + 9) i) i,
      cellEnergyAt ρ (W i) z ≤ C * (ε + ε) := by
    rw [← hC']
    refine off_hole hN hρ hc hAv (b := s + 1) (b' := s + 1) hr.le hno
      (fun j _ y hy ↦ Or.inl hy) (by omega) (by omega) le_rfl
      (fun i i0 him hz e h1 h2 ↦ ?_) hn ?_ ?_
    · refine (hR i i0 him).far e fun z hz' κ κ' ↦ hz z ?_ ?_ κ κ'
      · have t1 := siteInfDist_triangle e.1 z (c i)
        rw [siteInfDist_symm e.1 z] at t1
        omega
      · have t1 := siteInfDist_triangle z e.1 (c i)
        omega
    · refine (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun _ _ _ ↦
        cellEnergyAt_nonneg _ _ _).trans hE
      obtain ⟨h1, h2⟩ := mem_offBall.1 hz
      rw [radius_top] at h1
      exact mem_offBall.2 ⟨by omega, h2⟩
    · rw [hC']
      exact hE0.trans hsq
  have g2 : ∀ i, n₀ + i ≤ m → ∀ z : Site4D (N i), s + w₀ + 10 < siteInfDist z (c i) →
      siteInfDist z (c i) + β ≤ A * 2 ^ i → ∀ κ κ', cell ρ (W i) z κ κ' ≤ r' / 2 := by
    intro i hi z h1 h2 κ κ'
    have h3 := g1 i (by omega)
    rw [radius_small hi] at h3
    exact cell_le_of_offBall (by linarith) (h3.trans hE0) h1 h2 κ κ'
  have hfar : ∀ i, i ≠ 0 → n₀ + i ≤ m → ∀ e : Link4D (N i),
      s + w₀ + 10 + (s + 1) < siteInfDist e.1 (c i) →
      siteInfDist e.1 (c i) + β + (s + 1) ≤ A * 2 ^ i → X i e = W i e := by
    intro i i0 hi e h1 h2
    refine (hR i i0 (by omega)).far e fun z hz κ κ' ↦ (g2 i hi z ?_ ?_ κ κ').trans (by linarith)
    · have t1 := siteInfDist_triangle e.1 z (c i)
      rw [siteInfDist_symm e.1 z] at t1
      omega
    · have t1 := siteInfDist_triangle z e.1 (c i)
      omega
  by_cases hcase : ∃ i, i ≠ 0 ∧ n₀ + i ≤ m ∧ ∀ z : Site4D (N i),
      siteInfDist z (c i) + β ≤ A * 2 ^ i → ∀ κ κ', cell ρ (X i) z κ κ' ≤ rc
  · -- a level is clean after its repair
    obtain ⟨i, i0, him, hcl⟩ := hcase
    have e1 : ∑ z ∈ region c A (β + (s + 1) + 1) i, cellEnergyAt ρ (X i) z ≤
        C * (ε + ε) + (2 * ((2 * s + w₀ + 12 : ℕ) : ℝ) + 1) ^ 4 * (16 * rc ^ 2) := by
      refine sum_split_le _ (by positivity) (fun z hz ↦ cellEnergyAt_le (hcl z ?_)) ?_
      · have h1 := mem_region.1 hz
        omega
      · have h3 := g1 i (by omega)
        rw [radius_small him] at h3
        refine le_trans ?_ h3
        have e2 : ∀ z ∈ offBall c A (β + (s + 1) + 1) (2 * s + w₀ + 12) i,
            cellEnergyAt ρ (X i) z = cellEnergyAt ρ (W i) z := fun z hz ↦ by
          obtain ⟨h1, h2⟩ := mem_offBall.1 hz
          refine cellEnergyAt_congr fun e he ↦ hfar i i0 him e ?_ ?_
          · have t1 := siteInfDist_triangle z e.1 (c i)
            rw [siteInfDist_symm z e.1] at t1
            omega
          · have t1 := siteInfDist_triangle e.1 z (c i)
            omega
        rw [Finset.sum_congr rfl e2]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun _ _ _ ↦
          cellEnergyAt_nonneg _ _ _
        obtain ⟨h1, h2⟩ := mem_offBall.1 hz
        exact mem_offBall.2 ⟨by omega, by omega⟩
    refine below_clean hN hρ hc hAv (b := s + 1) hr.le hno
      (fun j hj y ↦ Or.inr (Or.inr ⟨i, hj, him, hcl⟩)) (by omega) (by omega : i ≤ m)
      (fun j j0 hj hz e he ↦ ?_) (fun z hz κ κ' ↦ (hcl z (by omega) κ κ').trans hnum.rc_le) e1 hn
      num2 0 (Nat.pos_of_ne_zero i0) P (by rwa [pow_zero, mul_one]) μ ν
    refine (hR j j0 (by omega)).far e fun z hz' κ κ' ↦ hz z ?_ κ κ'
    have t1 := siteInfDist_triangle z e.1 (c j)
    omega
  · -- no level is repaired near the hole
    have hsplit : ∀ i, i ≠ 0 → n₀ + i ≤ m → ∀ ρ₀, ρ₀ ≤ s + w₀ + 10 →
        (∀ z : Site4D (N i), ρ₀ < siteInfDist z (c i) → siteInfDist z (c i) + β ≤ A * 2 ^ i →
          ∀ κ κ', cell ρ (W i) z κ κ' ≤ r' / 2) →
        (∀ e : Link4D (N i), siteInfDist e.1 (c i) + β + (s + 1) ≤ A * 2 ^ i → X i e = W i e) ∧
          (2 * ρ₀ ≤ s → ∀ z : Site4D (N i), siteInfDist z (c i) + β ≤ A * 2 ^ i →
            ∀ κ κ', cell ρ (W i) z κ κ' ≤ r) := by
      intro i i0 hi ρ₀ hρ₀ hoff
      have h0 := hreg i i0
      rcases (hR i i0 (by omega)).split (c i) ρ₀ (A * 2 ^ i - β) (by omega) (by omega)
        (fun z h1 h2 ↦ hoff z h2 (by omega)) with ⟨h1, h2⟩ | h1
      · exact ⟨fun e he ↦ h1 e (by omega), fun h3 z hz ↦ h2 h3 z (by omega)⟩
      · exact (hcase ⟨i, i0, hi, fun z hz ↦ h1 z (by omega)⟩).elim
    obtain ⟨T, hT⟩ : ∃ T, T = n₁ + k₁ := ⟨_, rfl⟩
    have g3 : ∀ i ≤ T, ∑ z ∈ offBall c A β (radius n₁ T (w₀ + 8) i) i,
        cellEnergyAt ρ (W i) z ≤ C * (C * (ε + ε) + ε) := by
      have s1 : ∑ z ∈ offBall c A β (radius n₁ T (w₀ + 8) T) T, cellEnergyAt ρ (W T) z ≤
          C * (ε + ε) := by
        have h3 := g1 T (by omega)
        rw [radius_small (by omega : n₀ + T ≤ m)] at h3
        refine (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun _ _ _ ↦
          cellEnergyAt_nonneg _ _ _).trans h3
        obtain ⟨h1, h2⟩ := mem_offBall.1 hz
        rw [radius_top] at h1
        exact mem_offBall.2 ⟨by omega, h2⟩
      have s2 : 13 ^ 4 * (2 ^ 66 * (1 + ‖(1 : M)‖ ^ 2)) * (C * (ε + ε) + ε) ≤ (r / 2) ^ 2 := by
        rw [hC']
        exact num1.trans hsq
      have h0 := off_hole hN hρ hc hAv (W := W) (X := X) (b := s + 1) (b' := 0) (w := w₀ + 8)
        (n₀ := n₁) (T := T) (ε₀ := C * (ε + ε)) hr.le hno
        (fun j hj y _ ↦ Or.inr (Or.inl (hj.trans_eq hT))) (by omega) (by omega) (by omega)
        (fun i i0 hiT _ e _ h2 ↦
          (hsplit i i0 (by omega) (s + w₀ + 10) le_rfl (g2 i (by omega))).1 e h2) hn s1 s2
      rwa [hC'] at h0
    have g4 : ∀ i, n₁ + i ≤ T → ∑ z ∈ offBall c A β (w₀ + 9) i, cellEnergyAt ρ (W i) z ≤
        C * (C * (ε + ε) + ε) := fun i hi ↦ by
      have h := g3 i (by omega)
      rw [radius_small hi] at h
      exact h
    have g5 : ∀ i, i ≠ 0 → n₁ + i ≤ T →
        (∀ e : Link4D (N i), siteInfDist e.1 (c i) + β + (s + 1) ≤ A * 2 ^ i → X i e = W i e) ∧
          ∀ z : Site4D (N i), siteInfDist z (c i) + β ≤ A * 2 ^ i →
            ∀ κ κ', cell ρ (W i) z κ κ' ≤ r := fun i i0 hi ↦ by
      have h := hsplit i i0 (by omega) (w₀ + 9) (by omega) fun z h1 h2 ↦
        cell_le_of_offBall (by linarith) ((g4 i hi).trans num1) h1 h2
      exact ⟨h.1, h.2 (by omega)⟩
    have g6 : ∀ i, i ≠ 0 → n₁ + i ≤ T → ∀ z : Site4D (N i),
        siteInfDist z (c i) + (β + (s + 1) + 1) ≤ A * 2 ^ i →
        ∀ e : Link4D (N i), siteInfDist e.1 z ≤ 1 → X i e = W i e := fun i i0 hi z hz e he ↦ by
      have t1 := siteInfDist_triangle e.1 z (c i)
      exact (g5 i i0 hi).1 e (by omega)
    have g7 : ∀ i, i ≠ 0 → n₁ + i ≤ T →
        ∑ z ∈ offBall c A (β + (s + 1) + 1) (w₀ + 9) i, cellEnergyAt ρ (X i) z ≤
          C * (C * (ε + ε) + ε) := fun i i0 hi ↦ by
      refine le_trans ?_ (g4 i hi)
      have e2 : ∀ z ∈ offBall c A (β + (s + 1) + 1) (w₀ + 9) i,
          cellEnergyAt ρ (X i) z = cellEnergyAt ρ (W i) z := fun z hz ↦
        cellEnergyAt_congr (g6 i i0 hi z (mem_offBall.1 hz).2)
      rw [Finset.sum_congr rfl e2]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun _ _ _ ↦
        cellEnergyAt_nonneg _ _ _
      obtain ⟨h1, h2⟩ := mem_offBall.1 hz
      exact mem_offBall.2 ⟨h1, by omega⟩
    have g8 : ∀ i, i ≠ 0 → n₁ + i ≤ T → ∀ z : Site4D (N i),
        siteInfDist z (c i) + (β + (s + 1) + 1) ≤ A * 2 ^ i →
        ∀ κ κ', cell ρ (X i) z κ κ' ≤ r := fun i i0 hi z hz κ κ' ↦ by
      rw [cell_congr (g6 i i0 hi z hz) κ κ']
      exact (g5 i i0 hi).2 z (by omega) κ κ'
    have h9 := hreg (0 + k₁) (by omega)
    exact last_levels hN hρ hc hAv (b := s + 1) (w₂ := w₀ + 9) (i := 0) (t := k₁)
      (E₂ := C * (C * (ε + ε) + ε)) (E₃ := C * (C * (ε + ε) + ε) +
        (2 * ((w₀ + 9 : ℕ) : ℝ) + 1) ^ 4 * (16 * r ^ 2)) hr.le hno
      (fun k hk y ↦ Or.inr (Or.inl (by omega))) (by omega) hk₁ (by omega)
      (fun k k0 hk ↦ (g5 (0 + k) (by omega) (by omega)).1)
      (fun k k0 hk ↦ g8 (0 + k) (by omega) (by omega))
      (fun k k0 hk ↦ sum_split_le _ (by positivity)
        (fun z hz ↦ cellEnergyAt_le (g8 (0 + k) (by omega) (by omega) z (mem_region.1 hz)))
          (g7 (0 + k) (by omega) (by omega)))
      (g7 (0 + k₁) (by omega) (by omega)) (by omega) hn num3 hnum.noise num4
      (by rwa [pow_zero, mul_one]) μ ν

end Healing

/-! ## Section 7. The numbers exist -/

/-- The share of the lower threshold: a number `θ` whose multiple `L θ` is small against `B`. -/
theorem exists_share {B L : ℝ} (hB : 0 ≤ B) (hL : 1 ≤ L) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ L * θ ≤ 1 ∧ B * (16 * (L * θ) ^ 2) ≤ 1 / 8 := by
  have hd : 0 < 1 + 128 * B := by linarith only [hB]
  have hL0 : 0 < L := by linarith only [hL]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / (1 + 128 * B) := ⟨_, rfl⟩
  have u0 : 0 < u := by
    rw [hu]
    exact one_div_pos.2 hd
  have u1 : u * (1 + 128 * B) = 1 := by
    rw [hu, one_div, inv_mul_cancel₀ hd.ne']
  have u2 : u ≤ 1 := by nlinarith only [mul_nonneg u0.le hB, u1]
  have u3 : B * (16 * u ^ 2) ≤ 1 / 8 := by
    have h1 : 128 * B * u = 1 - u := by linarith only [u1]
    calc B * (16 * u ^ 2) = 128 * B * u * u / 8 := by ring
      _ = (1 - u) * u / 8 := by rw [h1]
      _ ≤ 1 / 8 := by nlinarith only [sq_nonneg u, u2]
  have e : L * (u / L) = u := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hL0.ne']
  refine ⟨u / L, div_pos u0 hL0, (div_le_self u0.le hL).trans u2, ?_, ?_⟩
  · rw [e]
    exact u2
  · rw [e]
    exact u3

/-- The share of the energies: a number `η` with `2 ^ 23 C (2 C + 1) η = θ ^ 2`. -/
theorem exists_energy_share {C θ : ℝ} (hC : 1 ≤ C) (h0 : 0 < θ) (h1 : θ ^ 2 ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ 8388608 * η ≤ 1 ∧ 8388608 * (C * (2 * C + 1) * η) = θ ^ 2 := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = C * (2 * C + 1) := ⟨_, rfl⟩
  have d1 : 1 ≤ D := by
    rw [hD]
    nlinarith only [hC, mul_nonneg (sub_nonneg.2 hC) (sub_nonneg.2 hC)]
  have d0 : 0 < 8388608 * D := by linarith only [d1]
  have e0 : 0 < θ ^ 2 / (8388608 * D) := div_pos (pow_pos h0 2) d0
  have e1 : 8388608 * D * (θ ^ 2 / (8388608 * D)) = θ ^ 2 := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ d0.ne']
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = θ ^ 2 / (8388608 * D) := ⟨_, rfl⟩
  rw [← hη] at e0 e1
  rw [← hD]
  refine ⟨η, e0, ?_, by linarith only [e1]⟩
  nlinarith only [mul_nonneg (sub_nonneg.2 d1) e0.le, e1, h1]

/-- The number of the last levels: a power of `1 / 4` against any factor. -/
theorem exists_last_power {y r : ℝ} (hy : 0 ≤ y) (hr : 0 < r) :
    ∃ k : ℕ, y * (1 / 4) ^ (k + 1) ≤ r / 128 := by
  have y1 : 0 < y + 1 := by linarith only [hy]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (div_pos hr (by norm_num : (0 : ℝ) < 128)) y1)
    (by norm_num : (1 / 4 : ℝ) < 1)
  have h0 : (0 : ℝ) ≤ (1 / 4) ^ k := by positivity
  have h1 : (1 / 4 : ℝ) ^ k * (y + 1) ≤ r / 128 := (le_div_iff₀ y1).1 hk.le
  refine ⟨k, ?_⟩
  rw [pow_succ]
  linarith only [h1, h0, mul_nonneg hy h0]

/-- The energy off the hole with its factors is a small part of the square of the threshold. -/
theorem healing_energy {C θ η : ℝ} (h : 8388608 * (C * (2 * C + 1) * η) = θ ^ 2) (h1 : θ ^ 2 ≤ 1)
    (r : ℝ) : 8388608 * (C * (C * (η * r ^ 2 + η * r ^ 2) + η * r ^ 2)) ≤ r ^ 2 := by
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg r)
  calc 8388608 * (C * (C * (η * r ^ 2 + η * r ^ 2) + η * r ^ 2)) =
        8388608 * (C * (2 * C + 1) * η) * r ^ 2 := by ring
    _ = θ ^ 2 * r ^ 2 := by rw [h]
    _ ≤ 1 * r ^ 2 := h2
    _ = r ^ 2 := one_mul _

/-- The energy off the hole against the lower threshold. -/
theorem healing_off {C θ η r : ℝ} (h : 8388608 * (C * (2 * C + 1) * η) = θ ^ 2) :
    C * (C * (η * r ^ 2 + η * r ^ 2) + η * r ^ 2) ≤ (θ * r / 2) ^ 2 := by
  have h1 : 8388608 * (C * (C * (η * r ^ 2 + η * r ^ 2) + η * r ^ 2)) = θ ^ 2 * r ^ 2 := by
    rw [← h]
    ring
  have h0 : 0 ≤ θ ^ 2 * r ^ 2 := mul_nonneg (sq_nonneg θ) (sq_nonneg r)
  have e : (θ * r / 2) ^ 2 = θ ^ 2 * r ^ 2 / 4 := by ring
  rw [e, ← h1]
  rw [← h1] at h0
  linarith only [h0]

/-- The energy of a repaired ball against the threshold. -/
theorem healing_clean {C₁ C K L θ η r : ℝ} (h₁ : C₁ ≤ C) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hs : C₁ * K * (16 * (L * θ) ^ 2) ≤ 1 / 8)
    (hE : 8388608 * (C * (C * (η * r ^ 2 + η * r ^ 2) + η * r ^ 2)) ≤ r ^ 2) :
    C₁ * (C * (η * r ^ 2 + η * r ^ 2) + K * (16 * (L * (θ * r)) ^ 2) + η * r ^ 2) ≤
      (r / 2) ^ 2 := by
  have h2 : C₁ * (C * (η * r ^ 2 + η * r ^ 2) + η * r ^ 2) ≤
      C * (C * (η * r ^ 2 + η * r ^ 2) + η * r ^ 2) :=
    mul_le_mul_of_nonneg_right h₁ (by positivity)
  have h3 := mul_le_mul_of_nonneg_right hs (sq_nonneg r)
  have e : (r / 2) ^ 2 = r ^ 2 / 4 := by ring
  calc C₁ * (C * (η * r ^ 2 + η * r ^ 2) + K * (16 * (L * (θ * r)) ^ 2) + η * r ^ 2) =
        C₁ * (C * (η * r ^ 2 + η * r ^ 2) + η * r ^ 2) +
          C₁ * K * (16 * (L * θ) ^ 2) * r ^ 2 := by ring
    _ ≤ C * (C * (η * r ^ 2 + η * r ^ 2) + η * r ^ 2) + 1 / 8 * r ^ 2 := add_le_add h2 h3
    _ ≤ (r / 2) ^ 2 := by
      rw [e]
      linarith only [hE, sq_nonneg r]

/-- The squares of the last levels against the threshold. -/
theorem healing_top {x K P E r : ℝ} (hr : 0 ≤ r) (hP : 4 * x * K * P ≤ r / 128)
    (hE : 8388608 * E ≤ r ^ 2) : 4 * x * (K * r) * P + E ≤ (r / 8) ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_right hP hr
  have e : 4 * x * (K * r) * P = 4 * x * K * P * r := by ring
  have e' : (r / 8) ^ 2 = r ^ 2 / 64 := by ring
  have e'' : r / 128 * r = r ^ 2 / 128 := by ring
  rw [e, e']
  rw [e''] at h1
  linarith only [h1, hE, sq_nonneg r]

/-- The noise against the threshold. -/
theorem healing_noise {η r : ℝ} (hr : 0 ≤ r) (hη : 8388608 * η ≤ 1) :
    Real.sqrt (η * r ^ 2) ≤ r / 64 := by
  refine Real.sqrt_le_iff.2 ⟨div_nonneg hr (by norm_num), ?_⟩
  have h := mul_le_mul_of_nonneg_right hη (sq_nonneg r)
  have e : (r / 64) ^ 2 = r ^ 2 / 4096 := by ring
  rw [e]
  linarith only [h, sq_nonneg r]

/-- The second order against the threshold, for a threshold below a number. -/
theorem healing_second {K E r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1) (hK : r * (67108864 * K) ≤ 1)
    (hE : 8388608 * E ≤ r ^ 2) : 524288 * (E + K * (16 * r ^ 2)) ≤ r / 4 := by
  have h2 := mul_le_mul_of_nonneg_left hK hr
  have h3 := mul_le_mul_of_nonneg_left h1 hr
  linarith only [h2, h3, hE, hr]

/-- A number whose multiple is at most one is at most one. -/
theorem le_one_of_mul_le {K r : ℝ} (hK : 1 ≤ K) (hr : 0 ≤ r) (h : r * (67108864 * K) ≤ 1) :
    r ≤ 1 := by
  linarith only [mul_nonneg hr (sub_nonneg.2 hK), h, hr]

/-- **(7) `exists_healingNumbers`.** For every threshold `r` below a number there are `r'`, `ε` and
    `k₁` with the inequalities of `HealingNumbers`, `rc = L r'` for any factor `L ≥ 1`. -/
theorem exists_healingNumbers {x L : ℝ} (hx : 0 ≤ x) (hL : 1 ≤ L) (s w₀ : ℕ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ (r' ε : ℝ) (k₁ : ℕ), 0 < r' ∧ 0 < ε ∧ k₁ ≠ 0 ∧
      HealingNumbers x s w₀ k₁ r r' (L * r') ε := by
  have x2 : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
  have c0 : (1 : ℝ) ≤ 2 ^ 66 * (1 + x ^ 2) := by linarith only [x2]
  have c1 : 2 ^ 66 * (1 + x ^ 2) ≤ coneNum x := by
    unfold coneNum
    linarith only [c0]
  have c2 : 1 ≤ coneNum x := c0.trans c1
  have k1 : ∀ n : ℕ, (1 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ 4 := fun n ↦
    one_le_pow₀ (by linarith only [n.cast_nonneg (α := ℝ)])
  obtain ⟨θ, t0, t1, t2, t3⟩ := exists_share
    (mul_nonneg (zero_le_one.trans c0) (zero_le_one.trans (k1 (2 * s + w₀ + 12)))) hL
  have t4 : θ ^ 2 ≤ 1 := by nlinarith only [mul_nonneg t0.le (sub_nonneg.2 t1), t1]
  obtain ⟨η, e0, e1, e2⟩ := exists_energy_share c2 t0 t4
  have k0 : (0 : ℝ) < 67108864 * (2 * ((w₀ + 9 : ℕ) : ℝ) + 1) ^ 4 :=
    mul_pos (by norm_num) (zero_lt_one.trans_le (k1 (w₀ + 9)))
  refine ⟨1 / (67108864 * (2 * ((w₀ + 9 : ℕ) : ℝ) + 1) ^ 4), one_div_pos.2 k0,
    fun r hr hr0 ↦ ?_⟩
  have r1 : r * (67108864 * (2 * ((w₀ + 9 : ℕ) : ℝ) + 1) ^ 4) ≤ 1 := (le_div_iff₀ k0).1 hr0
  obtain ⟨k, hk⟩ := exists_last_power (y := 4 * x * (2 * ((w₀ + 9 : ℕ) : ℝ) + 1) ^ 4)
    (mul_nonneg (mul_nonneg (by norm_num) hx) (zero_le_one.trans (k1 (w₀ + 9)))) hr
  have hE := healing_energy e2 t4 r
  exact ⟨θ * r, η * r ^ 2, k + 1, mul_pos t0 hr, mul_pos e0 (pow_pos hr 2), Nat.succ_ne_zero k,
    { pos := hr
      low := (mul_pos t0 hr).le
      low_le := mul_le_of_le_one_left hr.le t1
      rc_le := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left hr.le t2
      off := healing_off e2
      clean := healing_clean c1 (zero_le_one.trans c2) e0.le t3 hE
      top := healing_top hr.le hk hE
      noise := healing_noise hr.le e1
      second := healing_second hr.le (le_one_of_mul_le (k1 (w₀ + 9)) hr.le r1) r1 hE }⟩

/-! ## Section 8. The rule of the drawn marks is such a rule -/

section Drawn

variable {N₀ : Fin 4 → ℕ} [∀ μ, NeZero (N₀ μ)] {G : Type*} [Group G] {M : Type*} [NormedRing M]
  [StarRing M] [NormedStarGroup M] [TopologicalSpace G] {ρ : G →* M}

omit [∀ μ, NeZero (N₀ μ)] in
/-- The distance of a unitary representation from the unit has the laws of a length. -/
theorem conjLength_offOne (hρ : UnitaryHom ρ) : ConjLength (offOne ρ) where
  one := by
    unfold offOne
    rw [map_one, sub_self, norm_zero]
  nonneg := offOne_nonneg ρ
  inv := offOne_inv hρ
  mul := offOne_mul_le hρ
  conj g u := by
    refine le_antisymm (offOne_conj_le hρ g u) ?_
    have h := offOne_conj_le hρ g⁻¹ (g * u * g⁻¹)
    have e : g⁻¹ * (g * u * g⁻¹) * g⁻¹⁻¹ = u := by group
    rwa [e] at h

omit [∀ μ, NeZero (N₀ μ)] in
/-- The cells at a site are bounded by the plaquettes at it. -/
theorem cell_le_of_plaquettes (hρ : UnitaryHom ρ) {U : Link4D N₀ → G} {z : Site4D N₀} {a : ℝ}
    (ha : 0 ≤ a)
    (h : ∀ p : Plaquette4D N₀, p.1 = z → offOne ρ (plaquetteHolonomy4D U p) ≤ a)
    (κ κ' : Fin 4) : cell ρ U z κ κ' ≤ a := by
  unfold cell
  rw [squareHol_one]
  rcases lt_trichotomy κ κ' with h1 | h1 | h1
  · exact h (z, ⟨(κ, κ'), h1⟩) rfl
  · subst h1
    have e : U (z, κ) * U (shiftSite4D z κ, κ) * (U (shiftSite4D z κ, κ))⁻¹ * (U (z, κ))⁻¹ = 1 := by
      group
    rw [e, (conjLength_offOne hρ).one]
    exact ha
  · have e : U (z, κ) * U (shiftSite4D z κ, κ') * (U (shiftSite4D z κ', κ))⁻¹ * (U (z, κ'))⁻¹ =
        (plaquetteHolonomy4D U (z, ⟨(κ', κ), h1⟩))⁻¹ := by
      change _ = (U (z, κ') * U (shiftSite4D z κ', κ) * (U (shiftSite4D z κ, κ'))⁻¹ *
        (U (z, κ))⁻¹)⁻¹
      group
    rw [e, offOne_inv hρ]
    exact h (z, ⟨(κ', κ), h1⟩) rfl

omit [∀ μ, NeZero (N₀ μ)] [StarRing M] [NormedStarGroup M] [TopologicalSpace G] in
theorem plaquette_le_of_cells {U : Link4D N₀ → G} {a : ℝ} (p : Plaquette4D N₀)
    (h : ∀ κ κ', cell ρ U p.1 κ κ' ≤ a) : offOne ρ (plaquetteHolonomy4D U p) ≤ a := by
  have k := h p.2.1.1 p.2.1.2
  unfold cell at k
  rw [squareHol_one] at k
  exact k

/-- **(8) `repairRule_of_draw`.** AT EVERY DRAW THAT CAN OCCUR the rule `cubesOf s q` of the
    isolated places is a `RepairRule`, with `rc = (1 + 17 (2 (s + 1))²) r'`. -/
theorem repairRule_of_draw (hρ : UnitaryHom ρ) {s q : ℕ} (hN₀ : ∀ μ, 2 * (s + 1) + 1 < N₀ μ)
    (hq : 2 * s + 4 ≤ q) {r r' : ℝ} (hr' : 0 ≤ r') (hrr : r' ≤ r) {χ : Bool → ℝ → ℝ}
    (hχ : Thresholds χ r r') {U : Link4D N₀ → G} {m : Finset (Bool × Plaquette4D N₀)}
    (hm : markWeight χ (offOne ρ) m U ≠ 0) :
    RepairRule ρ s q r r' ((1 + 17 * ((2 * (s + 1) : ℕ) : ℝ) ^ 2) * r') U
      (repairList (cubesOf s q m) U) where
  far e he := drawn_eq_of_far (fun μ ↦ (Nat.lt_succ_self _).trans (hN₀ μ)) hχ hm fun p hp ↦
    plaquette_le_of_cells p (he p.1 hp)
  split c₀ ρ₀ R h1 h2 h3 := by
    have hf := conjLength_offOne hρ
    have h4 := drawn_clean_or_untouched hN₀ hq hf hr' hrr hχ hm (c₀ := c₀) h1 h2
      fun p hp1 hp2 ↦ plaquette_le_of_cells p (h3 p.1 (by rwa [siteInfDist_symm])
        (by rwa [siteInfDist_symm]))
    rcases h4 with ⟨h5, h6⟩ | h5
    · refine Or.inl ⟨fun e he ↦ h5 e (by rwa [siteInfDist_symm]), fun h7 z hz κ κ' ↦ ?_⟩
      refine cell_le_of_plaquettes hρ (hr'.trans hrr) (fun p hp ↦ h6 h7 p ?_) κ κ'
      rwa [hp, siteInfDist_symm]
    · refine Or.inr fun z hz κ κ' ↦ ?_
      refine cell_le_of_plaquettes hρ (by positivity) (fun p hp ↦ (h5 p ?_).trans ?_) κ κ'
      · rwa [hp, siteInfDist_symm]
      · linarith

end Drawn

end

end Aperanton.AnyFieldInABallIsForgottenByAChainOfStepsThatRepairFirst4D
