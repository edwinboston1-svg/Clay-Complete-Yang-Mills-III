/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D
import Aperanton.CubicColdBoxCriterion4D

/-!
# The flux under the defect on a box with unequal sides

Namespace `Aperanton.FluxUnderTheDefectOnABoxWithUnequalSides4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The sectors `sector` and the flux sum `fluxSum` of a family of twists (root 221), the partition
function `wilsonPartition4D` of the Wilson weight `charPlaq G R`, the defect
`exactAxis0Defect G R β L Ms = 2 log Z(L; Ms) - log Z(2 L; Ms)` of a box `cons4 L Ms` in its time
side, and the box function `logZBox` on the boxes `sideOf N s` of sides `2 ^ (s μ) * N` with its
defect `boxDefect (logZBox G R β N) 0 s` (`CubicColdBoxCriterion4D`).

## What it proves

Roots 1112 and 1135 hold the flux under the defect on the half box `(L, 2L, 2L, 2L)` against the
full box `(2L)⁴`. Here the box is any box.

* `wilsonPartition4D_le_sector_zero_mul_of_sector_facts`,
  `log_one_add_fluxSum_le_of_sector_facts`: for two boxes `N`, `N2`, any plaquette function and
  any family of twists with `τ 0 = 1`: if every sector of `N2` is at most the square of the
  sector of `N` and every sector of `N` is not negative, then
  `log (1 + fluxSum N) ≤ 2 log Z(N) - log Z(N2)`.
* `log_one_add_fluxSum_le_exactAxis0Defect`: THE FLUX UNDER THE DEFECT ON A BOX WITH UNEQUAL
  SIDES. For a group of central twists, every `β ≥ 0`, every time side `L` and all space sides
  `Ms`: `log (1 + fluxSum (cons4 L Ms)) ≤ exactAxis0Defect G R β L Ms`.
* `boxDefect_logZBox_zero_eq`, `log_one_add_fluxSum_le_boxDefect`: on the box `sideOf N s`:
  `log (1 + fluxSum (sideOf N s)) ≤ boxDefect (logZBox G R β N) 0 s`.
* `sector_div_le_fluxSum`, `fluxSum_nonneg_of_nonneg`, `sector_zero_le_partition_of_nonneg`,
  `sector_sideOf_nonneg`: where the sectors are not negative, the ratio of the sector of a
  character `ψ ≠ 0` to the sector of the trivial character is at most the flux sum, the flux sum
  is not negative, and the sector of the trivial character is at most the partition function.
* `sectorRatio_le_exp_boxDefect_sub_one`: for `ψ ≠ 0`,
  `sector ψ / sector 0 ≤ exp (boxDefect (logZBox G R β N) 0 s) - 1` on the box `sideOf N s`.

## The proofs

The proof of root 1112 with the two boxes free: `Z(N2) = ∑ sector N2 ψ ≤ ∑ (sector N ψ)² ≤
sector N 0 · Z(N)`, and `Z(N) = sector N 0 · (1 + fluxSum N)`. For central twists the two sector
facts are `sector_nonneg_of_centralTwists` and `sector_double_le_sq_of_centralTwists` of root
1135, which hold on every `cons4 L Ms`.
-/

set_option autoImplicit false

open MeasureTheory
open SwapDefectSpine (Box bump boxDefect)
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D
open Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D
open Aperanton.CubicColdBoxCriterion4D

namespace Aperanton.FluxUnderTheDefectOnABoxWithUnequalSides4D

noncomputable section

/-! ## Part 1. The sides of a box as a time side and three space sides -/

/-- The three space sides of the box with exponents `s` over the base side `N`. -/
def spaceSides (N : ℕ) (s : Box 4) (a : Fin 3) : ℕ := sideOf N s (Fin.succ a)

instance instNeZeroSpaceSides (N : ℕ) [NeZero N] (s : Box 4) (a : Fin 3) :
    NeZero (spaceSides N s a) :=
  instNeZeroSideOf N s (Fin.succ a)

/-- The sides of a box: its time side and its three space sides. -/
lemma sideOf_eq_cons4 (N : ℕ) (s : Box 4) :
    sideOf N s = cons4 (sideOf N s 0) (spaceSides N s) := by
  funext μ
  exact Fin.cases rfl (fun _ ↦ rfl) μ

/-- The sides of the box whose time side is doubled. -/
lemma sideOf_bump_zero_eq_cons4 (N : ℕ) (s : Box 4) :
    sideOf N (bump s 0 1) = cons4 (2 * sideOf N s 0) (spaceSides N s) := by
  funext μ
  refine Fin.cases ?_ (fun a ↦ ?_) μ
  · change 2 ^ (Function.update s 0 (s 0 + 1) 0) * N = 2 * (2 ^ (s 0) * N)
    rw [Function.update_self, pow_succ]
    ring
  · change 2 ^ (Function.update s 0 (s 0 + 1) (Fin.succ a)) * N = 2 ^ (s (Fin.succ a)) * N
    rw [Function.update_of_ne (Fin.succ_ne_zero a)]

/-! ## Part 2. The flux under the comparison of two boxes -/

section TwoBoxes

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable {A : Type*} [AddCommGroup A] [Fintype A]

omit [T2Space G] [SecondCountableTopology G] in
/-- The flux sum of two equal boxes. -/
lemma fluxSum_congr_sides {N₁ N₂ : Fin 4 → ℕ} [h1 : ∀ μ, NeZero (N₁ μ)]
    [h2 : ∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂) (s : G → ℝ) (β : ℝ) (τ : A → Fin 4 → G) :
    fluxSum G s β N₁ τ = fluxSum G s β N₂ τ := by
  subst h
  have hh : h1 = h2 := Subsingleton.elim _ _
  subst hh
  rfl

/-- **The second box under the trivial sector of the first.** If every sector of `N2` is at most
the square of the sector of `N`, and every sector of `N` is not negative, then
`Z(N2) ≤ sector N 0 · Z(N)`. -/
theorem wilsonPartition4D_le_sector_zero_mul_of_sector_facts {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) (N N2 : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N2 μ)]
    {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1)
    (hsq : ∀ ψ : AddChar A ℂ, sector G s β N2 τ ψ ≤ (sector G s β N τ ψ) ^ 2)
    (hnn : ∀ ψ : AddChar A ℂ, 0 ≤ sector G s β N τ ψ) :
    wilsonPartition4D G s β N2 ≤ sector G s β N τ 0 * wilsonPartition4D G s β N := by
  rw [← sum_sector G s β N2 τ hτ0, ← sum_sector G s β N τ hτ0, Finset.mul_sum]
  refine Finset.sum_le_sum fun ψ _ ↦ ?_
  have h3 := (abs_le.mp (abs_sector_le_sector_zero G hs β N τ ψ)).2
  calc sector G s β N2 τ ψ
      ≤ (sector G s β N τ ψ) ^ 2 := hsq ψ
    _ = sector G s β N τ ψ * sector G s β N τ ψ := sq _
    _ ≤ sector G s β N τ 0 * sector G s β N τ ψ := mul_le_mul_of_nonneg_right h3 (hnn ψ)

/-- **The flux under the comparison of two boxes**, from the two sector facts. -/
theorem log_one_add_fluxSum_le_of_sector_facts {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N N2 : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N2 μ)]
    {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1)
    (hsq : ∀ ψ : AddChar A ℂ, sector G s β N2 τ ψ ≤ (sector G s β N τ ψ) ^ 2)
    (hnn : ∀ ψ : AddChar A ℂ, 0 ≤ sector G s β N τ ψ) :
    Real.log (1 + fluxSum G s β N τ) ≤
      2 * Real.log (wilsonPartition4D G s β N) - Real.log (wilsonPartition4D G s β N2) := by
  have hZh := wilsonPartition4D_eq_sector_mul G hs β N τ hτ0
  have hs0 := sector_zero_pos G hs β N τ
  have hF := one_add_fluxSum_pos G hs β N τ hτ0
  have hZf_pos := wilsonPartition4D_pos G hs β N2
  have hZh_pos := wilsonPartition4D_pos G hs β N
  have hZf_le := wilsonPartition4D_le_sector_zero_mul_of_sector_facts G hs β N N2 hτ0 hsq hnn
  have hlogf : Real.log (wilsonPartition4D G s β N2) ≤
      Real.log (sector G s β N τ 0) + Real.log (wilsonPartition4D G s β N) := by
    rw [← Real.log_mul hs0.ne' hZh_pos.ne']
    exact Real.log_le_log hZf_pos hZf_le
  have hlogh : Real.log (wilsonPartition4D G s β N) =
      Real.log (sector G s β N τ 0) + Real.log (1 + fluxSum G s β N τ) := by
    conv_lhs => rw [hZh]
    exact Real.log_mul hs0.ne' hF.ne'
  linarith

omit [T2Space G] [SecondCountableTopology G] in
/-- Where the sectors are not negative, the sector of the trivial character is at most the
partition function. -/
theorem sector_zero_le_partition_of_nonneg (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1)
    (hnn : ∀ ψ : AddChar A ℂ, 0 ≤ sector G s β N τ ψ) :
    sector G s β N τ 0 ≤ wilsonPartition4D G s β N := by
  rw [← sum_sector G s β N τ hτ0]
  exact Finset.single_le_sum (f := fun ψ : AddChar A ℂ ↦ sector G s β N τ ψ)
    (fun ψ _ ↦ hnn ψ) (Finset.mem_univ 0)

open Classical in
/-- Where the sectors are not negative, the flux sum is not negative. -/
theorem fluxSum_nonneg_of_nonneg {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G)
    (hnn : ∀ ψ : AddChar A ℂ, 0 ≤ sector G s β N τ ψ) : 0 ≤ fluxSum G s β N τ := by
  unfold fluxSum
  exact Finset.sum_nonneg fun ψ _ ↦ div_nonneg (hnn ψ) (sector_zero_pos G hs β N τ).le

open Classical in
/-- Where the sectors are not negative, the ratio of the sector of a character `ψ ≠ 0` to the
sector of the trivial character is at most the flux sum. -/
theorem sector_div_le_fluxSum {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G)
    (hnn : ∀ ψ : AddChar A ℂ, 0 ≤ sector G s β N τ ψ) {ψ : AddChar A ℂ} (hψ : ψ ≠ 0) :
    sector G s β N τ ψ / sector G s β N τ 0 ≤ fluxSum G s β N τ := by
  unfold fluxSum
  exact Finset.single_le_sum
    (f := fun χ : AddChar A ℂ ↦ sector G s β N τ χ / sector G s β N τ 0)
    (fun χ _ ↦ div_nonneg (hnn χ) (sector_zero_pos G hs β N τ).le)
    (Finset.mem_erase.mpr ⟨hψ, Finset.mem_univ ψ⟩)

/-! ## Part 3. A group of central twists on a box with unequal sides -/

/-- **THE FLUX UNDER THE DEFECT ON A BOX WITH UNEQUAL SIDES.** For a group of central twists,
every coupling `β ≥ 0`, every time side `L` and all space sides `Ms`: the logarithm of one plus
the flux sum of the box is at most the defect of the box in its time side. -/
theorem log_one_add_fluxSum_le_exactAxis0Defect {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hadd : ∀ a a' (b : Fin 3),
      τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b))
    (hτ0 : τ 0 = 1) :
    Real.log (1 + fluxSum G (charPlaq G R) β (cons4 L Ms) τ) ≤ exactAxis0Defect G R β L Ms := by
  have h2L : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  unfold exactAxis0Defect
  exact log_one_add_fluxSum_le_of_sector_facts G (continuous_charPlaq G R) β (cons4 L Ms)
    (cons4 (2 * L) Ms) hτ0
    (fun ψ ↦ sector_double_le_sq_of_centralTwists G R hβ L rfl Ms hτc hadd ψ)
    (fun ψ ↦ sector_nonneg_of_centralTwists G R hβ L Ms hτc hadd ψ)

omit [T2Space G] [SecondCountableTopology G] in
/-- The defect of the box `sideOf N s` in its time side is the defect of `cons4` of its sides. -/
theorem boxDefect_logZBox_zero_eq {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ) [NeZero N]
    (s : Box 4) :
    boxDefect (logZBox G R β N) 0 s =
      exactAxis0Defect G R β (sideOf N s 0) (spaceSides N s) := by
  have h2L : NeZero (2 * sideOf N s 0) := ⟨mul_ne_zero two_ne_zero (NeZero.ne _)⟩
  unfold boxDefect exactAxis0Defect logZBox
  rw [wilsonPartition4D_congr_sides G (sideOf_eq_cons4 N s),
    wilsonPartition4D_congr_sides G (sideOf_bump_zero_eq_cons4 N s)]

/-- A sector of a group of central twists is not negative on every box `sideOf N s`. -/
theorem sector_sideOf_nonneg {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (s : Box 4)
    {τ : A → Fin 4 → G} (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hadd : ∀ a a' (b : Fin 3),
      τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b))
    (ψ : AddChar A ℂ) : 0 ≤ sector G (charPlaq G R) β (sideOf N s) τ ψ := by
  rw [sector_congr_sides G (sideOf_eq_cons4 N s) (charPlaq G R) β τ ψ]
  exact sector_nonneg_of_centralTwists G R hβ (sideOf N s 0) (spaceSides N s) hτc hadd ψ

/-- **The flux under the box defect.** On the box `sideOf N s`, for a group of central twists and
every `β ≥ 0`: `log (1 + fluxSum) ≤ boxDefect (logZBox G R β N) 0 s`. -/
theorem log_one_add_fluxSum_le_boxDefect {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] (s : Box 4)
    {τ : A → Fin 4 → G} (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hadd : ∀ a a' (b : Fin 3),
      τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b))
    (hτ0 : τ 0 = 1) :
    Real.log (1 + fluxSum G (charPlaq G R) β (sideOf N s) τ) ≤
      boxDefect (logZBox G R β N) 0 s := by
  rw [boxDefect_logZBox_zero_eq G R β N s,
    fluxSum_congr_sides G (sideOf_eq_cons4 N s) (charPlaq G R) β τ]
  exact log_one_add_fluxSum_le_exactAxis0Defect G R hβ (sideOf N s 0) (spaceSides N s)
    hτc hadd hτ0

/-- **The ratio of a sector to the sector of the trivial character under the box defect.** For a
character `ψ ≠ 0`: `sector ψ / sector 0 ≤ exp (boxDefect (logZBox G R β N) 0 s) - 1`. -/
theorem sectorRatio_le_exp_boxDefect_sub_one {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] (s : Box 4)
    {τ : A → Fin 4 → G} (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hadd : ∀ a a' (b : Fin 3),
      τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b))
    (hτ0 : τ 0 = 1) {ψ : AddChar A ℂ} (hψ : ψ ≠ 0) :
    sector G (charPlaq G R) β (sideOf N s) τ ψ / sector G (charPlaq G R) β (sideOf N s) τ 0 ≤
      Real.exp (boxDefect (logZBox G R β N) 0 s) - 1 := by
  have hs := continuous_charPlaq G R
  have hnn : ∀ χ : AddChar A ℂ, 0 ≤ sector G (charPlaq G R) β (sideOf N s) τ χ :=
    fun χ ↦ sector_sideOf_nonneg G R hβ N s hτc hadd χ
  have h1 := sector_div_le_fluxSum G hs β (sideOf N s) τ hnn hψ
  have hF := one_add_fluxSum_pos G hs β (sideOf N s) τ hτ0
  have h2 := (Real.log_le_iff_le_exp hF).mp
    (log_one_add_fluxSum_le_boxDefect G R hβ N s hτc hadd hτ0)
  linarith

end TwoBoxes

end

end Aperanton.FluxUnderTheDefectOnABoxWithUnequalSides4D
