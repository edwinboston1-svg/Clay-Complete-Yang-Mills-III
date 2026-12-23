/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpinOfALinkOfSU2SummedOverTheSetsOfLinksByTheBondsThroughTheLink4D

/-!
# Three bonds through a link of SU(2), by the series of the walks summed over the links at its ends

Namespace `Aperanton.ThreeBondsThroughALinkByTheSeries4D`.

On a slice, a link `e` and a set `U` of other links; `I` the links of `U` at the far end of `e`
and `J` the links of `U` at its base. `pS t N ρ σ` is the series of root 2130 of the walks with
no backtracking after the step `σ` that the step `ρ` may follow; `uS e i` and `zS e i` are the
steps along `i` into and out of the far end of `e`, `vS e j` and `wS e j` the steps along `j` out
of and into its base.

* `cTT`, `cFT`, `cTF`, `cFF`: the sums over the links at the two ends of the four series between
  the steps of the legs of a bond through `e`.
* `G1`, `G2`: the sums over the legs of one and of two further bonds of the bounds `gOne`,
  `gTwoS` of root 2130; `A1`, `R1`, `S6`: their sums over the legs of the first bond.
* `A1_eq`, `R1_eq`, `S6_eq`: THE CLOSED FORMS.
  `A1 = (ν/2)² cTT² + (ν/4) (cTT² + cFT cTF)`,
  `R1 = (ν/2)² cTT cTF + (ν/4) (cTT cTF + cFF cTF)`,
  `S6 = (ν/2) A1 cTT + (A1 cTT + cFT R1) / 2`.
* `Standing w t ν E N e U`: the standing hypotheses: the conditions `LinkEnds e` on the slice,
  `t ≥ 0`, a continuous weight that is not negative, ceilings of the second moments of the walks
  off the links `e` and `D`, at most `ν` at the walks that meet every link off `e` and `D` at
  most once and hold one, `e` off `U`, the sums over the subsets of the means of `Pt` at most
  `E` times the total of the weight, and `N` at least the number of the links of `U`.
* `QS_zero_le_GX`: with one of the bonds of `X` as the first bond, `QS w t e 0 U' X` is at most
  `GX` of root 2130 at the steps of that bond and the other bonds, times `E` times the total.
* `QS_three_le`: THE STATEMENT. `QS w t e 3 U ∅ ≤ t⁶ · 2 S6 · E` times the total of the weight.
* `SP_three_le`: the sum over the subsets `A` of `U` of the mean of the integral with the
  character of the spin three halves at `e` and the links of `A` is at most
  `(2³ / 4!)² t⁶ · 2 S6 · E` times the total of the weight.

The field it works towards: the hypothesis `h` of `su2_first_rung_from_tenth_of_rest`
(root 2101), through the sum over the links of the integrals of `oneJ`.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.ThreeBondsThroughALinkByTheSeries4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.SpinOneAtOneLinkOfTheLayer4D
open Aperanton.WeightsByTheNumbersOfWalks4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal)
open Aperanton.BondMoveDecimation4D (Plane4 spatW)
open Aperanton.SpinOneAtOneLinkByTheWalksThroughTheLink4D
open Aperanton.BondWithFurtherBondsOverTheSets4D
open Aperanton.BondsThroughALinkByTheNumbersOfWalks4D
open Aperanton.SpinOfALinkOverTheSetsOfLinks4D

noncomputable section

/-! ## Section 1. Sums over two sets of indices -/

section Sums

variable {α β : Type*}

/-- A double sum of `c1 F i j + c2 (f1 i g1 j + g2 j f2 i)`. -/
theorem sum_step (I : Finset α) (J : Finset β) (c1 c2 : ℝ) (F : α → β → ℝ)
    (f1 f2 : α → ℝ) (g1 g2 : β → ℝ) :
    ∑ i ∈ I, ∑ j ∈ J, (c1 * F i j + c2 * (f1 i * g1 j + g2 j * f2 i)) =
      c1 * ∑ i ∈ I, ∑ j ∈ J, F i j +
        c2 * ((∑ i ∈ I, f1 i) * ∑ j ∈ J, g1 j + (∑ j ∈ J, g2 j) * ∑ i ∈ I, f2 i) := by
  have hin : ∀ i ∈ I, ∑ j ∈ J, (c1 * F i j + c2 * (f1 i * g1 j + g2 j * f2 i)) =
      c1 * ∑ j ∈ J, F i j + c2 * (f1 i * ∑ j ∈ J, g1 j + (∑ j ∈ J, g2 j) * f2 i) := by
    intro i _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-- The exchange of two pairs of sums. -/
theorem sum_block_swap (I : Finset α) (J : Finset β) (f : α → β → α → β → ℝ) :
    ∑ a ∈ I, ∑ b ∈ J, ∑ c ∈ I, ∑ d ∈ J, f a b c d =
      ∑ c ∈ I, ∑ d ∈ J, ∑ a ∈ I, ∑ b ∈ J, f a b c d := by
  calc ∑ a ∈ I, ∑ b ∈ J, ∑ c ∈ I, ∑ d ∈ J, f a b c d
      = ∑ a ∈ I, ∑ c ∈ I, ∑ b ∈ J, ∑ d ∈ J, f a b c d :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ c ∈ I, ∑ a ∈ I, ∑ b ∈ J, ∑ d ∈ J, f a b c d := Finset.sum_comm
    _ = ∑ c ∈ I, ∑ a ∈ I, ∑ d ∈ J, ∑ b ∈ J, f a b c d :=
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ c ∈ I, ∑ d ∈ J, ∑ a ∈ I, ∑ b ∈ J, f a b c d :=
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

/-- A constant through a double sum. -/
theorem sum_const_through (I : Finset α) (J : Finset β) (c d : ℝ) (F : α → β → ℝ) :
    ∑ i ∈ I, ∑ j ∈ J, c * (F i j * d) = c * ((∑ i ∈ I, ∑ j ∈ J, F i j) * d) := by
  simp only [Finset.mul_sum, Finset.sum_mul]

end Sums

/-! ## Section 2. The links of a subset at the two ends of a link -/

section Ends

variable {M : Fin 3 → ℕ}

/-- The links of a subset at a site are among the links of the set at it. -/
theorem atS_mono {U' U : Finset (Link3D M)} (h : U' ⊆ U) (c : Site3D M) :
    atS U' c ⊆ atS U c := by
  unfold atS
  exact Finset.filter_subset_filter _ h

/-- A sum over a link at the far end and a link at the base among the links of a subset is at
most the sum over the links of the set, for terms that are not negative. -/
theorem sum_two_le {e : Link3D M} {U' U : Finset (Link3D M)} (hU : U' ⊆ U)
    {g G : Link3D M → Link3D M → ℝ} (hG0 : ∀ i j, 0 ≤ G i j)
    (h : ∀ f ∈ atS U' (far e), ∀ f' ∈ atS (U'.erase f) e.1, g f f' ≤ G f f') :
    ∑ f ∈ atS U' (far e), ∑ f' ∈ atS (U'.erase f) e.1, g f f' ≤
      ∑ i ∈ atS U (far e), ∑ j ∈ atS U e.1, G i j := by
  have h1 : ∑ f ∈ atS U' (far e), ∑ f' ∈ atS (U'.erase f) e.1, g f f' ≤
      ∑ f ∈ atS U' (far e), ∑ j ∈ atS U e.1, G f j := by
    refine Finset.sum_le_sum fun f hf ↦ ?_
    refine (Finset.sum_le_sum fun f' hf' ↦ h f hf f' hf').trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (atS_mono ((Finset.erase_subset f U').trans hU) e.1) fun j _ _ ↦ hG0 f j
  exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (atS_mono hU (far e))
    fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ hG0 i j)

end Ends

/-! ## Section 3. The sums of the series over the links at the two ends -/

section Series

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The sum over a link `i` at the far end and a link `j` at the base of the series from the
step out of the base along `j` to the step into the far end along `i`. -/
def cTT (t : ℝ) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M)) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, pS t N (uS e i) (vS e j)

/-- The sum over two links at the base of the series from the step out of the base along the
first to the step into the base along the second. -/
def cFT (t : ℝ) (N : ℕ) (e : Link3D M) (J : Finset (Link3D M)) : ℝ :=
  ∑ j ∈ J, ∑ j' ∈ J, pS t N (wS e j') (vS e j)

/-- The sum over two links at the far end of the series from the step out of the far end along
the second to the step into the far end along the first. -/
def cTF (t : ℝ) (N : ℕ) (e : Link3D M) (I : Finset (Link3D M)) : ℝ :=
  ∑ i ∈ I, ∑ i' ∈ I, pS t N (uS e i) (zS e i')

/-- The sum over a link `i` at the far end and a link `j` at the base of the series from the
step out of the far end along `i` to the step into the base along `j`. -/
def cFF (t : ℝ) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M)) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, pS t N (wS e j) (zS e i)

/-- The sum over the legs of one further bond of the bound `gOne`. -/
def G1 (t ν : ℝ) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M)) (s0 s : Step M) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, gOne t ν N e s0 s (i, j)

/-- The sum over the legs of two further bonds of the bound `gTwoS`. -/
def G2 (t ν : ℝ) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M)) (s0 s : Step M) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, ∑ i' ∈ I, ∑ j' ∈ J, gTwoS t ν N e s0 s (i, j) (i', j')

/-- The sum of `G1` over the legs of a first bond through `e`. -/
def A1 (t ν : ℝ) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M)) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, G1 t ν N e I J (uS e i) (vS e j)

/-- The sum of `G1` over two links at the far end, the walk from the step into the far end
along the first to the step out of it along the second. -/
def R1 (t ν : ℝ) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M)) : ℝ :=
  ∑ i ∈ I, ∑ i' ∈ I, G1 t ν N e I J (uS e i) (zS e i')

/-- The sum of `G2` over the legs of a first bond through `e`. -/
def S6 (t ν : ℝ) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M)) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, G2 t ν N e I J (uS e i) (vS e j)

theorem G1_eq (t ν : ℝ) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M)) (s0 s : Step M) :
    G1 t ν N e I J s0 s =
      ν / 2 * pS t N s0 s * (ν / 2) * cTT t N e I J +
        1 / 2 * (ν / 2) * ((∑ i ∈ I, pS t N (uS e i) s) * ∑ j ∈ J, pS t N s0 (vS e j) +
          (∑ j ∈ J, pS t N (wS e j) s) * ∑ i ∈ I, pS t N s0 (zS e i)) := by
  have h : ∀ i ∈ I, ∀ j ∈ J, gOne t ν N e s0 s (i, j) =
      ν / 2 * pS t N s0 s * (ν / 2) * pS t N (uS e i) (vS e j) +
        1 / 2 * (ν / 2) * (pS t N (uS e i) s * pS t N s0 (vS e j) +
          pS t N (wS e j) s * pS t N s0 (zS e i)) := by
    intro i _ j _
    simp only [gOne]
    ring
  have h1 : G1 t ν N e I J s0 s = ∑ i ∈ I, ∑ j ∈ J,
      (ν / 2 * pS t N s0 s * (ν / 2) * pS t N (uS e i) (vS e j) +
        1 / 2 * (ν / 2) * (pS t N (uS e i) s * pS t N s0 (vS e j) +
          pS t N (wS e j) s * pS t N s0 (zS e i))) :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ h i hi j hj
  rw [h1]
  exact sum_step I J (ν / 2 * pS t N s0 s * (ν / 2)) (1 / 2 * (ν / 2))
    (fun i j ↦ pS t N (uS e i) (vS e j)) (fun i ↦ pS t N (uS e i) s)
    (fun i ↦ pS t N s0 (zS e i)) (fun j ↦ pS t N s0 (vS e j)) (fun j ↦ pS t N (wS e j) s)

/-- **The closed form of `A1`.** -/
theorem A1_eq (t ν : ℝ) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M)) :
    A1 t ν N e I J =
      ν / 2 * (ν / 2) * cTT t N e I J * cTT t N e I J +
        1 / 2 * (ν / 2) * (cTT t N e I J * cTT t N e I J + cFT t N e J * cTF t N e I) := by
  have hcomm : ∑ b ∈ J, ∑ i ∈ I, pS t N (uS e i) (vS e b) = cTT t N e I J := by
    unfold cTT
    exact Finset.sum_comm
  have hpt : ∀ a ∈ I, ∀ b ∈ J, G1 t ν N e I J (uS e a) (vS e b) =
      ν / 2 * (ν / 2) * cTT t N e I J * pS t N (uS e a) (vS e b) +
        1 / 2 * (ν / 2) * ((∑ j ∈ J, pS t N (uS e a) (vS e j)) *
            (∑ i ∈ I, pS t N (uS e i) (vS e b)) +
          (∑ j ∈ J, pS t N (wS e j) (vS e b)) * ∑ i ∈ I, pS t N (uS e a) (zS e i)) := by
    intro a _ b _
    rw [G1_eq]
    ring
  have h1 : A1 t ν N e I J = ∑ a ∈ I, ∑ b ∈ J,
      (ν / 2 * (ν / 2) * cTT t N e I J * pS t N (uS e a) (vS e b) +
        1 / 2 * (ν / 2) * ((∑ j ∈ J, pS t N (uS e a) (vS e j)) *
            (∑ i ∈ I, pS t N (uS e i) (vS e b)) +
          (∑ j ∈ J, pS t N (wS e j) (vS e b)) * ∑ i ∈ I, pS t N (uS e a) (zS e i))) :=
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hpt a ha b hb
  have h2 := sum_step I J (ν / 2 * (ν / 2) * cTT t N e I J) (1 / 2 * (ν / 2))
    (fun a b ↦ pS t N (uS e a) (vS e b)) (fun a ↦ ∑ j ∈ J, pS t N (uS e a) (vS e j))
    (fun a ↦ ∑ i ∈ I, pS t N (uS e a) (zS e i)) (fun b ↦ ∑ i ∈ I, pS t N (uS e i) (vS e b))
    (fun b ↦ ∑ j ∈ J, pS t N (wS e j) (vS e b))
  rw [h1]
  refine h2.trans ?_
  change ν / 2 * (ν / 2) * cTT t N e I J * cTT t N e I J +
      1 / 2 * (ν / 2) * (cTT t N e I J * (∑ b ∈ J, ∑ i ∈ I, pS t N (uS e i) (vS e b)) +
        cFT t N e J * cTF t N e I) = _
  rw [hcomm]

/-- **The closed form of `R1`.** -/
theorem R1_eq (t ν : ℝ) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M)) :
    R1 t ν N e I J =
      ν / 2 * (ν / 2) * cTT t N e I J * cTF t N e I +
        1 / 2 * (ν / 2) * (cTT t N e I J * cTF t N e I + cFF t N e I J * cTF t N e I) := by
  have hcomm : ∑ b ∈ I, ∑ i ∈ I, pS t N (uS e i) (zS e b) = cTF t N e I := by
    unfold cTF
    exact Finset.sum_comm
  have hpt : ∀ a ∈ I, ∀ b ∈ I, G1 t ν N e I J (uS e a) (zS e b) =
      ν / 2 * (ν / 2) * cTT t N e I J * pS t N (uS e a) (zS e b) +
        1 / 2 * (ν / 2) * ((∑ j ∈ J, pS t N (uS e a) (vS e j)) *
            (∑ i ∈ I, pS t N (uS e i) (zS e b)) +
          (∑ j ∈ J, pS t N (wS e j) (zS e b)) * ∑ i ∈ I, pS t N (uS e a) (zS e i)) := by
    intro a _ b _
    rw [G1_eq]
    ring
  have h1 : R1 t ν N e I J = ∑ a ∈ I, ∑ b ∈ I,
      (ν / 2 * (ν / 2) * cTT t N e I J * pS t N (uS e a) (zS e b) +
        1 / 2 * (ν / 2) * ((∑ j ∈ J, pS t N (uS e a) (vS e j)) *
            (∑ i ∈ I, pS t N (uS e i) (zS e b)) +
          (∑ j ∈ J, pS t N (wS e j) (zS e b)) * ∑ i ∈ I, pS t N (uS e a) (zS e i))) :=
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hpt a ha b hb
  have h2 := sum_step I I (ν / 2 * (ν / 2) * cTT t N e I J) (1 / 2 * (ν / 2))
    (fun a b ↦ pS t N (uS e a) (zS e b)) (fun a ↦ ∑ j ∈ J, pS t N (uS e a) (vS e j))
    (fun a ↦ ∑ i ∈ I, pS t N (uS e a) (zS e i)) (fun b ↦ ∑ i ∈ I, pS t N (uS e i) (zS e b))
    (fun b ↦ ∑ j ∈ J, pS t N (wS e j) (zS e b))
  rw [h1]
  refine h2.trans ?_
  change ν / 2 * (ν / 2) * cTT t N e I J * cTF t N e I +
      1 / 2 * (ν / 2) * (cTT t N e I J * (∑ b ∈ I, ∑ i ∈ I, pS t N (uS e i) (zS e b)) +
        cFF t N e I J * cTF t N e I) = _
  rw [hcomm]

/-- The sum over the legs of the second further bond of the bound `gTwoS`. -/
theorem sum_gTwoS_inner (t ν : ℝ) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M))
    (s0 s : Step M) (i j : Link3D M) :
    ∑ i' ∈ I, ∑ j' ∈ J, gTwoS t ν N e s0 s (i, j) (i', j') =
      ν / 2 * pS t N s0 s * G1 t ν N e I J (uS e i) (vS e j) +
        1 / 2 * (pS t N (uS e i) s * G1 t ν N e I J s0 (vS e j) +
          pS t N (wS e j) s * G1 t ν N e I J s0 (zS e i)) := by
  unfold G1
  simp only [gTwoS, Finset.sum_add_distrib, Finset.mul_sum, mul_add]

theorem G2_eq (t ν : ℝ) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M)) (s0 s : Step M) :
    G2 t ν N e I J s0 s =
      ν / 2 * pS t N s0 s * A1 t ν N e I J +
        1 / 2 * ((∑ i ∈ I, pS t N (uS e i) s) * ∑ j ∈ J, G1 t ν N e I J s0 (vS e j) +
          (∑ j ∈ J, pS t N (wS e j) s) * ∑ i ∈ I, G1 t ν N e I J s0 (zS e i)) := by
  have h1 : G2 t ν N e I J s0 s = ∑ i ∈ I, ∑ j ∈ J,
      (ν / 2 * pS t N s0 s * G1 t ν N e I J (uS e i) (vS e j) +
        1 / 2 * (pS t N (uS e i) s * G1 t ν N e I J s0 (vS e j) +
          pS t N (wS e j) s * G1 t ν N e I J s0 (zS e i))) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      sum_gTwoS_inner t ν N e I J s0 s i j
  rw [h1]
  exact sum_step I J (ν / 2 * pS t N s0 s) (1 / 2)
    (fun i j ↦ G1 t ν N e I J (uS e i) (vS e j)) (fun i ↦ pS t N (uS e i) s)
    (fun i ↦ G1 t ν N e I J s0 (zS e i)) (fun j ↦ G1 t ν N e I J s0 (vS e j))
    (fun j ↦ pS t N (wS e j) s)

/-- **The closed form of `S6`.** -/
theorem S6_eq (t ν : ℝ) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M)) :
    S6 t ν N e I J =
      ν / 2 * A1 t ν N e I J * cTT t N e I J +
        1 / 2 * (A1 t ν N e I J * cTT t N e I J + cFT t N e J * R1 t ν N e I J) := by
  have hcomm : ∑ b ∈ J, ∑ i ∈ I, pS t N (uS e i) (vS e b) = cTT t N e I J := by
    unfold cTT
    exact Finset.sum_comm
  have hpt : ∀ a ∈ I, ∀ b ∈ J, G2 t ν N e I J (uS e a) (vS e b) =
      ν / 2 * A1 t ν N e I J * pS t N (uS e a) (vS e b) +
        1 / 2 * ((∑ j ∈ J, G1 t ν N e I J (uS e a) (vS e j)) *
            (∑ i ∈ I, pS t N (uS e i) (vS e b)) +
          (∑ j ∈ J, pS t N (wS e j) (vS e b)) * ∑ i ∈ I, G1 t ν N e I J (uS e a) (zS e i)) := by
    intro a _ b _
    rw [G2_eq]
    ring
  have h1 : S6 t ν N e I J = ∑ a ∈ I, ∑ b ∈ J,
      (ν / 2 * A1 t ν N e I J * pS t N (uS e a) (vS e b) +
        1 / 2 * ((∑ j ∈ J, G1 t ν N e I J (uS e a) (vS e j)) *
            (∑ i ∈ I, pS t N (uS e i) (vS e b)) +
          (∑ j ∈ J, pS t N (wS e j) (vS e b)) * ∑ i ∈ I, G1 t ν N e I J (uS e a) (zS e i))) :=
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hpt a ha b hb
  have h2 := sum_step I J (ν / 2 * A1 t ν N e I J) (1 / 2)
    (fun a b ↦ pS t N (uS e a) (vS e b)) (fun a ↦ ∑ j ∈ J, G1 t ν N e I J (uS e a) (vS e j))
    (fun a ↦ ∑ i ∈ I, G1 t ν N e I J (uS e a) (zS e i))
    (fun b ↦ ∑ i ∈ I, pS t N (uS e i) (vS e b)) (fun b ↦ ∑ j ∈ J, pS t N (wS e j) (vS e b))
  rw [h1]
  refine h2.trans ?_
  change ν / 2 * A1 t ν N e I J * cTT t N e I J +
      1 / 2 * (A1 t ν N e I J * (∑ b ∈ J, ∑ i ∈ I, pS t N (uS e i) (vS e b)) +
        cFT t N e J * R1 t ν N e I J) = _
  rw [hcomm]

/-- The bound of the weight with three bonds through `e`, the bond of the links `f₁`, `f₁'` the
first. -/
def hSix (t ν : ℝ) (N : ℕ) (e f₁ f₁' f₂ f₂' f₃ f₃' : Link3D M) : ℝ :=
  gTwoS t ν N e (uS e f₁) (vS e f₁') (f₃, f₃') (f₂, f₂') +
    gTwoS t ν N e (uS e f₁) (vS e f₁') (f₂, f₂') (f₃, f₃')

theorem hSix_nonneg {t : ℝ} (ht : 0 ≤ t) {ν : ℝ} (hν : 0 ≤ ν) (N : ℕ)
    (e f₁ f₁' f₂ f₂' f₃ f₃' : Link3D M) : 0 ≤ hSix t ν N e f₁ f₁' f₂ f₂' f₃ f₃' :=
  add_nonneg (gTwoS_nonneg ht hν N e _ _ _ _) (gTwoS_nonneg ht hν N e _ _ _ _)

/-- The sum of `hSix` over the legs of the two further bonds. -/
theorem sum_hSix (t ν : ℝ) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M))
    (a b : Link3D M) :
    ∑ i ∈ I, ∑ j ∈ J, ∑ i' ∈ I, ∑ j' ∈ J, hSix t ν N e a b i j i' j' =
      2 * G2 t ν N e I J (uS e a) (vS e b) := by
  have h1 : ∑ i ∈ I, ∑ j ∈ J, ∑ i' ∈ I, ∑ j' ∈ J,
      gTwoS t ν N e (uS e a) (vS e b) (i', j') (i, j) = G2 t ν N e I J (uS e a) (vS e b) :=
    sum_block_swap I J fun i j i' j' ↦ gTwoS t ν N e (uS e a) (vS e b) (i', j') (i, j)
  have h2 : ∑ i ∈ I, ∑ j ∈ J, ∑ i' ∈ I, ∑ j' ∈ J,
      gTwoS t ν N e (uS e a) (vS e b) (i, j) (i', j') = G2 t ν N e I J (uS e a) (vS e b) :=
    rfl
  unfold hSix
  simp only [Finset.sum_add_distrib]
  rw [h1, h2]
  ring

end Series

/-! ## Section 4. Three bonds through the link -/

section Three

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The standing hypotheses on the slice at the link `e`, the weight, the ceilings of the
second moments of the walks and the sums over the subsets of the links of `U`. -/
structure Standing (w : Plane4 → SU2Group → ℝ) (t ν E : ℝ) (N : ℕ) (e : Link3D M)
    (U : Finset (Link3D M)) : Prop where
  hends : LinkEnds e
  t0 : 0 ≤ t
  wc : ∀ q, Continuous (w q)
  w0 : ∀ q g, 0 ≤ w q g
  nu0 : 0 ≤ ν
  ceil : ∃ mc : Finset (Link3D M) → List (Step M) → ℝ, (∀ D p, 0 ≤ mc D p) ∧
    (∀ D p, MomentCeilingOff w p D (mc D p)) ∧
    ∀ (D : Finset (Link3D M)) (p : List (Step M)), OnceOff (insert e D) p →
      (∃ x ∈ p.map Prod.fst, x ∉ insert e D) → mc D p ≤ ν
  eU : e ∉ U
  E0 : 0 ≤ E
  Eb : ∀ U' : Finset (Link3D M), U' ⊆ U →
    ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) ≤
      E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)
  card : U.card ≤ N

/-- **The sum over the subsets with one of the bonds as the first bond.** -/
theorem QS_zero_le_GX {w : Plane4 → SU2Group → ℝ} {t ν E : ℝ} {N : ℕ} {e : Link3D M}
    {U : Finset (Link3D M)} (hS : Standing w t ν E N e U) {U' : Finset (Link3D M)}
    (hU' : U' ⊆ U) {X : Finset (Link3D M × Link3D M)} (hcfg : ThruConfig e U' X)
    (hat : AtEnds e X) {k : Link3D M × Link3D M} (hk : k ∈ X) :
    QS w t e 0 U' X ≤ GX t ν N e (uS e k.1) (vS e k.2) (X.erase k) *
      (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
  obtain ⟨mc, hmc0, hmc, hmcν⟩ := hS.ceil
  have hW0 : 0 ≤ wmean (M := M) w (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    wmean_nonneg hS.w0 (fun _ ↦ zero_le_one) fun _ ↦ zero_le_one
  have hEW : 0 ≤ E * wmean (M := M) w (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    mul_nonneg hS.E0 hW0
  obtain ⟨h1, -, -⟩ := hcfg.legsE k hk
  have hXne : ∀ k' ∈ X, tbs e k' ≠ tbe e k' := fun k' hk' ↦
    hS.hends.tri k'.1 k'.2 (hat k' hk').1 (hat k' hk').2
  have hXT : ∀ k' ∈ X, ∀ x ∈ (tbw e k').map Prod.fst, x ∉ U' := by
    intro k' hk' x hx hxU
    obtain ⟨u1, u2⟩ := hcfg.legsT k' hk'
    rcases mem_map_fst_thru.mp hx with hx | hx | hx
    · exact u1 (hx ▸ hxU)
    · exact hcfg.eT (hx ▸ hxU)
    · exact u2 (hx ▸ hxU)
  have hsum := sum_TX_le hS.hends.loop hS.t0 hS.wc hS.w0 mc hmc0 hmc (tbs e) (tbe e) (tbw e) X
    hXne U' hXT E (fun U'' hU'' ↦ hS.Eb U'' (hU''.trans hU')) _ (X.erase k) U'
    (Finset.erase_subset k X) (Finset.Subset.refl U') rfl (tbs e k) (tbe e k) (tbw e k)
    (hXT k hk)
  have hLX := LX_le_GX hS.t0 hS.nu0 mc hmc0 e hmcν hcfg N
    ((Finset.card_le_card hU').trans hS.card) _ (X.erase k) (Finset.erase_subset k X) rfl U'
    (Finset.Subset.refl U') (oth e.1 k.2) (thru e k.1 k.2) (uS e k.1) (vS e k.2)
    (stepDst_vS e k.2) h1
    (walkInv_start hcfg hk (Finset.erase_subset k X) (Finset.notMem_erase k X)
      (Finset.Subset.refl U'))
  rw [stepSrc_uS] at hLX
  have hPX : ∀ A : Finset (Link3D M),
      wmean w (fun _ ↦ 1) (fun V ↦ PX t (tbs e) (tbe e) (tbw e) V A X) =
        wmean w (fun _ ↦ 1) (fun V ↦ TX t (tbs e) (tbe e) (tbw e) V A (X.erase k)
          (tbs e k) (tbe e k) (walkVal (tbw e k) V)) := fun A ↦ by
    congr 1
    funext V
    exact PX_eq_TX t (tbs e) (tbe e) (tbw e) V A hk
  rw [QS_zero, Finset.sum_congr rfl fun A _ ↦ hPX A]
  exact hsum.trans (mul_le_mul_of_nonneg_right hLX hEW)

/-- One more choice of a link at the far end and a link at the base. -/
theorem QS_succ_le {e : Link3D M} {t : ℝ} (ht : 0 ≤ t) (w : Plane4 → SU2Group → ℝ)
    {U' U : Finset (Link3D M)} (hU : U' ⊆ U) (X : Finset (Link3D M × Link3D M)) (k : ℕ)
    {c EW : ℝ} (hc : 0 ≤ c) (hEW : 0 ≤ EW) {S : Link3D M → Link3D M → ℝ}
    (hS : ∀ i j, 0 ≤ S i j)
    (h : ∀ f ∈ atS U' (far e), ∀ f' ∈ atS (U'.erase f) e.1,
      QS w t e k ((U'.erase f).erase f') (insert (f, f') X) ≤ c * (S f f' * EW)) :
    QS w t e (k + 1) U' X ≤
      t * t * c * ((∑ i ∈ atS U (far e), ∑ j ∈ atS U e.1, S i j) * EW) := by
  have htt : 0 ≤ t * t := mul_nonneg ht ht
  rw [QS_succ]
  refine (sum_two_le hU (G := fun i j ↦ t * t * c * (S i j * EW))
    (fun i j ↦ mul_nonneg (mul_nonneg htt hc) (mul_nonneg (hS i j) hEW)) ?_).trans
    (le_of_eq (sum_const_through (atS U (far e)) (atS U e.1) (t * t * c) EW S))
  intro f hf f' hf'
  calc t * t * QS w t e k ((U'.erase f).erase f') (insert (f, f') X)
      ≤ t * t * (c * (S f f' * EW)) := mul_le_mul_of_nonneg_left (h f hf f' hf') htt
    _ = t * t * c * (S f f' * EW) := by ring

/-- The sum over the subsets with three bonds through `e`. -/
theorem QS_zero_three_le {w : Plane4 → SU2Group → ℝ} {t ν E : ℝ} {N : ℕ} {e : Link3D M}
    {U : Finset (Link3D M)} (hS : Standing w t ν E N e U) {f₁ f₁' f₂ f₂' f₃ f₃' : Link3D M}
    (hf₁ : f₁ ∈ atS U (far e)) (hf₁' : f₁' ∈ atS (U.erase f₁) e.1)
    (hf₂ : f₂ ∈ atS ((U.erase f₁).erase f₁') (far e))
    (hf₂' : f₂' ∈ atS (((U.erase f₁).erase f₁').erase f₂) e.1)
    (hf₃ : f₃ ∈ atS ((((U.erase f₁).erase f₁').erase f₂).erase f₂') (far e))
    (hf₃' : f₃' ∈ atS (((((U.erase f₁).erase f₁').erase f₂).erase f₂').erase f₃) e.1) :
    QS w t e 0 ((((((U.erase f₁).erase f₁').erase f₂).erase f₂').erase f₃).erase f₃')
        (insert (f₃, f₃') (insert (f₂, f₂') (insert (f₁, f₁') ∅))) ≤
      hSix t ν N e f₁ f₁' f₂ f₂' f₃ f₃' *
        (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
  have hW0 : 0 ≤ wmean (M := M) w (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    wmean_nonneg hS.w0 (fun _ ↦ zero_le_one) fun _ ↦ zero_le_one
  have hEW : 0 ≤ E * wmean (M := M) w (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    mul_nonneg hS.E0 hW0
  have c1 := thruConfig_step hS.hends (thruConfig_empty hS.eU) hf₁ hf₁'
  have a1 := atEnds_step (atEnds_empty e) hf₁ hf₁'
  have c2 := thruConfig_step hS.hends c1 hf₂ hf₂'
  have a2 := atEnds_step a1 hf₂ hf₂'
  have c3 := thruConfig_step hS.hends c2 hf₃ hf₃'
  have a3 := atEnds_step a2 hf₃ hf₃'
  have m2 := Finset.mem_erase.mp (Finset.mem_erase.mp (mem_of_mem_atS hf₂)).2
  have m3 := Finset.mem_erase.mp (Finset.mem_erase.mp (mem_of_mem_atS hf₃)).2
  have h21 : f₂ ≠ f₁ := m2.1
  have h32 : f₃ ≠ f₂ := m3.1
  have h31 : f₃ ≠ f₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp m3.2).2).1
  have k21 : ((f₂, f₂') : Link3D M × Link3D M) ≠ (f₁, f₁') := fun h ↦ h21 (congrArg Prod.fst h)
  have k31 : ((f₃, f₃') : Link3D M × Link3D M) ≠ (f₁, f₁') := fun h ↦ h31 (congrArg Prod.fst h)
  have k32 : ((f₃, f₃') : Link3D M × Link3D M) ≠ (f₂, f₂') := fun h ↦ h32 (congrArg Prod.fst h)
  have hX : (insert (f₃, f₃') (insert (f₂, f₂') (insert (f₁, f₁')
      (∅ : Finset (Link3D M × Link3D M))))).erase (f₁, f₁') = {(f₃, f₃'), (f₂, f₂')} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      or_false]
    constructor
    · rintro ⟨hx, h | h | h⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hx
    · rintro (h | h)
      · exact ⟨fun h' ↦ k31 (h.symm.trans h'), Or.inl h⟩
      · exact ⟨fun h' ↦ k21 (h.symm.trans h'), Or.inr (Or.inl h)⟩
  have hk1 : ((f₁, f₁') : Link3D M × Link3D M) ∈ insert (f₃, f₃') (insert (f₂, f₂')
      (insert (f₁, f₁') (∅ : Finset (Link3D M × Link3D M)))) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hsub : (((((U.erase f₁).erase f₁').erase f₂).erase f₂').erase f₃).erase f₃' ⊆ U :=
    (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans
      ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))))
  have hq := QS_zero_le_GX hS hsub c3 a3 hk1
  rw [hX] at hq
  have hp := GX_pair_le hS.t0 hS.nu0 N e (uS e f₁) (vS e f₁') k32
  exact hq.trans (mul_le_mul_of_nonneg_right hp hEW)

/-- The last choice of a link at the far end and a link at the base. -/
theorem QS_one_three_le {w : Plane4 → SU2Group → ℝ} {t ν E : ℝ} {N : ℕ} {e : Link3D M}
    {U : Finset (Link3D M)} (hS : Standing w t ν E N e U) {f₁ f₁' f₂ f₂' : Link3D M}
    (hf₁ : f₁ ∈ atS U (far e)) (hf₁' : f₁' ∈ atS (U.erase f₁) e.1)
    (hf₂ : f₂ ∈ atS ((U.erase f₁).erase f₁') (far e))
    (hf₂' : f₂' ∈ atS (((U.erase f₁).erase f₁').erase f₂) e.1) :
    QS w t e 1 ((((U.erase f₁).erase f₁').erase f₂).erase f₂')
        (insert (f₂, f₂') (insert (f₁, f₁') ∅)) ≤
      t * t * 1 * ((∑ i ∈ atS U (far e), ∑ j ∈ atS U e.1, hSix t ν N e f₁ f₁' f₂ f₂' i j) *
        (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1))) := by
  have hW0 : 0 ≤ wmean (M := M) w (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    wmean_nonneg hS.w0 (fun _ ↦ zero_le_one) fun _ ↦ zero_le_one
  have hEW : 0 ≤ E * wmean (M := M) w (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    mul_nonneg hS.E0 hW0
  have hsub : (((U.erase f₁).erase f₁').erase f₂).erase f₂' ⊆ U :=
    (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
  exact QS_succ_le hS.t0 w hsub _ 0 zero_le_one hEW
    (fun i j ↦ hSix_nonneg hS.t0 hS.nu0 N e f₁ f₁' f₂ f₂' i j)
    fun f₃ hf₃ f₃' hf₃' ↦
      (QS_zero_three_le hS hf₁ hf₁' hf₂ hf₂' hf₃ hf₃').trans (le_of_eq (one_mul _).symm)

/-- The second choice of a link at the far end and a link at the base. -/
theorem QS_two_three_le {w : Plane4 → SU2Group → ℝ} {t ν E : ℝ} {N : ℕ} {e : Link3D M}
    {U : Finset (Link3D M)} (hS : Standing w t ν E N e U) {f₁ f₁' : Link3D M}
    (hf₁ : f₁ ∈ atS U (far e)) (hf₁' : f₁' ∈ atS (U.erase f₁) e.1) :
    QS w t e 2 ((U.erase f₁).erase f₁') (insert (f₁, f₁') ∅) ≤
      t * t * (t * t * 1) * ((∑ i ∈ atS U (far e), ∑ j ∈ atS U e.1,
          ∑ i' ∈ atS U (far e), ∑ j' ∈ atS U e.1, hSix t ν N e f₁ f₁' i j i' j') *
        (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1))) := by
  have hW0 : 0 ≤ wmean (M := M) w (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    wmean_nonneg hS.w0 (fun _ ↦ zero_le_one) fun _ ↦ zero_le_one
  have hEW : 0 ≤ E * wmean (M := M) w (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    mul_nonneg hS.E0 hW0
  have hsub : (U.erase f₁).erase f₁' ⊆ U :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  exact QS_succ_le hS.t0 w hsub _ 1 (mul_nonneg (mul_nonneg hS.t0 hS.t0) zero_le_one) hEW
    (fun i j ↦ Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
      hSix_nonneg hS.t0 hS.nu0 N e f₁ f₁' i j i' j')
    fun f₂ hf₂ f₂' hf₂' ↦ QS_one_three_le hS hf₁ hf₁' hf₂ hf₂'

/-- **Three bonds through the link, by the sums of the series over the links at its ends.** -/
theorem QS_three_le {w : Plane4 → SU2Group → ℝ} {t ν E : ℝ} {N : ℕ} {e : Link3D M}
    {U : Finset (Link3D M)} (hS : Standing w t ν E N e U) :
    QS w t e 3 U ∅ ≤ (t * t) ^ 3 * (2 * S6 t ν N e (atS U (far e)) (atS U e.1) *
      (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1))) := by
  have hW0 : 0 ≤ wmean (M := M) w (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    wmean_nonneg hS.w0 (fun _ ↦ zero_le_one) fun _ ↦ zero_le_one
  have hEW : 0 ≤ E * wmean (M := M) w (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    mul_nonneg hS.E0 hW0
  have h3 : QS w t e 3 U ∅ ≤
      t * t * (t * t * (t * t * 1)) * ((∑ i ∈ atS U (far e), ∑ j ∈ atS U e.1,
          ∑ i' ∈ atS U (far e), ∑ j' ∈ atS U e.1, ∑ i'' ∈ atS U (far e), ∑ j'' ∈ atS U e.1,
            hSix t ν N e i j i' j' i'' j'') *
        (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1))) :=
    QS_succ_le hS.t0 w (Finset.Subset.refl U) ∅ 2
      (mul_nonneg (mul_nonneg hS.t0 hS.t0)
        (mul_nonneg (mul_nonneg hS.t0 hS.t0) zero_le_one)) hEW
      (fun i j ↦ Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
        Finset.sum_nonneg fun i'' _ ↦ Finset.sum_nonneg fun j'' _ ↦
          hSix_nonneg hS.t0 hS.nu0 N e i j i' j' i'' j'')
      fun f₁ hf₁ f₁' hf₁' ↦ QS_two_three_le hS hf₁ hf₁'
  have hsum : ∑ i ∈ atS U (far e), ∑ j ∈ atS U e.1, ∑ i' ∈ atS U (far e), ∑ j' ∈ atS U e.1,
      ∑ i'' ∈ atS U (far e), ∑ j'' ∈ atS U e.1, hSix t ν N e i j i' j' i'' j'' =
      2 * S6 t ν N e (atS U (far e)) (atS U e.1) := by
    unfold S6
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ sum_hSix t ν N e _ _ i j
  rw [hsum] at h3
  refine h3.trans (le_of_eq ?_)
  ring

/-- **The spin three halves at a link, summed over the sets of the other links.** -/
theorem SP_three_le {w : Plane4 → SU2Group → ℝ} {t ν E : ℝ} {N : ℕ} {e : Link3D M}
    {U : Finset (Link3D M)} (hS : Standing w t ν E N e U) :
    SP w t e 3 U ∅ ≤ ((2 : ℝ) ^ 3 / ((3 + 1).factorial : ℝ)) ^ 2 *
      ((t * t) ^ 3 * (2 * S6 t ν N e (atS U (far e)) (atS U e.1) *
        (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)))) :=
  (SP_le_QS hS.hends hS.t0 hS.wc hS.w0 3 U ∅ (thruConfig_empty hS.eU) (atEnds_empty e)).trans
    (mul_le_mul_of_nonneg_left (QS_three_le hS) (sq_nonneg _))

end Three

end

end Aperanton.ThreeBondsThroughALinkByTheSeries4D
