/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D

/-!
# The chart link of the axial chart as the ordered product of the squares of its ladder

Namespace `Aperanton.ChartLinkOfTheAxialChartAsTheOrderedProductOfTheSquaresOfItsLadder4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The chart link `chartLink v x i` of root 2383 (the link `(x, i)` read between the axial frames
of its two ends, in the chart with the origin `v`), the square `square v y j i` of root 1723
(the plaquette `(j, i)` at `y` in the frame of `y`), and the coordinates `chartPotential`,
`chartField` of the two.

## What it holds

1. `chartLink_eq_link`: the chart link is the link of the axial gauge of the shifted
   configuration (root 1722). `chartLink_tree`: it is the unit when the coordinates of `x + v`
   below `i` vanish. `square_eq_links`: a square in the frame of its site is the product of
   its four chart links.
2. `chartLink_step`, THE STEP: for `j < i` and a site `x` whose chart coordinates below `j`
   vanish, `chartLink v (x + e_j) i = square v x j i * chartLink v x i`.
3. `chartLink_ladder`, THE LADDER: for every site `x` with the coordinate `i` of `x + v` below
   `M - 1` there is a list of pairs `(y, j)`, at most `height (x + v)` of them, such that at
   every configuration the chart link `(x, i)` is the ordered product of the squares
   `square v y j i` of the list; every pair of the list has `j < i`, the chart coordinates of
   `y` below `j` vanish, its coordinate `j` is below that of `x`, and its coordinates above `j`
   are those of `x`.
4. `chartPotential_ladder`, THE POTENTIAL TO FIRST ORDER: for that list, at every configuration
   and every coordinate `c`:
   `|chartPotential v x i c - Σ chartField v y j i c| ≤ n D`, with `n` the length of the list
   and `D` the sum of the deficits of its squares. `ladder_weighted`: `D` lies below plaquette
   defects with weights that are not negative and of total at most `n`.

## The domain of the theorems

SU(2) with its trace, the cubic torus of any side `M`. The step and the ladder are identities
at every configuration: no size of the field is asked and no measure. The ladder asks the
coordinate `i` of `x + v` below `M - 1` (the link does not wrap). The remainder of 4 is
quadratic in the field: it is at most the length of the ladder times the sum of the deficits.

## The controls

On a site whose chart coordinates below `i` vanish the ladder is empty and the potential is
zero (`chartLink_tree`): the links of the tree of the axial gauge. For `i = 0` every ladder is
empty. The ladder of `(x, i)` has `Σ_{j < i} (x + v)_j` squares when its pairs are distinct:
one for each unit of each coordinate below `i`.

## The field it works towards

THE FIELD IT WORKS TOWARDS: the coefficient of `1 / β` of Wilson's connected four-point
function of the cube field at a fixed lattice distance. The quadratic source `curlQuad` of the
curl equation of root 2383 carries the chart potentials of three links. With the ladder each
potential is a sum of chart fields up to a term of the second order, so the source is a
quadratic form of the chart field up to a term of the third order.
-/

namespace Aperanton.ChartLinkOfTheAxialChartAsTheOrderedProductOfTheSquaresOfItsLadder4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D
open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.AnnulusMeanSecondMomentBound4D
open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D
open Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "δ" => pairDeficit su2FundRep
variable {M : ℕ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "P" => Plaquette4D N
local notation "S" => Site4D N
local notation "axialLink" =>
  Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D.link

/-! ## Section 1. The chart link and the square -/

/-- The chart link is the link of the axial gauge of the shifted configuration. -/
theorem chartLink_eq_link (v x : S) (i : Fin 4) (U : Ω) :
    chartLink v x i U = axialLink (x + v) i (shiftConfig v U) := by
  dsimp only [chartLink, Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D.link,
    gaugeTransform4D, site, axial]
  rw [shiftSite4D_add, shiftConfig_apply]

/-- A square in the frame of its site is the product of its four chart links. -/
theorem square_eq_links (v x : S) {l k : Fin 4} (hlk : l ≠ k) (U : Ω) :
    square v x l k U = chartLink v x l U * chartLink v (shiftSite4D x l) k U *
      (chartLink v (shiftSite4D x k) l U)⁻¹ * (chartLink v x k U)⁻¹ := by
  unfold square inFrame chartLink
  unfold Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D.loop
  rw [shiftSite4D_comm x hlk]
  group

/-- The sum of the coordinates of the letters of a mapped list. -/
theorem linV_map {α : Type*} (g : α → G₂) (l : List α) (c : Fin 3) :
    linV (l.map g) c = (l.map fun e => coordinate c (g e)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change coordinate c (g a) + linV (l.map g) c =
      coordinate c (g a) + (l.map fun e => coordinate c (g e)).sum
    rw [ih]

variable [NeZero M]

/-- The chart links of the tree of the axial gauge are the unit. -/
theorem chartLink_tree (v x : S) (i : Fin 4) (hi : ((x + v) i).val + 1 < M)
    (h : ∀ k, k < i → ((x + v) k).val = 0) (U : Ω) : chartLink v x i U = 1 := by
  rw [chartLink_eq_link]
  exact axial_tree (x + v) i hi h (shiftConfig v U)

/-- THE STEP. For `j < i` and a site whose chart coordinates below `j` vanish, the chart link
`i` at the site moved by one step `j` is the square `(j, i)` at the site times the chart link
`i` at the site. -/
theorem chartLink_step (v x : S) {j i : Fin 4} (hji : j < i) (hj : ((x + v) j).val + 1 < M)
    (h : ∀ k, k < j → ((x + v) k).val = 0) (U : Ω) :
    chartLink v (shiftSite4D x j) i U = square v x j i U * chartLink v x i U := by
  have e1 : shiftSite4D x i + v = shiftSite4D (x + v) i := (shiftSite4D_add x v i).symm
  have t1 := chartLink_tree v x j hj h U
  have t2 : chartLink v (shiftSite4D x i) j U = 1 := by
    refine chartLink_tree v (shiftSite4D x i) j ?_ ?_ U
    · rw [e1, shiftSite4D_coord_val_of_ne (x + v) hji.ne]
      exact hj
    · intro k hk
      rw [e1, shiftSite4D_coord_val_of_ne (x + v) (hk.trans hji).ne]
      exact h k hk
  rw [square_eq_links v x hji.ne U, t1, t2]
  group

/-! ## Section 2. The ladder -/

theorem ladder_exists (v : S) (i : Fin 4) :
    ∀ n : ℕ, ∀ x : S, height (x + v) = n → ((x + v) i).val + 1 < M →
      ∃ l : List (S × Fin 4),
        (∀ U : Ω, chartLink v x i U =
          (l.map fun e : S × Fin 4 => square v e.1 e.2 i U).prod) ∧
        l.length ≤ n ∧
        ∀ e ∈ l, e.2 < i ∧ (∀ k, k < e.2 → ((e.1 + v) k).val = 0) ∧
          ((e.1 + v) e.2).val < ((x + v) e.2).val ∧
          ∀ k, e.2 < k → ((e.1 + v) k).val = ((x + v) k).val := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx hi
    by_cases hn : ∀ k, k < i → ((x + v) k).val = 0
    · exact ⟨[], fun U => chartLink_tree v x i hi hn U, Nat.zero_le _,
        fun e he => by simp at he⟩
    obtain ⟨j, hj, hp, hl⟩ := first_nonzero (x + v) i hn
    obtain ⟨Y, hY, hj', he⟩ := preceding (x + v) j hp
    obtain ⟨y, hy⟩ : ∃ y : S, y + v = Y := ⟨Y - v, sub_add_cancel Y v⟩
    have hxy : x = shiftSite4D y j := by
      have h1 : x + v = shiftSite4D y j + v := by rw [hY, ← hy, shiftSite4D_add]
      exact add_right_cancel h1
    have hjx : ((x + v) j).val = ((y + v) j).val + 1 := by
      rw [hy, hY]
      exact shiftSite4D_coord_val_of_lt Y j hj'
    have hsame : ∀ k, k ≠ j → ((y + v) k).val = ((x + v) k).val := fun k hk => by
      rw [hy, hY, shiftSite4D_coord_val_of_ne Y hk]
    have hdom : ∀ k, ((y + v) k).val ≤ ((x + v) k).val := fun k => by
      by_cases hk : k = j
      · rw [hk, hjx]
        exact Nat.le_succ _
      · exact (hsame k hk).le
    have hyj : ((y + v) j).val + 1 < M := by
      rw [hy]
      exact hj'
    have hyk : ∀ k, k < j → ((y + v) k).val = 0 := fun k hk => by
      rw [hsame k hk.ne]
      exact hl k hk
    have hyi : ((y + v) i).val + 1 < M := by
      rw [hsame i hj.ne']
      exact hi
    have hht : height (y + v) = height Y := by rw [hy]
    obtain ⟨l', hprod, hlen, hmem⟩ := ih (height Y) (by omega) y hht hyi
    refine ⟨(y, j) :: l', fun U => ?_, ?_, ?_⟩
    · have e1 : (((y, j) :: l').map fun e : S × Fin 4 => square v e.1 e.2 i U).prod =
          square v y j i U * (l'.map fun e : S × Fin 4 => square v e.1 e.2 i U).prod := rfl
      rw [e1, hxy, chartLink_step v y hj hyj hyk U, hprod U]
    · rw [List.length_cons]
      omega
    · intro e he'
      rcases List.mem_cons.mp he' with rfl | he''
      · have hlt : ((y + v) j).val < ((x + v) j).val := by omega
        exact ⟨hj, hyk, hlt, fun k hk => hsame k hk.ne'⟩
      · obtain ⟨m1, m2, m3, m4⟩ := hmem e he''
        have hje : j ≤ e.2 := by
          by_contra hlt
          have h0 := hyk e.2 (not_le.mp hlt)
          omega
        refine ⟨m1, m2, lt_of_lt_of_le m3 (hdom e.2), fun k hk => ?_⟩
        rw [m4 k hk]
        exact hsame k (lt_of_le_of_lt hje hk).ne'

/-- THE LADDER OF A CHART LINK. For a site `x` with the coordinate `i` of `x + v` below `M - 1`
there is a list of pairs `(y, j)`, at most `height (x + v)` of them, such that at every
configuration the chart link `(x, i)` is the ordered product of the squares `(j, i)` at the
sites `y`; every pair has `j < i`, the chart coordinates of `y` below `j` vanish, its
coordinate `j` is below that of `x`, and its coordinates above `j` are those of `x`. -/
theorem chartLink_ladder (v x : S) (i : Fin 4) (hi : ((x + v) i).val + 1 < M) :
    ∃ l : List (S × Fin 4),
      (∀ U : Ω, chartLink v x i U =
        (l.map fun e : S × Fin 4 => square v e.1 e.2 i U).prod) ∧
      l.length ≤ height (x + v) ∧
      ∀ e ∈ l, e.2 < i ∧ (∀ k, k < e.2 → ((e.1 + v) k).val = 0) ∧
        ((e.1 + v) e.2).val < ((x + v) e.2).val ∧
        ∀ k, e.2 < k → ((e.1 + v) k).val = ((x + v) k).val :=
  ladder_exists v i (height (x + v)) x rfl hi

/-! ## Section 3. The potential to first order -/

/-- The sum of the deficits of the squares of a list lies below plaquette defects with weights
that are not negative and of total at most the length of the list. -/
theorem ladder_weighted (v : S) (i : Fin 4) (l : List (S × Fin 4)) (hl : ∀ e ∈ l, e.2 ≠ i) :
    Weighted (l.length : ℝ)
      (fun U ↦ defSum (l.map fun e : S × Fin 4 => square v e.1 e.2 i U)) := by
  induction l with
  | nil =>
    refine ⟨fun _ => 0, fun _ => le_rfl, by simp, fun U => ?_⟩
    change (0 : ℝ) ≤ wsum (fun _ => 0) U
    exact wsum_nonneg (fun _ => le_rfl) U
  | cons a l ih =>
    obtain ⟨p, hp⟩ := loop_defect a.1 (hl a (List.mem_cons.mpr (Or.inl rfl)))
    have h1 : Weighted 1 (fun U ↦ δ 1 (square v a.1 a.2 i U)) :=
      Weighted.of_face p fun U ↦ (hp (site v a.1) U).le
    have h2 := ih fun e he => hl e (List.mem_cons.mpr (Or.inr he))
    refine ((h1.add h2).mono ?_).congr fun U ↦ rfl
    rw [List.length_cons]
    push_cast
    linarith

/-- THE POTENTIAL TO FIRST ORDER. For the ladder of a chart link, at every configuration and
every coordinate: the chart potential is the sum of the chart fields of the squares of the
ladder up to the length of the ladder times the sum of the deficits of its squares. -/
theorem chartPotential_ladder (v x : S) (i : Fin 4) (hi : ((x + v) i).val + 1 < M) :
    ∃ l : List (S × Fin 4),
      l.length ≤ height (x + v) ∧
      (∀ e ∈ l, e.2 < i ∧ (∀ k, k < e.2 → ((e.1 + v) k).val = 0) ∧
        ((e.1 + v) e.2).val < ((x + v) e.2).val ∧
        ∀ k, e.2 < k → ((e.1 + v) k).val = ((x + v) k).val) ∧
      ∀ (U : Ω) (c : Fin 3),
        |chartPotential v x i U c -
            (l.map fun e : S × Fin 4 => chartField v e.1 e.2 i U c).sum| ≤
          (l.length : ℝ) * defSum (l.map fun e : S × Fin 4 => square v e.1 e.2 i U) := by
  obtain ⟨l, hprod, hlen, hmem⟩ := chartLink_ladder v x i hi
  refine ⟨l, hlen, hmem, fun U c => ?_⟩
  have h1 := coord_prod_first (l.map fun e : S × Fin 4 => square v e.1 e.2 i U) c
  have h2 := wordSize_sq_le (l.map fun e : S × Fin 4 => square v e.1 e.2 i U)
  rw [List.length_map] at h2
  rw [← hprod U, linV_map] at h1
  exact h1.trans h2

end
end Aperanton.ChartLinkOfTheAxialChartAsTheOrderedProductOfTheSquaresOfItsLadder4D
