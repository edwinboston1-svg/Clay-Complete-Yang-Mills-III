/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LocalShiftUnwrapping4D
import Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

/-!
# Midpoint First-Block Plaquette Unwrapping, Single-Box `defectSlope` Covariance Representation,
# and Sector-Split / Sublevel `(UNB)` Bridges (`Aperanton.MidpointLocalShiftUnwrapping4D`)

Manual attack on `(UNB)` (`UnboundedCold`), closing the explicit open item in
`LocalShiftUnwrapping4D` ("That the plaquettes of `localShift` are functions of the first block is
not in this module") and eliminating `boxFull4D` completely from `defectSlope` on `L = m + 1 ≥ 2`.

`W = 0`: finite-volume Gibbs / transfer-block replica unwrapping and law of total covariance.

## What this file proves

- `MLSU1` (`plaquetteHolonomy4D_firstBlock_eq`, `sitePlaqSum_firstBlock_eq`):
  For every `m : ℕ`, interior time index `j₀ : Fin m`, spatial site `y : Site3D Ms`, and plane
  `pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}`, the plaquette holonomy based at
  `consSite4D (timeOf m j₀.castSucc) y` on `firstBlock G Ms m V` equals the plaquette holonomy
  based at `consSite4D (timeLo m j₀.castSucc) y` on `V` identically for every configuration `V` of
  `cons4 (2 * (m + 1)) Ms`. None of the 6 plaquettes touches the cut link `bC`.
- `MLSU2` (`swapInner_congr_boundary`):
  `swapInner s β Ms m (selfEquiv G Ms m x)` depends exclusively on `(bS x 0, bS x (Fin.last m),
  bC x)` and is strictly invariant under arbitrary modifications of interior spatial slices
  `bS x j` (`0 < j.val < m`) and interior temporal links `bI x j` (`j : Fin m`).
- `MLSU3` (`localShift_mul_swapMean_eq_neg_ymCov4D_interior`,
  `localShift_mul_exp_neg_swapDefect_eq_neg_ymCov4D_midpoint`):
  For every `m ≥ 1` (`L = m + 1 ≥ 2`) and every interior slice `j₀ : Fin m` (in particular the
  midpoint slice `midpointFin m = ⟨m / 2, ...⟩` at temporal distance `⌊m / 2⌋` from both seam
  slices `0` and `m`),
  `localShift s β (m + 1) * swapMean s β (spaceSides m) m =
    - ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (sitePlaqSum s (consSite4D (timeOf m j₀.castSucc) 0))
        (swapInner s β (spaceSides m) m)`.
- `MLSU4` (`defectSlope_eq_neg_sixteen_pow4_exp_swapDefect_mul_ymCov4D_midpoint`):
  Exact single-box representation of `defectSlope` on `cons4 (m + 1) (spaceSides m)` alone (`m ≥ 1`,
  `0 ≤ β`), with `boxFull4D` completely eliminated:
  `defectSlope s β (m + 1) = - 16 * ((m + 1 : ℕ) : ℝ) ^ 4 *
    exp (swapDefect4D G s β (m + 1)) *
    ymCov4D G s β (cons4 (m + 1) (spaceSides m)) (midpointPlaqSum s m)
      (swapInner s β (spaceSides m) m)`.
- `MLSU5` (`defectSlope_le_of_sublevel_midpoint_cov`,
  `unboundedCold_of_continuous_midpoint_swapInner_cov`):
  On the `1/75` sublevel (`exp (swapDefect4D) ≤ 2`), bounding `-ymCov4D(midpointPlaqSum, swapInner)`
  by `C β * (k + 1) / (32 * (2 ^ k * M) ^ 4)` for any continuous `C : ℝ → ℝ` (`2 ≤ M`, zero
  large-`β` uniformity required via `CWCS1b`) discharges `UnboundedCold (swapDefect4D G
  L₀.carrier.wilsonPlaq)`.
- `MLSU6` (`swapInner_beta_zero_eq_one`, `ymCov4D_midpoint_swapInner_beta_zero`):
  Exact `β = 0` sanity control (`swapInner s 0 Ms m U = 1` and zero covariance).

## What this file does not prove

It does not prove unconditionally that `-ymCov4D(midpointPlaqSum, swapInner)` decays as
`O(L ^ (-4) * log L)` on the `1/75` sublevel for non-abelian Wilson gauge theory; `MLSU5` takes
that single-box midpoint-to-seam covariance bound (`hcov`) as an explicit hypothesis by name.
`MLSU1`–`MLSU4` and `MLSU6` hold for every compact topological group `G`, the circle included.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.MidpointLocalShiftUnwrapping4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.Klitys Aperanton.DefectSlopeLocalShift4D
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

noncomputable section

section FirstBlockPlaquettes

variable (G : Type*) [Group G]

/-- Sum of `s` over all `6` positive plaquettes based at site `x` on `N`. -/
def sitePlaqSum {N : Fin 4 → ℕ} (s : G → ℝ) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, s (plaquetteHolonomy4D U (x, pq))

/-- Midpoint interior slice index `⟨m / 2, ...⟩ : Fin m` for `0 < m` (`L = m + 1 ≥ 2`), sitting at
    distance `⌊m / 2⌋` from slice `0` and `⌈m / 2⌉` from slice `m`. -/
def midpointFin (m : ℕ) (hm : 0 < m) : Fin m :=
  ⟨m / 2, Nat.div_lt_of_lt_mul (by omega)⟩

/-- The `6`-plaquette observable at spatial origin `0` on the midpoint slice `midpointFin m` of
    `cons4 (m + 1) (spaceSides m)`. -/
def midpointPlaqSum (s : G → ℝ) (m : ℕ) (hm : 0 < m)
    (U : Link4D (cons4 (m + 1) (spaceSides m)) → G) : ℝ :=
  sitePlaqSum G s (consSite4D (timeOf m (midpointFin m hm).castSucc) 0) U

theorem continuous_sitePlaqSum [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s) (x : Site4D N) :
    Continuous (sitePlaqSum G s x) :=
  continuous_finsetSum _ fun pq _ ↦ hs.comp (continuous_plaquetteHolonomy4D G (x, pq))

/-- **`MLSU1a` (`plaquetteHolonomy4D_firstBlock_eq`).**
    For every `j₀ : Fin m`, spatial site `y : Site3D Ms`, plane `pq`, and configuration `V` of
    `cons4 (2 * (m + 1)) Ms`, the plaquette at `(timeOf m j₀.castSucc, y)` of `firstBlock G Ms m V`
    equals the plaquette at `(timeLo m j₀.castSucc, y)` of `V`. -/
theorem plaquetteHolonomy4D_firstBlock_eq [MeasurableSpace G]
    (Ms : Fin 3 → ℕ) (m : ℕ) (j₀ : Fin m) (y : Site3D Ms)
    (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2})
    (V : Link4D (cons4 (2 * (m + 1)) Ms) → G) :
    plaquetteHolonomy4D (firstBlock G Ms m V) (consSite4D (timeOf m j₀.castSucc) y, pq) =
      plaquetteHolonomy4D V (consSite4D (timeLo m j₀.castSucc) y, pq) := by
  let p := (blockEquiv G Ms m).symm V
  have hV : V = blockEquiv G Ms m (p.1, p.2) := by
    change V = blockEquiv G Ms m p
    exact (MeasurableEquiv.apply_symm_apply (blockEquiv G Ms m) V).symm
  have hfb : firstBlock G Ms m V = selfEquiv G Ms m p.1 := rfl
  rw [hfb]
  conv_rhs => rw [hV]
  obtain ⟨s_eq, rfl⟩ := planeSplitEquiv.surjective pq
  rcases s_eq with a | ⟨⟨a, b⟩, hab⟩
  · -- Temporal-spatial plane `(0, Fin.succ a)`
    have hpq : planeSplitEquiv (Sum.inl a) = ⟨(0, Fin.succ a), Fin.succ_pos a⟩ := rfl
    rw [hpq]
    dsimp only [plaquetteHolonomy4D]
    rw [shiftSite4D_cons_zero, shiftSite4D_cons_succ, shiftSite4D_cons_zero, shiftSite4D_cons_succ,
      timeOf_castSucc_add_one, timeLo_castSucc_add_one]
    have h1 : selfEquiv G Ms m p.1 (consSite4D (timeOf m j₀.castSucc) y, 0) = bI p.1 j₀ y :=
      congrFun (timeAt_selfEquiv_inner G Ms m p.1 j₀) y
    have h1' : blockEquiv G Ms m (p.1, p.2) (consSite4D (timeLo m j₀.castSucc) y, 0) =
        bI p.1 j₀ y :=
      congrFun (timeAt_blockEquiv_lo_inner G Ms m p.1 p.2 j₀) y
    have h2 : selfEquiv G Ms m p.1 (consSite4D (timeOf m j₀.succ) y, Fin.succ a) =
        bS p.1 j₀.succ (y, a) :=
      congrFun (sliceAt_selfEquiv G Ms m p.1 j₀.succ) (y, a)
    have h2' : blockEquiv G Ms m (p.1, p.2) (consSite4D (timeLo m j₀.succ) y, Fin.succ a) =
        bS p.1 j₀.succ (y, a) :=
      congrFun (sliceAt_blockEquiv_lo G Ms m p.1 p.2 j₀.succ) (y, a)
    have h3 : selfEquiv G Ms m p.1
        (consSite4D (timeOf m j₀.castSucc) (shiftSite3D y a), 0) =
        bI p.1 j₀ (shiftSite3D y a) :=
      congrFun (timeAt_selfEquiv_inner G Ms m p.1 j₀) (shiftSite3D y a)
    have h3' : blockEquiv G Ms m (p.1, p.2)
        (consSite4D (timeLo m j₀.castSucc) (shiftSite3D y a), 0) =
        bI p.1 j₀ (shiftSite3D y a) :=
      congrFun (timeAt_blockEquiv_lo_inner G Ms m p.1 p.2 j₀) (shiftSite3D y a)
    have h4 : selfEquiv G Ms m p.1 (consSite4D (timeOf m j₀.castSucc) y, Fin.succ a) =
        bS p.1 j₀.castSucc (y, a) :=
      congrFun (sliceAt_selfEquiv G Ms m p.1 j₀.castSucc) (y, a)
    have h4' : blockEquiv G Ms m (p.1, p.2) (consSite4D (timeLo m j₀.castSucc) y, Fin.succ a) =
        bS p.1 j₀.castSucc (y, a) :=
      congrFun (sliceAt_blockEquiv_lo G Ms m p.1 p.2 j₀.castSucc) (y, a)
    rw [h1, h1', h2, h2', h3, h3', h4, h4']
  · -- Purely spatial plane `(Fin.succ a, Fin.succ b)`
    have hpq : planeSplitEquiv (Sum.inr ⟨(a, b), hab⟩) =
        ⟨(Fin.succ a, Fin.succ b), Fin.succ_lt_succ_iff.mpr hab⟩ := rfl
    rw [hpq]
    dsimp only [plaquetteHolonomy4D]
    rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ, shiftSite4D_cons_succ, shiftSite4D_cons_succ]
    have h1 : selfEquiv G Ms m p.1 (consSite4D (timeOf m j₀.castSucc) y, Fin.succ a) =
        bS p.1 j₀.castSucc (y, a) :=
      congrFun (sliceAt_selfEquiv G Ms m p.1 j₀.castSucc) (y, a)
    have h1' : blockEquiv G Ms m (p.1, p.2) (consSite4D (timeLo m j₀.castSucc) y, Fin.succ a) =
        bS p.1 j₀.castSucc (y, a) :=
      congrFun (sliceAt_blockEquiv_lo G Ms m p.1 p.2 j₀.castSucc) (y, a)
    have h2 : selfEquiv G Ms m p.1
        (consSite4D (timeOf m j₀.castSucc) (shiftSite3D y a), Fin.succ b) =
        bS p.1 j₀.castSucc (shiftSite3D y a, b) :=
      congrFun (sliceAt_selfEquiv G Ms m p.1 j₀.castSucc) (shiftSite3D y a, b)
    have h2' : blockEquiv G Ms m (p.1, p.2)
        (consSite4D (timeLo m j₀.castSucc) (shiftSite3D y a), Fin.succ b) =
        bS p.1 j₀.castSucc (shiftSite3D y a, b) :=
      congrFun (sliceAt_blockEquiv_lo G Ms m p.1 p.2 j₀.castSucc) (shiftSite3D y a, b)
    have h3 : selfEquiv G Ms m p.1
        (consSite4D (timeOf m j₀.castSucc) (shiftSite3D y b), Fin.succ a) =
        bS p.1 j₀.castSucc (shiftSite3D y b, a) :=
      congrFun (sliceAt_selfEquiv G Ms m p.1 j₀.castSucc) (shiftSite3D y b, a)
    have h3' : blockEquiv G Ms m (p.1, p.2)
        (consSite4D (timeLo m j₀.castSucc) (shiftSite3D y b), Fin.succ a) =
        bS p.1 j₀.castSucc (shiftSite3D y b, a) :=
      congrFun (sliceAt_blockEquiv_lo G Ms m p.1 p.2 j₀.castSucc) (shiftSite3D y b, a)
    have h4 : selfEquiv G Ms m p.1 (consSite4D (timeOf m j₀.castSucc) y, Fin.succ b) =
        bS p.1 j₀.castSucc (y, b) :=
      congrFun (sliceAt_selfEquiv G Ms m p.1 j₀.castSucc) (y, b)
    have h4' : blockEquiv G Ms m (p.1, p.2) (consSite4D (timeLo m j₀.castSucc) y, Fin.succ b) =
        bS p.1 j₀.castSucc (y, b) :=
      congrFun (sliceAt_blockEquiv_lo G Ms m p.1 p.2 j₀.castSucc) (y, b)
    rw [h1, h1', h2, h2', h3, h3', h4, h4']

/-- **`MLSU1b` (`sitePlaqSum_firstBlock_eq`).**
    The 6-plaquette sum at `(timeOf m j₀.castSucc, y)` of `firstBlock G Ms m V` equals the
    6-plaquette sum at `(timeLo m j₀.castSucc, y)` of `V`. -/
theorem sitePlaqSum_firstBlock_eq [MeasurableSpace G]
    (s : G → ℝ) (Ms : Fin 3 → ℕ) (m : ℕ) (j₀ : Fin m) (y : Site3D Ms)
    (V : Link4D (cons4 (2 * (m + 1)) Ms) → G) :
    sitePlaqSum G s (consSite4D (timeOf m j₀.castSucc) y) (firstBlock G Ms m V) =
      sitePlaqSum G s (consSite4D (timeLo m j₀.castSucc) y) V := by
  unfold sitePlaqSum
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [plaquetteHolonomy4D_firstBlock_eq G Ms m j₀ y pq V]

end FirstBlockPlaquettes

section BoundaryLocalityAndUnwrapping

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- **`MLSU2` (`swapInner_congr_boundary`).**
    `swapInner s β Ms m (selfEquiv G Ms m x)` depends ONLY on the bottom slice `bS x 0`, top slice
    `bS x (Fin.last m)`, and cut temporal links `bC x` — it is strictly independent of all interior
    slices and all interior temporal links `bI x j`. -/
theorem swapInner_congr_boundary (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (m : ℕ) {x₁ x₂ : Block G Ms m}
    (hb0 : bS x₁ 0 = bS x₂ 0) (hbm : bS x₁ (Fin.last m) = bS x₂ (Fin.last m))
    (hbC : bC x₁ = bC x₂) :
    swapInner s β Ms m (selfEquiv G Ms m x₁) = swapInner s β Ms m (selfEquiv G Ms m x₂) := by
  have hkS : kSelf (wilsonP s β) x₁ = kSelf (wilsonP s β) x₂ := by
    unfold kSelf; rw [hbC, hbm, hb0]
  have hsw : ∀ U' : Link4D (cons4 (m + 1) Ms) → G,
      swapWeight s β Ms m (selfEquiv G Ms m x₁) U' =
        swapWeight s β Ms m (selfEquiv G Ms m x₂) U' := by
    intro U'
    unfold swapWeight swapW kRaw
    rw [MeasurableEquiv.symm_apply_apply, MeasurableEquiv.symm_apply_apply, hkS, hbC, hbm, hb0]
  unfold swapInner
  congr 1
  funext U'
  exact hsw U'

private lemma ymExpect4D_sitePlaqSum_indep {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (x y : Site4D N) :
    ymExpect4D G s β N (sitePlaqSum G s x) = ymExpect4D G s β N (sitePlaqSum G s y) := by
  unfold sitePlaqSum
  rw [Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
      (fun (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) (U : Link4D N → G) ↦
        s (plaquetteHolonomy4D U (x, pq)))
      (fun pq _ ↦ hs.comp (continuous_plaquetteHolonomy4D G (x, pq))),
    Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
      (fun (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) (U : Link4D N → G) ↦
        s (plaquetteHolonomy4D U (y, pq)))
      (fun pq _ ↦ hs.comp (continuous_plaquetteHolonomy4D G (y, pq)))]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  obtain ⟨⟨a, b⟩, hab⟩ := pq
  exact Aperanton.PlaquetteLargeFieldRate4D.ymExpect4D_plaqVal_site_indep (G := G) (N := N) s β
    (fun r ↦ r) a b hab x y

omit [T2Space G] [SecondCountableTopology G] in
private lemma ymExpect4D_sitePlaqSum_zero_congr_sides
    {s : G → ℝ} (β : ℝ) {N₁ N₂ : Fin 4 → ℕ}
    [h1 : ∀ μ, NeZero (N₁ μ)] [h2 : ∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂) :
    ymExpect4D G s β N₁ (sitePlaqSum G s 0) = ymExpect4D G s β N₂ (sitePlaqSum G s 0) := by
  subst h
  have hh : h1 = h2 := Subsingleton.elim _ _
  subst hh
  rfl

/-- **`MLSU3a` (`localShift_mul_swapMean_eq_neg_ymCov4D_interior`).**
    For every `m : ℕ` and every interior slice index `j₀ : Fin m` (hence `0 < m`), `localShift` at
    side `m + 1` multiplied by `swapMean` equals minus the half-box covariance of `sitePlaqSum` at
    `(timeOf m j₀.castSucc, 0)` with `swapInner`. -/
theorem localShift_mul_swapMean_eq_neg_ymCov4D_interior
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m : ℕ) (j₀ : Fin m) :
    localShift (G := G) s β (m + 1) * swapMean (G := G) s β (spaceSides m) m =
      -ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (sitePlaqSum G s (consSite4D (timeOf m j₀.castSucc) 0))
        (swapInner s β (spaceSides m) m) := by
  have hL : 0 < m + 1 := Nat.succ_pos m
  have : NeZero (m + 1) := ⟨hL.ne'⟩
  have : NeZero (2 * (m + 1)) := ⟨Nat.mul_ne_zero two_ne_zero hL.ne'⟩
  have hls : localShift (G := G) s β (m + 1) =
      ymExpect4D G s β (boxHalf4D (m + 1)) (sitePlaqSum G s 0) -
        ymExpect4D G s β (boxFull4D (m + 1)) (sitePlaqSum G s 0) := by
    rw [localShift_of_pos s β hL]
    unfold sitePlaqSum
    rw [Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
        (fun (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) (U : Link4D (boxHalf4D (m + 1)) → G) ↦
          s (plaquetteHolonomy4D U (0, pq)))
        (fun pq _ ↦ hs.comp (continuous_plaquetteHolonomy4D G (0, pq))),
      Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
        (fun (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) (U : Link4D (boxFull4D (m + 1)) → G) ↦
          s (plaquetteHolonomy4D U (0, pq)))
        (fun pq _ ↦ hs.comp (continuous_plaquetteHolonomy4D G (0, pq))),
      Finset.sum_sub_distrib]
  have hh_eq : boxHalf4D (m + 1) = cons4 (m + 1) (spaceSides m) := boxHalf4D_eq_cons4 (m + 1)
  have hf_eq : boxFull4D (m + 1) = cons4 (2 * (m + 1)) (spaceSides m) :=
    boxFull4D_eq_cons4 (m + 1)
  rw [hls,
    ymExpect4D_sitePlaqSum_zero_congr_sides G β hh_eq,
    ymExpect4D_sitePlaqSum_zero_congr_sides G β hf_eq,
    ymExpect4D_sitePlaqSum_indep G hs β 0 (consSite4D (timeOf m j₀.castSucc) 0),
    ymExpect4D_sitePlaqSum_indep G hs β 0 (consSite4D (timeLo m j₀.castSucc) 0)]
  have hfb_fun : sitePlaqSum G s (consSite4D (timeLo m j₀.castSucc) (0 : Site3D (spaceSides m))) =
      fun V : Link4D (cons4 (2 * (m + 1)) (spaceSides m)) → G ↦
        sitePlaqSum G s (consSite4D (timeOf m j₀.castSucc) 0)
          (firstBlock G (spaceSides m) m V) := by
    funext V
    exact (sitePlaqSum_firstBlock_eq G s (spaceSides m) m j₀ 0 V).symm
  rw [hfb_fun]
  have hφ_cont : Continuous
      (sitePlaqSum G s (consSite4D (timeOf m j₀.castSucc) (0 : Site3D (spaceSides m)))) :=
    continuous_sitePlaqSum G hs _
  have huw := unwrap_covariance (G := G) hs β (spaceSides m) m hφ_cont
  rw [huw]
  unfold ymCov4D swapMean
  ring

/-- **`MLSU3b` (`localShift_mul_exp_neg_swapDefect_eq_neg_ymCov4D_midpoint`).**
    Midpoint specialization at `midpointFin m hm`: `localShift * exp(-swapDefect4D) =
    -ymCov4D(midpointPlaqSum, swapInner)` for `0 < m` and `0 ≤ β`. -/
theorem localShift_mul_exp_neg_swapDefect_eq_neg_ymCov4D_midpoint
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 0 < m) :
    localShift (G := G) s β (m + 1) * Real.exp (-(swapDefect4D G s β (m + 1))) =
      -ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m) := by
  rw [exp_neg_swapDefect4D (G := G) hs hβ m]
  exact localShift_mul_swapMean_eq_neg_ymCov4D_interior G hs β m (midpointFin m hm)

/-- **`MLSU4` (`defectSlope_eq_neg_sixteen_pow4_exp_swapDefect_mul_ymCov4D_midpoint`).**
    Exact single-box representation of `defectSlope` on `cons4 (m + 1) (spaceSides m)` alone
    (`0 < m`, `0 ≤ β`), eliminating `boxFull4D` completely. -/
theorem defectSlope_eq_neg_sixteen_pow4_exp_swapDefect_mul_ymCov4D_midpoint
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 0 < m) :
    defectSlope (G := G) s β (m + 1) =
      -16 * ((m + 1 : ℕ) : ℝ) ^ 4 * Real.exp (swapDefect4D G s β (m + 1)) *
        ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m) := by
  have hexp_id := localShift_mul_exp_neg_swapDefect_eq_neg_ymCov4D_midpoint G hs hβ hm
  have hmul := congrArg (fun t ↦ t * Real.exp (swapDefect4D G s β (m + 1))) hexp_id
  have hcancel : localShift (G := G) s β (m + 1) * Real.exp (-(swapDefect4D G s β (m + 1))) *
      Real.exp (swapDefect4D G s β (m + 1)) = localShift (G := G) s β (m + 1) := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hcancel] at hmul
  rw [defectSlope_eq_localShift (G := G) hs β (m + 1), hmul]
  ring

/-! ## Section 3 (`MLSU5`, `MLSU6`). Sublevel `(UNB)` bridge and `β = 0` sanity control -/

private lemma exp_one_div_seventy_five_le_two : Real.exp ((1 : ℝ) / 75) ≤ 2 := by
  have h1 : (1 : ℝ) - 1 / 75 = 74 / 75 := by norm_num
  have hlog := Real.add_one_le_exp (-(1 / 75 : ℝ))
  have hexp_neg : (74 : ℝ) / 75 ≤ Real.exp (-(1 / 75 : ℝ)) := by linarith
  have hpos : 0 < Real.exp (-(1 / 75 : ℝ)) := Real.exp_pos _
  have hprod : Real.exp ((1 : ℝ) / 75) * Real.exp (-(1 / 75 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hexp_neg (Real.exp_pos ((1 : ℝ) / 75)).le
  rw [hprod] at hmul
  linarith

/-- **`MLSU5a` (`defectSlope_le_of_sublevel_midpoint_cov`).**
    On the `1/75` sublevel (`0 ≤ β`, `0 < m`, `swapDefect4D ≤ 1/75`), if
    `-ymCov4D(midpointPlaqSum, swapInner) ≤ δ` (`0 ≤ δ`), then
    `defectSlope s β (m + 1) ≤ 32 * (m + 1) ^ 4 * δ`. -/
theorem defectSlope_le_of_sublevel_midpoint_cov
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 0 < m)
    (hsub : swapDefect4D G s β (m + 1) ≤ 1 / 75) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcov : -ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m) ≤ δ) :
    defectSlope (G := G) s β (m + 1) ≤ 32 * ((m + 1 : ℕ) : ℝ) ^ 4 * δ := by
  rw [defectSlope_eq_neg_sixteen_pow4_exp_swapDefect_mul_ymCov4D_midpoint G hs hβ hm]
  have hexp_le : Real.exp (swapDefect4D G s β (m + 1)) ≤ 2 :=
    (Real.exp_le_exp.mpr hsub).trans exp_one_div_seventy_five_le_two
  have hexp_pos : 0 ≤ Real.exp (swapDefect4D G s β (m + 1)) := (Real.exp_pos _).le
  have h16_nn : 0 ≤ (16 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 4 := by positivity
  have hrew : -16 * ((m + 1 : ℕ) : ℝ) ^ 4 * Real.exp (swapDefect4D G s β (m + 1)) *
      ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m) =
      (16 * ((m + 1 : ℕ) : ℝ) ^ 4) * Real.exp (swapDefect4D G s β (m + 1)) *
        (-ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m)) := by ring
  rw [hrew]
  by_cases hneg_nn :
      0 ≤ -ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m)
  · calc (16 * ((m + 1 : ℕ) : ℝ) ^ 4) * Real.exp (swapDefect4D G s β (m + 1)) *
          (-ymCov4D G s β (cons4 (m + 1) (spaceSides m))
            (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m))
        ≤ (16 * ((m + 1 : ℕ) : ℝ) ^ 4) * 2 * δ := by
          have h1 : (16 * ((m + 1 : ℕ) : ℝ) ^ 4) * Real.exp (swapDefect4D G s β (m + 1)) ≤
              (16 * ((m + 1 : ℕ) : ℝ) ^ 4) * 2 :=
            mul_le_mul_of_nonneg_left hexp_le h16_nn
          exact mul_le_mul h1 hcov hneg_nn (by positivity)
      _ = 32 * ((m + 1 : ℕ) : ℝ) ^ 4 * δ := by ring
  · push Not at hneg_nn
    have hnonpos : (16 * ((m + 1 : ℕ) : ℝ) ^ 4) * Real.exp (swapDefect4D G s β (m + 1)) *
        (-ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h16_nn hexp_pos) hneg_nn.le
    exact hnonpos.trans (by positivity)

/-- **`MLSU5b` (`unboundedCold_of_continuous_midpoint_swapInner_cov`).**
    Single-box `(UNB)` reduction on `cons4 (2^k * M) (spaceSides (2^k * M - 1))` (`2 ≤ M`) with
    a continuous coupling prefactor `C : ℝ → ℝ` (zero large-`β` uniformity required). -/
theorem unboundedCold_of_continuous_midpoint_swapInner_cov
    (L₀ : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM2 : 2 ≤ M)
    {C : ℝ → ℝ} (hC_cont : Continuous C) (hC_nn : ∀ β, 0 ≤ β → 0 ≤ C β)
    (hcov : ∀ (k m : ℕ) (hm : 0 < m) (β : ℝ),
      m + 1 = 2 ^ k * M →
      lastColdOf G L₀ (2 ^ k * M) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      -ymCov4D G L₀.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
          (midpointPlaqSum G L₀.carrier.wilsonPlaq m hm)
          (swapInner L₀.carrier.wilsonPlaq β (spaceSides m) m) ≤
        C β * ((k : ℝ) + 1) / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) := by
  have hM_pos : 0 < M := by omega
  refine unboundedCold_of_continuous_linear_slopes G L₀ hM_pos hC_cont fun k β hlast h75 ↦ ?_
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 two_pos
  have hNk2 : 2 ≤ 2 ^ k * M := le_trans hM2 (Nat.le_mul_of_pos_left M hpow)
  have hNk_pos : 0 < 2 ^ k * M := by omega
  set m : ℕ := 2 ^ k * M - 1
  have hm_succ : m + 1 = 2 ^ k * M := by omega
  have hm_pos : 0 < m := by omega
  have hβ_nn : 0 ≤ β := le_trans (lastColdOf_pos G L₀ hNk_pos).le hlast
  have hsub : swapDefect4D G L₀.carrier.wilsonPlaq β (m + 1) ≤ 1 / 75 := by
    rwa [hm_succ]
  have hδ_nn : 0 ≤ C β * ((k : ℝ) + 1) / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4) :=
    div_nonneg (mul_nonneg (hC_nn β hβ_nn) (by positivity)) (by positivity)
  have hc := hcov k m hm_pos β hm_succ hlast h75
  have hsl := defectSlope_le_of_sublevel_midpoint_cov G L₀.carrier.continuous_wilsonPlaq
    hβ_nn hm_pos hsub hδ_nn hc
  rw [hm_succ] at hsl
  have hden_ne : (32 : ℝ) * ((2 ^ k * M : ℕ) : ℝ) ^ 4 ≠ 0 := by
    have hpos : (0 : ℝ) < ((2 ^ k * M : ℕ) : ℝ) := Nat.cast_pos.mpr hNk_pos
    positivity
  have halg : 32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4 *
      (C β * ((k : ℝ) + 1) / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) =
      C β * ((k : ℝ) + 1) := mul_div_cancel₀ _ hden_ne
  rwa [halg] at hsl

/-- **`MLSU6a` (`swapInner_beta_zero_eq_one`).**
    At `β = 0`, `swapInner s 0 Ms m U = 1` identically at every configuration `U`. -/
theorem swapInner_beta_zero_eq_one {s : G → ℝ} (hs : Continuous s)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    (U : Link4D (cons4 (m + 1) Ms) → G) :
    swapInner s 0 Ms m U = 1 := by
  have htemp : ∀ (τ : Site3D Ms → G) (V V' : Link3D Ms → G),
      tempW G (wilsonP s 0) τ V V' = 1 := fun τ V V' ↦ by
    unfold tempW wilsonP
    simp
  have hsw : ∀ U' : Link4D (cons4 (m + 1) Ms) → G, swapWeight s 0 Ms m U U' = 1 := fun U' ↦ by
    unfold swapWeight swapW kRaw kSelf
    simp [htemp]
  unfold swapInner
  simp_rw [hsw]
  exact ymExpect4D_const G hs 0 (cons4 (m + 1) Ms) 1

/-- **`MLSU6b` (`ymCov4D_midpoint_swapInner_beta_zero`).**
    At `β = 0`, the half-box covariance of `midpointPlaqSum` and `swapInner` vanishes
    identically. -/
theorem ymCov4D_midpoint_swapInner_beta_zero {s : G → ℝ} (hs : Continuous s)
    {m : ℕ} (hm : 0 < m) :
    ymCov4D G s 0 (cons4 (m + 1) (spaceSides m))
      (midpointPlaqSum G s m hm) (swapInner s 0 (spaceSides m) m) = 0 := by
  unfold ymCov4D
  have h1 : (fun U : Link4D (cons4 (m + 1) (spaceSides m)) → G ↦
      midpointPlaqSum G s m hm U * swapInner s 0 (spaceSides m) m U) =
      midpointPlaqSum G s m hm := by
    funext U
    rw [swapInner_beta_zero_eq_one G hs (spaceSides m) m U, mul_one]
  have h2 : ymExpect4D G s 0 (cons4 (m + 1) (spaceSides m)) (swapInner s 0 (spaceSides m) m) =
      1 := by
    have hfun : swapInner (G := G) s 0 (spaceSides m) m = fun _ ↦ 1 :=
      funext (swapInner_beta_zero_eq_one G hs (spaceSides m) m)
    rw [hfun]
    exact ymExpect4D_const G hs 0 (cons4 (m + 1) (spaceSides m)) 1
  rw [h1, h2, mul_one, sub_self]

end BoundaryLocalityAndUnwrapping

end

end Aperanton.MidpointLocalShiftUnwrapping4D
