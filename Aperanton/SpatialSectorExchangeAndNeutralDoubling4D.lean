/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D
import Aperanton.SwapDefectSlope4D
import Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D

/-!
# Spatial Sector Exchange, Quadratic Neutral Time-Doubling, and the Sharp `1 / 70` Bar
  (`Aperanton.SpatialSectorExchangeAndNeutralDoubling4D`, `SXN1`–`SXN5`)

`W = 0`: reflection/Gram positivity of magnetically twisted 3D slice insertions, log-convexity of
power sums of non-negative numbers (`SwapDefectEverySide.powerSum_exchange`), Cauchy–Schwarz on four
magnetic blocks (`SwapDefectSpine.sum_sq_le_sq_sum`), `SwapDefectSpine.theorem_B_sharp`, and
rational Padé bounds on `SwapDefectSpine.B_sharp`.

## What this file proves

`Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D` (`STX1`–`STX5`) proved the exchange law of
every electric-flux sector in the **time** axis `0` (`cons4 L Ms`) over a fixed spatial slice `Ms`,
leaving open both the **spatial** slice variation of the neutral sector and the quadratic
time-doubling / hotter-bar contraction toward `L-IZ-DRESS` and `NeutralColdFluxPointHyp`.

* **`SXN1` (`insGram_posSemidef`, `diagonal_sliceSign_mul_insGram`,
  `twPolyPartition_spatial_eq_trace`):**
  For any non-negative continuous 3D slice insertion `o`, `SliceInsertionTrace4D.insGram` is
  Hermitian and positive semidefinite (`PosSemidef`), and commutes with `Matrix.diagonal (sliceSign
  η)` whenever `o` is invariant under `sliceShift`. Swapping axis `0` with any spatial axis
  `Fin.succ j` (`j : Fin 3`) decomposes `timeTwist 0 z` on `cons4 T (Function.update Ms j X)` into
  a single electric sign matrix `sliceSign (elEta G η j)` at step `0` and an `x`-independent
  non-negative 3D magnetic slice ratio `magSliceRatio`, expressing `twPolyPartition` as
  `(Matrix.diagonal (sliceSign (elEta η j)) * (insGram ... magSliceRatio) ^ X).trace`.
* **`SXN2` (`Zt_spatial_exchange_of_el_one`, `magSubsector_spatial_exchange`,
  `sector_zero_spatial_exchange`, `su2_sector_zero_spatial_exchange`):**
  Dual to `STX3` (`sector_exchange` in time), the neutral sector `sector G (charPlaq G R) β ... 0`
  satisfies the **exact spatial exchange law** in every spatial direction `j : Fin 3`:
  `sector ... (X + p) 0 * sector ... (X + r) 0 ≤ sector ... X 0 * sector ... (X + p + r) 0`,
  and each paired magnetic subsector `magSubsector` obeys both spatial exchange and non-negative
  doubling `magSubsector (2 * X) ≤ (magSubsector X) ^ 2`.
* **`SXN3` (`spatialNeutralDefect`, `neg_log_four_le_spatialNeutralDefect`,
  `spatialNeutralDefect_antitone`, `Zt_eq_wilsonPartition4D_mul_ymExpect4D`,
  `su2_magnetic_walsh_dominance`):**
  Along any spatial direction `j : Fin 3`, `spatialNeutralDefect` has the unconditional sharp lower
  floor `-Real.log 4` (`sector ... (2 * X) 0 ≤ 4 * (sector ... X 0) ^ 2`) and is **antitone in the
  spatial side `X` with no bar**. On `SU2Group`, strict positivity of twisted expectations on
  `ymExpect4D` enforces unconditional Walsh–Hadamard magnetic dominance
  `sector 010 + sector 011 < sector 000 + sector 001`.
* **`SXN4` (`slabNeutralDefect_double_le_B_map`, `slabNeutralDefect_double_le_B_sharp`,
  `fluxSum_double_le_of_slabNeutralDefect`):**
  Upgrades `STX4`'s linear time monotonicity on a slab to **quadratic contraction**:
  `slabNeutralDefect ... (2 * L) Ms τ ≤ B_map (slabNeutralDefect ... L Ms τ)` unconditionally and
  `≤ B_sharp (slabNeutralDefect ... L Ms τ)` below `Real.log 2`, paired with quadratic flux-sum
  squaring `fluxSum (cons4 (2 * L) Ms) ≤ exp (slabNeutralDefect L Ms) * (fluxSum (cons4 L Ms)) ^ 2`.
* **`SXN5` (`bar_seventy_sharp`, `one_div_sixty_nine_lt_F_4d_sharp`,
  `swapDefect4D_sixteen_mul_le_eighty_of_le_seventy`,
  `su2_hotterBar70_implies_neutralCold160_and_flux325`,
  `unboundedCold_of_hotterBar70`):**
  Identifies **`1 / 70`** as the **exact sharpest unit-fraction contracting bar** in `ℕ` of the
  kernel's 4D 7-step recursion (`F_4d_sharp (1 / 70) < 1 / 70` whereas
  `1 / 69 < F_4d_sharp (1 / 69)`), strictly hotter than `1 / 80` and `1 / 75` (widening the
  sublevel step budget `1 / 70 - 1 / 80 = 1 / 560` by `15 / 7 > 2.14x` over `1 / 1200`), and proves
  that `su2NeutralDefect β L + 2 * log (1 + su2FluxHalf β L) ≤ 1 / 70` contracts by `256 * L` into
  `SectorCold ... 0 (1 / 160)` and `su2FluxHalf ≤ 1 / 325` (`NeutralColdFluxPointHyp` / `(UNB)`).

## What this file does not prove

The spatial neutral defect `spatialNeutralDefect` satisfies the lower bound `-Real.log 4`
(`Z_0(T, 2X) ≤ 4 Z_0(T, X)^2`), which is the opposite direction from upper-bounding
`su2NeutralDefect β (2 * L)` from `su2NeutralDefect β L` alone without flux control (`Z_0` breaks
4D `SymBox` between electric `(0, i)` and magnetic `(i, j)` planes). Every cold-box consequence in
`SXN5` requires an input box at or below the hotter bar `1 / 70`; no lattice coupling above the
strong-coupling window is shown to reach `1 / 70` here.

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang-Mills mass gap is
not proved.
-/

set_option autoImplicit false

namespace Aperanton.SpatialSectorExchangeAndNeutralDoubling4D

open Filter Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSlab4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D

noncomputable section

/-! ## Section 1 (`SXN1`): Positive Semidefiniteness of `insGram` & Spatial Twist Trace -/

section InsGramPos

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- `insGram` of any real-valued 3D slice observable is symmetric (`IsHermitian`). -/
lemma insGram_isHermitian (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (o : (Link3D Ms → G) → ℝ) :
    (insGram G Ms R β (K := K) o).IsHermitian := by
  ext Γ Δ
  simp only [Matrix.conjTranspose_apply, star_trivial, insGram]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  ring

/-- **`SXN1a` (`insGram_posSemidef`).** For any continuous non-negative 3D slice observable
`0 ≤ o V`, `insGram G Ms R β o` is positive semidefinite. -/
theorem insGram_posSemidef (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) {o : (Link3D Ms → G) → ℝ}
    (ho_cont : Continuous o) (ho_nn : ∀ V, 0 ≤ o V) :
    (insGram G Ms R β (K := K) o).PosSemidef := by
  classical
  set T := insGram G Ms R β (K := K) o
  set hT := insGram_isHermitian G Ms R β (K := K) o
  refine hT.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ ?_
  set U : Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ := hT.eigenvectorUnitary.1
  have hspec : T = U * diagonal hT.eigenvalues * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      hT.spectral_theorem
  have hUU : Uᴴ * U = 1 := (Unitary.mem_iff.mp hT.eigenvectorUnitary.2).1
  have hdiag : Uᴴ * T * U = diagonal hT.eigenvalues := by
    calc Uᴴ * T * U = Uᴴ * (U * diagonal hT.eigenvalues * Uᴴ) * U := by rw [hspec]
      _ = (Uᴴ * U) * diagonal hT.eigenvalues * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = diagonal hT.eigenvalues := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hii : hT.eigenvalues i = (Uᴴ * T * U) i i := by
    rw [hdiag, diagonal_apply_eq]
  rw [hii]
  have hexp : (Uᴴ * T * U) i i =
      ∑ Γ : SliceMode Ms d K, ∑ Δ : SliceMode Ms d K, U Γ i * T Γ Δ * U Δ i := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hexp]
  have hint_fn : ∀ Γ Δ : SliceMode Ms d K,
      Integrable (fun V : Link3D Ms → G ↦
        U Γ i * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V) * U Δ i)
        (sliceHaar3D G Ms) := fun Γ Δ ↦
    ((continuous_const.mul (((continuous_avgSliceFeat G R β Γ).mul
      (continuous_avgSliceFeat G R β Δ)).mul ho_cont)).mul
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm : ∀ Γ Δ : SliceMode Ms d K,
      U Γ i * T Γ Δ * U Δ i =
        ∫ V : Link3D Ms → G,
          U Γ i * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V) * U Δ i
          ∂(sliceHaar3D G Ms) := by
    intro Γ Δ
    simp only [T, insGram]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const]
  simp_rw [hterm]
  have hint_inner : ∀ Γ : SliceMode Ms d K,
      Integrable (fun V : Link3D Ms → G ↦ ∑ Δ : SliceMode Ms d K,
        U Γ i * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V) * U Δ i)
        (sliceHaar3D G Ms) :=
    fun Γ ↦ MeasureTheory.integrable_finsetSum Finset.univ (fun Δ _ ↦ hint_fn Γ Δ)
  simp_rw [← MeasureTheory.integral_finsetSum Finset.univ (fun Δ _ ↦ hint_fn _ Δ)]
  rw [← MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_inner Γ)]
  refine MeasureTheory.integral_nonneg fun V ↦ ?_
  have hsq : (∑ Γ : SliceMode Ms d K, ∑ Δ : SliceMode Ms d K,
        U Γ i * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V) * U Δ i) =
      (∑ Γ : SliceMode Ms d K, U Γ i * avgSliceFeat G R β Γ V) ^ 2 * o V := by
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Δ _ ↦ ?_
    ring
  rw [hsq]
  exact mul_nonneg (sq_nonneg _) (ho_nn V)

/-- Entrywise sign covariance of `insGram` when `o` is invariant under `sliceShift`. -/
lemma insGram_sign {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    {o : (Link3D Ms → G) → ℝ} (ho_cont : Continuous o)
    (ho_shift : ∀ V : Link3D Ms → G, o (sliceShift G z V) = o V)
    (Γ Δ : SliceMode Ms d K) :
    insGram G Ms R β o Γ Δ = sliceSign η Γ * sliceSign η Δ * insGram G Ms R β o Γ Δ := by
  have hmp := measurePreserving_sliceShift G (Ms := Ms) z
  have hcont : Continuous (fun V : Link3D Ms → G ↦
      avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V) :=
    ((continuous_avgSliceFeat G R β Γ).mul (continuous_avgSliceFeat G R β Δ)).mul ho_cont
  have hmap := integral_map (μ := sliceHaar3D G Ms) hmp.measurable.aemeasurable
    (f := fun V : Link3D Ms → G ↦ avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V)
    (by rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  simp_rw [avgSliceFeat_sliceShift G R β hz hρ, ho_shift] at hmap
  change (∫ V : Link3D Ms → G, avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V
      ∂(sliceHaar3D G Ms)) =
    sliceSign η Γ * sliceSign η Δ *
      ∫ V : Link3D Ms → G, avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V
        ∂(sliceHaar3D G Ms)
  rw [← integral_const_mul]
  exact hmap.trans (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring))

/-- **`SXN1b` (`diagonal_sliceSign_mul_insGram`).** `Matrix.diagonal (sliceSign η)` commutes with
`insGram G Ms R β o` whenever `o` is invariant under `sliceShift`. -/
theorem diagonal_sliceSign_mul_insGram {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ}
    [DecidableEq (SliceMode Ms d K)] (R : ContUnitaryRep G d) (β : ℝ)
    {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ b, η b = 1 ∨ η b = -1)
    {o : (Link3D Ms → G) → ℝ} (ho_cont : Continuous o)
    (ho_shift : ∀ V : Link3D Ms → G, o (sliceShift G z V) = o V) :
    Matrix.diagonal (sliceSign (Ms := Ms) (d := d) (K := K) η) * insGram G Ms R β (K := K) o =
      insGram G Ms R β (K := K) o * Matrix.diagonal (sliceSign (Ms := Ms) (d := d) (K := K) η) := by
  ext Γ Δ
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  have h := insGram_sign G R β hz hρ ho_cont ho_shift Γ Δ
  have hΓ := sliceSign_mul_self hη Γ
  calc sliceSign η Γ * insGram G Ms R β o Γ Δ
      = sliceSign η Γ * (sliceSign η Γ * sliceSign η Δ * insGram G Ms R β o Γ Δ) := by rw [← h]
    _ = (sliceSign η Γ * sliceSign η Γ) * (sliceSign η Δ * insGram G Ms R β o Γ Δ) := by ring
    _ = insGram G Ms R β o Γ Δ * sliceSign η Δ := by rw [hΓ]; ring

end InsGramPos

section SpatialTwistTrace

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Electric component of a temporal twist `z : Fin 4 → G` along spatial axis `j : Fin 3`. -/
def elTwist {G : Type*} [One G] (j : Fin 3) (z : Fin 4 → G) : Fin 4 → G :=
  @Fin.cases 3 (fun _ ↦ G) 1 (fun b ↦ if b = j then z (Fin.succ j) else 1)

/-- Sign vector of `elTwist j z`. -/
def elEta (j : Fin 3) (η : Fin 3 → ℝ) (b : Fin 3) : ℝ :=
  if b = j then η j else 1

/-- Magnetic 3D plaquette twist induced on the cross-section `Plaquette3D M` when axis `0` and
`Fin.succ j` are swapped. -/
def magPlaqTwist {G : Type*} [One G] {M : Fin 3 → ℕ} (j : Fin 3) (z : Fin 4 → G)
    (p3 : Plaquette3D M) : G :=
  if p3.2.1.1 = j then
    if p3.1 j = 0 ∧ p3.1 p3.2.1.2 = 0 then z (Fin.succ p3.2.1.2) else 1
  else if p3.2.1.2 = j then
    if p3.1 j = 0 ∧ p3.1 p3.2.1.1 = 0 then z (Fin.succ p3.2.1.1) else 1
  else 1

/-- Magnetically twisted 3D spatial weight on `Link3D M → G`. -/
def magSpatWeight3D {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (j : Fin 3) (z : Fin 4 → G)
    (V : Link3D M → G) : ℝ :=
  ∏ p3 : Plaquette3D M, wPoly G R β K (magPlaqTwist j z p3 * plaquetteHolonomy3D V p3)

/-- Non-negative 3D slice ratio `magSpatWeight3D / spatWeight3D`. -/
def magSliceRatio {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (j : Fin 3) (z : Fin 4 → G)
    (V : Link3D M → G) : ℝ :=
  magSpatWeight3D G R β K j z V / spatWeight3D G R β K V

/-- Rotated 4D plaquette twist on any `Plaquette4D N₂` after swapping axes `0` and `Fin.succ j`. -/
private def rotPlaqTwist {G : Type*} [One G] {N₂ : Fin 4 → ℕ} (j : Fin 3) (z : Fin 4 → G)
    (q : Plaquette4D N₂) : G :=
  if q.2.1.1 = Fin.succ j then
    if q.1 (Fin.succ j) = 0 ∧ q.1 q.2.1.2 = 0 then z q.2.1.2 else 1
  else if q.2.1.2 = Fin.succ j then
    if q.1 (Fin.succ j) = 0 ∧ q.1 q.2.1.1 = 0 then
      (if q.2.1.1 = 0 then z (Fin.succ j) else z q.2.1.1)
    else 1
  else 1

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma elTwist_mem_center {j : Fin 3} {z : Fin 4 → G}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G) (b : Fin 3) :
    elTwist j z (Fin.succ b) ∈ Subgroup.center G := by
  change (if b = j then z (Fin.succ j) else 1) ∈ Subgroup.center G
  split_ifs
  · exact hz j
  · exact Subgroup.one_mem _

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma ρ_elTwist {d : ℕ} (R : ContUnitaryRep G d) {j : Fin 3} {z : Fin 4 → G}
    {η : Fin 3 → ℝ}
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (b : Fin 3) :
    R.ρ (elTwist j z (Fin.succ b)) =
      ((elEta j η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  change R.ρ (if b = j then z (Fin.succ j) else 1) = _
  unfold elEta
  split_ifs with hbj
  · subst hbj; exact hρ b
  · rw [R.ρ_one, Complex.ofReal_one, one_smul]

private lemma elEta_pm {j : Fin 3} {η : Fin 3 → ℝ} (hη : ∀ b, η b = 1 ∨ η b = -1)
    (b : Fin 3) : elEta j η b = 1 ∨ elEta j η b = -1 := by
  unfold elEta
  split_ifs
  · exact hη j
  · exact Or.inl rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma magPlaqTwist_mem_center {M : Fin 3 → ℕ} {j : Fin 3} {z : Fin 4 → G}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G) (p3 : Plaquette3D M) :
    magPlaqTwist j z p3 ∈ Subgroup.center G := by
  unfold magPlaqTwist
  split_ifs
  · exact hz p3.2.1.2
  · exact Subgroup.one_mem _
  · exact hz p3.2.1.1
  · exact Subgroup.one_mem _
  · exact Subgroup.one_mem _

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma wPoly_scalar_mul_inv {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    {c : G} {s : ℝ} (hc : R.ρ c = ((s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) (v : G) :
    wPoly G R β K (c * v⁻¹) = wPoly G R β K (c * v) := by
  have hchar : ∀ u : G, charPlaq G R (c * u) = s * charPlaq G R u := by
    intro u
    unfold charPlaq ContUnitaryRep.char
    rw [R.ρ_mul, hc, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    simp [Complex.mul_re]
  unfold wPoly shiftedChar
  rw [hchar v⁻¹, hchar v, charPlaq_inv G R v]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma spatWeight3D_ge_one {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (V : Link3D M → G) :
    1 ≤ spatWeight3D G R β K V := by
  unfold spatWeight3D
  exact Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl (fun p _ ↦ (wPoly_bounds G R hβ K _).1)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma magSliceRatio_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (j : Fin 3) (z : Fin 4 → G)
    (V : Link3D M → G) :
    0 ≤ magSliceRatio G R β K j z V := by
  unfold magSliceRatio magSpatWeight3D
  refine div_nonneg (Finset.prod_nonneg fun p _ ↦ ?_) ?_
  · exact le_trans zero_le_one (wPoly_bounds G R hβ K _).1
  · exact le_trans zero_le_one (spatWeight3D_ge_one G R hβ K V)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_plaquetteHolonomy3D {M : Fin 3 → ℕ} (p : Plaquette3D M) :
    Continuous (fun V : Link3D M → G ↦ plaquetteHolonomy3D V p) :=
  (((continuous_apply (p.1, p.2.1.1)).mul
    (continuous_apply (shiftSite3D p.1 p.2.1.1, p.2.1.2))).mul
    (continuous_apply (shiftSite3D p.1 p.2.1.2, p.2.1.1)).inv).mul
    (continuous_apply (p.1, p.2.1.2)).inv

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_magSliceRatio {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (j : Fin 3) (z : Fin 4 → G) :
    Continuous (magSliceRatio G R β K j z : (Link3D M → G) → ℝ) := by
  unfold magSliceRatio magSpatWeight3D spatWeight3D
  have hnum : Continuous (fun V : Link3D M → G ↦
      ∏ p3 : Plaquette3D M, wPoly G R β K (magPlaqTwist j z p3 * plaquetteHolonomy3D V p3)) :=
    continuous_finsetProd _ fun p3 _ ↦
      (continuous_wPoly G R β K).comp (continuous_const.mul (continuous_plaquetteHolonomy3D G p3))
  have hden : Continuous (fun V : Link3D M → G ↦
      ∏ p3 : Plaquette3D M, wPoly G R β K (plaquetteHolonomy3D V p3)) :=
    continuous_finsetProd _ fun p3 _ ↦
      (continuous_wPoly G R β K).comp (continuous_plaquetteHolonomy3D G p3)
  refine hnum.div hden fun V ↦ ?_
  have h1 : 1 ≤ spatWeight3D G R β K V := spatWeight3D_ge_one G R hβ K V
  unfold spatWeight3D at h1
  linarith

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma magSliceRatio_gauge3D {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) {j : Fin 3} {z : Fin 4 → G}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (g : Site3D M → G) (V : Link3D M → G) :
    magSliceRatio G R β K j z (gauge3D g V) = magSliceRatio G R β K j z V := by
  unfold magSliceRatio magSpatWeight3D spatWeight3D
  congr 1
  · refine Finset.prod_congr rfl fun p3 _ ↦ ?_
    rw [plaquetteHolonomy3D_gauge3D]
    have hc := magPlaqTwist_mem_center G (j := j) hz p3
    have hconj : magPlaqTwist j z p3 * (g p3.1 * plaquetteHolonomy3D V p3 * (g p3.1)⁻¹) =
        g p3.1 * (magPlaqTwist j z p3 * plaquetteHolonomy3D V p3) * (g p3.1)⁻¹ := by
      have h1 := central_comm hc (g p3.1)
      calc magPlaqTwist j z p3 * (g p3.1 * plaquetteHolonomy3D V p3 * (g p3.1)⁻¹)
          = (magPlaqTwist j z p3 * g p3.1) * plaquetteHolonomy3D V p3 * (g p3.1)⁻¹ := by group
        _ = (g p3.1 * magPlaqTwist j z p3) * plaquetteHolonomy3D V p3 * (g p3.1)⁻¹ := by rw [h1]
        _ = g p3.1 * (magPlaqTwist j z p3 * plaquetteHolonomy3D V p3) * (g p3.1)⁻¹ := by group
    rw [hconj, wPoly_conj]
  · refine Finset.prod_congr rfl fun p3 _ ↦ ?_
    rw [plaquetteHolonomy3D_gauge3D, wPoly_conj]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma magSliceRatio_sliceShift {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (j : Fin 3) (z : Fin 4 → G)
    {z' : Fin 4 → G} (hz' : ∀ b : Fin 3, z' (Fin.succ b) ∈ Subgroup.center G)
    (V : Link3D M → G) :
    magSliceRatio G R β K j z (sliceShift G z' V) = magSliceRatio G R β K j z V := by
  unfold magSliceRatio magSpatWeight3D spatWeight3D
  simp_rw [plaquetteHolonomy3D_sliceShift G hz']

private lemma cons4_update_comp_swap (T X : ℕ) (Ms : Fin 3 → ℕ) (j : Fin 3) :
    cons4 T (Function.update Ms j X) ∘ Equiv.swap (0 : Fin 4) (Fin.succ j) =
      cons4 X (Function.update Ms j T) := by
  funext μ
  refine Fin.cases ?_ (fun b ↦ ?_) μ
  · rw [Function.comp_apply, Equiv.swap_apply_left, cons4_zero, cons4_succ, Function.update_self]
  · by_cases hbj : b = j
    · subst hbj
      rw [Function.comp_apply, Equiv.swap_apply_right, cons4_zero, cons4_succ, Function.update_self]
    · have h1 : Fin.succ b ≠ (0 : Fin 4) := Fin.succ_ne_zero b
      have h2 : Fin.succ b ≠ Fin.succ j := fun h ↦ hbj (Fin.succ_inj.mp h)
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, cons4_succ, cons4_succ,
        Function.update_of_ne hbj, Function.update_of_ne hbj]

private lemma neZero_update {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (j : Fin 3)
    (X : ℕ) [NeZero X] : ∀ a : Fin 3, NeZero (Function.update Ms j X a) := by
  intro a
  by_cases haj : a = j
  · subst haj; simpa using inferInstanceAs (NeZero X)
  · simpa [haj] using inferInstanceAs (NeZero (Ms a))

omit [T2Space G] [SecondCountableTopology G] in
private lemma twPolyPartition_rot_congr_sides {N₁ N₂ : Fin 4 → ℕ} [h1 : ∀ μ, NeZero (N₁ μ)]
    [h2 : ∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂) {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    (j : Fin 3) (z : Fin 4 → G) :
    twPolyPartition G R β K N₁ (rotPlaqTwist j z) =
      twPolyPartition G R β K N₂ (rotPlaqTwist j z) := by
  subst h
  have hh : h1 = h2 := Subsingleton.elim _ _
  subst hh
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma rotPlaqTwist_ρ_scalar {N₂ : Fin 4 → ℕ} {d : ℕ} (R : ContUnitaryRep G d)
    (j : Fin 3) {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (q : Plaquette4D N₂) :
    ∃ s : ℝ, R.ρ (rotPlaqTwist j z q) = ((s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h1 : ∃ s : ℝ, R.ρ (1 : G) = ((s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
    ⟨1, by rw [R.ρ_one, Complex.ofReal_one, one_smul]⟩
  have hfin : ∀ μ : Fin 4, μ ≠ 0 →
      ∃ s : ℝ, R.ρ (z μ) = ((s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    intro μ hμ
    exact @Fin.cases 3
      (fun μ ↦ μ ≠ 0 → ∃ s : ℝ, R.ρ (z μ) = ((s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
      (fun h ↦ (h rfl).elim) (fun b _ ↦ ⟨η b, hρ b⟩) μ hμ
  unfold rotPlaqTwist
  split_ifs with h_a h_c1 h_b h_c2 h_z0
  · exact hfin q.2.1.2 (ne_of_gt (lt_of_lt_of_le (Fin.succ_pos j) (h_a ▸ q.2.2.le)))
  · exact h1
  · exact ⟨η j, hρ j⟩
  · exact hfin q.2.1.1 h_z0
  · exact h1
  · exact h1

private lemma timeTwist_ePlaq_eq_rotPlaqTwist {H : Type*} [One H] {N : Fin 4 → ℕ}
    (j : Fin 3) (z : Fin 4 → H)
    (q : Plaquette4D (N ∘ Equiv.swap (0 : Fin 4) (Fin.succ j))) :
    let σ := Equiv.swap (0 : Fin 4) (Fin.succ j)
    let ePlaq : Plaquette4D (N ∘ σ) ≃ Plaquette4D N :=
      (permSitePull (N := N) σ).symm.prodCongr (permPlane4D σ)
    timeTwist 0 z (ePlaq q) = rotPlaqTwist j z q := by
  intro σ ePlaq
  rcases q with ⟨w, ⟨⟨a, b⟩, hab⟩⟩
  set y : Site4D N := (permSitePull (N := N) σ).symm w
  have hy_app : ∀ μ : Fin 4, y (σ μ) = w μ := fun μ ↦
    congrFun ((permSitePull (N := N) σ).apply_symm_apply w) μ
  have hzero : ∀ (μ ν : Fin 4), σ μ = ν → ((y ν = 0) ↔ (w μ = 0)) := by
    intro μ ν h; subst h; rw [hy_app μ]
  have hy0 : (y 0 = 0) ↔ (w (Fin.succ j) = 0) :=
    hzero (Fin.succ j) 0 (Equiv.swap_apply_right 0 (Fin.succ j))
  have hyj : (y (Fin.succ j) = 0) ↔ (w 0 = 0) :=
    hzero 0 (Fin.succ j) (Equiv.swap_apply_left 0 (Fin.succ j))
  by_cases ha : a = Fin.succ j
  · subst ha
    have hb0 : b ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos j) hab)
    have hbj : b ≠ Fin.succ j := (ne_of_lt hab).symm
    have hσa : σ (Fin.succ j) = 0 := Equiv.swap_apply_right 0 (Fin.succ j)
    have hσb : σ b = b := Equiv.swap_apply_of_ne_of_ne hb0 hbj
    have hlt : (0 : Fin 4) < b := Fin.pos_iff_ne_zero.mpr hb0
    have he : ePlaq (w, ⟨(Fin.succ j, b), hab⟩) = (y, ⟨(0, b), hlt⟩) := by
      simp [ePlaq, permPlane4D, hσa, hσb, hlt, y]
    have hyb : (y b = 0) ↔ (w b = 0) := hzero b b hσb
    rw [he, timeTwist_apply]
    simp only [rotPlaqTwist, ↓reduceIte, true_and, hy0, hyb]
  · by_cases hb : b = Fin.succ j
    · subst hb
      have hσb : σ (Fin.succ j) = 0 := Equiv.swap_apply_right 0 (Fin.succ j)
      by_cases ha0 : a = 0
      · subst ha0
        have hσa : σ 0 = Fin.succ j := Equiv.swap_apply_left 0 (Fin.succ j)
        have he : ePlaq (w, ⟨(0, Fin.succ j), hab⟩) = (y, ⟨(0, Fin.succ j), Fin.succ_pos j⟩) := by
          simp [ePlaq, permPlane4D, hσa, hσb, y]
        rw [he, timeTwist_apply]
        simp only [rotPlaqTwist, ha, ↓reduceIte, true_and, hy0, hyj]
      · have hσa : σ a = a := Equiv.swap_apply_of_ne_of_ne ha0 ha
        have hpos_a : (0 : Fin 4) < a := Fin.pos_iff_ne_zero.mpr ha0
        have he : ePlaq (w, ⟨(a, Fin.succ j), hab⟩) = (y, ⟨(0, a), hpos_a⟩) := by
          simp [ePlaq, permPlane4D, hσa, hσb, y]
        have hya : (y a = 0) ↔ (w a = 0) := hzero a a hσa
        rw [he, timeTwist_apply]
        simp only [rotPlaqTwist, ha, ha0, ↓reduceIte, true_and, hy0, hya]
    · have hσa_ne0 : σ a ≠ 0 := by
        intro h0
        exact ha (σ.injective (h0.trans (Equiv.swap_apply_right 0 (Fin.succ j)).symm))
      have hσb_ne0 : σ b ≠ 0 := by
        intro h0
        exact hb (σ.injective (h0.trans (Equiv.swap_apply_right 0 (Fin.succ j)).symm))
      by_cases hlt : σ a < σ b
      · have he : ePlaq (w, ⟨(a, b), hab⟩) = (y, ⟨(σ a, σ b), hlt⟩) := by
          simp [ePlaq, permPlane4D, hlt, y]
        rw [he, timeTwist_apply]
        simp [rotPlaqTwist, ha, hb, hσa_ne0]
      · have hgt : σ b < σ a := lt_of_le_of_ne (not_lt.mp hlt)
          (fun heq ↦ (ne_of_lt hab) (σ.injective heq.symm))
        have he : ePlaq (w, ⟨(a, b), hab⟩) = (y, ⟨(σ b, σ a), hgt⟩) := by
          simp [ePlaq, permPlane4D, hlt, y]
        rw [he, timeTwist_apply]
        simp [rotPlaqTwist, ha, hb, hσb_ne0]

omit [T2Space G] [SecondCountableTopology G] in
private lemma twPolyPartition_swap_eq_rot {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (j : Fin 3) {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    let σ := Equiv.swap (0 : Fin 4) (Fin.succ j)
    letI : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
    twPolyPartition G R β K N (timeTwist 0 z) =
      twPolyPartition G R β K (N ∘ σ) (rotPlaqTwist j z) := by
  intro σ
  let _ : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
  set me := permLinkConfig G (N := N) σ
  have hmp : MeasurePreserving me (linkHaar4D G (N ∘ σ)) (linkHaar4D G N) := by
    unfold linkHaar4D me permLinkConfig
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Link4D N ↦ probHaar G)
      ((permSitePull (N := N) σ).symm.prodCongr σ)
  unfold twPolyPartition
  rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  unfold twPolyBoltzmann
  dsimp only
  set ePlaq : Plaquette4D (N ∘ σ) ≃ Plaquette4D N :=
    (permSitePull (N := N) σ).symm.prodCongr (permPlane4D σ)
  rw [← Equiv.prod_comp ePlaq (fun p : Plaquette4D N ↦
    wPoly G R β K (timeTwist 0 z p * plaquetteHolonomy4D (me U) p))]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  have htw := timeTwist_ePlaq_eq_rotPlaqTwist j z q
  dsimp only at htw
  rw [htw]
  rcases q with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  set y : Site4D N := (permSitePull (N := N) σ).symm x
  have hyx : permSitePull σ y = x := (permSitePull (N := N) σ).apply_symm_apply x
  by_cases hlt : σ a < σ b
  · have he : ePlaq (x, ⟨(a, b), hab⟩) = (y, ⟨(σ a, σ b), hlt⟩) := by
      simp [ePlaq, permPlane4D, hlt, y]
    rw [he]
    simp only [plaquetteHolonomy4D, me]
    rw [permLinkConfig_apply G σ U y a,
      permLinkConfig_apply G σ U (shiftSite4D y (σ a)) b,
      permLinkConfig_apply G σ U (shiftSite4D y (σ b)) a,
      permLinkConfig_apply G σ U y b,
      permSitePull_shift σ y a, permSitePull_shift σ y b, hyx]
  · have hgt : σ b < σ a := lt_of_le_of_ne (not_lt.mp hlt)
      (fun heq ↦ (ne_of_lt hab) (σ.injective heq.symm))
    have he : ePlaq (x, ⟨(a, b), hab⟩) = (y, ⟨(σ b, σ a), hgt⟩) := by
      simp [ePlaq, permPlane4D, hlt, y]
    rw [he]
    simp only [plaquetteHolonomy4D, me]
    rw [permLinkConfig_apply G σ U y b,
      permLinkConfig_apply G σ U (shiftSite4D y (σ b)) a,
      permLinkConfig_apply G σ U (shiftSite4D y (σ a)) b,
      permLinkConfig_apply G σ U y a,
      permSitePull_shift σ y b, permSitePull_shift σ y a, hyx]
    have hinv_hol : U (x, b) * U (shiftSite4D x b, a) *
          (U (shiftSite4D x a, b))⁻¹ * (U (x, a))⁻¹ =
        (U (x, a) * U (shiftSite4D x a, b) *
          (U (shiftSite4D x b, a))⁻¹ * (U (x, b))⁻¹)⁻¹ := by group
    rw [hinv_hol]
    obtain ⟨s, hs⟩ := rotPlaqTwist_ρ_scalar G R j hρ (x, ⟨(a, b), hab⟩)
    exact wPoly_scalar_mul_inv G R β K hs _

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma twPolyBoltzmann_rot_eq_el_mul_mag {d K : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (X : ℕ) [NeZero X] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (j : Fin 3) (z : Fin 4 → G) (U : Link4D (cons4 X M) → G) :
    twPolyBoltzmann G R β K (rotPlaqTwist j z) U =
      twPolyBoltzmann G R β K (timeTwist 0 (elTwist j z)) U *
        ∏ x : ZMod X, magSliceRatio G R β K j z (sliceAt x U) := by
  unfold twPolyBoltzmann
  rw [← (plaqSplitEquiv X M).prod_comp, ← (plaqSplitEquiv X M).prod_comp]
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type,
      Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  have htime : (∏ x : ZMod X, ∏ e : Link3D M,
        wPoly G R β K (rotPlaqTwist j z (plaqSplitEquiv X M (Sum.inl (x, e))) *
          plaquetteHolonomy4D U (plaqSplitEquiv X M (Sum.inl (x, e))))) =
      ∏ x : ZMod X, ∏ e : Link3D M,
        wPoly G R β K (timeTwist 0 (elTwist j z) (plaqSplitEquiv X M (Sum.inl (x, e))) *
          plaquetteHolonomy4D U (plaqSplitEquiv X M (Sum.inl (x, e)))) := by
    refine Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun ⟨w, b⟩ _ ↦ ?_
    congr 2
    rw [plaqSplitEquiv_inl, timeTwist_apply]
    unfold rotPlaqTwist elTwist
    have h0ne : (0 : Fin 4) ≠ Fin.succ j := (Fin.succ_ne_zero j).symm
    by_cases hbj : b = j
    · subst hbj
      have h0x : (consSite4D x w 0 = 0) ↔ (x = 0) := Iff.rfl
      have hjb : (consSite4D x w (Fin.succ b) = 0) ↔ (w b = 0) := Iff.rfl
      simp only [h0ne, ↓reduceIte, Fin.cases_succ, true_and, h0x, hjb, and_comm]
    · have hne : Fin.succ b ≠ Fin.succ j := fun h ↦ hbj (Fin.succ_inj.mp h)
      simp only [h0ne, hne, hbj, Fin.cases_succ, ↓reduceIte]
      split_ifs <;> rfl
  have hspat : ∀ x : ZMod X,
      (∏ p3 : Plaquette3D M,
        wPoly G R β K (rotPlaqTwist j z (plaqSplitEquiv X M (Sum.inr (x, p3))) *
          plaquetteHolonomy4D U (plaqSplitEquiv X M (Sum.inr (x, p3))))) =
      (∏ p3 : Plaquette3D M,
        wPoly G R β K (timeTwist 0 (elTwist j z) (plaqSplitEquiv X M (Sum.inr (x, p3))) *
          plaquetteHolonomy4D U (plaqSplitEquiv X M (Sum.inr (x, p3))))) *
        magSliceRatio G R β K j z (sliceAt x U) := by
    intro x
    have hhol : ∀ p3 : Plaquette3D M,
        plaquetteHolonomy4D U (plaqSplitEquiv X M (Sum.inr (x, p3))) =
          plaquetteHolonomy3D (sliceAt x U) p3 := by
      rintro ⟨w, ⟨⟨a, b⟩, hab⟩⟩
      rw [plaqSplitEquiv_inr]
      dsimp only [plaquetteHolonomy4D, plaquetteHolonomy3D, sliceAt]
      rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ]
    have huntw : (∏ p3 : Plaquette3D M,
        wPoly G R β K (timeTwist 0 (elTwist j z) (plaqSplitEquiv X M (Sum.inr (x, p3))) *
          plaquetteHolonomy4D U (plaqSplitEquiv X M (Sum.inr (x, p3))))) =
        spatWeight3D G R β K (sliceAt x U) := by
      unfold spatWeight3D
      refine Finset.prod_congr rfl fun p3 _ ↦ ?_
      rw [plaqSplitEquiv_inr, timeTwist_apply]
      simp only [Fin.succ_ne_zero, false_and, ↓reduceIte, one_mul]
      rw [← plaqSplitEquiv_inr, hhol p3]
    have htw : (∏ p3 : Plaquette3D M,
        wPoly G R β K (rotPlaqTwist j z (plaqSplitEquiv X M (Sum.inr (x, p3))) *
          plaquetteHolonomy4D U (plaqSplitEquiv X M (Sum.inr (x, p3))))) =
        magSpatWeight3D G R β K j z (sliceAt x U) := by
      unfold magSpatWeight3D
      refine Finset.prod_congr rfl fun ⟨w, ⟨⟨a, b⟩, hab⟩⟩ _ ↦ ?_
      rw [hhol ⟨w, ⟨(a, b), hab⟩⟩, plaqSplitEquiv_inr]
      congr 2
      unfold rotPlaqTwist magPlaqTwist
      have ha0 : Fin.succ a ≠ (0 : Fin 4) := Fin.succ_ne_zero a
      have ha_iff : (Fin.succ a = Fin.succ j) ↔ (a = j) := Fin.succ_inj
      have hb_iff : (Fin.succ b = Fin.succ j) ↔ (b = j) := Fin.succ_inj
      have hcs : ∀ c : Fin 3, (consSite4D x w (Fin.succ c) = 0) ↔ (w c = 0) := fun _ ↦ Iff.rfl
      simp only [ha0, ha_iff, hb_iff, hcs, ↓reduceIte]
    rw [huntw, htw]
    unfold magSliceRatio
    have hpos : 0 < spatWeight3D G R β K (sliceAt x U) :=
      lt_of_lt_of_le one_pos (spatWeight3D_ge_one G R hβ K (sliceAt x U))
    exact (mul_div_cancel₀ _ hpos.ne').symm
  rw [htime, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ ↦ hspat x

/-- **`SXN1c` (`twPolyPartition_spatial_eq_trace`).** Swapping time `0` with spatial axis
`Fin.succ j` expresses `twPolyPartition` on `cons4 T (Function.update Ms j X)` as the trace of the
electric sign matrix times the `X`-th power of the magnetically twisted `insGram` matrix. -/
theorem twPolyPartition_spatial_eq_trace {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (T X : ℕ) [NeZero T] [NeZero X] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (j : Fin 3) [DecidableEq (SliceMode (Function.update Ms j T) d K)]
    {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    letI := neZero_update (Ms := Ms) j X
    letI := neZero_update (Ms := Ms) j T
    twPolyPartition G R β K (cons4 T (Function.update Ms j X)) (timeTwist 0 z) =
      (Matrix.diagonal (sliceSign (Ms := Function.update Ms j T) (d := d) (K := K) (elEta j η)) *
        (insGram G (Function.update Ms j T) R β (K := K)
          (magSliceRatio G R β K j z)) ^ X).trace := by
  let _ := neZero_update (Ms := Ms) j X
  let _ := neZero_update (Ms := Ms) j T
  let _ : ∀ μ : Fin 4,
      NeZero ((cons4 T (Function.update Ms j X) ∘ Equiv.swap (0 : Fin 4) (Fin.succ j)) μ) :=
    fun μ ↦ inferInstanceAs (NeZero (cons4 T (Function.update Ms j X)
      (Equiv.swap (0 : Fin 4) (Fin.succ j) μ)))
  let M' := Function.update Ms j T
  have h1 := twPolyPartition_swap_eq_rot G (N := cons4 T (Function.update Ms j X)) R β K j hρ
  have h2 := twPolyPartition_rot_congr_sides G (cons4_update_comp_swap T X Ms j) R β K j z
  rw [h1, h2]
  let o := magSliceRatio G (M := M') R β K j z
  have ho_cont : Continuous o := continuous_magSliceRatio G R hβ K j z
  have ho_gauge : ∀ (g : Site3D M' → G) (V : Link3D M' → G), o (gauge3D g V) = o V :=
    magSliceRatio_gauge3D G R β K hz
  have hz_el := elTwist_mem_center G (j := j) hz
  have hρ_el := ρ_elTwist G R (j := j) hρ
  let μT : Measure (ZMod X → Site3D M' → G) := Measure.pi fun _ : ZMod X ↦ siteHaar3D G M'
  let μS : Measure (ZMod X → Link3D M' → G) := Measure.pi fun _ : ZMod X ↦ sliceHaar3D G M'
  have : IsProbabilityMeasure μT := by dsimp [μT]; infer_instance
  have : IsProbabilityMeasure μS := by dsimp [μS]; infer_instance
  let F : (ZMod X → Site3D M' → G) × (ZMod X → Link3D M' → G) → ℝ := fun p ↦
    twPolyBoltzmann G R β K (timeTwist 0 (elTwist j z)) (sliceSplit G X M' p) *
      ∏ x : ZMod X, o (p.2 x)
  have hmp := measurePreserving_sliceSplit G X M'
  have e0 : twPolyPartition G R β K (cons4 X M') (rotPlaqTwist j z) = ∫ p, F p ∂(μT.prod μS) := by
    unfold twPolyPartition
    simp_rw [twPolyBoltzmann_rot_eq_el_mul_mag G R hβ X M' j z]
    rw [← hmp.map_eq, (sliceSplit G X M').measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    change twPolyBoltzmann G R β K (timeTwist 0 (elTwist j z)) (sliceSplit G X M' p) *
        (∏ x : ZMod X, o (sliceAt x (sliceSplit G X M' p))) = F p
    simp only [sliceAt_sliceSplit, F]
  have hFcont : Continuous F :=
    ((continuous_twPolyBoltzmann G R β K _).comp (continuous_sliceSplit G X M')).mul
      (continuous_finsetProd _ fun x _ ↦ ho_cont.comp ((continuous_apply x).comp continuous_snd))
  have hFint : Integrable F (μT.prod μS) :=
    hFcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e1 : ∫ p, F p ∂(μT.prod μS) = ∫ S, ∫ T_lk, F (T_lk, S) ∂μT ∂μS :=
    MeasureTheory.integral_prod_symm F hFint
  have e2 : (fun S : ZMod X → Link3D M' → G ↦ ∫ T_lk, F (T_lk, S) ∂μT) =
      fun S ↦ ∑ Γ : ZMod X → SliceMode M' d K,
        ∏ x : ZMod X, (stepSign (elEta j η) (x - 1) (Γ (x - 1)) *
          (rawSliceFeat G R β (Γ (x - 1)) (S x) * avgSliceFeat G R β (Γ x) (S x) * o (S x))) := by
    funext S
    change (∫ T_lk : ZMod X → Site3D M' → G,
        twPolyBoltzmann G R β K (timeTwist 0 (elTwist j z)) (sliceSplit G X M' (T_lk, S)) *
          (∏ x : ZMod X, o (S x)) ∂μT) = _
    rw [MeasureTheory.integral_mul_const,
      integral_timelike_twPolyBoltzmann G R hβ X M' hz_el hρ_el S, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ by ring
  rw [e0, e1, e2]
  have hint_S : ∀ Γ : ZMod X → SliceMode M' d K,
      Integrable (fun S : ZMod X → Link3D M' → G ↦
        ∏ x : ZMod X, (stepSign (elEta j η) (x - 1) (Γ (x - 1)) *
          (rawSliceFeat G R β (Γ (x - 1)) (S x) * avgSliceFeat G R β (Γ x) (S x) * o (S x)))) μS :=
    fun Γ ↦ (continuous_finsetProd _ fun x _ ↦ continuous_const.mul
      ((((continuous_rawSliceFeat G R β (Γ (x - 1))).comp (continuous_apply x)).mul
        ((continuous_avgSliceFeat G R β (Γ x)).comp (continuous_apply x))).mul
        (ho_cont.comp (continuous_apply x)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_S Γ)]
  have hS_eval : ∀ Γ : ZMod X → SliceMode M' d K,
      (∫ S : ZMod X → Link3D M' → G,
        (∏ x : ZMod X, (stepSign (elEta j η) (x - 1) (Γ (x - 1)) *
          (rawSliceFeat G R β (Γ (x - 1)) (S x) * avgSliceFeat G R β (Γ x) (S x) * o (S x))))
        ∂μS) =
      ∏ x : ZMod X,
        (Matrix.diagonal (stepSign (Ms := M') (d := d) (K := K) (elEta j η) x) *
          insGram G M' R β (K := K) o) (Γ x) (Γ (x + 1)) := by
    intro Γ
    rw [integral_fintype_pi_prod (sliceHaar3D G M')
      (fun x V ↦ stepSign (elEta j η) (x - 1) (Γ (x - 1)) *
        (rawSliceFeat G R β (Γ (x - 1)) V * avgSliceFeat G R β (Γ x) V * o V))
      (fun x ↦ continuous_const.mul (((continuous_rawSliceFeat G R β (Γ (x - 1))).mul
        (continuous_avgSliceFeat G R β (Γ x))).mul ho_cont))]
    simp_rw [integral_const_mul,
      integral_raw_mul_avg_mul_ins G M' R β _ _ ho_cont ho_gauge]
    rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod X))]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    dsimp
    rw [add_sub_cancel_right, Matrix.diagonal_mul]
  simp_rw [hS_eval]
  obtain ⟨m, rfl⟩ : ∃ m, X = m + 1 := ⟨X - 1, by have := NeZero.pos X; omega⟩
  rw [cycleSum_eq_trace_chainProd
    (fun x : ZMod (m + 1) ↦ Matrix.diagonal (stepSign (Ms := M') (d := d) (K := K) (elEta j η) x) *
      insGram G M' R β (K := K) o)]
  rw [chainProd_succ']
  have h0 : Matrix.diagonal (stepSign (Ms := M') (d := d) (K := K) (elEta j η)
      (((0 : ℕ) : ZMod (m + 1)))) =
      Matrix.diagonal (sliceSign (Ms := M') (d := d) (K := K) (elEta j η)) := by
    have hfun : stepSign (Ms := M') (d := d) (K := K) (elEta j η) (((0 : ℕ) : ZMod (m + 1))) =
        sliceSign (Ms := M') (d := d) (K := K) (elEta j η) := by
      funext Γ; unfold stepSign; simp
    rw [hfun]
  have hrest : chainProd (fun k : ℕ ↦ Matrix.diagonal
        (stepSign (Ms := M') (d := d) (K := K) (elEta j η) (((k + 1 : ℕ)) : ZMod (m + 1))) *
        insGram G M' R β (K := K) o) m =
      (insGram G M' R β (K := K) o) ^ m := by
    rw [← chainProd_const]
    apply chainProd_congr
    intro r hr
    have hne : (((r + 1 : ℕ)) : ZMod (m + 1)) ≠ 0 := by
      intro h0'
      have hdvd := (ZMod.natCast_eq_zero_iff (r + 1) (m + 1)).mp h0'
      have := Nat.le_of_dvd (Nat.succ_pos r) hdvd
      omega
    have hone : stepSign (Ms := M') (d := d) (K := K) (elEta j η) (((r + 1 : ℕ)) : ZMod (m + 1)) =
        fun _ ↦ 1 := by
      funext Γ; unfold stepSign; rw [ite_eq_right hne]
    rw [hone, Matrix.diagonal_one, Matrix.one_mul]
  rw [h0, hrest, Matrix.mul_assoc, ← pow_succ']

end SpatialTwistTrace

/-! ## Section 2 (`SXN2`): Spatial Exchange Law of Subsectors and the Neutral Sector -/

section SpatialExchange

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma cancel_pos_factors {a b c e sa sb sc se : ℝ} (ha : 0 < a) (he : 0 < e)
    (hprod : b * c = a * e) (h : (b * sb) * (c * sc) ≤ (a * sa) * (e * se)) :
    sb * sc ≤ sa * se := by
  have h1 : (a * e) * (sb * sc) ≤ (a * e) * (sa * se) := by
    calc (a * e) * (sb * sc) = (b * sb) * (c * sc) := by rw [← hprod]; ring
      _ ≤ (a * sa) * (e * se) := h
      _ = (a * e) * (sa * se) := by ring
  exact le_of_mul_le_mul_left h1 (mul_pos ha he)

private lemma exp_plaq_spatial_balance {d : ℕ} (β : ℝ) (T : ℕ) [NeZero T]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (j : Fin 3)
    (X p r Xp Xr Xpr : ℕ) [NeZero X] [NeZero Xp] [NeZero Xr] [NeZero Xpr]
    (hp : Xp = X + p) (hr : Xr = X + r) (hpr : Xpr = X + p + r) :
    letI := neZero_update (Ms := Ms) j X
    letI := neZero_update (Ms := Ms) j Xp
    letI := neZero_update (Ms := Ms) j Xr
    letI := neZero_update (Ms := Ms) j Xpr
    Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j Xp))) : ℝ) *
        (β * ((d : ℝ) + 1))) *
      Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j Xr))) : ℝ) *
        (β * ((d : ℝ) + 1))) =
    Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j X))) : ℝ) *
        (β * ((d : ℝ) + 1))) *
      Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j Xpr))) : ℝ) *
        (β * ((d : ℝ) + 1))) := by
  let _ := neZero_update (Ms := Ms) j X
  let _ := neZero_update (Ms := Ms) j Xp
  let _ := neZero_update (Ms := Ms) j Xr
  let _ := neZero_update (Ms := Ms) j Xpr
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have hprod : ∀ Y : ℕ, (∏ i : Fin 4, cons4 T (Function.update Ms j Y) i) =
      T * (Y * ∏ a ∈ Finset.univ.erase j, Ms a) := by
    intro Y
    rw [Fin.prod_univ_succ, cons4_zero]
    simp only [cons4_succ]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun a ha ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  rw [card_plaquette4D, card_plaquette4D, card_plaquette4D, card_plaquette4D,
    hprod Xp, hprod Xr, hprod X, hprod Xpr, hp, hr, hpr]
  push_cast
  ring

private lemma exp_plaq_spatial_double {d : ℕ} (β : ℝ) (T : ℕ) [NeZero T]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (j : Fin 3)
    (X X2 : ℕ) [NeZero X] [NeZero X2] (hX2 : X2 = 2 * X) :
    letI := neZero_update (Ms := Ms) j X
    letI := neZero_update (Ms := Ms) j X2
    Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j X2))) : ℝ) *
        (β * ((d : ℝ) + 1))) =
      (Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j X))) : ℝ) *
        (β * ((d : ℝ) + 1)))) ^ 2 := by
  let _ := neZero_update (Ms := Ms) j X
  let _ := neZero_update (Ms := Ms) j X2
  rw [sq, ← Real.exp_add]
  congr 1
  have hprod : ∀ Y : ℕ, (∏ i : Fin 4, cons4 T (Function.update Ms j Y) i) =
      T * (Y * ∏ a ∈ Finset.univ.erase j, Ms a) := by
    intro Y
    rw [Fin.prod_univ_succ, cons4_zero]
    simp only [cons4_succ]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun a ha ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  rw [card_plaquette4D, card_plaquette4D, hprod X2, hprod X, hX2]
  push_cast
  ring

/-- **`SXN2a` (`Zt_spatial_exchange_of_el_one`).** Any temporal twist `z` with trivial electric
sign `η j = 1` along spatial axis `j` satisfies the exact spatial exchange law in `X = Ms j`. -/
theorem Zt_spatial_exchange_of_el_one {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (T : ℕ) [NeZero T] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (j : Fin 3)
    (X : ℕ) [NeZero X] (p r : ℕ) {Xp Xr Xpr : ℕ} [NeZero Xp] [NeZero Xr] [NeZero Xpr]
    (hp : Xp = X + p) (hr : Xr = X + r) (hpr : Xpr = X + p + r)
    {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hηj : η j = 1) :
    letI := neZero_update (Ms := Ms) j X
    letI := neZero_update (Ms := Ms) j Xp
    letI := neZero_update (Ms := Ms) j Xr
    letI := neZero_update (Ms := Ms) j Xpr
    Zt G (charPlaq G R) β (cons4 T (Function.update Ms j Xp)) z *
      Zt G (charPlaq G R) β (cons4 T (Function.update Ms j Xr)) z ≤
    Zt G (charPlaq G R) β (cons4 T (Function.update Ms j X)) z *
      Zt G (charPlaq G R) β (cons4 T (Function.update Ms j Xpr)) z := by
  classical
  let _ := neZero_update (Ms := Ms) j X
  let _ := neZero_update (Ms := Ms) j Xp
  let _ := neZero_update (Ms := Ms) j Xr
  let _ := neZero_update (Ms := Ms) j Xpr
  let _ := neZero_update (Ms := Ms) j T
  have hel1 : elEta j η = fun _ ↦ 1 := by
    funext b; unfold elEta; split_ifs <;> simp [hηj]
  have htrunc : ∀ K : ℕ,
      twPolyPartition G R β K (cons4 T (Function.update Ms j Xp)) (timeTwist 0 z) *
        twPolyPartition G R β K (cons4 T (Function.update Ms j Xr)) (timeTwist 0 z) ≤
      twPolyPartition G R β K (cons4 T (Function.update Ms j X)) (timeTwist 0 z) *
        twPolyPartition G R β K (cons4 T (Function.update Ms j Xpr)) (timeTwist 0 z) := by
    intro K
    subst hp hr hpr
    obtain ⟨m, rfl⟩ : ∃ m, X = m + 1 := ⟨X - 1, by have := NeZero.pos X; omega⟩
    rw [twPolyPartition_spatial_eq_trace G R hβ T (m + 1 + p) Ms j hz hρ,
      twPolyPartition_spatial_eq_trace G R hβ T (m + 1 + r) Ms j hz hρ,
      twPolyPartition_spatial_eq_trace G R hβ T (m + 1) Ms j hz hρ,
      twPolyPartition_spatial_eq_trace G R hβ T (m + 1 + p + r) Ms j hz hρ]
    have hpsd := insGram_posSemidef G (Function.update Ms j T) R β (K := K)
      (continuous_magSliceRatio G R hβ K j z) (magSliceRatio_nonneg G R hβ K j z)
    have hw : ∀ Γ : SliceMode (Function.update Ms j T) d K,
        sliceSign (elEta j η) Γ * sliceSign (elEta j η) Γ = sliceSign (elEta j η) Γ := by
      intro Γ; rw [hel1, sliceSign_one, mul_one]
    have hss1 : sliceSign (Ms := Function.update Ms j T) (d := d) (K := K)
        (elEta j η) = fun _ ↦ 1 :=
      funext fun Γ ↦ by rw [hel1, sliceSign_one]
    have hc : Matrix.diagonal (sliceSign (Ms := Function.update Ms j T) (d := d) (K := K)
          (elEta j η)) *
        insGram G (Function.update Ms j T) R β (K := K) (magSliceRatio G R β K j z) =
        insGram G (Function.update Ms j T) R β (K := K) (magSliceRatio G R β K j z) *
        Matrix.diagonal (sliceSign (Ms := Function.update Ms j T) (d := d) (K := K)
          (elEta j η)) :=
      by rw [hss1, Matrix.diagonal_one, Matrix.one_mul, Matrix.mul_one]
    exact trace_diagonal_mul_pow_exchange hpsd hw hc m p r
  have tX := tendsto_twPolyPartition G R hβ (cons4 T (Function.update Ms j X)) (timeTwist 0 z)
  have tp := tendsto_twPolyPartition G R hβ (cons4 T (Function.update Ms j Xp)) (timeTwist 0 z)
  have tr := tendsto_twPolyPartition G R hβ (cons4 T (Function.update Ms j Xr)) (timeTwist 0 z)
  have tpr := tendsto_twPolyPartition G R hβ (cons4 T (Function.update Ms j Xpr)) (timeTwist 0 z)
  have hle := le_of_tendsto_of_tendsto' (tp.mul tr) (tX.mul tpr) htrunc
  exact cancel_pos_factors (Real.exp_pos _) (Real.exp_pos _)
    (exp_plaq_spatial_balance (d := d) β T Ms j X p r Xp Xr Xpr hp hr hpr) hle

/-- Magnetic subsector `(1 / 2) * (Zt z₀ + Zt z₁)` pairing electric signs `+1` and `-1` at the
same transverse magnetic twists. -/
def magSubsector {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ) (z₀ z₁ : Fin 4 → G) : ℝ :=
  (1 / 2 : ℝ) * (Zt G s β N z₀ + Zt G s β N z₁)

/-- **`SXN2b` (`magSubsector_spatial_exchange`).** Every paired magnetic subsector `(z₀, z₁)` with
`η₀ j = 1`, `η₁ j = -1`, and identical magnetic twists in slots `k ≠ j` obeys both the spatial
exchange law and single-block squaring `magSubsector (2 * X) ≤ (magSubsector X) ^ 2`. -/
theorem magSubsector_spatial_exchange {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (T : ℕ) [NeZero T] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (j : Fin 3)
    {z₀ z₁ : Fin 4 → G} {η₀ η₁ : Fin 3 → ℝ}
    (hz₀ : ∀ b : Fin 3, z₀ (Fin.succ b) ∈ Subgroup.center G)
    (hz₁ : ∀ b : Fin 3, z₁ (Fin.succ b) ∈ Subgroup.center G)
    (hρ₀ : ∀ b : Fin 3, R.ρ (z₀ (Fin.succ b)) = ((η₀ b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hρ₁ : ∀ b : Fin 3, R.ρ (z₁ (Fin.succ b)) = ((η₁ b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη₀j : η₀ j = 1) (hη₁j : η₁ j = -1)
    (hmag_eq : ∀ b : Fin 3, b ≠ j → z₀ (Fin.succ b) = z₁ (Fin.succ b)) :
    (∀ (X : ℕ) [NeZero X] (p r : ℕ) {Xp Xr Xpr : ℕ} [NeZero Xp] [NeZero Xr] [NeZero Xpr],
      Xp = X + p → Xr = X + r → Xpr = X + p + r →
      letI := neZero_update (Ms := Ms) j X
      letI := neZero_update (Ms := Ms) j Xp
      letI := neZero_update (Ms := Ms) j Xr
      letI := neZero_update (Ms := Ms) j Xpr
      magSubsector G (charPlaq G R) β z₀ z₁ (N := cons4 T (Function.update Ms j Xp)) *
        magSubsector G (charPlaq G R) β z₀ z₁ (N := cons4 T (Function.update Ms j Xr)) ≤
      magSubsector G (charPlaq G R) β z₀ z₁ (N := cons4 T (Function.update Ms j X)) *
        magSubsector G (charPlaq G R) β z₀ z₁ (N := cons4 T (Function.update Ms j Xpr))) ∧
    (∀ (X : ℕ) [NeZero X] {X2 : ℕ} [NeZero X2], X2 = 2 * X →
      letI := neZero_update (Ms := Ms) j X
      letI := neZero_update (Ms := Ms) j X2
      magSubsector G (charPlaq G R) β z₀ z₁ (N := cons4 T (Function.update Ms j X2)) ≤
        (magSubsector G (charPlaq G R) β z₀ z₁ (N := cons4 T (Function.update Ms j X))) ^ 2) := by
  classical
  let _ := neZero_update (Ms := Ms) j T
  have hmag_tw : ∀ p3 : Plaquette3D (Function.update Ms j T),
      magPlaqTwist j z₁ p3 = magPlaqTwist j z₀ p3 := by
    intro p3
    unfold magPlaqTwist
    split_ifs with h1 h2 h3 h4
    · exact (hmag_eq p3.2.1.2 (fun heq ↦ (ne_of_lt p3.2.2) (h1.trans heq.symm))).symm
    · rfl
    · exact (hmag_eq p3.2.1.1 (fun heq ↦ (ne_of_lt p3.2.2) (heq.trans h3.symm))).symm
    · rfl
    · rfl
  have hratio_eq : ∀ K : ℕ,
      magSliceRatio G (M := Function.update Ms j T) R β K j z₁ =
        magSliceRatio G (M := Function.update Ms j T) R β K j z₀ := by
    intro K; funext V; unfold magSliceRatio magSpatWeight3D; simp_rw [hmag_tw]
  have hel₀ : elEta j η₀ = fun _ ↦ 1 := by
    funext b; unfold elEta; split_ifs <;> simp [hη₀j]
  have hη₁_pm : ∀ b, elEta j η₁ b = 1 ∨ elEta j η₁ b = -1 := by
    intro b; unfold elEta; split_ifs
    · right; exact hη₁j
    · left; rfl
  set wPlus : ∀ K : ℕ, SliceMode (Function.update Ms j T) d K → ℝ :=
    fun K Γ ↦ (1 / 2 : ℝ) * (1 + sliceSign (Ms := Function.update Ms j T) (d := d) (K := K)
      (elEta j η₁) Γ)
  have hw_idem : ∀ (K : ℕ) (Γ : SliceMode (Function.update Ms j T) d K),
      wPlus K Γ * wPlus K Γ = wPlus K Γ := by
    intro K Γ
    have hsq := sliceSign_mul_self (Ms := Function.update Ms j T) (d := d) (K := K) hη₁_pm Γ
    dsimp only [wPlus]
    linear_combination (1 / 4 : ℝ) * hsq
  have hw_comm : ∀ K : ℕ,
      Matrix.diagonal (wPlus K) *
        insGram G (Function.update Ms j T) R β (K := K) (magSliceRatio G R β K j z₀) =
      insGram G (Function.update Ms j T) R β (K := K) (magSliceRatio G R β K j z₀) *
        Matrix.diagonal (wPlus K) := by
    intro K
    have hc := diagonal_sliceSign_mul_insGram G (Ms := Function.update Ms j T) (K := K) R β
      (elTwist_mem_center G (j := j) hz₁) (ρ_elTwist G R (j := j) hρ₁) hη₁_pm
      (continuous_magSliceRatio G R hβ K j z₀)
      (magSliceRatio_sliceShift G R β K j z₀ (elTwist_mem_center G (j := j) hz₁))
    ext Γ Δ
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hc_entry := congrFun (congrFun hc Γ) Δ
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hc_entry
    dsimp only [wPlus]
    linear_combination (1 / 2 : ℝ) * hc_entry
  have hhalf_trace : ∀ (K Y : ℕ) [NeZero Y],
      letI := neZero_update (Ms := Ms) j Y
      (1 / 2 : ℝ) *
        (twPolyPartition G R β K (cons4 T (Function.update Ms j Y)) (timeTwist 0 z₀) +
         twPolyPartition G R β K (cons4 T (Function.update Ms j Y)) (timeTwist 0 z₁)) =
      (Matrix.diagonal (wPlus K) *
        (insGram G (Function.update Ms j T) R β (K := K)
          (magSliceRatio G R β K j z₀)) ^ Y).trace := by
    intro K Y _
    let _ := neZero_update (Ms := Ms) j Y
    rw [twPolyPartition_spatial_eq_trace G R hβ T Y Ms j hz₀ hρ₀,
      twPolyPartition_spatial_eq_trace G R hβ T Y Ms j hz₁ hρ₁, hratio_eq K, hel₀]
    have hdiag_sum : (1 / 2 : ℝ) •
        (Matrix.diagonal (sliceSign (Ms := Function.update Ms j T) (d := d) (K := K)
            (fun _ ↦ 1)) +
         Matrix.diagonal (sliceSign (Ms := Function.update Ms j T) (d := d) (K := K)
            (elEta j η₁))) =
        Matrix.diagonal (wPlus K) := by
      ext Γ Δ
      by_cases h : Γ = Δ
      · subst h; simp [wPlus, sliceSign_one]
      · simp [Matrix.diagonal_apply_ne _ h]
    rw [← Matrix.trace_add, ← Matrix.add_mul]
    have hsm : (1 / 2 : ℝ) *
        ((Matrix.diagonal (sliceSign (Ms := Function.update Ms j T) (d := d) (K := K)
            (fun _ ↦ 1)) +
          Matrix.diagonal (sliceSign (Ms := Function.update Ms j T) (d := d) (K := K)
            (elEta j η₁))) *
          (insGram G (Function.update Ms j T) R β (K := K)
            (magSliceRatio G R β K j z₀)) ^ Y).trace =
        ((((1 / 2 : ℝ) •
          (Matrix.diagonal (sliceSign (Ms := Function.update Ms j T) (d := d) (K := K)
              (fun _ ↦ 1)) +
           Matrix.diagonal (sliceSign (Ms := Function.update Ms j T) (d := d) (K := K)
              (elEta j η₁)))) *
          (insGram G (Function.update Ms j T) R β (K := K)
            (magSliceRatio G R β K j z₀)) ^ Y)).trace := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hsm, hdiag_sum]
  have htend : ∀ (Y : ℕ) [NeZero Y],
      letI := neZero_update (Ms := Ms) j Y
      Tendsto (fun K : ℕ ↦ (1 / 2 : ℝ) *
        (twPolyPartition G R β K (cons4 T (Function.update Ms j Y)) (timeTwist 0 z₀) +
         twPolyPartition G R β K (cons4 T (Function.update Ms j Y)) (timeTwist 0 z₁))) atTop
        (𝓝 (Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j Y))) : ℝ) *
              (β * ((d : ℝ) + 1))) *
            magSubsector G (charPlaq G R) β z₀ z₁ (N := cons4 T (Function.update Ms j Y)))) := by
    intro Y _
    let _ := neZero_update (Ms := Ms) j Y
    have t0 := tendsto_twPolyPartition G R hβ (cons4 T (Function.update Ms j Y)) (timeTwist 0 z₀)
    have t1 := tendsto_twPolyPartition G R hβ (cons4 T (Function.update Ms j Y)) (timeTwist 0 z₁)
    have ht := (t0.add t1).const_mul (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) *
        (Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j Y))) : ℝ) *
            (β * ((d : ℝ) + 1))) *
          Zt G (charPlaq G R) β (cons4 T (Function.update Ms j Y)) z₀ +
         Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j Y))) : ℝ) *
            (β * ((d : ℝ) + 1))) *
          Zt G (charPlaq G R) β (cons4 T (Function.update Ms j Y)) z₁) =
        Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j Y))) : ℝ) *
            (β * ((d : ℝ) + 1))) *
          magSubsector G (charPlaq G R) β z₀ z₁ (N := cons4 T (Function.update Ms j Y)) := by
      unfold magSubsector; ring
    unfold Zt at heq
    rwa [heq] at ht
  refine ⟨?_, ?_⟩
  · intro X _ p r Xp Xr Xpr _ _ _ hp hr hpr
    let _ := neZero_update (Ms := Ms) j X
    let _ := neZero_update (Ms := Ms) j Xp
    let _ := neZero_update (Ms := Ms) j Xr
    let _ := neZero_update (Ms := Ms) j Xpr
    have htrunc : ∀ K : ℕ,
        ((1 / 2 : ℝ) *
          (twPolyPartition G R β K (cons4 T (Function.update Ms j Xp)) (timeTwist 0 z₀) +
           twPolyPartition G R β K (cons4 T (Function.update Ms j Xp)) (timeTwist 0 z₁))) *
        ((1 / 2 : ℝ) *
          (twPolyPartition G R β K (cons4 T (Function.update Ms j Xr)) (timeTwist 0 z₀) +
           twPolyPartition G R β K (cons4 T (Function.update Ms j Xr)) (timeTwist 0 z₁))) ≤
        ((1 / 2 : ℝ) *
          (twPolyPartition G R β K (cons4 T (Function.update Ms j X)) (timeTwist 0 z₀) +
           twPolyPartition G R β K (cons4 T (Function.update Ms j X)) (timeTwist 0 z₁))) *
        ((1 / 2 : ℝ) *
          (twPolyPartition G R β K (cons4 T (Function.update Ms j Xpr)) (timeTwist 0 z₀) +
           twPolyPartition G R β K (cons4 T (Function.update Ms j Xpr)) (timeTwist 0 z₁))) := by
      intro K
      subst hp hr hpr
      obtain ⟨m, rfl⟩ : ∃ m, X = m + 1 := ⟨X - 1, by have := NeZero.pos X; omega⟩
      rw [hhalf_trace K (m + 1 + p), hhalf_trace K (m + 1 + r),
        hhalf_trace K (m + 1), hhalf_trace K (m + 1 + p + r)]
      exact trace_diagonal_mul_pow_exchange
        (insGram_posSemidef G (Function.update Ms j T) R β
          (continuous_magSliceRatio G R hβ K j z₀) (magSliceRatio_nonneg G R hβ K j z₀))
        (hw_idem K) (hw_comm K) m p r
    have hle := le_of_tendsto_of_tendsto'
      ((htend Xp).mul (htend Xr)) ((htend X).mul (htend Xpr)) htrunc
    exact cancel_pos_factors (Real.exp_pos _) (Real.exp_pos _)
      (exp_plaq_spatial_balance (d := d) β T Ms j X p r Xp Xr Xpr hp hr hpr) hle
  · intro X _ X2 _ hX2
    let _ := neZero_update (Ms := Ms) j X
    let _ := neZero_update (Ms := Ms) j X2
    have htrunc : ∀ K : ℕ,
        (1 / 2 : ℝ) *
          (twPolyPartition G R β K (cons4 T (Function.update Ms j X2)) (timeTwist 0 z₀) +
           twPolyPartition G R β K (cons4 T (Function.update Ms j X2)) (timeTwist 0 z₁)) ≤
        ((1 / 2 : ℝ) *
          (twPolyPartition G R β K (cons4 T (Function.update Ms j X)) (timeTwist 0 z₀) +
           twPolyPartition G R β K (cons4 T (Function.update Ms j X)) (timeTwist 0 z₁))) ^ 2 := by
      intro K
      subst hX2
      rw [hhalf_trace K (2 * X), hhalf_trace K X]
      have hpsd : (Matrix.diagonal (wPlus K) *
          insGram G (Function.update Ms j T) R β (K := K)
            (magSliceRatio G R β K j z₀)).PosSemidef :=
        posSemidef_diagonal_mul
          (insGram_posSemidef G (Function.update Ms j T) R β
            (continuous_magSliceRatio G R hβ K j z₀) (magSliceRatio_nonneg G R hβ K j z₀))
          (hw_idem K) (hw_comm K)
      have hH := hpsd.isHermitian
      obtain ⟨m, rfl⟩ : ∃ m, X = m + 1 := ⟨X - 1, by have := NeZero.pos X; omega⟩
      have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2m, ← diagonal_mul_pow_of_commute (hw_idem K) (hw_comm K) (2 * m + 1),
        ← diagonal_mul_pow_of_commute (hw_idem K) (hw_comm K) m,
        Aperanton.trace_pow_eq_sum_eigenvalues_pow _ hH ((2 * m + 1) + 1),
        Aperanton.trace_pow_eq_sum_eigenvalues_pow _ hH (m + 1)]
      have hpow_sq : (∑ i, hH.eigenvalues i ^ ((2 * m + 1) + 1)) =
          ∑ i, (hH.eigenvalues i ^ (m + 1)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← pow_mul]
        congr 1; omega
      rw [hpow_sq]
      exact SwapDefectSpine.sum_sq_le_sq_sum Finset.univ (fun i ↦ hH.eigenvalues i ^ (m + 1))
        (fun i _ ↦ pow_nonneg (hpsd.eigenvalues_nonneg i) _)
    have hle := le_of_tendsto_of_tendsto' (htend X2) ((htend X).pow 2) htrunc
    have hE := exp_plaq_spatial_double (d := d) β T Ms j X X2 hX2
    rw [hE, mul_pow] at hle
    exact le_of_mul_le_mul_left hle (pow_pos (Real.exp_pos _) 2)

/-- Standard `(Fin 3 → ZMod 2)` temporal sign-twist family built from any central element `z₀`
acting as `-1` in `R`. -/
def zmod2SignTwist {G : Type*} [One G] (z₀ : G) (a : Fin 3 → ZMod 2) : Fin 4 → G :=
  @Fin.cases 3 (fun _ ↦ G) 1 (fun b ↦ if a b = 1 then z₀ else 1)

private def zmod2_mag_split (j : Fin 3) :
    (({k : Fin 3 // k ≠ j} → ZMod 2) × ZMod 2) ≃ (Fin 3 → ZMod 2) where
  toFun := fun ⟨m, el⟩ b ↦ if h : b = j then el else m ⟨b, h⟩
  invFun := fun a ↦ (fun k ↦ a k.1, a j)
  left_inv := fun ⟨m, el⟩ ↦ Prod.ext (by ext ⟨k, hk⟩; simp [hk]) (by simp)
  right_inv := fun a ↦ by ext b; by_cases h : b = j <;> simp [h]

@[simp]
private lemma zmod2_mag_split_apply_eq (j : Fin 3)
    (m : {k : Fin 3 // k ≠ j} → ZMod 2) (el : ZMod 2) :
    zmod2_mag_split j (m, el) j = el := by
  simp [zmod2_mag_split]

@[simp]
private lemma zmod2_mag_split_apply_ne (j b : Fin 3) (hbj : b ≠ j)
    (m : {k : Fin 3 // k ≠ j} → ZMod 2) (el : ZMod 2) :
    zmod2_mag_split j (m, el) b = m ⟨b, hbj⟩ := by
  simp [zmod2_mag_split, hbj]

/-- **`SXN2c` (`sector_zero_spatial_exchange`).** THE SPATIAL EXCHANGE LAW OF THE NEUTRAL SECTOR:
for every compact group `G`, every continuous unitary representation `R`, every central element
`z₀ ∈ Subgroup.center G` with `R.ρ z₀ = (-1 : ℝ) • 1`, every spatial direction `j : Fin 3`, and
every `β ≥ 0`:
`sector ... (X + p) 0 * sector ... (X + r) 0 ≤ sector ... X 0 * sector ... (X + p + r) 0`,
together with the four-block Cauchy–Schwarz bound `sector ... (2 * X) 0 ≤ 4 * (sector ... X 0) ^ 2`.
-/
theorem sector_zero_spatial_exchange_and_double_le_four_sq
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (T : ℕ) [NeZero T] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (j : Fin 3)
    {z₀ : G} (hz₀c : z₀ ∈ Subgroup.center G)
    (hρ₀ : R.ρ z₀ = ((-1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    (∀ (X : ℕ) [NeZero X] (p r : ℕ) {Xp Xr Xpr : ℕ} [NeZero Xp] [NeZero Xr] [NeZero Xpr],
      Xp = X + p → Xr = X + r → Xpr = X + p + r →
      letI := neZero_update (Ms := Ms) j X
      letI := neZero_update (Ms := Ms) j Xp
      letI := neZero_update (Ms := Ms) j Xr
      letI := neZero_update (Ms := Ms) j Xpr
      sector G (charPlaq G R) β (cons4 T (Function.update Ms j Xp)) (zmod2SignTwist z₀) 0 *
        sector G (charPlaq G R) β (cons4 T (Function.update Ms j Xr)) (zmod2SignTwist z₀) 0 ≤
      sector G (charPlaq G R) β (cons4 T (Function.update Ms j X)) (zmod2SignTwist z₀) 0 *
        sector G (charPlaq G R) β (cons4 T (Function.update Ms j Xpr)) (zmod2SignTwist z₀) 0) ∧
    (∀ (X : ℕ) [NeZero X] {X2 : ℕ} [NeZero X2], X2 = 2 * X →
      letI := neZero_update (Ms := Ms) j X
      letI := neZero_update (Ms := Ms) j X2
      sector G (charPlaq G R) β (cons4 T (Function.update Ms j X2)) (zmod2SignTwist z₀) 0 ≤
        4 * (sector G (charPlaq G R) β (cons4 T (Function.update Ms j X))
          (zmod2SignTwist z₀) 0) ^ 2) := by
  classical
  let _ := neZero_update (Ms := Ms) j T
  let MagIdx := {k : Fin 3 // k ≠ j} → ZMod 2
  have hcard_mag : Fintype.card MagIdx = 4 := by
    have hcard_sub : Fintype.card {k : Fin 3 // k ≠ j} = 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [Fintype.card_fun, ZMod.card, hcard_sub]
    norm_num
  have hτc : ∀ (a : Fin 3 → ZMod 2) (b : Fin 3),
      zmod2SignTwist z₀ a (Fin.succ b) ∈ Subgroup.center G := by
    intro a b; change (if a b = 1 then z₀ else 1) ∈ Subgroup.center G
    split_ifs
    · exact hz₀c
    · exact Subgroup.one_mem _
  have hρ : ∀ (a : Fin 3 → ZMod 2) (b : Fin 3),
      R.ρ (zmod2SignTwist z₀ a (Fin.succ b)) =
        ((su2Eta a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    intro a b
    change R.ρ (if a b = 1 then z₀ else 1) = _
    unfold su2Eta
    split_ifs
    · exact hρ₀
    · rw [R.ρ_one, Complex.ofReal_one, one_smul]
  -- Decompose `sector ... 0` into `1/4` of the sum of 4 magnetic subsectors `W_m`
  set aPlus : MagIdx → (Fin 3 → ZMod 2) := fun m ↦ zmod2_mag_split j (m, 0)
  set aMinus : MagIdx → (Fin 3 → ZMod 2) := fun m ↦ zmod2_mag_split j (m, 1)
  have hsec_eq_sum : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      4 * sector G (charPlaq G R) β N (zmod2SignTwist z₀) 0 =
        ∑ m : MagIdx, magSubsector G (charPlaq G R) β
          (zmod2SignTwist z₀ (aPlus m)) (zmod2SignTwist z₀ (aMinus m)) (N := N) := by
    intro N _
    unfold sector magSubsector
    rw [card_su2Twists]
    simp only [AddChar.zero_apply, Complex.one_re, one_mul]
    rw [← (zmod2_mag_split j).sum_comp, Fintype.sum_prod_type]
    have hzmod2 : ∀ f : ZMod 2 → ℝ, (∑ el : ZMod 2, f el) = f 0 + f 1 := by
      intro f
      have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [hu, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp_rw [hzmod2]
    rw [← Finset.mul_sum]
    push_cast
    ring
    -- At each truncation K, each magnetic block m is Tr((diagonal w_m * M_m)^Y) = power sum!
  let M' := Function.update Ms j T
  have hblock_eigs : ∀ (K : ℕ) (m : MagIdx),
      ∃ q : SliceMode M' d K → ℝ, (∀ i, 0 ≤ q i) ∧
        ∀ (Y : ℕ) [NeZero Y],
          letI := neZero_update (Ms := Ms) j Y
          (1 / 2 : ℝ) *
            (twPolyPartition G R β K (cons4 T (Function.update Ms j Y))
              (timeTwist 0 (zmod2SignTwist z₀ (aPlus m))) +
             twPolyPartition G R β K (cons4 T (Function.update Ms j Y))
              (timeTwist 0 (zmod2SignTwist z₀ (aMinus m)))) =
            ∑ i : SliceMode M' d K, (q i) ^ Y := by
    intro K m
    set zP := zmod2SignTwist z₀ (aPlus m)
    set zM := zmod2SignTwist z₀ (aMinus m)
    have hmag_tw : ∀ p3 : Plaquette3D M', magPlaqTwist j zM p3 = magPlaqTwist j zP p3 := by
      intro p3
      have hne_eq : ∀ b : Fin 3, b ≠ j → zP (Fin.succ b) = zM (Fin.succ b) := by
        intro b hbj
        change (if aPlus m b = 1 then z₀ else 1) = (if aMinus m b = 1 then z₀ else 1)
        simp [aPlus, aMinus, hbj]
      unfold magPlaqTwist
      split_ifs with h1 h2 h3 h4
      · exact (hne_eq p3.2.1.2 (fun heq ↦ (ne_of_lt p3.2.2) (h1.trans heq.symm))).symm
      · rfl
      · exact (hne_eq p3.2.1.1 (fun heq ↦ (ne_of_lt p3.2.2) (heq.trans h3.symm))).symm
      · rfl
      · rfl
    have hratio_eq : magSliceRatio G (M := M') R β K j zM =
        magSliceRatio G (M := M') R β K j zP := by
      funext V; unfold magSliceRatio magSpatWeight3D; simp_rw [hmag_tw]
    have helP : elEta j (su2Eta (aPlus m)) = fun _ ↦ 1 := by
      funext b; unfold elEta su2Eta
      by_cases hbj : b = j
      · subst hbj; simp [aPlus]
      · simp [hbj]
    have hηM_pm : ∀ b, elEta j (su2Eta (aMinus m)) b = 1 ∨ elEta j (su2Eta (aMinus m)) b = -1 :=
      elEta_pm (su2Eta_pm (aMinus m))
    set wM : SliceMode M' d K → ℝ := fun Γ ↦
      (1 / 2 : ℝ) * (1 + sliceSign (Ms := M') (d := d) (K := K) (elEta j (su2Eta (aMinus m))) Γ)
    have hwM_idem : ∀ Γ, wM Γ * wM Γ = wM Γ := by
      intro Γ
      have hsq := sliceSign_mul_self (Ms := M') (d := d) (K := K) hηM_pm Γ
      dsimp only [wM]; linear_combination (1 / 4 : ℝ) * hsq
    have hwM_comm : Matrix.diagonal wM *
        insGram G M' R β (K := K) (magSliceRatio G R β K j zP) =
      insGram G M' R β (K := K) (magSliceRatio G R β K j zP) * Matrix.diagonal wM := by
      have hc := diagonal_sliceSign_mul_insGram G (Ms := M') (K := K) R β
        (elTwist_mem_center G (j := j) (hτc (aMinus m)))
        (ρ_elTwist G R (j := j) (hρ (aMinus m))) hηM_pm
        (continuous_magSliceRatio G R hβ K j zP)
        (magSliceRatio_sliceShift G R β K j zP (elTwist_mem_center G (j := j) (hτc (aMinus m))))
      ext Γ Δ
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      have hc_entry := congrFun (congrFun hc Γ) Δ
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hc_entry
      dsimp only [wM]; linear_combination (1 / 2 : ℝ) * hc_entry
    have hpsd : (Matrix.diagonal wM *
        insGram G M' R β (K := K) (magSliceRatio G R β K j zP)).PosSemidef :=
      posSemidef_diagonal_mul
        (insGram_posSemidef G M' R β (continuous_magSliceRatio G R hβ K j zP)
          (magSliceRatio_nonneg G R hβ K j zP)) hwM_idem hwM_comm
    have hH := hpsd.isHermitian
    refine ⟨hH.eigenvalues, fun i ↦ hpsd.eigenvalues_nonneg i, ?_⟩
    intro Y _
    let _ := neZero_update (Ms := Ms) j Y
    rw [twPolyPartition_spatial_eq_trace G R hβ T Y Ms j (hτc (aPlus m)) (hρ (aPlus m)),
      twPolyPartition_spatial_eq_trace G R hβ T Y Ms j (hτc (aMinus m)) (hρ (aMinus m)),
      hratio_eq, helP]
    have hdiag_sum : (1 / 2 : ℝ) •
        (Matrix.diagonal (sliceSign (Ms := M') (d := d) (K := K) (fun _ ↦ 1)) +
         Matrix.diagonal (sliceSign (Ms := M') (d := d) (K := K) (elEta j (su2Eta (aMinus m))))) =
        Matrix.diagonal wM := by
      ext Γ Δ
      by_cases h : Γ = Δ
      · subst h; simp [wM, sliceSign_one]
      · simp [Matrix.diagonal_apply_ne _ h]
    rw [← Matrix.trace_add, ← Matrix.add_mul]
    have hsm : (1 / 2 : ℝ) *
        ((Matrix.diagonal (sliceSign (Ms := M') (d := d) (K := K) (fun _ ↦ 1)) +
          Matrix.diagonal (sliceSign (Ms := M') (d := d) (K := K)
            (elEta j (su2Eta (aMinus m))))) *
          (insGram G M' R β (K := K) (magSliceRatio G R β K j zP)) ^ Y).trace =
        ((((1 / 2 : ℝ) •
          (Matrix.diagonal (sliceSign (Ms := M') (d := d) (K := K) (fun _ ↦ 1)) +
           Matrix.diagonal (sliceSign (Ms := M') (d := d) (K := K)
             (elEta j (su2Eta (aMinus m)))))) *
          (insGram G M' R β (K := K) (magSliceRatio G R β K j zP)) ^ Y)).trace := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hsm, hdiag_sum]
    obtain ⟨n, rfl⟩ : ∃ n, Y = n + 1 := ⟨Y - 1, by have := NeZero.pos Y; omega⟩
    rw [← diagonal_mul_pow_of_commute hwM_idem hwM_comm n]
    exact Aperanton.trace_pow_eq_sum_eigenvalues_pow _ hH (n + 1)
  choose q hq_nn hq_sum using hblock_eigs
  have htend4 : ∀ (Y : ℕ) [NeZero Y],
      letI := neZero_update (Ms := Ms) j Y
      Tendsto (fun K : ℕ ↦ ∑ p : MagIdx × SliceMode M' d K, (q K p.1 p.2) ^ Y) atTop
        (𝓝 (Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j Y))) : ℝ) *
              (β * ((d : ℝ) + 1))) *
            (4 * sector G (charPlaq G R) β (cons4 T (Function.update Ms j Y))
              (zmod2SignTwist z₀) 0))) := by
    intro Y _
    let _ := neZero_update (Ms := Ms) j Y
    have hsum_eq : ∀ K : ℕ, (∑ p : MagIdx × SliceMode M' d K, (q K p.1 p.2) ^ Y) =
        ∑ m : MagIdx, (1 / 2 : ℝ) *
          (twPolyPartition G R β K (cons4 T (Function.update Ms j Y))
            (timeTwist 0 (zmod2SignTwist z₀ (aPlus m))) +
           twPolyPartition G R β K (cons4 T (Function.update Ms j Y))
            (timeTwist 0 (zmod2SignTwist z₀ (aMinus m)))) := by
      intro K
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun m _ ↦ (hq_sum K m Y).symm
    simp_rw [hsum_eq]
    rw [hsec_eq_sum (cons4 T (Function.update Ms j Y)), Finset.mul_sum]
    refine tendsto_finsetSum Finset.univ fun m _ ↦ ?_
    have tP := tendsto_twPolyPartition G R hβ (cons4 T (Function.update Ms j Y))
      (timeTwist 0 (zmod2SignTwist z₀ (aPlus m)))
    have tM := tendsto_twPolyPartition G R hβ (cons4 T (Function.update Ms j Y))
      (timeTwist 0 (zmod2SignTwist z₀ (aMinus m)))
    have ht := (tP.add tM).const_mul (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) *
        (Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j Y))) : ℝ) *
            (β * ((d : ℝ) + 1))) *
          Zt G (charPlaq G R) β (cons4 T (Function.update Ms j Y))
            (zmod2SignTwist z₀ (aPlus m)) +
         Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j Y))) : ℝ) *
            (β * ((d : ℝ) + 1))) *
          Zt G (charPlaq G R) β (cons4 T (Function.update Ms j Y))
            (zmod2SignTwist z₀ (aMinus m))) =
        Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j Y))) : ℝ) *
            (β * ((d : ℝ) + 1))) *
          magSubsector G (charPlaq G R) β
            (zmod2SignTwist z₀ (aPlus m)) (zmod2SignTwist z₀ (aMinus m))
            (N := cons4 T (Function.update Ms j Y)) := by
      unfold magSubsector; ring
    unfold Zt at heq
    rwa [heq] at ht
  refine ⟨?_, ?_⟩
  · intro X _ p r Xp Xr Xpr _ _ _ hp hr hpr
    let _ := neZero_update (Ms := Ms) j X
    let _ := neZero_update (Ms := Ms) j Xp
    let _ := neZero_update (Ms := Ms) j Xr
    let _ := neZero_update (Ms := Ms) j Xpr
    have htrunc : ∀ K : ℕ,
        (∑ idx : MagIdx × SliceMode M' d K, (q K idx.1 idx.2) ^ Xp) *
          (∑ idx : MagIdx × SliceMode M' d K, (q K idx.1 idx.2) ^ Xr) ≤
        (∑ idx : MagIdx × SliceMode M' d K, (q K idx.1 idx.2) ^ X) *
          (∑ idx : MagIdx × SliceMode M' d K, (q K idx.1 idx.2) ^ Xpr) := by
      intro K
      subst hp hr hpr
      exact SwapDefectEverySide.powerSum_exchange (fun idx : MagIdx × SliceMode M' d K ↦
        q K idx.1 idx.2) (fun idx ↦ hq_nn K idx.1 idx.2) X p r
    have hle := le_of_tendsto_of_tendsto'
      ((htend4 Xp).mul (htend4 Xr)) ((htend4 X).mul (htend4 Xpr)) htrunc
    have h16 := cancel_pos_factors (Real.exp_pos _) (Real.exp_pos _)
      (exp_plaq_spatial_balance (d := d) β T Ms j X p r Xp Xr Xpr hp hr hpr) hle
    linarith
  · intro X _ X2 _ hX2
    let _ := neZero_update (Ms := Ms) j X
    let _ := neZero_update (Ms := Ms) j X2
    have htrunc : ∀ K : ℕ,
        (∑ idx : MagIdx × SliceMode M' d K, (q K idx.1 idx.2) ^ X2) ≤
          (∑ idx : MagIdx × SliceMode M' d K, (q K idx.1 idx.2) ^ X) ^ 2 := by
      intro K
      subst hX2
      have hsq : (∑ idx : MagIdx × SliceMode M' d K, (q K idx.1 idx.2) ^ (2 * X)) =
          ∑ idx : MagIdx × SliceMode M' d K, ((q K idx.1 idx.2) ^ X) ^ 2 := by
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [← pow_mul]; congr 1; ring
      rw [hsq]
      exact SwapDefectSpine.sum_sq_le_sq_sum Finset.univ
        (fun idx : MagIdx × SliceMode M' d K ↦ (q K idx.1 idx.2) ^ X)
        (fun idx _ ↦ pow_nonneg (hq_nn K idx.1 idx.2) X)
    have hle := le_of_tendsto_of_tendsto' (htend4 X2) ((htend4 X).pow 2) htrunc
    have hE := exp_plaq_spatial_double (d := d) β T Ms j X X2 hX2
    rw [hE, mul_pow] at hle
    have h4 := le_of_mul_le_mul_left hle (pow_pos (Real.exp_pos _) 2)
    linarith

end SpatialExchange

/-- **`SXN2d` (`su2_sector_zero_spatial_exchange`).** Specialization to `SU2Group` with the
kernel's `su2Twist`: `sector ... su2Twist 0` obeys the spatial exchange law along every spatial
direction `j : Fin 3`. -/
theorem su2_sector_zero_spatial_exchange {β : ℝ} (hβ : 0 ≤ β)
    (T : ℕ) [NeZero T] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (j : Fin 3)
    (X : ℕ) [NeZero X] (p r : ℕ) {Xp Xr Xpr : ℕ} [NeZero Xp] [NeZero Xr] [NeZero Xpr]
    (hp : Xp = X + p) (hr : Xr = X + r) (hpr : Xpr = X + p + r) :
    letI := neZero_update (Ms := Ms) j X
    letI := neZero_update (Ms := Ms) j Xp
    letI := neZero_update (Ms := Ms) j Xr
    letI := neZero_update (Ms := Ms) j Xpr
    sector SU2Group (charPlaq SU2Group su2FundRep) β
        (cons4 T (Function.update Ms j Xp)) su2Twist 0 *
      sector SU2Group (charPlaq SU2Group su2FundRep) β
        (cons4 T (Function.update Ms j Xr)) su2Twist 0 ≤
    sector SU2Group (charPlaq SU2Group su2FundRep) β
        (cons4 T (Function.update Ms j X)) su2Twist 0 *
      sector SU2Group (charPlaq SU2Group su2FundRep) β
        (cons4 T (Function.update Ms j Xpr)) su2Twist 0 :=
  (sector_zero_spatial_exchange_and_double_le_four_sq SU2Group su2FundRep hβ T Ms j
    su2NegOne_mem_center su2FundRep_ρ_negOne).1 X p r hp hr hpr

/-! ## Section 3 (`SXN3`): Spatial Neutral Defect Floor `-log 4`, Antitonicity & Walsh Dominance -/

section SpatialDefectAndWalsh

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Spatial neutral defect along spatial axis `j : Fin 3`:
`2 * log Z_0(T, update Ms j X) - log Z_0(T, update Ms j (2 * X))`. -/
def spatialNeutralDefect {A : Type*} [AddCommGroup A] [Fintype A] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (j : Fin 3) (T : ℕ) [NeZero T]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (X : ℕ) [NeZero X] (τ : A → Fin 4 → G) : ℝ :=
  letI : NeZero (2 * X) := ⟨mul_ne_zero two_ne_zero (NeZero.ne X)⟩
  letI := neZero_update (Ms := Ms) j X
  letI := neZero_update (Ms := Ms) j (2 * X)
  2 * Real.log (sector G (charPlaq G R) β (cons4 T (Function.update Ms j X)) τ 0) -
    Real.log (sector G (charPlaq G R) β (cons4 T (Function.update Ms j (2 * X))) τ 0)

/-- **`SXN3a` (`neg_log_four_le_spatialNeutralDefect`).** Unconditional `-Real.log 4` floor on
`spatialNeutralDefect` in every spatial direction `j : Fin 3`. -/
theorem neg_log_four_le_spatialNeutralDefect {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin 3) (T : ℕ) [NeZero T] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (X : ℕ) [NeZero X]
    {z₀ : G} (hz₀c : z₀ ∈ Subgroup.center G)
    (hρ₀ : R.ρ z₀ = ((-1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    -Real.log 4 ≤ spatialNeutralDefect G R β j T Ms X (zmod2SignTwist z₀) := by
  have i2 : NeZero (2 * X) := ⟨mul_ne_zero two_ne_zero (NeZero.ne X)⟩
  let _ := neZero_update (Ms := Ms) j X
  let _ := neZero_update (Ms := Ms) j (2 * X)
  have hs := continuous_charPlaq G R
  have pX := sector_zero_pos G hs β (cons4 T (Function.update Ms j X)) (zmod2SignTwist z₀)
  have p2X := sector_zero_pos G hs β (cons4 T (Function.update Ms j (2 * X))) (zmod2SignTwist z₀)
  have h4 := (sector_zero_spatial_exchange_and_double_le_four_sq G R hβ T Ms j hz₀c hρ₀).2 X rfl
  have hlog := Real.log_le_log p2X h4
  rw [Real.log_mul (by norm_num) (pow_ne_zero 2 pX.ne'), Real.log_pow] at hlog
  push_cast at hlog
  unfold spatialNeutralDefect
  linarith

/-- **`SXN3b` (`spatialNeutralDefect_antitone`).** `spatialNeutralDefect` is antitone in the
spatial side `X ≤ X'`, with no bar. -/
theorem spatialNeutralDefect_antitone {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin 3) (T : ℕ) [NeZero T] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (X X' : ℕ) [NeZero X] [NeZero X'] (hXX' : X ≤ X')
    {z₀ : G} (hz₀c : z₀ ∈ Subgroup.center G)
    (hρ₀ : R.ρ z₀ = ((-1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    spatialNeutralDefect G R β j T Ms X' (zmod2SignTwist z₀) ≤
      spatialNeutralDefect G R β j T Ms X (zmod2SignTwist z₀) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hXX'
  have i2 : NeZero (2 * X) := ⟨mul_ne_zero two_ne_zero (NeZero.ne X)⟩
  have i2' : NeZero (2 * (X + k)) := ⟨mul_ne_zero two_ne_zero (NeZero.ne (X + k))⟩
  have imid : NeZero (X + k + X) := ⟨by have := NeZero.pos X; omega⟩
  let _ := neZero_update (Ms := Ms) j X
  let _ := neZero_update (Ms := Ms) j (X + k)
  let _ := neZero_update (Ms := Ms) j (2 * X)
  let _ := neZero_update (Ms := Ms) j (X + k + X)
  let _ := neZero_update (Ms := Ms) j (2 * (X + k))
  have hs := continuous_charPlaq G R
  have pX := sector_zero_pos G hs β (cons4 T (Function.update Ms j X)) (zmod2SignTwist z₀)
  have pXk := sector_zero_pos G hs β (cons4 T (Function.update Ms j (X + k))) (zmod2SignTwist z₀)
  have p2X := sector_zero_pos G hs β (cons4 T (Function.update Ms j (2 * X))) (zmod2SignTwist z₀)
  have pmid := sector_zero_pos G hs β
    (cons4 T (Function.update Ms j (X + k + X))) (zmod2SignTwist z₀)
  have p2Xk := sector_zero_pos G hs β
    (cons4 T (Function.update Ms j (2 * (X + k)))) (zmod2SignTwist z₀)
  have hex := (sector_zero_spatial_exchange_and_double_le_four_sq G R hβ T Ms j hz₀c hρ₀).1
  have h1 := hex X k X (rfl : X + k = X + k) (two_mul X) (rfl : X + k + X = X + k + X)
  have h2 := hex X k (X + k) (rfl : X + k = X + k)
    (by omega : X + k + X = X + (X + k)) (by omega : 2 * (X + k) = X + k + (X + k))
  have l1 := Real.log_le_log (mul_pos pXk p2X) h1
  have l2 := Real.log_le_log (mul_pos pXk pmid) h2
  rw [Real.log_mul pXk.ne' p2X.ne', Real.log_mul pX.ne' pmid.ne'] at l1
  rw [Real.log_mul pXk.ne' pmid.ne', Real.log_mul pX.ne' p2Xk.ne'] at l2
  unfold spatialNeutralDefect
  linarith

/-- **`SXN3c` (`Zt_eq_wilsonPartition4D_mul_ymExpect4D_and_pos`).** Exact expectation identity
`Zt G s β N z = wilsonPartition4D G s β N * ymExpect4D G s β N (twRatio s β (timeTwist 0 z))` and
strict positivity `0 < ymExpect4D G s β N (twRatio s β (timeTwist 0 z))` / `0 < Zt G s β N z` for
every temporal twist `z : Fin 4 → G`. -/
theorem Zt_eq_wilsonPartition4D_mul_ymExpect4D_and_pos {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (z : Fin 4 → G) :
    Zt G s β N z = wilsonPartition4D G s β N * ymExpect4D G s β N (twRatio s β (timeTwist 0 z)) ∧
    0 < ymExpect4D G s β N (twRatio s β (timeTwist 0 z)) ∧
    0 < Zt G s β N z := by
  set ζ : Plaquette4D N → G := timeTwist 0 z
  have hZpos := wilsonPartition4D_pos G hs β N
  have heq : Zt G s β N z = wilsonPartition4D G s β N * ymExpect4D G s β N (twRatio s β ζ) := by
    unfold Zt twPartition ymExpect4D
    have hint : (∫ U : Link4D N → G, twBoltzmann s β ζ U ∂(linkHaar4D G N)) =
        ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * twRatio s β ζ U ∂(linkHaar4D G N) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      unfold twRatio twBoltzmann wilsonBoltzmann4D wilsonAction4D
      dsimp only
      rw [← Real.exp_add]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hint, mul_div_cancel₀ _ hZpos.ne']
  have hZt_pos : 0 < Zt G s β N z := by
    unfold Zt twPartition
    have hcont_sum : Continuous (fun U : Link4D N → G ↦
        ∑ p : Plaquette4D N, s (ζ p * plaquetteHolonomy4D U p)) :=
      continuous_finsetSum Finset.univ fun p _ ↦
        hs.comp (continuous_const.mul (continuous_plaquetteHolonomy4D G p))
    obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hcont_sum.continuousOn
    set c : ℝ := Real.exp (-|β| * B)
    have hc_pos : 0 < c := Real.exp_pos _
    have hlo : ∀ U : Link4D N → G, c ≤ twBoltzmann s β ζ U := by
      intro U
      unfold twBoltzmann
      refine Real.exp_le_exp.mpr ?_
      have hbU := hB U (Set.mem_univ U)
      rw [Real.norm_eq_abs] at hbU
      have hmul : |β * ∑ p : Plaquette4D N, s (ζ p * plaquetteHolonomy4D U p)| ≤ |β| * B := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hbU (abs_nonneg β)
      linarith [(abs_le.mp hmul).1]
    have hint_tw : Integrable (twBoltzmann s β ζ) (linkHaar4D G N) :=
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum Finset.univ fun p _ ↦
          hs.comp (continuous_const.mul
            (continuous_plaquetteHolonomy4D G p))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hint_c : Integrable (fun _ : Link4D N → G ↦ c) (linkHaar4D G N) := integrable_const c
    have hle := integral_mono hint_c hint_tw hlo
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le hc_pos hle
  have hexp_pos : 0 < ymExpect4D G s β N (twRatio s β ζ) := by
    have hmul_pos : 0 < wilsonPartition4D G s β N * ymExpect4D G s β N (twRatio s β ζ) :=
      heq ▸ hZt_pos
    exact pos_of_mul_pos_right hmul_pos hZpos.le
  exact ⟨heq, hexp_pos, hZt_pos⟩

end SpatialDefectAndWalsh

/-- Explicit `AddChar SU2Twists ℂ` constructed from a 3-bit vector `c : Fin 3 → ZMod 2`. -/
def su2CharOfBits (c : Fin 3 → ZMod 2) : AddChar SU2Twists ℂ where
  toFun a := if (∑ i : Fin 3, c i * a i) = 1 then -1 else 1
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    have hlin : (∑ i : Fin 3, c i * (a + b) i) =
        (∑ i : Fin 3, c i * a i) + (∑ i : Fin 3, c i * b i) := by
      simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hlin]
    rcases zmod2_cases (∑ i : Fin 3, c i * a i) with ha | ha <;>
      rcases zmod2_cases (∑ i : Fin 3, c i * b i) with hb | hb <;>
      rw [ha, hb] <;> simp +decide

/-- **`SXN3d` (`su2_magnetic_walsh_dominance`).** Unconditional Walsh–Hadamard magnetic partial-sum
dominance on 4D `SU(2)`: at every coupling `β` and every periodic lattice `N`,
`sector 010 + sector 011 < sector 000 + sector 001`, equal to
`(1 / 2) * wilsonPartition4D ... * ymExpect4D ... (twRatio a_{010} + twRatio a_{110}) > 0`. -/
theorem su2_magnetic_walsh_dominance (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    let s := charPlaq SU2Group su2FundRep
    let ψ000 := su2CharOfBits ![0, 0, 0]
    let ψ001 := su2CharOfBits ![0, 0, 1]
    let ψ010 := su2CharOfBits ![0, 1, 0]
    let ψ011 := su2CharOfBits ![0, 1, 1]
    (sector SU2Group s β N su2Twist ψ000 + sector SU2Group s β N su2Twist ψ001) -
      (sector SU2Group s β N su2Twist ψ010 + sector SU2Group s β N su2Twist ψ011) =
      (1 / 2 : ℝ) * wilsonPartition4D SU2Group s β N *
        (ymExpect4D SU2Group s β N (twRatio s β (timeTwist 0 (su2Twist ![0, 1, 0]))) +
         ymExpect4D SU2Group s β N (twRatio s β (timeTwist 0 (su2Twist ![1, 1, 0])))) ∧
    sector SU2Group s β N su2Twist ψ010 + sector SU2Group s β N su2Twist ψ011 <
      sector SU2Group s β N su2Twist ψ000 + sector SU2Group s β N su2Twist ψ001 := by
  intro s ψ000 ψ001 ψ010 ψ011
  have hs := continuous_charPlaq SU2Group su2FundRep
  obtain ⟨heq1, hpos1, _⟩ :=
    Zt_eq_wilsonPartition4D_mul_ymExpect4D_and_pos SU2Group hs β N (su2Twist ![0, 1, 0])
  obtain ⟨heq2, hpos2, _⟩ :=
    Zt_eq_wilsonPartition4D_mul_ymExpect4D_and_pos SU2Group hs β N (su2Twist ![1, 1, 0])
  have hZpos := wilsonPartition4D_pos SU2Group hs β N
  have hwalsh : (sector SU2Group s β N su2Twist ψ000 + sector SU2Group s β N su2Twist ψ001) -
      (sector SU2Group s β N su2Twist ψ010 + sector SU2Group s β N su2Twist ψ011) =
      (1 / 2 : ℝ) * (Zt SU2Group s β N (su2Twist ![0, 1, 0]) +
        Zt SU2Group s β N (su2Twist ![1, 1, 0])) := by
    unfold sector
    rw [card_su2Twists]
    have hexpand : ∀ ψ : AddChar SU2Twists ℂ,
        (∑ a : SU2Twists, (ψ a).re * Zt SU2Group s β N (su2Twist a)) =
          ∑ b0 : ZMod 2, ∑ b1 : ZMod 2, ∑ b2 : ZMod 2,
            (ψ (![b0, b1, b2] : SU2Twists)).re *
              Zt SU2Group s β N (su2Twist ![b0, b1, b2]) := by
      intro ψ
      let eqv : ZMod 2 × ZMod 2 × ZMod 2 ≃ SU2Twists :=
        { toFun := fun ⟨b0, b1, b2⟩ ↦ ![b0, b1, b2]
          invFun := fun a ↦ (a 0, a 1, a 2)
          left_inv := fun ⟨b0, b1, b2⟩ ↦ by simp
          right_inv := fun a ↦ by ext i; fin_cases i <;> rfl }
      rw [← eqv.sum_comp, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rfl
    have hz2 : ∀ f : ZMod 2 → ℝ, (∑ b : ZMod 2, f b) = f 0 + f 1 := by
      intro f
      have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [hu, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    rw [hexpand ψ000, hexpand ψ001, hexpand ψ010, hexpand ψ011]
    simp only [hz2]
    have hre : ∀ (c : Fin 3 → ZMod 2) (b0 b1 b2 : ZMod 2),
        ((su2CharOfBits c) (![b0, b1, b2] : SU2Twists)).re =
          if c 0 * b0 + c 1 * b1 + c 2 * b2 = 1 then -1 else 1 := by
      intro c b0 b1 b2
      have hsum : (∑ i : Fin 3, c i * (![b0, b1, b2] : SU2Twists) i) =
          c 0 * b0 + c 1 * b1 + c 2 * b2 := by
        rw [Fin.sum_univ_three]; rfl
      change (if (∑ i : Fin 3, c i * (![b0, b1, b2] : SU2Twists) i) = 1
        then (-1 : ℂ) else 1).re = _
      rw [hsum]
      split_ifs <;> simp
    simp only [hre, ψ000, ψ001, ψ010, ψ011]
    simp +decide only [one_mul, ↓reduceIte]
    push_cast
    ring
  have hmain : (sector SU2Group s β N su2Twist ψ000 + sector SU2Group s β N su2Twist ψ001) -
      (sector SU2Group s β N su2Twist ψ010 + sector SU2Group s β N su2Twist ψ011) =
      (1 / 2 : ℝ) * wilsonPartition4D SU2Group s β N *
        (ymExpect4D SU2Group s β N (twRatio s β (timeTwist 0 (su2Twist ![0, 1, 0]))) +
         ymExpect4D SU2Group s β N (twRatio s β (timeTwist 0 (su2Twist ![1, 1, 0])))) := by
    rw [hwalsh, heq1, heq2]
    ring
  refine ⟨hmain, ?_⟩
  have hrhs_pos : 0 < (1 / 2 : ℝ) * wilsonPartition4D SU2Group s β N *
      (ymExpect4D SU2Group s β N (twRatio s β (timeTwist 0 (su2Twist ![0, 1, 0]))) +
       ymExpect4D SU2Group s β N (twRatio s β (timeTwist 0 (su2Twist ![1, 1, 0])))) :=
    mul_pos (mul_pos (by norm_num) hZpos) (add_pos hpos1 hpos2)
  linarith

/-! ## Section 4 (`SXN4`): Quadratic Neutral Time-Doubling & Flux-Sum Squaring -/

section QuadraticNeutralTimeDoubling

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {A : Type*} [AddCommGroup A] [Fintype A]

private lemma continuous_psi_on_Iio : ContinuousOn SwapDefectSpine.psi (Set.Iio 1) := by
  intro y hy
  have hy_lt : y < 1 := hy
  unfold SwapDefectSpine.psi
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_id.div ?_ ?_
  · exact continuousAt_const.add
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_id.pow 2)))
  · have hnn : 0 ≤ Real.sqrt (1 - y ^ 2) := Real.sqrt_nonneg _
    linarith

private lemma tendsto_B_map_of_tendsto {f : ℕ → ℝ} {x : ℝ} (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun K ↦ SwapDefectSpine.B_map (f K)) atTop (𝓝 (SwapDefectSpine.B_map x)) := by
  unfold SwapDefectSpine.B_map
  have he : Tendsto (fun K ↦ Real.exp (f K) - 1) atTop (𝓝 (Real.exp x - 1)) :=
    ((Real.continuous_exp.tendsto x).comp hf).sub tendsto_const_nhds
  have hsq : Tendsto (fun K ↦ 1 + (Real.exp (f K) - 1) ^ 2) atTop
      (𝓝 (1 + (Real.exp x - 1) ^ 2)) :=
    tendsto_const_nhds.add (he.pow 2)
  have hne : 1 + (Real.exp x - 1) ^ 2 ≠ 0 := by positivity
  exact ((Real.continuousAt_log hne).tendsto.comp hsq).const_mul 2

private lemma tendsto_B_sharp_of_tendsto {f : ℕ → ℝ} {x : ℝ} (hx : x < Real.log 2)
    (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun K ↦ SwapDefectSpine.B_sharp (f K)) atTop (𝓝 (SwapDefectSpine.B_sharp x)) := by
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hexp_lt : Real.exp x - 1 < 1 := by linarith [Real.exp_lt_exp.mpr hx]
  have he : Tendsto (fun K ↦ Real.exp (f K) - 1) atTop (𝓝 (Real.exp x - 1)) :=
    ((Real.continuous_exp.tendsto x).comp hf).sub tendsto_const_nhds
  have hpsi : Tendsto (fun K ↦ SwapDefectSpine.psi (Real.exp (f K) - 1)) atTop
      (𝓝 (SwapDefectSpine.psi (Real.exp x - 1))) :=
    (continuous_psi_on_Iio.continuousAt (isOpen_Iio.mem_nhds hexp_lt)).tendsto.comp he
  have hsq : Tendsto (fun K ↦ 1 + (SwapDefectSpine.psi (Real.exp (f K) - 1)) ^ 2) atTop
      (𝓝 (1 + (SwapDefectSpine.psi (Real.exp x - 1)) ^ 2)) :=
    tendsto_const_nhds.add (hpsi.pow 2)
  have hpos : 1 + (SwapDefectSpine.psi (Real.exp x - 1)) ^ 2 ≠ 0 := by positivity
  unfold SwapDefectSpine.B_sharp
  exact ((Real.continuousAt_log hpos).tendsto.comp hsq).const_mul 2

/-- **`SXN4a` (`slabNeutralDefect_double_le_B_map_and_B_sharp`).** Quadratic time-doubling of the
neutral sector of a slab: `slabNeutralDefect (2 * L) ≤ B_map (slabNeutralDefect L)` unconditionally,
and `≤ B_sharp (slabNeutralDefect L)` whenever `slabNeutralDefect L < Real.log 2`. -/
theorem slabNeutralDefect_double_le_B_map_and_B_sharp {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) :
    letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    slabNeutralDefect G R β (2 * L) Ms τ ≤
      SwapDefectSpine.B_map (slabNeutralDefect G R β L Ms τ) ∧
    (slabNeutralDefect G R β L Ms τ < Real.log 2 →
      slabNeutralDefect G R β (2 * L) Ms τ ≤
        SwapDefectSpine.B_sharp (slabNeutralDefect G R β L Ms τ)) := by
  classical
  let i2L : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  let i4L : NeZero (2 * (2 * L)) := ⟨mul_ne_zero two_ne_zero i2L.ne⟩
  -- Truncated neutral defect at degree K
  set Z0K : ℕ → ℕ → ℝ := fun K n ↦
    if h : 0 < n then
      letI : NeZero n := ⟨h.ne'⟩
      polySector G R β K (cons4 n Ms) τ 0
    else 1
  have hZ0K_eq : ∀ (K n : ℕ) [NeZero n], Z0K K n = polySector G R β K (cons4 n Ms) τ 0 := by
    intro K n hn; unfold Z0K; rw [dite_eq_left (NeZero.pos n)]
  -- For each K, polySector is a power sum of non-negative eigenvalues with trace >= 1 at n = 1
  have hH1_K : ∀ K : ℕ, ∃ h : SwapDefectSpine.H1Data,
      0 < Z0K K L ∧ 0 < Z0K K (2 * L) ∧ 0 < Z0K K (2 * (2 * L)) ∧
      2 * Real.log (Z0K K L) - Real.log (Z0K K (2 * L)) =
        SwapDefectSpine.swapDefect h.r_t h.r_2t ∧
      2 * Real.log (Z0K K (2 * L)) - Real.log (Z0K K (2 * (2 * L))) =
        SwapDefectSpine.swapDefect h.r_2t h.r_4t := by
    intro K
    set w0 := sectorWeight (Ms := Ms) (d := d) (K := K) η 0
    have hw0 : ∀ Γ, w0 Γ * w0 Γ = w0 Γ := sectorWeight_mul_self hη hmul 0
    have hc0 : Matrix.diagonal w0 * gramSlice G Ms R β (K := K) =
        gramSlice G Ms R β (K := K) * Matrix.diagonal w0 := by
      ext Γ Δ
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      exact sectorWeight_mul_gramSlice G R β hτc hρ hη 0 Γ Δ
    have hpsd : (Matrix.diagonal w0 * gramSlice G Ms R β (K := K)).PosSemidef :=
      posSemidef_diagonal_mul (gramSlice_posSemidef G R β) hw0 hc0
    have hH := hpsd.isHermitian
    -- Show default mode gives positive trace: w0 default = 1 and gramSlice default default >= 1
    set Γ₀ : SliceMode Ms d K := fun _ ↦ default
    have hw_def : w0 Γ₀ = 1 := by
      unfold w0 sectorWeight
      simp only [AddChar.zero_apply, Complex.one_re, sliceSign_default, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, Γ₀]
      have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
      exact inv_mul_cancel₀ hcard_pos.ne'
    have hgram_def : 1 ≤ gramSlice G Ms R β (K := K) Γ₀ Γ₀ := by
      have havg_ge : ∀ V : Link3D Ms → G, 1 ≤ avgSliceFeat G R β Γ₀ V := by
        intro V
        unfold avgSliceFeat
        have hraw : ∀ W : Link3D Ms → G, 1 ≤ rawSliceFeat G R β Γ₀ W := by
          intro W
          unfold rawSliceFeat halfSpat3D
          have hp1 : (∏ e : Link3D Ms, polyModeFn G R β (Γ₀ e) (W e)) = 1 := by
            refine Finset.prod_eq_one fun e _ ↦ ?_
            dsimp only [Γ₀]
            change Real.sqrt (β ^ 0 / ((0 : ℕ).factorial : ℝ)) *
              ∏ r : Fin 0, baseModeFn G R ((default : PolyMode d K).modes r) (W e) = 1
            simp
          rw [hp1, mul_one]
          exact Real.one_le_sqrt.mpr (spatWeight3D_ge_one G R hβ K W)
        have hint : Integrable (fun g : Site3D Ms → G ↦
            rawSliceFeat G R β Γ₀ (gauge3D g V)) (siteHaar3D G Ms) :=
          ((continuous_rawSliceFeat G R β Γ₀).comp
            ((continuous_gauge3D_pair G).comp
              (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hle := integral_mono (integrable_const (1 : ℝ)) hint (fun g ↦ hraw (gauge3D g V))
        rwa [integral_const, probReal_univ, one_smul] at hle
      unfold gramSlice
      have hint2 : Integrable (fun V : Link3D Ms → G ↦
          avgSliceFeat G R β Γ₀ V * avgSliceFeat G R β Γ₀ V) (sliceHaar3D G Ms) :=
        ((continuous_avgSliceFeat G R β Γ₀).mul
          (continuous_avgSliceFeat G R β Γ₀)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hle := integral_mono (integrable_const (1 : ℝ)) hint2
        (fun V ↦ one_le_mul_of_one_le_of_one_le (havg_ge V) (havg_ge V))
      rwa [integral_const, probReal_univ, one_smul] at hle
    have htr1 : 1 ≤ (Matrix.diagonal w0 * gramSlice G Ms R β (K := K)).trace := by
      have hdiag_nn : ∀ i : SliceMode Ms d K,
          0 ≤ (Matrix.diagonal w0 * gramSlice G Ms R β (K := K)) i i := by
        intro i
        rw [Matrix.diagonal_mul]
        have hw_nn : 0 ≤ w0 i := by
          by_contra hlt; push Not at hlt
          nlinarith [hw0 i]
        have hg_nn : 0 ≤ gramSlice G Ms R β (K := K) i i := by
          unfold gramSlice
          exact integral_nonneg fun V ↦ mul_self_nonneg _
        exact mul_nonneg hw_nn hg_nn
      have hdef : 1 ≤ (Matrix.diagonal w0 * gramSlice G Ms R β (K := K)) Γ₀ Γ₀ := by
        rw [Matrix.diagonal_mul, hw_def, one_mul]; exact hgram_def
      rw [Matrix.trace]
      exact le_trans hdef (Finset.single_le_sum (fun i _ ↦ hdiag_nn i) (Finset.mem_univ Γ₀))
    have htr1_eig := Aperanton.trace_pow_eq_sum_eigenvalues_pow _ hH 1
    simp only [pow_one] at htr1_eig
    have hne_univ : (Finset.univ : Finset (SliceMode Ms d K)).Nonempty :=
      ⟨fun _ ↦ default, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues hne_univ
    have hlam0_pos : 0 < hH.eigenvalues i₀ := by
      by_contra hle
      have hle' : hH.eigenvalues i₀ ≤ 0 := not_lt.mp hle
      have hsum_le : ∑ i : SliceMode Ms d K, hH.eigenvalues i ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ le_trans (hi₀_max i (Finset.mem_univ i)) hle'
      linarith
    set q : SliceMode Ms d K → ℝ := fun i ↦ hH.eigenvalues i / hH.eigenvalues i₀
    have hq0 : ∀ i, 0 ≤ q i := fun i ↦ div_nonneg (hpsd.eigenvalues_nonneg i) hlam0_pos.le
    have hq1 : ∀ i, q i ≤ 1 := fun i ↦ (div_le_one hlam0_pos).mpr (hi₀_max i (Finset.mem_univ i))
    set S_er : Finset (SliceMode Ms d K) := Finset.univ.erase i₀
    set r_fn : ℕ → ℝ := fun n ↦ ∑ i ∈ S_er, (q i) ^ n
    have hr_nn : ∀ n, 0 ≤ r_fn n := fun n ↦ Finset.sum_nonneg fun i _ ↦ pow_nonneg (hq0 i) n
    have hZ_split : ∀ (n : ℕ) [NeZero n],
        Z0K K n = hH.eigenvalues i₀ ^ n * (1 + r_fn n) := by
      intro n hn
      rw [hZ0K_eq K n]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
      rw [polySector_eq_trace G R hβ (m + 1) Ms hτc hρ 0,
        ← diagonal_mul_pow_of_commute hw0 hc0 m,
        Aperanton.trace_pow_eq_sum_eigenvalues_pow _ hH (m + 1)]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hqi0 : q i₀ = 1 := div_self hlam0_pos.ne'
      rw [mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [q]
      rw [div_pow]
      field_simp [hlam0_pos.ne']
    have hr_mono : ∀ n, r_fn (2 * n) ≤ r_fn n := by
      intro n
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact pow_le_pow_of_le_one (hq0 i) (hq1 i) (by omega)
    have hr_sq : ∀ n, r_fn (2 * n) ≤ (r_fn n) ^ 2 := by
      intro n
      have heq : r_fn (2 * n) = ∑ i ∈ S_er, ((q i) ^ n) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← pow_mul]; congr 1; ring
      rw [heq]
      exact SwapDefectSpine.sum_sq_le_sq_sum S_er (fun i ↦ (q i) ^ n)
        (fun i _ ↦ pow_nonneg (hq0 i) n)
    let hd : SwapDefectSpine.H1Data :=
      { r_t := r_fn L
        r_2t := r_fn (2 * L)
        r_4t := r_fn (2 * (2 * L))
        hr_t := hr_nn L
        hr_2t := hr_nn (2 * L)
        hr_4t := hr_nn (2 * (2 * L))
        hle_mono := hr_mono L
        hle_sq := hr_sq L }
    have hpos_n : ∀ (n : ℕ) [NeZero n], 0 < Z0K K n := by
      intro n _
      rw [hZ_split n]
      exact mul_pos (pow_pos hlam0_pos n) (by linarith [hr_nn n])
    refine ⟨hd, hpos_n L, hpos_n (2 * L), hpos_n (2 * (2 * L)), ?_, ?_⟩
    · rw [hZ_split L, hZ_split (2 * L)]
      exact SwapDefectSpine.swapDefect_vacuum_cancel (hH.eigenvalues i₀) hlam0_pos L
        (r_fn L) (r_fn (2 * L)) (hr_nn L) (hr_nn (2 * L))
    · rw [hZ_split (2 * L), hZ_split (2 * (2 * L))]
      exact SwapDefectSpine.swapDefect_vacuum_cancel (hH.eigenvalues i₀) hlam0_pos (2 * L)
        (r_fn (2 * L)) (r_fn (2 * (2 * L))) (hr_nn (2 * L)) (hr_nn (2 * (2 * L)))
  choose hd hpos1 hpos2 hpos4 hdef1 hdef2 using hH1_K
  -- Convergence of truncated slab defect to slabNeutralDefect as K -> infinity
  have htend_def : ∀ (M_t : ℕ) [NeZero M_t],
      letI : NeZero (2 * M_t) := ⟨mul_ne_zero two_ne_zero (NeZero.ne M_t)⟩
      Tendsto (fun K : ℕ ↦ 2 * Real.log (Z0K K M_t) - Real.log (Z0K K (2 * M_t))) atTop
        (𝓝 (slabNeutralDefect G R β M_t Ms τ)) := by
    intro M_t _
    let _ : NeZero (2 * M_t) := ⟨mul_ne_zero two_ne_zero (NeZero.ne M_t)⟩
    have hs := continuous_charPlaq G R
    have p1 := sector_zero_pos G hs β (cons4 M_t Ms) τ
    have p2 := sector_zero_pos G hs β (cons4 (2 * M_t) Ms) τ
    have t1 := tendsto_polySector G R hβ (cons4 M_t Ms) τ 0
    have t2 := tendsto_polySector G R hβ (cons4 (2 * M_t) Ms) τ 0
    have hcard : (Fintype.card (Plaquette4D (cons4 (2 * M_t) Ms)) : ℝ) * (β * ((d : ℝ) + 1)) =
        2 * ((Fintype.card (Plaquette4D (cons4 M_t Ms)) : ℝ) * (β * ((d : ℝ) + 1))) := by
      rw [card_plaquette4D, card_plaquette4D]
      simp only [Fin.prod_univ_succ, cons4_zero, cons4_succ]
      push_cast; ring
    have hl1 := ((Real.continuousAt_log (mul_pos (Real.exp_pos _) p1).ne').tendsto.comp t1)
    have hl2 := ((Real.continuousAt_log (mul_pos (Real.exp_pos _) p2).ne').tendsto.comp t2)
    rw [Real.log_mul (Real.exp_pos _).ne' p1.ne', Real.log_exp] at hl1
    rw [Real.log_mul (Real.exp_pos _).ne' p2.ne', Real.log_exp, hcard] at hl2
    have hsub := (hl1.const_mul 2).sub hl2
    have hlim_eq : 2 * ((Fintype.card (Plaquette4D (cons4 M_t Ms)) : ℝ) * (β * ((d : ℝ) + 1)) +
          Real.log (sector G (charPlaq G R) β (cons4 M_t Ms) τ 0)) -
        (2 * ((Fintype.card (Plaquette4D (cons4 M_t Ms)) : ℝ) * (β * ((d : ℝ) + 1))) +
          Real.log (sector G (charPlaq G R) β (cons4 (2 * M_t) Ms) τ 0)) =
        slabNeutralDefect G R β M_t Ms τ := by
      unfold slabNeutralDefect; ring
    rw [hlim_eq] at hsub
    exact hsub.congr fun K ↦ by
      dsimp only [Function.comp_apply]
      rw [← hZ0K_eq K M_t, ← hZ0K_eq K (2 * M_t)]
  have ht1 := htend_def L
  have ht2 := htend_def (2 * L)
  refine ⟨?_, ?_⟩
  · refine le_of_tendsto_of_tendsto' ht2 (tendsto_B_map_of_tendsto ht1) fun K ↦ ?_
    rw [hdef1 K, hdef2 K]
    exact SwapDefectSpine.theorem_B (hd K)
  · intro hlt
    have hev : ∀ᶠ K : ℕ in atTop,
        SwapDefectSpine.swapDefect (hd K).r_t (hd K).r_2t < Real.log 2 := by
      have h1 := ht1.eventually (eventually_lt_nhds hlt)
      exact h1.mono fun K hK ↦ hdef1 K ▸ hK
    have hev_le : ∀ᶠ K : ℕ in atTop,
        2 * Real.log (Z0K K (2 * L)) - Real.log (Z0K K (2 * (2 * L))) ≤
          SwapDefectSpine.B_sharp (2 * Real.log (Z0K K L) - Real.log (Z0K K (2 * L))) := by
      refine hev.mono fun K hK ↦ ?_
      rw [hdef1 K, hdef2 K]
      exact (SwapDefectSpine.theorem_B_sharp (hd K) hK).2.1
    exact le_of_tendsto_of_tendsto ht2 (tendsto_B_sharp_of_tendsto hlt ht1) hev_le

/-- **`SXN4b` (`fluxSum_double_le_of_slabNeutralDefect`).** Summing `ratio_double_le` with
`SwapDefectSpine.sum_sq_le_sq_sum` yields quadratic flux-sum squaring:
`fluxSum (cons4 (2 * L) Ms) ≤ exp (slabNeutralDefect L Ms) * (fluxSum (cons4 L Ms)) ^ 2`, and
whenever `exp (slabNeutralDefect L Ms) * fluxSum (cons4 L Ms) ≤ 1`, `0 ≤ slabFluxBracket` and
`slabNeutralDefect L Ms ≤ exactAxis0Defect L Ms`. -/
theorem fluxSum_double_le_of_slabNeutralDefect {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ} (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) :
    letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    fluxSum G (charPlaq G R) β (cons4 (2 * L) Ms) τ ≤
      Real.exp (slabNeutralDefect G R β L Ms τ) *
        (fluxSum G (charPlaq G R) β (cons4 L Ms) τ) ^ 2 ∧
    (Real.exp (slabNeutralDefect G R β L Ms τ) *
        fluxSum G (charPlaq G R) β (cons4 L Ms) τ ≤ 1 →
      0 ≤ slabFluxBracket G R β L Ms τ ∧
      slabNeutralDefect G R β L Ms τ ≤ exactAxis0Defect G R β L Ms) := by
  classical
  let _ : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have hs := continuous_charPlaq G R
  have pL := sector_zero_pos G hs β (cons4 L Ms) τ
  have p2L := sector_zero_pos G hs β (cons4 (2 * L) Ms) τ
  have hexp_D0 : Real.exp (slabNeutralDefect G R β L Ms τ) =
      (sector G (charPlaq G R) β (cons4 L Ms) τ 0) ^ 2 /
        sector G (charPlaq G R) β (cons4 (2 * L) Ms) τ 0 := by
    unfold slabNeutralDefect
    rw [Real.exp_sub, Real.exp_log p2L, two_mul, Real.exp_add, Real.exp_log pL, sq]
  have hsum_sq : fluxSum G (charPlaq G R) β (cons4 (2 * L) Ms) τ ≤
      Real.exp (slabNeutralDefect G R β L Ms τ) *
        (fluxSum G (charPlaq G R) β (cons4 L Ms) τ) ^ 2 := by
    unfold fluxSum
    have hle1 : (∑ ψ ∈ Finset.univ.erase (0 : AddChar A ℂ),
          sector G (charPlaq G R) β (cons4 (2 * L) Ms) τ ψ /
            sector G (charPlaq G R) β (cons4 (2 * L) Ms) τ 0) ≤
        ∑ ψ ∈ Finset.univ.erase (0 : AddChar A ℂ),
          Real.exp (slabNeutralDefect G R β L Ms τ) *
            (sector G (charPlaq G R) β (cons4 L Ms) τ ψ /
              sector G (charPlaq G R) β (cons4 L Ms) τ 0) ^ 2 := by
      refine Finset.sum_le_sum fun ψ _ ↦ ?_
      rw [hexp_D0]
      exact ratio_double_le G R hβ L rfl Ms hτc hρ hη hmul ψ
    rw [← Finset.mul_sum] at hle1
    have hle2 : (∑ ψ ∈ Finset.univ.erase (0 : AddChar A ℂ),
          (sector G (charPlaq G R) β (cons4 L Ms) τ ψ /
            sector G (charPlaq G R) β (cons4 L Ms) τ 0) ^ 2) ≤
        (∑ ψ ∈ Finset.univ.erase (0 : AddChar A ℂ),
          sector G (charPlaq G R) β (cons4 L Ms) τ ψ /
            sector G (charPlaq G R) β (cons4 L Ms) τ 0) ^ 2 :=
      SwapDefectSpine.sum_sq_le_sq_sum _ _ fun ψ _ ↦
        div_nonneg (sector_nonneg_of_sign G R hβ L Ms hτc hρ hη hmul ψ) pL.le
    exact le_trans hle1 (mul_le_mul_of_nonneg_left hle2 (Real.exp_pos _).le)
  refine ⟨hsum_sq, fun hlight ↦ ?_⟩
  have hfL_nn := fluxSum_nonneg_of_sign G R hβ L Ms hτc hρ hη hmul
  have hf2L_nn := fluxSum_nonneg_of_sign G R hβ (2 * L) Ms hτc hρ hη hmul
  have hf2L_le : fluxSum G (charPlaq G R) β (cons4 (2 * L) Ms) τ ≤
      fluxSum G (charPlaq G R) β (cons4 L Ms) τ := by
    calc fluxSum G (charPlaq G R) β (cons4 (2 * L) Ms) τ
        ≤ (Real.exp (slabNeutralDefect G R β L Ms τ) *
            fluxSum G (charPlaq G R) β (cons4 L Ms) τ) *
            fluxSum G (charPlaq G R) β (cons4 L Ms) τ := by linear_combination hsum_sq
      _ ≤ 1 * fluxSum G (charPlaq G R) β (cons4 L Ms) τ :=
          mul_le_mul_of_nonneg_right hlight hfL_nn
      _ = fluxSum G (charPlaq G R) β (cons4 L Ms) τ := one_mul _
  have hbr_nn : 0 ≤ slabFluxBracket G R β L Ms τ := by
    unfold slabFluxBracket
    have hlog_le := Real.log_le_log (by linarith) (by linarith :
      1 + fluxSum G (charPlaq G R) β (cons4 (2 * L) Ms) τ ≤
        1 + fluxSum G (charPlaq G R) β (cons4 L Ms) τ)
    have hlog_nn := Real.log_nonneg (by linarith :
      1 ≤ 1 + fluxSum G (charPlaq G R) β (cons4 L Ms) τ)
    linarith
  have hsplit := exactAxis0Defect_eq_neutral_add_flux G R β L Ms τ hτ0
  exact ⟨hbr_nn, by linarith⟩

end QuadraticNeutralTimeDoubling

/-! ## Section 5 (`SXN5`): Sharpest Unit-Fraction Bar `1 / 70` & Hotter `L-IZ-DRESS` Contraction -/

section SharpSeventyBar

private lemma F_4d_sharp_le_of_le_rat {A b u1 u2 u3 u4 : ℝ}
    (hA0 : 0 ≤ A) (hAb : A ≤ b) (hb_25 : b ≤ 2 / 5)
    (hu1 : SwapDefectChain.B_rat_ub b ≤ u1)
    (hq2_25 : 2 * b + u1 ≤ 2 / 5)
    (hu2 : SwapDefectChain.B_rat_ub (2 * b + u1) ≤ u2)
    (hq1_25 : 2 * (2 * b + u1) + (2 * u1 + u2) ≤ 2 / 5)
    (hu3 : SwapDefectChain.B_rat_ub (2 * (2 * b + u1) + (2 * u1 + u2)) ≤ u3)
    (hq0_25 : 2 * (2 * (2 * b + u1) + (2 * u1 + u2)) + (2 * (2 * u1 + u2) + u3) ≤ 2 / 5)
    (hu4 : SwapDefectChain.B_rat_ub
      (2 * (2 * (2 * b + u1) + (2 * u1 + u2)) + (2 * (2 * u1 + u2) + u3)) ≤ u4) :
    SwapDefectChain.q0_4d A ≤ 2 / 5 ∧
    SwapDefectChain.q0_4d A ≤ Real.log 2 ∧
    SwapDefectSpine.F_4d_sharp A ≤ 2 * (2 * (2 * u1 + u2) + u3) + u4 := by
  have hbsh : ∀ {x q bhi : ℝ}, 0 ≤ x → x ≤ q → q ≤ 2 / 5 →
      SwapDefectChain.B_rat_ub q ≤ bhi → SwapDefectSpine.B_sharp x ≤ bhi := by
    intro x q bhi hx0 hxq hq hb_ub
    have hq_log2 : q ≤ Real.log 2 := le_trans hq SwapDefectChain.two_fifths_lt_log_two.le
    exact le_trans (SwapDefectSpine.B_sharp_mono hx0 hxq hq_log2)
      (le_trans (SwapDefectChain.B_sharp_le_B_rat_ub (le_trans hx0 hxq) hq) hb_ub)
  have hb1 : SwapDefectSpine.B_sharp A ≤ u1 := hbsh hA0 hAb hb_25 hu1
  have hq2_nn : 0 ≤ SwapDefectChain.q2_2d A := by
    unfold SwapDefectChain.q2_2d; linarith [SwapDefectSpine.B_sharp_nonneg A]
  have hq2_le : SwapDefectChain.q2_2d A ≤ 2 * b + u1 := by
    unfold SwapDefectChain.q2_2d; linarith
  have hb2 : SwapDefectSpine.B_sharp (SwapDefectChain.q2_2d A) ≤ u2 :=
    hbsh hq2_nn hq2_le hq2_25 hu2
  have hc1_nn : 0 ≤ SwapDefectChain.F_2d_sharp A := by
    unfold SwapDefectChain.F_2d_sharp
    linarith [SwapDefectSpine.B_sharp_nonneg A,
      SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d A)]
  have hc1_le : SwapDefectChain.F_2d_sharp A ≤ 2 * u1 + u2 := by
    unfold SwapDefectChain.F_2d_sharp; linarith
  have hq1_nn : 0 ≤ SwapDefectChain.q1_3d A := by
    unfold SwapDefectChain.q1_3d; linarith
  have hq1_le : SwapDefectChain.q1_3d A ≤ 2 * (2 * b + u1) + (2 * u1 + u2) := by
    unfold SwapDefectChain.q1_3d; linarith
  have hb3 : SwapDefectSpine.B_sharp (SwapDefectChain.q1_3d A) ≤ u3 :=
    hbsh hq1_nn hq1_le hq1_25 hu3
  have hc2_nn : 0 ≤ SwapDefectChain.F_3d_sharp A := by
    unfold SwapDefectChain.F_3d_sharp
    linarith [SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q1_3d A)]
  have hc2_le : SwapDefectChain.F_3d_sharp A ≤ 2 * (2 * u1 + u2) + u3 := by
    unfold SwapDefectChain.F_3d_sharp; linarith
  have hq0_nn : 0 ≤ SwapDefectChain.q0_4d A := by
    unfold SwapDefectChain.q0_4d; linarith
  have hq0_le : SwapDefectChain.q0_4d A ≤
      2 * (2 * (2 * b + u1) + (2 * u1 + u2)) + (2 * (2 * u1 + u2) + u3) := by
    unfold SwapDefectChain.q0_4d; linarith
  have hq0_le_25 : SwapDefectChain.q0_4d A ≤ 2 / 5 := le_trans hq0_le hq0_25
  have hb4 : SwapDefectSpine.B_sharp (SwapDefectChain.q0_4d A) ≤ u4 :=
    hbsh hq0_nn hq0_le hq0_25 hu4
  refine ⟨hq0_le_25, le_trans hq0_le_25 SwapDefectChain.two_fifths_lt_log_two.le, ?_⟩
  rw [← SwapDefectChain.F_4d_sharp_eq_step]
  linarith

/-- Rational lower-bound surrogate `B_rat_lb x ≤ B_sharp x` on `[0, 2 / 5]`. -/
private def B_rat_lb (x : ℝ) : ℝ :=
  let y := x + x ^ 2 / 2
  let p := y / (2 - y ^ 2 / 2)
  let z := p ^ 2
  2 * (z - z ^ 2 / 2)

private lemma B_rat_lb_le_B_sharp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 2 / 5) :
    B_rat_lb x ≤ SwapDefectSpine.B_sharp x := by
  unfold B_rat_lb SwapDefectSpine.B_sharp
  set y := x + x ^ 2 / 2
  set η := Real.exp x - 1
  have hy0 : 0 ≤ y := by positivity
  have hy_le_eta : y ≤ η := by
    have hq := Real.quadratic_le_exp_of_nonneg hx0
    dsimp only [y, η]; linarith
  have heta_le1 : η ≤ 1 := by
    have hx_abs : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
    have habs := (abs_sub_le_iff.mp (Real.exp_bound hx_abs (n := 4) (by decide))).1
    rw [abs_of_nonneg hx0] at habs
    have hsum : (∑ m ∈ Finset.range 4, x ^ m / (m.factorial : ℝ)) +
        x ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * 4)) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + (5 / 96) * x ^ 4 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]; ring
    have hx2 : x ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
    have hx3 : x ^ 3 ≤ (2 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx1 3
    have hx4 : x ^ 4 ≤ (2 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx1 4
    dsimp only [η]; linarith
  have hy_le : y ≤ 12 / 25 := by
    have hx2 : x ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
    dsimp only [y]; linarith
  have hy2_le : y ^ 2 ≤ (12 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ hy0 hy_le 2
  have hsqrt_le : Real.sqrt (1 - y ^ 2) ≤ 1 - y ^ 2 / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have hsq4 : 0 ≤ (y ^ 2) ^ 2 := sq_nonneg (y ^ 2)
    have hid : (1 - y ^ 2 / 2) ^ 2 - (1 - y ^ 2) = (y ^ 2) ^ 2 / 4 := by ring
    linarith
  have hden_pos : 0 < 1 + Real.sqrt (1 - y ^ 2) := by
    linarith [Real.sqrt_nonneg (1 - y ^ 2)]
  have hp_le_psi_y : y / (2 - y ^ 2 / 2) ≤ SwapDefectSpine.psi y := by
    unfold SwapDefectSpine.psi
    exact div_le_div_of_nonneg_left hy0 hden_pos (by linarith)
  have hpsi_mono : SwapDefectSpine.psi y ≤ SwapDefectSpine.psi η :=
    SwapDefectSpine.psi_mono hy0 hy_le_eta heta_le1
  set p := y / (2 - y ^ 2 / 2)
  have hp0 : 0 ≤ p := div_nonneg hy0 (by linarith)
  have hp_le_psi : p ≤ SwapDefectSpine.psi η := le_trans hp_le_psi_y hpsi_mono
  have hp_small : p ≤ 3 / 10 := by
    have h1 : y / (2 - y ^ 2 / 2) ≤ y / (1178 / 625) :=
      div_le_div_of_nonneg_left hy0 (by norm_num) (by linarith)
    have h2 : y / (1178 / 625) ≤ (12 / 25) / (1178 / 625) :=
      div_le_div_of_nonneg_right hy_le (by norm_num)
    dsimp only [p]; linarith
  set z := p ^ 2
  have hz0 : 0 ≤ z := sq_nonneg p
  have hz_le : z ≤ (SwapDefectSpine.psi η) ^ 2 := pow_le_pow_left₀ hp0 hp_le_psi 2
  have hz_small : z ≤ 9 / 100 := by
    have h := pow_le_pow_left₀ hp0 hp_small 2
    dsimp only [z]; linarith
  have hlog_ge : z - z ^ 2 / 2 ≤ Real.log (1 + z) := by
    set w := z - z ^ 2 / 2
    have hz2_z : z ^ 2 ≤ (9 / 100 : ℝ) * z := by
      have h := mul_le_mul_of_nonneg_right hz_small hz0
      simpa only [sq] using h
    have hz2_nn : 0 ≤ z ^ 2 := sq_nonneg z
    have hw0 : 0 ≤ w := by dsimp only [w]; linarith
    have hw1 : |w| ≤ 1 := by rw [abs_of_nonneg hw0]; dsimp only [w]; linarith
    have hexp_w_le : Real.exp w ≤ 1 + z := by
      have hbw := (abs_sub_le_iff.mp (Real.exp_bound hw1 (n := 3) (by decide))).1
      rw [abs_of_nonneg hw0] at hbw
      have hsum3 : (∑ m ∈ Finset.range 3, w ^ m / (m.factorial : ℝ)) +
          w ^ 3 * ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) =
          1 + w + w ^ 2 / 2 + (2 / 9) * w ^ 3 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]; ring
      have hdiff : (1 + z) - (1 + w + w ^ 2 / 2 + (2 / 9) * w ^ 3) =
          z ^ 3 * (20 + 15 * z - 12 * z ^ 2 + 2 * z ^ 3) / 72 := by
        dsimp only [w]; ring
      have hz2_le : z ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hz0 hz_small 2
      have hz3_nn : 0 ≤ z ^ 3 := pow_nonneg hz0 3
      have hfac : 0 ≤ 20 + 15 * z - 12 * z ^ 2 + 2 * z ^ 3 := by linarith
      have hnn : 0 ≤ z ^ 3 * (20 + 15 * z - 12 * z ^ 2 + 2 * z ^ 3) / 72 :=
        div_nonneg (mul_nonneg hz3_nn hfac) (by norm_num)
      linarith
    exact (Real.log_exp w).symm.trans_le (Real.log_le_log (Real.exp_pos w) hexp_w_le)
  have hlog_mono : Real.log (1 + z) ≤ Real.log (1 + (SwapDefectSpine.psi η) ^ 2) :=
    Real.log_le_log (by linarith) (by linarith)
  linarith

/-- **`SXN5a` (`bar_seventy_sharp`).** At the hotter bar `A ≤ 1 / 70`, `q0_4d A ≤ Real.log 2` and
`F_4d_sharp A ≤ 1412334 / 100000000 < 1 / 70`. -/
theorem bar_seventy_sharp {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 70) :
    SwapDefectChain.q0_4d A ≤ Real.log 2 ∧
    SwapDefectSpine.F_4d_sharp A ≤ 1412334 / 100000000 ∧
    SwapDefectSpine.F_4d_sharp (1 / 70) < 1 / 70 := by
  have hmain := F_4d_sharp_le_of_le_rat hA0 hA
    (u1 := 10352 / 100000000) (u2 := 42325 / 100000000)
    (u3 := 178409 / 100000000) (u4 := 803400 / 100000000)
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  have h70 := F_4d_sharp_le_of_le_rat (A := 1 / 70) (b := 1 / 70) (by norm_num) le_rfl
    (u1 := 10352 / 100000000) (u2 := 42325 / 100000000)
    (u3 := 178409 / 100000000) (u4 := 803400 / 100000000)
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  exact ⟨hmain.2.1, by linarith [hmain.2.2], by linarith [h70.2.2]⟩

/-- **`SXN5b` (`one_div_sixty_nine_lt_F_4d_sharp`).** Optimality of `K = 70`: at `K = 69`,
`1 / 69 < F_4d_sharp (1 / 69)`, so `1 / 70` is the sharpest unit-fraction bar in `ℕ` at which
`F_4d_sharp` contracts. -/
theorem one_div_sixty_nine_lt_F_4d_sharp :
    (1 / 69 : ℝ) < SwapDefectSpine.F_4d_sharp (1 / 69) := by
  have hb_lb : ∀ {x q blo : ℝ}, 0 ≤ q → q ≤ x → x ≤ 2 / 5 →
      blo ≤ B_rat_lb q → blo ≤ SwapDefectSpine.B_sharp x := by
    intro x q blo hq0 hqx hx25 hblo
    have hx_log2 : x ≤ Real.log 2 := le_trans hx25 SwapDefectChain.two_fifths_lt_log_two.le
    exact le_trans hblo (le_trans (B_rat_lb_le_B_sharp hq0 (le_trans hqx hx25))
      (SwapDefectSpine.B_sharp_mono hq0 hqx hx_log2))
  -- Upper bound q0_4d (1/69) <= 2/5 so B_sharp_mono applies at every step
  have hub69 := F_4d_sharp_le_of_le_rat (A := 1 / 69) (b := 1 / 69) (by norm_num) le_rfl
    (u1 := 10658 / 100000000) (u2 := 43600 / 100000000)
    (u3 := 184000 / 100000000) (u4 := 831000 / 100000000)
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  have hq0_25 : SwapDefectChain.q0_4d (1 / 69) ≤ 2 / 5 := hub69.1
  have hq2_nn : 0 ≤ SwapDefectChain.q2_2d (1 / 69) := by
    unfold SwapDefectChain.q2_2d; linarith [SwapDefectSpine.B_sharp_nonneg (1 / 69)]
  have hq2_le_q1 : SwapDefectChain.q2_2d (1 / 69) ≤ SwapDefectChain.q1_3d (1 / 69) := by
    unfold SwapDefectChain.q1_3d SwapDefectChain.F_2d_sharp
    linarith [hq2_nn, SwapDefectSpine.B_sharp_nonneg (1 / 69),
      SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d (1 / 69))]
  have hq1_nn : 0 ≤ SwapDefectChain.q1_3d (1 / 69) := le_trans hq2_nn hq2_le_q1
  have hq1_le_q0 : SwapDefectChain.q1_3d (1 / 69) ≤ SwapDefectChain.q0_4d (1 / 69) := by
    unfold SwapDefectChain.q0_4d SwapDefectChain.F_3d_sharp SwapDefectChain.F_2d_sharp
    linarith [hq1_nn, SwapDefectSpine.B_sharp_nonneg (1 / 69),
      SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d (1 / 69)),
      SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q1_3d (1 / 69))]
  have hl1 : (1065 / 10000000 : ℝ) ≤ SwapDefectSpine.B_sharp (1 / 69) :=
    hb_lb (q := 1 / 69) (by norm_num) le_rfl (by norm_num) (by norm_num [B_rat_lb])
  set lq2 : ℝ := 2 * (1 / 69) + 1065 / 10000000
  have hlq2 : lq2 ≤ SwapDefectChain.q2_2d (1 / 69) := by
    unfold SwapDefectChain.q2_2d; linarith
  have hl2 : (435 / 1000000 : ℝ) ≤ SwapDefectSpine.B_sharp (SwapDefectChain.q2_2d (1 / 69)) :=
    hb_lb (q := lq2) (by dsimp only [lq2]; norm_num) hlq2
      (le_trans hq2_le_q1 (le_trans hq1_le_q0 hq0_25))
      (by dsimp only [lq2]; norm_num [B_rat_lb])
  set lc1 : ℝ := 2 * (1065 / 10000000) + 435 / 1000000
  have hlc1 : lc1 ≤ SwapDefectChain.F_2d_sharp (1 / 69) := by
    unfold SwapDefectChain.F_2d_sharp; linarith
  set lq1 : ℝ := 2 * lq2 + lc1
  have hlq1 : lq1 ≤ SwapDefectChain.q1_3d (1 / 69) := by
    unfold SwapDefectChain.q1_3d; linarith
  have hl3 : (1835 / 1000000 : ℝ) ≤ SwapDefectSpine.B_sharp (SwapDefectChain.q1_3d (1 / 69)) :=
    hb_lb (q := lq1) (by dsimp only [lq1, lq2, lc1]; norm_num) hlq1
      (le_trans hq1_le_q0 hq0_25)
      (by dsimp only [lq1, lq2, lc1]; norm_num [B_rat_lb])
  set lc2 : ℝ := 2 * lc1 + 1835 / 1000000
  have hlc2 : lc2 ≤ SwapDefectChain.F_3d_sharp (1 / 69) := by
    unfold SwapDefectChain.F_3d_sharp; linarith
  set lq0 : ℝ := 2 * lq1 + lc2
  have hlq0 : lq0 ≤ SwapDefectChain.q0_4d (1 / 69) := by
    unfold SwapDefectChain.q0_4d; linarith
  have hl4 : (824 / 100000 : ℝ) ≤ SwapDefectSpine.B_sharp (SwapDefectChain.q0_4d (1 / 69)) :=
    hb_lb (q := lq0) (by dsimp only [lq0, lq1, lq2, lc1, lc2]; norm_num) hlq0 hq0_25
      (by dsimp only [lq0, lq1, lq2, lc1, lc2]; norm_num [B_rat_lb])
  rw [← SwapDefectChain.F_4d_sharp_eq_step]
  have hfinal : (1 / 69 : ℝ) < 2 * lc2 + 824 / 100000 := by
    dsimp only [lc2, lc1]; norm_num
  linarith

/-- **`SXN5c` (`swapDefect4D_sixteen_mul_le_eighty_of_le_seventy`).** Every box with
`swapDefect4D G (charPlaq G R) β N ≤ 1 / 70` (strictly hotter than `1 / 80` and `1 / 75`) reaches
the kernel's cold bar `≤ 1 / 80` after four doublings (`16 * N`). -/
theorem swapDefect4D_sixteen_mul_le_eighty_of_le_seventy
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (h : swapDefect4D G (charPlaq G R) β N ≤ 1 / 70) :
    swapDefect4D G (charPlaq G R) β (16 * N) ≤ 1 / 80 := by
  have hnn : ∀ M : ℕ, 0 ≤ swapDefect4D G (charPlaq G R) β M :=
    fun M ↦ (interfaceICrit_swapDefect4D_char G R).hA_nonneg β M
  -- Step 1: N -> 2 * N (<= 1413 / 100000)
  obtain ⟨hq0_0, hF0, _⟩ := bar_seventy_sharp (hnn N) h
  have h2N : swapDefect4D G (charPlaq G R) β (2 * N) ≤ 1413 / 100000 := by
    have hd := Aperanton.Klitys.swapDefect4D_doubling_sharp G R β N hq0_0
    linarith
  -- Step 2: 2 * N -> 4 * N (<= 1383 / 100000)
  have hs2 := F_4d_sharp_le_of_le_rat (hnn (2 * N)) h2N
    (u1 := 10128 / 100000000) (u2 := 41400 / 100000000)
    (u3 := 174400 / 100000000) (u4 := 784500 / 100000000)
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  have h4N : swapDefect4D G (charPlaq G R) β (4 * N) ≤ 1383 / 100000 := by
    have hd := Aperanton.Klitys.swapDefect4D_doubling_sharp G R β (2 * N) hs2.2.1
    have hmul4 : 2 * (2 * N) = 4 * N := by omega
    rw [hmul4] at hd
    linarith [hs2.2.2]
  -- Step 3: 4 * N -> 8 * N (<= 1 / 75)
  have hs3 := F_4d_sharp_le_of_le_rat (hnn (4 * N)) h4N
    (u1 := 9701 / 100000000) (u2 := 39635 / 100000000)
    (u3 := 166800 / 100000000) (u4 := 748800 / 100000000)
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
    (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  have h8N : swapDefect4D G (charPlaq G R) β (8 * N) ≤ 1 / 75 := by
    have hd := Aperanton.Klitys.swapDefect4D_doubling_sharp G R β (4 * N) hs3.2.1
    have hmul8 : 2 * (4 * N) = 8 * N := by omega
    rw [hmul8] at hd
    linarith [hs3.2.2]
  -- Step 4: 8 * N -> 16 * N (<= 1 / 80) via swapDefect4D_double_of_le_seventy_five
  have h16 := Aperanton.Klitys.swapDefect4D_double_of_le_seventy_five G R β (8 * N) h8N
  have hmul16 : 2 * (8 * N) = 16 * N := by omega
  rwa [hmul16] at h16

/-- **`SXN5d` (`unboundedCold_of_hotterBar70`).** Reaching the hotter bar `1 / 70` at unbounded
couplings is equivalent to `UnboundedCold` at `1 / 80`. -/
theorem unboundedCold_of_hotterBar70
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    (h70 : ∀ B : ℝ, ∃ β ≥ B, ∃ N > 0, swapDefect4D G (charPlaq G R) β N ≤ 1 / 70) :
    UnboundedCold (swapDefect4D G (charPlaq G R)) := by
  intro B
  obtain ⟨β, hBβ, N, hN, hle70⟩ := h70 B
  refine ⟨β, hBβ, 16 * N, by omega, ?_⟩
  exact swapDefect4D_sixteen_mul_le_eighty_of_le_seventy G R β N hle70

/-- **`SXN5e` (`su2_hotterBar70_implies_neutralColdFluxPointHyp_and_unboundedCold`).** Hotter-bar
`L-IZ-DRESS` reduction on 4D `SU(2)`: if above every `B` there exist `β ≥ B` (`0 ≤ β`) and `L > 0`
with `su2NeutralDefect β L + 2 * Real.log (1 + su2FluxHalf β L) ≤ 1 / 70`, then
`NeutralColdFluxPointHyp SU2Group su2FundRep su2SignTwists` and
`UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep))` both hold. -/
theorem su2_hotterBar70_implies_neutralColdFluxPointHyp_and_unboundedCold
    (hhot : ∀ B : ℝ, ∃ (β : ℝ) (L : ℕ) (hL : NeZero L),
      B ≤ β ∧ 0 ≤ β ∧
      (letI := hL
       su2NeutralDefect β L + 2 * Real.log (1 + su2FluxHalf β L) ≤ 1 / 70)) :
    NeutralColdFluxPointHyp SU2Group su2FundRep su2SignTwists ∧
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) := by
  have hU : UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) := by
    refine unboundedCold_of_hotterBar70 SU2Group su2FundRep fun B ↦ ?_
    obtain ⟨β, L, hL, hBβ, hβ0, hbar⟩ := hhot B
    let _ : NeZero L := hL
    have hf_full_nn : 0 ≤ su2FluxFull β L := by
      unfold su2FluxFull
      have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
      have : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L) a) :=
        fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
      have heq : fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxFull4D L) su2Twist =
          fluxSum SU2Group (charPlaq SU2Group su2FundRep) β
            (cons4 (2 * L) (fun _ ↦ 2 * L)) su2Twist := by
        unfold fluxSum
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        rw [sector_congr_sides SU2Group (boxFull4D_eq_cons4 L) (charPlaq SU2Group su2FundRep) β
              su2Twist ψ,
            sector_congr_sides SU2Group (boxFull4D_eq_cons4 L) (charPlaq SU2Group su2FundRep) β
              su2Twist 0]
      rw [heq]
      exact fluxSum_nonneg_of_sign SU2Group su2FundRep hβ0 (2 * L) (fun _ ↦ 2 * L)
        (fun a b ↦ su2Twist_mem_center a _) su2Twist_ρ su2Eta_pm su2Eta_add
    have hbr_le : su2FluxBracket β L ≤ 2 * Real.log (1 + su2FluxHalf β L) := by
      unfold su2FluxBracket
      linarith [Real.log_nonneg (by linarith : 1 ≤ 1 + su2FluxFull β L)]
    have hsplit := Asu2_eq_neutral_add_flux hβ0 L
    rw [wilsonPlaq_eq_charPlaq] at hsplit
    refine ⟨β, hBβ, L, NeZero.pos L, ?_⟩
    linarith
  have hseq := neutralColdFluxSeqHyp_of_unboundedCold SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier su2SignTwists
    (by rwa [wilsonPlaq_eq_charPlaq])
  exact ⟨neutralColdFluxPointHyp_of_seqHyp SU2Group su2FundRep su2SignTwists hseq, hU⟩

end SharpSeventyBar

end

end Aperanton.SpatialSectorExchangeAndNeutralDoubling4D
