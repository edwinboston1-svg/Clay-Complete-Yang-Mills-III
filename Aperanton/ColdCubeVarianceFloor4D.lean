/-
  Aperanton/ColdCubeVarianceFloor4D.lean -- ASSEMBLY OF CLAIM F (H5, H6) FOR WALL `(V)`
  (YM RECORD §5.1 (ii)): A UNIFORM `k`-INDEPENDENT FLOOR OF `latVar` UNDER ONE COLD BOX, AND
  `hV`, `hdecay`, AND `MeshContraction` ALONG `lastColdScheduleOf` FOR `cubeBump4D` AND `witnessF`
  WITH ZERO HYPOTHESES ON THE MEASURE.

  The slope page, section 92, rows VF1 to VF7 (staked before any line of this file, commit
  92bbb3681e, 2026-11-19 12:08 EST).  Submitted for the readers' check of Slope §93.0 (4)
  (seats `iii-6f`, `iii-44`, and `iii-5e`); until read there against the built module and its
  build and probe records, `(V)` is not marked proved.

  WHAT THIS MODULE PROVES (rows VF1 to VF7 of Slope §92):
    VF1  `cubeBump_time_lower_of_pos`, `latVar_cubeBump_ge_center_layer`: from `hf_pos` (`0 < t₀`),
         `t₀ ≤ c 0 - r`, and once the support window lies inside `[0, m)` on `cube4 (2 * (m + 1))`
         all cross terms in `latVar_cubeBump_eq_sum_layer` are nonnegative (even sums by site
         reflection, odd sums by `RI5` strictly for `t < m`), giving
         `bumpCell 0 ... ^ 2 * layerCov i₀ i₀ ≤ latVar`.
    VF2  `layerCov_zero_one_floor_of_cold`: **H5 assembly** — under one cold box
         `swapDefect4D G C.wilsonPlaq β N₀ ≤ 1/80`, combining `HaarVarPositive4D.staticFloor_pos`
         (`B = d`), `ColdPairTail4D.exists_farSum_le` (`ε = F₀ / 2`), `CubeBumpWindow4D`,
         `LayerTubeResponse4D`, `LayerMirror4D` (H5a), `LayerReflInstances4D` (RI7 at slice `0`,
         RI8 at `1 ≤ j ≤ M - 1`), and `ColdTubeLags4D` (`cold_tube_lag_sum_le` at tube radius
         `ρ₀ + ⌈r / a⌉₊`) produces `γ₂ > 0` and `j₀ ≥ 2` (independent of `k`) with
         `γ₂ ≤ layerCov 0 1` for all `k ≥ j₀`.
    VF3  `layerCov_diag_floor_of_zero_one`: **H6 reading** at BOTH `i₀ = 0` (`RP5`) and `1 ≤ i₀`
         (`LR6`), propagating `γ₂ ≤ layerCov 0 1` to `layerCov i₀ i₀`.
    VF4  `cold_cube_latVar_floor`: under one cold box `swapDefect4D G C.wilsonPlaq β N₀ ≤ 1/80`
         (and no other hypothesis on the measure), produces `c_floor ∈ (0, 1]` and `k₁ : ℕ`
         (independent of `k`) such that `c_floor ≤ latVar` for EVERY `k ≥ k₁`.
    VF5  `simple_cube_latVar_pos_and_decay_lastCold`, `simple_cube_meshContraction_lastCold_witness`,
         `simple_cube_meshContraction_lastCold_witnessF`: for EVERY compact connected simple Lie
         group `G`, EVERY `M > 0`, EVERY `ℓ > 0`, and EVERY `cubeBump4D r hr c` (and in particular
         `ClaySpecEuclideanModel4D.witnessF`), BOTH `hV` and `hdecay` of `ColdScheduleGap4D` CG6
         hold with ZERO hypotheses on the measure, yielding `MeshContraction` at rate
         `Real.log (20 / 17) / ℓ` and mesh `ℓ`.
    VF6  `simple_cube_laws_gap_lastCold_from_offB_rot`: `CubeLawsGap` along `lastColdScheduleOf`
         from `hoffB` and `hrot` ALONE (`hV` and `hdecay` discharged).
    VF7  `unboundedCold_cube_meshContraction_witness`: under `UnboundedCold`, existence of
         `(nb, k, N_lat, a_lat, β_lat)` (`a_lat → 0`, `N_lat * a_lat → +∞`, `β_lat → +∞`) on which
         `hV`, `hdecay`, and `MeshContraction` hold with ZERO `latVar` hypotheses.

  WHAT THIS DOES NOT PROVE (Law 51).  It does NOT prove `(UNB)` (§5.1 (i)), `hoffB` (§5.1 (iii)),
  `hrot` (§5.1 (iv)), `hUrsell4_lb` (§5.1 (v)), or the 4D continuum Yang–Mills mass gap.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.HaarVarPositive4D
import Aperanton.LayerReflPair4D
import Aperanton.LayerReflInstances4D
import Aperanton.CubeBumpWindow4D
import Aperanton.LayerMirror4D
import Aperanton.ColdPairTail4D
import Aperanton.ColdTubeLags4D
import Aperanton.ColdScheduleGap4D
import Aperanton.ClaySpecEuclideanModel4D
import Aperanton.VerticalCurvatureConstruct4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.ColdCubeVarianceFloor4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.SpaceFarSum4D
open Aperanton.PositiveFormShift Aperanton.ActionVarianceFloor4D
open Aperanton.HaarVarPositive4D Aperanton.CubeBumpLayerForm4D
open Aperanton.LayerReading4D Aperanton.LayerTubeResponse4D
open Aperanton.CubeBumpWindow4D Aperanton.LayerMirror4D
open Aperanton.LayerReflPair4D Aperanton.ColdPairTail4D
open Aperanton.ColdTubeLags4D Aperanton.LayerReflInstances4D
open Aperanton.OffDiagGapMesh Aperanton.CubeMeshContraction4D
open Aperanton.ColdScheduleGap4D Aperanton.UnboundedCold
open Aperanton.SimpleLieMatrixReduction4D

noncomputable section

/-! ## Part 1. Support window and nonnegativity of all cross terms (VF1) -/

/-- **VF1 (support lower bound).** If `cubeBump4D r hr c` is supported in `{v | t₀ ≤ v 0}`, then
`t₀ ≤ c 0 - r`. -/
theorem cubeBump_time_lower_of_pos {r : ℝ} (hr : 0 < r) (c : Spacetime4) {t₀ : ℝ}
    (hf_pos : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → t₀ ≤ v 0) :
    t₀ ≤ c 0 - r := by
  by_contra hlt
  replace hlt : c 0 - r < t₀ := not_le.mp hlt
  let δ : ℝ := min (t₀ - (c 0 - r)) r / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact div_pos (lt_min (by linarith) hr) (by norm_num)
  have hδ_lt_r : δ < r := by
    dsimp [δ]
    have h1 : min (t₀ - (c 0 - r)) r ≤ r := min_le_right _ _
    linarith
  have hδ_lt_gap : δ < t₀ - (c 0 - r) := by
    dsimp [δ]
    have h1 : min (t₀ - (c 0 - r)) r ≤ t₀ - (c 0 - r) := min_le_left _ _
    have h2 : 0 < min (t₀ - (c 0 - r)) r := lt_min (by linarith) hr
    linarith
  let t : ℝ := c 0 - r + δ
  let v : Spacetime4 := Function.update c 0 t
  have hv_ne : cubeBump4D r hr c v ≠ 0 := by
    rw [cubeBump4D_apply, cubeBump4DRaw, ← Complex.ofReal_prod]
    rw [Complex.ofReal_ne_zero]
    refine ne_of_gt (Finset.prod_pos fun μ _ ↦ ?_)
    refine (bump1DRad r hr).pos_of_mem_ball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    change |v μ - c μ| < r
    by_cases hμ : μ = 0
    · subst hμ
      simp only [v, Function.update_self, t]
      rw [abs_lt]
      constructor <;> linarith
    · simp only [v, Function.update_of_ne hμ, sub_self, abs_zero]
      exact hr
  have hv0 : t₀ ≤ v 0 := hf_pos v hv_ne
  simp only [v, Function.update_self, t] at hv0
  linarith

/-- The 1D bump integral is strictly positive for any positive radius and any centre. -/
private lemma integral_bump1DRad_pos {r : ℝ} (hr : 0 < r) (c₀ : ℝ) :
    0 < ∫ u : ℝ, bump1DRad r hr (u - c₀) := by
  have h1 := bumpCell_center_pos_uniform 1 one_pos r hr (fun _ : Fin 4 ↦ c₀)
  have hsum := sum_bumpCell 1 1 r hr c₀
  have hle : bumpCell 1 1 r hr c₀ ((⌊c₀ / 1⌋ : ℤ) : ZMod 1) ≤
      ∑ j : ZMod 1, bumpCell 1 1 r hr c₀ j :=
    Finset.single_le_sum (fun j _ ↦ bumpCell_nonneg 1 1 r hr c₀ j) (Finset.mem_univ _)
  rw [hsum] at hle
  exact lt_of_lt_of_le h1.1 (h1.2.trans hle)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **VF1 (dropping cross terms).** On `cube4 (2 * (m + 1))` (`0 < m`) when the time window of
`cubeBump4D r hr c` lies inside `[0, m)`, every term of `latVar_cubeBump_eq_sum_layer` is
nonnegative and `bumpCell 0 ... ^ 2 * layerCov i₀ i₀ ≤ latVar`. -/
theorem latVar_cubeBump_ge_center_layer {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} [NeZero (2 * (m + 1))] (hm : 0 < m)
    {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 0 < r) (c : Spacetime4)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hf_bdd : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → t₀ ≤ v 0)
    (hwin : ⌊(c 0 + r) / a⌋ < (m : ℤ)) :
    bumpCell 0 a r hr (c 0) ((⌊c 0 / a⌋ : ℤ) : ZMod 0) ^ 2 *
        layerCov (N := cube4 (2 * (m + 1))) C.wilsonPlaq β
          (bumpProfile (cube4 (2 * (m + 1))) a r hr c)
          (plaqCubeCellField C.wilsonPlaq)
          ((⌊c 0 / a⌋.toNat : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
          ((⌊c 0 / a⌋.toNat : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) ≤
      latVar C.wilsonPlaq β (cube4 (2 * (m + 1))) a
        (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos := by
  have hs : Continuous C.wilsonPlaq := continuous_charPlaq G C.rep
  have hconj : ∀ g u : G, C.wilsonPlaq (g * u * g⁻¹) = C.wilsonPlaq u := charPlaq_conj G C.rep
  have hinv : ∀ u : G, C.wilsonPlaq u⁻¹ = C.wilsonPlaq u := charPlaq_inv G C.rep
  have hc_lo : t₀ ≤ c 0 - r := cubeBump_time_lower_of_pos hr c hf_pos
  have hlo : (0 : ℤ) ≤ ⌊(c 0 - r) / a⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (by linarith) ha.le)
  have hc0_nonneg : (0 : ℤ) ≤ ⌊c 0 / a⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (by linarith) ha.le)
  have hH : ∀ σ : Site4D (cube4 (2 * (m + 1))),
      bumpProfile (cube4 (2 * (m + 1))) a r hr c
        (σ + (Pi.single 0 1 : Site4D (cube4 (2 * (m + 1))))) =
      bumpProfile (cube4 (2 * (m + 1))) a r hr c σ :=
    bumpProfile_add_single (cube4 (2 * (m + 1))) a r hr c
  have hlat := latVar_cubeBump_eq_sum_layer (N := cube4 (2 * (m + 1)))
    hs hconj hinv β ha r hr c R hR t₀ ht₀ hf_bdd hf_pos
  have hterm_nonneg : ∀ i j : ZMod (cube4 (2 * (m + 1)) 0),
      0 ≤ bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) i *
          bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) j *
          layerCov (N := cube4 (2 * (m + 1))) C.wilsonPlaq β
            (bumpProfile (cube4 (2 * (m + 1))) a r hr c)
            (plaqCubeCellField C.wilsonPlaq) i j := by
    intro i j
    by_cases hi : bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) i = 0
    · rw [hi, zero_mul, zero_mul]
    · by_cases hj : bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) j = 0
      · rw [hj, mul_zero, zero_mul]
      · obtain ⟨p, hp, rfl⟩ := bumpCell_window_nat (cube4 (2 * (m + 1)) 0) ha r hr (c 0)
          hlo hwin i hi
        obtain ⟨q, hq, rfl⟩ := bumpCell_window_nat (cube4 (2 * (m + 1)) 0) ha r hr (c 0)
          hlo hwin j hj
        have hcov_nn : 0 ≤ layerCov (N := cube4 (2 * (m + 1))) C.wilsonPlaq β
            (bumpProfile (cube4 (2 * (m + 1))) a r hr c)
            (plaqCubeCellField C.wilsonPlaq)
            ((p : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
            ((q : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) := by
          rcases Nat.even_or_odd (p + q) with ⟨t, ht⟩ | ⟨t, ht⟩
          · have ht2 : p + q = 2 * t := by omega
            have htm : t < m + 1 := by omega
            exact layerCov_nonneg_of_even (N := cube4 (2 * (m + 1))) (n := m + 1)
              rfl (Nat.succ_pos m) hs hconj hinv β hH ht2 htm
          · have htm : t < m := by omega
            exact layerCov_nonneg_of_odd hm C.rep hβ hH ht htm
        exact mul_nonneg (mul_nonneg (bumpCell_nonneg _ a r hr (c 0) _)
          (bumpCell_nonneg _ a r hr (c 0) _)) hcov_nn
  let i₀Z : ZMod (cube4 (2 * (m + 1)) 0) :=
    ((⌊c 0 / a⌋.toNat : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
  have hsingle : bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) i₀Z *
        bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) i₀Z *
        layerCov (N := cube4 (2 * (m + 1))) C.wilsonPlaq β
          (bumpProfile (cube4 (2 * (m + 1))) a r hr c)
          (plaqCubeCellField C.wilsonPlaq) i₀Z i₀Z ≤
      latVar C.wilsonPlaq β (cube4 (2 * (m + 1))) a
        (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos := by
    rw [hlat]
    have hinner : bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) i₀Z *
          bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) i₀Z *
          layerCov (N := cube4 (2 * (m + 1))) C.wilsonPlaq β
            (bumpProfile (cube4 (2 * (m + 1))) a r hr c)
            (plaqCubeCellField C.wilsonPlaq) i₀Z i₀Z ≤
        ∑ j : ZMod (cube4 (2 * (m + 1)) 0),
          bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) i₀Z *
            bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) j *
            layerCov (N := cube4 (2 * (m + 1))) C.wilsonPlaq β
              (bumpProfile (cube4 (2 * (m + 1))) a r hr c)
              (plaqCubeCellField C.wilsonPlaq) i₀Z j :=
      Finset.single_le_sum (fun j _ ↦ hterm_nonneg i₀Z j) (Finset.mem_univ i₀Z)
    have houter : (∑ j : ZMod (cube4 (2 * (m + 1)) 0),
          bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) i₀Z *
            bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) j *
            layerCov (N := cube4 (2 * (m + 1))) C.wilsonPlaq β
              (bumpProfile (cube4 (2 * (m + 1))) a r hr c)
              (plaqCubeCellField C.wilsonPlaq) i₀Z j) ≤
        ∑ i : ZMod (cube4 (2 * (m + 1)) 0), ∑ j : ZMod (cube4 (2 * (m + 1)) 0),
          bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) i *
            bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) j *
            layerCov (N := cube4 (2 * (m + 1))) C.wilsonPlaq β
              (bumpProfile (cube4 (2 * (m + 1))) a r hr c)
              (plaqCubeCellField C.wilsonPlaq) i j :=
      Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nonneg i j)
        (Finset.mem_univ i₀Z)
    exact hinner.trans houter
  have hi₀_lt : ⌊c 0 / a⌋.toNat < m + 1 := by
    have hle : ⌊c 0 / a⌋ ≤ ⌊(c 0 + r) / a⌋ :=
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) ha.le)
    omega
  have hdiag_nn : 0 ≤ layerCov (N := cube4 (2 * (m + 1))) C.wilsonPlaq β
      (bumpProfile (cube4 (2 * (m + 1))) a r hr c)
      (plaqCubeCellField C.wilsonPlaq) i₀Z i₀Z :=
    layerCov_diag_nonneg (N := cube4 (2 * (m + 1))) (n := m + 1) rfl (Nat.succ_pos m)
      hs hconj hinv β _ hi₀_lt
  have hunif := bumpCell_center_pos_uniform (cube4 (2 * (m + 1)) 0) ha r hr c
  have hcast : i₀Z = ((⌊c 0 / a⌋ : ℤ) : ZMod (cube4 (2 * (m + 1)) 0)) :=
    ZMod.natCast_toNat (cube4 (2 * (m + 1)) 0) hc0_nonneg
  have hC_le : bumpCell 0 a r hr (c 0) ((⌊c 0 / a⌋ : ℤ) : ZMod 0) ≤
      bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) i₀Z := by
    rw [hcast]
    exact hunif.2
  have hCsq : bumpCell 0 a r hr (c 0) ((⌊c 0 / a⌋ : ℤ) : ZMod 0) ^ 2 ≤
      bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) i₀Z *
        bumpCell (cube4 (2 * (m + 1)) 0) a r hr (c 0) i₀Z := by
    rw [sq]
    exact mul_self_le_mul_self hunif.1.le hC_le
  exact (mul_le_mul_of_nonneg_right hCsq hdiag_nn).trans hsingle

/-! ## Part 2. H5 assembly: uniform floor on `layerCov 0 1` under one cold box (VF2) -/

/-- **VF2 (H5 assembly).** Under one cold box `swapDefect4D G C.wilsonPlaq β N₀ ≤ 1/80`, there
exist `γ₂ > 0` and `j₀ ≥ 2` (independent of `k`) such that for every `k ≥ j₀`, on
`cube4 (2 * (2 ^ k * N₀))`, `γ₂ ≤ layerCov 0 1`. -/
theorem layerCov_zero_one_floor_of_cold {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {β : ℝ} (hβ : 0 < β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G C.wilsonPlaq β N₀ ≤ 1 / 80)
    {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 0 < r) (c : Spacetime4) :
    ∃ (γ₂ : ℝ) (j₀ : ℕ), 0 < γ₂ ∧ 2 ≤ j₀ ∧
      ∀ (k : ℕ), j₀ ≤ k → ∀ (M : ℕ) [NeZero (2 * M)], M = 2 ^ k * N₀ →
        γ₂ ≤ layerCov (N := cube4 (2 * M)) C.wilsonPlaq β
          (bumpProfile (cube4 (2 * M)) a r hr c)
          (plaqCubeCellField C.wilsonPlaq)
          ((0 : ℕ) : ZMod (cube4 (2 * M) 0))
          ((1 : ℕ) : ZMod (cube4 (2 * M) 0)) := by
  let F₀ : ℝ := Real.exp (-(48 * (d : ℝ) * |β|)) * haarVar C.wilsonPlaq / (972 * C.wilsonPlaq 1)
  have hF₀ : 0 < F₀ := staticFloor_pos C (d : ℝ) β
  obtain ⟨ρ₀, j₀, _, hj₀2, hfar⟩ :=
    exists_farSum_le C.rep hN₀ (ε := F₀ / 2) (div_pos hF₀ (by norm_num))
  let h_rad : ℕ := ⌈r / a⌉₊
  let ρ_tot : ℕ := ρ₀ + h_rad
  let S : ℝ := ∏ i : Fin 3, ∫ u : ℝ, bump1DRad r hr (u - c i.succ)
  have hS_pos : 0 < S := Finset.prod_pos fun i _ ↦ integral_bump1DRad_pos hr (c i.succ)
  let G₁ : ℝ := 8 * (d : ℝ) ^ 4 * shiftConst 4 β (4 * (d : ℝ)) * Real.exp (β * (4 * (d : ℝ)))
  have hG₁_nn : 0 ≤ G₁ := by
    dsimp [G₁]
    have hsc := shiftConst_nonneg 4 hβ (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ))
    positivity
  have hq1 : tailRate N₀ < 1 := tailRate_lt_one hN₀
  have hCtube_pos : 0 < tubeConst d ρ_tot := by
    unfold tubeConst
    positivity
  let D₁ : ℝ := 2 * tubeConst d ρ_tot * (1 + 2 / (1 - tailRate N₀))
  have hD₁_pos : 0 < D₁ := by
    dsimp [D₁]
    have h1q : 0 < 1 - tailRate N₀ := sub_pos.mpr hq1
    positivity
  let D_tot : ℝ := (3 * (2 * (ρ_tot : ℝ) + 1) ^ 3) * Real.sqrt G₁ + D₁
  have hD_pos : 0 < D_tot := by
    dsimp [D_tot]
    have h0 : 0 ≤ (3 * (2 * (ρ_tot : ℝ) + 1) ^ 3) * Real.sqrt G₁ := by positivity
    linarith
  let γ₂ : ℝ := (S * F₀ / (4 * D_tot)) ^ 2
  have hγ₂_pos : 0 < γ₂ := by
    dsimp [γ₂]
    exact sq_pos_of_pos (div_pos (mul_pos hS_pos hF₀) (by positivity))
  refine ⟨γ₂, j₀, hγ₂_pos, hj₀2, fun k hk M hNe2M hM ↦ ?_⟩
  have h2k4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (le_trans hj₀2 hk)
  have hM4 : 4 ≤ M := by
    calc 4 ≤ 2 ^ k := h2k4
      _ ≤ 2 ^ k * N₀ := Nat.le_mul_of_pos_right _ hN₀
      _ = M := hM.symm
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, M = m + 1 := ⟨M - 1, by omega⟩
  have hm_pos : 0 < m := by omega
  have hNeM : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
  have hs : Continuous C.wilsonPlaq := continuous_charPlaq G C.rep
  have hconj : ∀ g u : G, C.wilsonPlaq (g * u * g⁻¹) = C.wilsonPlaq u := charPlaq_conj G C.rep
  have hinv : ∀ u : G, C.wilsonPlaq u⁻¹ = C.wilsonPlaq u := charPlaq_inv G C.rep
  have habs_c : ∀ u : G, |C.wilsonPlaq u| ≤ C.wilsonPlaq 1 := by
    intro u
    rw [wilsonPlaq_one C]
    exact abs_charPlaq_le_dim G C.rep u
  let H := bumpProfile (cube4 (2 * (m + 1))) a r hr c
  have hH_nn : ∀ σ : Site4D (cube4 (2 * (m + 1))), 0 ≤ H σ :=
    bumpProfile_nonneg (cube4 (2 * (m + 1))) a r hr c
  have hH_t : ∀ σ : Site4D (cube4 (2 * (m + 1))),
      H (σ + (Pi.single 0 1 : Site4D (cube4 (2 * (m + 1))))) = H σ :=
    bumpProfile_add_single (cube4 (2 * (m + 1))) a r hr c
  let x₀ := cellSite (cube4 (2 * (m + 1))) a c
  have hsupp : ∀ σ : Site4D (cube4 (2 * (m + 1))), H σ ≠ 0 → spaceNear h_rad x₀ σ :=
    fun σ hne ↦ spaceNear_of_bumpProfile_ne_zero (cube4 (2 * (m + 1))) ha r hr c σ hne
  have hfar_all : ∀ σ : Site4D (cube4 (2 * (m + 1))),
      farSum (N := cube4 (2 * (m + 1))) C.wilsonPlaq β σ ρ₀ ≤ F₀ / 2 :=
    fun σ ↦ hfar β hβ hcold k hk (m + 1) hM σ
  have hH5b := cov_layer_tubeSum_ge_of_farSum_le (N := cube4 (2 * (m + 1)))
    (L := 2 * (m + 1)) rfl hs hconj hinv habs_c
    (wilsonPlaq_one_pos C) (by omega : 2 ≤ 2 * (m + 1)) β hH_nn hsupp 0 ρ₀ hfar_all
  have hsumW : ∑ σ : Site4D (cube4 (2 * (m + 1))), layerWeight H 0 σ = S :=
    sum_layerWeight_bumpProfile (cube4 (2 * (m + 1))) a r hr c 0
  rw [hsumW] at hH5b
  have hH5b' : S * (F₀ / 2) ≤
      ymExpect4D G C.wilsonPlaq β (cube4 (2 * (m + 1)))
          (fun U ↦ layerField H (plaqCubeCellField C.wilsonPlaq) 0 U *
            tubeSum C.wilsonPlaq x₀ ρ_tot U) -
        ymExpect4D G C.wilsonPlaq β (cube4 (2 * (m + 1)))
          (layerField H (plaqCubeCellField C.wilsonPlaq) 0) *
        ymExpect4D G C.wilsonPlaq β (cube4 (2 * (m + 1)))
          (fun U ↦ tubeSum C.wilsonPlaq x₀ ρ_tot U) := by
    have heq : Real.exp (-(48 * (d : ℝ) * |β|)) * haarVar C.wilsonPlaq / (972 * (d : ℝ)) -
        Real.exp (-(48 * (d : ℝ) * |β|)) * haarVar C.wilsonPlaq / (972 * (d : ℝ)) / 2 =
        Real.exp (-(48 * (d : ℝ) * |β|)) * haarVar C.wilsonPlaq / (972 * (d : ℝ)) / 2 := by ring
    simpa only [F₀, wilsonPlaq_one C, ρ_tot, heq] using hH5b
  have hH5a := cov_layer_tubeSum_eq_two_mul (N := cube4 (2 * (m + 1))) (n := m + 1)
    rfl hs hconj hinv β H x₀ ρ_tot
  rw [hH5a] at hH5b'
  let fslice : ℕ → ℝ := fun j ↦
    ymExpect4D G C.wilsonPlaq β (cube4 (2 * (m + 1)))
        (fun U ↦ layerField H (plaqCubeCellField C.wilsonPlaq) 0 U *
          tubeSliceSum C.wilsonPlaq x₀ ρ_tot (-((j : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) U) -
      ymExpect4D G C.wilsonPlaq β (cube4 (2 * (m + 1)))
        (layerField H (plaqCubeCellField C.wilsonPlaq) 0) *
      ymExpect4D G C.wilsonPlaq β (cube4 (2 * (m + 1)))
        (fun U ↦ tubeSliceSum C.wilsonPlaq x₀ ρ_tot
          (-((j : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) U)
  have hsplit_sum : (∑ j : Fin (m + 1), fslice j) =
      fslice 0 + ∑ j ∈ Finset.Ico 1 (m + 1), fslice j := by
    rw [Fin.sum_univ_eq_sum_range fslice (m + 1), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
  have hhalf : S * F₀ / 4 ≤ fslice 0 + ∑ j ∈ Finset.Ico 1 (m + 1), fslice j := by
    have h1 : S * F₀ / 4 ≤ ∑ j : Fin (m + 1), fslice j := by
      change S * (F₀ / 2) ≤ 2 * ∑ j : Fin (m + 1), fslice j at hH5b'
      linarith
    rwa [hsplit_sum] at h1
  let γ_val : ℝ := layerCov (N := cube4 (2 * (m + 1))) C.wilsonPlaq β H
    (plaqCubeCellField C.wilsonPlaq)
    ((0 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
    ((1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
  have hγ_nn : 0 ≤ γ_val :=
    layerCov_succ_nonneg hm_pos C.rep hβ.le hH_t (t := 0) hm_pos
  have hw_def : charPlaq G C.rep = C.wilsonPlaq := rfl
  have hslice0 : fslice 0 ≤ (3 * (2 * (ρ_tot : ℝ) + 1) ^ 3) * Real.sqrt G₁ * Real.sqrt γ_val := by
    have h0 := abs_cov_layer_zero_tubeSlice_zero_le hm_pos C.rep hβ hH_t x₀ ρ_tot
    rw [hw_def] at h0
    have h0' : |fslice 0| ≤ (3 * (2 * (ρ_tot : ℝ) + 1) ^ 3) * Real.sqrt (G₁ * γ_val) := by
      simpa only [fslice, G₁, γ_val, Nat.cast_zero, neg_zero] using h0
    rw [Real.sqrt_mul hG₁_nn, ← mul_assoc] at h0'
    exact (le_abs_self (fslice 0)).trans h0'
  have hrest : ∑ j ∈ Finset.Ico 1 (m + 1), fslice j ≤ D₁ * Real.sqrt γ_val := by
    have hterm : ∀ j ∈ Finset.Ico 1 (m + 1),
        fslice j ≤ Real.sqrt (lagCov (N := cube4 (2 * (m + 1))) C.wilsonPlaq β x₀ ρ_tot j) *
          Real.sqrt γ_val := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hsq := cov_layer_zero_tubeSlice_neg_sq_le hm_pos C.rep hβ.le hH_t x₀ ρ_tot
        hj.1 (by omega : j ≤ m)
      rw [hw_def] at hsq
      have habs : |fslice j| ≤
          Real.sqrt (lagCov (N := cube4 (2 * (m + 1))) C.wilsonPlaq β x₀ ρ_tot j * γ_val) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul' _ hγ_nn] at habs
      exact (le_abs_self (fslice j)).trans habs
    have hlag := cold_tube_lag_sum_le C.rep hβ hN₀ hcold k (by omega : 1 ≤ k) (m + 1) hM x₀ ρ_tot
    rw [hw_def] at hlag
    calc ∑ j ∈ Finset.Ico 1 (m + 1), fslice j
        ≤ ∑ j ∈ Finset.Ico 1 (m + 1),
            Real.sqrt (lagCov (N := cube4 (2 * (m + 1))) C.wilsonPlaq β x₀ ρ_tot j) *
              Real.sqrt γ_val := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.Ico 1 (m + 1),
            Real.sqrt (lagCov (N := cube4 (2 * (m + 1))) C.wilsonPlaq β x₀ ρ_tot j)) *
            Real.sqrt γ_val := (Finset.sum_mul _ _ _).symm
      _ ≤ D₁ * Real.sqrt γ_val :=
          mul_le_mul_of_nonneg_right hlag (Real.sqrt_nonneg _)
  have hcomb : S * F₀ / 4 ≤ D_tot * Real.sqrt γ_val := by
    have h1 : fslice 0 + ∑ j ∈ Finset.Ico 1 (m + 1), fslice j ≤ D_tot * Real.sqrt γ_val := by
      dsimp [D_tot]
      linarith
    exact hhalf.trans h1
  have hdiv : S * F₀ / (4 * D_tot) ≤ Real.sqrt γ_val := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * D_tot)]
    linarith
  have hsq_le : γ₂ ≤ Real.sqrt γ_val ^ 2 := by
    dsimp [γ₂]
    rw [sq, sq]
    exact mul_self_le_mul_self (div_nonneg (mul_nonneg hS_pos.le hF₀.le) (by positivity)) hdiv
  rwa [Real.sq_sqrt hγ_nn] at hsq_le

/-! ## Part 3. H6 reading at both `i₀ = 0` and `1 ≤ i₀` (VF3) -/

/-- **VF3 (H6 reading).** Propagating `0 < γ₂ ≤ layerCov 0 1` to the diagonal layer `i₀ < M`,
handling both `i₀ = 0` (`LayerReflPair4D.layerCov_reading_zero`) and `1 ≤ i₀`
(`LayerReading4D.layerCov_reading`). -/
theorem layerCov_diag_floor_of_zero_one {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {M : ℕ} [NeZero (2 * M)] (hM : 1 < M) (β : ℝ)
    {H : Site4D (cube4 (2 * M)) → ℝ}
    (hH : ∀ σ : Site4D (cube4 (2 * M)), H (σ + (Pi.single 0 1 : Site4D (cube4 (2 * M)))) = H σ)
    (hH0 : ∀ σ : Site4D (cube4 (2 * M)), 0 ≤ H σ)
    {S γ₂ : ℝ} (hS_eq : ∑ σ : Site4D (cube4 (2 * M)), layerWeight H 0 σ = S) (hS_pos : 0 < S)
    (hγ₂_pos : 0 < γ₂)
    (hγ₂ : γ₂ ≤ layerCov (N := cube4 (2 * M)) C.wilsonPlaq β H (plaqCubeCellField C.wilsonPlaq)
      ((0 : ℕ) : ZMod (cube4 (2 * M) 0)) ((1 : ℕ) : ZMod (cube4 (2 * M) 0)))
    {i₀ : ℕ} (hi₀ : i₀ < M) :
    (if i₀ = 0 then γ₂ ^ 2 / S ^ 2 else γ₂ ^ (2 * i₀) / S ^ (2 * (2 * i₀ - 1))) ≤
      layerCov (N := cube4 (2 * M)) C.wilsonPlaq β H (plaqCubeCellField C.wilsonPlaq)
        ((i₀ : ℕ) : ZMod (cube4 (2 * M) 0)) ((i₀ : ℕ) : ZMod (cube4 (2 * M) 0)) := by
  have hs : Continuous C.wilsonPlaq := continuous_charPlaq G C.rep
  have hconj : ∀ g u : G, C.wilsonPlaq (g * u * g⁻¹) = C.wilsonPlaq u := charPlaq_conj G C.rep
  have hinv : ∀ u : G, C.wilsonPlaq u⁻¹ = C.wilsonPlaq u := charPlaq_inv G C.rep
  have habs : ∀ u : G, |C.wilsonPlaq u| ≤ C.wilsonPlaq 1 := by
    intro u
    rw [wilsonPlaq_one C]
    exact abs_charPlaq_le_dim G C.rep u
  have hs1 := wilsonPlaq_one_pos C
  have hS_eq' : ∑ σ : Site4D (cube4 (2 * M)),
      layerWeight H ((0 : ℕ) : ZMod (cube4 (2 * M) 0)) σ = S := by
    simpa [Nat.cast_zero] using hS_eq
  split_ifs with h0
  · subst h0
    have hr0 := layerCov_reading_zero (N := cube4 (2 * M)) (n := M) rfl hM hs hconj hinv habs hs1
      β hH hH0
    rw [hS_eq'] at hr0
    have hpow : γ₂ ^ 2 ≤ layerCov (N := cube4 (2 * M)) C.wilsonPlaq β H
        (plaqCubeCellField C.wilsonPlaq) ((0 : ℕ) : ZMod (cube4 (2 * M) 0))
        ((1 : ℕ) : ZMod (cube4 (2 * M) 0)) ^ 2 :=
      pow_le_pow_left₀ hγ₂_pos.le hγ₂ 2
    rw [div_le_iff₀ (pow_pos hS_pos 2)]
    exact hpow.trans hr0
  · have hi1 : 1 ≤ i₀ := Nat.pos_of_ne_zero h0
    have hri := layerCov_reading (N := cube4 (2 * M)) (n := M) rfl (by omega) hs hconj hinv
      habs hs1 β hH hH0 hi1 hi₀
    rw [hS_eq'] at hri
    have hpow : γ₂ ^ (2 * i₀) ≤ layerCov (N := cube4 (2 * M)) C.wilsonPlaq β H
        (plaqCubeCellField C.wilsonPlaq) ((0 : ℕ) : ZMod (cube4 (2 * M) 0))
        ((1 : ℕ) : ZMod (cube4 (2 * M) 0)) ^ (2 * i₀) :=
      pow_le_pow_left₀ hγ₂_pos.le hγ₂ (2 * i₀)
    rw [div_le_iff₀ (pow_pos hS_pos _)]
    exact hpow.trans hri

/-! ## Part 4. Uniform `k`-independent `latVar` floor under one cold box (VF4) -/

/-- **VF4. UNIFORM `k`-INDEPENDENT FLOOR OF `latVar` UNDER ONE COLD BOX.**
Under `swapDefect4D G C.wilsonPlaq β N₀ ≤ 1/80` (`0 < β`, `0 < N₀`, `0 < a`), for any
`cubeBump4D r hr c` supported in `{v | t₀ ≤ v 0 ∧ euclidNormSq4 v ≤ R^2}`, there exist
`c_floor ∈ (0, 1]` and `k₁ : ℕ` (independent of `k`) such that for EVERY `k ≥ k₁`,
`c_floor ≤ latVar` on `cube4 (2 * (2 ^ k * N₀))`. -/
theorem cold_cube_latVar_floor {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {β : ℝ} (hβ : 0 < β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G C.wilsonPlaq β N₀ ≤ 1 / 80)
    {a : ℝ} (ha : 0 < a) (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (r : ℝ) (hr : 0 < r) (c : Spacetime4)
    (hf_bdd : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → t₀ ≤ v 0) :
    ∃ (c_floor : ℝ) (k₁ : ℕ), 0 < c_floor ∧ c_floor ≤ 1 ∧
      ∀ (k : ℕ), k₁ ≤ k →
        ∀ [NeZero (2 * (2 ^ k * N₀))],
          c_floor ≤ latVar C.wilsonPlaq β (cube4 (2 * (2 ^ k * N₀))) a
            (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos := by
  obtain ⟨γ₂, j₀, hγ₂_pos, hj₀2, hγ₂_all⟩ :=
    layerCov_zero_one_floor_of_cold C hβ hN₀ hcold ha hr c
  let S : ℝ := ∏ i : Fin 3, ∫ u : ℝ, bump1DRad r hr (u - c i.succ)
  have hS_pos : 0 < S := Finset.prod_pos fun i _ ↦ integral_bump1DRad_pos hr (c i.succ)
  let i₀ : ℕ := ⌊c 0 / a⌋.toNat
  let g_min : ℝ := if i₀ = 0 then γ₂ ^ 2 / S ^ 2 else γ₂ ^ (2 * i₀) / S ^ (2 * (2 * i₀ - 1))
  have hg_pos : 0 < g_min := by
    dsimp [g_min]
    split_ifs
    · exact div_pos (pow_pos hγ₂_pos 2) (pow_pos hS_pos 2)
    · exact div_pos (pow_pos hγ₂_pos _) (pow_pos hS_pos _)
  have hc_lo : t₀ ≤ c 0 - r := cubeBump_time_lower_of_pos hr c hf_pos
  have hC0_pos : 0 < bumpCell 0 a r hr (c 0) ((⌊c 0 / a⌋ : ℤ) : ZMod 0) :=
    (bumpCell_center_pos_uniform 1 ha r hr c).1
  let c_raw : ℝ := bumpCell 0 a r hr (c 0) ((⌊c 0 / a⌋ : ℤ) : ZMod 0) ^ 2 * g_min
  let c_floor : ℝ := min 1 c_raw
  have hc_raw_pos : 0 < c_raw := mul_pos (pow_pos hC0_pos 2) hg_pos
  have hc_floor_pos : 0 < c_floor := lt_min one_pos hc_raw_pos
  have hc_floor_le1 : c_floor ≤ 1 := min_le_left 1 c_raw
  let imax : ℕ := ⌊(c 0 + r) / a⌋.toNat
  let k₁ : ℕ := max j₀ (imax + 3)
  refine ⟨c_floor, k₁, hc_floor_pos, hc_floor_le1, fun k hk hNe ↦ ?_⟩
  have hkj : j₀ ≤ k := le_trans (le_max_left _ _) hk
  have hki : imax + 3 ≤ k := le_trans (le_max_right _ _) hk
  have h2k_gt : k < 2 ^ k := Nat.lt_two_pow_self
  have hM_ge : imax + 4 ≤ 2 ^ k * N₀ := by
    calc imax + 4 ≤ 2 ^ k := by omega
      _ ≤ 2 ^ k * N₀ := Nat.le_mul_of_pos_right _ hN₀
  have hγ₂_k := hγ₂_all k hkj (2 ^ k * N₀) rfl
  have hread : ∀ (M : ℕ) [NeZero (2 * M)], imax + 4 ≤ M →
      γ₂ ≤ layerCov (N := cube4 (2 * M)) C.wilsonPlaq β
        (bumpProfile (cube4 (2 * M)) a r hr c)
        (plaqCubeCellField C.wilsonPlaq)
        ((0 : ℕ) : ZMod (cube4 (2 * M) 0))
        ((1 : ℕ) : ZMod (cube4 (2 * M) 0)) →
      c_floor ≤ latVar C.wilsonPlaq β (cube4 (2 * M)) a
        (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos := by
    intro M hNeM hM4 hγM
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, M = m + 1 := ⟨M - 1, by omega⟩
    have hm_pos : 0 < m := by omega
    have hhi_nonneg : (0 : ℤ) ≤ ⌊(c 0 + r) / a⌋ :=
      Int.floor_nonneg.mpr (div_nonneg (by linarith) ha.le)
    have hwin : ⌊(c 0 + r) / a⌋ < (m : ℤ) := by
      have himax : (imax : ℤ) = ⌊(c 0 + r) / a⌋ := Int.toNat_of_nonneg hhi_nonneg
      omega
    have hi₀_lt : i₀ < m + 1 := by
      have hle : ⌊c 0 / a⌋ ≤ ⌊(c 0 + r) / a⌋ :=
        Int.floor_mono (div_le_div_of_nonneg_right (by linarith) ha.le)
      have h0 : (0 : ℤ) ≤ ⌊c 0 / a⌋ :=
        Int.floor_nonneg.mpr (div_nonneg (by linarith) ha.le)
      omega
    have hVF1 := latVar_cubeBump_ge_center_layer C hβ.le hm_pos ha hr c R hR t₀ ht₀
      hf_bdd hf_pos hwin
    have hVF3 := layerCov_diag_floor_of_zero_one C (M := m + 1) (by omega : 1 < m + 1) β
      (bumpProfile_add_single (cube4 (2 * (m + 1))) a r hr c)
      (bumpProfile_nonneg (cube4 (2 * (m + 1))) a r hr c)
      (sum_layerWeight_bumpProfile (cube4 (2 * (m + 1))) a r hr c 0)
      hS_pos hγ₂_pos hγM hi₀_lt
    have hmul : c_raw ≤ bumpCell 0 a r hr (c 0) ((⌊c 0 / a⌋ : ℤ) : ZMod 0) ^ 2 *
        layerCov (N := cube4 (2 * (m + 1))) C.wilsonPlaq β
          (bumpProfile (cube4 (2 * (m + 1))) a r hr c)
          (plaqCubeCellField C.wilsonPlaq)
          ((i₀ : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
          ((i₀ : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) :=
      mul_le_mul_of_nonneg_left hVF3 (sq_nonneg _)
    exact (min_le_right 1 c_raw).trans (hmul.trans hVF1)
  exact hread (2 ^ k * N₀) hM_ge hγ₂_k

/-! ## Part 5. Unconditional closure of Wall `(V)` along `lastColdScheduleOf` (VF5, VF6, §94.1) -/

/-- **§94.1 (universal-`k` threshold for `hV`, `hdecay`, and `MeshContraction` on
`lastColdScheduleOf`).** There exists a threshold `K₁ : ℕ → ℕ` such that for EVERY sequence of
doublings `k : ℕ → ℕ` with `∀ m, K₁ m ≤ k m`: `k` tends to `+∞`, and on
`N_lat m = 2 * (2 ^ k m * rungN M m)`, `a_lat m = ℓ / rungN M m`, BOTH `hV` and `hdecay` of
`ColdScheduleGap4D` CG6 hold with ZERO hypotheses on the measure, yielding `MeshContraction` at
rate `Real.log (20 / 17) / ℓ` and mesh `ℓ`. -/
theorem simple_cube_meshContraction_lastCold_forall_ge (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} (hM : 0 < M) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (r : ℝ) (hr : 0 < r) (c : Spacetime4)
    (hf_bdd : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → t₀ ≤ v 0) :
    ∃ K₁ : ℕ → ℕ, ∀ (k : ℕ → ℕ), (∀ m : ℕ, K₁ m ≤ k m) →
      Tendsto k atTop atTop ∧
      (∀ m : ℕ, NeZero (2 * (2 ^ k m * rungN M m))) ∧
      ∀ [∀ m : ℕ, NeZero (2 * (2 ^ k m * rungN M m))],
        (∀ m : ℕ, 0 < latVar L.carrier.wilsonPlaq (lastColdScheduleOf G L M m)
          (cube4 (2 * (2 ^ k m * rungN M m))) (ℓ / (rungN M m : ℝ))
          (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c)
          hf_bdd hf_pos) ∧
        (∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
          (latVar L.carrier.wilsonPlaq (lastColdScheduleOf G L M m)
            (cube4 (2 * (2 ^ k m * rungN M m))) (ℓ / (rungN M m : ℝ))
            (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c)
            hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0)) ∧
        MeshContraction (cubeFam L.carrier (fun m ↦ 2 * (2 ^ k m * rungN M m))
            (fun m ↦ ℓ / (rungN M m : ℝ)) (lastColdScheduleOf G L M)
            R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos)
          (Real.log (20 / 17) / ℓ) ℓ := by
  have hrung : ∀ m : ℕ, ∃ (c_m : ℝ) (k₁_m : ℕ), 0 < c_m ∧ c_m ≤ 1 ∧
      ∀ (k : ℕ), k₁_m ≤ k → ∀ [NeZero (2 * (2 ^ k * rungN M m))],
        c_m ≤ latVar L.carrier.wilsonPlaq (lastColdScheduleOf G L M m)
          (cube4 (2 * (2 ^ k * rungN M m))) (ℓ / (rungN M m : ℝ))
          (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c)
          hf_bdd hf_pos := fun m ↦
    cold_cube_latVar_floor L.carrier
      (lastColdOf_pos G L (rungN_pos hM m))
      (rungN_pos hM m)
      (lastColdOf_bar G L (rungN_pos hM m)).le
      (boxSpacing_pos hℓ (rungN_pos hM m))
      R hR t₀ ht₀ r hr c hf_bdd hf_pos
  choose c_seq k₁_seq hc_pos hc_le1 hfloor using hrung
  obtain ⟨K₀, hK₀⟩ := exists_doublings hc_pos
  refine ⟨fun m ↦ max (K₀ m) (k₁_seq m), fun k hk ↦ ?_⟩
  obtain ⟨hρ_bound, hk_top⟩ := hK₀ k (fun m ↦ le_trans (le_max_left _ _) (hk m))
  have hNe : ∀ m : ℕ, NeZero (2 * (2 ^ k m * rungN M m)) := fun m ↦
    ⟨by
      have h1 : 0 < rungN M m := rungN_pos hM m
      have h2 : 0 < 2 ^ k m := Nat.two_pow_pos (k m)
      have h3 : 0 < 2 ^ k m * rungN M m := Nat.mul_pos h2 h1
      omega⟩
  refine ⟨hk_top, hNe, ?_⟩
  intro
  have hfloor_k : ∀ m : ℕ, c_seq m ≤ latVar L.carrier.wilsonPlaq (lastColdScheduleOf G L M m)
      (cube4 (2 * (2 ^ k m * rungN M m))) (ℓ / (rungN M m : ℝ))
      (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos :=
    fun m ↦ hfloor m (k m) (le_trans (le_max_right _ _) (hk m))
  have hV : ∀ m : ℕ, 0 < latVar L.carrier.wilsonPlaq (lastColdScheduleOf G L M m)
      (cube4 (2 * (2 ^ k m * rungN M m))) (ℓ / (rungN M m : ℝ))
      (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos :=
    fun m ↦ lt_of_lt_of_le (hc_pos m) (hfloor_k m)
  have hdecay : ∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
      (latVar L.carrier.wilsonPlaq (lastColdScheduleOf G L M m)
        (cube4 (2 * (2 ^ k m * rungN M m))) (ℓ / (rungN M m : ℝ))
        (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c)
        hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0) :=
    decay_of_floor (fun m ↦ pow_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 20) _)
      hc_pos hc_le1 hfloor_k hρ_bound
  exact ⟨hV, hdecay, simple_cube_meshContraction_lastCold L hM
    (fun m ↦ 2 * (2 ^ k m * rungN M m)) (fun m ↦ ℓ / (rungN M m : ℝ)) R hR t₀ ht₀
    (cubeBump4D r hr c) hf_bdd hf_pos hV k hk_top (fun _ ↦ rfl) hℓ (fun _ ↦ rfl) hdecay⟩

/-- **§94.1 (specialized to `ClaySpecEuclideanModel4D.witnessF`).** Universal-`k` threshold `K₁`
above which `hV`, `hdecay`, and `MeshContraction` hold for `witnessF` on `lastColdScheduleOf`. -/
theorem simple_cube_meshContraction_lastCold_witnessF_forall_ge
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ K₁ : ℕ → ℕ, ∀ (k : ℕ → ℕ), (∀ m : ℕ, K₁ m ≤ k m) →
      Tendsto k atTop atTop ∧
      (∀ m : ℕ, NeZero (2 * (2 ^ k m * rungN M m))) ∧
      ∀ [∀ m : ℕ, NeZero (2 * (2 ^ k m * rungN M m))],
        (∀ m : ℕ, 0 < latVar L.carrier.wilsonPlaq (lastColdScheduleOf G L M m)
          (cube4 (2 * (2 ^ k m * rungN M m))) (ℓ / (rungN M m : ℝ))
          (plaqCubeCellField L.carrier.wilsonPlaq) 3 (by norm_num) 1 one_pos
          witnessF witnessF_bdd witnessF_pos) ∧
        (∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
          (latVar L.carrier.wilsonPlaq (lastColdScheduleOf G L M m)
            (cube4 (2 * (2 ^ k m * rungN M m))) (ℓ / (rungN M m : ℝ))
            (plaqCubeCellField L.carrier.wilsonPlaq) 3 (by norm_num) 1 one_pos
            witnessF witnessF_bdd witnessF_pos)⁻¹ ^ p) atTop (𝓝 0)) ∧
        MeshContraction (cubeFam L.carrier (fun m ↦ 2 * (2 ^ k m * rungN M m))
            (fun m ↦ ℓ / (rungN M m : ℝ)) (lastColdScheduleOf G L M)
            3 (by norm_num) 1 one_pos witnessF witnessF_bdd witnessF_pos)
          (Real.log (20 / 17) / ℓ) ℓ :=
  simple_cube_meshContraction_lastCold_forall_ge L hM hℓ 3 (by norm_num) 1 one_pos
    (1 / 2) (by norm_num) witnessCentre witnessF_bdd witnessF_pos

/-- **§94.1 (universal-`k` `CubeLawsGap` from `hoffB` and `hrot` alone).** There exists `K₁` such
that for EVERY `k` with `∀ m, K₁ m ≤ k m`, `CubeLawsGap` along `lastColdScheduleOf` follows from
`hoffB` and `hrot` ON THAT SAME `k` (`hV` and `hdecay` discharged). -/
theorem simple_cube_laws_gap_lastCold_forall_ge (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} (hM : 0 < M) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (r : ℝ) (hr : 0 < r) (c : Spacetime4)
    (hf_bdd : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → t₀ ≤ v 0) :
    ∃ K₁ : ℕ → ℕ, ∀ (k : ℕ → ℕ), (∀ m : ℕ, K₁ m ≤ k m) →
      Tendsto k atTop atTop ∧
      (∀ m : ℕ, NeZero (2 * (2 ^ k m * rungN M m))) ∧
      ∀ [∀ m : ℕ, NeZero (2 * (2 ^ k m * rungN M m))] (C₀ : ℝ), 1 ≤ C₀ →
        CubeOffBound L.carrier (fun m ↦ 2 * (2 ^ k m * rungN M m))
          (fun m ↦ ℓ / (rungN M m : ℝ)) (lastColdScheduleOf G L M)
          R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos C₀ →
        CubeRotLimit L.carrier (fun m ↦ 2 * (2 ^ k m * rungN M m))
          (fun m ↦ ℓ / (rungN M m : ℝ)) (lastColdScheduleOf G L M)
          R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos →
        CubeLawsGap L.carrier (fun m ↦ 2 * (2 ^ k m * rungN M m))
          (fun m ↦ ℓ / (rungN M m : ℝ)) (lastColdScheduleOf G L M)
          R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos C₀ (Real.log (20 / 17) / ℓ) := by
  obtain ⟨K₁, hK₁⟩ :=
    simple_cube_meshContraction_lastCold_forall_ge L hM hℓ R hR t₀ ht₀ r hr c hf_bdd hf_pos
  refine ⟨K₁, fun k hk ↦ ?_⟩
  obtain ⟨hk_top, hNe, hmain⟩ := hK₁ k hk
  refine ⟨hk_top, hNe, fun C₀ hC₀ hoffB hrot ↦ ?_⟩
  obtain ⟨hV, hdecay, _⟩ := hmain
  exact simple_cube_laws_gap_lastCold L hM (fun m ↦ 2 * (2 ^ k m * rungN M m))
    (fun m ↦ ℓ / (rungN M m : ℝ)) R hR t₀ ht₀ (cubeBump4D r hr c)
    (cubeBump4D_im_eq_zero r hr c) hf_bdd hf_pos hV C₀ hC₀ hoffB hrot k hk_top
    (fun _ ↦ rfl) hℓ (fun _ ↦ rfl) hdecay

/-- **§94.1 (specialized to `witnessF`).** Universal-`k` `CubeLawsGap` from `hoffB` and `hrot`. -/
theorem simple_cube_laws_gap_lastCold_witnessF_forall_ge (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} (hM : 0 < M) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ K₁ : ℕ → ℕ, ∀ (k : ℕ → ℕ), (∀ m : ℕ, K₁ m ≤ k m) →
      Tendsto k atTop atTop ∧
      (∀ m : ℕ, NeZero (2 * (2 ^ k m * rungN M m))) ∧
      ∀ [∀ m : ℕ, NeZero (2 * (2 ^ k m * rungN M m))] (C₀ : ℝ), 1 ≤ C₀ →
        CubeOffBound L.carrier (fun m ↦ 2 * (2 ^ k m * rungN M m))
          (fun m ↦ ℓ / (rungN M m : ℝ)) (lastColdScheduleOf G L M)
          3 (by norm_num) 1 one_pos witnessF witnessF_bdd witnessF_pos C₀ →
        CubeRotLimit L.carrier (fun m ↦ 2 * (2 ^ k m * rungN M m))
          (fun m ↦ ℓ / (rungN M m : ℝ)) (lastColdScheduleOf G L M)
          3 (by norm_num) 1 one_pos witnessF witnessF_bdd witnessF_pos →
        CubeLawsGap L.carrier (fun m ↦ 2 * (2 ^ k m * rungN M m))
          (fun m ↦ ℓ / (rungN M m : ℝ)) (lastColdScheduleOf G L M)
          3 (by norm_num) 1 one_pos witnessF witnessF_bdd witnessF_pos C₀
          (Real.log (20 / 17) / ℓ) :=
  simple_cube_laws_gap_lastCold_forall_ge L hM hℓ 3 (by norm_num) 1 one_pos
    (1 / 2) (by norm_num) witnessCentre witnessF_bdd witnessF_pos

/-- **VF5 (core).** For every compact connected simple Lie group `G`, every `M > 0`, every `ℓ > 0`,
and every `cubeBump4D r hr c` supported in `{v | t₀ ≤ v 0 ∧ euclidNormSq4 v ≤ R^2}`, there exists
`k : ℕ → ℕ` (`Tendsto k atTop atTop`) such that on `N_lat m = 2 * (2^(k m) * rungN M m)` and
`a_lat m = ℓ / rungN M m`, BOTH `hV` and `hdecay` of `ColdScheduleGap4D` CG6 hold. -/
theorem simple_cube_latVar_pos_and_decay_lastCold (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} (hM : 0 < M) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (r : ℝ) (hr : 0 < r) (c : Spacetime4)
    (hf_bdd : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → t₀ ≤ v 0) :
    ∃ (k : ℕ → ℕ),
      Tendsto k atTop atTop ∧
      ∀ [∀ m : ℕ, NeZero (2 * (2 ^ k m * rungN M m))],
        (∀ m : ℕ, 0 < latVar L.carrier.wilsonPlaq (lastColdScheduleOf G L M m)
          (cube4 (2 * (2 ^ k m * rungN M m))) (ℓ / (rungN M m : ℝ))
          (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c)
          hf_bdd hf_pos) ∧
        (∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
          (latVar L.carrier.wilsonPlaq (lastColdScheduleOf G L M m)
            (cube4 (2 * (2 ^ k m * rungN M m))) (ℓ / (rungN M m : ℝ))
            (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c)
            hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0)) := by
  obtain ⟨K₁, hK₁⟩ :=
    simple_cube_meshContraction_lastCold_forall_ge L hM hℓ R hR t₀ ht₀ r hr c hf_bdd hf_pos
  obtain ⟨hk_top, _, hmain⟩ := hK₁ K₁ (fun _ ↦ le_rfl)
  refine ⟨K₁, hk_top, ?_⟩
  obtain ⟨hV, hdecay, _⟩ := hmain
  exact ⟨hV, hdecay⟩

/-- **VF5 (general `cubeBump4D`).** ZERO hypotheses on the measure: for every compact connected
simple Lie group `G`, `M > 0`, `ℓ > 0`, and every `cubeBump4D r hr c` supported in
`{v | t₀ ≤ v 0 ∧ euclidNormSq4 v ≤ R^2}`, both `hV` and `hdecay` hold, yielding `MeshContraction`
at rate `Real.log (20 / 17) / ℓ` and mesh `ℓ`. -/
theorem simple_cube_meshContraction_lastCold_witness (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} (hM : 0 < M) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (r : ℝ) (hr : 0 < r) (c : Spacetime4)
    (hf_bdd : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → t₀ ≤ v 0) :
    ∃ (k N_lat : ℕ → ℕ) (a_lat : ℕ → ℝ),
      (∀ m : ℕ, NeZero (N_lat m)) ∧
      Tendsto k atTop atTop ∧
      (∀ m : ℕ, N_lat m = 2 * (2 ^ k m * rungN M m)) ∧
      (∀ m : ℕ, a_lat m = ℓ / (rungN M m : ℝ)) ∧
      ∀ [∀ m : ℕ, NeZero (N_lat m)],
        (∀ m : ℕ, 0 < latVar L.carrier.wilsonPlaq (lastColdScheduleOf G L M m)
          (cube4 (N_lat m)) (a_lat m)
          (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c)
          hf_bdd hf_pos) ∧
        (∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
          (latVar L.carrier.wilsonPlaq (lastColdScheduleOf G L M m)
            (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c)
            hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0)) ∧
        MeshContraction (cubeFam L.carrier N_lat a_lat (lastColdScheduleOf G L M)
            R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos)
          (Real.log (20 / 17) / ℓ) ℓ := by
  obtain ⟨K₁, hK₁⟩ :=
    simple_cube_meshContraction_lastCold_forall_ge L hM hℓ R hR t₀ ht₀ r hr c hf_bdd hf_pos
  obtain ⟨hk_top, hNe, hmain⟩ := hK₁ K₁ (fun _ ↦ le_rfl)
  exact ⟨K₁, fun m ↦ 2 * (2 ^ K₁ m * rungN M m), fun m ↦ ℓ / (rungN M m : ℝ),
    hNe, hk_top, fun _ ↦ rfl, fun _ ↦ rfl, hmain⟩

/-- **VF5 (specialized to `ClaySpecEuclideanModel4D.witnessF`).** `MeshContraction` for the
target's witness test function `witnessF = cubeBump4D (1/2) _ (2, 0, 0, 0)` with `R = 3`,
`t₀ = 1`, for every compact connected simple Lie group `G`, every `M > 0`, and every `ℓ > 0`. -/
theorem simple_cube_meshContraction_lastCold_witnessF (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} (hM : 0 < M) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ (k N_lat : ℕ → ℕ) (a_lat : ℕ → ℝ),
      (∀ m : ℕ, NeZero (N_lat m)) ∧
      Tendsto k atTop atTop ∧
      (∀ m : ℕ, N_lat m = 2 * (2 ^ k m * rungN M m)) ∧
      (∀ m : ℕ, a_lat m = ℓ / (rungN M m : ℝ)) ∧
      ∀ [∀ m : ℕ, NeZero (N_lat m)],
        (∀ m : ℕ, 0 < latVar L.carrier.wilsonPlaq (lastColdScheduleOf G L M m)
          (cube4 (N_lat m)) (a_lat m)
          (plaqCubeCellField L.carrier.wilsonPlaq) 3 (by norm_num) 1 one_pos
          witnessF witnessF_bdd witnessF_pos) ∧
        (∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
          (latVar L.carrier.wilsonPlaq (lastColdScheduleOf G L M m)
            (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField L.carrier.wilsonPlaq) 3 (by norm_num) 1 one_pos
            witnessF witnessF_bdd witnessF_pos)⁻¹ ^ p) atTop (𝓝 0)) ∧
        MeshContraction (cubeFam L.carrier N_lat a_lat (lastColdScheduleOf G L M)
            3 (by norm_num) 1 one_pos witnessF witnessF_bdd witnessF_pos)
          (Real.log (20 / 17) / ℓ) ℓ :=
  simple_cube_meshContraction_lastCold_witness L hM hℓ 3 (by norm_num) 1 one_pos
    (1 / 2) (by norm_num) witnessCentre witnessF_bdd witnessF_pos

/-- **VF6. `CubeLawsGap` ALONG `lastColdScheduleOf` FROM `hoffB` AND `hrot` ALONE.**
On the witness schedule of VF5, `hV` and `hdecay` are discharged, so `CubeLawsGap` follows from
`hoffB` and `hrot` alone. -/
theorem simple_cube_laws_gap_lastCold_from_offB_rot (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} (hM : 0 < M) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (r : ℝ) (hr : 0 < r) (c : Spacetime4)
    (hf_bdd : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → t₀ ≤ v 0) :
    ∃ (k N_lat : ℕ → ℕ) (a_lat : ℕ → ℝ),
      (∀ m : ℕ, NeZero (N_lat m)) ∧
      Tendsto k atTop atTop ∧
      (∀ m : ℕ, N_lat m = 2 * (2 ^ k m * rungN M m)) ∧
      (∀ m : ℕ, a_lat m = ℓ / (rungN M m : ℝ)) ∧
      ∀ [∀ m : ℕ, NeZero (N_lat m)] (C₀ : ℝ), 1 ≤ C₀ →
        CubeOffBound L.carrier N_lat a_lat (lastColdScheduleOf G L M)
          R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos C₀ →
        CubeRotLimit L.carrier N_lat a_lat (lastColdScheduleOf G L M)
          R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos →
        CubeLawsGap L.carrier N_lat a_lat (lastColdScheduleOf G L M)
          R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos C₀ (Real.log (20 / 17) / ℓ) := by
  obtain ⟨K₁, hK₁⟩ :=
    simple_cube_laws_gap_lastCold_forall_ge L hM hℓ R hR t₀ ht₀ r hr c hf_bdd hf_pos
  obtain ⟨hk_top, hNe, hmain⟩ := hK₁ K₁ (fun _ ↦ le_rfl)
  exact ⟨K₁, fun m ↦ 2 * (2 ^ K₁ m * rungN M m), fun m ↦ ℓ / (rungN M m : ℝ),
    hNe, hk_top, fun _ ↦ rfl, fun _ ↦ rfl, hmain⟩

/-! ## Part 6. Wall `(V)` discharge under `UnboundedCold` (VF7 & §94.1) -/

/-- **§94.1 (universal-`k` companion to VF7).** Under `UnboundedCold`, produces `(nb, a_lat, β_lat)`
and a doubling threshold `K₁` such that for EVERY `k` with `∀ m, K₁ m ≤ k m`, `hV`, `hdecay`,
IR divergence, and `MeshContraction` all hold with ZERO `latVar` hypotheses. -/
theorem unboundedCold_cube_meshContraction_forall_ge {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    (hU : UnboundedCold (swapDefect4D G C.wilsonPlaq)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (r : ℝ) (hr : 0 < r) (c : Spacetime4)
    (hf_bdd : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → t₀ ≤ v 0) :
    ∃ (nb K₁ : ℕ → ℕ) (a_lat β_lat : ℕ → ℝ),
      (∀ m : ℕ, 0 < nb m) ∧
      (∀ m : ℕ, a_lat m = ℓ / (nb m : ℝ)) ∧
      Tendsto β_lat atTop atTop ∧
      Tendsto a_lat atTop (𝓝 0) ∧
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80) ∧
      ∀ (k : ℕ → ℕ), (∀ m : ℕ, K₁ m ≤ k m) →
        Tendsto k atTop atTop ∧
        (∀ m : ℕ, NeZero (2 * (2 ^ k m * nb m))) ∧
        Tendsto (fun m : ℕ ↦ ((2 * (2 ^ k m * nb m) : ℕ) : ℝ) * a_lat m) atTop atTop ∧
        ∀ [∀ m : ℕ, NeZero (2 * (2 ^ k m * nb m))],
          (∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (2 * (2 ^ k m * nb m))) (a_lat m)
            (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos) ∧
          (∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
            (latVar C.wilsonPlaq (β_lat m) (cube4 (2 * (2 ^ k m * nb m))) (a_lat m)
              (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c)
              hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0)) ∧
          MeshContraction (cubeFam C (fun m ↦ 2 * (2 ^ k m * nb m)) a_lat β_lat
              R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos)
            (Real.log (20 / 17) / ℓ) ℓ := by
  have hseed : ∀ m : ℕ, ∃ (β₀ : ℝ) (N₀ : ℕ), (m : ℝ) + 1 ≤ β₀ ∧ 0 < N₀ ∧
      swapDefect4D G C.wilsonPlaq β₀ N₀ ≤ 1 / 80 := fun m ↦ by
    obtain ⟨β₀, hβ₀, N₀, hN₀, hc⟩ := hU ((m : ℝ) + 1)
    exact ⟨β₀, N₀, hβ₀, hN₀, hc⟩
  choose β₀_seq N₀_seq hβ₀_ge hN₀_pos hN₀_cold using hseed
  let nb : ℕ → ℕ := fun m ↦ 2 ^ (m + 1) * N₀_seq m
  have hnb_gt : ∀ m : ℕ, m + 1 < nb m := fun m ↦
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ (hN₀_pos m))
  have hnb_pos : ∀ m : ℕ, 0 < nb m := fun m ↦ lt_of_le_of_lt (Nat.zero_le _) (hnb_gt m)
  have hnb_top : Tendsto nb atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_of_lt (lt_trans (Nat.lt_succ_self m) (hnb_gt m))) tendsto_id
  have hex_eps : ∀ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, β₀_seq m < β → β < β₀_seq m + ε →
      swapDefect4D G C.wilsonPlaq β (nb m) < 1 / 80 := fun m ↦
    Aperanton.VerticalCurvatureConstruct.carrier_cold_open_interval_of_cold_box C
      (hN₀_cold m) m
  choose ε_seq hε_pos hε_cold using hex_eps
  let β_lat : ℕ → ℝ := fun m ↦ β₀_seq m + ε_seq m / 2
  have hβ_gt : ∀ m : ℕ, (m : ℝ) + 1 < β_lat m := fun m ↦ by
    dsimp [β_lat]
    linarith [hβ₀_ge m, hε_pos m]
  have hβ_pos : ∀ m : ℕ, 0 < β_lat m := fun m ↦ lt_trans (by positivity) (hβ_gt m)
  have hβ_top : Tendsto β_lat atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (hβ_gt m).le)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hnb_cold : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80 := fun m ↦
    (hε_cold m (β_lat m) (by dsimp [β_lat]; linarith [hε_pos m])
      (by dsimp [β_lat]; linarith [hε_pos m])).le
  let a_lat : ℕ → ℝ := fun m ↦ ℓ / (nb m : ℝ)
  have ha_zero : Tendsto a_lat atTop (𝓝 0) := boxSpacing_tendsto ℓ hnb_top
  have hrung : ∀ m : ℕ, ∃ (c_m : ℝ) (k₁_m : ℕ), 0 < c_m ∧ c_m ≤ 1 ∧
      ∀ (k : ℕ), k₁_m ≤ k → ∀ [NeZero (2 * (2 ^ k * nb m))],
        c_m ≤ latVar C.wilsonPlaq (β_lat m) (cube4 (2 * (2 ^ k * nb m))) (a_lat m)
          (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos :=
    fun m ↦ cold_cube_latVar_floor C (hβ_pos m) (hnb_pos m) (hnb_cold m)
      (boxSpacing_pos hℓ (hnb_pos m)) R hR t₀ ht₀ r hr c hf_bdd hf_pos
  choose c_seq k₁_seq hc_pos hc_le1 hfloor using hrung
  obtain ⟨K₀, hK₀⟩ := exists_doublings hc_pos
  refine ⟨nb, fun m ↦ max (K₀ m) (k₁_seq m), a_lat, β_lat, hnb_pos, fun _ ↦ rfl,
    hβ_top, ha_zero, hnb_cold, fun k hk ↦ ?_⟩
  obtain ⟨hρ_bound, hk_top⟩ := hK₀ k (fun m ↦ le_trans (le_max_left _ _) (hk m))
  have hNe : ∀ m : ℕ, NeZero (2 * (2 ^ k m * nb m)) := fun m ↦
    ⟨by
      have h1 : 0 < nb m := hnb_pos m
      have h2 : 0 < 2 ^ k m := Nat.two_pow_pos (k m)
      have h3 : 0 < 2 ^ k m * nb m := Nat.mul_pos h2 h1
      omega⟩
  have hIR : Tendsto (fun m : ℕ ↦ ((2 * (2 ^ k m * nb m) : ℕ) : ℝ) * a_lat m) atTop atTop :=
    boxIR hℓ hnb_pos hk_top (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨hk_top, hNe, hIR, ?_⟩
  intro
  have hfloor_k : ∀ m : ℕ, c_seq m ≤ latVar C.wilsonPlaq (β_lat m)
      (cube4 (2 * (2 ^ k m * nb m))) (a_lat m)
      (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos :=
    fun m ↦ hfloor m (k m) (le_trans (le_max_right _ _) (hk m))
  have hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m)
      (cube4 (2 * (2 ^ k m * nb m))) (a_lat m)
      (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos :=
    fun m ↦ lt_of_lt_of_le (hc_pos m) (hfloor_k m)
  have hdecay : ∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
      (latVar C.wilsonPlaq (β_lat m) (cube4 (2 * (2 ^ k m * nb m))) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c)
        hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0) :=
    decay_of_floor (fun m ↦ pow_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 20) _)
      hc_pos hc_le1 hfloor_k hρ_bound
  exact ⟨hV, hdecay, cube_meshContraction_boxSchedule C (fun m ↦ 2 * (2 ^ k m * nb m))
    a_lat β_lat hβ_pos R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos hV k nb hnb_pos
    hnb_top hk_top (fun _ ↦ rfl) hℓ (fun _ ↦ rfl) hnb_cold hdecay⟩

/-- **VF7. `MeshContraction` UNDER `UnboundedCold` WITH ZERO `latVar` HYPOTHESES.**
Under `UnboundedCold (swapDefect4D G C.wilsonPlaq)`, for any `ℓ > 0` and any `cubeBump4D r hr c`
supported in `{v | t₀ ≤ v 0 ∧ euclidNormSq4 v ≤ R^2}`, there exists a schedule `(nb, k, N_lat,
a_lat, β_lat)` with `a_lat → 0`, `N_lat * a_lat → +∞`, `β_lat → +∞`, and `swapDefect4D ≤ 1/80`,
on which `hV`, `hdecay`, and `MeshContraction` ALL hold with ZERO `latVar` hypotheses. -/
theorem unboundedCold_cube_meshContraction_witness {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (hU : UnboundedCold (swapDefect4D G C.wilsonPlaq)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (r : ℝ) (hr : 0 < r) (c : Spacetime4)
    (hf_bdd : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → t₀ ≤ v 0) :
    ∃ (nb k N_lat : ℕ → ℕ) (a_lat β_lat : ℕ → ℝ),
      (∀ m : ℕ, NeZero (N_lat m)) ∧
      (∀ m : ℕ, 0 < nb m) ∧
      Tendsto k atTop atTop ∧
      (∀ m : ℕ, N_lat m = 2 * (2 ^ k m * nb m)) ∧
      (∀ m : ℕ, a_lat m = ℓ / (nb m : ℝ)) ∧
      Tendsto β_lat atTop atTop ∧
      Tendsto a_lat atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop ∧
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80) ∧
      ∀ [∀ m : ℕ, NeZero (N_lat m)],
        (∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos) ∧
        (∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
          (latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c)
            hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0)) ∧
        MeshContraction (cubeFam C N_lat a_lat β_lat R hR t₀ ht₀ (cubeBump4D r hr c)
            hf_bdd hf_pos)
          (Real.log (20 / 17) / ℓ) ℓ := by
  obtain ⟨nb, K₁, a_lat, β_lat, hnb_pos, ha, hβ_top, ha_zero, hnb_cold, hall⟩ :=
    unboundedCold_cube_meshContraction_forall_ge C hU hℓ R hR t₀ ht₀ r hr c hf_bdd hf_pos
  obtain ⟨hk_top, hNe, hIR, hmain⟩ := hall K₁ (fun _ ↦ le_rfl)
  exact ⟨nb, K₁, fun m ↦ 2 * (2 ^ K₁ m * nb m), a_lat, β_lat, hNe, hnb_pos, hk_top,
    fun _ ↦ rfl, ha, hβ_top, ha_zero, hIR, hnb_cold, hmain⟩

end

end Aperanton.ColdCubeVarianceFloor4D

#print axioms Aperanton.ColdCubeVarianceFloor4D.cubeBump_time_lower_of_pos
#print axioms Aperanton.ColdCubeVarianceFloor4D.latVar_cubeBump_ge_center_layer
#print axioms Aperanton.ColdCubeVarianceFloor4D.layerCov_zero_one_floor_of_cold
#print axioms Aperanton.ColdCubeVarianceFloor4D.layerCov_diag_floor_of_zero_one
#print axioms Aperanton.ColdCubeVarianceFloor4D.cold_cube_latVar_floor
#print axioms Aperanton.ColdCubeVarianceFloor4D.simple_cube_meshContraction_lastCold_forall_ge
#print axioms Aperanton.ColdCubeVarianceFloor4D.simple_cube_meshContraction_lastCold_witnessF_forall_ge
#print axioms Aperanton.ColdCubeVarianceFloor4D.simple_cube_laws_gap_lastCold_forall_ge
#print axioms Aperanton.ColdCubeVarianceFloor4D.simple_cube_laws_gap_lastCold_witnessF_forall_ge
#print axioms Aperanton.ColdCubeVarianceFloor4D.simple_cube_latVar_pos_and_decay_lastCold
#print axioms Aperanton.ColdCubeVarianceFloor4D.simple_cube_meshContraction_lastCold_witness
#print axioms Aperanton.ColdCubeVarianceFloor4D.simple_cube_meshContraction_lastCold_witnessF
#print axioms Aperanton.ColdCubeVarianceFloor4D.simple_cube_laws_gap_lastCold_from_offB_rot
#print axioms Aperanton.ColdCubeVarianceFloor4D.unboundedCold_cube_meshContraction_forall_ge
#print axioms Aperanton.ColdCubeVarianceFloor4D.unboundedCold_cube_meshContraction_witness
