/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentreFluxSlab4D
import Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D

/-!
# Pinned Vortex Stiffness `50.10(1)`, Seagull-Free Mean-Current Bound `54.3`, Spin-Character
  Inequality `52.2`, and Two-Wall Multi-Slab Contraction (`Lemma W2`)
  (`Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D`, `PVS1`–`PVS4`)

`W = 0`: differentiation under the Haar integral on compact spaces, Fundamental Theorem of
Calculus, Cauchy–Schwarz / Cramér–Rao inequality, `SU(2)` conjugation parity, elementary spin
Casimir arithmetic, and `2`-torsion Walsh character entrywise contraction.

## What this file proves

Addresses the open pinned-stiffness target `50.10(1)`, `52.2`, `54.3`, and the two-wall slab
contraction `Lemma W2` (`W26_FLUX_TERM.md` §8) toward the flux half of `NeutralColdFluxSeqHyp`:

* **`PVS1` (`pathPartition4D`, `pathExpect4D`, `pinned_mean_current_integral_bound_54_3`,
  `wilson_stiffness_contact_minus_var_and_cramerRao_50_10_1`,
  `ymExpect4D_conjLinkConfig_eq`, `su2_nonAbelianCommObs_mean_zero_and_abelian_foil`):**
  On `linkHaar4D G N`, for any `C²` path of 4D actions `S : ℝ → (Link4D N → G) → ℝ` anchored at
  `S 0 = wilsonAction4D s β`:
  1. `pathPartition4D G N S 0 = wilsonPartition4D G s β N` and
     `pathExpect4D G N S 0 = ymExpect4D G s β N`;
  2. **`54.3` Seagull-Free Mean-Current Integral Bound:**
     `1 - pathPartition4D G N S T_end / wilsonPartition4D G s β N = ∫_0^{T_end} (Z(t)/Z(0)) *
     E_t[-S'_t] dt`, bounded above by `∫_0^{T_end} |pathExpect4D G N S t (S' t)|` whenever
     `pathPartition4D G N S t ≤ wilsonPartition4D G s β N` (`50.3(c)`), avoiding the `O(β N²)`
     second-derivative seagull subtraction;
  3. **`50.10(1)` Contact-Minus-Variance & Cramér–Rao Stiffness Bound on `ymExpect4D`:**
     `HasDerivAt (fun t ↦ -pathExpect4D G N S t (S' t)) (ymExpect4D G s β N (-S'' 0) -
     (ymExpect4D G s β N ((S' 0)²) - (ymExpect4D G s β N (S' 0))²)) 0`, and for any zero-mean
     interior test observable `O` (`ymExpect4D ... O = 0`, `0 < ymExpect4D ... (O²)`),
     `ymExpect4D ... (-S'' 0) - ymExpect4D ... ((S' 0)²) ≤ ymExpect4D ... (-S'' 0) -
     (ymExpect4D ... (S' 0 * O))² / ymExpect4D ... (O²)`;
  4. **Concrete `SU(2)` vs `U(1)` Commutator Test-Observable Foil:**
     Constructs the concrete 4D `SU(2)` off-diagonal colour-weighted plaquette observable
     `su2NonAbelianCommObs`, proves `ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
     su2NonAbelianCommObs = 0` identically at every `β, N` via global `su2JSwap` conjugation
     symmetry of `ymExpect4D`, proves it vanishes identically (`= 0`) on all abelian `U(1)`
     diagonal link configurations, and exhibits a concrete `SU(2)` configuration where it is
     strictly positive.
* **`PVS2` (`su2_spin_stiffness_sharp_52_2_and_so3_foil`):**
  Formalizes `50.3(d)` and `52.2` on any finite `SU(2)` character-spin probability distribution
  `p : Fin M_max → ℝ` (`0 ≤ p m`, `∑ m, p m = 1`):
  `1 - Z_pin(π)/Z_pin(0) = 2 * halfIntWeight p`,
  `halfIntWeight p + (8 / 3) * posIntWeight p ≤ casimirStiffness p`, and
  `1 - Z_pin(π)/Z_pin(0) ≤ 2 * casimirStiffness p - (16 / 3) * posIntWeight p ≤ 2 *
  casimirStiffness p`, contrasted with the `SO(3)` center-blind integer-spin foil where
  `1 - Z_pin(π)/Z_pin(0) = 0` while `casimirStiffness p = 8 / 3 > 0`.
* **`PVS3` (`twoWall_slab_sector_pow_bound`, `twoWall_lattice_fluxSum_pow_bound`):**
  Proves `W26_FLUX_TERM.md` §8 **`Lemma W2`**: for any finite `2`-torsion twist group `A`
  (`∀ a : A, a + a = 0`) and any family of non-negative two-wall slab transfer matrices
  `K_slab : A → Matrix W W ℝ` whose entries at each wall pair `(c₁, c₂)` lie within ratio `[b, m b]`
  (`0 ≤ b`, `1 ≤ m`), every non-trivial Walsh sector `ψ ≠ 0` satisfies
  `|(M_sec ψ ^ n).trace| ≤ ((m - 1) / (m + 1)) ^ n * (M_sec 0 ^ n).trace` for all `n ≥ 1`, and
  therefore `fluxSum ≤ (|A| - 1) * ((m - 1) / (m + 1)) ^ n` with **zero Ginibre wall-ordering
  (`52.8(3)`) hypothesis**.
* **`PVS4` (`tendsto_fluxSum_zero_of_twoWall_slabs`,
  `su2_twoWall_twelveSlabs_unboundedCold_of_neutralCold160`):**
  Welds `PVS3` directly into `NeutralColdFluxSeqHyp`, `NeutralColdFluxPointHyp`, and
  `UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep))` (`m = 3, n = 12` gives
  `7 * (1 / 2) ^ 12 = 7 / 4096 ≤ 1 / 325`).

## What this file does not prove

This file does **not** prove a non-perturbative variance lower bound `Cov_0(S' 0, O)² / Var_0(O) ≥
E_0[-S'' 0] - o_N(1)` driving `κ(β, N) → 0` at intermediate or large `β`, nor does it prove uniform
two-wall kernel ratio bounds `K_slab a c₁ c₂ ∈ [b, m b]` (`m < ∞` independent of `β, L`) or
`SectorCold ... 0 (1 / 160)` (`52.8(2)`) for 4D Wilson Yang–Mills above the strong-coupling window.

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang-Mills mass gap is
not proved.
-/

set_option autoImplicit false

namespace Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity
open Aperanton.UnboundedCold
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D

noncomputable section

/-! ## Section 1 (`PVS1`): 4D Lattice Path-Integral Stiffness `50.10(1)`, `54.3` & `SU(2)` Foil -/

private lemma continuous_integral_of_uncurry {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]
    {F : ℝ → Y → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun t : ℝ ↦ ∫ y : Y, F t y ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let K : Set ℝ := Metric.closedBall t₀ 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall t₀ 1)
  have hK : Continuous (fun (t : K) ↦ ∫ y : Y, F t.1 y ∂μ) :=
    continuous_integral_compact μ (fun (t : K) y ↦ F t.1 y)
      (hF.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hK_on : ContinuousOn (fun t : ℝ ↦ ∫ y : Y, F t y ∂μ) K :=
    continuousOn_iff_continuous_domRestrict.mpr hK
  exact hK_on.continuousAt (Metric.closedBall_mem_nhds t₀ one_pos)

section PathIntegralStiffness

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Partition function along a 1-parameter family of 4D actions `S : ℝ → (Link4D N → G) → ℝ`. -/
def pathPartition4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (S : ℝ → (Link4D N → G) → ℝ) (t : ℝ) : ℝ :=
  ∫ U : Link4D N → G, Real.exp (S t U) ∂(linkHaar4D G N)

/-- Normalized Gibbs expectation along `S : ℝ → (Link4D N → G) → ℝ`. -/
def pathExpect4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (S : ℝ → (Link4D N → G) → ℝ) (t : ℝ) (F : (Link4D N → G) → ℝ) : ℝ :=
  (∫ U : Link4D N → G, Real.exp (S t U) * F U ∂(linkHaar4D G N)) / pathPartition4D G N S t

omit [T2Space G] [SecondCountableTopology G] in
/-- At `S 0 = wilsonAction4D s β`, `pathPartition4D` is `wilsonPartition4D` and `pathExpect4D` is
`ymExpect4D`. -/
theorem pathPartition4D_and_expect_at_wilson (s : G → ℝ) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {S : ℝ → (Link4D N → G) → ℝ}
    (hS0 : S 0 = wilsonAction4D s β) (F : (Link4D N → G) → ℝ) :
    pathPartition4D G N S 0 = wilsonPartition4D G s β N ∧
    pathExpect4D G N S 0 F = ymExpect4D G s β N F := by
  unfold pathExpect4D pathPartition4D ymExpect4D wilsonPartition4D wilsonBoltzmann4D
  rw [hS0]
  exact ⟨rfl, rfl⟩

private lemma pathPartition4D_pos (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {S : ℝ → (Link4D N → G) → ℝ} (hS : Continuous (Function.uncurry S)) (t : ℝ) :
    0 < pathPartition4D G N S t := by
  have hcont : Continuous (fun U : Link4D N → G ↦ Real.exp (S t U)) :=
    Real.continuous_exp.comp (hS.comp (continuous_const.prodMk continuous_id))
  obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hmono := integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hcont)
    (fun U ↦ hU₀ (Set.mem_univ U))
  simp only [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le (Real.exp_pos _) hmono

private lemma hasDerivAt_path_weighted_integral (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {S S' W W' : ℝ → (Link4D N → G) → ℝ}
    (hS : Continuous (Function.uncurry S))
    (hS' : Continuous (Function.uncurry S'))
    (hW : Continuous (Function.uncurry W))
    (hW' : Continuous (Function.uncurry W'))
    (hdS : ∀ t U, HasDerivAt (fun τ ↦ S τ U) (S' t U) t)
    (hdW : ∀ t U, HasDerivAt (fun τ ↦ W τ U) (W' t U) t) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ U : Link4D N → G, Real.exp (S t U) * W t U ∂(linkHaar4D G N))
      (∫ U : Link4D N → G,
        Real.exp (S t₀ U) * (S' t₀ U * W t₀ U + W' t₀ U) ∂(linkHaar4D G N)) t₀ := by
  set Kset : Set (ℝ × (Link4D N → G)) := Metric.closedBall t₀ 1 ×ˢ Set.univ
  have hK : IsCompact Kset := (isCompact_closedBall t₀ 1).prod isCompact_univ
  have hKne : Kset.Nonempty := ⟨(t₀, fun _ ↦ 1), Metric.mem_closedBall_self zero_le_one, trivial⟩
  set G_der : ℝ × (Link4D N → G) → ℝ := fun p ↦
    Real.exp (S p.1 p.2) * (S' p.1 p.2 * W p.1 p.2 + W' p.1 p.2)
  have hG_cont : Continuous G_der :=
    (Real.continuous_exp.comp hS).mul ((hS'.mul hW).add hW')
  obtain ⟨p_max, _, hp_max⟩ := hK.exists_isMaxOn hKne (continuous_abs.comp hG_cont).continuousOn
  set C_dom : ℝ := |G_der p_max|
  have h_diff : ∀ᵐ U ∂(linkHaar4D G N), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun τ ↦ Real.exp (S τ U) * W τ U)
        (Real.exp (S t U) * (S' t U * W t U + W' t U)) t := by
    refine Filter.Eventually.of_forall fun U t _ ↦ ?_
    have h1 := ((hdS t U).exp).mul (hdW t U)
    refine h1.congr_deriv ?_
    ring
  have h_bound : ∀ᵐ U ∂(linkHaar4D G N), ∀ t ∈ Metric.ball t₀ 1,
      ‖Real.exp (S t U) * (S' t U * W t U + W' t U)‖ ≤ C_dom := by
    refine Filter.Eventually.of_forall fun U t ht ↦ ?_
    have hmem : (t, U) ∈ Kset := ⟨Metric.ball_subset_closedBall ht, trivial⟩
    have hb := hp_max hmem
    rwa [Real.norm_eq_abs]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := linkHaar4D G N)
    (F := fun t U ↦ Real.exp (S t U) * W t U)
    (F' := fun t U ↦ Real.exp (S t U) * (S' t U * W t U + W' t U))
    (x₀ := t₀) (bound := fun _ ↦ C_dom)
    (Metric.ball_mem_nhds t₀ one_pos)
    (Filter.Eventually.of_forall fun t ↦
      ((Real.continuous_exp.comp (hS.comp (continuous_const.prodMk continuous_id))).mul
        (hW.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (integrable_continuous_linkHaar4D G
      ((Real.continuous_exp.comp (hS.comp (continuous_const.prodMk continuous_id))).mul
        (hW.comp (continuous_const.prodMk continuous_id))))
    (((Real.continuous_exp.comp (hS.comp (continuous_const.prodMk continuous_id))).mul
      (((hS'.comp (continuous_const.prodMk continuous_id)).mul
        (hW.comp (continuous_const.prodMk continuous_id))).add
        (hW'.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
    h_bound (integrable_const C_dom) h_diff).2

/-- **`PVS1a` (`pinned_mean_current_integral_bound_54_3`).** Seagull-free first-derivative
representation (`54.3`) on `linkHaar4D G N`: for any `C¹` action path `S` starting at
`wilsonAction4D s β`,
`1 - Z(T_end) / wilsonPartition4D = ∫_0^{T_end} (Z(t) / Z(0)) * E_t[-S'_t] dt`, and when
`Z(t) ≤ wilsonPartition4D` on `[0, T_end]` (`50.3(c)`),
`1 - Z(T_end) / wilsonPartition4D ≤ ∫_0^{T_end} |pathExpect4D G N S t (S' t)|`. -/
theorem pinned_mean_current_integral_bound_54_3
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {S S' : ℝ → (Link4D N → G) → ℝ}
    (hS0 : S 0 = wilsonAction4D s β)
    (hS : Continuous (Function.uncurry S))
    (hS' : Continuous (Function.uncurry S'))
    (hdS : ∀ t U, HasDerivAt (fun τ ↦ S τ U) (S' t U) t)
    {T_end : ℝ} (hT : 0 ≤ T_end) :
    let Z0 := wilsonPartition4D G s β N
    1 - pathPartition4D G N S T_end / Z0 =
      (∫ t in (0 : ℝ)..T_end,
        (pathPartition4D G N S t / Z0) * pathExpect4D G N S t (fun U ↦ -S' t U)) ∧
    ((∀ t ∈ Set.Icc (0 : ℝ) T_end, pathPartition4D G N S t ≤ Z0) →
      1 - pathPartition4D G N S T_end / Z0 ≤
        ∫ t in (0 : ℝ)..T_end, |pathExpect4D G N S t (S' t)|) := by
  intro Z0
  have hZ0_eq : pathPartition4D G N S 0 = Z0 :=
    (pathPartition4D_and_expect_at_wilson G s β N hS0 (fun _ ↦ 1)).1
  have hZ0_pos : 0 < Z0 := hZ0_eq ▸ pathPartition4D_pos G N hS 0
  have hd_part : ∀ t : ℝ,
      HasDerivAt (pathPartition4D G N S)
        (∫ U : Link4D N → G, Real.exp (S t U) * S' t U ∂(linkHaar4D G N)) t := by
    intro t
    have h := hasDerivAt_path_weighted_integral G N hS hS'
      (W := fun _ _ ↦ 1) (W' := fun _ _ ↦ 0)
      continuous_const continuous_const hdS (fun τ _ ↦ hasDerivAt_const τ 1) t
    have heq_fn : (fun τ ↦ ∫ U : Link4D N → G, Real.exp (S τ U) * 1 ∂(linkHaar4D G N)) =
        pathPartition4D G N S := by
      funext τ; unfold pathPartition4D; simp
    have heq_d : (∫ U : Link4D N → G, Real.exp (S t U) * (S' t U * 1 + 0) ∂(linkHaar4D G N)) =
        ∫ U : Link4D N → G, Real.exp (S t U) * S' t U ∂(linkHaar4D G N) := by simp
    rwa [heq_fn, heq_d] at h
  have hcont_num : Continuous (fun t : ℝ ↦
      ∫ U : Link4D N → G, Real.exp (S t U) * S' t U ∂(linkHaar4D G N)) :=
    continuous_integral_of_uncurry (linkHaar4D G N)
      (F := fun t U ↦ Real.exp (S t U) * S' t U)
      ((Real.continuous_exp.comp hS).mul hS')
  have hcont_part : Continuous (pathPartition4D G N S) :=
    continuous_integral_of_uncurry (linkHaar4D G N)
      (F := fun t U ↦ Real.exp (S t U)) (Real.continuous_exp.comp hS)
  set f : ℝ → ℝ := fun t ↦ 1 - pathPartition4D G N S t / Z0
  set f' : ℝ → ℝ := fun t ↦
    (pathPartition4D G N S t / Z0) * pathExpect4D G N S t (fun U ↦ -S' t U)
  have hf'_eq : ∀ t : ℝ,
      f' t = -(∫ U : Link4D N → G, Real.exp (S t U) * S' t U ∂(linkHaar4D G N)) / Z0 := by
    intro t
    have hZt_pos := pathPartition4D_pos G N hS t
    unfold f' pathExpect4D
    have hneg : (∫ U : Link4D N → G, Real.exp (S t U) * (-S' t U) ∂(linkHaar4D G N)) =
        -(∫ U : Link4D N → G, Real.exp (S t U) * S' t U ∂(linkHaar4D G N)) := by
      simp_rw [mul_neg, integral_neg]
    rw [hneg]
    field_simp [hZt_pos.ne', hZ0_pos.ne']
  have hdf : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub ((hd_part t).div_const Z0))
    refine h1.congr_deriv ?_
    rw [hf'_eq t]
    ring
  have hf'_cont : Continuous f' := by
    have hfn : f' = fun t ↦
        -(∫ U : Link4D N → G, Real.exp (S t U) * S' t U ∂(linkHaar4D G N)) / Z0 :=
      funext hf'_eq
    rw [hfn]
    exact (hcont_num.neg).div_const Z0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hdf t) (hf'_cont.intervalIntegrable 0 T_end)
  have hf0 : f 0 = 0 := by
    unfold f; rw [hZ0_eq, div_self hZ0_pos.ne', sub_self]
  have hid : 1 - pathPartition4D G N S T_end / Z0 = ∫ t in (0 : ℝ)..T_end, f' t := by
    linarith [hftc, hf0]
  refine ⟨hid, fun hmax ↦ ?_⟩
  rw [hid]
  have hcont_exp : Continuous (fun t : ℝ ↦ |pathExpect4D G N S t (S' t)|) := by
    unfold pathExpect4D
    exact continuous_abs.comp (hcont_num.div hcont_part fun t ↦ (pathPartition4D_pos G N hS t).ne')
  refine intervalIntegral.integral_mono_on hT (hf'_cont.intervalIntegrable 0 T_end)
    (hcont_exp.intervalIntegrable 0 T_end) fun t ht ↦ ?_
  have hZt_pos := pathPartition4D_pos G N hS t
  have hrat0 : 0 ≤ pathPartition4D G N S t / Z0 := div_nonneg hZt_pos.le hZ0_pos.le
  have hrat1 : pathPartition4D G N S t / Z0 ≤ 1 := (div_le_one hZ0_pos).mpr (hmax t ht)
  have hexp_neg : pathExpect4D G N S t (fun U ↦ -S' t U) = -pathExpect4D G N S t (S' t) := by
    unfold pathExpect4D
    simp_rw [mul_neg, integral_neg, neg_div]
  change (pathPartition4D G N S t / Z0) * pathExpect4D G N S t (fun U ↦ -S' t U) ≤
    |pathExpect4D G N S t (S' t)|
  rw [hexp_neg]
  calc (pathPartition4D G N S t / Z0) * (-pathExpect4D G N S t (S' t))
      ≤ (pathPartition4D G N S t / Z0) * |pathExpect4D G N S t (S' t)| :=
        mul_le_mul_of_nonneg_left (neg_le_abs _) hrat0
    _ ≤ 1 * |pathExpect4D G N S t (S' t)| :=
        mul_le_mul_of_nonneg_right hrat1 (abs_nonneg _)
    _ = |pathExpect4D G N S t (S' t)| := one_mul _

/-- **`PVS1b` (`wilson_stiffness_contact_minus_var_and_cramerRao_50_10_1`).** Exact 4D lattice
contact-minus-variance stiffness identity (`50.3(d)`) and `50.10(1)` Cramér–Rao interior-observable
upper bound directly on `ymExpect4D G s β N`. -/
theorem wilson_stiffness_contact_minus_var_and_cramerRao_50_10_1
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {S S' S'' : ℝ → (Link4D N → G) → ℝ}
    (hS0 : S 0 = wilsonAction4D s β)
    (hS : Continuous (Function.uncurry S))
    (hS' : Continuous (Function.uncurry S'))
    (hS'' : Continuous (Function.uncurry S''))
    (hdS : ∀ t U, HasDerivAt (fun τ ↦ S τ U) (S' t U) t)
    (hdS' : ∀ t U, HasDerivAt (fun τ ↦ S' τ U) (S'' t U) t) :
    let E0 := ymExpect4D G s β N
    let κ0 := E0 (fun U ↦ -S'' 0 U) - (E0 (fun U ↦ (S' 0 U) ^ 2) - (E0 (S' 0)) ^ 2)
    HasDerivAt (fun t ↦ -pathExpect4D G N S t (S' t)) κ0 0 ∧
    (E0 (S' 0) = 0 →
      ∀ O : (Link4D N → G) → ℝ, Continuous O → E0 O = 0 → 0 < E0 (fun U ↦ (O U) ^ 2) →
        κ0 ≤ E0 (fun U ↦ -S'' 0 U) - (E0 (fun U ↦ S' 0 U * O U)) ^ 2 / E0 (fun U ↦ (O U) ^ 2)) := by
  intro E0 κ0
  have hZ0_eq : pathPartition4D G N S 0 = wilsonPartition4D G s β N :=
    (pathPartition4D_and_expect_at_wilson G s β N hS0 (fun _ ↦ 1)).1
  have hZ0_pos : 0 < pathPartition4D G N S 0 := pathPartition4D_pos G N hS 0
  have hd_num := hasDerivAt_path_weighted_integral G N hS hS' hS' hS'' hdS hdS' 0
  have hd_den_raw := hasDerivAt_path_weighted_integral G N hS hS'
    (W := fun _ _ ↦ 1) (W' := fun _ _ ↦ 0)
    continuous_const continuous_const hdS (fun τ _ ↦ hasDerivAt_const τ 1) 0
  have hd_den : HasDerivAt (pathPartition4D G N S)
      (∫ U : Link4D N → G, Real.exp (S 0 U) * S' 0 U ∂(linkHaar4D G N)) 0 := by
    have heq_fn : (fun τ ↦ ∫ U : Link4D N → G, Real.exp (S τ U) * 1 ∂(linkHaar4D G N)) =
        pathPartition4D G N S := by funext τ; unfold pathPartition4D; simp
    have heq_d : (∫ U : Link4D N → G, Real.exp (S 0 U) * (S' 0 U * 1 + 0) ∂(linkHaar4D G N)) =
        ∫ U : Link4D N → G, Real.exp (S 0 U) * S' 0 U ∂(linkHaar4D G N) := by simp
    rwa [heq_fn, heq_d] at hd_den_raw
  have hd_quot := (hd_num.div hd_den hZ0_pos.ne').neg
  have hd_stiff : HasDerivAt (fun t ↦ -pathExpect4D G N S t (S' t)) κ0 0 := by
    refine hd_quot.congr_deriv ?_
    set Z0 := pathPartition4D G N S 0
    have hZ0_ne : Z0 ≠ 0 := hZ0_pos.ne'
    have hsplit_int :
        (∫ U : Link4D N → G,
          Real.exp (S 0 U) * (S' 0 U * S' 0 U + S'' 0 U) ∂(linkHaar4D G N)) =
        (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (S' 0 U) ^ 2 ∂(linkHaar4D G N)) -
          (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (-S'' 0 U) ∂(linkHaar4D G N)) := by
      have hcJ : Continuous (S' 0) := hS'.comp (continuous_const.prodMk continuous_id)
      have hcJ2 : Continuous (fun U : Link4D N → G ↦ (S' 0 U) ^ 2) := (continuous_pow 2).comp hcJ
      have hcH_neg : Continuous (fun U : Link4D N → G ↦ -S'' 0 U) :=
        continuous_neg.comp (hS''.comp (continuous_const.prodMk continuous_id))
      have hi1 := integrable_boltzmann_mul G hs β N hcJ2
      have hi2 := integrable_boltzmann_mul G hs β N hcH_neg
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      dsimp only
      have hboltz : Real.exp (S 0 U) = wilsonBoltzmann4D s β U := by
        unfold wilsonBoltzmann4D; rw [hS0]
      rw [hboltz]
      ring
    have hJ_int : (∫ U : Link4D N → G, Real.exp (S 0 U) * S' 0 U ∂(linkHaar4D G N)) =
        ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * S' 0 U ∂(linkHaar4D G N) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      unfold wilsonBoltzmann4D; rw [hS0]
    rw [hsplit_int, hJ_int]
    dsimp only [κ0, E0, ymExpect4D]
    rw [← hZ0_eq]
    field_simp [hZ0_ne]
    ring
  refine ⟨hd_stiff, fun hJ0 O hO_cont _ hO2_pos ↦ ?_⟩
  -- Cramér–Rao via `0 ≤ E0 ((S' 0 - c * O)^2)` at `c = E0 (S' 0 * O) / E0 (O^2)`
  set J := S' 0
  have hJ_cont : Continuous J := hS'.comp (continuous_const.prodMk continuous_id)
  have hJ2_cont : Continuous (fun U : Link4D N → G ↦ (J U) ^ 2) := (continuous_pow 2).comp hJ_cont
  have hO2_cont : Continuous (fun U : Link4D N → G ↦ (O U) ^ 2) := (continuous_pow 2).comp hO_cont
  set vO := E0 (fun U ↦ (O U) ^ 2)
  set cJO := E0 (fun U ↦ J U * O U)
  set lam : ℝ := cJO / vO
  have hc_JO : Continuous (fun U : Link4D N → G ↦ (2 * lam) * (J U * O U)) :=
    continuous_const.mul (hJ_cont.mul hO_cont)
  have hc_O2 : Continuous (fun U : Link4D N → G ↦ lam ^ 2 * (O U) ^ 2) :=
    continuous_const.mul hO2_cont
  have hc_sub : Continuous (fun U : Link4D N → G ↦ (J U) ^ 2 - (2 * lam) * (J U * O U)) :=
    hJ2_cont.sub hc_JO
  have hnn : 0 ≤ E0 (fun U ↦ (J U - lam * O U) ^ 2) :=
    ymExpect4D_nonneg G hs β N fun U ↦ sq_nonneg _
  have hexpand : E0 (fun U ↦ (J U - lam * O U) ^ 2) =
      E0 (fun U ↦ (J U) ^ 2) - 2 * lam * cJO + lam ^ 2 * vO := by
    have hfun : (fun U : Link4D N → G ↦ (J U - lam * O U) ^ 2) =
        fun U ↦ ((J U) ^ 2 - (2 * lam) * (J U * O U)) + lam ^ 2 * (O U) ^ 2 := by
      funext U; ring
    dsimp only [E0]
    rw [hfun,
      ymExpect4D_add G hs β N hc_sub hc_O2,
      ymExpect4D_sub G hs β N hJ2_cont hc_JO,
      ymExpect4D_const_mul G s β N (2 * lam) (fun U ↦ J U * O U),
      ymExpect4D_const_mul G s β N (lam ^ 2) (fun U ↦ (O U) ^ 2)]
  have hcs : cJO ^ 2 / vO ≤ E0 (fun U ↦ (J U) ^ 2) := by
    have h1 : E0 (fun U ↦ (J U) ^ 2) - 2 * lam * cJO + lam ^ 2 * vO =
        E0 (fun U ↦ (J U) ^ 2) - cJO ^ 2 / vO := by
      dsimp only [lam]
      field_simp [hO2_pos.ne']
      ring
    linarith [hnn, hexpand, h1]
  dsimp only [κ0]
  rw [hJ0, zero_pow two_ne_zero, sub_zero]
  linarith

omit [T2Space G] in
/-- Global conjugation `U ↦ fun e ↦ g * U e * g⁻¹` preserves `ymExpect4D` for every class function
`s`. -/
theorem ymExpect4D_conjLinkConfig_eq {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (g : G) (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ F (fun e ↦ g * U e * g⁻¹)) = ymExpect4D G s β N F :=
  ymExpect4D_gauge_invariant G hs_conj β N F (fun _ : Site4D N ↦ g)

end PathIntegralStiffness

/-- Quaternion `j` element `su2OfPair 0 1` (`!![0, -1; 1, 0] ∈ SU2Group`). -/
def su2JSwap : SU2Group := su2OfPair 0 1 (by simp)

/-- Concrete non-abelian colour-weighted plaquette test observable on `Link4D N → SU2Group`:
`(plaquetteHolonomy4D U p₀)_{00}.im * Complex.normSq ((U e₀)_{10})`. -/
def su2NonAbelianCommObs {N : Fin 4 → ℕ} (p₀ : Plaquette4D N) (e₀ : Link4D N)
    (U : Link4D N → SU2Group) : ℝ :=
  ((plaquetteHolonomy4D U p₀).1.1 0 0).im * Complex.normSq ((U e₀).1.1 1 0)

/-- **`PVS1c` (`su2_nonAbelianCommObs_mean_zero_and_abelian_foil`).** Concrete 4D `SU(2)` vs `U(1)`
separation for `50.10(1)` test observables:
1. `su2NonAbelianCommObs` has **exact zero Wilson expectation** `ymExpect4D = 0` on every `4D`
   lattice `N` and every coupling `β` (by `su2JSwap` conjugation oddness);
2. On every abelian `U(1)` diagonal configuration (`(U e)_{10} = 0`), `su2NonAbelianCommObs U = 0`
   identically (zero Cramér–Rao capture on `4D U(1)`);
3. On `SU2Group`, `Complex.normSq (su2JSwap_{10}) = 1 > 0` (`SU(2)` off-diagonal colour channel is
   active). -/
theorem su2_nonAbelianCommObs_mean_zero_and_abelian_foil
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (p₀ : Plaquette4D N) (e₀ : Link4D N) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (su2NonAbelianCommObs p₀ e₀) = 0 ∧
    (∀ U : Link4D N → SU2Group, (∀ e, (U e).1.1 1 0 = 0) → su2NonAbelianCommObs p₀ e₀ U = 0) ∧
    Complex.normSq (su2JSwap.1.1 1 0) = 1 := by
  have hj_conj : ∀ u : SU2Group,
      ((su2JSwap * u * su2JSwap⁻¹).1.1 0 0).im = -(u.1.1 0 0).im ∧
      Complex.normSq ((su2JSwap * u * su2JSwap⁻¹).1.1 1 0) = Complex.normSq (u.1.1 1 0) := by
    intro u
    have hu := su2_eq_su2OfPair u
    set a := u.1.1 0 0
    set b := u.1.1 1 0
    have hnorm := su2_col0_normSq_sum u
    have hj_inv : su2JSwap⁻¹ = su2OfPair 0 (-1) (by simp) := by
      unfold su2JSwap
      rw [su2OfPair_inv]
      simp
    have hmat : ((su2JSwap * u * su2JSwap⁻¹).1.1 : Matrix (Fin 2) (Fin 2) ℂ) =
        !![starRingEnd ℂ a, -b; starRingEnd ℂ b, a] := by
      rw [su2_coe_mul, su2_coe_mul, hj_inv]
      conv_lhs => arg 1; arg 2; rw [hu]
      unfold su2JSwap
      simp only [su2OfPair_val, matrix_mul_fin2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b]
    have h00 : (su2JSwap * u * su2JSwap⁻¹).1.1 0 0 = starRingEnd ℂ a := by
      rw [hmat]; simp
    have h10 : (su2JSwap * u * su2JSwap⁻¹).1.1 1 0 = starRingEnd ℂ b := by
      rw [hmat]; simp
    rw [h00, h10, Complex.conj_im, Complex.normSq_conj]
    exact ⟨rfl, rfl⟩
  have hodd : ∀ U : Link4D N → SU2Group,
      su2NonAbelianCommObs p₀ e₀ (fun e ↦ su2JSwap * U e * su2JSwap⁻¹) =
        -su2NonAbelianCommObs p₀ e₀ U := by
    intro U
    unfold su2NonAbelianCommObs
    have hhol : plaquetteHolonomy4D (fun e ↦ su2JSwap * U e * su2JSwap⁻¹) p₀ =
        su2JSwap * plaquetteHolonomy4D U p₀ * su2JSwap⁻¹ := by
      unfold plaquetteHolonomy4D; group
    rw [hhol, (hj_conj (plaquetteHolonomy4D U p₀)).1, (hj_conj (U e₀)).2, neg_mul]
  have heq := ymExpect4D_conjLinkConfig_eq SU2Group (charPlaq_conj SU2Group su2FundRep)
    β N su2JSwap (su2NonAbelianCommObs p₀ e₀)
  simp_rw [hodd] at heq
  rw [ymExpect4D_neg] at heq
  refine ⟨by linarith, fun U hU ↦ ?_, ?_⟩
  · unfold su2NonAbelianCommObs
    rw [hU e₀, Complex.normSq_zero, mul_zero]
  · unfold su2JSwap
    simp

/-! ## Section 2 (`PVS2`): `50.3(d)` & `52.2` Spin-Character Stiffness & `SO(3)` Zero-Foil -/

section SpinCharacterStiffness

/-- Half-integer spin weight `h_odd = ∑_{m odd} p m` in `SU(2)` character label `m = 2s`. -/
def halfIntWeight {M_max : ℕ} (p : Fin M_max → ℝ) : ℝ :=
  ∑ m : Fin M_max, if Odd m.1 then p m else 0

/-- Positive integer spin weight `a_int = ∑_{m ≥ 2 even} p m` (`s = 1, 2, ...`). -/
def posIntWeight {M_max : ℕ} (p : Fin M_max → ℝ) : ℝ :=
  ∑ m : Fin M_max, if Even m.1 ∧ 2 ≤ m.1 then p m else 0

/-- Exact `SU(2)` Casimir stiffness `κ = ∑_m (m (m + 2) / 3) * p m = (4 / 3) ⟨s (s + 1)⟩_p`. -/
def casimirStiffness {M_max : ℕ} (p : Fin M_max → ℝ) : ℝ :=
  ∑ m : Fin M_max, (((m.1 : ℝ) * ((m.1 : ℝ) + 2)) / 3) * p m

/-- Normalized center-twisted character ratio `Z_pin(π) / Z_pin(0) = ∑_m (-1)^m p m`. -/
def centerTwistCharRatio {M_max : ℕ} (p : Fin M_max → ℝ) : ℝ :=
  ∑ m : Fin M_max, (if Odd m.1 then (-1 : ℝ) else 1) * p m

/-- **`PVS2` (`su2_spin_stiffness_sharp_52_2_and_so3_foil`).** Sharp `52.2` decomposition:
1. `1 - centerTwistCharRatio p = 2 * halfIntWeight p`;
2. `halfIntWeight p + (8 / 3) * posIntWeight p ≤ casimirStiffness p`;
3. `1 - centerTwistCharRatio p ≤ 2 * casimirStiffness p - (16 / 3) * posIntWeight p ≤ 2 *
   casimirStiffness p`;
4. **`SO(3)` Center-Blind Foil:** When all odd modes vanish (`∀ m, Odd m.1 → p m = 0`),
   `1 - centerTwistCharRatio p = 0`, while the pure spin-1 (`m = 2`) distribution has
   `casimirStiffness = 8 / 3 > 0`. -/
theorem su2_spin_stiffness_sharp_52_2_and_so3_foil :
    (∀ {M_max : ℕ} (p : Fin M_max → ℝ),
      (∀ m, 0 ≤ p m) → (∑ m, p m = 1) →
      1 - centerTwistCharRatio p = 2 * halfIntWeight p ∧
      halfIntWeight p + (8 / 3 : ℝ) * posIntWeight p ≤ casimirStiffness p ∧
      1 - centerTwistCharRatio p ≤
        2 * casimirStiffness p - (16 / 3 : ℝ) * posIntWeight p ∧
      2 * casimirStiffness p - (16 / 3 : ℝ) * posIntWeight p ≤ 2 * casimirStiffness p) ∧
    (∀ {M_max : ℕ} (p : Fin M_max → ℝ),
      (∑ m, p m = 1) → (∀ m, Odd m.1 → p m = 0) → 1 - centerTwistCharRatio p = 0) ∧
    casimirStiffness (![0, 0, (1 : ℝ)] : Fin 3 → ℝ) = 8 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro M_max p hp_nn hp_sum
    have hdiff : 1 - centerTwistCharRatio p = 2 * halfIntWeight p := by
      rw [← hp_sum]
      unfold centerTwistCharRatio halfIntWeight
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> ring
    have ha_nn : 0 ≤ posIntWeight p :=
      Finset.sum_nonneg fun m _ ↦ by
        by_cases hc : Even m.1 ∧ 2 ≤ m.1 <;> simp [hc, hp_nn m]
    have hcas : halfIntWeight p + (8 / 3 : ℝ) * posIntWeight p ≤ casimirStiffness p := by
      unfold halfIntWeight posIntWeight casimirStiffness
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hpm := hp_nn m
      by_cases hodd : Odd m.1
      · have hnot_ev : ¬ (Even m.1 ∧ 2 ≤ m.1) := fun h ↦ (Nat.not_even_iff_odd.mpr hodd) h.1
        simp only [hodd, hnot_ev, ↓reduceIte, mul_zero, add_zero]
        obtain ⟨k, hk⟩ := hodd
        have hm1 : (1 : ℝ) ≤ m.1 := by exact_mod_cast (by omega : 1 ≤ m.1)
        have hcoef : (1 : ℝ) ≤ ((m.1 : ℝ) * ((m.1 : ℝ) + 2)) / 3 := by nlinarith
        nlinarith
      · have hev : Even m.1 := Nat.not_odd_iff_even.mp hodd
        by_cases h2 : 2 ≤ m.1
        · have hcond : Even m.1 ∧ 2 ≤ m.1 := ⟨hev, h2⟩
          simp only [hodd, hcond, ↓reduceIte, zero_add]
          have hm2 : (2 : ℝ) ≤ m.1 := by exact_mod_cast h2
          have hcoef : (8 / 3 : ℝ) ≤ ((m.1 : ℝ) * ((m.1 : ℝ) + 2)) / 3 := by nlinarith
          exact mul_le_mul_of_nonneg_right hcoef hpm
        · have hcond : ¬ (Even m.1 ∧ 2 ≤ m.1) := fun h ↦ h2 h.2
          simp only [hodd, hcond, ↓reduceIte, mul_zero, add_zero]
          exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
            (by norm_num)) hpm
    refine ⟨hdiff, hcas, by linarith, by linarith⟩
  · intro M_max p hp_sum hso3
    rw [← hp_sum]
    unfold centerTwistCharRatio
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hodd : Odd m.1
    · rw [hso3 m hodd]; simp
    · simp [hodd]
  · unfold casimirStiffness
    rw [Fin.sum_univ_three]
    norm_num

end SpinCharacterStiffness

/-! ## Section 3 (`PVS3`): `Lemma W2` — Two-Wall Multi-Slab Exponential Contraction -/

section TwoWallSlabLemmaW2

/-- Walsh sector matrix `(card A)⁻¹ * ∑_a Re(ψ a) * K_slab a` of a two-wall slab kernel. -/
def twoWallSectorMatrix {A W : Type*} [AddCommGroup A] [Fintype A]
    (K_slab : A → Matrix W W ℝ) (ψ : AddChar A ℂ) : Matrix W W ℝ :=
  fun c₁ c₂ ↦ (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (ψ a).re * K_slab a c₁ c₂

private lemma twoTorsion_addChar_vals_and_balance {A : Type*} [AddCommGroup A] [Fintype A]
    (h2tor : ∀ a : A, a + a = 0) {ψ : AddChar A ℂ} (hψ : ψ ≠ 0) :
    (∀ a : A, (ψ a).re = 1 ∨ (ψ a).re = -1) ∧
    (Finset.univ.filter fun a : A ↦ (ψ a).re = 1).card =
      (Finset.univ.filter fun a : A ↦ (ψ a).re = -1).card := by
  classical
  have hsq : ∀ b : A, ψ b * ψ b = 1 := by
    intro b
    rw [← AddChar.map_add_eq_mul, h2tor b, AddChar.map_zero_eq_one]
  have hpm_c : ∀ b : A, ψ b = 1 ∨ ψ b = -1 := fun b ↦
    mul_self_eq_one_iff.mp (hsq b)
  have hpm : ∀ a : A, (ψ a).re = 1 ∨ (ψ a).re = -1 := by
    intro a
    rcases hpm_c a with h | h <;> rw [h] <;> simp
  -- Orthogonality of nontrivial character: ∑_{b : A} ψ b = 0
  have hsum_zero : ∑ a : A, (ψ a).re = 0 := by
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : A, ψ a₀ ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hψ
      ext a
      simpa using hall a
    have ha₀_neg1 : ψ a₀ = -1 := (hpm_c a₀).resolve_left ha₀
    have hshift : (∑ b : A, ψ b) = ψ a₀ * ∑ b : A, ψ b := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft a₀)]
      have hstep : ∀ b : A, ψ ((Equiv.addLeft a₀) b) = ψ a₀ * ψ b :=
        fun b ↦ AddChar.map_add_eq_mul ψ a₀ b
      simp_rw [hstep]
      rw [← Finset.mul_sum]
    rw [ha₀_neg1] at hshift
    have h2z : (2 : ℂ) * ∑ b : A, ψ b = 0 := by linear_combination hshift
    have hz_c : ∑ b : A, ψ b = 0 := (mul_eq_zero.mp h2z).resolve_left two_ne_zero
    have hre := congrArg Complex.re hz_c
    simpa using hre
  set S_pos := Finset.univ.filter fun a : A ↦ (ψ a).re = 1
  set S_neg := Finset.univ.filter fun a : A ↦ (ψ a).re = -1
  have hdisj : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_filter]
    intro a _ h1 h2; linarith
  have hunion : S_pos ∪ S_neg = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_pos, S_neg]
    exact ⟨fun _ ↦ trivial, fun _ ↦ hpm a⟩
  have hsplit : (∑ a : A, (ψ a).re) = (S_pos.card : ℝ) - (S_neg.card : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hp : (∑ a ∈ S_pos, (ψ a).re) = S_pos.card := by
      rw [Finset.sum_congr rfl (fun a ha ↦ (Finset.mem_filter.mp ha).2), Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have hn : (∑ a ∈ S_neg, (ψ a).re) = -(S_neg.card : ℝ) := by
      rw [Finset.sum_congr rfl (fun a ha ↦ (Finset.mem_filter.mp ha).2), Finset.sum_const,
        nsmul_eq_mul]
      ring
    linarith
  have hcard_eq_r : (S_pos.card : ℝ) = (S_neg.card : ℝ) := by linarith
  exact ⟨hpm, Nat.cast_injective hcard_eq_r⟩

/-- **`PVS3a` (`twoWall_slab_sector_pow_bound`).** `W26_FLUX_TERM.md` §8 **`Lemma W2`**:
for any finite `2`-torsion twist group `A`, if at every wall pair `(c₁, c₂)` the slab kernel entries
`K_slab a c₁ c₂` lie in `[b, m * b]` (`0 ≤ b`, `1 ≤ m`), then for every `ψ ≠ 0` and every `n ≥ 1`:
1. `|twoWallSectorMatrix K_slab ψ c₁ c₂| ≤ ((m - 1) / (m + 1)) * twoWallSectorMatrix K_slab 0 c₁ c₂`
   entrywise;
2. `|((twoWallSectorMatrix K_slab ψ) ^ n).trace| ≤ ((m - 1) / (m + 1)) ^ n *
   ((twoWallSectorMatrix K_slab 0) ^ n).trace`. -/
theorem twoWall_slab_sector_pow_bound {A W : Type*} [AddCommGroup A] [Fintype A]
    [Fintype W] [DecidableEq W]
    (h2tor : ∀ a : A, a + a = 0)
    (K_slab : A → Matrix W W ℝ) {m : ℝ} (hm : 1 ≤ m)
    (hratio : ∀ c₁ c₂ : W, ∃ b : ℝ, 0 ≤ b ∧
      ∀ a : A, b ≤ K_slab a c₁ c₂ ∧ K_slab a c₁ c₂ ≤ m * b)
    {ψ : AddChar A ℂ} (hψ : ψ ≠ 0) :
    let Mψ := twoWallSectorMatrix K_slab ψ
    let M0 := twoWallSectorMatrix K_slab 0
    (∀ c₁ c₂ : W, 0 ≤ M0 c₁ c₂ ∧ |Mψ c₁ c₂| ≤ ((m - 1) / (m + 1)) * M0 c₁ c₂) ∧
    (∀ n : ℕ, 1 ≤ n → |(Mψ ^ n).trace| ≤ ((m - 1) / (m + 1)) ^ n * (M0 ^ n).trace) := by
  classical
  intro Mψ M0
  obtain ⟨hpm, hbal⟩ := twoTorsion_addChar_vals_and_balance h2tor hψ
  set S_pos := Finset.univ.filter fun a : A ↦ (ψ a).re = 1
  set S_neg := Finset.univ.filter fun a : A ↦ (ψ a).re = -1
  have hdisj : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_filter]; intro a _ h1 h2; linarith
  have hunion : S_pos ∪ S_neg = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_pos, S_neg]
    exact ⟨fun _ ↦ trivial, fun _ ↦ hpm a⟩
  have hcardA_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pos : 0 < m + 1 := by linarith
  have hρ_nn : 0 ≤ (m - 1) / (m + 1) := div_nonneg (by linarith) hm_pos.le
  have hentry : ∀ c₁ c₂ : W, 0 ≤ M0 c₁ c₂ ∧ |Mψ c₁ c₂| ≤ ((m - 1) / (m + 1)) * M0 c₁ c₂ := by
    intro c₁ c₂
    obtain ⟨b, hb0, hb_pinch⟩ := hratio c₁ c₂
    set P : ℝ := ∑ a ∈ S_pos, K_slab a c₁ c₂
    set Q : ℝ := ∑ a ∈ S_neg, K_slab a c₁ c₂
    have hP_lo : (S_pos.card : ℝ) * b ≤ P := by
      have h := Finset.sum_le_sum fun a (_ : a ∈ S_pos) ↦ (hb_pinch a).1
      rwa [Finset.sum_const, nsmul_eq_mul] at h
    have hP_hi : P ≤ (S_pos.card : ℝ) * (m * b) := by
      have h := Finset.sum_le_sum fun a (_ : a ∈ S_pos) ↦ (hb_pinch a).2
      rwa [Finset.sum_const, nsmul_eq_mul] at h
    have hQ_lo : (S_neg.card : ℝ) * b ≤ Q := by
      have h := Finset.sum_le_sum fun a (_ : a ∈ S_neg) ↦ (hb_pinch a).1
      rwa [Finset.sum_const, nsmul_eq_mul] at h
    have hQ_hi : Q ≤ (S_neg.card : ℝ) * (m * b) := by
      have h := Finset.sum_le_sum fun a (_ : a ∈ S_neg) ↦ (hb_pinch a).2
      rwa [Finset.sum_const, nsmul_eq_mul] at h
    have hcard_r : (S_pos.card : ℝ) = (S_neg.card : ℝ) := by exact_mod_cast hbal
    have hP_le_mQ : P ≤ m * Q := by
      calc P ≤ (S_pos.card : ℝ) * (m * b) := hP_hi
        _ = m * ((S_neg.card : ℝ) * b) := by rw [hcard_r]; ring
        _ ≤ m * Q := mul_le_mul_of_nonneg_left hQ_lo (by linarith)
    have hQ_le_mP : Q ≤ m * P := by
      calc Q ≤ (S_neg.card : ℝ) * (m * b) := hQ_hi
        _ = m * ((S_pos.card : ℝ) * b) := by rw [hcard_r]; ring
        _ ≤ m * P := mul_le_mul_of_nonneg_left hP_lo (by linarith)
    have hM0_eq : M0 c₁ c₂ = (Fintype.card A : ℝ)⁻¹ * (P + Q) := by
      dsimp only [M0, twoWallSectorMatrix]
      simp only [AddChar.zero_apply, Complex.one_re, one_mul]
      rw [← hunion, Finset.sum_union hdisj]
    have hMψ_eq : Mψ c₁ c₂ = (Fintype.card A : ℝ)⁻¹ * (P - Q) := by
      dsimp only [Mψ, twoWallSectorMatrix]
      rw [← hunion, Finset.sum_union hdisj]
      have hp : (∑ a ∈ S_pos, (ψ a).re * K_slab a c₁ c₂) = P :=
        Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2, one_mul]
      have hn : (∑ a ∈ S_neg, (ψ a).re * K_slab a c₁ c₂) = -Q := by
        have h1 : (∑ a ∈ S_neg, (ψ a).re * K_slab a c₁ c₂) =
            ∑ a ∈ S_neg, -(K_slab a c₁ c₂) :=
          Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2, neg_one_mul]
        rw [h1, Finset.sum_neg_distrib]
      rw [hp, hn, sub_eq_add_neg]
    have hPQ_nn : 0 ≤ P + Q := by
      linarith [hP_lo, hQ_lo, mul_nonneg (Nat.cast_nonneg S_pos.card) hb0,
        mul_nonneg (Nat.cast_nonneg S_neg.card) hb0]
    refine ⟨by rw [hM0_eq]; exact mul_nonneg (inv_nonneg.mpr hcardA_pos.le) hPQ_nn, ?_⟩
    rw [hMψ_eq, hM0_eq, abs_mul, abs_of_pos (inv_pos.mpr hcardA_pos)]
    have habs_pq : |P - Q| ≤ ((m - 1) / (m + 1)) * (P + Q) := by
      have h1 : -(m - 1) * (P + Q) ≤ (m + 1) * (P - Q) := by linarith
      have h2 : (m + 1) * (P - Q) ≤ (m - 1) * (P + Q) := by linarith
      have h3 : |P - Q| * (m + 1) ≤ (m - 1) * (P + Q) := by
        rcases le_total Q P with hQP | hPQ
        · rw [abs_of_nonneg (sub_nonneg.mpr hQP)]; linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr hPQ)]; linarith
      rw [← le_div_iff₀ hm_pos] at h3
      calc |P - Q| ≤ (m - 1) * (P + Q) / (m + 1) := h3
        _ = ((m - 1) / (m + 1)) * (P + Q) := by ring
    calc (Fintype.card A : ℝ)⁻¹ * |P - Q|
        ≤ (Fintype.card A : ℝ)⁻¹ * (((m - 1) / (m + 1)) * (P + Q)) :=
          mul_le_mul_of_nonneg_left habs_pq (inv_nonneg.mpr hcardA_pos.le)
      _ = ((m - 1) / (m + 1)) * ((Fintype.card A : ℝ)⁻¹ * (P + Q)) := by ring
  -- Induction on n >= 1 for matrix power entries
  have hpow : ∀ n : ℕ, 1 ≤ n → ∀ c₁ c₂ : W,
      0 ≤ (M0 ^ n) c₁ c₂ ∧ |(Mψ ^ n) c₁ c₂| ≤ ((m - 1) / (m + 1)) ^ n * (M0 ^ n) c₁ c₂ := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    clear hn
    induction k with
    | zero =>
      intro c₁ c₂
      simp only [zero_add, pow_one]
      exact hentry c₁ c₂
    | succ k ih =>
      intro c₁ c₂
      rw [pow_succ M0 (k + 1), pow_succ Mψ (k + 1), Matrix.mul_apply, Matrix.mul_apply]
      have h0_nn : 0 ≤ ∑ x : W, (M0 ^ (k + 1)) c₁ x * M0 x c₂ :=
        Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih c₁ x).1 (hentry x c₂).1
      have h_abs : |∑ x : W, (Mψ ^ (k + 1)) c₁ x * Mψ x c₂| ≤
          ((m - 1) / (m + 1)) ^ (k + 1 + 1) * ∑ x : W, (M0 ^ (k + 1)) c₁ x * M0 x c₂ := by
        calc |∑ x : W, (Mψ ^ (k + 1)) c₁ x * Mψ x c₂|
            ≤ ∑ x : W, |(Mψ ^ (k + 1)) c₁ x * Mψ x c₂| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ x : W, |(Mψ ^ (k + 1)) c₁ x| * |Mψ x c₂| :=
              Finset.sum_congr rfl fun x _ ↦ abs_mul _ _
          _ ≤ ∑ x : W, (((m - 1) / (m + 1)) ^ (k + 1) * (M0 ^ (k + 1)) c₁ x) *
                (((m - 1) / (m + 1)) * M0 x c₂) := by
              refine Finset.sum_le_sum fun x _ ↦ mul_le_mul (ih c₁ x).2 (hentry x c₂).2
                (abs_nonneg _) (mul_nonneg (pow_nonneg hρ_nn _) (ih c₁ x).1)
          _ = ((m - 1) / (m + 1)) ^ (k + 1 + 1) * ∑ x : W, (M0 ^ (k + 1)) c₁ x * M0 x c₂ := by
              rw [pow_succ, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ by ring
      exact ⟨h0_nn, h_abs⟩
  refine ⟨hentry, fun n hn ↦ ?_⟩
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply]
  calc |∑ c : W, (Mψ ^ n) c c|
      ≤ ∑ c : W, |(Mψ ^ n) c c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : W, ((m - 1) / (m + 1)) ^ n * (M0 ^ n) c c :=
        Finset.sum_le_sum fun c _ ↦ (hpow n hn c c).2
    _ = ((m - 1) / (m + 1)) ^ n * ∑ c : W, (M0 ^ n) c c := (Finset.mul_sum _ _ _).symm

/-- Concrete lattice two-wall slab factorization predicate on `Zt`: cutting a 4D box `N` into
`n ≥ 1` slabs represents `Zt G s β N (τ a)` as `(K_slab a ^ n).trace` with two-wall
kernel ratio `≤ m`. -/
def HasTwoWallSlabFactorization
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (τ : A → Fin 4 → G) (n : ℕ) (m : ℝ) : Prop :=
  1 ≤ n ∧ 1 ≤ m ∧
  ∃ (D_wall : ℕ) (K_slab : A → Matrix (Fin D_wall) (Fin D_wall) ℝ),
    (∀ c₁ c₂ : Fin D_wall, ∃ b : ℝ, 0 ≤ b ∧
      ∀ a : A, b ≤ K_slab a c₁ c₂ ∧ K_slab a c₁ c₂ ≤ m * b) ∧
    (∀ ψ : AddChar A ℂ,
      (Fintype.card A : ℝ)⁻¹ *
        (∑ a : A, (ψ a).re * Zt G s β N (τ a)) =
        ((twoWallSectorMatrix K_slab ψ) ^ n).trace)

/-- **`PVS3b` (`twoWall_lattice_fluxSum_pow_bound`).** Under `HasTwoWallSlabFactorization` on any
4D box `N` and `2`-torsion twist group `A`,
`fluxSum G s β N τ ≤ ((Fintype.card A : ℝ) - 1) * ((m - 1) / (m + 1)) ^ n` with zero Ginibre
wall-ordering assumption. -/
theorem twoWall_lattice_fluxSum_pow_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    (h2tor : ∀ a : A, a + a = 0)
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (τ : A → Fin 4 → G) {n : ℕ} {m : ℝ}
    (hfac : HasTwoWallSlabFactorization G s β N τ n m) :
    fluxSum G s β N τ ≤ ((Fintype.card A : ℝ) - 1) * ((m - 1) / (m + 1)) ^ n := by
  classical
  obtain ⟨hn, hm, D_wall, K_slab, hratio, hsec_eq⟩ := hfac
  have hsec_tr : ∀ ψ : AddChar A ℂ,
      sector G s β N τ ψ = ((twoWallSectorMatrix K_slab ψ) ^ n).trace := hsec_eq
  have hs0_pos : 0 < sector G s β N τ 0 := sector_zero_pos G hs β N τ
  have htr0_pos : 0 < ((twoWallSectorMatrix K_slab 0) ^ n).trace := hsec_tr 0 ▸ hs0_pos
  unfold fluxSum
  have hterm : ∀ ψ ∈ Finset.univ.erase (0 : AddChar A ℂ),
      sector G s β N τ ψ / sector G s β N τ 0 ≤ ((m - 1) / (m + 1)) ^ n := by
    intro ψ hψ_mem
    have hψ : ψ ≠ 0 := Finset.ne_of_mem_erase hψ_mem
    have hw2 := (twoWall_slab_sector_pow_bound h2tor K_slab hm hratio hψ).2 n hn
    rw [hsec_tr ψ, hsec_tr 0, div_le_iff₀ htr0_pos]
    exact (le_abs_self _).trans hw2
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hcard_ge1 : 1 ≤ Fintype.card (AddChar A ℂ) := Fintype.card_pos
  rw [Nat.cast_sub hcard_ge1, Nat.cast_one, AddChar.card_eq] at hsum
  exact hsum

end TwoWallSlabLemmaW2

/-! ## Section 4 (`PVS4`): Weld into `NeutralColdFluxSeqHyp`, `NeutralColdFluxPointHyp` & `(UNB)` -/

section TwoWallUnboundedColdWeld

/-- **`PVS4a` (`tendsto_fluxSum_zero_of_twoWall_slabs`).** Along any sequence of 4D half-boxes
`boxHalf4D (L_seq k)` admitting `n_seq k → ∞` two-wall slabs with uniform ratio `m ≥ 1`,
`fluxSum ... (boxHalf4D (L_seq k)) → 0`. -/
theorem tendsto_fluxSum_zero_of_twoWall_slabs
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    (h2tor : ∀ a : A, a + a = 0)
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (T : SignTwists G R A)
    (L_seq n_seq : ℕ → ℕ) (hL_nz : ∀ k, NeZero (L_seq k))
    (hn_tend : Tendsto n_seq atTop atTop)
    {m : ℝ} (hm : 1 ≤ m)
    (hfac : ∀ k : ℕ,
      letI := hL_nz k
      HasTwoWallSlabFactorization G (charPlaq G R) β (boxHalf4D (L_seq k)) T.τ (n_seq k) m) :
    Tendsto (fun k : ℕ ↦
      letI := hL_nz k
      fluxSum G (charPlaq G R) β (boxHalf4D (L_seq k)) T.τ) atTop (𝓝 0) := by
  have hρ0 : 0 ≤ (m - 1) / (m + 1) := div_nonneg (by linarith) (by linarith)
  have hρ1 : (m - 1) / (m + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hpow0 : Tendsto (fun k : ℕ ↦ ((m - 1) / (m + 1)) ^ (n_seq k)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp hn_tend
  have hupper : Tendsto (fun k : ℕ ↦
      ((Fintype.card A : ℝ) - 1) * ((m - 1) / (m + 1)) ^ (n_seq k)) atTop (𝓝 0) := by
    simpa using hpow0.const_mul ((Fintype.card A : ℝ) - 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun k ↦ ?_)
    (fun k ↦ ?_)
  · let _ := hL_nz k
    have : NeZero (2 * L_seq k) := ⟨mul_ne_zero two_ne_zero (NeZero.ne (L_seq k))⟩
    have : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L_seq k) a) :=
      fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne (L_seq k))⟩
    have heq : fluxSum G (charPlaq G R) β (boxHalf4D (L_seq k)) T.τ =
        fluxSum G (charPlaq G R) β (cons4 (L_seq k) (fun _ ↦ 2 * L_seq k)) T.τ := by
      unfold fluxSum
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [Aperanton.CentreFluxSectorTrace4D.sector_congr_sides G
            (Aperanton.CentreFluxSectorTrace4D.boxHalf4D_eq_cons4 (L_seq k))
            (charPlaq G R) β T.τ ψ,
          Aperanton.CentreFluxSectorTrace4D.sector_congr_sides G
            (Aperanton.CentreFluxSectorTrace4D.boxHalf4D_eq_cons4 (L_seq k))
            (charPlaq G R) β T.τ 0]
    rw [heq]
    exact Aperanton.CentreFluxSlab4D.fluxSum_nonneg_of_sign G R hβ (L_seq k)
      (fun _ ↦ 2 * L_seq k) T.hτc T.hρ T.hη T.hmul
  · let _ := hL_nz k
    exact twoWall_lattice_fluxSum_pow_bound G h2tor (continuous_charPlaq G R) β
      (boxHalf4D (L_seq k)) T.τ (hfac k)

/-- **`PVS4b` (`su2_twoWall_twelveSlabs_unboundedCold_of_neutralCold160`).** Concrete `SU(2)`
discharge of `NeutralColdFluxPointHyp` and `UnboundedCold (swapDefect4D SU2Group ...)`: if above
every `B` there exist `β ≥ B` (`0 ≤ β`), a side `L > 0` with `SectorCold ... 0 (1 / 160)`, and a
`12`-slab two-wall factorization of ratio `m ≤ 3` (`7 * (1 / 2) ^ 12 = 7 / 4096 ≤ 1 / 325`), then
`NeutralColdFluxPointHyp` and `(UNB)` hold for `SU2Group`. -/
theorem su2_twoWall_twelveSlabs_unboundedCold_of_neutralCold160
    (h12 : ∀ B : ℝ, ∃ (β : ℝ) (L : ℕ) (hL : NeZero L) (n : ℕ),
      B ≤ β ∧ 0 ≤ β ∧ 12 ≤ n ∧
      (letI := hL
       SectorCold (secH SU2Group su2FundRep β L su2Twist)
         (secF SU2Group su2FundRep β L su2Twist) 0 (1 / 160)) ∧
      (letI := hL
       HasTwoWallSlabFactorization SU2Group (charPlaq SU2Group su2FundRep) β
         (boxHalf4D L) su2Twist n 3)) :
    NeutralColdFluxPointHyp SU2Group su2FundRep su2SignTwists ∧
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) := by
  have h2tor : ∀ a : SU2Twists, a + a = 0 := by
    intro a; ext i; rcases zmod2_cases (a i) with h | h <;> simp +decide [h]
  have hpt : NeutralColdFluxPointHyp SU2Group su2FundRep su2SignTwists := by
    intro B
    obtain ⟨β, L, hL, n, hBβ, hβ0, hn12, hcold0, hfac⟩ := h12 B
    let _ := hL
    refine ⟨β, L, hL, hBβ, hβ0, hcold0, ?_⟩
    have hw2 := twoWall_lattice_fluxSum_pow_bound SU2Group h2tor
      (continuous_charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2Twist hfac
    rw [card_su2Twists] at hw2
    have hpow : ((3 - 1 : ℝ) / (3 + 1)) ^ n ≤ (1 / 2 : ℝ) ^ 12 := by
      have heq : ((3 - 1 : ℝ) / (3 + 1)) = 1 / 2 := by norm_num
      rw [heq]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn12
    have hnum : (((8 : ℕ) : ℝ) - 1) * (1 / 2 : ℝ) ^ 12 ≤ 1 / 325 := by norm_num
    exact le_trans hw2 (le_trans (mul_le_mul_of_nonneg_left hpow (by norm_num)) hnum)
  exact ⟨hpt, unboundedCold_of_neutralColdFluxPointHyp SU2Group su2FundRep su2SignTwists hpt⟩

end TwoWallUnboundedColdWeld

end

end Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D
