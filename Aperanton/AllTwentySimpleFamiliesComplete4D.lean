/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDatumLabelGuard4D
import Aperanton.PeterWeylFiniteCenterCore
import Aperanton.ClassicalSpAndSpinGroups4D
import Aperanton.ExceptionalCompactLieGroups4D

/-!
# Complete 20-Family Compact Simple Lie Realization, `SimplyConnectedSpace` `SU(N)` & Spheres,
# and Topological Quotient Non-Simple-Connectivity (`AT_SC1`–`AT_SC3`, `AT1`–`AT4`)

Preregistration:
`DOCS/III-CLAY-LAYER0-PETER-WEYL-EXCEPTIONAL-AND-UNIVERSAL-COVER-4D-PREREGISTRATION.md` (§2.4 &
§9, staked at `4847d89568` before this file existed).

## What this file proves

1. **`AT_SC1` (`simplyConnectedSpace_sphere`, `instSimplyConnectedSpaceSU2Group`,
   `instSimplyConnectedSpaceSp1`):**
   Every unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` (`S^{d-1}`) with `3 ≤ d` is a
   Mathlib `SimplyConnectedSpace` via clamped piecewise-linear chordal approximation, finite
   two-plane avoidance, and stereographic contraction onto `(ℝ ∙ v)ᗮ`. Deduces
   `SimplyConnectedSpace SU2Group` (`SU(2)`) and `SimplyConnectedSpace (SpGroup 1)` (`Sp(1)`).
2. **`AT_SC2` (`instSimplyConnectedSpaceSUNGroup`,
   `sunQuot_simplyConnected_universalCover_and_ymExpect4D`):**
   Constructs an explicit singularity-free algebraic unitary section
   `suSection : PuncturedSphereC (m + 1) → SUNGroup (m + 1)` (complex reflection times a two-entry
   unit-determinant diagonal matrix, determinant `1` by Weinstein–Aronszajn) trivializing
   `{U ∈ SUNGroup (m + 1) : U e₀ ≠ -e₀} ≃ₜ PuncturedSphereC (m + 1) × SUNGroup m`, proves
   `SimplyConnectedSpace (SUNGroup N)` by induction for **every** `N : ℕ` (including `SU(2)` and
   QCD `SU(3)`), and deduces unconditional topological universal covering
   (`SimplyConnectedSpace (SUNGroup (r + 1))`, loop null-homotopy,
   `¬ SimplyConnectedSpace (SUNQuotientGroup r m)`, `Nat.card (sunQuotCover r m).ker = m`, and 4D
   `wilsonAction4D`/`linkHaar4D`/`wilsonPartition4D`/`ymExpect4D` pullback) for
   `sunQuotCover r m : SUNGroup (r + 1) →* SUNQuotientGroup r m` (`1 ≤ r`, `2 ≤ m`, `m ∣ r + 1`).
3. **`AT_SC3` (`not_simplyConnectedSpace_of_nontrivial_centralCover`,
   `so3_not_simplyConnectedSpace_and_guard_refusal`,
   `exceptional_adjoint_not_simplyConnectedSpace`, `all20_quotient_not_simplyConnectedSpace`):**
   Proves by discrete-kernel path-homotopy monodromy (`PathHomotopyUniversalCover4D`) that any T2
   topological group `G` covered by a compact connected simple group `(G_cov, L_cov)` with a
   non-identity central kernel element satisfies `¬ SimplyConnectedSpace G`. Instantiates this to
   prove `¬ SimplyConnectedSpace (SONGroup 3)` alongside `so3Relabelled.quotientDatum.pi1Order = 1`
   (completing the topological companion noted in `QuotientDatumLabelGuard4D`),
   `¬ SimplyConnectedSpace E6AdCompactGroup`, `¬ SimplyConnectedSpace E7AdCompactGroup`, and
   `¬ SimplyConnectedSpace G_F` across all `10` constructors `F : CompactSimpleGaugeFamily` with
   `2 ≤ F.pi1Order`.
4. **`AT1`–`AT4` (`every_compactSimpleGaugeFamily_realized`,
   `all20_ymExpect4D_faithful_closedLoop_gauge_inv`,
   `so2_not_compactConnectedSimpleLieGroup`, `su2Prod_not_compactConnectedSimpleLieGroup`,
   `simplyConnected_cartanCover_ker_card_and_ymExpect4D`):**
   Unifies all `20` constructors (`13` classical + `7` exceptional) of `CompactSimpleGaugeFamily`
   with concrete `(G_F, L_F)`, `FaithfulGaugeCarrier G_F F.faithfulRepDim`, concrete central cover
   `π_alg : G_alg →* G_F` of kernel cardinality `F.pi1Order`, `[SimplyConnectedSpace]` universal
   cover `π : G_sc →* G_F`, 4D even-box `wilsonProb4D` single-plaquette bounds, 4D `ymExpect4D`
   closed-loop gauge invariance and cover pullbacks, and two-sided `SO(2)` and `SU(2) × SU(2)`
   exclusions.

## Attribution & Candor (Laws 29 & 51)
Simple-connectivity of spheres (`d ≥ 3`) and `SU(N)`, Weinstein–Aronszajn rank-one determinants,
covering-space monodromy, Peter–Weyl separation, and Weyl's finiteness theorem are classical
(`W = 0`).

## What this file does not prove

* For the `9` concrete matrix groups with `F.pi1Order = 1` outside `.suSC` and `.sp 1`
  (`SpinOddGroup r`, `SpGroup r` for `r ≥ 2`, `Spin4k2Group k`, `Spin4kGroup k`, `G2CompactGroup`,
  `F4CompactGroup`, `E6ScCompactGroup`, `E7ScCompactGroup`, `E8CompactGroup`),
  `SimplyConnectedSpace` on the concrete matrix group itself is not proved here (only on
  `UnivCover L_F`, `SUNGroup N` for all `N`, `SU2Group`, and `SpGroup 1`). In
  `every_compactSimpleGaugeFamily_realized`, `L_alg.quotientDatum.pi1Order = 1` is a datum label
  (`QuotientDatumLabelGuard4D`), whereas `[SimplyConnectedSpace G_sc]` holds on
  `G_sc = UnivCover L_F`.
* For `π : UnivCover L_F →* G_F` on general `F`, `(π.ker : Set G_sc).Finite` is proved here, not
  `Nat.card π.ker = F.pi1Order` (`Nat.card π_alg.ker = F.pi1Order` holds on the concrete central
  cover `π_alg`, and `Nat.card (sunQuotCover r m).ker = m` holds on the `SimplyConnectedSpace`
  cover `SUNGroup (r + 1)` in `AT_SC2`).
* No abstract Killing–Cartan classification theorem is proved here:
  `every_compactSimpleGaugeFamily_realized` constructs concrete groups for the `20` constructors
  of `CompactSimpleGaugeFamily`, not the converse uniqueness theorem up to Lie isomorphism.
* The 4D `wilsonProb4D` bounds in `every_compactSimpleGaugeFamily_realized` and
  `all20_ymExpect4D_faithful_closedLoop_gauge_inv` bound the probability of a single-plaquette
  action deficit on boxes of four even side lengths at `1 ≤ β`; they are not cold-box bounds and
  bound no correlation length.
* **`(UNB)` is not proved.** `hoffB`, `hv_floor` on the continuum schedule, `hrot`, `hUrsell4_lb`,
  `GroundedYangMills4D`, and `ClayCompleteYangMills4D` are not proved here. **The four-dimensional
  continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.AllTwentySimpleFamiliesComplete4D

open Filter Set Topology MeasureTheory Finset
open scoped Matrix unitInterval RealInnerProductSpace
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClayYangMillsDefs Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CompactSimpleGaugeData4D

export Aperanton.SimpleLieSharpRateAndE8Group4D (so2_not_compactConnectedSimpleLieGroup)
export Aperanton.PeterWeylFiniteCenterCore (exists_faithfulGaugeCarrier_of_simple)

noncomputable section

/-!
## Section 1 (`AT_SC1`): `SimplyConnectedSpace` for Products, Punctured Spheres, and `S^{d-1}`
(`3 ≤ d`)
-/

private lemma simplyConnectedSpace_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] :
    SimplyConnectedSpace (X × Y) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun p γ ↦ ?_⟩
  obtain ⟨H₁⟩ :=
    (simply_connected_iff_loops_nullhomotopic.mp (inferInstance : SimplyConnectedSpace X)).2
      p.1 (γ.map continuous_fst)
  obtain ⟨H₂⟩ :=
    (simply_connected_iff_loops_nullhomotopic.mp (inferInstance : SimplyConnectedSpace Y)).2
      p.2 (γ.map continuous_snd)
  refine ⟨{
    toFun := fun q ↦ (H₁ q, H₂ q)
    continuous_toFun := H₁.continuous.prodMk H₂.continuous
    map_zero_left := fun t ↦ Prod.ext (H₁.apply_zero t) (H₂.apply_zero t)
    map_one_left := fun t ↦ Prod.ext (H₁.apply_one t) (H₂.apply_one t)
    prop' := fun s t ht ↦ by
      rcases ht with rfl | ht1
      · exact Prod.ext ((H₁.source s).trans (congrArg Prod.fst γ.source.symm))
          ((H₂.source s).trans (congrArg Prod.snd γ.source.symm))
      · rw [Set.mem_singleton_iff] at ht1; subst ht1
        exact Prod.ext ((H₁.target s).trans (congrArg Prod.fst γ.target.symm))
          ((H₂.target s).trans (congrArg Prod.snd γ.target.symm)) }⟩

private lemma contractibleSpace_normedSpace (V : Type*) [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] : ContractibleSpace V := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨0, ⟨{
    toFun := fun q : I × V ↦ (1 - (q.1 : ℝ)) • q.2
    continuous_toFun :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_snd
    map_zero_left := fun x ↦ by simp
    map_one_left := fun x ↦ by simp }⟩⟩

private lemma simplyConnectedSpace_punctured_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) :
    SimplyConnectedSpace
      (({(⟨v, by simp [hv]⟩ : Metric.sphere (0 : E) 1)}ᶜ : Set (Metric.sphere (0 : E) 1))) := by
  have _ : ContractibleSpace (ℝ ∙ v)ᗮ := contractibleSpace_normedSpace (ℝ ∙ v)ᗮ
  let e₁ := (stereographic hv).toHomeomorphSourceTarget
  let e₂ : (Set.univ : Set (ℝ ∙ v)ᗮ) ≃ₜ (ℝ ∙ v)ᗮ := Homeomorph.Set.univ (ℝ ∙ v)ᗮ
  exact (e₁.trans e₂).toHomotopyEquiv.simplyConnectedSpace

private lemma exists_vec_inner_ne_zero_finset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E]
    (K : ℕ) (s : Finset (Fin K)) (n : Fin K → E) (hn : ∀ k ∈ s, n k ≠ 0) :
    ∃ y : E, y ≠ 0 ∧ ∀ k ∈ s, ⟪n k, y⟫ ≠ 0 := by
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨y, hy⟩ := exists_ne (0 : E)
      exact ⟨y, hy, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert k₀ s _ ih =>
      obtain ⟨y₀, hy₀_ne, hy₀⟩ := ih fun k hk ↦ hn k (Finset.mem_insert_of_mem hk)
      have hn₀_ne : n k₀ ≠ 0 := hn k₀ (Finset.mem_insert_self k₀ s)
      by_cases h0 : ⟪n k₀, y₀⟫ ≠ 0
      · refine ⟨y₀, hy₀_ne, fun k hk ↦ ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact h0
        · exact hy₀ k hks
      · push Not at h0
        have hself : 0 < ⟪n k₀, n k₀⟫ := real_inner_self_pos.mpr hn₀_ne
        by_cases hs : s.Nonempty
        · set m : ℝ := s.inf' hs (fun k ↦ |⟪n k, y₀⟫|)
          have hm_pos : 0 < m := (Finset.lt_inf'_iff hs).mpr fun k hk ↦ abs_pos.mpr (hy₀ k hk)
          set M : ℝ := s.sup' hs (fun k ↦ |⟪n k, n k₀⟫|) + 1
          have hM_pos : 0 < M :=
            add_pos_of_nonneg_of_pos
              ((abs_nonneg (⟪n hs.choose, n k₀⟫)).trans
                (Finset.le_sup' (fun k ↦ |⟪n k, n k₀⟫|) hs.choose_spec))
              zero_lt_one
          set t : ℝ := m / (2 * M)
          have ht_pos : 0 < t := div_pos hm_pos (by positivity)
          refine ⟨y₀ + t • n k₀, ?_, fun k hk ↦ ?_⟩
          · intro hzero
            have hi : ⟪n k₀, y₀ + t • n k₀⟫ = 0 := by rw [hzero, inner_zero_right]
            rw [inner_add_right, inner_smul_right, h0, zero_add] at hi
            nlinarith
          · rcases Finset.mem_insert.mp hk with rfl | hks
            · rw [inner_add_right, inner_smul_right, h0, zero_add]
              exact (mul_pos ht_pos hself).ne'
            · have hm_le : m ≤ |⟪n k, y₀⟫| := Finset.inf'_le (fun j ↦ |⟪n j, y₀⟫|) hks
              have hM_lt : |⟪n k, n k₀⟫| < M :=
                lt_add_of_le_of_pos (Finset.le_sup' (fun j ↦ |⟪n j, n k₀⟫|) hks) zero_lt_one
              have hprod : |t * ⟪n k, n k₀⟫| < m := by
                rw [abs_mul, abs_of_pos ht_pos]
                have h1 : t * |⟪n k, n k₀⟫| ≤ t * M :=
                  mul_le_mul_of_nonneg_left hM_lt.le ht_pos.le
                have h2 : t * M = m / 2 := by dsimp [t]; field_simp [hM_pos.ne']
                linarith
              intro hzero
              rw [inner_add_right, inner_smul_right] at hzero
              have heq : ⟪n k, y₀⟫ = -(t * ⟪n k, n k₀⟫) := eq_neg_of_add_eq_zero_left hzero
              have habs : |⟪n k, y₀⟫| = |t * ⟪n k, n k₀⟫| := by rw [heq, abs_neg]
              linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          refine ⟨n k₀, hn₀_ne, fun k hk ↦ ?_⟩
          rw [Finset.mem_singleton.mp hk]
          exact hself.ne'

private lemma exists_unit_avoiding_twoPlanes {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E)
    (N : ℕ) (a b : Fin N → E) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ (k : Fin N) (c₁ c₂ : ℝ), c₁ • a k + c₂ • b k ≠ v := by
  let planeMap (k : Fin N) : (ℝ × ℝ) →ₗ[ℝ] E :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight (a k) + (LinearMap.snd ℝ ℝ ℝ).smulRight (b k)
  have hex_n : ∀ k : Fin N, ∃ u : E, u ∈ (LinearMap.range (planeMap k))ᗮ ∧ u ≠ 0 := by
    intro k
    set W := LinearMap.range (planeMap k)
    have hW_le : Module.finrank ℝ W ≤ 2 := by
      have hle := LinearMap.finrank_range_le (planeMap k)
      rw [Module.finrank_prod, Module.finrank_self] at hle
      exact hle
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    have horth_pos : 0 < Module.finrank ℝ Wᗮ := by omega
    obtain ⟨u, hu⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := Wᗮ)).mp horth_pos
    exact ⟨u.1, u.2, fun h0 ↦ hu (Subtype.ext h0)⟩
  choose n hn_orth hn_ne using hex_n
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨y, hy_ne, hy_in⟩ :=
    exists_vec_inner_ne_zero_finset N Finset.univ n (fun k _ ↦ hn_ne k)
  set v : E := ‖y‖⁻¹ • y
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]
  refine ⟨v, hv_norm, fun k c₁ c₂ hcomb ↦ ?_⟩
  have hvW : v ∈ LinearMap.range (planeMap k) := ⟨(c₁, c₂), hcomb⟩
  have h0 : ⟪v, n k⟫ = 0 := (Submodule.mem_orthogonal _ _).mp (hn_orth k) v hvW
  rw [real_inner_comm] at h0
  dsimp [v] at h0
  rw [inner_smul_right] at h0
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hy_ne)) (hy_in k (Finset.mem_univ k)) h0

private def segClamp (N : ℕ) (k : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 ((N : ℝ) * t - k))

private lemma continuous_segClamp (N k : ℕ) : Continuous (segClamp N k) :=
  continuous_const.max (continuous_const.min ((continuous_const.mul continuous_id).sub
    continuous_const))

private def polyChord {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : ℕ) (pts : ℕ → E) (t : ℝ) : E :=
  pts 0 + ∑ k ∈ Finset.range N, segClamp N k t • (pts (k + 1) - pts k)

private lemma continuous_polyChord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (pts : ℕ → E) : Continuous (polyChord N pts) :=
  continuous_const.add (continuous_finsetSum _ fun k _ ↦
    (continuous_segClamp N k).smul continuous_const)

private lemma polyChord_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : ℕ) (pts : ℕ → E) : polyChord N pts 0 = pts 0 := by
  unfold polyChord segClamp
  have hz : ∀ k ∈ Finset.range N, max (0 : ℝ) (min 1 ((N : ℝ) * 0 - k)) = 0 := fun k _ ↦ by
    have hle : min (1 : ℝ) ((N : ℝ) * 0 - k) ≤ 0 :=
      (min_le_right _ _).trans (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact max_eq_left hle
  rw [Finset.sum_eq_zero fun k hk ↦ by rw [hz k hk, zero_smul], add_zero]

private lemma polyChord_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : ℕ) (pts : ℕ → E) : polyChord N pts 1 = pts N := by
  unfold polyChord segClamp
  have ho : ∀ k ∈ Finset.range N, max (0 : ℝ) (min 1 ((N : ℝ) * 1 - k)) = 1 := fun k hk ↦ by
    have hk_lt : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    rw [min_eq_left (by linarith)]
    exact max_eq_right zero_le_one
  have hsum : (∑ k ∈ Finset.range N,
        max (0 : ℝ) (min 1 ((N : ℝ) * 1 - k)) • (pts (k + 1) - pts k)) =
      ∑ k ∈ Finset.range N, (pts (k + 1) - pts k) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [ho k hk, one_smul]
  rw [hsum, Finset.sum_range_sub]
  abel

private lemma polyChord_seg_decomp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (pts : ℕ → E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ (m : Fin N) (τ : ℝ), 0 ≤ τ ∧ τ ≤ 1 ∧
      |(t - (m : ℝ) / N)| ≤ 1 / (N : ℝ) ∧
      |(t - ((m : ℝ) + 1) / N)| ≤ 1 / (N : ℝ) ∧
      polyChord N pts t = (1 - τ) • pts m + τ • pts (m + 1) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set m_nat : ℕ := min (N - 1) ⌊(N : ℝ) * t⌋₊
  have hm_lt : m_nat < N := (min_le_left _ _).trans_lt (by omega)
  let m : Fin N := ⟨m_nat, hm_lt⟩
  set τ : ℝ := segClamp N m_nat t
  have hτ0 : 0 ≤ τ := le_max_left 0 _
  have hτ1 : τ ≤ 1 := max_le zero_le_one (min_le_left 1 _)
  have hNt_nonneg : 0 ≤ (N : ℝ) * t := mul_nonneg hN_pos.le ht0
  have hNt_le_N : (N : ℝ) * t ≤ N := by nlinarith
  have hm_le_Nt : (m_nat : ℝ) ≤ (N : ℝ) * t :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hNt_nonneg)
  have hNt_le_m1 : (N : ℝ) * t ≤ (m_nat : ℝ) + 1 := by
    by_cases hcase : N - 1 ≤ ⌊(N : ℝ) * t⌋₊
    · have hm_eq : m_nat = N - 1 := min_eq_left hcase
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN
      rw [hm_eq, hcast]; exact hNt_le_N
    · push Not at hcase
      rw [show m_nat = ⌊(N : ℝ) * t⌋₊ from min_eq_right hcase.le]
      exact (Nat.lt_floor_add_one ((N : ℝ) * t)).le
  have hd1 : |t - (m_nat : ℝ) / N| ≤ 1 / (N : ℝ) := by
    rw [abs_le]
    exact ⟨by rw [← neg_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ hN_pos]; linarith,
      by rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]; linarith⟩
  have hd2 : |t - ((m_nat : ℝ) + 1) / N| ≤ 1 / (N : ℝ) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [← neg_div, le_sub_iff_add_le]
      have hle : (-1) / (N : ℝ) + ((m_nat : ℝ) + 1) / N = (m_nat : ℝ) / N := by ring
      rw [hle, div_le_iff₀ hN_pos]; linarith
    · rw [sub_le_iff_le_add]
      have hge : 0 ≤ ((m_nat : ℝ) + 1) / N - t := by
        rw [sub_nonneg, le_div_iff₀ hN_pos]; linarith
      linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  have hsplit : polyChord N pts t = (1 - τ) • pts m_nat + τ • pts (m_nat + 1) := by
    unfold polyChord
    rw [← Finset.sum_range_add_sum_Ico _ hm_lt.le]
    have hlow : ∀ k ∈ Finset.range m_nat, segClamp N k t = 1 := fun k hk ↦ by
      have hk1 : (k : ℝ) + 1 ≤ m_nat := by exact_mod_cast Finset.mem_range.mp hk
      unfold segClamp; rw [min_eq_left (by linarith)]; exact max_eq_right zero_le_one
    have hsum_low : (∑ k ∈ Finset.range m_nat, segClamp N k t • (pts (k + 1) - pts k)) =
        pts m_nat - pts 0 := by
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hlow k hk, one_smul], Finset.sum_range_sub]
    have hhigh : ∀ k ∈ Finset.Ico (m_nat + 1) N, segClamp N k t = 0 := fun k hk ↦ by
      have hmk : (m_nat : ℝ) + 1 ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      unfold segClamp
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [hsum_low, (Finset.insert_Ico_succ_left_eq_Ico hm_lt).symm, Finset.sum_insert (by simp),
      Finset.sum_eq_zero fun k hk ↦ by rw [hhigh k hk, zero_smul], add_zero]
    change pts 0 + (pts m_nat - pts 0 + τ • (pts (m_nat + 1) - pts m_nat)) = _
    module
  exact ⟨m, τ, hτ0, hτ1, hd1, hd2, hsplit⟩

private lemma sphere_pathConnected {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hfin : 3 ≤ Module.finrank ℝ E) :
    PathConnectedSpace (Metric.sphere (0 : E) 1) := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
  have hnonempty : Nonempty (Metric.sphere (0 : E) 1) :=
    ⟨⟨‖u₀‖⁻¹ • u₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]⟩⟩
  refine ⟨hnonempty, fun x y ↦ ?_⟩
  obtain ⟨v, hv1, hv_av⟩ :=
    exists_unit_avoiding_twoPlanes hfin 1 (fun _ ↦ x.1) (fun _ ↦ y.1)
  let v_pt : Metric.sphere (0 : E) 1 := ⟨v, by simp [hv1]⟩
  have hx_ne : x ≠ v_pt := fun h ↦ hv_av 0 1 0 (by simp [congrArg Subtype.val h, v_pt])
  have hy_ne : y ≠ v_pt := fun h ↦ hv_av 0 0 1 (by simp [congrArg Subtype.val h, v_pt])
  have _ : SimplyConnectedSpace (({v_pt}ᶜ : Set (Metric.sphere (0 : E) 1))) :=
    simplyConnectedSpace_punctured_sphere hv1
  obtain ⟨p_sub⟩ := PathConnectedSpace.joined
    (⟨x, hx_ne⟩ : ({v_pt}ᶜ : Set (Metric.sphere (0 : E) 1))) ⟨y, hy_ne⟩
  exact ⟨p_sub.map continuous_subtype_val⟩

private lemma sphere_loop_homotopy_nonantipodal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x₀ : Metric.sphere (0 : E) 1} (γ : Path x₀ x₀) :
    ∃ (N : ℕ) (pts : ℕ → E) (γ_PL : Path x₀ x₀) (H : γ.Homotopy γ_PL),
      1 ≤ N ∧
      (∀ q : I × I, (H q).1 ≠ -(γ q.2).1) ∧
      (∀ t : I, ∃ c : ℝ, (γ_PL t).1 = c • polyChord N pts t.1) := by
  have huc := CompactSpace.uniformContinuous_of_continuous
    (continuous_subtype_val.comp γ.continuous)
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (1 / 2) (by norm_num)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN1 : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0; simp at hN_gt; linarith [one_div_pos.mpr hδ_pos]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1N_lt : 1 / (N : ℝ) < δ := (div_lt_iff₀ hN_pos).mpr
    ((div_lt_iff₀ hδ_pos).mp hN_gt |>.trans_eq (mul_comm _ _))
  let clampI (k : ℕ) : I := ⟨min 1 ((k : ℝ) / N),
    ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
  let pts : ℕ → E := fun k ↦ (γ (clampI k)).1
  have hpts_zero : pts 0 = x₀.1 := by
    have hc : clampI 0 = 0 := Subtype.ext (by simp [clampI])
    dsimp only [pts]; rw [hc, γ.source]
  have hpts_N : pts N = x₀.1 := by
    have hc : clampI N = 1 := Subtype.ext (by simp [clampI, div_self hN_pos.ne'])
    dsimp only [pts]; rw [hc, γ.target]
  have hdiff_lt : ∀ t : I, ‖polyChord N pts t.1 - (γ t).1‖ < 1 / 2 := fun t ↦ by
    obtain ⟨m, τ, hτ0, hτ1, hd1, hd2, hdec⟩ := polyChord_seg_decomp hN1 pts t.2.1 t.2.2
    have hm_le : (m : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast m.2.le)
    have hm1_le : ((m : ℝ) + 1) / N ≤ 1 :=
      (div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt m.2)
    have hcm : pts m = (γ ⟨(m : ℝ) / N, ⟨by positivity, hm_le⟩⟩).1 := by
      dsimp [pts, clampI]; congr 2; exact Subtype.ext (min_eq_right hm_le)
    have hcm1 : pts (m + 1) = (γ ⟨((m : ℝ) + 1) / N, ⟨by positivity, hm1_le⟩⟩).1 := by
      dsimp [pts, clampI]; congr 2; exact Subtype.ext (by push_cast; exact min_eq_right hm1_le)
    have hb1 : ‖pts m - (γ t).1‖ < 1 / 2 := by
      rw [hcm, ← dist_eq_norm, dist_comm]; exact hδ (lt_of_le_of_lt hd1 h1N_lt)
    have hb2 : ‖pts (m + 1) - (γ t).1‖ < 1 / 2 := by
      rw [hcm1, ← dist_eq_norm, dist_comm]; exact hδ (lt_of_le_of_lt hd2 h1N_lt)
    have hcomb : polyChord N pts t.1 - (γ t).1 =
        (1 - τ) • (pts m - (γ t).1) + τ • (pts (m + 1) - (γ t).1) := by rw [hdec]; module
    rw [hcomb]
    calc ‖(1 - τ) • (pts m - (γ t).1) + τ • (pts (m + 1) - (γ t).1)‖
        ≤ ‖(1 - τ) • (pts m - (γ t).1)‖ + ‖τ • (pts (m + 1) - (γ t).1)‖ := norm_add_le _ _
      _ = (1 - τ) * ‖pts m - (γ t).1‖ + τ * ‖pts (m + 1) - (γ t).1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hτ0]
      _ < (1 - τ) * (1 / 2) + τ * (1 / 2) := by
          rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
          · linarith
          · have h1 : (1 - τ) * ‖pts m - (γ t).1‖ ≤ (1 - τ) * (1 / 2) :=
              mul_le_mul_of_nonneg_left hb1.le (by linarith)
            have h2 : τ * ‖pts (m + 1) - (γ t).1‖ < τ * (1 / 2) :=
              mul_lt_mul_of_pos_left hb2 hτ_pos
            linarith
      _ = 1 / 2 := by ring
  let blend (s t : I) : E := (1 - (s : ℝ)) • (γ t).1 + (s : ℝ) • polyChord N pts t.1
  have hblend_pos : ∀ s t : I, 1 / 2 < ‖blend s t‖ := fun s t ↦ by
    have hγ1 : ‖(γ t).1‖ = 1 := norm_eq_of_mem_sphere (γ t)
    have hsum_eq : (γ t).1 = blend s t - (s : ℝ) • (polyChord N pts t.1 - (γ t).1) := by
      dsimp [blend]; module
    have htri := norm_sub_le (blend s t) ((s : ℝ) • (polyChord N pts t.1 - (γ t).1))
    rw [← hsum_eq] at htri
    have hsm : ‖(s : ℝ) • (polyChord N pts t.1 - (γ t).1)‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg s.2.1]
      nlinarith [hdiff_lt t, s.2.2, norm_nonneg (polyChord N pts t.1 - (γ t).1)]
    linarith
  have hblend_cont : Continuous (fun q : I × I ↦ blend q.1 q.2) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((continuous_polyChord N pts).comp (continuous_subtype_val.comp continuous_snd)))
  let normBlend (q : I × I) : Metric.sphere (0 : E) 1 :=
    ⟨‖blend q.1 q.2‖⁻¹ • blend q.1 q.2, by
      have hne : ‖blend q.1 q.2‖ ≠ 0 := by linarith [hblend_pos q.1 q.2]
      simp [norm_smul, inv_mul_cancel₀ hne]⟩
  have hnormBlend_cont : Continuous normBlend :=
    (((hblend_cont.norm).inv₀ fun q ↦ by linarith [hblend_pos q.1 q.2]).smul
      hblend_cont).subtype_mk _
  let γ_PL : Path x₀ x₀ :=
    { toFun := fun t ↦ normBlend (1, t)
      continuous_toFun := hnormBlend_cont.comp (continuous_const.prodMk continuous_id)
      source' := by
        apply Subtype.ext; dsimp [normBlend, blend]
        rw [sub_self, zero_smul, zero_add, one_smul, polyChord_zero, hpts_zero,
          norm_eq_of_mem_sphere x₀, inv_one, one_smul]
      target' := by
        apply Subtype.ext; dsimp [normBlend, blend]
        rw [sub_self, zero_smul, zero_add, one_smul, polyChord_one, hpts_N,
          norm_eq_of_mem_sphere x₀, inv_one, one_smul] }
  let H : γ.Homotopy γ_PL :=
    { toFun := normBlend
      continuous_toFun := hnormBlend_cont
      map_zero_left := fun t ↦ by
        apply Subtype.ext; dsimp [normBlend, blend]; simp [norm_eq_of_mem_sphere (γ t)]
      map_one_left := fun _ ↦ rfl
      prop' := fun s t ht ↦ by
        rcases ht with rfl | ht1
        · apply Subtype.ext; dsimp [normBlend, blend]
          have hb0 : (1 - (s : ℝ)) • (γ 0).1 + (s : ℝ) • polyChord N pts 0 = x₀.1 := by
            rw [γ.source, polyChord_zero, hpts_zero]; module
          rw [hb0, norm_eq_of_mem_sphere x₀, inv_one, one_smul, γ.source]
        · rw [Set.mem_singleton_iff] at ht1; subst ht1
          apply Subtype.ext; dsimp [normBlend, blend]
          have hb1 : (1 - (s : ℝ)) • (γ 1).1 + (s : ℝ) • polyChord N pts 1 = x₀.1 := by
            rw [γ.target, polyChord_one, hpts_N]; module
          rw [hb1, norm_eq_of_mem_sphere x₀, inv_one, one_smul, γ.target] }
  refine ⟨N, pts, γ_PL, H, hN1, fun q hanti ↦ ?_, fun t ↦ ⟨‖blend 1 t‖⁻¹, ?_⟩⟩
  · rcases q with ⟨s, t⟩
    let r_b : ℝ := ‖blend s t‖
    have hb_gt : 1 / 2 < r_b := hblend_pos s t
    have hnb_ne : r_b ≠ 0 := by linarith
    have hanti_val : r_b⁻¹ • blend s t = -(γ t).1 := hanti
    have hmul : blend s t = -(r_b • (γ t).1) := by
      calc blend s t = r_b • (r_b⁻¹ • blend s t) := by
            rw [smul_smul, mul_inv_cancel₀ hnb_ne, one_smul]
        _ = r_b • (-(γ t).1) := by rw [hanti_val]
        _ = -(r_b • (γ t).1) := smul_neg _ _
    have h1 : blend s t = (γ t).1 + (s : ℝ) • (polyChord N pts t.1 - (γ t).1) := by
      dsimp [blend]; module
    have hsum0 :
        (γ t).1 + r_b • (γ t).1 + (s : ℝ) • (polyChord N pts t.1 - (γ t).1) = 0 := by
      calc (γ t).1 + r_b • (γ t).1 + (s : ℝ) • (polyChord N pts t.1 - (γ t).1)
          = ((γ t).1 + (s : ℝ) • (polyChord N pts t.1 - (γ t).1)) + r_b • (γ t).1 := by
            abel
        _ = blend s t + r_b • (γ t).1 := by rw [← h1]
        _ = -(r_b • (γ t).1) + r_b • (γ t).1 := by rw [hmul]
        _ = 0 := neg_add_cancel _
    have hrew : (1 + r_b) • (γ t).1 = -((s : ℝ) • (polyChord N pts t.1 - (γ t).1)) := by
      rw [add_smul, one_smul]
      exact eq_neg_of_add_eq_zero_left hsum0
    have hnorm_lhs : ‖(1 + r_b) • (γ t).1‖ = 1 + r_b := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_of_mem_sphere (γ t), mul_one]
    have hnorm_rhs : ‖-((s : ℝ) • (polyChord N pts t.1 - (γ t).1))‖ < 1 / 2 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg s.2.1]
      nlinarith [hdiff_lt t, s.2.2, norm_nonneg (polyChord N pts t.1 - (γ t).1)]
    rw [hrew] at hnorm_lhs
    linarith
  · dsimp [γ_PL, normBlend, blend]
    rw [sub_self, zero_smul, zero_add, one_smul]

/-- **`AT_SC1a` (`simplyConnectedSpace_sphere`, `W = 0`):**
For every `3 ≤ d`, the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` (`S^{d-1}`,
`d - 1 ≥ 2`) is a Mathlib `SimplyConnectedSpace`. -/
theorem simplyConnectedSpace_sphere {d : ℕ} (hd : 3 ≤ d) :
    SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  set E := EuclideanSpace ℝ (Fin d)
  have hfin : 3 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hd
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨sphere_pathConnected hfin, fun x₀ γ ↦ ?_⟩
  obtain ⟨N, pts, γ_PL, H_PL, hN1, _, hcol⟩ := sphere_loop_homotopy_nonantipodal γ
  obtain ⟨v, hv1, hv_av⟩ :=
    exists_unit_avoiding_twoPlanes hfin N (fun k ↦ pts k) (fun k ↦ pts (k + 1))
  let v_pt : Metric.sphere (0 : E) 1 := ⟨v, by simp [hv1]⟩
  have hPL_ne : ∀ t : I, γ_PL t ≠ v_pt := fun t h_eq ↦ by
    obtain ⟨c, hc⟩ := hcol t
    obtain ⟨m, τ, _, _, _, _, hdec⟩ := polyChord_seg_decomp hN1 pts t.2.1 t.2.2
    have hval : (γ_PL t).1 = v := congrArg Subtype.val h_eq
    rw [hc, hdec, smul_add, smul_smul, smul_smul] at hval
    exact hv_av m _ _ hval
  have hx₀_ne : x₀ ≠ v_pt := by rw [← γ_PL.source]; exact hPL_ne 0
  have _ : SimplyConnectedSpace (({v_pt}ᶜ : Set (Metric.sphere (0 : E) 1))) :=
    simplyConnectedSpace_punctured_sphere hv1
  let x₀_sub : ({v_pt}ᶜ : Set (Metric.sphere (0 : E) 1)) := ⟨x₀, hx₀_ne⟩
  let γ_sub : Path x₀_sub x₀_sub :=
    { toFun := fun t ↦ ⟨γ_PL t, hPL_ne t⟩
      continuous_toFun := γ_PL.continuous.subtype_mk _
      source' := Subtype.ext γ_PL.source
      target' := Subtype.ext γ_PL.target }
  have hhom_sub : γ_sub.Homotopic (Path.refl x₀_sub) :=
    SimplyConnectedSpace.paths_homotopic γ_sub (Path.refl x₀_sub)
  obtain ⟨H_sub⟩ := hhom_sub
  refine Path.Homotopic.trans ⟨H_PL⟩ ⟨{
    toFun := fun q ↦ (H_sub q).1
    continuous_toFun := continuous_subtype_val.comp H_sub.continuous
    map_zero_left := fun t ↦ congrArg Subtype.val (H_sub.apply_zero t)
    map_one_left := fun t ↦ congrArg Subtype.val (H_sub.apply_one t)
    prop' := fun s t ht ↦ by
      rcases ht with rfl | ht1
      · exact (congrArg Subtype.val (H_sub.source s)).trans γ_PL.source.symm
      · rw [Set.mem_singleton_iff] at ht1; subst ht1
        exact (congrArg Subtype.val (H_sub.target s)).trans γ_PL.target.symm }⟩

/-!
## Section 2 (`AT_SC2` & `AT_SC1b/c`): Unitary Section on `S^{2m+1} \ {-e₀}` &
`SimplyConnectedSpace` for `SUNGroup N`, `SU2Group`, and `Sp(1)`
-/

private lemma continuous_sun_mat {n : ℕ} :
    Continuous (fun U : SUNGroup n ↦ (U.1.1 : Matrix (Fin n) (Fin n) ℂ)) :=
  continuous_subtype_val.comp (continuous_subtype_val (p := (· ∈ sunSubgroup n)))

private lemma continuous_sun_entry {n : ℕ} (i j : Fin n) :
    Continuous (fun U : SUNGroup n ↦ U.1.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_sun_mat)

private def UnitSphereC (n : ℕ) : Set (Fin n → ℂ) :=
  {w | ∑ i : Fin n, Complex.normSq (w i) = 1}

private def cpxToEucR {n : ℕ} (w : Fin n → ℂ) : EuclideanSpace ℝ (Fin n × Fin 2) :=
  WithLp.toLp 2 fun p ↦ if p.2 = 0 then (w p.1).re else (w p.1).im

private lemma cpxToEucR_neg {n : ℕ} (w : Fin n → ℂ) : cpxToEucR (-w) = -cpxToEucR w := by
  ext p
  rcases p with ⟨i, b⟩
  fin_cases b <;> simp [cpxToEucR]

private def eucRToCpx {n : ℕ} (y : EuclideanSpace ℝ (Fin n × Fin 2)) : Fin n → ℂ :=
  fun i ↦ ⟨y.ofLp (i, 0), y.ofLp (i, 1)⟩

private lemma continuous_cpxToEucR (n : ℕ) : Continuous (@cpxToEucR n) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ ?_)
  by_cases hp : p.2 = 0
  · simp only [hp, ↓reduceIte]
    exact Complex.continuous_re.comp (continuous_apply p.1)
  · simp only [hp, ↓reduceIte]
    exact Complex.continuous_im.comp (continuous_apply p.1)

private lemma continuous_eucRToCpx (n : ℕ) : Continuous (@eucRToCpx n) := by
  refine continuous_pi fun i ↦ ?_
  have hre : Continuous (fun y : EuclideanSpace ℝ (Fin n × Fin 2) ↦ y.ofLp (i, 0)) :=
    (continuous_apply (i, 0)).comp (PiLp.continuous_ofLp 2 _)
  have him : Continuous (fun y : EuclideanSpace ℝ (Fin n × Fin 2) ↦ y.ofLp (i, 1)) :=
    (continuous_apply (i, 1)).comp (PiLp.continuous_ofLp 2 _)
  have heq : (fun y : EuclideanSpace ℝ (Fin n × Fin 2) ↦ eucRToCpx y i) =
      fun y ↦ (y.ofLp (i, 0) : ℂ) + (y.ofLp (i, 1) : ℂ) * Complex.I := by
    funext y
    apply Complex.ext <;> simp [eucRToCpx]
  rw [heq]
  exact (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul continuous_const)

private lemma eucRToCpx_cpxToEucR {n : ℕ} (w : Fin n → ℂ) : eucRToCpx (cpxToEucR w) = w := by
  ext i; simp [eucRToCpx, cpxToEucR]

private lemma cpxToEucR_eucRToCpx {n : ℕ} (y : EuclideanSpace ℝ (Fin n × Fin 2)) :
    cpxToEucR (eucRToCpx y) = y := by
  ext p
  rcases p with ⟨i, b⟩
  fin_cases b <;> simp [cpxToEucR, eucRToCpx]

private lemma cpxToEucR_norm_sq {n : ℕ} (w : Fin n → ℂ) :
    ‖cpxToEucR w‖ ^ 2 = ∑ i : Fin n, Complex.normSq (w i) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two, Complex.normSq_apply]
  simp [cpxToEucR, sq]

private def unitSphereCHomeo (n : ℕ) :
    UnitSphereC n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n × Fin 2)) 1 where
  toFun w := ⟨cpxToEucR w.1, by
    simp only [mem_sphere_iff_norm, sub_zero]
    have hsq : ‖cpxToEucR w.1‖ ^ 2 = 1 := by rw [cpxToEucR_norm_sq]; exact w.2
    nlinarith [norm_nonneg (cpxToEucR w.1)]⟩
  invFun y := ⟨eucRToCpx y.1, by
    change ∑ i : Fin n, Complex.normSq (eucRToCpx y.1 i) = 1
    rw [← cpxToEucR_norm_sq, cpxToEucR_eucRToCpx, norm_eq_of_mem_sphere y, one_pow]⟩
  left_inv w := Subtype.ext (eucRToCpx_cpxToEucR w.1)
  right_inv y := Subtype.ext (cpxToEucR_eucRToCpx y.1)
  continuous_toFun := ((continuous_cpxToEucR n).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_eucRToCpx n).comp continuous_subtype_val).subtype_mk _

private lemma simplyConnectedSpace_punctured_unitSphereC {n : ℕ} (v : UnitSphereC n) :
    SimplyConnectedSpace (({v}ᶜ : Set (UnitSphereC n))) := by
  have hv_euc : ‖(unitSphereCHomeo n v).1‖ = 1 := norm_eq_of_mem_sphere (unitSphereCHomeo n v)
  have _ : SimplyConnectedSpace
      (({unitSphereCHomeo n v}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n × Fin 2)) 1))) :=
    simplyConnectedSpace_punctured_sphere hv_euc
  let e_sub : (({v}ᶜ : Set (UnitSphereC n))) ≃ₜ
      (({unitSphereCHomeo n v}ᶜ :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n × Fin 2)) 1))) :=
    { toFun := fun x ↦ ⟨unitSphereCHomeo n x.1, fun h ↦ x.2 ((unitSphereCHomeo n).injective h)⟩
      invFun := fun y ↦ ⟨(unitSphereCHomeo n).symm y.1, fun h ↦ by
        have hv : (unitSphereCHomeo n).symm y.1 = v := h
        exact y.2 (((unitSphereCHomeo n).apply_symm_apply y.1).symm.trans
          (congrArg (unitSphereCHomeo n) hv))⟩
      left_inv := fun x ↦ Subtype.ext ((unitSphereCHomeo n).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((unitSphereCHomeo n).apply_symm_apply y.1)
      continuous_toFun :=
        ((unitSphereCHomeo n).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((unitSphereCHomeo n).continuous_invFun.comp continuous_subtype_val).subtype_mk _ }
  exact e_sub.toHomotopyEquiv.simplyConnectedSpace

private lemma exists_unitSphereC_avoiding_twoPlanes {n : ℕ} (hn : 2 ≤ n)
    (K : ℕ) (a b : Fin K → (Fin n → ℂ)) :
    ∃ v : UnitSphereC n, ∀ (k : Fin K) (c₁ c₂ : ℝ), c₁ • a k + c₂ • b k ≠ v.1 := by
  have hfin : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n × Fin 2)) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨ve, hve1, hve_av⟩ :=
    exists_unit_avoiding_twoPlanes hfin K (fun k ↦ cpxToEucR (a k)) (fun k ↦ cpxToEucR (b k))
  let v : UnitSphereC n := (unitSphereCHomeo n).symm ⟨ve, by simp [hve1]⟩
  refine ⟨v, fun k c₁ c₂ hcomb ↦ ?_⟩
  have hlin : cpxToEucR (c₁ • a k + c₂ • b k) =
      c₁ • cpxToEucR (a k) + c₂ • cpxToEucR (b k) := by
    ext p
    rcases p with ⟨i, r⟩
    fin_cases r <;> simp [cpxToEucR]
  have heq : cpxToEucR v.1 = ve := congrArg Subtype.val ((unitSphereCHomeo n).apply_symm_apply _)
  exact hve_av k c₁ c₂ (by rw [← hlin, hcomb, heq])

private lemma unit_col0_mem_unitSphereC {n : ℕ} [NeZero n]
    (U : Matrix.unitaryGroup (Fin n) ℂ) : U.1 *ᵥ Pi.single 0 1 ∈ UnitSphereC n := by
  have hUU : U.1ᴴ * U.1 = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp U.2
  have h00 := congrFun (congrFun hUU 0) 0
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h00
  have hre := congrArg Complex.re h00
  rw [Complex.re_sum, Complex.one_re] at hre
  change ∑ i : Fin n, Complex.normSq ((U.1 *ᵥ Pi.single 0 1) i) = 1
  rw [← hre]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv : (U.1 *ᵥ Pi.single 0 1) i = U.1 i 0 := by simp [Matrix.mulVec]
  rw [hv, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

private lemma one_add_re_pos_of_ne_neg_e0 {n : ℕ} [NeZero n] {w : Fin n → ℂ}
    (hw : w ∈ UnitSphereC n) (hne : w ≠ -Pi.single 0 1) : 0 < 1 + (w 0).re := by
  have h0_le : Complex.normSq (w 0) ≤ 1 := by
    rw [← hw]
    exact Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg (w i)) (Finset.mem_univ 0)
  have hre_sq : (w 0).re * (w 0).re ≤ 1 := by
    rw [Complex.normSq_apply] at h0_le
    nlinarith
  have hge_neg1 : -1 ≤ (w 0).re := by nlinarith
  by_contra hnot
  have hre_eq : (w 0).re = -1 := by linarith
  have him_eq : (w 0).im = 0 := by
    rw [Complex.normSq_apply, hre_eq] at h0_le
    nlinarith
  have hw0_eq : w 0 = -1 := Complex.ext (by simp [hre_eq]) (by simp [him_eq])
  have hns0 : Complex.normSq (w 0) = 1 := by
    rw [hw0_eq, Complex.normSq_neg, Complex.normSq_one]
  have hrest0 : ∑ i ∈ Finset.univ.erase (0 : Fin n), Complex.normSq (w i) = 0 := by
    have hsp := Finset.add_sum_erase Finset.univ (fun i ↦ Complex.normSq (w i)) (Finset.mem_univ 0)
    rw [hw, hns0] at hsp
    linarith
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (w i)).mp hrest0
  apply hne
  ext i
  by_cases hi : i = 0
  · subst hi; simp [hw0_eq]
  · simp [Pi.single_eq_of_ne hi,
      Complex.normSq_eq_zero.mp (hall0 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))]

private lemma one_add_w0_ne_zero {n : ℕ} [NeZero n] {w : Fin n → ℂ}
    (hw : w ∈ UnitSphereC n) (hne : w ≠ -Pi.single 0 1) :
    1 + w 0 ≠ 0 ∧ 1 + star (w 0) ≠ 0 := by
  have hpos := one_add_re_pos_of_ne_neg_e0 hw hne
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hr := congrArg Complex.re h; simp at hr; linarith
  · have hr := congrArg Complex.re h; simp at hr; linarith

private def suReflMat {m : ℕ} (w : Fin (m + 1) → ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  1 - (1 + star (w 0))⁻¹ •
    (Matrix.replicateCol Unit (w + Pi.single 0 1) *
      Matrix.replicateRow Unit (star (w + Pi.single 0 1)))

private lemma suReflVec_norm_sum {m : ℕ} {w : Fin (m + 1) → ℂ} (hw : w ∈ UnitSphereC (m + 1)) :
    (∑ i : Fin (m + 1),
        star ((w + (Pi.single 0 1 : Fin (m + 1) → ℂ)) i) *
          (w + (Pi.single 0 1 : Fin (m + 1) → ℂ)) i) =
      (1 + w 0) + (1 + star (w 0)) := by
  set u : Fin (m + 1) → ℂ := w + Pi.single 0 1
  have hu_app : ∀ i : Fin (m + 1), u i = w i + (Pi.single 0 1 : Fin (m + 1) → ℂ) i :=
    fun _ ↦ rfl
  have hsp1 := Finset.add_sum_erase Finset.univ
    (fun i : Fin (m + 1) ↦ star (u i) * u i) (Finset.mem_univ 0)
  have hsp2 := Finset.add_sum_erase Finset.univ
    (fun i : Fin (m + 1) ↦ (Complex.normSq (w i) : ℂ)) (Finset.mem_univ 0)
  have hsum_c : (∑ i : Fin (m + 1), (Complex.normSq (w i) : ℂ)) = 1 := by
    exact_mod_cast hw
  rw [hsum_c] at hsp2
  have herase : (∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), star (u i) * u i) =
      ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (Complex.normSq (w i) : ℂ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    rw [hu_app i, Pi.single_eq_of_ne hi0, add_zero, Complex.star_def, mul_comm, Complex.mul_conj]
  rw [← hsp1, herase]
  have h0 : star (u 0) * u 0 =
      (Complex.normSq (w 0) : ℂ) + w 0 + star (w 0) + 1 := by
    rw [hu_app 0, Pi.single_eq_same, star_add, star_one]
    have hc : star (w 0) * w 0 = (Complex.normSq (w 0) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    linear_combination hc
  linear_combination h0 + hsp2

private lemma suReflMat_unitary_and_det {m : ℕ} {w : Fin (m + 1) → ℂ}
    (hw : w ∈ UnitSphereC (m + 1)) (hne : w ≠ -Pi.single 0 1) :
    suReflMat w ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ ∧
      (suReflMat w).det = -(1 + w 0) / (1 + star (w 0)) ∧
      suReflMat w *ᵥ (-Pi.single 0 1) = w := by
  obtain ⟨hw1, hws1⟩ := one_add_w0_ne_zero hw hne
  set u : Fin (m + 1) → ℂ := w + Pi.single 0 1
  have hu_app : ∀ i : Fin (m + 1), u i = w i + (Pi.single 0 1 : Fin (m + 1) → ℂ) i :=
    fun _ ↦ rfl
  set α : ℂ := (1 + star (w 0))⁻¹
  have hα_eq : α = (1 + star (w 0))⁻¹ := rfl
  set P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.replicateCol Unit u * Matrix.replicateRow Unit (star u)
  have hP_entry : ∀ i j : Fin (m + 1), P i j = u i * star (u j) := fun i j ↦ by
    simp [P, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
  have hPh : Pᴴ = P := by
    ext i j
    simp [hP_entry, mul_comm]
  have hP2 : P * P = ((1 + w 0) + (1 + star (w 0))) • P := by
    have hassoc : P * P = Matrix.replicateCol Unit u *
        (Matrix.replicateRow Unit (star u) * Matrix.replicateCol Unit u) *
        Matrix.replicateRow Unit (star u) := by
      simp only [P, Matrix.mul_assoc]
    have hmid : Matrix.replicateRow Unit (star u) * Matrix.replicateCol Unit u =
        ((1 + w 0) + (1 + star (w 0))) • (1 : Matrix Unit Unit ℂ) := by
      ext ⟨⟩ ⟨⟩
      simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
        Pi.star_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact suReflVec_norm_sum hw
    rw [hassoc, hmid, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hα_id : star α + α - star α * α * ((1 + w 0) + (1 + star (w 0))) = 0 := by
    have hsα : star α = (1 + w 0)⁻¹ := by
      rw [hα_eq, star_inv₀, star_add, star_one, star_star]
    rw [hsα, hα_eq]
    field_simp [hw1, hws1]
    ring
  have hunit : suReflMat w ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    change (1 - α • P) * (1 - α • P)ᴴ = 1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hPh]
    have hexp : (1 - α • P) * (1 - star α • P) =
        1 - (star α + α) • P + (α * star α) • (P * P) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul]
      ext i j; simp; ring
    rw [hexp, hP2, smul_smul]
    have h0 : -((star α + α) • P) + (α * star α * (1 + w 0 + (1 + star (w 0)))) • P = 0 := by
      rw [← neg_smul, ← add_smul]
      have hc : -(star α + α) + α * star α * (1 + w 0 + (1 + star (w 0))) =
          -(star α + α - star α * α * ((1 + w 0) + (1 + star (w 0)))) := by ring
      rw [hc, hα_id, neg_zero, zero_smul]
    calc 1 - (star α + α) • P + (α * star α * (1 + w 0 + (1 + star (w 0)))) • P
        = 1 + (-((star α + α) • P) + (α * star α * (1 + w 0 + (1 + star (w 0)))) • P) := by abel
      _ = 1 := by rw [h0, add_zero]
  have hdet : (suReflMat w).det = -(1 + w 0) / (1 + star (w 0)) := by
    have hrew : suReflMat w = 1 + Matrix.replicateCol Unit u *
        Matrix.replicateRow Unit (-α • star u) := by
      ext i j
      simp only [suReflMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Pi.smul_apply, Pi.star_apply, smul_eq_mul]
      ring
    have hdet1 : (suReflMat w).det = 1 + (-α • star u) ⬝ᵥ u :=
      (congrArg Matrix.det hrew).trans
        (Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) u (-α • star u))
    rw [hdet1]
    have hdot : (-α • star u) ⬝ᵥ u = -α * ((1 + w 0) + (1 + star (w 0))) := by
      have hterm : (-α • star u) ⬝ᵥ u =
          ∑ i : Fin (m + 1), (-α) * (star (u i) * u i) := by
        simp only [dotProduct, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hterm, ← Finset.mul_sum, suReflVec_norm_sum hw]
    rw [hdot, hα_eq]
    field_simp [hws1]; ring
  have hvec : suReflMat w *ᵥ (-Pi.single 0 1) = w := by
    ext i
    simp only [suReflMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    have hP_e0 : (P *ᵥ (-Pi.single 0 1)) i = -u i * (1 + star (w 0)) := by
      simp only [Matrix.mulVec, dotProduct, Pi.neg_apply]
      rw [Finset.sum_eq_single 0]
      · rw [hP_entry i 0, hu_app 0, Pi.single_eq_same, star_add, star_one]
        ring
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    change -(Pi.single 0 1 : Fin (m + 1) → ℂ) i - α * (P *ᵥ (-Pi.single 0 1)) i = w i
    rw [hP_e0]
    have hcancel : α * (-u i * (1 + star (w 0))) = -u i := by
      rw [hα_eq]; field_simp [hws1]
    rw [hcancel, hu_app i]
    ring
  exact ⟨hunit, hdet, hvec⟩

private def suDiagFix {m : ℕ} (hm : 1 ≤ m) (w : Fin (m + 1) → ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.diagonal fun j : Fin (m + 1) ↦
    if j = 0 then -1
    else if j = ⟨1, by omega⟩ then (1 + star (w 0)) / (1 + w 0)
    else 1

private lemma suDiagFix_unitary_and_det {m : ℕ} (hm : 1 ≤ m) {w : Fin (m + 1) → ℂ}
    (hw : w ∈ UnitSphereC (m + 1)) (hne : w ≠ -Pi.single 0 1) :
    suDiagFix hm w ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ ∧
      (suDiagFix hm w).det = -(1 + star (w 0)) / (1 + w 0) ∧
      suDiagFix hm w *ᵥ Pi.single 0 1 = -Pi.single 0 1 := by
  obtain ⟨hw1, hws1⟩ := one_add_w0_ne_zero hw hne
  let j1 : Fin (m + 1) := ⟨1, by omega⟩
  have hj1_ne0 : j1 ≠ 0 := fun h ↦ by simp [j1] at h
  have hunit : suDiagFix hm w ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    unfold suDiagFix
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
      by_cases hi0 : i = 0
      · rw [ite_eq_left hi0, star_neg, star_one]; ring
      · by_cases hi1 : i = ⟨1, by omega⟩
        · rw [ite_eq_right hi0, ite_eq_left hi1, star_div₀, star_add, star_add,
            star_one, star_star, div_mul_div_comm, mul_comm (1 + w 0) (1 + star (w 0)),
            div_self (mul_ne_zero hws1 hw1)]
        · rw [ite_eq_right hi0, ite_eq_right hi1, star_one, mul_one]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hdet : (suDiagFix hm w).det = -(1 + star (w 0)) / (1 + w 0) := by
    unfold suDiagFix
    rw [Matrix.det_diagonal]
    have hsp0 := Finset.mul_prod_erase Finset.univ
      (fun j : Fin (m + 1) ↦
        if j = 0 then (-1 : ℂ) else if j = j1 then (1 + star (w 0)) / (1 + w 0) else 1)
      (Finset.mem_univ 0)
    rw [← hsp0]
    have hj1_mem : j1 ∈ Finset.univ.erase (0 : Fin (m + 1)) :=
      Finset.mem_erase.mpr ⟨hj1_ne0, Finset.mem_univ j1⟩
    have hsp1 := Finset.mul_prod_erase (Finset.univ.erase (0 : Fin (m + 1)))
      (fun j : Fin (m + 1) ↦
        if j = 0 then (-1 : ℂ) else if j = j1 then (1 + star (w 0)) / (1 + w 0) else 1)
      hj1_mem
    rw [← hsp1]
    have hrest : ∏ j ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase j1,
        (if j = 0 then (-1 : ℂ) else if j = j1 then (1 + star (w 0)) / (1 + w 0) else 1) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj_ne1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
      have hj_ne0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [hj_ne0, hj_ne1]
    rw [hrest, mul_one]
    simp only [↓reduceIte, hj1_ne0]
    ring
  have hvec : suDiagFix hm w *ᵥ Pi.single 0 1 = -Pi.single 0 1 := by
    ext i
    simp only [suDiagFix, Matrix.mulVec_diagonal, Pi.neg_apply]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp [Pi.single_eq_of_ne hi0]
  exact ⟨hunit, hdet, hvec⟩

private lemma e0_mem_unitSphereC (n : ℕ) [NeZero n] :
    (Pi.single 0 1 : Fin n → ℂ) ∈ UnitSphereC n := by
  change ∑ i : Fin n, Complex.normSq ((Pi.single 0 1 : Fin n → ℂ) i) = 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h; exact absurd (Finset.mem_univ 0) h

private lemma neg_e0_mem_unitSphereC (n : ℕ) [NeZero n] :
    -(Pi.single 0 1 : Fin n → ℂ) ∈ UnitSphereC n := by
  change ∑ i : Fin n, Complex.normSq ((-Pi.single 0 1 : Fin n → ℂ) i) = 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h; exact absurd (Finset.mem_univ 0) h

private abbrev PuncturedSphereC (n : ℕ) [NeZero n] : Type :=
  (({⟨-(Pi.single 0 1 : Fin n → ℂ), neg_e0_mem_unitSphereC n⟩}ᶜ : Set (UnitSphereC n)))

private def suSection {m : ℕ} (hm : 1 ≤ m) (w : PuncturedSphereC (m + 1)) :
    SUNGroup (m + 1) :=
  have hne : w.1.1 ≠ -Pi.single 0 1 := fun h ↦ w.2 (Subtype.ext h)
  have hrefl := suReflMat_unitary_and_det w.1.2 hne
  have hdiag := suDiagFix_unitary_and_det hm w.1.2 hne
  ⟨⟨suReflMat w.1.1 * suDiagFix hm w.1.1, Submonoid.mul_mem _ hrefl.1 hdiag.1⟩, by
    obtain ⟨hw1, hws1⟩ := one_add_w0_ne_zero w.1.2 hne
    change (suReflMat w.1.1 * suDiagFix hm w.1.1).det = 1
    rw [Matrix.det_mul, hrefl.2.1, hdiag.2.1]
    field_simp [hw1, hws1]⟩

private lemma suSection_col0 {m : ℕ} (hm : 1 ≤ m) (w : PuncturedSphereC (m + 1)) :
    (suSection hm w).1.1 *ᵥ Pi.single 0 1 = w.1.1 := by
  have hne : w.1.1 ≠ -Pi.single 0 1 := fun h ↦ w.2 (Subtype.ext h)
  change (suReflMat w.1.1 * suDiagFix hm w.1.1) *ᵥ Pi.single 0 1 = w.1.1
  rw [← Matrix.mulVec_mulVec, (suDiagFix_unitary_and_det hm w.1.2 hne).2.2,
    (suReflMat_unitary_and_det w.1.2 hne).2.2]

private lemma e0_ne_neg_e0 (n : ℕ) [NeZero n] :
    (Pi.single 0 1 : Fin n → ℂ) ≠ -Pi.single 0 1 := by
  intro h
  have h0 := congrFun h 0
  simp only [Pi.single_eq_same, Pi.neg_apply] at h0
  norm_num at h0

private lemma suSection_e0 {m : ℕ} (hm : 1 ≤ m) :
    suSection hm ⟨⟨Pi.single 0 1, e0_mem_unitSphereC (m + 1)⟩,
      fun h ↦ e0_ne_neg_e0 (m + 1) (congrArg Subtype.val h)⟩ = 1 := by
  apply Subtype.ext; apply Subtype.ext
  change suReflMat (Pi.single 0 1) * suDiagFix hm (Pi.single 0 1) = 1
  have hrefl_e0 : suReflMat (Pi.single 0 1 : Fin (m + 1) → ℂ) =
      Matrix.diagonal (fun j : Fin (m + 1) ↦ if j = 0 then -1 else 1) := by
    ext i j
    simp only [suReflMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.add_apply, Pi.star_apply,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, smul_eq_mul]
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · subst hi0; subst hj0; norm_num
    · subst hi0
      have h0j : (0 : Fin (m + 1)) ≠ j := Ne.symm hj0
      rw [Matrix.one_apply_ne h0j, Matrix.diagonal_apply_ne _ h0j,
        Pi.single_eq_of_ne hj0, add_zero, star_zero]
      ring
    · subst hj0
      rw [Matrix.one_apply_ne hi0, Matrix.diagonal_apply_ne _ hi0, Pi.single_eq_of_ne hi0]
      ring
    · rw [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hj0]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, ite_eq_right hi0]
        ring
      · rw [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
        ring
  have hdiag_e0 : suDiagFix hm (Pi.single 0 1 : Fin (m + 1) → ℂ) =
      Matrix.diagonal (fun j : Fin (m + 1) ↦ if j = 0 then -1 else 1) := by
    unfold suDiagFix
    congr 1; ext j
    by_cases hj0 : j = 0
    · simp [hj0]
    · simp [hj0]
  rw [hrefl_e0, hdiag_e0, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i = 0 <;> simp [hi0]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private lemma continuous_suSection {m : ℕ} (hm : 1 ≤ m) :
    Continuous (suSection hm) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  have hw_cont : Continuous (fun w : PuncturedSphereC (m + 1) ↦ w.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hw0_cont : Continuous (fun w : PuncturedSphereC (m + 1) ↦ w.1.1 0) :=
    (continuous_apply 0).comp hw_cont
  have h1w0 : ∀ w : PuncturedSphereC (m + 1), 1 + w.1.1 0 ≠ 0 := fun w ↦
    (one_add_w0_ne_zero w.1.2 (fun h ↦ w.2 (Subtype.ext h))).1
  have h1ws0 : ∀ w : PuncturedSphereC (m + 1), 1 + star (w.1.1 0) ≠ 0 := fun w ↦
    (one_add_w0_ne_zero w.1.2 (fun h ↦ w.2 (Subtype.ext h))).2
  have hrefl_cont : Continuous (fun w : PuncturedSphereC (m + 1) ↦ suReflMat w.1.1) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have heq : (fun w : PuncturedSphereC (m + 1) ↦ suReflMat w.1.1 i j) = fun w ↦
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i j -
          (1 + star (w.1.1 0))⁻¹ *
            ((w.1.1 i + (Pi.single 0 1 : Fin (m + 1) → ℂ) i) *
              star (w.1.1 j + (Pi.single 0 1 : Fin (m + 1) → ℂ) j)) := by
      funext w
      simp only [suReflMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.replicateCol_apply, Matrix.replicateRow_apply,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Pi.add_apply, Pi.star_apply, smul_eq_mul]
    rw [heq]
    exact continuous_const.sub
      (((continuous_const.add (continuous_star.comp hw0_cont)).inv₀ h1ws0).mul
        ((((continuous_apply i).comp hw_cont).add continuous_const).mul
          (continuous_star.comp (((continuous_apply j).comp hw_cont).add continuous_const))))
  have hdiag_cont : Continuous (fun w : PuncturedSphereC (m + 1) ↦ suDiagFix hm w.1.1) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i = 0
      · have heq : (fun w : PuncturedSphereC (m + 1) ↦ suDiagFix hm w.1.1 i i) = fun _ ↦ -1 :=
          funext fun _ ↦ by rw [suDiagFix, Matrix.diagonal_apply_eq, ite_eq_left hi0]
        rw [heq]; exact continuous_const
      · by_cases hi1 : i = ⟨1, by omega⟩
        · have heq : (fun w : PuncturedSphereC (m + 1) ↦ suDiagFix hm w.1.1 i i) =
              fun w ↦ (1 + star (w.1.1 0)) / (1 + w.1.1 0) :=
            funext fun w ↦ by
              rw [suDiagFix, Matrix.diagonal_apply_eq, ite_eq_right hi0, ite_eq_left hi1]
          rw [heq]
          exact (continuous_const.add (continuous_star.comp hw0_cont)).div
            (continuous_const.add hw0_cont) h1w0
        · have heq : (fun w : PuncturedSphereC (m + 1) ↦ suDiagFix hm w.1.1 i i) = fun _ ↦ 1 :=
            funext fun _ ↦ by
              rw [suDiagFix, Matrix.diagonal_apply_eq, ite_eq_right hi0, ite_eq_right hi1]
          rw [heq]; exact continuous_const
    · have heq : (fun w : PuncturedSphereC (m + 1) ↦ suDiagFix hm w.1.1 i j) = fun _ ↦ 0 :=
        funext fun _ ↦ by rw [suDiagFix, Matrix.diagonal_apply_ne _ hij]
      rw [heq]; exact continuous_const
  exact hrefl_cont.mul hdiag_cont

private def oneAddEquiv (m : ℕ) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))

private lemma oneAddEquiv_inl_zero (m : ℕ) : oneAddEquiv m (Sum.inl 0) = 0 := by
  ext; simp [oneAddEquiv, finSumFinEquiv]

private lemma oneAddEquiv_inr (m : ℕ) (i : Fin m) : oneAddEquiv m (Sum.inr i) = i.succ := by
  ext; simp [oneAddEquiv, finSumFinEquiv]

private def suEmbedMat {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.reindex (oneAddEquiv m) (oneAddEquiv m)
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 A)

private def suBlockEmbed {m : ℕ} (V : SUNGroup m) : SUNGroup (m + 1) :=
  ⟨⟨suEmbedMat V.1.1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hV : V.1.1 * V.1.1ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp V.1.2
    simp [suEmbedMat, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hV]⟩, by
    change (suEmbedMat V.1.1).det = 1
    have hdetV : V.1.1.det = 1 := V.2
    simp [suEmbedMat, Matrix.det_fromBlocks_zero₂₁, hdetV]⟩

private lemma suBlockEmbed_col0 {m : ℕ} (V : SUNGroup m) :
    (suBlockEmbed V).1.1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  ext i
  obtain ⟨s, rfl⟩ := (oneAddEquiv m).surjective i
  simp only [suBlockEmbed, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single 0]
  · rw [← oneAddEquiv_inl_zero m]
    cases s with
    | inl a => fin_cases a; simp [suEmbedMat]
    | inr b =>
        simp [suEmbedMat]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ 0) h

private lemma continuous_suBlockEmbed (m : ℕ) : Continuous (@suBlockEmbed m) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  obtain ⟨si, rfl⟩ := (oneAddEquiv m).surjective i
  obtain ⟨sj, rfl⟩ := (oneAddEquiv m).surjective j
  cases si with
  | inl a =>
      cases sj with
      | inl b =>
          have heq : (fun V : SUNGroup m ↦
              suEmbedMat V.1.1 (oneAddEquiv m (Sum.inl a)) (oneAddEquiv m (Sum.inl b))) =
              fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ) a b :=
            funext fun _ ↦ by simp [suEmbedMat]
          rw [heq]; exact continuous_const
      | inr b =>
          have heq : (fun V : SUNGroup m ↦
              suEmbedMat V.1.1 (oneAddEquiv m (Sum.inl a)) (oneAddEquiv m (Sum.inr b))) =
              fun _ ↦ 0 :=
            funext fun _ ↦ by simp [suEmbedMat]
          rw [heq]; exact continuous_const
  | inr a =>
      cases sj with
      | inl b =>
          have heq : (fun V : SUNGroup m ↦
              suEmbedMat V.1.1 (oneAddEquiv m (Sum.inr a)) (oneAddEquiv m (Sum.inl b))) =
              fun _ ↦ 0 :=
            funext fun _ ↦ by simp [suEmbedMat]
          rw [heq]; exact continuous_const
      | inr b =>
          have heq : (fun V : SUNGroup m ↦
              suEmbedMat V.1.1 (oneAddEquiv m (Sum.inr a)) (oneAddEquiv m (Sum.inr b))) =
              fun V ↦ V.1.1 a b := by
            funext V; simp [suEmbedMat]
          rw [heq]
          exact continuous_sun_entry a b

private def suSubblock {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun i j ↦ A i.succ j.succ

private lemma suEmbedMat_suSubblock_of_fix_e0 {m : ℕ} (W : SUNGroup (m + 1))
    (hcol : W.1.1 *ᵥ Pi.single 0 1 = Pi.single 0 1) :
    suEmbedMat (suSubblock W.1.1) = W.1.1 ∧
      suSubblock W.1.1 ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
      (suSubblock W.1.1).det = 1 := by
  have hcol_entry : ∀ i : Fin (m + 1), W.1.1 i 0 = (Pi.single 0 1 : Fin (m + 1) → ℂ) i :=
    fun i ↦ by
      have h := congrFun hcol i
      simpa [Matrix.mulVec] using h
  have hWW : W.1.1 * W.1.1ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp W.1.2
  have hrow0 : ∀ j : Fin m, W.1.1 0 j.succ = 0 := fun j ↦ by
    have h00 := congrFun (congrFun hWW 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h00
    have hre := congrArg Complex.re h00
    rw [Complex.re_sum, Complex.one_re] at hre
    have hterm : ∀ k : Fin (m + 1), (W.1.1 0 k * star (W.1.1 0 k)).re =
        Complex.normSq (W.1.1 0 k) := fun k ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hterm] at hre
    have hsp := Finset.add_sum_erase Finset.univ
      (fun k : Fin (m + 1) ↦ Complex.normSq (W.1.1 0 k)) (Finset.mem_univ 0)
    rw [hre, hcol_entry 0, Pi.single_eq_same, map_one] at hsp
    have herase0 :
        ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)), Complex.normSq (W.1.1 0 k) = 0 := by
      linarith
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
      fun k _ ↦ Complex.normSq_nonneg (W.1.1 0 k)).mp herase0
    exact Complex.normSq_eq_zero.mp
      (hall0 j.succ (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩))
  have hemb : suEmbedMat (suSubblock W.1.1) = W.1.1 := by
    ext i j
    obtain ⟨si, rfl⟩ := (oneAddEquiv m).surjective i
    obtain ⟨sj, rfl⟩ := (oneAddEquiv m).surjective j
    simp only [suEmbedMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    cases si with
    | inl a =>
        cases sj with
        | inl b =>
            rw [Subsingleton.elim a 0, Subsingleton.elim b 0,
              Matrix.fromBlocks_apply₁₁, oneAddEquiv_inl_zero, hcol_entry 0]
            simp
        | inr b =>
            rw [Subsingleton.elim a 0, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
              oneAddEquiv_inl_zero, oneAddEquiv_inr, hrow0 b]
    | inr a =>
        cases sj with
        | inl b =>
            rw [Subsingleton.elim b 0, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
              oneAddEquiv_inr, oneAddEquiv_inl_zero, hcol_entry a.succ,
              Pi.single_eq_of_ne (Fin.succ_ne_zero a)]
        | inr b =>
            rw [Matrix.fromBlocks_apply₂₂, oneAddEquiv_inr, oneAddEquiv_inr]
            rfl
  have hunit : suSubblock W.1.1 ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have h1 : suEmbedMat (suSubblock W.1.1 * (suSubblock W.1.1)ᴴ) = suEmbedMat 1 := by
      have hm_eq : suEmbedMat (suSubblock W.1.1 * (suSubblock W.1.1)ᴴ) =
          suEmbedMat (suSubblock W.1.1) * (suEmbedMat (suSubblock W.1.1))ᴴ := by
        simp [suEmbedMat, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
          Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      rw [hm_eq, hemb, hWW]
      simp [suEmbedMat]
    ext i j
    have hij := congrFun (congrFun h1 (oneAddEquiv m (Sum.inr i))) (oneAddEquiv m (Sum.inr j))
    simp only [suEmbedMat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂] at hij
    exact hij
  have hdet : (suSubblock W.1.1).det = 1 := by
    have hd : (suEmbedMat (suSubblock W.1.1)).det = 1 := by rw [hemb]; exact W.2
    simpa [suEmbedMat, Matrix.det_fromBlocks_zero₂₁] using hd
  exact ⟨hemb, hunit, hdet⟩

private def suPuncturedHomeo {m : ℕ} (hm : 1 ≤ m) :
    (PuncturedSphereC (m + 1) × SUNGroup m) ≃ₜ
      {U : SUNGroup (m + 1) | U.1.1 *ᵥ Pi.single 0 1 ≠ -Pi.single 0 1} where
  toFun p := ⟨suSection hm p.1 * suBlockEmbed p.2, by
    change ((suSection hm p.1).1.1 * (suBlockEmbed p.2).1.1) *ᵥ Pi.single 0 1 ≠ -Pi.single 0 1
    rw [← Matrix.mulVec_mulVec, suBlockEmbed_col0, suSection_col0]
    exact fun h ↦ p.1.2 (Subtype.ext h)⟩
  invFun U :=
    let wU : PuncturedSphereC (m + 1) :=
      ⟨⟨U.1.1.1 *ᵥ Pi.single 0 1, unit_col0_mem_unitSphereC U.1.1⟩,
        fun h ↦ U.2 (congrArg Subtype.val h)⟩
    let W : SUNGroup (m + 1) := (suSection hm wU)⁻¹ * U.1
    have hW_fix : W.1.1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      have hsec := suSection_col0 hm wU
      have hinv : ((suSection hm wU)⁻¹ : SUNGroup (m + 1)).1.1 * (suSection hm wU).1.1 = 1 :=
        congrArg (fun g : SUNGroup (m + 1) ↦ g.1.1) (inv_mul_cancel (suSection hm wU))
      change (((suSection hm wU)⁻¹ : SUNGroup (m + 1)).1.1 * U.1.1.1) *ᵥ Pi.single 0 1 = _
      rw [← Matrix.mulVec_mulVec]
      change ((suSection hm wU)⁻¹ : SUNGroup (m + 1)).1.1 *ᵥ wU.1.1 = _
      rw [← hsec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    (wU, ⟨⟨suSubblock W.1.1, (suEmbedMat_suSubblock_of_fix_e0 W hW_fix).2.1⟩,
      (suEmbedMat_suSubblock_of_fix_e0 W hW_fix).2.2⟩)
  left_inv p := by
    rcases p with ⟨w, V⟩
    dsimp only
    have hcol : ((suSection hm w * suBlockEmbed V).1.1 *ᵥ Pi.single 0 1) = w.1.1 := by
      change ((suSection hm w).1.1 * (suBlockEmbed V).1.1) *ᵥ Pi.single 0 1 = w.1.1
      rw [← Matrix.mulVec_mulVec, suBlockEmbed_col0, suSection_col0]
    let wU_prod : PuncturedSphereC (m + 1) :=
      ⟨⟨(suSection hm w * suBlockEmbed V).1.1 *ᵥ Pi.single 0 1,
        unit_col0_mem_unitSphereC (suSection hm w * suBlockEmbed V).1⟩,
        fun h ↦ w.2 (Subtype.ext (hcol.symm.trans (congrArg Subtype.val h)))⟩
    have hw_eq : wU_prod = w := Subtype.ext (Subtype.ext hcol)
    refine Prod.ext hw_eq ?_
    apply Subtype.ext; apply Subtype.ext
    ext i j
    change suSubblock (((suSection hm wU_prod)⁻¹ * (suSection hm w * suBlockEmbed V)).1.1) i j =
      V.1.1 i j
    rw [hw_eq, inv_mul_cancel_left]
    have hi : (i.succ : Fin (m + 1)) = oneAddEquiv m (Sum.inr i) := (oneAddEquiv_inr m i).symm
    have hj : (j.succ : Fin (m + 1)) = oneAddEquiv m (Sum.inr j) := (oneAddEquiv_inr m j).symm
    simp [suSubblock, hi, hj, suBlockEmbed, suEmbedMat]
  right_inv U := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    set wU : PuncturedSphereC (m + 1) :=
      ⟨⟨U.1.1.1 *ᵥ Pi.single 0 1, unit_col0_mem_unitSphereC U.1.1⟩,
        fun h ↦ U.2 (congrArg Subtype.val h)⟩
    set W : SUNGroup (m + 1) := (suSection hm wU)⁻¹ * U.1
    have hW_fix : W.1.1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      have hsec := suSection_col0 hm wU
      have hinv : ((suSection hm wU)⁻¹ : SUNGroup (m + 1)).1.1 * (suSection hm wU).1.1 = 1 :=
        congrArg (fun g : SUNGroup (m + 1) ↦ g.1.1) (inv_mul_cancel (suSection hm wU))
      change (((suSection hm wU)⁻¹ : SUNGroup (m + 1)).1.1 * U.1.1.1) *ᵥ Pi.single 0 1 = _
      rw [← Matrix.mulVec_mulVec]
      change ((suSection hm wU)⁻¹ : SUNGroup (m + 1)).1.1 *ᵥ wU.1.1 = _
      rw [← hsec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    change (suSection hm wU).1.1 * suEmbedMat (suSubblock W.1.1) = U.1.1.1
    rw [(suEmbedMat_suSubblock_of_fix_e0 W hW_fix).1]
    exact congrArg (fun g : SUNGroup (m + 1) ↦ g.1.1) (mul_inv_cancel_left (suSection hm wU) U.1)
  continuous_toFun :=
    (((continuous_suSection hm).comp continuous_fst).mul
      ((continuous_suBlockEmbed m).comp continuous_snd)).subtype_mk _
  continuous_invFun := by
    have hwU_cont : Continuous (fun U : {U : SUNGroup (m + 1) |
        U.1.1 *ᵥ Pi.single 0 1 ≠ -Pi.single 0 1} ↦
        (⟨⟨U.1.1.1 *ᵥ Pi.single 0 1, unit_col0_mem_unitSphereC U.1.1⟩,
          fun h ↦ U.2 (congrArg Subtype.val h)⟩ : PuncturedSphereC (m + 1))) := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      refine continuous_pi fun i ↦ ?_
      have heq : (fun U : {U : SUNGroup (m + 1) | U.1.1 *ᵥ Pi.single 0 1 ≠ -Pi.single 0 1} ↦
          (U.1.1.1 *ᵥ Pi.single 0 1) i) = fun U ↦ U.1.1.1 i 0 := by
        funext U; simp [Matrix.mulVec]
      rw [heq]
      exact (continuous_sun_entry i 0).comp continuous_subtype_val
    have hW_cont : Continuous (fun U : {U : SUNGroup (m + 1) |
        U.1.1 *ᵥ Pi.single 0 1 ≠ -Pi.single 0 1} ↦
        ((suSection hm ⟨⟨U.1.1.1 *ᵥ Pi.single 0 1, unit_col0_mem_unitSphereC U.1.1⟩,
          fun h ↦ U.2 (congrArg Subtype.val h)⟩)⁻¹ * U.1)) :=
      (((continuous_suSection hm).comp hwU_cont).inv).mul continuous_subtype_val
    refine hwU_cont.prodMk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _)
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (continuous_sun_entry i.succ j.succ).comp hW_cont

private lemma unitary_mulVec_mem_unitSphereC {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) {w : Fin n → ℂ} (hw : w ∈ UnitSphereC n) :
    U.1 *ᵥ w ∈ UnitSphereC n := by
  have hUU : U.1ᴴ * U.1 = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp U.2
  have hnorm : ∀ v : Fin n → ℂ,
      (∑ i : Fin n, (Complex.normSq (v i) : ℂ)) = star v ⬝ᵥ v := fun v ↦ by
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hc : (∑ i : Fin n, (Complex.normSq ((U.1 *ᵥ w) i) : ℂ)) = 1 := by
    rw [hnorm (U.1 *ᵥ w), Matrix.star_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one, ← hnorm w]
    exact_mod_cast hw
  exact_mod_cast hc

private lemma simplyConnectedSpace_of_group_loops_one {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [PathConnectedSpace G]
    (h1 : ∀ γ : Path (1 : G) 1, Path.Homotopic γ (Path.refl 1)) :
    SimplyConnectedSpace G := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun g₀ γ ↦ ?_⟩
  let γ₀ : Path (1 : G) 1 :=
    { toFun := fun t ↦ g₀⁻¹ * γ t
      continuous_toFun := continuous_const.mul γ.continuous
      source' := by rw [γ.source, inv_mul_cancel]
      target' := by rw [γ.target, inv_mul_cancel] }
  obtain ⟨H₀⟩ := h1 γ₀
  refine ⟨{
    toFun := fun q ↦ g₀ * H₀ q
    continuous_toFun := continuous_const.mul H₀.continuous
    map_zero_left := fun t ↦ by
      change g₀ * H₀ (0, t) = γ t
      rw [H₀.apply_zero]
      exact mul_inv_cancel_left g₀ (γ t)
    map_one_left := fun t ↦ by
      simp [H₀.apply_one]
    prop' := fun s t ht ↦ by
      rcases ht with rfl | ht1
      · change g₀ * H₀ (s, 0) = γ 0
        rw [H₀.source s, mul_one, γ.source]
      · rw [Set.mem_singleton_iff] at ht1; subst ht1
        change g₀ * H₀ (s, 1) = γ 1
        rw [H₀.target s, mul_one, γ.target] }⟩

private lemma sun_one_mulVec_e0 (n : ℕ) [NeZero n] :
    (1 : SUNGroup n).1.1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single 0 1 = Pi.single 0 1
  exact Matrix.one_mulVec _

private lemma neg_mem_unitSphereC {n : ℕ} {w : Fin n → ℂ} (hw : w ∈ UnitSphereC n) :
    -w ∈ UnitSphereC n := by
  change ∑ i : Fin n, Complex.normSq ((-w) i) = 1
  simp only [Pi.neg_apply, Complex.normSq_neg]
  exact hw

private lemma sun_pathConnected_of_succ {m : ℕ} (hm : 1 ≤ m)
    [SimplyConnectedSpace (SUNGroup m)] : PathConnectedSpace (SUNGroup (m + 1)) := by
  have _ : SimplyConnectedSpace (PuncturedSphereC (m + 1)) :=
    simplyConnectedSpace_punctured_unitSphereC
      ⟨-(Pi.single 0 1 : Fin (m + 1) → ℂ), neg_e0_mem_unitSphereC (m + 1)⟩
  have _ : SimplyConnectedSpace (PuncturedSphereC (m + 1) × SUNGroup m) :=
    simplyConnectedSpace_prod
  let OpenNorth : Set (SUNGroup (m + 1)) := {U | U.1.1 *ᵥ Pi.single 0 1 ≠ -Pi.single 0 1}
  have _ : SimplyConnectedSpace OpenNorth :=
    (suPuncturedHomeo hm).symm.toHomotopyEquiv.simplyConnectedSpace
  have hjoin1 : ∀ U : SUNGroup (m + 1), Joined 1 U := fun U ↦ by
    obtain ⟨v, hv_av⟩ := exists_unitSphereC_avoiding_twoPlanes (by omega : 2 ≤ m + 1) 1
      (fun _ ↦ Pi.single 0 1) (fun _ ↦ U.1.1 *ᵥ Pi.single 0 1)
    have hv_ne_e0 : v.1 ≠ Pi.single 0 1 := fun h ↦ hv_av 0 1 0 (by simp [h])
    have hv_ne_U : v.1 ≠ U.1.1 *ᵥ Pi.single 0 1 := fun h ↦ hv_av 0 0 1 (by simp [h])
    let neg_v : PuncturedSphereC (m + 1) :=
      ⟨⟨-v.1, neg_mem_unitSphereC v.2⟩, fun h ↦ hv_ne_e0 (neg_inj.mp (congrArg Subtype.val h))⟩
    let S_v := suSection hm neg_v
    let P : SUNGroup (m + 1) := S_v⁻¹
    have hP_in : ∀ {g : SUNGroup (m + 1)}, g.1.1 *ᵥ Pi.single 0 1 ≠ v.1 → P * g ∈ OpenNorth := by
      intro g hg hbad
      apply hg
      have hmul : (S_v * (P * g)).1.1 *ᵥ Pi.single 0 1 = S_v.1.1 *ᵥ (-Pi.single 0 1) := by
        change (S_v.1.1 * (P * g).1.1) *ᵥ Pi.single 0 1 = _
        rw [← Matrix.mulVec_mulVec, hbad]
      have hcancel : S_v * (P * g) = g := mul_inv_cancel_left S_v g
      rw [hcancel, Matrix.mulVec_neg, suSection_col0 hm neg_v] at hmul
      simpa [neg_v] using hmul
    have hP1 : P * 1 ∈ OpenNorth := hP_in (by rw [sun_one_mulVec_e0]; exact hv_ne_e0.symm)
    have hPU : P * U ∈ OpenNorth := hP_in hv_ne_U.symm
    obtain ⟨p_sub⟩ := PathConnectedSpace.joined (⟨P * 1, hP1⟩ : OpenNorth) ⟨P * U, hPU⟩
    exact ⟨{
      toFun := fun t ↦ S_v * (p_sub t).1
      continuous_toFun := continuous_const.mul (continuous_subtype_val.comp p_sub.continuous)
      source' := by rw [p_sub.source]; simp [P]
      target' := by rw [p_sub.target]; exact mul_inv_cancel_left S_v U }⟩
  exact ⟨⟨1⟩, fun g₁ g₂ ↦ (hjoin1 g₁).symm.trans (hjoin1 g₂)⟩

private lemma sun_loop_homotopic_avoiding {m : ℕ} (hm : 1 ≤ m)
    (γ : Path (1 : SUNGroup (m + 1)) 1) :
    ∃ (v : UnitSphereC (m + 1)) (γ₁ : Path (1 : SUNGroup (m + 1)) 1),
      Path.Homotopic γ γ₁ ∧ ∀ t : I, (γ₁ t).1.1 *ᵥ Pi.single 0 1 ≠ v.1 := by
  let e₀_cpx : UnitSphereC (m + 1) := ⟨Pi.single 0 1, e0_mem_unitSphereC (m + 1)⟩
  let γ_cpx : Path e₀_cpx e₀_cpx :=
    { toFun := fun t ↦ ⟨(γ t).1.1 *ᵥ Pi.single 0 1, unit_col0_mem_unitSphereC (γ t).1⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
        have heq : (fun t : I ↦ ((γ t).1.1 *ᵥ Pi.single 0 1) i) = fun t ↦ (γ t).1.1 i 0 := by
          funext t; simp [Matrix.mulVec]
        rw [heq]
        exact (continuous_sun_entry i 0).comp γ.continuous
      source' := Subtype.ext (by change (γ 0).1.1 *ᵥ _ = _; rw [γ.source, sun_one_mulVec_e0])
      target' := Subtype.ext (by change (γ 1).1.1 *ᵥ _ = _; rw [γ.target, sun_one_mulVec_e0]) }
  let γ_euc := γ_cpx.map (unitSphereCHomeo (m + 1)).continuous
  obtain ⟨N, pts, γ_PL, H_euc, hN1, hnot_anti, hcol⟩ := sphere_loop_homotopy_nonantipodal γ_euc
  let w_H (q : I × I) : UnitSphereC (m + 1) := (unitSphereCHomeo (m + 1)).symm (H_euc q)
  have hwH_cont : Continuous w_H :=
    (unitSphereCHomeo (m + 1)).continuous_invFun.comp H_euc.continuous
  let u_vec (q : I × I) : Fin (m + 1) → ℂ := (γ q.2).1.1ᴴ *ᵥ (w_H q).1
  have hu_mem : ∀ q : I × I, u_vec q ∈ UnitSphereC (m + 1) := fun q ↦
    unitary_mulVec_mem_unitSphereC ((γ q.2).1)⁻¹ (w_H q).2
  have hu_ne : ∀ q : I × I, u_vec q ≠ -Pi.single 0 1 := fun q hbad ↦ by
    have hmul : (γ q.2).1.1 *ᵥ u_vec q = -((γ q.2).1.1 *ᵥ Pi.single 0 1) := by
      rw [hbad, Matrix.mulVec_neg]
    have hUU : (γ q.2).1.1 * (γ q.2).1.1ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp (γ q.2).1.2
    dsimp [u_vec] at hmul
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] at hmul
    apply hnot_anti q
    calc (H_euc q).1 = cpxToEucR (w_H q).1 :=
          (congrArg Subtype.val ((unitSphereCHomeo (m + 1)).apply_symm_apply (H_euc q))).symm
      _ = cpxToEucR (-((γ q.2).1.1 *ᵥ Pi.single 0 1)) := by rw [hmul]
      _ = -cpxToEucR ((γ_cpx q.2).1) := cpxToEucR_neg _
      _ = -(γ_euc q.2).1 := rfl
  let u_pt (q : I × I) : PuncturedSphereC (m + 1) :=
    ⟨⟨u_vec q, hu_mem q⟩, fun h ↦ hu_ne q (congrArg Subtype.val h)⟩
  have hu_cont : Continuous u_pt := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _) _
    have heq : (fun q : I × I ↦ u_vec q i) = fun q ↦
        ∑ j : Fin (m + 1), star ((γ q.2).1.1 j i) * (w_H q).1 j := by
      funext q; simp [u_vec, Matrix.mulVec, dotProduct]
    rw [heq]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (continuous_star.comp ((continuous_sun_entry j i).comp
      (γ.continuous.comp continuous_snd))).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp hwH_cont))
  let Γ (q : I × I) : SUNGroup (m + 1) := γ q.2 * suSection hm (u_pt q)
  have hΓ_cont : Continuous Γ :=
    (γ.continuous.comp continuous_snd).mul ((continuous_suSection hm).comp hu_cont)
  have hu_e0_eq : ∀ {q : I × I}, u_vec q = Pi.single 0 1 → suSection hm (u_pt q) = 1 := by
    intro q hq
    have hpt : u_pt q = ⟨⟨Pi.single 0 1, e0_mem_unitSphereC (m + 1)⟩,
        fun h ↦ e0_ne_neg_e0 (m + 1) (congrArg Subtype.val h)⟩ :=
      Subtype.ext (Subtype.ext hq)
    rw [hpt, suSection_e0 hm]
  have hΓ_zero_left : ∀ t : I, Γ (0, t) = γ t := fun t ↦ by
    have hw0 : w_H (0, t) = γ_cpx t := by
      dsimp [w_H]; rw [H_euc.apply_zero]; exact (unitSphereCHomeo (m + 1)).symm_apply_apply _
    have hu0 : u_vec (0, t) = Pi.single 0 1 := by
      dsimp [u_vec]; rw [hw0]
      change (γ t).1.1ᴴ *ᵥ ((γ t).1.1 *ᵥ Pi.single 0 1) = Pi.single 0 1
      have hUU : (γ t).1.1ᴴ * (γ t).1.1 = 1 := by
        rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp (γ t).1.2
      rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    dsimp [Γ]; rw [hu_e0_eq hu0, mul_one]
  have hΓ_source : ∀ s : I, Γ (s, 0) = 1 := fun s ↦ by
    have hw0 : w_H (s, 0) = e₀_cpx := by
      dsimp [w_H]; rw [H_euc.source s]; exact (unitSphereCHomeo (m + 1)).symm_apply_apply _
    have hu0 : u_vec (s, 0) = Pi.single 0 1 := by
      dsimp [u_vec]; rw [γ.source, hw0]
      change (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ *ᵥ Pi.single 0 1 = Pi.single 0 1
      rw [Matrix.conjTranspose_one, Matrix.one_mulVec]
    dsimp [Γ]; rw [γ.source, hu_e0_eq hu0, mul_one]
  have hΓ_target : ∀ s : I, Γ (s, 1) = 1 := fun s ↦ by
    have hw1 : w_H (s, 1) = e₀_cpx := by
      dsimp [w_H]; rw [H_euc.target s]; exact (unitSphereCHomeo (m + 1)).symm_apply_apply _
    have hu1 : u_vec (s, 1) = Pi.single 0 1 := by
      dsimp [u_vec]; rw [γ.target, hw1]
      change (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ *ᵥ Pi.single 0 1 = Pi.single 0 1
      rw [Matrix.conjTranspose_one, Matrix.one_mulVec]
    dsimp [Γ]; rw [γ.target, hu_e0_eq hu1, mul_one]
  let γ₁ : Path (1 : SUNGroup (m + 1)) 1 :=
    { toFun := fun t ↦ Γ (1, t)
      continuous_toFun := hΓ_cont.comp (continuous_const.prodMk continuous_id)
      source' := hΓ_source 1
      target' := hΓ_target 1 }
  have hhom : Path.Homotopic γ γ₁ := ⟨{
    toFun := Γ
    continuous_toFun := hΓ_cont
    map_zero_left := hΓ_zero_left
    map_one_left := fun _ ↦ rfl
    prop' := fun s t ht ↦ by
      rcases ht with rfl | ht1
      · exact (hΓ_source s).trans γ.source.symm
      · rw [Set.mem_singleton_iff] at ht1; subst ht1
        exact (hΓ_target s).trans γ.target.symm }⟩
  have hfin : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1) × Fin 2)) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨ve, hve1, hve_av⟩ :=
    exists_unit_avoiding_twoPlanes hfin N (fun k ↦ pts k) (fun k ↦ pts (k + 1))
  let v : UnitSphereC (m + 1) := (unitSphereCHomeo (m + 1)).symm ⟨ve, by simp [hve1]⟩
  refine ⟨v, γ₁, hhom, fun t hhit ↦ ?_⟩
  have hcol_γ₁ : (γ₁ t).1.1 *ᵥ Pi.single 0 1 = (w_H (1, t)).1 := by
    change ((γ t).1.1 * (suSection hm (u_pt (1, t))).1.1) *ᵥ Pi.single 0 1 = _
    rw [← Matrix.mulVec_mulVec, suSection_col0 hm (u_pt (1, t))]
    change (γ t).1.1 *ᵥ ((γ t).1.1ᴴ *ᵥ (w_H (1, t)).1) = _
    have hUU : (γ t).1.1 * (γ t).1.1ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp (γ t).1.2
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  rw [hcol_γ₁] at hhit
  have heuc_eq : (γ_PL t).1 = ve := by
    have h1 : w_H (1, t) = v := Subtype.ext hhit
    dsimp [w_H] at h1
    have h2 : H_euc (1, t) = γ_PL t := H_euc.apply_one t
    rw [h2] at h1
    exact congrArg Subtype.val ((unitSphereCHomeo (m + 1)).symm.injective h1)
  obtain ⟨c, hc⟩ := hcol t
  obtain ⟨k_seg, τ, _, _, _, _, hdec⟩ := polyChord_seg_decomp hN1 pts t.2.1 t.2.2
  rw [hc, hdec, smul_add, smul_smul, smul_smul] at heuc_eq
  exact hve_av k_seg _ _ heuc_eq

private lemma sun_simplyConnected_succ {m : ℕ} (hm : 1 ≤ m)
    [SimplyConnectedSpace (SUNGroup m)] : SimplyConnectedSpace (SUNGroup (m + 1)) := by
  have _ : PathConnectedSpace (SUNGroup (m + 1)) := sun_pathConnected_of_succ hm
  have _ : SimplyConnectedSpace (PuncturedSphereC (m + 1)) :=
    simplyConnectedSpace_punctured_unitSphereC
      ⟨-(Pi.single 0 1 : Fin (m + 1) → ℂ), neg_e0_mem_unitSphereC (m + 1)⟩
  have _ : SimplyConnectedSpace (PuncturedSphereC (m + 1) × SUNGroup m) :=
    simplyConnectedSpace_prod
  let OpenNorth : Set (SUNGroup (m + 1)) := {U | U.1.1 *ᵥ Pi.single 0 1 ≠ -Pi.single 0 1}
  have _ : SimplyConnectedSpace OpenNorth :=
    (suPuncturedHomeo hm).symm.toHomotopyEquiv.simplyConnectedSpace
  refine simplyConnectedSpace_of_group_loops_one fun γ ↦ ?_
  obtain ⟨v, γ₁, hhom1, havoid⟩ := sun_loop_homotopic_avoiding hm γ
  have hv_ne_e0 : v.1 ≠ Pi.single 0 1 := by
    have h0 := havoid 0
    rw [γ₁.source, sun_one_mulVec_e0] at h0
    exact h0.symm
  let neg_v : PuncturedSphereC (m + 1) :=
    ⟨⟨-v.1, neg_mem_unitSphereC v.2⟩, fun h ↦ hv_ne_e0 (neg_inj.mp (congrArg Subtype.val h))⟩
  let S_v := suSection hm neg_v
  let P : SUNGroup (m + 1) := S_v⁻¹
  have hP_open : ∀ t : I, P * γ₁ t ∈ OpenNorth := fun t hbad ↦ by
    apply havoid t
    have hmul : (S_v * (P * γ₁ t)).1.1 *ᵥ Pi.single 0 1 = S_v.1.1 *ᵥ (-Pi.single 0 1) := by
      change (S_v.1.1 * (P * γ₁ t).1.1) *ᵥ Pi.single 0 1 = _
      rw [← Matrix.mulVec_mulVec, hbad]
    rw [mul_inv_cancel_left S_v (γ₁ t), Matrix.mulVec_neg, suSection_col0 hm neg_v] at hmul
    simpa [neg_v] using hmul
  have hP1 : P * 1 ∈ OpenNorth := by rw [← γ₁.source]; exact hP_open 0
  let p1_sub : OpenNorth := ⟨P * 1, hP1⟩
  let γ_sub : Path p1_sub p1_sub :=
    { toFun := fun t ↦ ⟨P * γ₁ t, hP_open t⟩
      continuous_toFun := (continuous_const.mul γ₁.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (P * ·) γ₁.source)
      target' := Subtype.ext (congrArg (P * ·) γ₁.target) }
  have hhom_sub : γ_sub.Homotopic (Path.refl p1_sub) :=
    SimplyConnectedSpace.paths_homotopic γ_sub (Path.refl p1_sub)
  obtain ⟨H_sub⟩ := hhom_sub
  refine hhom1.trans ⟨{
    toFun := fun q ↦ S_v * (H_sub q).1
    continuous_toFun := continuous_const.mul (continuous_subtype_val.comp H_sub.continuous)
    map_zero_left := fun t ↦ by
      change S_v * (H_sub (0, t)).1 = γ₁ t
      rw [congrArg Subtype.val (H_sub.apply_zero t)]
      exact mul_inv_cancel_left S_v (γ₁ t)
    map_one_left := fun t ↦ by
      change S_v * (H_sub (1, t)).1 = 1
      rw [H_sub.apply_one t]
      change S_v * (S_v⁻¹ * 1) = 1
      rw [mul_one, mul_inv_cancel]
    prop' := fun s t ht ↦ by
      rcases ht with rfl | ht1
      · change S_v * (H_sub (s, 0)).1 = γ₁ 0
        rw [congrArg Subtype.val (H_sub.source s)]
        change S_v * (S_v⁻¹ * 1) = γ₁ 0
        rw [mul_one, mul_inv_cancel, γ₁.source]
      · rw [Set.mem_singleton_iff] at ht1; subst ht1
        change S_v * (H_sub (s, 1)).1 = γ₁ 1
        rw [congrArg Subtype.val (H_sub.target s)]
        change S_v * (S_v⁻¹ * 1) = γ₁ 1
        rw [mul_one, mul_inv_cancel, γ₁.target] }⟩

/-- **`AT_SC2a` (`instSimplyConnectedSpaceSUNGroup`, `W = 0`):**
Every compact special unitary group `SUNGroup N` (`SU(N)`, for all `N : ℕ`, including `SU(2)` and
QCD `SU(3)`) is a Mathlib `SimplyConnectedSpace`. -/
instance instSimplyConnectedSpaceSUNGroup (N : ℕ) : SimplyConnectedSpace (SUNGroup N) := by
  induction N with
  | zero =>
      have _ : Subsingleton (SUNGroup 0) :=
        ⟨fun a b ↦ Subtype.ext (Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i))⟩
      exact SimplyConnectedSpace.ofContractible (SUNGroup 0)
  | succ n ih =>
      cases n with
      | zero =>
          have _ : Subsingleton (SUNGroup 1) := ⟨fun a b ↦ by
            apply Subtype.ext; apply Subtype.ext
            ext i j; fin_cases i; fin_cases j
            have ha : a.1.1.det = 1 := a.2
            have hb : b.1.1.det = 1 := b.2
            rw [Matrix.det_fin_one] at ha hb
            exact ha.trans hb.symm⟩
          exact SimplyConnectedSpace.ofContractible (SUNGroup 1)
      | succ k =>
          have _ : SimplyConnectedSpace (SUNGroup (k + 1)) := ih
          exact sun_simplyConnected_succ (Nat.succ_pos k)

/-- **`AT_SC1b` (`instSimplyConnectedSpaceSU2Group`, `W = 0`):**
`SU2Group` (`SU(2) ≃ₜ S³`) is a Mathlib `SimplyConnectedSpace`. -/
instance instSimplyConnectedSpaceSU2Group : SimplyConnectedSpace SU2Group := by
  let e : SU2Group ≃ₜ SUNGroup 2 :=
    { toFun := fun g ↦ ⟨g.1, g.2⟩
      invFun := fun g ↦ ⟨g.1, g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact e.toHomotopyEquiv.simplyConnectedSpace

private lemma sp1_symp_iff_det_eq_one (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) :
    Aᵀ * sympJ 1 * A = sympJ 1 ↔ A.det = 1 := by
  have hs0 : (sympEquiv 1).symm 0 = Sum.inl 0 :=
    (sympEquiv 1).symm_apply_eq.mpr (by ext; simp [sympEquiv, finSumFinEquiv])
  have hs1 : (sympEquiv 1).symm 1 = Sum.inr 0 :=
    (sympEquiv 1).symm_apply_eq.mpr (by ext; simp [sympEquiv, finSumFinEquiv])
  have hj00 : sympJ 1 0 0 = 0 := by simp [sympJ, hs0]
  have hj01 : sympJ 1 0 1 = 1 := by simp [sympJ, hs0, hs1]
  have hj10 : sympJ 1 1 0 = -1 := by simp [sympJ, hs0, hs1]
  have hj11 : sympJ 1 1 1 = 0 := by simp [sympJ, hs1]
  have hprod : Aᵀ * sympJ 1 * A = A.det • sympJ 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two,
        hj00, hj01, hj10, hj11] <;> ring
  rw [hprod]
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simpa [hj01] using h01
  · intro hd; rw [hd, one_smul]

/-- **`AT_SC1c` (`instSimplyConnectedSpaceSp1`, `W = 0`):**
`SpGroup 1` (`Sp(1) ≅ SU(2)`) is a Mathlib `SimplyConnectedSpace`. -/
instance instSimplyConnectedSpaceSp1 : SimplyConnectedSpace (SpGroup 1) := by
  let e : SpGroup 1 ≃ₜ SUNGroup 2 :=
    { toFun := fun g ↦ ⟨g.1, (sp1_symp_iff_det_eq_one g.1.1).mp g.2⟩
      invFun := fun g ↦ ⟨g.1, (sp1_symp_iff_det_eq_one g.1.1).mpr g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-!
## Section 3 (`AT_SC3` & `AT_SC2b`): Path-Homotopy Monodromy Obstruction & Quotient
Non-Simple-Connectivity
-/

section MonodromyAndSynthesis

open Aperanton.SimpleLieKillingCasimir4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.QuotientDatumLabelGuard4D Aperanton.PathHomotopyUniversalCover4D
open Aperanton.PeterWeylFiniteCenterCore Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.ExceptionalCompactLieGroups4D

private lemma exists_ne_one_of_ker_card_ge_two {G_cov G : Type*} [Group G_cov] [Group G]
    (π : G_cov →* G) (hcard : 2 ≤ Nat.card π.ker) :
    ∃ z : G_cov, z ≠ 1 ∧ π z = 1 := by
  by_contra hall
  push Not at hall
  have _ : Unique π.ker :=
    { default := 1
      uniq := fun k ↦ Subtype.ext (by
        by_contra hne
        exact hall k.1 hne k.2) }
  have h1 : Nat.card π.ker = 1 := Nat.card_unique
  omega

private lemma pathConnectedSpace_of_simpleLieGroup
    {G_cov : Type*} [Group G_cov] [TopologicalSpace G_cov] [IsTopologicalGroup G_cov]
    [CompactSpace G_cov] [T2Space G_cov] [SecondCountableTopology G_cov]
    [MeasurableSpace G_cov] [BorelSpace G_cov]
    (L_cov : IsCompactConnectedSimpleLieGroup G_cov) :
    PathConnectedSpace G_cov := by
  refine ⟨⟨1⟩, fun a b ↦ ?_⟩
  obtain ⟨xa, rfl⟩ := surjective_univProjOntoGroup L_cov a
  obtain ⟨xb, rfl⟩ := surjective_univProjOntoGroup L_cov b
  obtain ⟨p⟩ := PathConnectedSpace.joined xa xb
  exact ⟨p.map (continuous_univProjOntoGroup L_cov)⟩

private lemma exists_pos_dist_imp_mem {M : Type*} [MetricSpace M] [CompactSpace M]
    {Ω : Set (M × M)} (hΩ_open : IsOpen Ω) (hdiag : ∀ x : M, (x, x) ∈ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : M, dist x y < δ → (x, y) ∈ Ω := by
  by_cases hne : (Ωᶜ : Set (M × M)).Nonempty
  · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
      hΩ_open.isClosed_compl.isCompact.exists_isMinOn hne continuous_dist.continuousOn
    have hp₀_ne : p₀.1 ≠ p₀.2 := by
      rcases p₀ with ⟨x₀, y₀⟩
      intro heq
      dsimp at heq
      subst heq
      exact hp₀_mem (hdiag x₀)
    refine ⟨dist p₀.1 p₀.2, dist_pos.mpr hp₀_ne, fun x y hlt ↦ ?_⟩
    by_contra hnot
    have hle : dist p₀.1 p₀.2 ≤ dist x y := hp₀_min (show (x, y) ∈ Ωᶜ from hnot)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    exact ⟨1, zero_lt_one, fun x y _ ↦ hne ▸ Set.mem_univ (x, y)⟩

private def prefixProd {M : Type*} [Monoid M] (N : ℕ) (step : ∀ k : ℕ, k < N → M) :
    ∀ k : ℕ, k ≤ N → M
  | 0, _ => 1
  | k + 1, hk => prefixProd N step k (Nat.le_of_succ_le hk) * step k hk

@[simp] private lemma prefixProd_zero {M : Type*} [Monoid M] (N : ℕ)
    (step : ∀ k : ℕ, k < N → M) (h0 : 0 ≤ N) :
    prefixProd N step 0 h0 = 1 := rfl

@[simp] private lemma prefixProd_succ {M : Type*} [Monoid M] (N : ℕ)
    (step : ∀ k : ℕ, k < N → M) (k : ℕ) (hk : k + 1 ≤ N) :
    prefixProd N step (k + 1) hk =
      prefixProd N step k (Nat.le_of_succ_le hk) * step k hk := rfl

private lemma not_simplyConnectedSpace_of_finite_ker_cover
    {G G_cov : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group G_cov] [TopologicalSpace G_cov] [IsTopologicalGroup G_cov]
    [CompactSpace G_cov] [T2Space G_cov] [PathConnectedSpace G_cov]
    (π : G_cov →* G) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hfin_ker : (π.ker : Set G_cov).Finite)
    {z₀ : G_cov} (hz₀_ne : z₀ ≠ 1) (hz₀_ker : π z₀ = 1) :
    ¬ SimplyConnectedSpace G := by
  intro hsc
  let U₀ : Set G_cov := ((π.ker : Set G_cov) \ {1})ᶜ
  have hU₀_open : IsOpen U₀ := hfin_ker.sdiff.isClosed.isOpen_compl
  have h1_U₀ : (1 : G_cov) ∈ U₀ := fun ⟨_, hne⟩ ↦ hne rfl
  have hU₀_ker : ∀ k : G_cov, k ∈ U₀ → k ∈ π.ker → k = 1 := fun k hkU hkK ↦ by
    by_contra hne; exact hkU ⟨hkK, hne⟩
  have hm1_nhds : (fun p : G_cov × G_cov ↦ p.1⁻¹ * p.2) ⁻¹' U₀ ∈ 𝓝 ((1 : G_cov), (1 : G_cov)) :=
    (hU₀_open.preimage (continuous_fst.inv.mul continuous_snd)).mem_nhds (by simpa using h1_U₀)
  rw [nhds_prod_eq] at hm1_nhds
  obtain ⟨A₁, hA₁, A₂, hA₂, hA_sub⟩ := Filter.mem_prod_iff.mp hm1_nhds
  let U₁ : Set G_cov := interior (A₁ ∩ A₂)
  have hU₁_open : IsOpen U₁ := isOpen_interior
  have h1_U₁ : (1 : G_cov) ∈ U₁ := mem_interior_iff_mem_nhds.mpr (inter_mem hA₁ hA₂)
  have hU₁_eq : ∀ {x y : G_cov}, x ∈ U₁ → y ∈ U₁ → π x = π y → x = y := by
    intro x y hx hy hπxy
    have hxA : x ∈ A₁ := (interior_subset hx).1
    have hyA : y ∈ A₂ := (interior_subset hy).2
    have hmemU₀ : x⁻¹ * y ∈ U₀ := @hA_sub (x, y) ⟨hxA, hyA⟩
    have hker : x⁻¹ * y ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hπxy, inv_mul_cancel]
    exact inv_mul_eq_one.mp (hU₀_ker _ hmemU₀ hker)
  have hm2_nhds : (fun p : G_cov × G_cov ↦ p.1 * p.2) ⁻¹' U₁ ∈ 𝓝 ((1 : G_cov), (1 : G_cov)) :=
    (hU₁_open.preimage (continuous_fst.mul continuous_snd)).mem_nhds (by simpa using h1_U₁)
  rw [nhds_prod_eq] at hm2_nhds
  obtain ⟨B₁, hB₁, B₂, hB₂, hB_sub⟩ := Filter.mem_prod_iff.mp hm2_nhds
  let V : Set G_cov := interior (B₁ ∩ B₂) ∩ U₁
  have hV_open : IsOpen V := isOpen_interior.inter hU₁_open
  have h1_V : (1 : G_cov) ∈ V := ⟨mem_interior_iff_mem_nhds.mpr (inter_mem hB₁ hB₂), h1_U₁⟩
  have hV_uniq : ∀ {u₁ u₂ : G_cov}, u₁ ∈ V → u₂ ∈ V → π u₁ = π u₂ → u₁ = u₂ :=
    fun hu₁ hu₂ ↦ hU₁_eq hu₁.2 hu₂.2
  have hV_mul : ∀ {u₁ u₂ w : G_cov}, u₁ ∈ V → u₂ ∈ V → w ∈ V →
      π (u₁ * u₂) = π w → u₁ * u₂ = w := by
    intro u₁ u₂ w hu₁ hu₂ hw hπ
    have hprod_U₁ : u₁ * u₂ ∈ U₁ :=
      @hB_sub (u₁, u₂) ⟨(interior_subset hu₁.1).1, (interior_subset hu₂.1).2⟩
    exact hU₁_eq hprod_U₁ hw.2 hπ
  let K_bad : Set G_cov := ⋂ z ∈ hfin_ker.toFinset, (fun u : G_cov ↦ u * z) ⁻¹' (Vᶜ)
  have hK_closed : IsClosed K_bad :=
    isClosed_biInter fun z _ ↦ hV_open.isClosed_compl.preimage (continuous_id.mul continuous_const)
  let W : Set G := (π '' K_bad)ᶜ
  have hW_open : IsOpen W := (hK_closed.isCompact.image hπ_cont).isClosed.isOpen_compl
  have h1_W : (1 : G) ∈ W := by
    rintro ⟨u, huK, hu1⟩
    have hu_inv : u⁻¹ ∈ hfin_ker.toFinset := by
      rw [Set.Finite.mem_toFinset]
      change π u⁻¹ = 1
      rw [map_inv, hu1, inv_one]
    have hnotV : u * u⁻¹ ∈ Vᶜ := Set.mem_iInter₂.mp huK u⁻¹ hu_inv
    rw [mul_inv_cancel] at hnotV
    exact hnotV h1_V
  have hW_lift : ∀ g ∈ W, ∃ u : G_cov, u ∈ V ∧ π u = g := fun g hgW ↦ by
    obtain ⟨u₀, rfl⟩ := hπ_surj g
    have hu₀_notK : u₀ ∉ K_bad := fun huK ↦ hgW ⟨u₀, huK, rfl⟩
    simp only [K_bad, Set.mem_iInter, Set.Finite.mem_toFinset, Set.mem_preimage,
      Set.mem_compl_iff, not_forall, Classical.not_not] at hu₀_notK
    obtain ⟨z, hz_ker, huz_V⟩ := hu₀_notK
    have hz1 : π z = 1 := hz_ker
    exact ⟨u₀ * z, huz_V, by rw [map_mul, hz1, mul_one]⟩
  let liftW {g : G} (hg : g ∈ W) : G_cov := Classical.choose (hW_lift g hg)
  have liftW_mem : ∀ {g : G} (hg : g ∈ W), liftW hg ∈ V :=
    fun {g} hg ↦ (Classical.choose_spec (hW_lift g hg)).1
  have π_liftW : ∀ {g : G} (hg : g ∈ W), π (liftW hg) = g :=
    fun {g} hg ↦ (Classical.choose_spec (hW_lift g hg)).2
  have liftW_eq_of_V :
      ∀ {g : G} {u : G_cov} (hg : g ∈ W), u ∈ V → π u = g → liftW hg = u :=
    fun hg hu hπu ↦ hV_uniq (liftW_mem hg) hu ((π_liftW hg).trans hπu.symm)
  have liftW_mul : ∀ {g₁ g₂ : G} (hg₁ : g₁ ∈ W) (hg₂ : g₂ ∈ W) (hg₁₂ : g₁ * g₂ ∈ W),
      liftW hg₁ * liftW hg₂ = liftW hg₁₂ := fun hg₁ hg₂ hg₁₂ ↦
    hV_mul (liftW_mem hg₁) (liftW_mem hg₂) (liftW_mem hg₁₂)
      (by rw [map_mul, π_liftW hg₁, π_liftW hg₂, π_liftW hg₁₂])
  obtain ⟨γ_cov⟩ := PathConnectedSpace.joined (1 : G_cov) z₀
  let γ_base : Path (1 : G) 1 := (γ_cov.map hπ_cont).cast (map_one π).symm hz₀_ker.symm
  obtain ⟨H⟩ := (simply_connected_iff_loops_nullhomotopic.mp hsc).2 1 γ_base
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_pos_dist_imp_mem
    (Ω := {p : (I × I) × (I × I) | (H p.1)⁻¹ * H p.2 ∈ W})
    (hW_open.preimage (((H.continuous.comp continuous_fst).inv).mul
      (H.continuous.comp continuous_snd)))
    (fun q ↦ by change (H q)⁻¹ * H q ∈ W; rw [inv_mul_cancel]; exact h1_W)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_pos_dist_imp_mem
    (Ω := {p : I × I | (γ_cov p.1)⁻¹ * γ_cov p.2 ∈ V})
    (hV_open.preimage (((γ_cov.continuous.comp continuous_fst).inv).mul
      (γ_cov.continuous.comp continuous_snd)))
    (fun t ↦ by change (γ_cov t)⁻¹ * γ_cov t ∈ V; rw [inv_mul_cancel]; exact h1_V)
  set δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN1 : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0; simp at hN_gt; linarith [one_div_pos.mpr hδ_pos]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1N_lt : 1 / (N : ℝ) < δ := (div_lt_iff₀ hN_pos).mpr
    ((div_lt_iff₀ hδ_pos).mp hN_gt |>.trans_eq (mul_comm _ _))
  let ptI (k : ℕ) (hk : k ≤ N) : I :=
    ⟨(k : ℝ) / N, ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hk)⟩⟩
  have hptI_zero : ∀ h0 : 0 ≤ N, ptI 0 h0 = 0 := fun _ ↦ Subtype.ext (by simp [ptI])
  have hptI_N : ∀ hN : N ≤ N, ptI N hN = 1 :=
    fun _ ↦ Subtype.ext (by simp [ptI, div_self hN_pos.ne'])
  have hdist_ptI : ∀ {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N),
      |(a : ℝ) - b| ≤ 1 → dist (ptI a ha) (ptI b hb) ≤ 1 / (N : ℝ) := by
    intro a b ha hb hab
    change |(a : ℝ) / N - (b : ℝ) / N| ≤ 1 / (N : ℝ)
    rw [← sub_div, abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right hab hN_pos.le
  have hgrid_W : ∀ {j₁ j₂ k₁ k₂ : ℕ} (hj₁ : j₁ ≤ N) (hj₂ : j₂ ≤ N)
      (hk₁ : k₁ ≤ N) (hk₂ : k₂ ≤ N),
      |(j₁ : ℝ) - j₂| ≤ 1 → |(k₁ : ℝ) - k₂| ≤ 1 →
      (H (ptI j₁ hj₁, ptI k₁ hk₁))⁻¹ * H (ptI j₂ hj₂, ptI k₂ hk₂) ∈ W := by
    intro j₁ j₂ k₁ k₂ hj₁ hj₂ hk₁ hk₂ hj hk
    have hd : dist (ptI j₁ hj₁, ptI k₁ hk₁) (ptI j₂ hj₂, ptI k₂ hk₂) < δ₁ := by
      rw [Prod.dist_eq]
      exact (max_le (hdist_ptI hj₁ hj₂ hj) (hdist_ptI hk₁ hk₂ hk)).trans_lt
        (h1N_lt.trans_le (min_le_left _ _))
    exact hδ₁ _ _ hd
  have hstep_W : ∀ {j k : ℕ} (hj : j ≤ N) (hk : k + 1 ≤ N),
      (H (ptI j hj, ptI k (Nat.le_of_succ_le hk)))⁻¹ * H (ptI j hj, ptI (k + 1) hk) ∈ W :=
    fun hj hk ↦ hgrid_W hj hj (Nat.le_of_succ_le hk) hk (by simp) (by push_cast; norm_num)
  have hvert_W : ∀ {j k : ℕ} (hj : j + 1 ≤ N) (hk : k ≤ N),
      (H (ptI j (Nat.le_of_succ_le hj), ptI k hk))⁻¹ * H (ptI (j + 1) hj, ptI k hk) ∈ W :=
    fun hj hk ↦ hgrid_W (Nat.le_of_succ_le hj) hj hk hk (by push_cast; norm_num) (by simp)
  have hdiag_W : ∀ {j k : ℕ} (hj : j + 1 ≤ N) (hk : k + 1 ≤ N),
      (H (ptI j (Nat.le_of_succ_le hj), ptI k (Nat.le_of_succ_le hk)))⁻¹ *
        H (ptI (j + 1) hj, ptI (k + 1) hk) ∈ W :=
    fun hj hk ↦ hgrid_W (Nat.le_of_succ_le hj) hj (Nat.le_of_succ_le hk) hk
      (by push_cast; norm_num) (by push_cast; norm_num)
  let rowProd (j : ℕ) (hj : j ≤ N) (k : ℕ) (hk : k ≤ N) : G_cov :=
    prefixProd N (fun i hi ↦ liftW (hstep_W hj hi)) k hk
  have hrow0 : ∀ (k : ℕ) (hk : k ≤ N), rowProd 0 (Nat.zero_le N) k hk = γ_cov (ptI k hk) := by
    intro k
    induction k with
    | zero =>
        intro hk
        dsimp [rowProd]; rw [hptI_zero hk, γ_cov.source]
    | succ k ih =>
        intro hk
        dsimp only [rowProd] at ih ⊢
        rw [prefixProd_succ, ih (Nat.le_of_succ_le hk)]
        have hk' := Nat.le_of_succ_le hk
        have hcov_V : (γ_cov (ptI k hk'))⁻¹ * γ_cov (ptI (k + 1) hk) ∈ V := by
          have hd : dist (ptI k hk') (ptI (k + 1) hk) < δ₂ :=
            (hdist_ptI hk' hk (by push_cast; norm_num)).trans_lt
              (h1N_lt.trans_le (min_le_right _ _))
          exact hδ₂ _ _ hd
        have hπ_eq : π ((γ_cov (ptI k hk'))⁻¹ * γ_cov (ptI (k + 1) hk)) =
            (H (ptI 0 (Nat.zero_le N), ptI k hk'))⁻¹ *
              H (ptI 0 (Nat.zero_le N), ptI (k + 1) hk) := by
          rw [hptI_zero (Nat.zero_le N), H.apply_zero, H.apply_zero]
          change π _ = (π (γ_cov (ptI k hk')))⁻¹ * π (γ_cov (ptI (k + 1) hk))
          rw [map_mul, map_inv]
        rw [liftW_eq_of_V (hstep_W (Nat.zero_le N) hk) hcov_V hπ_eq, mul_inv_cancel_left]
  have hrow_step : ∀ (j : ℕ) (hj : j + 1 ≤ N) (k : ℕ) (hk : k ≤ N),
      rowProd j (Nat.le_of_succ_le hj) k hk * liftW (hvert_W hj hk) =
        rowProd (j + 1) hj k hk := by
    intro j hj k
    induction k with
    | zero =>
        intro hk
        dsimp only [rowProd]
        rw [prefixProd_zero, prefixProd_zero, one_mul]
        have h1 : (H (ptI j (Nat.le_of_succ_le hj), ptI 0 hk))⁻¹ *
            H (ptI (j + 1) hj, ptI 0 hk) = 1 := by
          rw [hptI_zero hk, H.source, H.source, inv_one, mul_one]
        exact liftW_eq_of_V (hvert_W hj hk) h1_V ((map_one π).trans h1.symm)
    | succ k ih =>
        intro hk
        have hk' := Nat.le_of_succ_le hk
        have hj' := Nat.le_of_succ_le hj
        dsimp only [rowProd] at ih ⊢
        rw [prefixProd_succ, prefixProd_succ]
        have hid1 : ((H (ptI j hj', ptI k hk'))⁻¹ * H (ptI j hj', ptI (k + 1) hk)) *
            ((H (ptI j hj', ptI (k + 1) hk))⁻¹ * H (ptI (j + 1) hj, ptI (k + 1) hk)) =
            (H (ptI j hj', ptI k hk'))⁻¹ * H (ptI (j + 1) hj, ptI (k + 1) hk) := by group
        have hid2 : ((H (ptI j hj', ptI k hk'))⁻¹ * H (ptI (j + 1) hj, ptI k hk')) *
            ((H (ptI (j + 1) hj, ptI k hk'))⁻¹ * H (ptI (j + 1) hj, ptI (k + 1) hk)) =
            (H (ptI j hj', ptI k hk'))⁻¹ * H (ptI (j + 1) hj, ptI (k + 1) hk) := by group
        have hsq1 : liftW (hstep_W hj' hk) * liftW (hvert_W hj hk) =
            liftW (hdiag_W hj hk) := by
          have hm := liftW_mul (hstep_W hj' hk) (hvert_W hj hk) (hid1.symm ▸ hdiag_W hj hk)
          exact hm.trans (liftW_eq_of_V (hid1.symm ▸ hdiag_W hj hk)
            (liftW_mem (hdiag_W hj hk)) ((π_liftW (hdiag_W hj hk)).trans hid1.symm))
        have hsq2 : liftW (hvert_W hj hk') * liftW (hstep_W hj hk) =
            liftW (hdiag_W hj hk) := by
          have hm := liftW_mul (hvert_W hj hk') (hstep_W hj hk) (hid2.symm ▸ hdiag_W hj hk)
          exact hm.trans (liftW_eq_of_V (hid2.symm ▸ hdiag_W hj hk)
            (liftW_mem (hdiag_W hj hk)) ((π_liftW (hdiag_W hj hk)).trans hid2.symm))
        calc prefixProd N (fun i hi ↦ liftW (hstep_W hj' hi)) k hk' *
              liftW (hstep_W hj' hk) * liftW (hvert_W hj hk)
            = prefixProd N (fun i hi ↦ liftW (hstep_W hj' hi)) k hk' *
                (liftW (hstep_W hj' hk) * liftW (hvert_W hj hk)) := mul_assoc _ _ _
          _ = prefixProd N (fun i hi ↦ liftW (hstep_W hj' hi)) k hk' *
                (liftW (hvert_W hj hk') * liftW (hstep_W hj hk)) := by rw [hsq1, ← hsq2]
          _ = (prefixProd N (fun i hi ↦ liftW (hstep_W hj' hi)) k hk' *
                liftW (hvert_W hj hk')) * liftW (hstep_W hj hk) := (mul_assoc _ _ _).symm
          _ = prefixProd N (fun i hi ↦ liftW (hstep_W hj hi)) k hk' *
                liftW (hstep_W hj hk) := by rw [ih hk']
  have hrow_all : ∀ (j : ℕ) (hj : j ≤ N),
      rowProd 0 (Nat.zero_le N) N le_rfl = rowProd j hj N le_rfl := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
        intro hj
        rw [ih (Nat.le_of_succ_le hj), ← hrow_step j hj N le_rfl]
        have htgt : (H (ptI j (Nat.le_of_succ_le hj), ptI N le_rfl))⁻¹ *
            H (ptI (j + 1) hj, ptI N le_rfl) = 1 := by
          rw [hptI_N le_rfl, H.target, H.target, inv_one, mul_one]
        rw [liftW_eq_of_V (hvert_W hj le_rfl) h1_V ((map_one π).trans htgt.symm), mul_one]
  have hrowN : ∀ (k : ℕ) (hk : k ≤ N), rowProd N le_rfl k hk = 1 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        dsimp only [rowProd] at ih ⊢
        rw [prefixProd_succ, ih (Nat.le_of_succ_le hk), one_mul]
        have htop : (H (ptI N le_rfl, ptI k (Nat.le_of_succ_le hk)))⁻¹ *
            H (ptI N le_rfl, ptI (k + 1) hk) = 1 := by
          rw [hptI_N le_rfl, H.apply_one, H.apply_one]
          change (1 : G)⁻¹ * 1 = 1
          rw [inv_one, mul_one]
        exact liftW_eq_of_V (hstep_W le_rfl hk) h1_V ((map_one π).trans htop.symm)
  have hz₀_eq_one : z₀ = 1 := by
    calc z₀ = γ_cov (ptI N le_rfl) := by rw [hptI_N le_rfl, γ_cov.target]
      _ = rowProd 0 (Nat.zero_le N) N le_rfl := (hrow0 N le_rfl).symm
      _ = rowProd N le_rfl N le_rfl := hrow_all N le_rfl
      _ = 1 := hrowN N le_rfl
  exact hz₀_ne hz₀_eq_one

/-- **`AT_SC3a` (`not_simplyConnectedSpace_of_nontrivial_centralCover`, `W = 0`):**
Any Hausdorff topological group `G` covered by a compact connected simple Lie group
`(G_cov, L_cov)` via a continuous surjective homomorphism `π : G_cov →* G` with central kernel
containing a non-identity element `z ≠ 1` satisfies `¬ SimplyConnectedSpace G`. -/
theorem not_simplyConnectedSpace_of_nontrivial_centralCover
    {G G_cov : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group G_cov] [TopologicalSpace G_cov] [IsTopologicalGroup G_cov]
    [CompactSpace G_cov] [T2Space G_cov] [SecondCountableTopology G_cov]
    [MeasurableSpace G_cov] [BorelSpace G_cov]
    (L_cov : IsCompactConnectedSimpleLieGroup G_cov)
    (π : G_cov →* G) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπ_cent : π.ker ≤ Subgroup.center G_cov)
    (hex_ker : ∃ z : G_cov, z ≠ 1 ∧ π z = 1) :
    ¬ SimplyConnectedSpace G := by
  have _ : PathConnectedSpace G_cov := pathConnectedSpace_of_simpleLieGroup L_cov
  obtain ⟨z₀, hz₀_ne, hz₀_ker⟩ := hex_ker
  exact not_simplyConnectedSpace_of_finite_ker_cover π hπ_cont hπ_surj
    (L_cov.hCenter_finite.subset hπ_cent) hz₀_ne hz₀_ker

/-- **`AT_SC3b` (`so3_not_simplyConnectedSpace_and_guard_refusal`):**
`SONGroup 3` (`SO(3)`) is NOT a Mathlib `SimplyConnectedSpace`, even though the relabelled datum
`so3Relabelled : IsCompactConnectedSimpleLieGroup (SONGroup 3)` of `QuotientDatumLabelGuard4D`
carries the label `so3Relabelled.quotientDatum.pi1Order = 1`. -/
theorem so3_not_simplyConnectedSpace_and_guard_refusal :
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
      so3Relabelled.quotientDatum.pi1Order = 1 := by
  refine ⟨?_, so3Relabelled_pi1Order⟩
  have hcard : 2 ≤ Nat.card su2ToSO3.ker := by
    rw [su2ToSO3_ker_eq_center, su2IsCompactConnectedSimpleLieGroup.hCenter_card]
    decide
  exact not_simplyConnectedSpace_of_nontrivial_centralCover su2IsCompactConnectedSimpleLieGroup
    su2ToSO3 continuous_su2ToSO3 surjective_su2ToSO3 su2ToSO3_ker_eq_center.le
    (exists_ne_one_of_ker_card_ge_two su2ToSO3 hcard)

/-- **`AT_SC3c` (`exceptional_adjoint_not_simplyConnectedSpace`, `W = 0`):**
Both centerless adjoint exceptional groups `E6AdCompactGroup` (`|π_1| = 3`) and `E7AdCompactGroup`
(`|π_1| = 2`) satisfy `¬ SimplyConnectedSpace`. -/
theorem exceptional_adjoint_not_simplyConnectedSpace :
    ¬ SimplyConnectedSpace E6AdCompactGroup ∧
      ¬ SimplyConnectedSpace E7AdCompactGroup := by
  refine ⟨?_, ?_⟩
  · have hcard : 2 ≤ Nat.card e6Cover.ker := by rw [e6Cover_ker_card]; decide
    exact not_simplyConnectedSpace_of_nontrivial_centralCover e6ScIsCompactConnectedSimpleLieGroup
      e6Cover e6Cover_continuous e6Cover_surjective e6Cover_ker_le_center
      (exists_ne_one_of_ker_card_ge_two e6Cover hcard)
  · have hcard : 2 ≤ Nat.card e7Cover.ker := by rw [e7Cover_ker_card]
    exact not_simplyConnectedSpace_of_nontrivial_centralCover e7ScIsCompactConnectedSimpleLieGroup
      e7Cover e7Cover_continuous e7Cover_surjective e7Cover_ker_le_center
      (exists_ne_one_of_ker_card_ge_two e7Cover hcard)

/-- **`AT_SC2b` (`sunQuot_simplyConnected_universalCover_and_ymExpect4D`):**
Unconditional topological universal covering for every type-`A_r` central quotient
`sunQuotCover r m : SUNGroup (r + 1) →* SUNQuotientGroup r m` (`1 ≤ r`, `2 ≤ m`, `m ∣ r + 1`):
`SUNGroup (r + 1)` is a Mathlib `SimplyConnectedSpace` (with all loops null-homotopic),
`SUNQuotientGroup r m` is NOT simply connected, `Nat.card (sunQuotCover r m).ker = m`, and 4D
`wilsonAction4D`, `linkHaar4D`, `wilsonPartition4D`, and `ymExpect4D` pull back identically along
`sunQuotCover r m`. -/
theorem sunQuot_simplyConnected_universalCover_and_ymExpect4D
    (r m : ℕ) (hr : 1 ≤ r) (hm2 : 2 ≤ m) (hmdvd : m ∣ r + 1) :
    let π := sunQuotCover r m
    let L_q := sunQuotIsCompactConnectedSimpleLieGroup r m hr hm2 hmdvd
    SimplyConnectedSpace (SUNGroup (r + 1)) ∧
      (∀ γ : Path (1 : SUNGroup (r + 1)) 1, Path.Homotopic γ (Path.refl 1)) ∧
      ¬ SimplyConnectedSpace (SUNQuotientGroup r m) ∧
      π.ker ≤ Subgroup.center (SUNGroup (r + 1)) ∧
      Nat.card π.ker = m ∧
      Measure.map π (probHaar (SUNGroup (r + 1))) = probHaar (SUNQuotientGroup r m) ∧
      (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ),
        (∀ U : Link4D N → SUNGroup (r + 1),
          wilsonAction4D L_q.carrier.wilsonPlaq β (fun e ↦ π (U e)) =
            wilsonAction4D (L_q.carrier.wilsonPlaq ∘ π) β U) ∧
        Measure.map (fun (U : Link4D N → SUNGroup (r + 1)) (e : Link4D N) ↦ π (U e))
            (linkHaar4D (SUNGroup (r + 1)) N) = linkHaar4D (SUNQuotientGroup r m) N ∧
        wilsonPartition4D (SUNGroup (r + 1)) (L_q.carrier.wilsonPlaq ∘ π) β N =
          wilsonPartition4D (SUNQuotientGroup r m) L_q.carrier.wilsonPlaq β N ∧
        ∀ (Obs : (Link4D N → SUNQuotientGroup r m) → ℝ), Continuous Obs →
          ymExpect4D (SUNGroup (r + 1)) (L_q.carrier.wilsonPlaq ∘ π) β N
              (fun U ↦ Obs (fun e ↦ π (U e))) =
            ymExpect4D (SUNQuotientGroup r m) L_q.carrier.wilsonPlaq β N Obs) := by
  let π := sunQuotCover r m
  let L_sc := sunIsCompactConnectedSimpleLieGroup (r + 1) (by omega)
  let L_q := sunQuotIsCompactConnectedSimpleLieGroup r m hr hm2 hmdvd
  have hπ_cont : Continuous π := continuous_quotient_mk'
  have hπ_surj : Function.Surjective π := QuotientGroup.mk_surjective
  have hker_closed : IsClosed (π.ker : Set (SUNGroup (r + 1))) :=
    isClosed_eq hπ_cont continuous_const
  have hker_cent : π.ker ≤ Subgroup.center (SUNGroup (r + 1)) := by
    rcases L_sc.hClosedNormal_dichotomy π.ker (MonoidHom.normal_ker π) hker_closed with htop | hle
    · exfalso
      obtain ⟨x, y, hxy⟩ := L_q.hAdjointSimple.exists_pair_ne
      obtain ⟨gx, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨gy, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨ux, rfl⟩ := hπ_surj gx
      obtain ⟨uy, rfl⟩ := hπ_surj gy
      have hux1 : π ux = 1 := MonoidHom.mem_ker.mp (by rw [htop]; trivial)
      have huy1 : π uy = 1 := MonoidHom.mem_ker.mp (by rw [htop]; trivial)
      exact hxy (by rw [hux1, huy1])
    · exact hle
  have hcov := simplyConnected_cover_of_cartanCover L_q L_sc π hπ_cont hπ_surj hker_cent rfl rfl
  have hcard_m : Nat.card π.ker = m := hcov.2.2.2.2.1
  have hnot_sc : ¬ SimplyConnectedSpace (SUNQuotientGroup r m) :=
    not_simplyConnectedSpace_of_nontrivial_centralCover L_sc π hπ_cont hπ_surj hker_cent
      (exists_ne_one_of_ker_card_ge_two π (by omega))
  refine ⟨inferInstance, hcov.1, hnot_sc, hker_cent, hcard_m, hcov.2.2.2.2.2,
    fun {N} _ β ↦ ?_⟩
  have hs_cont : Continuous L_q.carrier.wilsonPlaq := continuous_charPlaq _ L_q.carrier.rep
  have hp := cover_pullback_wilsonAction4D_and_ymExpect4D_local π hπ_cont hπ_surj N
    L_q.carrier.wilsonPlaq hs_cont β
  exact ⟨fun U ↦ (hp.1 U).1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

/-!
## Section 4 (`AT1`–`AT4` & `AT_SC3d`): Complete 20-Family Realization, Exclusions, & 4D Wilson
Bindings
-/

/-- Alias matching Section 9.3 (`K4`) for `exists_simplyConnected_universalCover_onto_group`. -/
alias exists_simplyConnected_universalCover_of_simple :=
  exists_simplyConnected_universalCover_onto_group

private lemma classical_or_exceptional (F : CompactSimpleGaugeFamily) :
    isClassicalFamily F = true ∨ IsExceptionalFamily F := by
  cases F <;> simp [isClassicalFamily, IsExceptionalFamily]

private lemma realize20_concrete_and_central_cover (F : CompactSimpleGaugeFamily) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F)
      (_ : FaithfulGaugeCarrier G_F F.faithfulRepDim)
      (G_alg : Type) (_ : Group G_alg) (_ : TopologicalSpace G_alg)
      (_ : IsTopologicalGroup G_alg) (_ : CompactSpace G_alg) (_ : T2Space G_alg)
      (_ : SecondCountableTopology G_alg) (_ : MeasurableSpace G_alg) (_ : BorelSpace G_alg)
      (L_alg : IsCompactConnectedSimpleLieGroup G_alg)
      (π_alg : G_alg →* G_F),
      L_F.quotientDatum = F.toCentralQuotientDatum ∧
      L_alg.quotientDatum.pi1Order = 1 ∧
      Continuous π_alg ∧
      Function.Surjective π_alg ∧
      π_alg.ker ≤ Subgroup.center G_alg ∧
      Nat.card π_alg.ker = F.pi1Order ∧
      Measure.map π_alg (probHaar G_alg) = probHaar G_F := by
  rcases classical_or_exceptional F with hclass | hexc
  · obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC_F,
      G_alg, iA1, iA2, iA3, iA4, iA5, iA6, iA7, iA8, L_alg, _, _, π_alg,
      hq, _, hpi1, hcont, hsurj, hcent, hcard, hhaar⟩ :=
      classical13_universal_cover_and_faithful_complete F hclass
    exact ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC_F,
      G_alg, iA1, iA2, iA3, iA4, iA5, iA6, iA7, iA8, L_alg, π_alg,
      hq, hpi1, hcont, hsurj, hcent, hcard, hhaar⟩
  · obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC0,
      G_alg, iA1, iA2, iA3, iA4, iA5, iA6, iA7, iA8, L_alg, _, π_alg,
      hcont, hsurj, hcent, hcard, hrep_eq, hq, hpi1, hhaar, _, _, _, _, _⟩ :=
      exceptional7_central_cover_and_plaquette_largeField F hexc
    let FC_F : FaithfulGaugeCarrier G_F F.faithfulRepDim :=
      Eq.mp (congrArg (@FaithfulGaugeCarrier G_F iG1 iG2) hrep_eq) FC0
    exact ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC_F,
      G_alg, iA1, iA2, iA3, iA4, iA5, iA6, iA7, iA8, L_alg, π_alg,
      hq, hpi1, hcont, hsurj, hcent, hcard, hhaar⟩

/-- **`AT_SC3d` (`all20_quotient_not_simplyConnectedSpace`):**
For every one of the `10` central-quotient constructors `F : CompactSimpleGaugeFamily` with
`2 ≤ F.pi1Order`, its concrete compact connected simple Lie group realization `(G_F, L_F)` satisfies
`¬ SimplyConnectedSpace G_F`. -/
theorem all20_quotient_not_simplyConnectedSpace
    (F : CompactSimpleGaugeFamily) (hquot : 2 ≤ F.pi1Order) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F)
      (_ : FaithfulGaugeCarrier G_F F.faithfulRepDim),
      L_F.quotientDatum = F.toCentralQuotientDatum ∧
      ¬ SimplyConnectedSpace G_F := by
  obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC_F,
    G_alg, iA1, iA2, iA3, iA4, iA5, iA6, iA7, iA8, L_alg, π_alg,
    hq, _, hcont, hsurj, hcent, hcard, _⟩ := realize20_concrete_and_central_cover F
  have h2 : 2 ≤ Nat.card π_alg.ker := by omega
  have hnot_sc : ¬ SimplyConnectedSpace G_F :=
    @not_simplyConnectedSpace_of_nontrivial_centralCover G_F G_alg
      iG1 iG2 iG3 iG5 iA1 iA2 iA3 iA4 iA5 iA6 iA7 iA8
      L_alg π_alg hcont hsurj hcent (exists_ne_one_of_ker_card_ge_two π_alg h2)
  exact ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC_F, hq, hnot_sc⟩

/-- **`AT3` (`su2Prod_not_compactConnectedSimpleLieGroup`):**
Two-sided semisimple product exclusion refusing `SU2Group × SU2Group`: its closed normal factor
`SU(2) × {1}` is neither `⊤` nor central. -/
theorem su2Prod_not_compactConnectedSimpleLieGroup :
    IsEmpty (IsCompactConnectedSimpleLieGroup (SU2Group × SU2Group)) := by
  refine ⟨fun L ↦ ?_⟩
  let e : SUNGroup 2 ≃* SU2Group :=
    { toFun := fun g ↦ ⟨g.1, g.2⟩
      invFun := fun g ↦ ⟨g.1, g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  obtain ⟨a₀, hne_all⟩ := not_forall.mp (sun_not_mul_comm (N := 2) (by decide))
  obtain ⟨b₀, hab_ne⟩ := not_forall.mp hne_all
  let g := e a₀
  let h := e b₀
  have hgh_ne : g * h ≠ h * g := fun heq ↦
    hab_ne (e.injective (by simpa only [map_mul] using heq))
  have hg_ne1 : g ≠ 1 := fun hg1 ↦ hgh_ne (by rw [hg1, one_mul, mul_one])
  let K₁ : Subgroup (SU2Group × SU2Group) := MonoidHom.ker (MonoidHom.snd SU2Group SU2Group)
  have hK₁_closed : IsClosed (K₁ : Set (SU2Group × SU2Group)) :=
    isClosed_eq continuous_snd continuous_const
  rcases L.hClosedNormal_dichotomy K₁ (MonoidHom.normal_ker _) hK₁_closed with htop | hleZ
  · have hmem : ((1 : SU2Group), g) ∈ K₁ := by rw [htop]; exact Subgroup.mem_top _
    exact hg_ne1 hmem
  · have hcen : (g, (1 : SU2Group)) ∈ Subgroup.center (SU2Group × SU2Group) :=
      hleZ (show (g, (1 : SU2Group)) ∈ K₁ from rfl)
    have hcomm := congrArg Prod.fst ((Subgroup.mem_center_iff.mp hcen) (h, 1))
    exact hgh_ne hcomm.symm

/-- **`AT1` (`every_compactSimpleGaugeFamily_realized`):**
Complete 20-family realization across all `13` classical and `7` exceptional constructors of
`CompactSimpleGaugeFamily`:
1. Concrete compact connected simple Lie group `(G_F, L_F)` with
   `L_F.quotientDatum = F.toCentralQuotientDatum`, faithful gauge carrier
   `FaithfulGaugeCarrier G_F F.faithfulRepDim`, and `2 ≤ F.pi1Order → ¬ SimplyConnectedSpace G_F`;
2. Concrete central cover `(G_alg, L_alg, π_alg : G_alg →* G_F)` with exact kernel order
   `Nat.card π_alg.ker = F.pi1Order`, `L_alg.quotientDatum.pi1Order = 1` (datum label), and
   `probHaar` pushforward;
3. Topological `[SimplyConnectedSpace]` universal covering group `(G_sc, L_sc, π : G_sc →* G_F)`
   with finite central kernel and `probHaar` pushforward;
4. Four-dimensional even-box `wilsonProb4D` single-plaquette large-field bound (`1 ≤ β`). -/
theorem every_compactSimpleGaugeFamily_realized (F : CompactSimpleGaugeFamily) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F)
      (_ : FaithfulGaugeCarrier G_F F.faithfulRepDim)
      (G_alg : Type) (_ : Group G_alg) (_ : TopologicalSpace G_alg)
      (_ : IsTopologicalGroup G_alg) (_ : CompactSpace G_alg) (_ : T2Space G_alg)
      (_ : SecondCountableTopology G_alg) (_ : MeasurableSpace G_alg) (_ : BorelSpace G_alg)
      (L_alg : IsCompactConnectedSimpleLieGroup G_alg)
      (π_alg : G_alg →* G_F)
      (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
      (_ : IsTopologicalGroup G_sc) (_ : CompactSpace G_sc) (_ : T2Space G_sc)
      (_ : SecondCountableTopology G_sc) (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
      (_ : SimplyConnectedSpace G_sc)
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      (π : G_sc →* G_F),
      L_F.quotientDatum = F.toCentralQuotientDatum ∧
      (2 ≤ F.pi1Order → ¬ SimplyConnectedSpace G_F) ∧
      L_alg.quotientDatum.pi1Order = 1 ∧
      Continuous π_alg ∧
      Function.Surjective π_alg ∧
      π_alg.ker ≤ Subgroup.center G_alg ∧
      Nat.card π_alg.ker = F.pi1Order ∧
      Measure.map π_alg (probHaar G_alg) = probHaar G_F ∧
      L_sc.quotientDatum.pi1Order = 1 ∧
      Continuous π ∧
      Function.Surjective π ∧
      π.ker ≤ Subgroup.center G_sc ∧
      (π.ker : Set G_sc).Finite ∧
      Measure.map π (probHaar G_sc) = probHaar G_F ∧
      ∃ C_rate : ℝ, 0 < C_rate ∧
        ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
        ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
          wilsonProb4D G_F L_F.carrier.wilsonPlaq β N
              {U | δ ≤ (L_F.repDim : ℝ) - L_F.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
            C_rate * β ^ (8 * simpleLieDim L_F) * Real.exp (-(β * δ)) := by
  obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC_F,
    G_alg, iA1, iA2, iA3, iA4, iA5, iA6, iA7, iA8, L_alg, π_alg,
    hq, hpi1_alg, hcont_alg, hsurj_alg, hcent_alg, hcard_alg, hhaar_alg⟩ :=
    realize20_concrete_and_central_cover F
  obtain ⟨G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, π,
    hpi1_sc, hcont_sc, hsurj_sc, hcent_sc, hfin_sc, hhaar_sc⟩ :=
    @exists_simplyConnected_universalCover_onto_group G_F iG1 iG2 iG3 iG4 iG5 iG6 iG7 iG8 L_F
  have hnot_sc : 2 ≤ F.pi1Order → ¬ @SimplyConnectedSpace G_F iG2 := fun h2 ↦
    @not_simplyConnectedSpace_of_nontrivial_centralCover G_F G_alg
      iG1 iG2 iG3 iG5 iA1 iA2 iA3 iA4 iA5 iA6 iA7 iA8
      L_alg π_alg hcont_alg hsurj_alg hcent_alg
      (exists_ne_one_of_ker_card_ge_two π_alg (by omega))
  exact ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC_F,
    G_alg, iA1, iA2, iA3, iA4, iA5, iA6, iA7, iA8, L_alg, π_alg,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, π,
    hq, hnot_sc, hpi1_alg, hcont_alg, hsurj_alg, hcent_alg, hcard_alg, hhaar_alg,
    hpi1_sc, hcont_sc, hsurj_sc, hcent_sc, hfin_sc, hhaar_sc,
    @simple_lie_plaquette_largeField_evenBox G_F iG1 iG2 iG3 iG4 iG5 iG6 iG7 iG8 L_F⟩

/-- **`AT2` (`all20_ymExpect4D_faithful_closedLoop_gauge_inv`):**
Across all `20` families `F : CompactSimpleGaugeFamily`, proves pointwise and 4D `ymExpect4D` gauge
invariance for every `closedLoopPolyCombo FC_F.rep` observable under `FC_F.wilsonPlaq`, even-box 4D
`wilsonProb4D` single-plaquette bound for `FC_F.wilsonPlaq`, and 4D `linkHaar4D`,
`wilsonPartition4D`, and `ymExpect4D` pullback onto the `[SimplyConnectedSpace]` universal cover
`G_sc`. -/
theorem all20_ymExpect4D_faithful_closedLoop_gauge_inv (F : CompactSimpleGaugeFamily) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F)
      (FC_F : FaithfulGaugeCarrier G_F F.faithfulRepDim)
      (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
      (_ : IsTopologicalGroup G_sc) (_ : CompactSpace G_sc) (_ : T2Space G_sc)
      (_ : SecondCountableTopology G_sc) (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
      (_ : SimplyConnectedSpace G_sc)
      (π : G_sc →* G_F),
      L_F.quotientDatum = F.toCentralQuotientDatum ∧
      Continuous π ∧
      Function.Surjective π ∧
      (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
        (poly : ClosedLoopPoly4D) (mix : List (ℝ × ClosedLoopPoly4D))
        (x : Site4D N) (g : Site4D N → G_F),
        (∀ U : Link4D N → G_F,
          closedLoopPolyCombo FC_F.rep poly mix x (gaugeTransform4D g U) =
            closedLoopPolyCombo FC_F.rep poly mix x U) ∧
        ymExpect4D G_F FC_F.wilsonPlaq β N
            (fun U ↦ closedLoopPolyCombo FC_F.rep poly mix x (gaugeTransform4D g U)) =
          ymExpect4D G_F FC_F.wilsonPlaq β N
            (fun U ↦ closedLoopPolyCombo FC_F.rep poly mix x U)) ∧
      (∃ C_rate : ℝ, 0 < C_rate ∧
        ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
        ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
          wilsonProb4D G_F FC_F.wilsonPlaq β N
              {U | δ ≤ (F.faithfulRepDim : ℝ) - FC_F.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
            C_rate * β ^ (8 * Module.finrank ℝ FC_F.lieAlg) * Real.exp (-(β * δ))) ∧
      (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ),
        Measure.map (fun (U : Link4D N → G_sc) (e : Link4D N) ↦ π (U e))
            (linkHaar4D G_sc N) = linkHaar4D G_F N ∧
        wilsonPartition4D G_sc (FC_F.wilsonPlaq ∘ π) β N =
          wilsonPartition4D G_F FC_F.wilsonPlaq β N ∧
        ∀ (Obs : (Link4D N → G_F) → ℝ), Continuous Obs →
          ymExpect4D G_sc (FC_F.wilsonPlaq ∘ π) β N (fun U ↦ Obs (fun e ↦ π (U e))) =
            ymExpect4D G_F FC_F.wilsonPlaq β N Obs) := by
  obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC_F,
    _, _, _, _, _, _, _, _, _, _, _, hq, _, _, _, _, _, _⟩ :=
    realize20_concrete_and_central_cover F
  obtain ⟨G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, _, π,
    _, hcont_sc, hsurj_sc, _, _, _⟩ :=
    @exists_simplyConnected_universalCover_onto_group G_F iG1 iG2 iG3 iG4 iG5 iG6 iG7 iG8 L_F
  let _ := iG1; let _ := iG2; let _ := iG3; let _ := iG4
  let _ := iG5; let _ := iG6; let _ := iG7; let _ := iG8
  let _ := iS1; let _ := iS2; let _ := iS3; let _ := iS4
  let _ := iS5; let _ := iS6; let _ := iS7; let _ := iS8; let _ := iS9
  refine ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC_F,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, π,
    hq, hcont_sc, hsurj_sc, ?_,
    faithfulGaugeCarrier_plaquette_largeField_evenBox FC_F, ?_⟩
  · intro N _ β poly mix x g
    exact ⟨fun U ↦ closedLoopPolyCombo_gauge_inv FC_F.rep poly mix x g U,
      ymExpect4D_gauge_invariant (G := G_F) (charPlaq_conj G_F FC_F.rep) β N
        (fun U ↦ closedLoopPolyCombo FC_F.rep poly mix x U) g⟩
  · intro N _ β
    have hp := cover_pullback_wilsonAction4D_and_ymExpect4D_local π hcont_sc hsurj_sc N
      FC_F.wilsonPlaq (continuous_charPlaq G_F FC_F.rep) β
    exact ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

/-- **`AT4` (`simplyConnected_cartanCover_ker_card_and_ymExpect4D`):**
For any `[SimplyConnectedSpace G_alg]` central cover `p : G_alg →* G` with matching root datum
`L_alg.quotientDatum.root = L.quotientDatum.root` and `L_alg.quotientDatum.pi1Order = 1`, proves
loop null-homotopy on `G_alg`, `Nat.card p.ker = L.quotientDatum.pi1Order`, and 4D `wilsonAction4D`,
`linkHaar4D`, `wilsonPartition4D`, and `ymExpect4D` pullback along `p`. -/
theorem simplyConnected_cartanCover_ker_card_and_ymExpect4D
    {G G_alg : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [Group G_alg] [TopologicalSpace G_alg] [IsTopologicalGroup G_alg]
    [CompactSpace G_alg] [T2Space G_alg] [SecondCountableTopology G_alg]
    [MeasurableSpace G_alg] [BorelSpace G_alg] [SimplyConnectedSpace G_alg]
    (L : IsCompactConnectedSimpleLieGroup G)
    (L_alg : IsCompactConnectedSimpleLieGroup G_alg)
    (p : G_alg →* G) (hp_cont : Continuous p) (hp_surj : Function.Surjective p)
    (hp_cent : p.ker ≤ Subgroup.center G_alg)
    (hroot : L_alg.quotientDatum.root = L.quotientDatum.root)
    (hpi1 : L_alg.quotientDatum.pi1Order = 1) :
    (∀ γ : Path (1 : G_alg) 1, Path.Homotopic γ (Path.refl 1)) ∧
      Nat.card p.ker = L.quotientDatum.pi1Order ∧
      Measure.map p (probHaar G_alg) = probHaar G ∧
      (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ), Continuous s → ∀ (β : ℝ),
        (∀ U : Link4D N → G_alg,
          wilsonAction4D s β (fun e ↦ p (U e)) = wilsonAction4D (s ∘ p) β U) ∧
        Measure.map (fun (U : Link4D N → G_alg) (e : Link4D N) ↦ p (U e))
            (linkHaar4D G_alg N) = linkHaar4D G N ∧
        wilsonPartition4D G_alg (s ∘ p) β N = wilsonPartition4D G s β N ∧
        ∀ (Obs : (Link4D N → G) → ℝ), Continuous Obs →
          ymExpect4D G_alg (s ∘ p) β N (fun U ↦ Obs (fun e ↦ p (U e))) =
            ymExpect4D G s β N Obs) := by
  have hc := simplyConnected_cover_of_cartanCover L L_alg p hp_cont hp_surj hp_cent hroot hpi1
  refine ⟨hc.1, hc.2.2.2.2.1, hc.2.2.2.2.2, fun {N} _ s hs β ↦ ?_⟩
  have hp := cover_pullback_wilsonAction4D_and_ymExpect4D_local p hp_cont hp_surj N s hs β
  exact ⟨fun U ↦ (hp.1 U).1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

end MonodromyAndSynthesis

end

end Aperanton.AllTwentySimpleFamiliesComplete4D
