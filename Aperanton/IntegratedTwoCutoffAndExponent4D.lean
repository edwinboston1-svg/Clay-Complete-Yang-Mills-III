/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
import Aperanton.EvenBoxPlaquetteChessboard4D
import Aperanton.TwoLoopRescaledSchedule4D
import Aperanton.UniqueCauchyLimitAndFlow4D

/-!
# 4D Gauge Integrated Two-Cutoff Comparison (`prop:integrated-comparison`), Arbitrary-Even
Seam-RP Chessboard Rarity, and the 4D `θ < 3 / 2` Exponent Transfer
(`Aperanton.IntegratedTwoCutoffAndExponent4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`,
Section 42 (`ITCE`, `ITCE1`–`ITCE4`, pre-code stake `f7988dd8f9`).

`W = 0` on classical inclusion-exclusion on finite polymer covers, Kotecký–Preiss
exponential-product bounds, Fröhlich–Simon–Spencer maximizing-array chessboard inequalities
for arbitrary even side `2 n`, and the `d`-dimensional exponent trade-off `θ < 1 + κ / d`
(`Reading Log §§53.4–53.5, 53.19`).
Zero proof holes, zero custom postulates, zero kernel-bypass evaluators,
zero direct `Mathlib.*` imports.

## What this file holds

* **`ITCE1` (`restrictedMandatoryCovers4D`, `restrictedMandatoryCoverSum4D`,
  `mandatoryCoverSum_diff_eq`, `restrictedMandatoryCoverSum_inclExcl`,
  `integrated_signed_mandatoryCover_diff_le`, `integrated_twoCutoff_logPartition_diff_le`):**
  Exact finite-set binomial difference and inclusion-exclusion recursion on
  `mandatoryCovers4D` / `mandatoryCoverSum4D` (`FQMC3`) allowing arbitrarily signed polymer
  weights `w, w̃` with **no logarithm of any signed sum**; strong-induction covering-forest
  integrated bound `(1 / Z₀) ∫ e^{X U} |Ξ_{w̃}(D U) - Ξ_w(D U)| ∂(linkHaar4D G N) ≤
  exp(∑_γ d_γ e^{2 s(γ)}) - 1`; and two-cutoff `|log Z₂ - log Z₁|` and bulk-scalar-canceling
  swap-defect comparison `|Δ₂ - Δ₁| ≤ C_H M_term⁴ δ_K`.
* **`ITCE2` (`seamRP_chessboard_1d_even_le`, `seamRP_chessboard_4d_even_le`,
  `seamRP_chessboard_exp_rarity_le`, `excision_bound_of_replacement_energy_gain`):**
  Unconditional maximizing-run chessboard inequality for arbitrary even period `2 n` (`n ≥ 1`,
  not restricted to powers of `2`), its 4D iteration across all four axes of an even 4-torus,
  seam-RP exponential-moment bad-region rarity `μ{J ⊆ D̂} ≤ exp(-σ_H |J|)`, and the
  `linkHaar4D G N` rough-region replacement excision bridge feeding `ITCE1`.
* **`ITCE3` (`fourDim_exponent_threshold_exists_rho`,
  `fourDim_traceSmallBox_transfers_swapDefect_to_hcold`,
  `unique_continuum_limit_of_integrated_twoCutoff_and_hcold`):**
  Exact `d`-dimensional threshold `θ < 1 + κ / d` and 4D specialization
  `θ < 1 + (2 - υ) / 4 < 3 / 2`; 4D `prop:trace-small-box` transfer of `swapDefect4D ≤ 1 / 80`
  from one a priori mixing length `X_K ≲ 2^{θ K}` + two-cutoff comparison to every finer cutoff
  `N ≥ K₀` at one fixed physical coarse side `M₀` (`hcold` of `GSC4a`); and direct weld into
  `UniqueCauchyLimitAndFlow4D.symanzik_ir_unique_continuum_limit`.
* **`ITCE4` (`integratedTwoCutoff_exponent_and_signedCover_foils`):**
  Sharp borderline `θ = 3 / 2` (and general `θ = 1 + κ / d`) obstruction, signed mandatory-cover
  zero-crossing foil on `cube4 2` (`Ξ_{w̃}({0}) = 0`, refusing pointwise `log`), and concrete
  `SU2Group` `linkHaar4D SU2Group (cube4 2)` Wilson Boltzmann realization of `ITCE1`.

## What this file does not prove

* **Seam-RP kernel scope (`Law 51`):** `ITCE2` (`seamRP_chessboard_*`) applies ONLY to genuinely
  seam-RP-preserving positive densities (such as bare Wilson `wilsonBoltzmann4D` or an `L = 3`
  symmetric unitary-mixture block kernel `K_mix` with constant denominator `Z(a)`). It does NOT
  invoke seam-RP on `L = 2` `stapledBlockKer`, whose asymmetric `2X` block center breaks both
  site-seam and link-seam reflection symmetry.
* **Rough-region filling & open walls (`Law 51`):** On `Q ≠ 0` Lüscher-admissible boundaries,
  constructing the small-field interior cap for `ITCE2d` requires non-radial minimal-action /
  Yang–Mills-cooled filling rather than naive spanning-tree radial cones. This module does **not**
  prove the nonlinear `m`-step mandatory-cover RG closure (`thm:rg-step`), the non-abelian 4D
  rough-cluster filling lemma with `π₃(G) = ℤ` instanton obstructions, or an a priori 4D mixing
  length `X(β) ≤ ξ_true(β)^θ` with `θ < 3 / 2` (`(UNB)` / `52.8(1)–(2)`). `(UNB)`, `52.8(2)`,
  `52.8(3)`, and `CLAY_STATEMENT_4D` remain `OPEN`.
-/

set_option autoImplicit false

namespace Aperanton.IntegratedTwoCutoffAndExponent4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecCellReflection4D Aperanton.ContinuumO4Restoration4D
open Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.UniqueCauchyLimitAndFlow4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D

noncomputable section

/-!
## Section 1 (`ITCE1`): Exact Signed Mandatory-Cover Difference, Inclusion-Exclusion Forest Bound,
and Integrated Two-Cutoff Partition Comparison
-/

section IntegratedMandatoryCover

private lemma mem_mandatoryCovers4D_iff {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {D : Finset (Site4D N)} {𝒞 : Finset (Finset (Site4D N))} :
    𝒞 ∈ mandatoryCovers4D N D ↔
      (∀ γ ∈ 𝒞, (γ ∩ D).Nonempty) ∧
      (∀ γ₁ ∈ 𝒞, ∀ γ₂ ∈ 𝒞, γ₁ ≠ γ₂ → Disjoint γ₁ γ₂) ∧
      D ⊆ 𝒞.biUnion id := by
  classical
  have heq : mandatoryCovers4D N D =
      Finset.univ.filter (fun 𝒞' : Finset (Finset (Site4D N)) ↦
        (∀ γ ∈ 𝒞', (γ ∩ D).Nonempty) ∧
        (∀ γ₁ ∈ 𝒞', ∀ γ₂ ∈ 𝒞', γ₁ ≠ γ₂ → Disjoint γ₁ γ₂) ∧
        D ⊆ 𝒞'.biUnion id) := by
    unfold mandatoryCovers4D
    exact Finset.filter_congr_decidable Finset.univ _ _
  rw [heq, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ 𝒞)

/-- **`ITCE1a` (`restrictedMandatoryCovers4D`):**
    Mandatory polymer covers of `D` whose polymers are all disjoint from the excluded region `S`. -/
def restrictedMandatoryCovers4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (D S : Finset (Site4D N)) : Finset (Finset (Finset (Site4D N))) :=
  open scoped Classical in
  (mandatoryCovers4D N D).filter fun 𝒞 ↦ ∀ γ ∈ 𝒞, Disjoint γ S

/-- **`ITCE1b` (`restrictedMandatoryCoverSum4D`):**
    Restricted mandatory-cover sum `Ξ_w^{out(S)}(D) = ∑_{𝒞 ∈ MC(D), ∀ γ ∈ 𝒞, Disjoint γ S} ∏ w γ`.
    Signed weights `w` are allowed with no logarithm taken. -/
def restrictedMandatoryCoverSum4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (D S : Finset (Site4D N)) (w : Finset (Site4D N) → ℝ) : ℝ :=
  ∑ 𝒞 ∈ restrictedMandatoryCovers4D N D S, ∏ γ ∈ 𝒞, w γ

private lemma mem_restrictedMandatoryCovers4D_iff {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {D S : Finset (Site4D N)} {𝒞 : Finset (Finset (Site4D N))} :
    𝒞 ∈ restrictedMandatoryCovers4D N D S ↔
      𝒞 ∈ mandatoryCovers4D N D ∧ ∀ γ ∈ 𝒞, Disjoint γ S := by
  classical
  unfold restrictedMandatoryCovers4D
  exact Finset.mem_filter

private lemma restrictedMandatoryCovers4D_empty_S {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (D : Finset (Site4D N)) :
    restrictedMandatoryCovers4D N D ∅ = mandatoryCovers4D N D := by
  ext 𝒞
  rw [mem_restrictedMandatoryCovers4D_iff]
  simp

private lemma prod_add_sub_prod {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ) :
    (∏ a ∈ s, (f a + g a)) - (∏ a ∈ s, f a) =
      ∑ t ∈ s.powerset.erase ∅, (∏ a ∈ t, g a) * (∏ a ∈ s \ t, f a) := by
  have h1 : ∏ a ∈ s, (f a + g a) =
      ∑ t ∈ s.powerset, (∏ a ∈ t, g a) * (∏ a ∈ s \ t, f a) := by
    have hcomm : (∏ a ∈ s, (f a + g a)) = ∏ a ∈ s, (g a + f a) :=
      Finset.prod_congr rfl fun a _ ↦ add_comm (f a) (g a)
    rw [hcomm, Finset.prod_add]
  rw [h1]
  have hemp : (∅ : Finset α) ∈ s.powerset := Finset.empty_mem_powerset s
  rw [← Finset.add_sum_erase s.powerset
    (fun t ↦ (∏ a ∈ t, g a) * (∏ a ∈ s \ t, f a)) hemp]
  simp

private lemma powerset_alt_indicator {α : Type*} [DecidableEq α] (T : Finset α) :
    (∑ B ∈ T.powerset, (-1 : ℝ) ^ B.card) = if T = ∅ then 1 else 0 := by
  have hprod : (∑ B ∈ T.powerset, (-1 : ℝ) ^ B.card) = ∏ _a ∈ T, ((-1 : ℝ) + 1) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    simp [Finset.prod_const]
  rw [hprod]
  by_cases hT : T = ∅
  · subst hT; simp
  · simp only [hT, ↓reduceIte]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    exact Finset.prod_eq_zero ha (by ring)

/-- **`ITCE1c` (`mandatoryCoverSum_diff_eq`):**
    Exact finite-set binomial difference identity for two arbitrarily signed mandatory-cover
    weight functions `w, w' : Finset (Site4D N) → ℝ`:
    `Ξ_{w'}(D) - Ξ_w(D) = ∑_{A ≠ ∅, pw-disj, seeded in D} (∏_{γ ∈ A} (w' γ - w γ)) *
      Ξ_w^{out(⋃ A)}(D \ ⋃ A)`. -/
theorem mandatoryCoverSum_diff_eq
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (D : Finset (Site4D N))
    (w w' : Finset (Site4D N) → ℝ) :
    mandatoryCoverSum4D N D w' - mandatoryCoverSum4D N D w =
      open scoped Classical in
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Finset (Site4D N)) ↦
          A.Nonempty ∧
          (∀ γ ∈ A, (γ ∩ D).Nonempty) ∧
          (∀ γ₁ ∈ A, ∀ γ₂ ∈ A, γ₁ ≠ γ₂ → Disjoint γ₁ γ₂)),
        (∏ γ ∈ A, (w' γ - w γ)) *
          restrictedMandatoryCoverSum4D N (D \ A.biUnion id) (A.biUnion id) w := by
  classical
  unfold mandatoryCoverSum4D restrictedMandatoryCoverSum4D
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ 𝒞 ∈ mandatoryCovers4D N D,
      (∏ γ ∈ 𝒞, w' γ) - (∏ γ ∈ 𝒞, w γ) =
        ∑ A ∈ 𝒞.powerset.erase ∅, (∏ γ ∈ A, (w' γ - w γ)) * (∏ γ ∈ 𝒞 \ A, w γ) := fun 𝒞 _ ↦ by
    have heq : (∏ γ ∈ 𝒞, w' γ) = ∏ γ ∈ 𝒞, (w γ + (w' γ - w γ)) :=
      Finset.prod_congr rfl fun γ _ ↦ by ring
    rw [heq, prod_add_sub_prod]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p ↦ ⟨p.2, p.1 \ p.2⟩)
    (fun q ↦ ⟨q.1 ∪ q.2, q.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨h𝒞, hAne, hAsub⟩ := hp
    obtain ⟨hseed, hdisj, hcov⟩ := mem_mandatoryCovers4D_iff.mp h𝒞
    have hA_ne : p.2.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAne
    refine ⟨⟨hA_ne, fun γ hγ ↦ hseed γ (hAsub hγ),
      fun γ₁ h₁ γ₂ h₂ hne ↦ hdisj γ₁ (hAsub h₁) γ₂ (hAsub h₂) hne⟩, ?_⟩
    rw [mem_restrictedMandatoryCovers4D_iff, mem_mandatoryCovers4D_iff]
    have hdisj_rem : ∀ γ ∈ p.1 \ p.2, Disjoint γ (p.2.biUnion id) := by
      intro γ hγ
      rw [Finset.mem_sdiff] at hγ
      rw [Finset.disjoint_biUnion_right]
      intro β hβ
      exact hdisj γ hγ.1 β (hAsub hβ) (fun heq ↦ hγ.2 (heq ▸ hβ))
    refine ⟨⟨fun γ hγ ↦ ?_, fun γ₁ h₁ γ₂ h₂ hne ↦
      hdisj γ₁ (Finset.sdiff_subset h₁) γ₂ (Finset.sdiff_subset h₂) hne, ?_⟩, hdisj_rem⟩
    · obtain ⟨x, hx⟩ := hseed γ (Finset.sdiff_subset hγ)
      obtain ⟨hxγ, hxD⟩ := Finset.mem_inter.mp hx
      refine ⟨x, Finset.mem_inter.mpr ⟨hxγ, Finset.mem_sdiff.mpr ⟨hxD, ?_⟩⟩⟩
      exact Finset.disjoint_left.mp (hdisj_rem γ hγ) hxγ
    · intro x hx
      obtain ⟨hxD, hxnot⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨γ, hγ𝒞, hxγ⟩ := Finset.mem_biUnion.mp (hcov hxD)
      have hγ_notA : γ ∉ p.2 := fun hγA ↦ hxnot (Finset.mem_biUnion.mpr ⟨γ, hγA, hxγ⟩)
      exact Finset.mem_biUnion.mpr ⟨γ, Finset.mem_sdiff.mpr ⟨hγ𝒞, hγ_notA⟩, hxγ⟩
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Finset.mem_powerset] at hq ⊢
    obtain ⟨⟨hAne, hAseed, hAdisj⟩, hrest⟩ := hq
    rw [mem_restrictedMandatoryCovers4D_iff, mem_mandatoryCovers4D_iff] at hrest
    obtain ⟨⟨hRseed, hRdisj, hRcov⟩, hRdisjA⟩ := hrest
    refine ⟨?_, hAne.ne_empty, Finset.subset_union_left⟩
    rw [mem_mandatoryCovers4D_iff]
    refine ⟨fun γ hγ ↦ ?_, fun γ₁ h₁ γ₂ h₂ hne ↦ ?_, fun x hxD ↦ ?_⟩
    · rcases Finset.mem_union.mp hγ with hA | hR
      · exact hAseed γ hA
      · obtain ⟨x, hx⟩ := hRseed γ hR
        obtain ⟨hxγ, hxD⟩ := Finset.mem_inter.mp hx
        exact ⟨x, Finset.mem_inter.mpr ⟨hxγ, (Finset.mem_sdiff.mp hxD).1⟩⟩
    · rcases Finset.mem_union.mp h₁ with h₁A | h₁R <;>
        rcases Finset.mem_union.mp h₂ with h₂A | h₂R
      · exact hAdisj γ₁ h₁A γ₂ h₂A hne
      · have hd := hRdisjA γ₂ h₂R
        rw [Finset.disjoint_biUnion_right] at hd
        exact (hd γ₁ h₁A).symm
      · have hd := hRdisjA γ₁ h₁R
        rw [Finset.disjoint_biUnion_right] at hd
        exact hd γ₂ h₂A
      · exact hRdisj γ₁ h₁R γ₂ h₂R hne
    · by_cases hxA : x ∈ q.1.biUnion id
      · obtain ⟨γ, hγA, hxγ⟩ := Finset.mem_biUnion.mp hxA
        exact Finset.mem_biUnion.mpr ⟨γ, Finset.mem_union_left _ hγA, hxγ⟩
      · obtain ⟨γ, hγR, hxγ⟩ := Finset.mem_biUnion.mp (hRcov (Finset.mem_sdiff.mpr ⟨hxD, hxA⟩))
        exact Finset.mem_biUnion.mpr ⟨γ, Finset.mem_union_right _ hγR, hxγ⟩
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powerset] at hp
    exact Sigma.ext (Finset.union_sdiff_of_subset hp.2.2) (heq_of_eq rfl)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [mem_restrictedMandatoryCovers4D_iff, mem_mandatoryCovers4D_iff] at hq
    have hdisj_q : Disjoint q.1 q.2 := by
      rw [Finset.disjoint_left]
      intro γ hγ₁ hγ₂
      obtain ⟨x, hx⟩ := hq.2.1.1 γ hγ₂
      have hx_sdiff := (Finset.mem_inter.mp hx).2
      have hx_γ := (Finset.mem_inter.mp hx).1
      exact (Finset.mem_sdiff.mp hx_sdiff).2 (Finset.mem_biUnion.mpr ⟨γ, hγ₁, hx_γ⟩)
    exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hdisj_q))
  · intro p _
    rfl

/-- **`ITCE1d` (`restrictedMandatoryCoverSum_inclExcl`):**
    Exact inclusion-exclusion recursion expressing `Ξ_w^{out(S)}(D)` as the unrestricted sum
    `Ξ_w(D)` plus an alternating sum over nonempty pairwise-disjoint families `B` whose polymers
    all meet BOTH `D` and `S` (strictly reducing `D.card`). -/
theorem restrictedMandatoryCoverSum_inclExcl
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (D S : Finset (Site4D N))
    (w : Finset (Site4D N) → ℝ) :
    restrictedMandatoryCoverSum4D N D S w =
      open scoped Classical in
      mandatoryCoverSum4D N D w +
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Finset (Site4D N)) ↦
            B.Nonempty ∧
            (∀ β ∈ B, (β ∩ D).Nonempty ∧ ¬ Disjoint β S) ∧
            (∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → Disjoint β₁ β₂)),
          (-1 : ℝ) ^ B.card * (∏ β ∈ B, w β) *
            restrictedMandatoryCoverSum4D N (D \ B.biUnion id) (B.biUnion id) w := by
  classical
  have h1 : restrictedMandatoryCoverSum4D N D S w =
      ∑ 𝒞 ∈ mandatoryCovers4D N D,
        (∑ B ∈ (𝒞.filter fun γ ↦ ¬ Disjoint γ S).powerset, (-1 : ℝ) ^ B.card) *
          (∏ γ ∈ 𝒞, w γ) := by
    unfold restrictedMandatoryCoverSum4D restrictedMandatoryCovers4D
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun 𝒞 _ ↦ ?_
    rw [powerset_alt_indicator]
    split_ifs with h1 h2 h2
    · exact (one_mul _).symm
    · exfalso
      exact h2 (Finset.filter_eq_empty_iff.mpr fun γ hγ hnot ↦ hnot (h1 γ hγ))
    · exfalso
      apply h1
      intro γ hγ
      by_contra hnot
      exact Finset.filter_eq_empty_iff.mp h2 hγ hnot
    · exact (zero_mul _).symm
  rw [h1]
  have hsplit : ∀ 𝒞 ∈ mandatoryCovers4D N D,
      (∑ B ∈ (𝒞.filter fun γ ↦ ¬ Disjoint γ S).powerset, (-1 : ℝ) ^ B.card) *
          (∏ γ ∈ 𝒞, w γ) =
        (∏ γ ∈ 𝒞, w γ) +
          ∑ B ∈ (𝒞.filter fun γ ↦ ¬ Disjoint γ S).powerset.erase ∅,
            (-1 : ℝ) ^ B.card * (∏ β ∈ B, w β) * (∏ γ ∈ 𝒞 \ B, w γ) := fun 𝒞 _ ↦ by
    have hemp : (∅ : Finset (Finset (Site4D N))) ∈
        (𝒞.filter fun γ ↦ ¬ Disjoint γ S).powerset := Finset.empty_mem_powerset _
    rw [← Finset.add_sum_erase _ (fun B ↦ (-1 : ℝ) ^ B.card) hemp]
    simp only [Finset.card_empty, pow_zero, add_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hBsub : B ⊆ 𝒞 :=
      (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hB)).trans (Finset.filter_subset _ _)
    rw [mul_assoc, ← Finset.prod_sdiff hBsub, mul_comm (∏ γ ∈ 𝒞 \ B, w γ)]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  unfold mandatoryCoverSum4D restrictedMandatoryCoverSum4D
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p ↦ ⟨p.2, p.1 \ p.2⟩)
    (fun q ↦ ⟨q.1 ∪ q.2, q.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨h𝒞, hBne, hBsub_f⟩ := hp
    have hBsub : p.2 ⊆ p.1 := fun β hβ ↦ (Finset.mem_filter.mp (hBsub_f hβ)).1
    have hBtouch : ∀ β ∈ p.2, ¬ Disjoint β S := fun β hβ ↦ (Finset.mem_filter.mp (hBsub_f hβ)).2
    obtain ⟨hseed, hdisj, hcov⟩ := mem_mandatoryCovers4D_iff.mp h𝒞
    refine ⟨⟨Finset.nonempty_iff_ne_empty.mpr hBne,
      fun β hβ ↦ ⟨hseed β (hBsub hβ), hBtouch β hβ⟩,
      fun β₁ h₁ β₂ h₂ hne ↦ hdisj β₁ (hBsub h₁) β₂ (hBsub h₂) hne⟩, ?_⟩
    rw [mem_restrictedMandatoryCovers4D_iff, mem_mandatoryCovers4D_iff]
    have hdisj_rem : ∀ γ ∈ p.1 \ p.2, Disjoint γ (p.2.biUnion id) := by
      intro γ hγ
      rw [Finset.mem_sdiff] at hγ
      rw [Finset.disjoint_biUnion_right]
      intro β hβ
      exact hdisj γ hγ.1 β (hBsub hβ) (fun heq ↦ hγ.2 (heq ▸ hβ))
    refine ⟨⟨fun γ hγ ↦ ?_, fun γ₁ h₁ γ₂ h₂ hne ↦
      hdisj γ₁ (Finset.sdiff_subset h₁) γ₂ (Finset.sdiff_subset h₂) hne, ?_⟩, hdisj_rem⟩
    · obtain ⟨x, hx⟩ := hseed γ (Finset.sdiff_subset hγ)
      obtain ⟨hxγ, hxD⟩ := Finset.mem_inter.mp hx
      refine ⟨x, Finset.mem_inter.mpr ⟨hxγ, Finset.mem_sdiff.mpr ⟨hxD, ?_⟩⟩⟩
      exact Finset.disjoint_left.mp (hdisj_rem γ hγ) hxγ
    · intro x hx
      obtain ⟨hxD, hxnot⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨γ, hγ𝒞, hxγ⟩ := Finset.mem_biUnion.mp (hcov hxD)
      have hγ_notB : γ ∉ p.2 := fun hγB ↦ hxnot (Finset.mem_biUnion.mpr ⟨γ, hγB, hxγ⟩)
      exact Finset.mem_biUnion.mpr ⟨γ, Finset.mem_sdiff.mpr ⟨hγ𝒞, hγ_notB⟩, hxγ⟩
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Finset.mem_powerset] at hq ⊢
    obtain ⟨⟨hBne, hBseed, hBdisj⟩, hrest⟩ := hq
    rw [mem_restrictedMandatoryCovers4D_iff, mem_mandatoryCovers4D_iff] at hrest
    obtain ⟨⟨hRseed, hRdisj, hRcov⟩, hRdisjB⟩ := hrest
    refine ⟨?_, hBne.ne_empty, fun β hβ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hβ, (hBseed β hβ).2⟩⟩
    rw [mem_mandatoryCovers4D_iff]
    refine ⟨fun γ hγ ↦ ?_, fun γ₁ h₁ γ₂ h₂ hne ↦ ?_, fun x hxD ↦ ?_⟩
    · rcases Finset.mem_union.mp hγ with hB | hR
      · exact (hBseed γ hB).1
      · obtain ⟨x, hx⟩ := hRseed γ hR
        obtain ⟨hxγ, hxD⟩ := Finset.mem_inter.mp hx
        exact ⟨x, Finset.mem_inter.mpr ⟨hxγ, (Finset.mem_sdiff.mp hxD).1⟩⟩
    · rcases Finset.mem_union.mp h₁ with h₁B | h₁R <;>
        rcases Finset.mem_union.mp h₂ with h₂B | h₂R
      · exact hBdisj γ₁ h₁B γ₂ h₂B hne
      · have hd := hRdisjB γ₂ h₂R
        rw [Finset.disjoint_biUnion_right] at hd
        exact (hd γ₁ h₁B).symm
      · have hd := hRdisjB γ₁ h₁R
        rw [Finset.disjoint_biUnion_right] at hd
        exact hd γ₂ h₂B
      · exact hRdisj γ₁ h₁R γ₂ h₂R hne
    · by_cases hxB : x ∈ q.1.biUnion id
      · obtain ⟨γ, hγB, hxγ⟩ := Finset.mem_biUnion.mp hxB
        exact Finset.mem_biUnion.mpr ⟨γ, Finset.mem_union_left _ hγB, hxγ⟩
      · obtain ⟨γ, hγR, hxγ⟩ := Finset.mem_biUnion.mp (hRcov (Finset.mem_sdiff.mpr ⟨hxD, hxB⟩))
        exact Finset.mem_biUnion.mpr ⟨γ, Finset.mem_union_right _ hγR, hxγ⟩
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powerset] at hp
    have hBsub : p.2 ⊆ p.1 := fun β hβ ↦ (Finset.mem_filter.mp (hp.2.2 hβ)).1
    exact Sigma.ext (Finset.union_sdiff_of_subset hBsub) (heq_of_eq rfl)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [mem_restrictedMandatoryCovers4D_iff, mem_mandatoryCovers4D_iff] at hq
    have hdisj_q : Disjoint q.1 q.2 := by
      rw [Finset.disjoint_left]
      intro γ hγ₁ hγ₂
      obtain ⟨x, hx⟩ := hq.2.1.1 γ hγ₂
      have hx_sdiff := (Finset.mem_inter.mp hx).2
      have hx_γ := (Finset.mem_inter.mp hx).1
      exact (Finset.mem_sdiff.mp hx_sdiff).2 (Finset.mem_biUnion.mpr ⟨γ, hγ₁, hx_γ⟩)
    exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hdisj_q))
  · intro p _
    rfl

private lemma sum_powerset_prod_le_exp {α : Type*} (T : Finset α)
    (a : α → ℝ) (ha : ∀ x ∈ T, 0 ≤ a x) :
    (∑ B ∈ T.powerset, ∏ x ∈ B, a x) ≤ Real.exp (∑ x ∈ T, a x) := by
  classical
  have h1 : (∑ B ∈ T.powerset, ∏ x ∈ B, a x) = ∏ x ∈ T, (a x + 1) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun B _ ↦ by simp
  rw [h1, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun x hx ↦ by linarith [ha x hx]) fun x _ ↦ Real.add_one_le_exp (a x)

private lemma subadditive_biUnion_le {α : Type*} [DecidableEq α]
    (s : Finset α → ℝ) (hs0 : s ∅ = 0) (hs_sub : ∀ A B, s (A ∪ B) ≤ s A + s B)
    (F : Finset (Finset α)) :
    s (F.biUnion id) ≤ ∑ γ ∈ F, s γ := by
  induction F using Finset.induction_on with
  | empty => simp [hs0]
  | insert a F ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (hs_sub a (F.biUnion id)).trans (add_le_add le_rfl ih)

private lemma measurable_comp_finsetVal {Ω : Type*} [MeasurableSpace Ω]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (D : Ω → Finset (Site4D N)) (hD : ∀ a : Finset (Site4D N), MeasurableSet {u | D u = a})
    (f : Finset (Site4D N) → Ω → ℝ) (hf : ∀ a, Measurable (f a)) :
    Measurable (fun u ↦ f (D u) u) := by
  have heq : (fun u ↦ f (D u) u) =
      fun u ↦ ∑ a : Finset (Site4D N), ({v | D v = a}).indicator (f a) u := funext fun u ↦ by
    rw [Finset.sum_eq_single (D u)]
    · simp [Set.indicator_of_mem]
    · intro b _ hne
      exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun a _ ↦ (hf a).indicator (hD a)

private lemma integrable_exp_mul_restrictedCover
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {X : (Link4D N → G) → ℝ} (hX_meas : Measurable X)
    (hX_int : Integrable (fun U ↦ Real.exp (X U)) (linkHaar4D G N))
    {D : (Link4D N → G) → Finset (Site4D N)}
    (hD_meas : ∀ D₀ : Finset (Site4D N), MeasurableSet {U | D U = D₀})
    {w : Finset (Site4D N) → (Link4D N → G) → ℝ}
    (hw_meas : ∀ γ, Measurable (w γ))
    {b : Finset (Site4D N) → ℝ} (hb_nn : ∀ γ, 0 ≤ b γ) (hw_bd : ∀ γ U, |w γ U| ≤ b γ)
    (R S : Finset (Site4D N)) :
    Integrable (fun U ↦ Real.exp (X U) *
      |restrictedMandatoryCoverSum4D N (D U \ R) S (fun γ ↦ w γ U)|) (linkHaar4D G N) := by
  let M_cap : ℝ := ∑ 𝒞 : Finset (Finset (Site4D N)), ∏ γ ∈ 𝒞, b γ
  have hmeas_sum : Measurable (fun U ↦
      restrictedMandatoryCoverSum4D N (D U \ R) S (fun γ ↦ w γ U)) := by
    refine measurable_comp_finsetVal D hD_meas
      (fun D₀ U ↦ restrictedMandatoryCoverSum4D N (D₀ \ R) S (fun γ ↦ w γ U)) fun D₀ ↦ ?_
    unfold restrictedMandatoryCoverSum4D
    exact Finset.measurable_sum _ fun 𝒞 _ ↦ Finset.measurable_prod _ fun γ _ ↦ hw_meas γ
  have hmeas : Measurable (fun U ↦ Real.exp (X U) *
      |restrictedMandatoryCoverSum4D N (D U \ R) S (fun γ ↦ w γ U)|) :=
    (Real.measurable_exp.comp hX_meas).mul hmeas_sum.abs
  refine (hX_int.const_mul M_cap).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs, mul_comm M_cap]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  unfold restrictedMandatoryCoverSum4D
  calc |∑ 𝒞 ∈ restrictedMandatoryCovers4D N (D U \ R) S, ∏ γ ∈ 𝒞, w γ U|
      ≤ ∑ 𝒞 ∈ restrictedMandatoryCovers4D N (D U \ R) S, ∏ γ ∈ 𝒞, |w γ U| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun 𝒞 _ ↦ Finset.abs_prod _ _)
    _ ≤ ∑ 𝒞 ∈ restrictedMandatoryCovers4D N (D U \ R) S, ∏ γ ∈ 𝒞, b γ :=
        Finset.sum_le_sum fun 𝒞 _ ↦
          Finset.prod_le_prod₀ (fun γ _ ↦ abs_nonneg _) fun γ _ ↦ hw_bd γ U
    _ ≤ M_cap := Finset.sum_le_univ_sum_of_nonneg fun 𝒞 ↦
        Finset.prod_nonneg fun γ _ ↦ hb_nn γ

private lemma restrictedCover_forest_ind_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {X : (Link4D N → G) → ℝ} (hX_meas : Measurable X)
    (hX_int : Integrable (fun U ↦ Real.exp (X U)) (linkHaar4D G N))
    {D : (Link4D N → G) → Finset (Site4D N)}
    (hD_meas : ∀ D₀ : Finset (Site4D N), MeasurableSet {U | D U = D₀})
    {w : Finset (Site4D N) → (Link4D N → G) → ℝ}
    (hw_meas : ∀ γ, Measurable (w γ))
    {b : Finset (Site4D N) → ℝ} (hb_nn : ∀ γ, 0 ≤ b γ) (hw_bd : ∀ γ U, |w γ U| ≤ b γ)
    {s : Finset (Site4D N) → ℝ} (hs0 : s ∅ = 0)
    (hs_sub : ∀ A B, s (A ∪ B) ≤ s A + s B)
    {Z₀ : ℝ} (hZ₀ : 0 < Z₀)
    (hexc : ∀ R : Finset (Site4D N),
      (∫ U, Real.exp (X U) * |mandatoryCoverSum4D N (D U \ R) (fun γ ↦ w γ U)|
        ∂(linkHaar4D G N)) / Z₀ ≤ Real.exp (s R))
    (hkp : ∀ S : Finset (Site4D N),
      (∑ β ∈ Finset.univ.filter (fun β : Finset (Site4D N) ↦ ¬ Disjoint β S),
        b β * Real.exp (2 * s β)) ≤ s S) :
    ∀ (k : ℕ) (R S : Finset (Site4D N)),
      S ⊆ R → (Finset.univ : Finset (Site4D N)).card - R.card ≤ k →
      (∫ U, Real.exp (X U) * |restrictedMandatoryCoverSum4D N (D U \ R) S (fun γ ↦ w γ U)|
        ∂(linkHaar4D G N)) / Z₀ ≤ Real.exp (s R + s S) := by
  classical
  intro k
  induction k with
  | zero =>
      intro R S hSR hcard0
      have hRuniv : R = Finset.univ := by
        have hle : R.card ≤ (Finset.univ : Finset (Site4D N)).card :=
          Finset.card_le_univ R
        have hge : (Finset.univ : Finset (Site4D N)).card ≤ R.card := by omega
        exact Finset.eq_univ_of_card R (le_antisymm hle hge)
      have hpt : ∀ U, |restrictedMandatoryCoverSum4D N (D U \ R) S (fun γ ↦ w γ U)| =
          |mandatoryCoverSum4D N (D U \ R) (fun γ ↦ w γ U)| := fun U ↦ by
        have hemp : D U \ R = ∅ := by rw [hRuniv]; ext x; simp
        rw [hemp]
        have hmc : restrictedMandatoryCovers4D N ∅ S = {∅} := by
          ext 𝒞
          rw [mem_restrictedMandatoryCovers4D_iff,
            (mandatoryCover_empty_and_disjoint_split N ∅ 0 (fun _ ↦ 0)).1, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun h ↦
            ⟨h, fun γ hγ ↦ by rw [h] at hγ; exact (Finset.notMem_empty γ hγ).elim⟩⟩
        rw [restrictedMandatoryCoverSum4D, hmc, Finset.sum_singleton, Finset.prod_empty,
          (mandatoryCover_empty_and_disjoint_split N ∅ 0 (fun γ ↦ w γ U)).2.1]
      simp_rw [hpt]
      have hss_nn : 0 ≤ s S := (Finset.sum_nonneg fun β _ ↦
        mul_nonneg (hb_nn β) (Real.exp_pos _).le).trans (hkp S)
      exact (hexc R).trans (Real.exp_le_exp.mpr (by linarith))
  | succ k ih =>
      intro R S hSR hcard
      let T_S : Finset (Finset (Site4D N)) :=
        Finset.univ.filter fun β ↦ ¬ Disjoint β S
      let Fam : Finset (Finset (Finset (Site4D N))) :=
        T_S.powerset.filter fun B ↦ B.Nonempty ∧ ∀ β ∈ B, ¬ β ⊆ R
      have hpt : ∀ U : Link4D N → G,
          Real.exp (X U) * |restrictedMandatoryCoverSum4D N (D U \ R) S (fun γ ↦ w γ U)| ≤
            Real.exp (X U) * |mandatoryCoverSum4D N (D U \ R) (fun γ ↦ w γ U)| +
              ∑ B ∈ Fam, (∏ β ∈ B, b β) *
                (Real.exp (X U) * |restrictedMandatoryCoverSum4D N (D U \ (R ∪ B.biUnion id))
                  (B.biUnion id) (fun γ ↦ w γ U)|) := fun U ↦ by
        rw [restrictedMandatoryCoverSum_inclExcl N (D U \ R) S (fun γ ↦ w γ U)]
        let FamU : Finset (Finset (Finset (Site4D N))) :=
          Finset.univ.filter fun B : Finset (Finset (Site4D N)) ↦
            B.Nonempty ∧
            (∀ β ∈ B, (β ∩ (D U \ R)).Nonempty ∧ ¬ Disjoint β S) ∧
            (∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → Disjoint β₁ β₂)
        have hsub : FamU ⊆ Fam := by
          intro B hB
          obtain ⟨hBne, hBseed, _⟩ := (Finset.mem_filter.mp hB).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun β hβ ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hBseed β hβ).2⟩, hBne, fun β hβ hsubR ↦ ?_⟩
          obtain ⟨x, hx⟩ := (hBseed β hβ).1
          obtain ⟨hxβ, hxsdiff⟩ := Finset.mem_inter.mp hx
          exact (Finset.mem_sdiff.mp hxsdiff).2 (hsubR hxβ)
        have hsum_le : |∑ B ∈ FamU, (-1 : ℝ) ^ B.card * (∏ β ∈ B, w β U) *
              restrictedMandatoryCoverSum4D N ((D U \ R) \ B.biUnion id)
                (B.biUnion id) (fun γ ↦ w γ U)| ≤
            ∑ B ∈ Fam, (∏ β ∈ B, b β) *
              |restrictedMandatoryCoverSum4D N (D U \ (R ∪ B.biUnion id))
                (B.biUnion id) (fun γ ↦ w γ U)| := by
          calc |∑ B ∈ FamU, (-1 : ℝ) ^ B.card * (∏ β ∈ B, w β U) *
                  restrictedMandatoryCoverSum4D N ((D U \ R) \ B.biUnion id)
                    (B.biUnion id) (fun γ ↦ w γ U)|
              ≤ ∑ B ∈ FamU, |(-1 : ℝ) ^ B.card * (∏ β ∈ B, w β U) *
                  restrictedMandatoryCoverSum4D N ((D U \ R) \ B.biUnion id)
                    (B.biUnion id) (fun γ ↦ w γ U)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ B ∈ FamU, (∏ β ∈ B, b β) *
                  |restrictedMandatoryCoverSum4D N (D U \ (R ∪ B.biUnion id))
                    (B.biUnion id) (fun γ ↦ w γ U)| := by
                refine Finset.sum_le_sum fun B _ ↦ ?_
                have hsdiff : (D U \ R) \ B.biUnion id = D U \ (R ∪ B.biUnion id) := by
                  ext x; simp [and_assoc, not_or]
                rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  Finset.abs_prod, hsdiff]
                exact mul_le_mul_of_nonneg_right
                  (Finset.prod_le_prod₀ (fun β _ ↦ abs_nonneg _) fun β _ ↦ hw_bd β U)
                  (abs_nonneg _)
            _ ≤ ∑ B ∈ Fam, (∏ β ∈ B, b β) *
                  |restrictedMandatoryCoverSum4D N (D U \ (R ∪ B.biUnion id))
                    (B.biUnion id) (fun γ ↦ w γ U)| :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun B _ _ ↦
                  mul_nonneg (Finset.prod_nonneg fun β _ ↦ hb_nn β) (abs_nonneg _)
        change Real.exp (X U) *
            |(mandatoryCoverSum4D N (D U \ R) fun γ ↦ w γ U) +
              ∑ B ∈ FamU, (-1 : ℝ) ^ B.card * (∏ β ∈ B, w β U) *
                restrictedMandatoryCoverSum4D N ((D U \ R) \ B.biUnion id)
                  (B.biUnion id) (fun γ ↦ w γ U)| ≤ _
        have htri := (abs_add_le (mandatoryCoverSum4D N (D U \ R) fun γ ↦ w γ U) _).trans
          (add_le_add le_rfl hsum_le)
        have hmul := mul_le_mul_of_nonneg_left htri (Real.exp_pos (X U)).le
        rw [mul_add, Finset.mul_sum] at hmul
        refine hmul.trans_eq ?_
        congr 1
        refine Finset.sum_congr rfl fun B _ ↦ by ring
      have hint_lhs := integrable_exp_mul_restrictedCover hX_meas hX_int hD_meas hw_meas hb_nn
        hw_bd R S
      have hint_base : Integrable (fun U ↦
          Real.exp (X U) * |mandatoryCoverSum4D N (D U \ R) (fun γ ↦ w γ U)|) (linkHaar4D G N) := by
        have heq : (fun U ↦ Real.exp (X U) *
              |mandatoryCoverSum4D N (D U \ R) (fun γ ↦ w γ U)|) =
            fun U ↦ Real.exp (X U) *
              |restrictedMandatoryCoverSum4D N (D U \ R) ∅ (fun γ ↦ w γ U)| := funext fun U ↦ by
          unfold restrictedMandatoryCoverSum4D mandatoryCoverSum4D
          rw [restrictedMandatoryCovers4D_empty_S]
        rw [heq]
        exact integrable_exp_mul_restrictedCover hX_meas hX_int hD_meas hw_meas hb_nn hw_bd R ∅
      have hint_term : ∀ B ∈ Fam, Integrable (fun U ↦
          (∏ β ∈ B, b β) * (Real.exp (X U) *
            |restrictedMandatoryCoverSum4D N (D U \ (R ∪ B.biUnion id))
              (B.biUnion id) (fun γ ↦ w γ U)|)) (linkHaar4D G N) := fun B _ ↦
        (integrable_exp_mul_restrictedCover hX_meas hX_int hD_meas hw_meas hb_nn hw_bd
          (R ∪ B.biUnion id) (B.biUnion id)).const_mul _
      have hint_sum : Integrable (fun U ↦ ∑ B ∈ Fam,
          (∏ β ∈ B, b β) * (Real.exp (X U) *
            |restrictedMandatoryCoverSum4D N (D U \ (R ∪ B.biUnion id))
              (B.biUnion id) (fun γ ↦ w γ U)|)) (linkHaar4D G N) :=
        integrable_finsetSum Fam hint_term
      have hint_rhs : Integrable (fun U ↦
          Real.exp (X U) * |mandatoryCoverSum4D N (D U \ R) (fun γ ↦ w γ U)| +
            ∑ B ∈ Fam, (∏ β ∈ B, b β) * (Real.exp (X U) *
              |restrictedMandatoryCoverSum4D N (D U \ (R ∪ B.biUnion id))
                (B.biUnion id) (fun γ ↦ w γ U)|)) (linkHaar4D G N) :=
        hint_base.add hint_sum
      have hmono := integral_mono hint_lhs hint_rhs hpt
      rw [integral_add hint_base hint_sum, integral_finsetSum Fam hint_term] at hmono
      simp_rw [integral_const_mul] at hmono
      have hdiv := div_le_div_of_nonneg_right hmono hZ₀.le
      rw [add_div, Finset.sum_div] at hdiv
      have hsum_ih : (∑ B ∈ Fam, (∏ β ∈ B, b β) *
            (∫ U, Real.exp (X U) * |restrictedMandatoryCoverSum4D N (D U \ (R ∪ B.biUnion id))
              (B.biUnion id) (fun γ ↦ w γ U)| ∂(linkHaar4D G N)) / Z₀) ≤
          Real.exp (s R) * ∑ B ∈ T_S.powerset.erase ∅,
            ∏ β ∈ B, (b β * Real.exp (2 * s β)) := by
        have hstep : ∀ B ∈ Fam,
            (∏ β ∈ B, b β) * (∫ U, Real.exp (X U) *
              |restrictedMandatoryCoverSum4D N (D U \ (R ∪ B.biUnion id))
                (B.biUnion id) (fun γ ↦ w γ U)| ∂(linkHaar4D G N)) / Z₀ ≤
            Real.exp (s R) * ∏ β ∈ B, (b β * Real.exp (2 * s β)) := fun B hB ↦ by
          obtain ⟨hBpow, hBne, hBnotR⟩ := Finset.mem_filter.mp hB
          obtain ⟨β₀, hβ₀B⟩ := hBne
          have hnot_sub : ¬ β₀ ⊆ R := hBnotR β₀ hβ₀B
          rw [Finset.not_subset] at hnot_sub
          obtain ⟨x₀, hx₀β₀, hx₀R⟩ := hnot_sub
          have hlt_card : R.card < (R ∪ B.biUnion id).card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_union_left, fun heq ↦ hx₀R ?_⟩)
            rw [heq]
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨β₀, hβ₀B, hx₀β₀⟩)
          have hih := ih (R ∪ B.biUnion id) (B.biUnion id) Finset.subset_union_right (by omega)
          rw [mul_div_assoc]
          have hb_prod_nn : 0 ≤ ∏ β ∈ B, b β := Finset.prod_nonneg fun β _ ↦ hb_nn β
          have hm := mul_le_mul_of_nonneg_left hih hb_prod_nn
          have hs_le : s (R ∪ B.biUnion id) + s (B.biUnion id) ≤
              s R + ∑ β ∈ B, (2 * s β) := by
            have h1 := hs_sub R (B.biUnion id)
            have h2 := subadditive_biUnion_le s hs0 hs_sub B
            rw [← Finset.mul_sum]
            linarith
          have hexp_le : Real.exp (s (R ∪ B.biUnion id) + s (B.biUnion id)) ≤
              Real.exp (s R) * ∏ β ∈ B, Real.exp (2 * s β) := by
            rw [← Real.exp_sum, ← Real.exp_add]
            exact Real.exp_le_exp.mpr hs_le
          refine hm.trans ((mul_le_mul_of_nonneg_left hexp_le hb_prod_nn).trans_eq ?_)
          rw [Finset.prod_mul_distrib]; ring
        have hsub2 : Fam ⊆ T_S.powerset.erase ∅ := fun B hB ↦ by
          obtain ⟨hBpow, hBne, _⟩ := Finset.mem_filter.mp hB
          exact Finset.mem_erase.mpr ⟨hBne.ne_empty, hBpow⟩
        rw [Finset.mul_sum]
        exact (Finset.sum_le_sum hstep).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun B _ _ ↦
            mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun β _ ↦
              mul_nonneg (hb_nn β) (Real.exp_pos _).le))
      have hpow_le : 1 + ∑ B ∈ T_S.powerset.erase ∅, ∏ β ∈ B, (b β * Real.exp (2 * s β)) ≤
          Real.exp (s S) := by
        have hemp : (∅ : Finset (Finset (Site4D N))) ∈ T_S.powerset :=
          Finset.empty_mem_powerset T_S
        have h1 : 1 + ∑ B ∈ T_S.powerset.erase ∅, ∏ β ∈ B, (b β * Real.exp (2 * s β)) =
            ∑ B ∈ T_S.powerset, ∏ β ∈ B, (b β * Real.exp (2 * s β)) := by
          rw [← Finset.add_sum_erase T_S.powerset
            (fun B ↦ ∏ β ∈ B, (b β * Real.exp (2 * s β))) hemp, Finset.prod_empty]
        rw [h1]
        exact (sum_powerset_prod_le_exp T_S (fun β ↦ b β * Real.exp (2 * s β))
          fun β _ ↦ mul_nonneg (hb_nn β) (Real.exp_pos _).le).trans
            (Real.exp_le_exp.mpr (hkp S))
      calc (∫ U, Real.exp (X U) *
              |restrictedMandatoryCoverSum4D N (D U \ R) S (fun γ ↦ w γ U)| ∂(linkHaar4D G N)) / Z₀
          ≤ (∫ U, Real.exp (X U) *
              |mandatoryCoverSum4D N (D U \ R) (fun γ ↦ w γ U)| ∂(linkHaar4D G N)) / Z₀ +
            ∑ B ∈ Fam, (∏ β ∈ B, b β) * (∫ U, Real.exp (X U) *
              |restrictedMandatoryCoverSum4D N (D U \ (R ∪ B.biUnion id))
                (B.biUnion id) (fun γ ↦ w γ U)| ∂(linkHaar4D G N)) / Z₀ := hdiv
        _ ≤ Real.exp (s R) +
            Real.exp (s R) * ∑ B ∈ T_S.powerset.erase ∅,
              ∏ β ∈ B, (b β * Real.exp (2 * s β)) := add_le_add (hexc R) hsum_ih
        _ = Real.exp (s R) * (1 + ∑ B ∈ T_S.powerset.erase ∅,
              ∏ β ∈ B, (b β * Real.exp (2 * s β))) := by ring
        _ ≤ Real.exp (s R) * Real.exp (s S) :=
            mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
        _ = Real.exp (s R + s S) := (Real.exp_add _ _).symm

/-- **`ITCE1e` (`integrated_signed_mandatoryCover_diff_le`):**
    **4D Gauge Integrated Signed Mandatory-Cover Comparison (`prop:integrated-comparison`,
    `Reading Log §53.4`):**
    On any compact 4D gauge group `G` (`linkHaar4D G N`) with base weight `e^{X U} Ξ_w(D U)` of
    positive total partition function `Z₀ > 0`, arbitrarily signed polymer weights `w, w'`
    satisfying `|w γ U| ≤ b γ` and `|w' γ U - w γ U| ≤ d γ`, subadditive base excision bound
    `(1 / Z₀) ∫ e^{X U} |Ξ_w(D U \ R)| dμ ≤ e^{s R}`, and Kotecký–Preiss condition
    `∑_{β ∩ S ≠ ∅} b β e^{2 s β} ≤ s S`:
    `(1 / Z₀) ∫ e^{X U} |Ξ_{w'}(D U) - Ξ_w(D U)| ∂(linkHaar4D G N) ≤
      exp(∑_γ d γ * exp(2 * s γ)) - 1`.
    No positivity is assumed on `w`, `w'`, or `Ξ_{w'}`, and no log of a signed sum is taken. -/
theorem integrated_signed_mandatoryCover_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {X : (Link4D N → G) → ℝ} (hX_meas : Measurable X)
    (hX_int : Integrable (fun U ↦ Real.exp (X U)) (linkHaar4D G N))
    {D : (Link4D N → G) → Finset (Site4D N)}
    (hD_meas : ∀ D₀ : Finset (Site4D N), MeasurableSet {U | D U = D₀})
    {w w' : Finset (Site4D N) → (Link4D N → G) → ℝ}
    (hw_meas : ∀ γ, Measurable (w γ)) (hw'_meas : ∀ γ, Measurable (w' γ))
    {b d : Finset (Site4D N) → ℝ}
    (hb_nn : ∀ γ, 0 ≤ b γ) (hd_nn : ∀ γ, 0 ≤ d γ)
    (hw_bd : ∀ γ U, |w γ U| ≤ b γ) (hdiff_bd : ∀ γ U, |w' γ U - w γ U| ≤ d γ)
    {s : Finset (Site4D N) → ℝ} (hs0 : s ∅ = 0)
    (hs_sub : ∀ A B, s (A ∪ B) ≤ s A + s B)
    {Z₀ : ℝ} (hZ₀ : 0 < Z₀)
    (hexc : ∀ R : Finset (Site4D N),
      (∫ U, Real.exp (X U) * |mandatoryCoverSum4D N (D U \ R) (fun γ ↦ w γ U)|
        ∂(linkHaar4D G N)) / Z₀ ≤ Real.exp (s R))
    (hkp : ∀ S : Finset (Site4D N),
      (∑ β ∈ Finset.univ.filter (fun β : Finset (Site4D N) ↦ ¬ Disjoint β S),
        b β * Real.exp (2 * s β)) ≤ s S) :
    (∫ U, Real.exp (X U) *
        |mandatoryCoverSum4D N (D U) (fun γ ↦ w' γ U) -
          mandatoryCoverSum4D N (D U) (fun γ ↦ w γ U)| ∂(linkHaar4D G N)) / Z₀ ≤
      Real.exp (∑ γ : Finset (Site4D N), d γ * Real.exp (2 * s γ)) - 1 := by
  classical
  let AllNE : Finset (Finset (Finset (Site4D N))) :=
    (Finset.univ : Finset (Finset (Site4D N))).powerset.erase ∅
  have hpt : ∀ U : Link4D N → G,
      Real.exp (X U) * |mandatoryCoverSum4D N (D U) (fun γ ↦ w' γ U) -
          mandatoryCoverSum4D N (D U) (fun γ ↦ w γ U)| ≤
        ∑ A ∈ AllNE, (∏ γ ∈ A, d γ) *
          (Real.exp (X U) * |restrictedMandatoryCoverSum4D N (D U \ A.biUnion id)
            (A.biUnion id) (fun γ ↦ w γ U)|) := fun U ↦ by
    rw [mandatoryCoverSum_diff_eq N (D U) (fun γ ↦ w γ U) (fun γ ↦ w' γ U)]
    let FamU : Finset (Finset (Finset (Site4D N))) :=
      Finset.univ.filter fun A : Finset (Finset (Site4D N)) ↦
        A.Nonempty ∧
        (∀ γ ∈ A, (γ ∩ D U).Nonempty) ∧
        (∀ γ₁ ∈ A, ∀ γ₂ ∈ A, γ₁ ≠ γ₂ → Disjoint γ₁ γ₂)
    have hsub : FamU ⊆ AllNE := fun A hA ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hA).2.1.ne_empty,
        Finset.mem_powerset.mpr (Finset.subset_univ A)⟩
    have hsum_le : |∑ A ∈ FamU, (∏ γ ∈ A, (w' γ U - w γ U)) *
          restrictedMandatoryCoverSum4D N (D U \ A.biUnion id)
            (A.biUnion id) (fun γ ↦ w γ U)| ≤
        ∑ A ∈ AllNE, (∏ γ ∈ A, d γ) *
          |restrictedMandatoryCoverSum4D N (D U \ A.biUnion id)
            (A.biUnion id) (fun γ ↦ w γ U)| := by
      calc |∑ A ∈ FamU, (∏ γ ∈ A, (w' γ U - w γ U)) *
              restrictedMandatoryCoverSum4D N (D U \ A.biUnion id)
                (A.biUnion id) (fun γ ↦ w γ U)|
          ≤ ∑ A ∈ FamU, |(∏ γ ∈ A, (w' γ U - w γ U)) *
              restrictedMandatoryCoverSum4D N (D U \ A.biUnion id)
                (A.biUnion id) (fun γ ↦ w γ U)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ A ∈ FamU, (∏ γ ∈ A, d γ) *
              |restrictedMandatoryCoverSum4D N (D U \ A.biUnion id)
                (A.biUnion id) (fun γ ↦ w γ U)| := by
            refine Finset.sum_le_sum fun A _ ↦ ?_
            rw [abs_mul, Finset.abs_prod]
            exact mul_le_mul_of_nonneg_right
              (Finset.prod_le_prod₀ (fun γ _ ↦ abs_nonneg _) fun γ _ ↦ hdiff_bd γ U)
              (abs_nonneg _)
        _ ≤ ∑ A ∈ AllNE, (∏ γ ∈ A, d γ) *
              |restrictedMandatoryCoverSum4D N (D U \ A.biUnion id)
                (A.biUnion id) (fun γ ↦ w γ U)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun A _ _ ↦
              mul_nonneg (Finset.prod_nonneg fun γ _ ↦ hd_nn γ) (abs_nonneg _)
    change Real.exp (X U) * |∑ A ∈ FamU, (∏ γ ∈ A, (w' γ U - w γ U)) *
        restrictedMandatoryCoverSum4D N (D U \ A.biUnion id)
          (A.biUnion id) (fun γ ↦ w γ U)| ≤ _
    have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (X U)).le
    rw [Finset.mul_sum] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun A _ ↦ by ring)
  have hint_lhs : Integrable (fun U ↦ Real.exp (X U) *
      |mandatoryCoverSum4D N (D U) (fun γ ↦ w' γ U) -
        mandatoryCoverSum4D N (D U) (fun γ ↦ w γ U)|) (linkHaar4D G N) := by
    have hmeas_w : Measurable (fun U ↦ mandatoryCoverSum4D N (D U) (fun γ ↦ w γ U)) :=
      measurable_comp_finsetVal D hD_meas
        (fun D₀ U ↦ mandatoryCoverSum4D N D₀ (fun γ ↦ w γ U)) fun D₀ ↦
        Finset.measurable_sum _ fun 𝒞 _ ↦ Finset.measurable_prod _ fun γ _ ↦ hw_meas γ
    have hmeas_w' : Measurable (fun U ↦ mandatoryCoverSum4D N (D U) (fun γ ↦ w' γ U)) :=
      measurable_comp_finsetVal D hD_meas
        (fun D₀ U ↦ mandatoryCoverSum4D N D₀ (fun γ ↦ w' γ U)) fun D₀ ↦
        Finset.measurable_sum _ fun 𝒞 _ ↦ Finset.measurable_prod _ fun γ _ ↦ hw'_meas γ
    have hmeas := (Real.measurable_exp.comp hX_meas).mul (hmeas_w'.sub hmeas_w).abs
    have hint_rhs := integrable_finsetSum AllNE fun A _ ↦
      (integrable_exp_mul_restrictedCover hX_meas hX_int hD_meas hw_meas hb_nn hw_bd
        (A.biUnion id) (A.biUnion id)).const_mul (∏ γ ∈ A, d γ)
    refine hint_rhs.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun U ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    exact hpt U
  have hint_term : ∀ A ∈ AllNE, Integrable (fun U ↦ (∏ γ ∈ A, d γ) *
      (Real.exp (X U) * |restrictedMandatoryCoverSum4D N (D U \ A.biUnion id)
        (A.biUnion id) (fun γ ↦ w γ U)|)) (linkHaar4D G N) := fun A _ ↦
    (integrable_exp_mul_restrictedCover hX_meas hX_int hD_meas hw_meas hb_nn hw_bd
      (A.biUnion id) (A.biUnion id)).const_mul _
  have hmono := integral_mono hint_lhs (integrable_finsetSum AllNE hint_term) hpt
  rw [integral_finsetSum AllNE hint_term] at hmono
  simp_rw [integral_const_mul] at hmono
  have hdiv := div_le_div_of_nonneg_right hmono hZ₀.le
  rw [Finset.sum_div] at hdiv
  have hforest := restrictedCover_forest_ind_bound hX_meas hX_int hD_meas hw_meas hb_nn hw_bd
    hs0 hs_sub hZ₀ hexc hkp (Finset.univ : Finset (Site4D N)).card
  have hsum_bd : (∑ A ∈ AllNE, (∏ γ ∈ A, d γ) *
        (∫ U, Real.exp (X U) * |restrictedMandatoryCoverSum4D N (D U \ A.biUnion id)
          (A.biUnion id) (fun γ ↦ w γ U)| ∂(linkHaar4D G N)) / Z₀) ≤
      ∑ A ∈ AllNE, ∏ γ ∈ A, (d γ * Real.exp (2 * s γ)) := by
    refine Finset.sum_le_sum fun A _ ↦ ?_
    rw [mul_div_assoc]
    have hfA := hforest (A.biUnion id) (A.biUnion id) Finset.Subset.rfl (Nat.sub_le _ _)
    have hs_le : s (A.biUnion id) + s (A.biUnion id) ≤ ∑ γ ∈ A, (2 * s γ) := by
      have h1 := subadditive_biUnion_le s hs0 hs_sub A
      rw [← Finset.mul_sum]; linarith
    have hexp_le : Real.exp (s (A.biUnion id) + s (A.biUnion id)) ≤
        ∏ γ ∈ A, Real.exp (2 * s γ) := by
      rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr hs_le
    refine (mul_le_mul_of_nonneg_left (hfA.trans hexp_le)
      (Finset.prod_nonneg fun γ _ ↦ hd_nn γ)).trans_eq ?_
    rw [Finset.prod_mul_distrib]
  have hemp : (∅ : Finset (Finset (Site4D N))) ∈
      (Finset.univ : Finset (Finset (Site4D N))).powerset := Finset.empty_mem_powerset _
  have hadd1 : 1 + ∑ A ∈ AllNE, ∏ γ ∈ A, (d γ * Real.exp (2 * s γ)) ≤
      Real.exp (∑ γ : Finset (Site4D N), d γ * Real.exp (2 * s γ)) := by
    have h1 : 1 + ∑ A ∈ AllNE, ∏ γ ∈ A, (d γ * Real.exp (2 * s γ)) =
        ∑ A ∈ (Finset.univ : Finset (Finset (Site4D N))).powerset,
          ∏ γ ∈ A, (d γ * Real.exp (2 * s γ)) := by
      rw [← Finset.add_sum_erase _ (fun A ↦ ∏ γ ∈ A, (d γ * Real.exp (2 * s γ))) hemp,
        Finset.prod_empty]
    rw [h1]
    exact sum_powerset_prod_le_exp Finset.univ (fun γ ↦ d γ * Real.exp (2 * s γ))
      fun γ _ ↦ mul_nonneg (hd_nn γ) (Real.exp_pos _).le
  linarith [hdiv.trans hsum_bd]

private lemma exp_sub_one_le_nineteen_sixteenths {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    Real.exp u - 1 ≤ (19 / 16 : ℝ) * u := by
  have habs : |u| ≤ 1 := by rw [abs_of_nonneg hu0]; linarith
  have hb := Real.exp_bound habs (n := 2) (by decide)
  have hup := (abs_sub_le_iff.mp hb).1
  rw [abs_of_nonneg hu0] at hup
  have hsum : (∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℝ)) +
      u ^ 2 * ((Nat.succ 2 : ℝ) / ((Nat.factorial 2 : ℝ) * 2)) =
      1 + u + (3 / 4 : ℝ) * u ^ 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]; ring
  nlinarith

private lemma abs_log_div_le_two_mul_of_exp_diff {Z₁ Z₂ u : ℝ}
    (hZ₁ : 0 < Z₁) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4)
    (hdiff : |Z₂ - Z₁| ≤ (Real.exp u - 1) * Z₁) :
    0 < Z₂ ∧ |Real.log Z₂ - Real.log Z₁| ≤ 2 * u := by
  have h19 := exp_sub_one_le_nineteen_sixteenths hu0 hu1
  have habs := abs_le.mp hdiff
  have hup : Z₂ ≤ Real.exp u * Z₁ := by linarith
  have hlo_lin : (1 - (19 / 16 : ℝ) * u) * Z₁ ≤ Z₂ := by nlinarith
  have h19_pos : 0 < 1 - (19 / 16 : ℝ) * u := by linarith
  have hZ₂ : 0 < Z₂ := lt_of_lt_of_le (mul_pos h19_pos hZ₁) hlo_lin
  have hratio_up : Z₂ / Z₁ ≤ Real.exp (2 * u) := by
    rw [div_le_iff₀ hZ₁]
    exact hup.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hZ₁.le)
  have hratio_lo : Real.exp (-(2 * u)) ≤ Z₂ / Z₁ := by
    rw [Real.exp_neg, le_div_iff₀ hZ₁]
    have h12 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
    have hinv : (Real.exp (2 * u))⁻¹ ≤ (1 + 2 * u)⁻¹ :=
      inv_anti₀ (by linarith) h12
    have hmul1 : (1 + 2 * u)⁻¹ ≤ 1 - (19 / 16 : ℝ) * u :=
      (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_right (hinv.trans hmul1) hZ₁.le).trans hlo_lin
  have hlog_eq : Real.log Z₂ - Real.log Z₁ = Real.log (Z₂ / Z₁) :=
    (Real.log_div hZ₂.ne' hZ₁.ne').symm
  refine ⟨hZ₂, ?_⟩
  rw [hlog_eq, abs_le]
  constructor
  · have h1 := Real.log_le_log (Real.exp_pos (-(2 * u))) hratio_lo
    rwa [Real.log_exp] at h1
  · have h2 := Real.log_le_log (div_pos hZ₂ hZ₁) hratio_up
    rwa [Real.log_exp] at h2

/-- **`ITCE1f` (`integrated_twoCutoff_logPartition_diff_le`):**
    Combines an exponent sup-difference `|X₂ U - X₁ U| ≤ η_X` with the `ITCE1e` integrated signed
    covering-sum bound `(1 / Z₁) ∫ e^{X₁} |Ξ₂ - Ξ₁| ≤ exp η_Ξ - 1` (requiring positivity ONLY on
    the base density `e^{X₁} Ξ₁ ≥ 0`, `Z₁ > 0`):
    1. Exact telescoping partition-function comparison
       `|Z₂ - Z₁| ≤ (exp (η_X + η_Ξ) - 1) * Z₁`;
    2. Whenever `η_X + η_Ξ ≤ 1 / 4`, `0 < Z₂` and `|log Z₂ - log Z₁| ≤ 2 * (η_X + η_Ξ)`;
    3. Exact bulk-scalar cancellation in the 4D swap defect on `boxHalf4D M` (`8 M⁴` sites) vs
       `boxFull4D M` (`16 M⁴` sites): any per-site bulk scalar `f_bulk * |Site4D N|` cancels
       identically in `2 log Z(boxHalf4D M) - log Z(boxFull4D M)`. -/
theorem integrated_twoCutoff_logPartition_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {X₁ X₂ Ξ₁ Ξ₂ : (Link4D N → G) → ℝ}
    {η_X η_Ξ : ℝ} (hηX : 0 ≤ η_X) (hηΞ : 0 ≤ η_Ξ)
    (hΞ₁_nn : ∀ U, 0 ≤ Ξ₁ U)
    (hX_diff : ∀ U, |X₂ U - X₁ U| ≤ η_X)
    (hint₁ : Integrable (fun U ↦ Real.exp (X₁ U) * Ξ₁ U) (linkHaar4D G N))
    (hint₂ : Integrable (fun U ↦ Real.exp (X₂ U) * Ξ₂ U) (linkHaar4D G N))
    (hint_diff : Integrable (fun U ↦ Real.exp (X₁ U) * |Ξ₂ U - Ξ₁ U|) (linkHaar4D G N))
    (hZ₁_pos : 0 < ∫ U, Real.exp (X₁ U) * Ξ₁ U ∂(linkHaar4D G N))
    (hcover : (∫ U, Real.exp (X₁ U) * |Ξ₂ U - Ξ₁ U| ∂(linkHaar4D G N)) /
        (∫ U, Real.exp (X₁ U) * Ξ₁ U ∂(linkHaar4D G N)) ≤ Real.exp η_Ξ - 1) :
    let Z₁ := ∫ U, Real.exp (X₁ U) * Ξ₁ U ∂(linkHaar4D G N)
    let Z₂ := ∫ U, Real.exp (X₂ U) * Ξ₂ U ∂(linkHaar4D G N)
    |Z₂ - Z₁| ≤ (Real.exp (η_X + η_Ξ) - 1) * Z₁ ∧
    (η_X + η_Ξ ≤ 1 / 4 → 0 < Z₂ ∧ |Real.log Z₂ - Real.log Z₁| ≤ 2 * (η_X + η_Ξ)) ∧
    (∀ (M : ℕ) (f_bulk lh₁ lf₁ lh₂ lf₂ ε_h ε_f : ℝ),
      |lh₂ - (lh₁ + f_bulk * (8 * (M : ℝ) ^ 4))| ≤ ε_h →
      |lf₂ - (lf₁ + f_bulk * (16 * (M : ℝ) ^ 4))| ≤ ε_f →
      |(2 * lh₂ - lf₂) - (2 * lh₁ - lf₁)| ≤ 2 * ε_h + ε_f) := by
  intro Z₁ Z₂
  have hpt_exp : ∀ U, |Real.exp (X₂ U) - Real.exp (X₁ U)| ≤
      (Real.exp η_X - 1) * Real.exp (X₁ U) := fun U ↦ by
    have heq : Real.exp (X₂ U) - Real.exp (X₁ U) =
        (Real.exp (X₂ U - X₁ U) - 1) * Real.exp (X₁ U) := by
      rw [sub_mul, one_mul, ← Real.exp_add, sub_add_cancel]
    rw [heq, abs_mul, abs_of_pos (Real.exp_pos (X₁ U))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hd := abs_le.mp (hX_diff U)
    rw [abs_le]
    constructor
    · have h1 : Real.exp (-η_X) ≤ Real.exp (X₂ U - X₁ U) := Real.exp_le_exp.mpr hd.1
      have h2 : 2 ≤ Real.exp η_X + Real.exp (-η_X) := by
        have hsq : 0 ≤ (Real.exp (η_X / 2) - Real.exp (-(η_X / 2))) ^ 2 := sq_nonneg _
        have hmul : Real.exp (η_X / 2) * Real.exp (-(η_X / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hs1 : Real.exp (η_X / 2) ^ 2 = Real.exp η_X := by
          rw [sq, ← Real.exp_add, add_halves]
        have hs2 : Real.exp (-(η_X / 2)) ^ 2 = Real.exp (-η_X) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        nlinarith
      linarith
    · linarith [Real.exp_le_exp.mpr hd.2]
  have hpt : ∀ U, |Real.exp (X₂ U) * Ξ₂ U - Real.exp (X₁ U) * Ξ₁ U| ≤
      (Real.exp η_X - 1) * (Real.exp (X₁ U) * Ξ₁ U) +
        Real.exp η_X * (Real.exp (X₁ U) * |Ξ₂ U - Ξ₁ U|) := fun U ↦ by
    have hsplit : Real.exp (X₂ U) * Ξ₂ U - Real.exp (X₁ U) * Ξ₁ U =
        (Real.exp (X₂ U) - Real.exp (X₁ U)) * Ξ₁ U +
          Real.exp (X₂ U) * (Ξ₂ U - Ξ₁ U) := by ring
    rw [hsplit]
    have h1 := abs_add_le ((Real.exp (X₂ U) - Real.exp (X₁ U)) * Ξ₁ U)
      (Real.exp (X₂ U) * (Ξ₂ U - Ξ₁ U))
    rw [abs_mul, abs_mul, abs_of_nonneg (hΞ₁_nn U), abs_of_pos (Real.exp_pos (X₂ U))] at h1
    have h2 : |Real.exp (X₂ U) - Real.exp (X₁ U)| * Ξ₁ U ≤
        (Real.exp η_X - 1) * (Real.exp (X₁ U) * Ξ₁ U) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpt_exp U) (hΞ₁_nn U)
    have h3 : Real.exp (X₂ U) ≤ Real.exp η_X * Real.exp (X₁ U) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hX_diff U)).2])
    have h4 : Real.exp (X₂ U) * |Ξ₂ U - Ξ₁ U| ≤
        Real.exp η_X * (Real.exp (X₁ U) * |Ξ₂ U - Ξ₁ U|) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    linarith
  have hZ_diff : |Z₂ - Z₁| ≤ (Real.exp (η_X + η_Ξ) - 1) * Z₁ := by
    have hsub_int : Z₂ - Z₁ =
        ∫ U, (Real.exp (X₂ U) * Ξ₂ U - Real.exp (X₁ U) * Ξ₁ U) ∂(linkHaar4D G N) :=
      (integral_sub hint₂ hint₁).symm
    rw [hsub_int]
    have hnorm : |∫ U, (Real.exp (X₂ U) * Ξ₂ U - Real.exp (X₁ U) * Ξ₁ U) ∂(linkHaar4D G N)| ≤
        ∫ U, |Real.exp (X₂ U) * Ξ₂ U - Real.exp (X₁ U) * Ξ₁ U| ∂(linkHaar4D G N) := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun U ↦ Real.exp (X₂ U) * Ξ₂ U - Real.exp (X₁ U) * Ξ₁ U)
    have hint_abs_sub : Integrable (fun U ↦ |Real.exp (X₂ U) * Ξ₂ U - Real.exp (X₁ U) * Ξ₁ U|)
        (linkHaar4D G N) := (hint₂.sub hint₁).abs
    have hint_r1 : Integrable (fun U ↦ (Real.exp η_X - 1) * (Real.exp (X₁ U) * Ξ₁ U))
        (linkHaar4D G N) := hint₁.const_mul (Real.exp η_X - 1)
    have hint_r2 : Integrable (fun U ↦ Real.exp η_X * (Real.exp (X₁ U) * |Ξ₂ U - Ξ₁ U|))
        (linkHaar4D G N) := hint_diff.const_mul (Real.exp η_X)
    have hint_rhs : Integrable (fun U ↦
        (Real.exp η_X - 1) * (Real.exp (X₁ U) * Ξ₁ U) +
          Real.exp η_X * (Real.exp (X₁ U) * |Ξ₂ U - Ξ₁ U|)) (linkHaar4D G N) :=
      hint_r1.add hint_r2
    have hmono := integral_mono hint_abs_sub hint_rhs hpt
    rw [integral_add hint_r1 hint_r2, integral_const_mul, integral_const_mul] at hmono
    have hcov_mul : (∫ U, Real.exp (X₁ U) * |Ξ₂ U - Ξ₁ U| ∂(linkHaar4D G N)) ≤
        (Real.exp η_Ξ - 1) * Z₁ := (div_le_iff₀ hZ₁_pos).mp hcover
    have htele : (Real.exp η_X - 1) * Z₁ + Real.exp η_X * ((Real.exp η_Ξ - 1) * Z₁) =
        (Real.exp (η_X + η_Ξ) - 1) * Z₁ := by
      rw [Real.exp_add]; ring
    have hbound := (hnorm.trans hmono).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcov_mul (Real.exp_pos η_X).le))
    exact hbound.trans_eq htele
  refine ⟨hZ_diff, fun hle ↦ abs_log_div_le_two_mul_of_exp_diff hZ₁_pos (add_nonneg hηX hηΞ) hle
    hZ_diff, fun M f_bulk lh₁ lf₁ lh₂ lf₂ ε_h ε_f hh hf ↦ ?_⟩
  have hid : (2 * lh₂ - lf₂) - (2 * lh₁ - lf₁) =
      2 * (lh₂ - (lh₁ + f_bulk * (8 * (M : ℝ) ^ 4))) -
        (lf₂ - (lf₁ + f_bulk * (16 * (M : ℝ) ^ 4))) := by ring
  rw [hid]
  have h1 := abs_sub (2 * (lh₂ - (lh₁ + f_bulk * (8 * (M : ℝ) ^ 4))))
    (lf₂ - (lf₁ + f_bulk * (16 * (M : ℝ) ^ 4)))
  rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1
  linarith

end IntegratedMandatoryCover


/-!
## Section 2 (`ITCE2`): Arbitrary-Even `2 n` Seam-RP 1D/4D Chessboard Inequality,
Exponential-Moment Bad-Region Rarity, and `linkHaar4D` Rough-Region Excision Bridge
-/

section SeamRPChessboardAndExcision

private def seamRevIdx (n : ℕ) [NeZero (2 * n)] (j : ZMod (2 * n)) : ZMod (2 * n) :=
  ((2 * n - 1 - j.val : ℕ) : ZMod (2 * n))

private lemma seamRevIdx_val {n : ℕ} [NeZero (2 * n)] (j : ZMod (2 * n)) :
    (seamRevIdx n j).val = 2 * n - 1 - j.val := by
  unfold seamRevIdx
  have hj : j.val < 2 * n := ZMod.val_lt j
  have hlt : 2 * n - 1 - j.val < 2 * n := by omega
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private lemma seamRevIdx_invol {n : ℕ} [NeZero (2 * n)] (j : ZMod (2 * n)) :
    seamRevIdx n (seamRevIdx n j) = j := by
  have hj : j.val < 2 * n := ZMod.val_lt j
  apply ZMod.val_injective
  rw [seamRevIdx_val, seamRevIdx_val]
  omega

private def seamLeftRefl (n : ℕ) [NeZero (2 * n)] {α : Type*} (g : ZMod (2 * n) → α) :
    ZMod (2 * n) → α :=
  fun j ↦ if j.val < n then g j else g (seamRevIdx n j)

private def seamRightRefl (n : ℕ) [NeZero (2 * n)] {α : Type*} (g : ZMod (2 * n) → α) :
    ZMod (2 * n) → α :=
  fun j ↦ if j.val < n then g (seamRevIdx n j) else g j

private lemma seamRefl_prod_mul {n : ℕ} [NeZero (2 * n)] {α : Type*}
    (M : α → ℝ) (g : ZMod (2 * n) → α) :
    (∏ j : ZMod (2 * n), M (seamLeftRefl n g j)) *
        (∏ j : ZMod (2 * n), M (seamRightRefl n g j)) =
      (∏ j : ZMod (2 * n), M (g j)) ^ 2 := by
  let L : Finset (ZMod (2 * n)) := Finset.univ.filter fun j ↦ j.val < n
  let R : Finset (ZMod (2 * n)) := Finset.univ.filter fun j ↦ ¬ j.val < n
  have hsplit : ∀ f : ZMod (2 * n) → ℝ,
      (∏ j : ZMod (2 * n), f j) = (∏ j ∈ L, f j) * (∏ j ∈ R, f j) := fun f ↦
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : ZMod (2 * n) ↦ j.val < n) f).symm
  have hL_eq : (∏ j ∈ R, M (seamLeftRefl n g j)) = ∏ j ∈ L, M (g j) := by
    refine Finset.prod_nbij' (seamRevIdx n) (seamRevIdx n) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hge : ¬ j.val < n := (Finset.mem_filter.mp hj).2
      have hlt : j.val < 2 * n := ZMod.val_lt j
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [seamRevIdx_val]; omega
    · intro j hj
      have hlt : j.val < n := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [seamRevIdx_val]; omega
    · intro j _; exact seamRevIdx_invol j
    · intro j _; exact seamRevIdx_invol j
    · intro j hj
      have hge : ¬ j.val < n := (Finset.mem_filter.mp hj).2
      simp [seamLeftRefl, hge]
  have hR_eq : (∏ j ∈ L, M (seamRightRefl n g j)) = ∏ j ∈ R, M (g j) := by
    refine Finset.prod_nbij' (seamRevIdx n) (seamRevIdx n) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hlt : j.val < n := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [seamRevIdx_val]; omega
    · intro j hj
      have hge : ¬ j.val < n := (Finset.mem_filter.mp hj).2
      have hlt : j.val < 2 * n := ZMod.val_lt j
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [seamRevIdx_val]; omega
    · intro j _; exact seamRevIdx_invol j
    · intro j _; exact seamRevIdx_invol j
    · intro j hj
      have hlt : j.val < n := (Finset.mem_filter.mp hj).2
      simp [seamRightRefl, hlt]
  have hleft : (∏ j : ZMod (2 * n), M (seamLeftRefl n g j)) = (∏ j ∈ L, M (g j)) ^ 2 := by
    rw [hsplit, hL_eq, sq]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [seamLeftRefl, (Finset.mem_filter.mp hj).2]
  have hright : (∏ j : ZMod (2 * n), M (seamRightRefl n g j)) = (∏ j ∈ R, M (g j)) ^ 2 := by
    rw [hsplit, hR_eq, sq, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [seamRightRefl, (Finset.mem_filter.mp hj).2]
  rw [hleft, hright, hsplit, mul_pow]

private def hasConstRun (n : ℕ) [NeZero (2 * n)] {ι : Type*} (g : ZMod (2 * n) → ι) (r : ℕ) :
    Prop :=
  ∃ (k : ZMod (2 * n)) (a : ι), ∀ t : ℕ, t < r → g (k + (t : ZMod (2 * n))) = a

private lemma hasConstRun_one (n : ℕ) [NeZero (2 * n)] {ι : Type*}
    (g : ZMod (2 * n) → ι) : hasConstRun n g 1 := by
  refine ⟨0, g 0, fun t ht ↦ ?_⟩
  have ht0 : t = 0 := by omega
  subst ht0; simp

private lemma hasConstRun_full_iff {n : ℕ} [NeZero (2 * n)] {ι : Type*}
    (g : ZMod (2 * n) → ι) :
    hasConstRun n g (2 * n) ↔ ∃ a : ι, ∀ j : ZMod (2 * n), g j = a := by
  constructor
  · rintro ⟨k, a, hk⟩
    refine ⟨a, fun j ↦ ?_⟩
    have hlt : (j - k).val < 2 * n := ZMod.val_lt (j - k)
    have h1 := hk (j - k).val hlt
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h1
  · rintro ⟨a, ha⟩
    exact ⟨0, a, fun t _ ↦ ha _⟩

/-- **`ITCE2a` (`seamRP_chessboard_1d_even_le`):**
    **Arbitrary-Even `2 n` 1D Seam-RP Maximizing-Run Chessboard Inequality** (`n ≥ 1`, NOT
    restricted to powers of `2`, `Reading Log §53.4`):
    Any non-negative functional `E : (ZMod (2 * n) → α) → ℝ` that is cyclically shift-invariant
    and satisfies seam Cauchy–Schwarz `(E g)² ≤ E (seamLeftRefl g) * E (seamRightRefl g)` obeys
    `E F ≤ ∏ j : ZMod (2 * n), (E (fun _ ↦ F j)) ^ (1 / ((2 * n : ℕ) : ℝ))`. -/
theorem seamRP_chessboard_1d_even_le
    {n : ℕ} (hn : 0 < n) [NeZero (2 * n)] {α : Type*}
    (E : (ZMod (2 * n) → α) → ℝ)
    (hE_nn : ∀ g, 0 ≤ E g)
    (hE_shift : ∀ (g : ZMod (2 * n) → α) (s : ZMod (2 * n)), E (fun j ↦ g (j + s)) = E g)
    (hE_seam : ∀ g : ZMod (2 * n) → α,
      (E g) ^ 2 ≤
        E (fun j ↦ if j.val < n then g j else g (((2 * n - 1 - j.val : ℕ) : ZMod (2 * n)))) *
        E (fun j ↦ if j.val < n then g (((2 * n - 1 - j.val : ℕ) : ZMod (2 * n))) else g j))
    (F : ZMod (2 * n) → α) :
    E F ≤ ∏ j : ZMod (2 * n), (E (fun _ ↦ F j)) ^ ((1 : ℝ) / ((2 * n : ℕ) : ℝ)) := by
  classical
  have h2n_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_nn : (0 : ℝ) ≤ (1 : ℝ) / ((2 * n : ℕ) : ℝ) := by positivity
  have hε_bound : ∀ {ε : ℝ}, 0 < ε →
      E F ≤ ∏ j : ZMod (2 * n), (E (fun _ ↦ F j) + ε) ^ ((1 : ℝ) / ((2 * n : ℕ) : ℝ)) := by
    intro ε hε
    let M : ZMod (2 * n) → ℝ := fun i ↦ E (fun _ ↦ F i) + ε
    have hM_pos : ∀ i, 0 < M i := fun i ↦ add_pos_of_nonneg_of_pos (hE_nn _) hε
    let D_den : (ZMod (2 * n) → ZMod (2 * n)) → ℝ := fun g ↦
      ∏ j : ZMod (2 * n), (M (g j)) ^ ((1 : ℝ) / ((2 * n : ℕ) : ℝ))
    have hD_pos : ∀ g, 0 < D_den g := fun g ↦
      Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hM_pos (g j)) _
    let R_rat : (ZMod (2 * n) → ZMod (2 * n)) → ℝ := fun g ↦ E (F ∘ g) / D_den g
    have hR_nn : ∀ g, 0 ≤ R_rat g := fun g ↦ div_nonneg (hE_nn _) (hD_pos g).le
    have hR_shift : ∀ (g : ZMod (2 * n) → ZMod (2 * n)) (s : ZMod (2 * n)),
        R_rat (fun j ↦ g (j + s)) = R_rat g := fun g s ↦ by
      dsimp only [R_rat, D_den]
      congr 1
      · exact hE_shift (F ∘ g) s
      · exact Fintype.prod_equiv (Equiv.addRight s) _ _ fun _ ↦ rfl
    have hD_seam : ∀ g : ZMod (2 * n) → ZMod (2 * n),
        D_den (seamLeftRefl n g) * D_den (seamRightRefl n g) = (D_den g) ^ 2 := fun g ↦
      seamRefl_prod_mul (fun i ↦ (M i) ^ ((1 : ℝ) / ((2 * n : ℕ) : ℝ))) g
    have hR_seam : ∀ g : ZMod (2 * n) → ZMod (2 * n),
        (R_rat g) ^ 2 ≤ R_rat (seamLeftRefl n g) * R_rat (seamRightRefl n g) := fun g ↦ by
      dsimp only [R_rat]
      rw [div_pow, div_mul_div_comm, hD_seam g]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hs := hE_seam (F ∘ g)
      refine hs.trans_eq ?_
      congr 1 <;> (congr 1; funext j; dsimp only [Function.comp_def, seamLeftRefl, seamRightRefl,
        seamRevIdx]; split_ifs <;> rfl)
    have hR_const : ∀ a : ZMod (2 * n), R_rat (fun _ ↦ a) ≤ 1 := fun a ↦ by
      dsimp only [R_rat, D_den]
      rw [Finset.prod_const, Finset.card_univ, ZMod.card, ← Real.rpow_natCast,
        ← Real.rpow_mul (hM_pos a).le, one_div_mul_cancel h2n_pos.ne', Real.rpow_one,
        div_le_one (hM_pos a)]
      change E (fun _ ↦ F a) ≤ E (fun _ ↦ F a) + ε; linarith
    obtain ⟨g_max, _, hg_max⟩ := Finset.exists_max_image Finset.univ R_rat Finset.univ_nonempty
    set Rmax : ℝ := R_rat g_max
    have hRmax_le1 : Rmax ≤ 1 := by
      by_cases hR0 : Rmax ≤ 0
      · linarith
      · push Not at hR0
        let Opt : Finset (ZMod (2 * n) → ZMod (2 * n)) :=
          Finset.univ.filter fun g ↦ R_rat g = Rmax
        have hOpt_ne : Opt.Nonempty := ⟨g_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        let runLen : (ZMod (2 * n) → ZMod (2 * n)) → ℕ := fun g ↦
          ((Finset.range (2 * n + 1)).filter (hasConstRun n g)).max'
            ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hasConstRun_one n g⟩⟩
        obtain ⟨g₀, hg₀_opt, hg₀_run⟩ := Finset.exists_max_image Opt runLen hOpt_ne
        have hg₀_eq : R_rat g₀ = Rmax := (Finset.mem_filter.mp hg₀_opt).2
        set r : ℕ := runLen g₀
        have hr_mem : r ∈ (Finset.range (2 * n + 1)).filter (hasConstRun n g₀) :=
          Finset.max'_mem _ _
        have hr_le : r ≤ 2 * n :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
        have hr_run : hasConstRun n g₀ r := (Finset.mem_filter.mp hr_mem).2
        have hr_ge1 : 1 ≤ r :=
          Finset.le_max' _ 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            hasConstRun_one n g₀⟩)
        have hr_full : r = 2 * n := by
          by_contra hr_ne
          have hr_lt : r < 2 * n := lt_of_le_of_ne hr_le hr_ne
          obtain ⟨k, a, hka⟩ := hr_run
          have hleft_opt : ∀ h : ZMod (2 * n) → ZMod (2 * n), R_rat h = Rmax →
              seamLeftRefl n h ∈ Opt := fun h hh ↦ by
            have hcs := hR_seam h
            rw [hh] at hcs
            have hleR : R_rat (seamRightRefl n h) ≤ Rmax := hg_max _ (Finset.mem_univ _)
            have hleL : R_rat (seamLeftRefl n h) ≤ Rmax := hg_max _ (Finset.mem_univ _)
            have hgeL : Rmax ≤ R_rat (seamLeftRefl n h) := by
              nlinarith [hR_nn (seamLeftRefl n h), hR_nn (seamRightRefl n h)]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hleL hgeL⟩
          by_cases hrn : r ≤ n
          · let s : ZMod (2 * n) := k + (r : ZMod (2 * n)) - (n : ZMod (2 * n))
            let h : ZMod (2 * n) → ZMod (2 * n) := fun j ↦ g₀ (j + s)
            have hh_eq : R_rat h = Rmax := (hR_shift g₀ s).trans hg₀_eq
            have hL_opt : seamLeftRefl n h ∈ Opt := hleft_opt h hh_eq
            have h2r_run : hasConstRun n (seamLeftRefl n h) (2 * r) := by
              refine ⟨((n - r : ℕ) : ZMod (2 * n)), a, fun t ht ↦ ?_⟩
              have hj_val : (((n - r : ℕ) : ZMod (2 * n)) + (t : ZMod (2 * n))).val =
                  n - r + t := by
                rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
              by_cases htn : n - r + t < n
              · have hlt : (((n - r : ℕ) : ZMod (2 * n)) + (t : ZMod (2 * n))).val < n := by
                  omega
                simp only [seamLeftRefl, hlt, ↓reduceIte, h]
                have harg : ((n - r : ℕ) : ZMod (2 * n)) + (t : ZMod (2 * n)) + s =
                    k + (t : ZMod (2 * n)) := by
                  dsimp only [s]
                  have hnr : ((n - r : ℕ) : ZMod (2 * n)) + (r : ZMod (2 * n)) =
                      (n : ZMod (2 * n)) := by
                    rw [← Nat.cast_add, Nat.sub_add_cancel hrn]
                  linear_combination hnr
                rw [harg]
                exact hka t (by omega)
              · have hge : ¬ (((n - r : ℕ) : ZMod (2 * n)) + (t : ZMod (2 * n))).val < n := by
                  omega
                simp only [seamLeftRefl, hge, ↓reduceIte, h]
                have hrev_val : (seamRevIdx n
                    (((n - r : ℕ) : ZMod (2 * n)) + (t : ZMod (2 * n)))).val =
                    n - r + (2 * r - 1 - t) := by
                  rw [seamRevIdx_val, hj_val]; omega
                have hrev_eq : seamRevIdx n
                    (((n - r : ℕ) : ZMod (2 * n)) + (t : ZMod (2 * n))) =
                    ((n - r : ℕ) : ZMod (2 * n)) + ((2 * r - 1 - t : ℕ) : ZMod (2 * n)) := by
                  apply ZMod.val_injective
                  rw [hrev_val, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
                rw [hrev_eq]
                have harg : ((n - r : ℕ) : ZMod (2 * n)) +
                      ((2 * r - 1 - t : ℕ) : ZMod (2 * n)) + s =
                    k + ((2 * r - 1 - t : ℕ) : ZMod (2 * n)) := by
                  dsimp only [s]
                  have hnr : ((n - r : ℕ) : ZMod (2 * n)) + (r : ZMod (2 * n)) =
                      (n : ZMod (2 * n)) := by
                    rw [← Nat.cast_add, Nat.sub_add_cancel hrn]
                  linear_combination hnr
                rw [harg]
                exact hka (2 * r - 1 - t) (by omega)
            have hge2r : 2 * r ≤ runLen (seamLeftRefl n h) :=
              Finset.le_max' _ (2 * r) (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by omega), h2r_run⟩)
            have hle_r := hg₀_run (seamLeftRefl n h) hL_opt
            omega
          · push Not at hrn
            let h : ZMod (2 * n) → ZMod (2 * n) := fun j ↦ g₀ (j + k)
            have hh_eq : R_rat h = Rmax := (hR_shift g₀ k).trans hg₀_eq
            have hL_opt : seamLeftRefl n h ∈ Opt := hleft_opt h hh_eq
            have hfull_run : hasConstRun n (seamLeftRefl n h) (2 * n) := by
              rw [hasConstRun_full_iff]
              refine ⟨a, fun j ↦ ?_⟩
              by_cases hjn : j.val < n
              · simp only [seamLeftRefl, hjn, ↓reduceIte, h]
                have h1 := hka j.val (by omega)
                rwa [ZMod.natCast_zmod_val, add_comm] at h1
              · simp only [seamLeftRefl, hjn, ↓reduceIte, h]
                have hjlt : j.val < 2 * n := ZMod.val_lt j
                have hrev_lt : (seamRevIdx n j).val < r := by
                  rw [seamRevIdx_val]; omega
                have h1 := hka (seamRevIdx n j).val hrev_lt
                rwa [ZMod.natCast_zmod_val, add_comm] at h1
            have hge2n : 2 * n ≤ runLen (seamLeftRefl n h) :=
              Finset.le_max' _ (2 * n) (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by omega), hfull_run⟩)
            have hle_r := hg₀_run (seamLeftRefl n h) hL_opt
            omega
        rw [hr_full, hasConstRun_full_iff] at hr_run
        obtain ⟨a, ha⟩ := hr_run
        have hg₀_const : g₀ = fun _ ↦ a := funext ha
        rw [← hg₀_eq, hg₀_const]
        exact hR_const a
    have hid_le : R_rat id ≤ 1 := (hg_max id (Finset.mem_univ _)).trans hRmax_le1
    dsimp only [R_rat, D_den, M] at hid_le
    exact (div_le_one (hD_pos id)).mp hid_le
  have hseq : ∀ m : ℕ, E F ≤ ∏ j : ZMod (2 * n),
      (E (fun _ ↦ F j) + 1 / ((m + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((2 * n : ℕ) : ℝ)) :=
    fun m ↦ hε_bound (by positivity)
  have htend : Tendsto (fun m : ℕ ↦ ∏ j : ZMod (2 * n),
      (E (fun _ ↦ F j) + 1 / ((m + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((2 * n : ℕ) : ℝ)))
      atTop (𝓝 (∏ j : ZMod (2 * n), (E (fun _ ↦ F j)) ^ ((1 : ℝ) / ((2 * n : ℕ) : ℝ)))) := by
    refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
    have h1 : Tendsto (fun m : ℕ ↦ E (fun _ ↦ F j) + 1 / ((m + 1 : ℕ) : ℝ)) atTop
        (𝓝 (E (fun _ ↦ F j) + 0)) :=
      tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr
          fun m ↦ (one_div ((m + 1 : ℕ) : ℝ)).symm)
    rw [add_zero] at h1
    exact (Continuous.rpow_const continuous_id
      (fun _ ↦ Or.inr hinv_nn)).continuousAt.tendsto.comp h1
  exact ge_of_tendsto htend (Eventually.of_forall hseq)

private lemma zmod_cast_equiv_props {m k : ℕ} (h : m = k) :
    let e : ZMod m ≃ ZMod k := Equiv.cast (congrArg ZMod h)
    (∀ j : ZMod m, (e j).val = j.val) ∧
    (∀ (a : ZMod k) (s : ZMod m), e.symm (a + e s) = e.symm a + s) ∧
    (∀ t : ℕ, e.symm (t : ZMod k) = (t : ZMod m)) := by
  subst h
  exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

private lemma seamRP_axis_step
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : Fin 4 → ℕ}
    (hn : ∀ μ, 0 < n μ) (hN : ∀ μ, N μ = 2 * n μ)
    {α : Type*} (E : (Site4D N → α) → ℝ)
    (hE_nn : ∀ F, 0 ≤ E F)
    (hE_shift : ∀ (F : Site4D N → α) (μ : Fin 4) (s : ZMod (N μ)),
      E (fun x ↦ F (Function.update x μ (x μ + s))) = E F)
    (hE_seam : ∀ (F : Site4D N → α) (μ : Fin 4),
      (E F) ^ 2 ≤
        E (fun x ↦ if (x μ).val < n μ then F x
          else F (Function.update x μ (((N μ - 1 - (x μ).val : ℕ) : ZMod (N μ))))) *
        E (fun x ↦ if (x μ).val < n μ
          then F (Function.update x μ (((N μ - 1 - (x μ).val : ℕ) : ZMod (N μ))))
          else F x))
    (μ : Fin 4) (F : Site4D N → α) :
    E F ≤ ∏ a : ZMod (N μ),
      (E (fun x ↦ F (Function.update x μ a))) ^ ((1 : ℝ) / ((N μ : ℕ) : ℝ)) := by
  have hNμ : N μ = 2 * n μ := hN μ
  have : NeZero (2 * n μ) := ⟨by have := hn μ; omega⟩
  let e : ZMod (2 * n μ) ≃ ZMod (N μ) := Equiv.cast (congrArg ZMod hNμ.symm)
  obtain ⟨he_val, he_symm_add, he_symm_nat⟩ := zmod_cast_equiv_props hNμ.symm
  have he_symm_val : ∀ a : ZMod (N μ), (e.symm a).val = a.val := fun a ↦ by
    rw [← he_val (e.symm a), e.apply_symm_apply]
  let E1 : (ZMod (2 * n μ) → (Site4D N → α)) → ℝ :=
    fun g ↦ E (fun x ↦ g (e.symm (x μ)) (Function.update x μ 0))
  let F1 : ZMod (2 * n μ) → (Site4D N → α) := fun j x ↦ F (Function.update x μ (e j))
  have h1d := seamRP_chessboard_1d_even_le (hn μ) E1
    (fun g ↦ hE_nn _)
    (fun g s ↦ by
      dsimp only [E1]
      have hsh := hE_shift (fun x ↦ g (e.symm (x μ)) (Function.update x μ 0)) μ (e s)
      rw [← hsh]
      congr 1; funext x
      rw [Function.update_self, Function.update_idem, he_symm_add])
    (fun g ↦ by
      dsimp only [E1]
      have hsm := hE_seam (fun x ↦ g (e.symm (x μ)) (Function.update x μ 0)) μ
      refine hsm.trans_eq ?_
      congr 1
      · congr 1; funext x; rw [he_symm_val]
        split_ifs with hlt
        · rfl
        · simp only [Function.update_self, Function.update_idem, hNμ]
          exact congrArg (fun k ↦ g k (Function.update x μ 0)) (he_symm_nat _)
      · congr 1; funext x; rw [he_symm_val]
        split_ifs with hlt
        · simp only [Function.update_self, Function.update_idem, hNμ]
          exact congrArg (fun k ↦ g k (Function.update x μ 0)) (he_symm_nat _)
        · rfl)
    F1
  have hlhs : E1 F1 = E F := by
    dsimp only [E1, F1]
    congr 1; funext x
    rw [Function.update_idem, e.apply_symm_apply, Function.update_eq_self]
  rw [hlhs] at h1d
  refine h1d.trans_eq ?_
  have hcast : ((2 * n μ : ℕ) : ℝ) = ((N μ : ℕ) : ℝ) := by rw [hNμ]
  refine Fintype.prod_equiv e
    (fun j ↦ (E1 fun _ ↦ F1 j) ^ ((1 : ℝ) / ((2 * n μ : ℕ) : ℝ)))
    (fun a ↦ (E fun x ↦ F (Function.update x μ a)) ^ ((1 : ℝ) / ((N μ : ℕ) : ℝ))) fun j ↦ ?_
  rw [hcast]
  dsimp only [E1, F1]
  congr 2; funext x
  rw [Function.update_idem]

/-- **`ITCE2b` (`seamRP_chessboard_4d_even_le`):**
    **Arbitrary-Even 4D Seam-RP Chessboard Inequality:**
    Iterates `seamRP_chessboard_1d_even_le` across all four coordinate axes of any even 4-torus
    `N : Fin 4 → ℕ` (`N μ = 2 * n μ`, `0 < n μ`):
    `E F ≤ ∏ x : Site4D N, (E (fun _ ↦ F x)) ^ (1 / (Fintype.card (Site4D N) : ℝ))`. -/
theorem seamRP_chessboard_4d_even_le
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : Fin 4 → ℕ}
    (hn : ∀ μ, 0 < n μ) (hN : ∀ μ, N μ = 2 * n μ)
    {α : Type*} (E : (Site4D N → α) → ℝ)
    (hE_nn : ∀ F, 0 ≤ E F)
    (hE_shift : ∀ (F : Site4D N → α) (μ : Fin 4) (s : ZMod (N μ)),
      E (fun x ↦ F (Function.update x μ (x μ + s))) = E F)
    (hE_seam : ∀ (F : Site4D N → α) (μ : Fin 4),
      (E F) ^ 2 ≤
        E (fun x ↦ if (x μ).val < n μ then F x
          else F (Function.update x μ (((N μ - 1 - (x μ).val : ℕ) : ZMod (N μ))))) *
        E (fun x ↦ if (x μ).val < n μ
          then F (Function.update x μ (((N μ - 1 - (x μ).val : ℕ) : ZMod (N μ))))
          else F x))
    (F : Site4D N → α) :
    E F ≤ ∏ x : Site4D N, (E (fun _ ↦ F x)) ^ ((1 : ℝ) / (Fintype.card (Site4D N) : ℝ)) := by
  have hNpos : ∀ μ : Fin 4, (0 : ℝ) < (N μ : ℝ) := fun μ ↦
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (N μ)))
  have hinv_nn : ∀ μ : Fin 4, (0 : ℝ) ≤ (1 : ℝ) / (N μ : ℝ) := fun μ ↦ by positivity
  have hstep := seamRP_axis_step hn hN E hE_nn hE_shift hE_seam
  have h0 := hstep 0 F
  have h1 : (∏ a0 : ZMod (N 0),
        (E (fun x ↦ F (Function.update x 0 a0))) ^ ((1 : ℝ) / (N 0 : ℝ))) ≤
      ∏ a0 : ZMod (N 0), ∏ a1 : ZMod (N 1),
        (E (fun x ↦ F (Function.update (Function.update x 1 a1) 0 a0))) ^
          (((1 : ℝ) / (N 1 : ℝ)) * ((1 : ℝ) / (N 0 : ℝ))) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (hE_nn _) _) fun a0 _ ↦ ?_
    have ha1 := Real.rpow_le_rpow (hE_nn _)
      (hstep 1 (fun x ↦ F (Function.update x 0 a0))) (hinv_nn 0)
    rw [← Real.finsetProd_rpow Finset.univ _ (fun _ _ ↦ Real.rpow_nonneg (hE_nn _) _)] at ha1
    refine ha1.trans_eq (Finset.prod_congr rfl fun a1 _ ↦ ?_)
    rw [← Real.rpow_mul (hE_nn _)]
  have h2 : (∏ a0 : ZMod (N 0), ∏ a1 : ZMod (N 1),
        (E (fun x ↦ F (Function.update (Function.update x 1 a1) 0 a0))) ^
          (((1 : ℝ) / (N 1 : ℝ)) * ((1 : ℝ) / (N 0 : ℝ)))) ≤
      ∏ a0 : ZMod (N 0), ∏ a1 : ZMod (N 1), ∏ a2 : ZMod (N 2),
        (E (fun x ↦ F (Function.update (Function.update (Function.update x 2 a2) 1 a1) 0 a0))) ^
          (((1 : ℝ) / (N 2 : ℝ)) * (((1 : ℝ) / (N 1 : ℝ)) * ((1 : ℝ) / (N 0 : ℝ)))) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      Real.rpow_nonneg (hE_nn _) _) fun a0 _ ↦ ?_
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (hE_nn _) _) fun a1 _ ↦ ?_
    have ha2 := Real.rpow_le_rpow (hE_nn _)
      (hstep 2 (fun x ↦ F (Function.update (Function.update x 1 a1) 0 a0)))
      (mul_nonneg (hinv_nn 1) (hinv_nn 0))
    rw [← Real.finsetProd_rpow Finset.univ _ (fun _ _ ↦ Real.rpow_nonneg (hE_nn _) _)] at ha2
    refine ha2.trans_eq (Finset.prod_congr rfl fun a2 _ ↦ ?_)
    rw [← Real.rpow_mul (hE_nn _)]
  have h3 : (∏ a0 : ZMod (N 0), ∏ a1 : ZMod (N 1), ∏ a2 : ZMod (N 2),
        (E (fun x ↦ F (Function.update (Function.update (Function.update x 2 a2) 1 a1) 0 a0))) ^
          (((1 : ℝ) / (N 2 : ℝ)) * (((1 : ℝ) / (N 1 : ℝ)) * ((1 : ℝ) / (N 0 : ℝ))))) ≤
      ∏ a0 : ZMod (N 0), ∏ a1 : ZMod (N 1), ∏ a2 : ZMod (N 2), ∏ a3 : ZMod (N 3),
        (E (fun _ ↦ F (fun μ : Fin 4 ↦ match μ with
            | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3))) ^
          ((1 : ℝ) / (Fintype.card (Site4D N) : ℝ)) := by
    have hcard : (Fintype.card (Site4D N) : ℝ) =
        (N 0 : ℝ) * (N 1 : ℝ) * (N 2 : ℝ) * (N 3 : ℝ) := by
      have hc : Fintype.card (Site4D N) = ∏ μ : Fin 4, N μ := by
        unfold Site4D; simp [Fintype.card_pi, ZMod.card]
      rw [hc, Fin.prod_univ_four]
      push_cast; ring
    have hexp_eq : ((1 : ℝ) / (N 3 : ℝ)) *
        (((1 : ℝ) / (N 2 : ℝ)) * (((1 : ℝ) / (N 1 : ℝ)) * ((1 : ℝ) / (N 0 : ℝ)))) =
        (1 : ℝ) / (Fintype.card (Site4D N) : ℝ) := by
      rw [hcard]; field_simp [(hNpos 0).ne', (hNpos 1).ne', (hNpos 2).ne', (hNpos 3).ne']
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (hE_nn _) _) fun a0 _ ↦ ?_
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      Real.rpow_nonneg (hE_nn _) _) fun a1 _ ↦ ?_
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (hE_nn _) _) fun a2 _ ↦ ?_
    have ha3 := Real.rpow_le_rpow (hE_nn _)
      (hstep 3 (fun x ↦ F (Function.update (Function.update (Function.update x 2 a2) 1 a1) 0 a0)))
      (mul_nonneg (hinv_nn 2) (mul_nonneg (hinv_nn 1) (hinv_nn 0)))
    rw [← Real.finsetProd_rpow Finset.univ _ (fun _ _ ↦ Real.rpow_nonneg (hE_nn _) _)] at ha3
    refine ha3.trans_eq (Finset.prod_congr rfl fun a3 _ ↦ ?_)
    rw [← Real.rpow_mul (hE_nn _), hexp_eq]
    congr 2; funext x
    congr 1; funext μ
    fin_cases μ <;> simp [Function.update]
  refine ((h0.trans h1).trans h2).trans (h3.trans_eq ?_)
  let e4 : ZMod (N 0) × ZMod (N 1) × ZMod (N 2) × ZMod (N 3) ≃ Site4D N :=
    { toFun := fun p μ ↦ match μ with
        | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2.1 | ⟨3, _⟩ => p.2.2.2
      invFun := fun x ↦ (x 0, x 1, x 2, x 3)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun x ↦ funext fun μ ↦ by fin_cases μ <;> rfl }
  have hpeq := Fintype.prod_equiv e4
    (fun p ↦ (E (fun _ ↦ F (e4 p))) ^ ((1 : ℝ) / (Fintype.card (Site4D N) : ℝ)))
    (fun x ↦ (E (fun _ ↦ F x)) ^ ((1 : ℝ) / (Fintype.card (Site4D N) : ℝ)))
    (fun _ ↦ rfl)
  rw [← hpeq]
  simp_rw [Fintype.prod_prod_type]
  rfl

/-- **`ITCE2c` (`seamRP_chessboard_exp_rarity_le`):**
    **Seam-RP Chessboard Exponential-Moment and Bad-Region Rarity Bound (`Reading Log §53.4`):**
    On any probability space `(Ω, μ)` equipped with an even-torus seam-RP expectation family for
    site-indexed nonnegative observables `Y : Site4D N → Ω → ℝ`:
    if the all-site tile exponential moment obeys `∫ U, ∏ y, exp(θ Y_x_shifted) ≤ exp(C₀ |Λ|)`,
    then for EVERY tile subset `J : Finset (Site4D N)`:
    1. `∫ U, Real.exp (θ * ∑ x ∈ J, Y x U) ∂μ ≤ Real.exp (C₀ * (J.card : ℝ))`;
    2. For every threshold `t₀ ≥ 0`,
       `(μ {U | ∀ x ∈ J, t₀ ≤ Y x U}).toReal ≤ Real.exp (-(θ * t₀ - C₀) * (J.card : ℝ))`. -/
theorem seamRP_chessboard_exp_rarity_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : Fin 4 → ℕ} [∀ μ_ax, NeZero (N μ_ax)] {n : Fin 4 → ℕ}
    (hn : ∀ μ_ax, 0 < n μ_ax) (hN : ∀ μ_ax, N μ_ax = 2 * n μ_ax)
    (Y : Site4D N → Ω → ℝ) {θ t₀ C₀ : ℝ} (hθ : 0 ≤ θ)
    (hE_int : ∀ F : Site4D N → Bool,
      Integrable (fun U ↦ ∏ x : Site4D N, if F x then Real.exp (θ * Y x U) else 1) μ)
    (hE_shift : ∀ (F : Site4D N → Bool) (μ_ax : Fin 4) (s : ZMod (N μ_ax)),
      (∫ U, (∏ x : Site4D N, if F (Function.update x μ_ax (x μ_ax + s))
        then Real.exp (θ * Y x U) else 1) ∂μ) =
      ∫ U, (∏ x : Site4D N, if F x then Real.exp (θ * Y x U) else 1) ∂μ)
    (hE_seam : ∀ (F : Site4D N → Bool) (μ_ax : Fin 4),
      (∫ U, (∏ x : Site4D N, if F x then Real.exp (θ * Y x U) else 1) ∂μ) ^ 2 ≤
        (∫ U, (∏ x : Site4D N, if (if (x μ_ax).val < n μ_ax then F x
            else F (Function.update x μ_ax (((N μ_ax - 1 - (x μ_ax).val : ℕ) : ZMod (N μ_ax)))))
          then Real.exp (θ * Y x U) else 1) ∂μ) *
        (∫ U, (∏ x : Site4D N, if (if (x μ_ax).val < n μ_ax
            then F (Function.update x μ_ax (((N μ_ax - 1 - (x μ_ax).val : ℕ) : ZMod (N μ_ax))))
            else F x)
          then Real.exp (θ * Y x U) else 1) ∂μ))
    (hall_exp : (∫ U, (∏ x : Site4D N, Real.exp (θ * Y x U)) ∂μ) ≤
      Real.exp (C₀ * (Fintype.card (Site4D N) : ℝ)))
    (J : Finset (Site4D N))
    (hJ_meas : MeasurableSet {U : Ω | ∀ x ∈ J, t₀ ≤ Y x U}) :
    (∫ U, Real.exp (θ * ∑ x ∈ J, Y x U) ∂μ) ≤ Real.exp (C₀ * (J.card : ℝ)) ∧
    (μ {U : Ω | ∀ x ∈ J, t₀ ≤ Y x U}).toReal ≤
      Real.exp (-((θ * t₀ - C₀) * (J.card : ℝ))) := by
  classical
  let E : (Site4D N → Bool) → ℝ := fun F ↦
    ∫ U, (∏ x : Site4D N, if F x then Real.exp (θ * Y x U) else 1) ∂μ
  have hE_nn : ∀ F, 0 ≤ E F := fun F ↦
    integral_nonneg fun U ↦ Finset.prod_nonneg fun x _ ↦ by
      split_ifs <;> [exact (Real.exp_pos _).le; exact zero_le_one]
  let FJ : Site4D N → Bool := fun x ↦ decide (x ∈ J)
  have hcb := seamRP_chessboard_4d_even_le hn hN E hE_nn hE_shift hE_seam FJ
  have hcard_pos : (0 : ℝ) < (Fintype.card (Site4D N) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hFJ_eq : E FJ = ∫ U, Real.exp (θ * ∑ x ∈ J, Y x U) ∂μ := by
    dsimp only [E, FJ]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [Finset.mul_sum, Real.exp_sum]
    have hprod : (∏ x : Site4D N, if decide (x ∈ J) then Real.exp (θ * Y x U) else 1) =
        ∏ x ∈ Finset.univ.filter (fun x : Site4D N ↦ x ∈ J), Real.exp (θ * Y x U) := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr rfl fun x _ ↦ by simp
    rw [hprod]
    congr 1; ext x; simp
  have hconst_false : E (fun _ ↦ false) = 1 := by
    dsimp only [E]
    simp
  have hconst_true : E (fun _ ↦ true) ≤ Real.exp (C₀ * (Fintype.card (Site4D N) : ℝ)) := by
    simpa only [E, ↓reduceIte] using hall_exp
  have hmgf : (∫ U, Real.exp (θ * ∑ x ∈ J, Y x U) ∂μ) ≤ Real.exp (C₀ * (J.card : ℝ)) := by
    rw [← hFJ_eq]
    refine hcb.trans ?_
    have hfac : ∀ x : Site4D N,
        (E (fun _ ↦ FJ x)) ^ ((1 : ℝ) / (Fintype.card (Site4D N) : ℝ)) ≤
          if x ∈ J then Real.exp C₀ else 1 := fun x ↦ by
      by_cases hx : x ∈ J
      · have hfx : FJ x = true := by simp [FJ, hx]
        simp only [hx, hfx, ↓reduceIte]
        have hr := Real.rpow_le_rpow (hE_nn _) hconst_true
          (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (Fintype.card (Site4D N) : ℝ))
        refine hr.trans_eq ?_
        rw [← Real.exp_mul]
        congr 1; field_simp [hcard_pos.ne']
      · have hfx : FJ x = false := by simp [FJ, hx]
        simp only [hx, hfx, ↓reduceIte, hconst_false, Real.one_rpow]
        exact le_rfl
    calc (∏ x : Site4D N, (E (fun _ ↦ FJ x)) ^ ((1 : ℝ) / (Fintype.card (Site4D N) : ℝ)))
        ≤ ∏ x : Site4D N, (if x ∈ J then Real.exp C₀ else 1) :=
          Finset.prod_le_prod₀ (fun x _ ↦ Real.rpow_nonneg (hE_nn _) _) fun x _ ↦ hfac x
      _ = ∏ _x ∈ J, Real.exp C₀ := by
          rw [← Finset.prod_filter]
          congr 1; ext x; simp
      _ = Real.exp (C₀ * (J.card : ℝ)) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul, mul_comm]
  refine ⟨hmgf, ?_⟩
  let A : Set Ω := {U : Ω | ∀ x ∈ J, t₀ ≤ Y x U}
  have hint_exp : Integrable (fun U ↦ Real.exp (θ * ∑ x ∈ J, Y x U)) μ := by
    have heq : (fun U ↦ Real.exp (θ * ∑ x ∈ J, Y x U)) =
        fun U ↦ ∏ x : Site4D N, if FJ x then Real.exp (θ * Y x U) else 1 := funext fun U ↦ by
      dsimp only [FJ]
      rw [Finset.mul_sum, Real.exp_sum]
      have hprod : (∏ x : Site4D N, if decide (x ∈ J) then Real.exp (θ * Y x U) else 1) =
          ∏ x ∈ Finset.univ.filter (fun x : Site4D N ↦ x ∈ J), Real.exp (θ * Y x U) := by
        rw [← Finset.prod_filter]
        refine Finset.prod_congr rfl fun x _ ↦ by simp
      rw [hprod]; congr 1; ext x; simp
    rw [heq]; exact hE_int FJ
  have hpt_markov : ∀ U : Ω,
      A.indicator (fun _ ↦ Real.exp (θ * t₀ * (J.card : ℝ))) U ≤
        Real.exp (θ * ∑ x ∈ J, Y x U) := fun U ↦ by
    by_cases hU : U ∈ A
    · rw [Set.indicator_of_mem hU]
      refine Real.exp_le_exp.mpr ?_
      have hsum : (J.card : ℝ) * t₀ ≤ ∑ x ∈ J, Y x U := by
        have h1 : ∑ _x ∈ J, t₀ ≤ ∑ x ∈ J, Y x U := Finset.sum_le_sum fun x hx ↦ hU x hx
        rwa [Finset.sum_const, nsmul_eq_mul] at h1
      have hm := mul_le_mul_of_nonneg_left hsum hθ
      linarith
    · rw [Set.indicator_of_notMem hU]
      exact (Real.exp_pos _).le
  have hint_ind : Integrable (A.indicator fun _ ↦ Real.exp (θ * t₀ * (J.card : ℝ))) μ :=
    (integrable_const _).indicator hJ_meas
  have hmarkov := integral_mono hint_ind hint_exp hpt_markov
  rw [integral_indicator hJ_meas, setIntegral_const, smul_eq_mul, Measure.real] at hmarkov
  have hle_mul : (μ A).toReal * Real.exp (θ * t₀ * (J.card : ℝ)) ≤
      Real.exp (C₀ * (J.card : ℝ)) := hmarkov.trans hmgf
  have hdiv := (le_div_iff₀ (Real.exp_pos (θ * t₀ * (J.card : ℝ)))).mpr hle_mul
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1; ring

private lemma fubini_cap_excision_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {ρ f : (Link4D N → G) → ℝ} {α β : ℝ}
    (hρ_nn : ∀ U, 0 ≤ ρ U) (hf_nn : ∀ U, 0 ≤ f U)
    (hρ_int : Integrable ρ (linkHaar4D G N))
    (hf_int : Integrable f (linkHaar4D G N))
    (hZ₀ : 0 < ∫ U, ρ U ∂(linkHaar4D G N))
    (P : Link4D N → Prop) [DecidablePred P]
    (W_R : Set (Subtype P → G)) (hW_meas : MeasurableSet W_R)
    (hW_mass : Real.exp (-α) ≤ (Measure.pi (fun _ : Subtype P ↦ probHaar G) W_R).toReal)
    (hpt_patch : ∀ v ∈ W_R, ∀ U : Link4D N → G,
      f U ≤ Real.exp (-β) * ρ (fun e ↦ if he : P e then v ⟨e, he⟩ else U e)) :
    (∫ U, f U ∂(linkHaar4D G N)) / (∫ U, ρ U ∂(linkHaar4D G N)) ≤ Real.exp (α - β) := by
  let μE : Measure (Subtype P → G) := Measure.pi fun _ : Subtype P ↦ probHaar G
  let μC : Measure ({e : Link4D N // ¬ P e} → G) :=
    Measure.pi fun _ : {e : Link4D N // ¬ P e} ↦ probHaar G
  let eSplit : (Link4D N → G) ≃ᵐ (Subtype P → G) × ({e : Link4D N // ¬ P e} → G) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D N ↦ G) P
  have hmp : MeasurePreserving eSplit (linkHaar4D G N) (μE.prod μC) := by
    unfold linkHaar4D μE μC eSplit
    exact MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D N ↦ probHaar G) P
  have hρ_prod_int : Integrable (ρ ∘ eSplit.symm) (μE.prod μC) :=
    (hmp.symm.integrable_comp_emb eSplit.symm.measurableEmbedding).mpr hρ_int
  set Z₀ := ∫ U, ρ U ∂(linkHaar4D G N)
  have hZ₀_prod : Z₀ = ∫ v, (∫ u, ρ (eSplit.symm (v, u)) ∂μC) ∂μE := by
    dsimp only [Z₀]
    rw [← MeasurePreserving.integral_comp' (f := eSplit.symm) hmp.symm ρ]
    exact MeasureTheory.integral_prod (ρ ∘ eSplit.symm) hρ_prod_int
  set I_exc : ℝ := ∫ U, f U ∂(linkHaar4D G N)
  have hI_ae : ∀ᵐ v ∂μE,
      W_R.indicator (fun _ ↦ I_exc) v ≤
        Real.exp (-β) * ∫ u, ρ (eSplit.symm (v, u)) ∂μC := by
    filter_upwards [hρ_prod_int.prod_right_ae] with v hv_int
    by_cases hv : v ∈ W_R
    · rw [Set.indicator_of_mem hv]
      let g_v : (Subtype P → G) × ({e : Link4D N // ¬ P e} → G) → ℝ :=
        fun p ↦ ρ (eSplit.symm (v, p.2))
      have hcomp_snd : Integrable g_v (μE.prod μC) := hv_int.comp_snd μE
      have hpatch_pt : ∀ U : Link4D N → G,
          ρ (fun e ↦ if he : P e then v ⟨e, he⟩ else U e) = g_v (eSplit U) := fun _ ↦ rfl
      have hpatch_int : Integrable (fun U : Link4D N → G ↦
          ρ (fun e ↦ if he : P e then v ⟨e, he⟩ else U e)) (linkHaar4D G N) := by
        have hcomp : (fun U : Link4D N → G ↦
            ρ (fun e ↦ if he : P e then v ⟨e, he⟩ else U e)) = g_v ∘ eSplit :=
          funext hpatch_pt
        rw [hcomp]
        exact (hmp.integrable_comp_emb eSplit.measurableEmbedding).mpr hcomp_snd
      have hpatch_val : (∫ U, ρ (fun e ↦ if he : P e then v ⟨e, he⟩ else U e)
            ∂(linkHaar4D G N)) = ∫ u, ρ (eSplit.symm (v, u)) ∂μC := by
        have : IsProbabilityMeasure μE := by dsimp only [μE]; infer_instance
        simp_rw [hpatch_pt]
        rw [MeasurePreserving.integral_comp' (f := eSplit) hmp g_v,
          MeasureTheory.integral_prod g_v hcomp_snd]
        dsimp only [g_v]
        rw [integral_const, probReal_univ, one_smul]
      have hmono := integral_mono hf_int (hpatch_int.const_mul _) (hpt_patch v hv)
      rw [integral_const_mul, hpatch_val] at hmono
      exact hmono
    · rw [Set.indicator_of_notMem hv]
      exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun u ↦ hρ_nn _)
  have hint_lhs : Integrable (W_R.indicator fun _ ↦ I_exc) μE :=
    (integrable_const I_exc).indicator hW_meas
  have hint_rhs : Integrable (fun v ↦
      Real.exp (-β) * ∫ u, ρ (eSplit.symm (v, u)) ∂μC) μE :=
    hρ_prod_int.integral_prod_left.const_mul _
  have htot := integral_mono_ae hint_lhs hint_rhs hI_ae
  rw [integral_indicator hW_meas, setIntegral_const, smul_eq_mul, Measure.real,
    integral_const_mul, ← hZ₀_prod] at htot
  have hI_nn : 0 ≤ I_exc := integral_nonneg hf_nn
  have hmul_lo : Real.exp (-α) * I_exc ≤ (μE W_R).toReal * I_exc :=
    mul_le_mul_of_nonneg_right hW_mass hI_nn
  have hcomb := hmul_lo.trans htot
  have hdiv1 : I_exc ≤ (Real.exp (-β) * Z₀) / Real.exp (-α) :=
    (le_div_iff₀ (Real.exp_pos (-α))).mpr (by linarith [hcomb])
  have hdiv2 : I_exc / Z₀ ≤ Real.exp (-β) / Real.exp (-α) := by
    rw [div_le_iff₀ hZ₀]
    exact hdiv1.trans_eq (by ring)
  rw [← Real.exp_sub] at hdiv2
  refine hdiv2.trans_eq ?_
  congr 1; ring

/-- **`ITCE2d` (`excision_bound_of_replacement_energy_gain`):**
    **4D `linkHaar4D G N` Rough-Region Excision Reduction (feeding `ITCE1e`):**
    1. Radon–Nikodym replacement form: any measurable replacement map `T` on `Link4D N → G`
       with entropy factor `≤ exp(c_ent * |R|)`, energy gain `X U ≤ X (T U) - c_gain * |R|`, and
       bad-set excision `|Ξ_w(D U \ R)| ≤ Ξ_w(D (T U))` yields
       `(1 / Z₀) ∫ e^{X U} |Ξ_w(D U \ R)| ∂(linkHaar4D G N) ≤ exp(max 0 (c_ent - c_gain) * |R|)`;
    2. Exact Fubini Haar-cap replacement form on `linkHaar4D G N`: replacing links in a finite
       collar `E_R : Finset (Link4D N)` by a small-field cap `W_R` of product Haar mass
       `≥ exp(-c_ent * |R|)` that wipes `R` from `D` at energy gain `c_gain * |R|` yields the
       same `(H_exc')` bound `(1 / Z₀) ∫ e^{X U} |Ξ_w(D U \ R)| ∂(linkHaar4D G N) ≤
       exp(max 0 (c_ent - c_gain) * |R|)` directly from `linkHaar4D G N` Fubini factorization. -/
theorem excision_bound_of_replacement_energy_gain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {X : (Link4D N → G) → ℝ}
    {D : (Link4D N → G) → Finset (Site4D N)}
    {w : Finset (Site4D N) → (Link4D N → G) → ℝ}
    {R : Finset (Site4D N)} {c_ent c_gain : ℝ}
    (hρ_nn : ∀ U, 0 ≤ Real.exp (X U) * mandatoryCoverSum4D N (D U) (fun γ ↦ w γ U))
    (hρ_int : Integrable (fun U ↦ Real.exp (X U) * mandatoryCoverSum4D N (D U) (fun γ ↦ w γ U))
      (linkHaar4D G N))
    (hexc_int : Integrable (fun U ↦
      Real.exp (X U) * |mandatoryCoverSum4D N (D U \ R) (fun γ ↦ w γ U)|) (linkHaar4D G N))
    (hZ₀ : 0 < ∫ U, Real.exp (X U) * mandatoryCoverSum4D N (D U) (fun γ ↦ w γ U)
      ∂(linkHaar4D G N)) :
    (∀ (T : (Link4D N → G) → (Link4D N → G)),
      Integrable (fun U ↦ Real.exp (X (T U)) * mandatoryCoverSum4D N (D (T U)) (fun γ ↦ w γ (T U)))
        (linkHaar4D G N) →
      (∀ U, X U ≤ X (T U) - c_gain * (R.card : ℝ)) →
      (∀ U, |mandatoryCoverSum4D N (D U \ R) (fun γ ↦ w γ U)| ≤
        mandatoryCoverSum4D N (D (T U)) (fun γ ↦ w γ (T U))) →
      (∫ U, Real.exp (X (T U)) * mandatoryCoverSum4D N (D (T U)) (fun γ ↦ w γ (T U))
          ∂(linkHaar4D G N)) ≤
        Real.exp (c_ent * (R.card : ℝ)) *
          ∫ U, Real.exp (X U) * mandatoryCoverSum4D N (D U) (fun γ ↦ w γ U) ∂(linkHaar4D G N) →
      (∫ U, Real.exp (X U) * |mandatoryCoverSum4D N (D U \ R) (fun γ ↦ w γ U)| ∂(linkHaar4D G N)) /
          (∫ U, Real.exp (X U) * mandatoryCoverSum4D N (D U) (fun γ ↦ w γ U) ∂(linkHaar4D G N)) ≤
        Real.exp (max 0 (c_ent - c_gain) * (R.card : ℝ))) ∧
    (∀ (E_R : Finset (Link4D N))
      (W_R : Set ({e : Link4D N // e ∈ E_R} → G)),
      MeasurableSet W_R →
      Real.exp (-(c_ent * (R.card : ℝ))) ≤
        (Measure.pi (fun _ : {e : Link4D N // e ∈ E_R} ↦ probHaar G) W_R).toReal →
      let patch : ({e : Link4D N // e ∈ E_R} → G) → (Link4D N → G) → (Link4D N → G) :=
        fun v U e ↦ if he : e ∈ E_R then v ⟨e, he⟩ else U e
      (∀ v ∈ W_R, ∀ U,
        Real.exp (X U) * |mandatoryCoverSum4D N (D U \ R) (fun γ ↦ w γ U)| ≤
          Real.exp (-(c_gain * (R.card : ℝ))) *
            (Real.exp (X (patch v U)) *
              mandatoryCoverSum4D N (D (patch v U)) (fun γ ↦ w γ (patch v U)))) →
      (∫ U, Real.exp (X U) * |mandatoryCoverSum4D N (D U \ R) (fun γ ↦ w γ U)| ∂(linkHaar4D G N)) /
          (∫ U, Real.exp (X U) * mandatoryCoverSum4D N (D U) (fun γ ↦ w γ U) ∂(linkHaar4D G N)) ≤
        Real.exp (max 0 (c_ent - c_gain) * (R.card : ℝ))) := by
  set Z₀ := ∫ U, Real.exp (X U) * mandatoryCoverSum4D N (D U) (fun γ ↦ w γ U) ∂(linkHaar4D G N)
  have hmax_le : Real.exp ((c_ent - c_gain) * (R.card : ℝ)) ≤
      Real.exp (max 0 (c_ent - c_gain) * (R.card : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right 0 _) (Nat.cast_nonneg _))
  constructor
  · intro T hT_int hgain hcov hpush
    have hpt : ∀ U, Real.exp (X U) * |mandatoryCoverSum4D N (D U \ R) (fun γ ↦ w γ U)| ≤
        Real.exp (-(c_gain * (R.card : ℝ))) *
          (Real.exp (X (T U)) * mandatoryCoverSum4D N (D (T U)) (fun γ ↦ w γ (T U))) := fun U ↦ by
      have hexp : Real.exp (X U) ≤ Real.exp (-(c_gain * (R.card : ℝ))) * Real.exp (X (T U)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hgain U])
      have hmul := mul_le_mul hexp (hcov U) (abs_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      exact hmul.trans_eq (by ring)
    have hmono := integral_mono hexc_int (hT_int.const_mul _) hpt
    rw [integral_const_mul] at hmono
    have hcomb := hmono.trans (mul_le_mul_of_nonneg_left hpush (Real.exp_pos _).le)
    rw [← mul_assoc, ← Real.exp_add] at hcomb
    have hdiv := (div_le_iff₀ hZ₀).mpr hcomb
    have hexp_eq : -(c_gain * (R.card : ℝ)) + c_ent * (R.card : ℝ) =
        (c_ent - c_gain) * (R.card : ℝ) := by ring
    rw [hexp_eq] at hdiv
    exact hdiv.trans hmax_le
  · intro E_R W_R hW_meas hW_mass patch hpt_patch
    have hbase := fubini_cap_excision_le (G := G) (N := N)
      (ρ := fun U ↦ Real.exp (X U) * mandatoryCoverSum4D N (D U) (fun γ ↦ w γ U))
      (f := fun U ↦ Real.exp (X U) * |mandatoryCoverSum4D N (D U \ R) (fun γ ↦ w γ U)|)
      (α := c_ent * (R.card : ℝ)) (β := c_gain * (R.card : ℝ))
      hρ_nn (fun U ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      hρ_int hexc_int hZ₀ (fun e ↦ e ∈ E_R) W_R hW_meas (by convert hW_mass) hpt_patch
    have hexp_eq : c_ent * (R.card : ℝ) - c_gain * (R.card : ℝ) =
        (c_ent - c_gain) * (R.card : ℝ) := by ring
    rw [hexp_eq] at hbase
    exact hbase.trans hmax_le

end SeamRPChessboardAndExcision


/-!
## Section 3 (`ITCE3`): 4D `θ < 3 / 2` Exponent Theorem (`§53.5` `prop:trace-small-box`),
Transfer to `hcold` (`GSC4a`), and Direct Weld into `symanzik_ir_unique_continuum_limit`
-/

section FourDimExponentAndContinuumWeld

private lemma tendsto_pow_mul_rpow_neg_zero {L : ℕ} (hL : 2 ≤ L) {α : ℝ} (hα : 0 < α) (p : ℕ) :
    Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ p * (L : ℝ) ^ (-α * (K : ℝ))) atTop (𝓝 0) := by
  have hL_gt1 : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (L : ℝ) := Real.log_pos hL_gt1
  set r : ℝ := α * Real.log (L : ℝ)
  have hr_pos : 0 < r := mul_pos hα hlog_pos
  have heq : (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ p * (L : ℝ) ^ (-α * (K : ℝ))) =
      fun K : ℕ ↦ (Real.exp r / r ^ p) * ((r * ((K + 1 : ℕ) : ℝ)) ^ p *
        Real.exp (-(r * ((K + 1 : ℕ) : ℝ)))) := funext fun K ↦ by
    have hpow : (L : ℝ) ^ (-α * (K : ℝ)) = Real.exp (-(r * (K : ℝ))) := by
      rw [Real.rpow_def_of_pos hL_pos]
      congr 1; dsimp [r]; ring
    rw [hpow]
    have hexp_s : Real.exp r * Real.exp (-(r * ((K + 1 : ℕ) : ℝ))) =
        Real.exp (-(r * (K : ℝ))) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [← hexp_s]
    have hmul_r : r ^ p * ((K + 1 : ℕ) : ℝ) ^ p = (r * ((K + 1 : ℕ) : ℝ)) ^ p :=
      (mul_pow r ((K + 1 : ℕ) : ℝ) p).symm
    have hne_rp : r ^ p ≠ 0 := (pow_pos hr_pos p).ne'
    calc ((K + 1 : ℕ) : ℝ) ^ p * (Real.exp r * Real.exp (-(r * ((K + 1 : ℕ) : ℝ))))
        = (Real.exp r / r ^ p) * ((r ^ p * ((K + 1 : ℕ) : ℝ) ^ p) *
            Real.exp (-(r * ((K + 1 : ℕ) : ℝ)))) := by field_simp [hne_rp]
      _ = (Real.exp r / r ^ p) * ((r * ((K + 1 : ℕ) : ℝ)) ^ p *
            Real.exp (-(r * ((K + 1 : ℕ) : ℝ)))) := by rw [hmul_r]
  rw [heq]
  have hcore : Tendsto (fun x : ℝ ↦ x ^ p * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p
  have harg : Tendsto (fun K : ℕ ↦ r * ((K + 1 : ℕ) : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hr_pos
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hcomp : Tendsto (fun K : ℕ ↦ (r * ((K + 1 : ℕ) : ℝ)) ^ p *
      Real.exp (-(r * ((K + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := hcore.comp harg
  simpa only [mul_zero] using hcomp.const_mul (Real.exp r / r ^ p)

/-- **`ITCE3a` (`fourDim_exponent_threshold_exists_rho`):**
    **Exact `d`-Dimensional Exponent Threshold `θ < 1 + κ / d` and 4D `θ < 3 / 2` Theorem
    (`Reading Log §53.5`):**
    1. For any dimension `d > 0`, discrepancy exponent `κ > 0`, and a priori mixing exponent
       `θ < 1 + κ / d`, there exists an explicit terminal-box exponent `ρ > 0` with `θ < 1 + ρ`
       and `d * ρ < κ` such that for any blocking factor `L ≥ 2`, `C_mix ≥ 0`, `C_H ≥ 0`, `p : ℕ`,
       and terminal side `m_K := Nat.ceil ((L : ℝ) ^ (ρ * (K : ℝ)))`:
       * `C_mix * (K + 1)^p * L^{θ K} / (L^K * m_K) → 0` (depth-`K` box beats a priori mixing);
       * `C_H * m_K^d * L^{-κ K} → 0` (integrated two-cutoff comparison error vanishes);
    2. In 4D (`d = 4`, `κ = 2 - υ`, `0 < υ < 2`): `θ < 1 + (2 - υ) / 4` implies `θ < 3 / 2`,
       and conversely every `θ < 3 / 2` admits `0 < υ < 2` with `θ < 1 + (2 - υ) / 4`. -/
theorem fourDim_exponent_threshold_exists_rho
    {d : ℕ} (hd : 0 < d) {κ θ : ℝ} (hκ : 0 < κ) (hθ : θ < 1 + κ / (d : ℝ)) :
    (∃ ρ : ℝ, 0 < ρ ∧ θ < 1 + ρ ∧ (d : ℝ) * ρ < κ ∧
      ∀ {L : ℕ}, 2 ≤ L → ∀ {C_mix C_H : ℝ}, 0 ≤ C_mix → 0 ≤ C_H → ∀ (p : ℕ),
        let m_K : ℕ → ℕ := fun K ↦ Nat.ceil ((L : ℝ) ^ (ρ * (K : ℝ)))
        Tendsto (fun K : ℕ ↦
          C_mix * ((K + 1 : ℕ) : ℝ) ^ p * (L : ℝ) ^ (θ * (K : ℝ)) /
            ((L : ℝ) ^ (K : ℝ) * (m_K K : ℝ))) atTop (𝓝 0) ∧
        Tendsto (fun K : ℕ ↦
          C_H * (m_K K : ℝ) ^ d * (L : ℝ) ^ (-κ * (K : ℝ))) atTop (𝓝 0)) ∧
    (∀ {υ : ℝ}, 0 < υ → υ < 2 → θ < 1 + (2 - υ) / 4 → θ < 3 / 2) ∧
    (∀ {θ4 : ℝ}, θ4 < 3 / 2 → ∃ υ : ℝ, 0 < υ ∧ υ < 2 ∧ θ4 < 1 + (2 - υ) / 4) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set ρ : ℝ := (max 0 (θ - 1) + κ / (d : ℝ)) / 2
  have hmax_lt : max 0 (θ - 1) < κ / (d : ℝ) := max_lt (div_pos hκ hd_pos) (by linarith)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [le_max_left (0 : ℝ) (θ - 1)]
  have hθ_lt : θ < 1 + ρ := by dsimp [ρ]; linarith [le_max_right (0 : ℝ) (θ - 1)]
  have hdρ_lt : (d : ℝ) * ρ < κ := by
    have hρ_lt : ρ < κ / (d : ℝ) := by dsimp [ρ]; linarith
    exact (lt_div_iff₀ hd_pos).mp hρ_lt |> fun h ↦ by linarith
  refine ⟨⟨ρ, hρ_pos, hθ_lt, hdρ_lt, fun {L} hL {C_mix C_H} hCmix hCH p ↦ ?_⟩,
    fun hυ0 _ hlt ↦ by linarith,
    fun {θ4} hθ4 ↦ ⟨min 1 (2 * (3 / 2 - θ4)), lt_min one_pos (by linarith),
      (min_le_left _ _).trans_lt (by norm_num), by linarith [min_le_right 1 (2 * (3 / 2 - θ4))]⟩⟩
  intro m_K
  have hL_gt1 : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hm_ge : ∀ K : ℕ, (L : ℝ) ^ (ρ * (K : ℝ)) ≤ (m_K K : ℝ) :=
    fun K ↦ Nat.le_ceil ((L : ℝ) ^ (ρ * (K : ℝ)))
  have hm_pos : ∀ K : ℕ, (0 : ℝ) < (m_K K : ℝ) :=
    fun K ↦ lt_of_lt_of_le (Real.rpow_pos_of_pos hL_pos _) (hm_ge K)
  have hm_le : ∀ K : ℕ, (m_K K : ℝ) ≤ 2 * (L : ℝ) ^ (ρ * (K : ℝ)) := fun K ↦ by
    have hge1 : (1 : ℝ) ≤ (L : ℝ) ^ (ρ * (K : ℝ)) :=
      Real.one_le_rpow hL_gt1.le (mul_nonneg hρ_pos.le (Nat.cast_nonneg K))
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ (ρ * (K : ℝ)))
    linarith
  constructor
  · have hα : 0 < 1 + ρ - θ := by linarith
    have hdom := (tendsto_pow_mul_rpow_neg_zero hL hα p).const_mul C_mix
    rw [mul_zero] at hdom
    refine squeeze_zero (fun K ↦ by positivity) (fun K ↦ ?_) hdom
    have hden_ge : (L : ℝ) ^ (K : ℝ) * (L : ℝ) ^ (ρ * (K : ℝ)) ≤
        (L : ℝ) ^ (K : ℝ) * (m_K K : ℝ) :=
      mul_le_mul_of_nonneg_left (hm_ge K) (Real.rpow_pos_of_pos hL_pos _).le
    have hdiv_le : C_mix * ((K + 1 : ℕ) : ℝ) ^ p * (L : ℝ) ^ (θ * (K : ℝ)) /
          ((L : ℝ) ^ (K : ℝ) * (m_K K : ℝ)) ≤
        C_mix * ((K + 1 : ℕ) : ℝ) ^ p * (L : ℝ) ^ (θ * (K : ℝ)) /
          ((L : ℝ) ^ (K : ℝ) * (L : ℝ) ^ (ρ * (K : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    refine hdiv_le.trans_eq ?_
    rw [← Real.rpow_add hL_pos, mul_div_assoc, ← Real.rpow_sub hL_pos, mul_assoc]
    congr 2; ring
  · have hβ : 0 < κ - (d : ℝ) * ρ := by linarith
    have hdom := (tendsto_pow_mul_rpow_neg_zero hL hβ 0).const_mul (C_H * (2 : ℝ) ^ d)
    simp only [pow_zero, one_mul, mul_zero] at hdom
    refine squeeze_zero (fun K ↦ by positivity) (fun K ↦ ?_) hdom
    have hpow_le : (m_K K : ℝ) ^ d ≤ (2 : ℝ) ^ d * (L : ℝ) ^ ((d : ℝ) * ρ * (K : ℝ)) := by
      have h1 := pow_le_pow_left₀ (hm_pos K).le (hm_le K) d
      rw [mul_pow, ← Real.rpow_natCast ((L : ℝ) ^ (ρ * (K : ℝ))) d,
        ← Real.rpow_mul hL_pos.le] at h1
      refine h1.trans_eq ?_
      congr 2; ring
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCH)
      (Real.rpow_pos_of_pos hL_pos (-κ * (K : ℝ))).le
    refine hmul.trans_eq ?_
    rw [← mul_assoc C_H, mul_assoc (C_H * (2 : ℝ) ^ d), ← Real.rpow_add hL_pos]
    congr 2; ring

/-- **`ITCE3b` (`fourDim_traceSmallBox_transfers_swapDefect_to_hcold`):**
    **4D `prop:trace-small-box` Transfer to `GSC4a` `hcold` (`Reading Log §53.5`):**
    From ONE a priori mixing length `X_K = C_mix * (K + 1)^p * 2^{θ K}` with `θ < 1 + (2 - υ) / 4`
    (`υ < 2`, hence `θ < 3 / 2` when `0 < υ`) giving `swapDefect4D ≤ 1 / 160` above `C_box * X_K`,
    PLUS the two-cutoff swap-defect comparison `|Δ_N - Δ_K| ≤ C_H * m_term⁴ * 2^{-(2 - υ) K}` at
    common terminal side `m_term`, there exist ONE reference depth `K₀ : ℕ` and ONE fixed
    physical coarse side `M₀ > 0` (independent of `N`) such that:
    1. For **EVERY** finer cutoff `N ≥ K₀`:
       `swapDefect4D G s (β N) (dyadicConfBase M₀ N) ≤ 1 / 80`;
    2. Shifted directly to `GSC4a` `hcold` with `M₀' := dyadicConfBase M₀ K₀` (`0 < M₀'`):
       `∀ m : ℕ, swapDefect4D G s (β (K₀ + m)) (dyadicConfBase M₀' m) ≤ 1 / 80`. -/
theorem fourDim_traceSmallBox_transfers_swapDefect_to_hcold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℕ → ℝ)
    {υ θ C_mix C_box C_H : ℝ} (hυ2 : υ < 2)
    (hθ : θ < 1 + (2 - υ) / 4) (hCmix : 0 ≤ C_mix) (hCbox : 0 < C_box) (hCH : 0 ≤ C_H)
    (p : ℕ)
    (h_apriori : ∀ (K L_fine : ℕ), 0 < L_fine →
      C_box * (C_mix * ((K + 1 : ℕ) : ℝ) ^ p * (2 : ℝ) ^ (θ * (K : ℝ))) ≤ (L_fine : ℝ) →
      swapDefect4D G s (β K) L_fine ≤ 1 / 160)
    (h_comp : ∀ (K N m_term : ℕ), K ≤ N → 0 < m_term →
      |swapDefect4D G s (β N) (dyadicConfBase m_term N) -
        swapDefect4D G s (β K) (dyadicConfBase m_term K)| ≤
        C_H * (m_term : ℝ) ^ 4 * (2 : ℝ) ^ (-(2 - υ) * (K : ℝ))) :
    ∃ (K₀ M₀ : ℕ), 0 < M₀ ∧
      (∀ N : ℕ, K₀ ≤ N → swapDefect4D G s (β N) (dyadicConfBase M₀ N) ≤ 1 / 80) ∧
      (0 < dyadicConfBase M₀ K₀ ∧
        ∀ m : ℕ, swapDefect4D G s (β (K₀ + m))
          (dyadicConfBase (dyadicConfBase M₀ K₀) m) ≤ 1 / 80) := by
  have hκ : 0 < 2 - υ := by linarith
  have hθ' : θ < 1 + (2 - υ) / ((4 : ℕ) : ℝ) := by norm_num; linarith
  obtain ⟨⟨ρ, hρ_pos, _, _, hlim⟩, _, _⟩ :=
    fourDim_exponent_threshold_exists_rho (d := 4) (by decide : 0 < 4) hκ hθ'
  obtain ⟨hlim_mix, hlim_err⟩ := hlim (L := 2) (by decide) hCmix hCH p
  let m_K : ℕ → ℕ := fun K ↦ Nat.ceil ((2 : ℝ) ^ (ρ * (K : ℝ)))
  have hev_mix : ∀ᶠ K : ℕ in atTop,
      C_mix * ((K + 1 : ℕ) : ℝ) ^ p * (2 : ℝ) ^ (θ * (K : ℝ)) /
        ((2 : ℝ) ^ (K : ℝ) * (m_K K : ℝ)) < 1 / C_box :=
    hlim_mix.eventually (Iio_mem_nhds (one_div_pos.mpr hCbox))
  have hev_err : ∀ᶠ K : ℕ in atTop,
      C_H * (m_K K : ℝ) ^ 4 * (2 : ℝ) ^ (-(2 - υ) * (K : ℝ)) < 1 / 160 :=
    hlim_err.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨K₀, hK₀_mix, hK₀_err⟩ := (hev_mix.and hev_err).exists
  set M₀ : ℕ := m_K K₀
  have hM₀_pos : 0 < M₀ := by
    dsimp [M₀, m_K]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos zero_lt_two _)
  have hLK_pos : 0 < dyadicConfBase M₀ K₀ := dyadicConfBase_pos hM₀_pos K₀
  have hbase_cast : (dyadicConfBase M₀ K₀ : ℝ) = (2 : ℝ) ^ (K₀ : ℝ) * (M₀ : ℝ) := by
    unfold dyadicConfBase
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hden_pos : 0 < (2 : ℝ) ^ (K₀ : ℝ) * (M₀ : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Nat.cast_pos.mpr hM₀_pos)
  have hapr_cond : C_box * (C_mix * ((K₀ + 1 : ℕ) : ℝ) ^ p * (2 : ℝ) ^ (θ * (K₀ : ℝ))) ≤
      (dyadicConfBase M₀ K₀ : ℝ) := by
    rw [hbase_cast]
    have h1 := (div_lt_iff₀ hden_pos).mp hK₀_mix
    have h2 := mul_lt_mul_of_pos_left h1 hCbox
    have h3 : C_box * (1 / C_box * ((2 : ℝ) ^ (K₀ : ℝ) * (M₀ : ℝ))) =
        (2 : ℝ) ^ (K₀ : ℝ) * (M₀ : ℝ) := by field_simp [hCbox.ne']
    linarith
  have hcold_K₀ : swapDefect4D G s (β K₀) (dyadicConfBase M₀ K₀) ≤ 1 / 160 :=
    h_apriori K₀ (dyadicConfBase M₀ K₀) hLK_pos hapr_cond
  have hN_cold : ∀ N : ℕ, K₀ ≤ N → swapDefect4D G s (β N) (dyadicConfBase M₀ N) ≤ 1 / 80 := by
    intro N hKN
    have hd := h_comp K₀ N M₀ hKN hM₀_pos
    have hup := (abs_le.mp hd).2
    linarith
  refine ⟨K₀, M₀, hM₀_pos, hN_cold, hLK_pos, fun m ↦ ?_⟩
  have hside_eq : dyadicConfBase (dyadicConfBase M₀ K₀) m = dyadicConfBase M₀ (K₀ + m) := by
    unfold dyadicConfBase
    rw [pow_add]
    ring
  rw [hside_eq]
  exact hN_cold (K₀ + m) (Nat.le_add_right K₀ m)

/-- **`ITCE3c` (`unique_continuum_limit_of_integrated_twoCutoff_and_hcold`):**
    **Direct Weld into `UniqueCauchyLimitAndFlow4D.symanzik_ir_unique_continuum_limit`:**
    Given a physical confinement scale `ℓ_conf > 0`, fixed coarse side `M₀' > 0`, growing IR
    exponent `k_ir : ℕ → ℕ` (`∀ m, m ≤ k_ir m`), and off-diagonal lattice Schwinger functionals
    `S_lat` obeying the integrated two-cutoff UV + uniform-`hcold` IR step bound at physical mass
    gap `Δ₀ = log(20 / 17) / ℓ_conf`:
    1. Both the dyadic spacing `twoLoopSpacing ℓ_conf M₀'` and the physical-box IR tail
       `exp(-Δ₀ * (twoLoopTorusSide M₀' k_ir N * twoLoopSpacing ℓ_conf M₀' N))` are summable;
    2. There exists a **UNIQUE** full-sequence continuum limit `S_cont` (zero subsequences!),
       every strictly increasing subsequence converges to `S_cont`, and normalization, shift,
       permutation, `O(4)` invariance, reflection positivity (`OS2`), and non-vanishing
       `ursellCumulant4` pass to `S_cont`. -/
theorem unique_continuum_limit_of_integrated_twoCutoff_and_hcold
    (S_lat : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀' : ℕ} (hM₀' : 0 < M₀')
    (k_ir : ℕ → ℕ) (hk_ge : ∀ m : ℕ, m ≤ k_ir m)
    (q : ℕ)
    (C_UV C_IR : ∀ n : ℕ, OffDiagSchwartzSubmodule n → ℝ)
    (hC_UV_nn : ∀ n F, 0 ≤ C_UV n F) (hC_IR_nn : ∀ n F, 0 ≤ C_IR n F)
    (hstep_ic : ∀ (N n : ℕ) (F : OffDiagSchwartzSubmodule n),
      ‖S_lat (N + 1) n F - S_lat N n F‖ ≤
        C_UV n F * symanzikUVWeight q (twoLoopSpacing ℓ_conf M₀' N) +
        C_IR n F * Real.exp (-(Real.log (20 / 17 : ℝ) / ℓ_conf) *
          ((twoLoopTorusSide M₀' k_ir N : ℝ) * twoLoopSpacing ℓ_conf M₀' N))) :
    let Δ₀ := Real.log (20 / 17 : ℝ) / ℓ_conf
    let a := twoLoopSpacing ℓ_conf M₀'
    let L_phys : ℕ → ℝ := fun N ↦ (twoLoopTorusSide M₀' k_ir N : ℝ) * a N
    0 < Δ₀ ∧ Summable a ∧ Summable (fun N ↦ Real.exp (-Δ₀ * L_phys N)) ∧
    ∃! S_cont : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
      (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun N : ℕ ↦ S_lat N n F) atTop (𝓝 (S_cont n F))) ∧
      (∀ (ν : ℕ → ℕ), StrictMono ν → ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun k : ℕ ↦ S_lat (ν k) n F) atTop (𝓝 (S_cont n F))) ∧
      (∀ (M n : ℕ) (F : OffDiagSchwartzSubmodule n),
        ‖S_cont n F - S_lat M n F‖ ≤
          ∑' k : ℕ, (C_UV n F * symanzikUVWeight q (a (M + k)) +
            C_IR n F * Real.exp (-Δ₀ * L_phys (M + k)))) ∧
      ((∀ N F, S_lat N 0 F = F.1 0) → ∀ F, S_cont 0 F = F.1 0) ∧
      ((∀ N n v F, S_lat N n (offDiagShiftN n v F) = S_lat N n F) →
        ∀ n v F, S_cont n (offDiagShiftN n v F) = S_cont n F) ∧
      ((∀ N n σ F, S_lat N n (offDiagPermN n σ F) = S_lat N n F) →
        ∀ n σ F, S_cont n (offDiagPermN n σ F) = S_cont n F) ∧
      ((∀ N n R F, S_lat N n (offDiagO4N n R F) = S_lat N n F) →
        ∀ n R F, S_cont n (offDiagO4N n R F) = S_cont n F) ∧
      ((∀ N R hR t₀ ht₀ f hf_bdd hf_pos,
          0 ≤ (S_lat N 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re) →
        ∀ R hR t₀ ht₀ f hf_bdd hf_pos,
          0 ≤ (S_cont 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re) ∧
      (∀ (T : SeparatedTestQuadruple4D) {δ₄ : ℝ}, 0 < δ₄ →
        (∀ᶠ N in atTop, δ₄ ≤ ‖ursellCumulant4 (S_lat N) T‖) →
        δ₄ ≤ ‖ursellCumulant4 S_cont T‖ ∧ ursellCumulant4 S_cont T ≠ 0) := by
  intro Δ₀ a L_phys
  have hlog_pos : 0 < Real.log (20 / 17 : ℝ) := Real.log_pos (by norm_num)
  have hΔ₀_pos : 0 < Δ₀ := div_pos hlog_pos hℓ
  have ha_pos : ∀ N : ℕ, 0 < a N := (twoLoopSpacing_properties hℓ hM₀').1
  have ha_sum : Summable a := by
    have heq : a = fun N : ℕ ↦ (ℓ_conf / (M₀' : ℝ)) * ((1 / 2 : ℝ) ^ N) := funext fun N ↦ by
      dsimp only [a, twoLoopSpacing, dyadicConfBase]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
      field_simp [(Nat.cast_pos.mpr hM₀').ne', (pow_pos (two_pos : (0 : ℝ) < 2) N).ne']
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hIR_sum : Summable (fun N : ℕ ↦ Real.exp (-Δ₀ * L_phys N)) := by
    have hL_eq : ∀ N : ℕ, L_phys N = 2 * ((2 : ℝ) ^ k_ir N) * ℓ_conf := fun N ↦ by
      dsimp only [L_phys, a, twoLoopTorusSide, twoLoopSpacing]
      have hbase_pos : (0 : ℝ) < (dyadicConfBase M₀' N : ℝ) :=
        Nat.cast_pos.mpr (dyadicConfBase_pos hM₀' N)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [hbase_pos.ne']
    have hdom : Summable (fun N : ℕ ↦ (17 / 20 : ℝ) ^ N) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun N ↦ (Real.exp_pos _).le) (fun N ↦ ?_) hdom
    rw [hL_eq N]
    have hprod_eq : -Δ₀ * (2 * (2 : ℝ) ^ k_ir N * ℓ_conf) =
        -(2 * (2 : ℝ) ^ k_ir N) * Real.log (20 / 17 : ℝ) := by
      dsimp only [Δ₀]; field_simp [hℓ.ne']
    rw [hprod_eq]
    have h17_eq : (17 / 20 : ℝ) ^ N = Real.exp (-(N : ℝ) * Real.log (20 / 17 : ℝ)) := by
      have hinv : (17 / 20 : ℝ) = (20 / 17 : ℝ)⁻¹ := by norm_num
      rw [hinv, inv_pow, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 20 / 17), ← Real.exp_neg]
      congr 1; ring
    rw [h17_eq]
    refine Real.exp_le_exp.mpr ?_
    have h2pow_ge : (N : ℝ) ≤ 2 * (2 : ℝ) ^ k_ir N := by
      have hnat : N ≤ 2 ^ k_ir N := (hk_ge N).trans (Nat.lt_two_pow_self.le)
      have hcast : (N : ℝ) ≤ (2 : ℝ) ^ k_ir N := by exact_mod_cast hnat
      linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (k_ir N)]
    nlinarith
  exact ⟨hΔ₀_pos, ha_sum, hIR_sum,
    symanzik_ir_unique_continuum_limit S_lat a L_phys q hΔ₀_pos ha_pos ha_sum hIR_sum
      C_UV C_IR hC_UV_nn hC_IR_nn hstep_ic⟩

end FourDimExponentAndContinuumWeld


/-!
## Section 4 (`ITCE4`): Borderline Exponent Foil (`θ = 3 / 2`), Signed-Cover Zero-Crossing Foil,
and Concrete `SU2Group` `linkHaar4D (cube4 2)` Witness
-/

section TwoSidedFoilsAndSU2Witness

private lemma mandatoryCovers4D_singleton_zero_cube2 :
    mandatoryCovers4D (cube4 2) ({(0 : Site4D (cube4 2))} : Finset _) =
      (Finset.univ.filter fun γ : Finset (Site4D (cube4 2)) ↦
        (0 : Site4D (cube4 2)) ∈ γ).image (fun γ ↦ ({γ} : Finset (Finset (Site4D (cube4 2))))) := by
  ext 𝒞
  rw [mem_mandatoryCovers4D_iff, Finset.mem_image]
  constructor
  · rintro ⟨hseed, hdisj, hcov⟩
    obtain ⟨γ₀, hγ₀𝒞, h0γ₀⟩ := Finset.mem_biUnion.mp (hcov (Finset.mem_singleton_self 0))
    have h𝒞_eq : 𝒞 = {γ₀} := by
      ext γ
      rw [Finset.mem_singleton]
      constructor
      · intro hγ
        by_contra hne
        obtain ⟨x, hx⟩ := hseed γ hγ
        obtain ⟨hxγ, hx0⟩ := Finset.mem_inter.mp hx
        rw [Finset.mem_singleton] at hx0
        subst hx0
        exact Finset.disjoint_left.mp (hdisj γ hγ γ₀ hγ₀𝒞 hne) hxγ h0γ₀
      · rintro rfl; exact hγ₀𝒞
    exact ⟨γ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0γ₀⟩, h𝒞_eq.symm⟩
  · rintro ⟨γ₀, hγ₀, rfl⟩
    have h0γ₀ : (0 : Site4D (cube4 2)) ∈ γ₀ := (Finset.mem_filter.mp hγ₀).2
    refine ⟨fun γ hγ ↦ ?_, fun γ₁ h₁ γ₂ h₂ hne ↦ ?_, fun x hx ↦ ?_⟩
    · rw [Finset.mem_singleton] at hγ; subst hγ
      exact ⟨0, Finset.mem_inter.mpr ⟨h0γ₀, Finset.mem_singleton_self 0⟩⟩
    · rw [Finset.mem_singleton] at h₁ h₂; exact absurd (h₁.trans h₂.symm) hne
    · rw [Finset.mem_singleton] at hx; subst hx
      exact Finset.mem_biUnion.mpr ⟨γ₀, Finset.mem_singleton_self γ₀, h0γ₀⟩

/-- **`ITCE4` (`integratedTwoCutoff_exponent_and_signedCover_foils`):**
    Two-sided controls certifying sharpness and non-vacuity:
    1. **Borderline Exponent Obstruction (`§53.5`):** In 4D (`κ = 2`),
       `¬ ∃ ρ ≥ 0, (3 / 2 : ℝ) < 1 + ρ ∧ 4 * ρ < 2`, and in general dimension `d > 0`,
       `¬ ∃ ρ ≥ 0, 1 + κ / d < 1 + ρ ∧ d * ρ < κ`;
    2. **Signed Mandatory-Cover Zero-Crossing Foil:** On `cube4 2` with `D = {0}`, explicit signed
       weights `w̃` satisfy `mandatoryCoverSum4D (cube4 2) {0} w̃ = 0` (making pointwise `log Ξ̃`
       undefined) while `mandatoryCoverSum4D (cube4 2) {0} w_base = 1 > 0`;
    3. **Concrete `SU2Group` `linkHaar4D SU2Group (cube4 2)` Wilson Realization:** For every
       `β : ℝ`, `ITCE1e` applies directly on `wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β`
       over `cube4 2`, giving exact error `0` at `D = ∅` and finite bound `≤ Real.exp 1 - 1`
       across the signed zero-crossing `w̃` at `D = {0}`. -/
theorem integratedTwoCutoff_exponent_and_signedCover_foils :
    (¬ ∃ ρ : ℝ, 0 ≤ ρ ∧ (3 / 2 : ℝ) < 1 + ρ ∧ 4 * ρ < 2) ∧
    (∀ {d : ℕ} {κ : ℝ}, 0 < d → 0 < κ →
      ¬ ∃ ρ : ℝ, 0 ≤ ρ ∧ 1 + κ / (d : ℝ) < 1 + ρ ∧ (d : ℝ) * ρ < κ) ∧
    (let x₀ : Site4D (cube4 2) := 0
     let x₁ : Site4D (cube4 2) := Function.update (0 : Site4D (cube4 2)) 0 1
     let w_base : Finset (Site4D (cube4 2)) → ℝ := fun γ ↦ if γ = {x₀} then 1 else 0
     let w_sign : Finset (Site4D (cube4 2)) → ℝ :=
       fun γ ↦ if γ = {x₀} then 1 else if γ = {x₀, x₁} then -1 else 0
     mandatoryCoverSum4D (cube4 2) {x₀} w_base = 1 ∧
     mandatoryCoverSum4D (cube4 2) {x₀} w_sign = 0 ∧
     ∀ β : ℝ,
       let X : (Link4D (cube4 2) → SU2Group) → ℝ := fun U ↦
         ∑ p : Plaquette4D (cube4 2),
           β * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)
       let Z₀ := wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 2)
       (∫ U, Real.exp (X U) *
           |mandatoryCoverSum4D (cube4 2) ∅ w_sign - mandatoryCoverSum4D (cube4 2) ∅ w_base|
           ∂(linkHaar4D SU2Group (cube4 2))) / Z₀ = 0 ∧
       (∫ U, Real.exp (X U) *
           |mandatoryCoverSum4D (cube4 2) {x₀} w_sign - mandatoryCoverSum4D (cube4 2) {x₀} w_base|
           ∂(linkHaar4D SU2Group (cube4 2))) / Z₀ ≤ Real.exp 1 - 1) := by
  have hfoil4 : ¬ ∃ ρ : ℝ, 0 ≤ ρ ∧ (3 / 2 : ℝ) < 1 + ρ ∧ 4 * ρ < 2 := by
    rintro ⟨ρ, _, h1, h2⟩; linarith
  have hfoild : ∀ {d : ℕ} {κ : ℝ}, 0 < d → 0 < κ →
      ¬ ∃ ρ : ℝ, 0 ≤ ρ ∧ 1 + κ / (d : ℝ) < 1 + ρ ∧ (d : ℝ) * ρ < κ := by
    intro d κ hd _ ⟨ρ, _, h1, h2⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hρ : κ / (d : ℝ) < ρ := by linarith
    have hm := (div_lt_iff₀ hd_pos).mp hρ
    linarith
  refine ⟨hfoil4, hfoild, ?_⟩
  intro x₀ x₁ w_base w_sign
  have hx01 : x₁ ≠ x₀ := by
    intro heq
    have h0 := congrFun heq 0
    dsimp [x₀, x₁] at h0
    rw [Function.update_self] at h0
    have hval := congrArg ZMod.val h0
    exact absurd hval (by decide)
  have hpair_ne : ({x₀, x₁} : Finset (Site4D (cube4 2))) ≠ {x₀} := by
    intro heq
    have hm : x₁ ∈ ({x₀} : Finset (Site4D (cube4 2))) := by
      rw [← heq]; simp
    exact hx01 (Finset.mem_singleton.mp hm)
  have hsum_eq : ∀ w : Finset (Site4D (cube4 2)) → ℝ,
      mandatoryCoverSum4D (cube4 2) {x₀} w =
        ∑ γ ∈ Finset.univ.filter (fun γ : Finset (Site4D (cube4 2)) ↦ x₀ ∈ γ), w γ := fun w ↦ by
    unfold mandatoryCoverSum4D
    rw [mandatoryCovers4D_singleton_zero_cube2, Finset.sum_image]
    · refine Finset.sum_congr rfl fun γ _ ↦ Finset.prod_singleton w γ
    · intro a _ b _ hab
      exact Finset.singleton_injective hab
  have hbase_eq : mandatoryCoverSum4D (cube4 2) {x₀} w_base = 1 := by
    rw [hsum_eq w_base]
    rw [Finset.sum_eq_single ({x₀} : Finset (Site4D (cube4 2)))]
    · simp [w_base]
    · intro γ _ hne; simp [w_base, hne]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ({x₀} : Finset (Site4D (cube4 2))),
        Finset.mem_singleton_self x₀⟩) hnot
  have hsign_eq : mandatoryCoverSum4D (cube4 2) {x₀} w_sign = 0 := by
    rw [hsum_eq w_sign]
    let S0 : Finset (Finset (Site4D (cube4 2))) :=
      Finset.univ.filter fun γ : Finset (Site4D (cube4 2)) ↦ x₀ ∈ γ
    have hm1 : ({x₀} : Finset (Site4D (cube4 2))) ∈ S0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self x₀⟩
    have hm2 : ({x₀, x₁} : Finset (Site4D (cube4 2))) ∈ S0.erase {x₀} :=
      Finset.mem_erase.mpr ⟨hpair_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    rw [← Finset.add_sum_erase S0 w_sign hm1, ← Finset.add_sum_erase (S0.erase {x₀}) w_sign hm2]
    have hrest : ∑ γ ∈ (S0.erase {x₀}).erase {x₀, x₁}, w_sign γ = 0 := by
      refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      have hne2 : γ ≠ {x₀, x₁} := (Finset.mem_erase.mp hγ).1
      have hne1 : γ ≠ {x₀} := (Finset.mem_erase.mp (Finset.mem_erase.mp hγ).2).1
      simp [w_sign, hne1, hne2]
    rw [hrest, add_zero]
    simp [w_sign, hpair_ne]
  refine ⟨hbase_eq, hsign_eq, fun β ↦ ?_⟩
  intro X Z₀
  have hZ₀_pos : 0 < Z₀ := wilsonPartition4D_pos SU2Group
    (continuous_charPlaq SU2Group su2FundRep) β (cube4 2)
  have hexp_eq : ∀ U : Link4D (cube4 2) → SU2Group,
      Real.exp (X U) = wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U := fun U ↦ by
    dsimp only [X]
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [Finset.mul_sum]
  constructor
  · have h0 : mandatoryCoverSum4D (cube4 2) ∅ w_sign -
        mandatoryCoverSum4D (cube4 2) ∅ w_base = 0 := by
      rw [(mandatoryCover_empty_and_disjoint_split (cube4 2) ∅ 0 w_sign).2.1,
        (mandatoryCover_empty_and_disjoint_split (cube4 2) ∅ 0 w_base).2.1, sub_self]
    simp [h0]
  · rw [hsign_eq, hbase_eq]
    have habs : |(0 : ℝ) - 1| = 1 := by norm_num
    rw [habs]
    simp_rw [mul_one, hexp_eq]
    have hdiv1 : (∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U
        ∂(linkHaar4D SU2Group (cube4 2))) / Z₀ = 1 := by
      dsimp only [Z₀]; unfold wilsonPartition4D
      exact div_self hZ₀_pos.ne'
    rw [hdiv1]
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith

end TwoSidedFoilsAndSU2Witness

end

end Aperanton.IntegratedTwoCutoffAndExponent4D
