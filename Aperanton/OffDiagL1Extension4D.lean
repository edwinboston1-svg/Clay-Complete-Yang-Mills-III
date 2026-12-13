/-
  Aperanton/OffDiagL1Extension4D.lean -- ROW E2 OF THE CLAY SPEC PAGE'S SECTION 56: A FAMILY WITH THE
  LAW `l1` IS, ON EVERY SHELL, THE RESTRICTION OF A CONTINUOUS LINEAR FUNCTIONAL ON `L¹`; SO THE
  FAMILY COMMUTES WITH A SUPERPOSITION.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 56
  (staked alone, `b2a18acd41`, 2026-11-18 10:16 EST, before any line of this file), row E2.

  The objects, for an order `n` and a width `δ`.
   `clsCLM n`: the class in `L¹` of a Schwartz function on the configurations of `n` points, as a
   continuous linear map (Mathlib's `SchwartzMap.toLpCLM`); `norm_clsCLM`: its norm is `∫ |G|`.
   `shellS n δ`: the off-diagonal test functions that vanish off the shell `δ`, a submodule of
   the Schwartz space.
   `svN S n G`: the family on every Schwartz function: `S n G` on an off-diagonal test function,
   `0` on the others.

  What is proved, for a family `S` with the four properties (only the law `l1` is used).
   E2, first sentence  `exists_l1_extension`: for `δ > 0` there is a continuous linear functional
       `Sb` on `L¹` with `Sb [G] = S n G` for every `G` of `shellS n δ`.  The classes of the shell
       form a subspace of `L¹`; a Schwartz function is determined by its class, so `[G] ↦ S n G` is
       a linear functional on it, bounded by the constant of `l1`; Hahn-Banach.
   E2, second sentence  `superposition`: for a measure space `P`, a weight `ω` and Schwartz
       functions `Ψ u` with `Ψ u ∈ shellS n δ` wherever `ω u ≠ 0`, `u ↦ ω(u) [Ψ u]` Bochner
       integrable in `L¹`, and `F ∈ shellS n δ` with `[F] = ∫ ω(u) [Ψ u] du`:
           `S n F = ∫ ω(u) S n (Ψ u) du`.
   E2, for two superpositions  `superposition_eq`: two superpositions of classes of the shell
       that are one element of `L¹` give the same superposition of the family.
   E2, the limit  `superposition_tendsto`: if `[F] = lim_k ∫ ω_k(u) [Ψ_k u] du` in `L¹`, then
           `S n F = lim_k ∫ ω_k(u) S n (Ψ_k u) du`.
   `svN_bound`: the bound of `l1` in the words of `svN`.

  Against the stake: the functional is on the whole of `L¹` (Hahn-Banach) and not only on the
  closure of the classes of the shell; the stake's functional on the closure is its restriction,
  and its values off the closure are not used and are not unique.
  NOT proved here: anything about the datum (rows E4, E6, E7); that the family is a function at
  the Euclidean points.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OSSeparable4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped Classical

namespace Aperanton.OffDiagL1

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum

noncomputable section

/-! ## The classes in `L¹` -/

/-- `L¹` of the configurations of `n` points. -/
abbrev L1N (n : ℕ) : Type := Lp ℂ 1 (volume : Measure (SpacetimeN n))

/-- The class in `L¹` of a Schwartz function, as a continuous linear map. -/
def clsCLM (n : ℕ) : SchwartzMap (SpacetimeN n) ℂ →L[ℂ] L1N n :=
  SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (SpacetimeN n))

lemma clsCLM_apply (n : ℕ) (G : SchwartzMap (SpacetimeN n) ℂ) :
    clsCLM n G = G.toLp 1 volume := rfl

lemma norm_clsCLM (n : ℕ) (G : SchwartzMap (SpacetimeN n) ℂ) :
    ‖clsCLM n G‖ = ∫ x : SpacetimeN n, ‖G x‖ := SchwartzMap.norm_toLp_one

/-- A Schwartz function is determined by its class. -/
lemma clsCLM_injective (n : ℕ) : Function.Injective (clsCLM n) := fun G G' h ↦
  SchwartzMap.injective_toLp 1 (volume : Measure (SpacetimeN n)) h

/-! ## The shell -/

/-- The off-diagonal test functions that vanish off the shell `δ`, as a submodule of the Schwartz
space. -/
def shellS (n : ℕ) (δ : ℝ) : Submodule ℂ (SchwartzMap (SpacetimeN n) ℂ) where
  carrier := {G | G ∈ OffDiagSchwartzSubmodule n ∧
    ∀ x : SpacetimeN n, G x ≠ 0 → x ∈ offDiagShell4D n δ}
  zero_mem' := ⟨Submodule.zero_mem _, fun x hx ↦ (hx rfl).elim⟩
  add_mem' := by
    rintro G₁ G₂ ⟨h₁, k₁⟩ ⟨h₂, k₂⟩
    refine ⟨Submodule.add_mem _ h₁ h₂, fun x hx ↦ ?_⟩
    by_cases h1 : G₁ x = 0
    · refine k₂ x fun h2 ↦ hx ?_
      show G₁ x + G₂ x = 0
      rw [h1, h2, add_zero]
    · exact k₁ x h1
  smul_mem' := by
    rintro c G ⟨h, k⟩
    refine ⟨Submodule.smul_mem _ c h, fun x hx ↦ k x fun h0 ↦ hx ?_⟩
    show c • G x = 0
    rw [h0, smul_zero]

lemma mem_shellS {n : ℕ} {δ : ℝ} {G : SchwartzMap (SpacetimeN n) ℂ} :
    G ∈ shellS n δ ↔ G ∈ OffDiagSchwartzSubmodule n ∧
      ∀ x : SpacetimeN n, G x ≠ 0 → x ∈ offDiagShell4D n δ := Iff.rfl

lemma shellS_le (n : ℕ) (δ : ℝ) : shellS n δ ≤ OffDiagSchwartzSubmodule n := fun _ h ↦
  (mem_shellS.mp h).1

/-- An off-diagonal test function that vanishes off the shell is in the shell. -/
lemma mem_shellS_of_val {n : ℕ} {δ : ℝ} (F : OffDiagSchwartzSubmodule n)
    (hF : ∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) : F.1 ∈ shellS n δ :=
  mem_shellS.mpr ⟨F.2, hF⟩

/-! ## The family on every Schwartz function -/

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- The family on every Schwartz function: its value on an off-diagonal test function, `0` on the
others. -/
def svN (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) (n : ℕ)
    (G : SchwartzMap (SpacetimeN n) ℂ) : ℂ :=
  if h : G ∈ OffDiagSchwartzSubmodule n then S n ⟨G, h⟩ else 0

lemma svN_of_mem {n : ℕ} {G : SchwartzMap (SpacetimeN n) ℂ}
    (h : G ∈ OffDiagSchwartzSubmodule n) : svN S n G = S n ⟨G, h⟩ := dite_eq_left h

lemma svN_val (n : ℕ) (F : OffDiagSchwartzSubmodule n) : svN S n F.1 = S n F :=
  svN_of_mem F.2

/-- The bound of the law `l1`, in the words of `svN`. -/
theorem svN_bound (hS : OffDiagOSHyp S) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ G : SchwartzMap (SpacetimeN n) ℂ, G ∈ shellS n δ →
      ‖svN S n G‖ ≤ B * ∫ x : SpacetimeN n, ‖G x‖ := by
  obtain ⟨B, hB0, hB⟩ := hS.l1 n hδ
  refine ⟨B, hB0, fun G hG ↦ ?_⟩
  rw [svN_of_mem (mem_shellS.mp hG).1]
  exact hB ⟨G, (mem_shellS.mp hG).1⟩ (mem_shellS.mp hG).2

/-! ## E2. The extension to `L¹` -/

/-- **ROW E2, FIRST SENTENCE: ON A SHELL THE FAMILY IS THE RESTRICTION OF A CONTINUOUS LINEAR
FUNCTIONAL ON `L¹`.** -/
theorem exists_l1_extension (hS : OffDiagOSHyp S) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Sb : L1N n →L[ℂ] ℂ, ∀ G : SchwartzMap (SpacetimeN n) ℂ, G ∈ shellS n δ →
      Sb (clsCLM n G) = svN S n G := by
  obtain ⟨B, hB0, hB⟩ := svN_bound hS n hδ
  -- the class map on the shell, and the family on the shell
  obtain ⟨ι, hι⟩ : ∃ ι : shellS n δ →ₗ[ℂ] L1N n, ∀ G : shellS n δ, ι G = clsCLM n G.1 :=
    ⟨(clsCLM n : SchwartzMap (SpacetimeN n) ℂ →ₗ[ℂ] L1N n).comp (shellS n δ).subtype,
      fun _ ↦ rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : shellS n δ →ₗ[ℂ] ℂ, ∀ G : shellS n δ, s₀ G = svN S n G.1 :=
    ⟨(S n).comp (Submodule.inclusion (shellS_le n δ)),
      fun G ↦ (svN_of_mem (shellS_le n δ G.2)).symm⟩
  have hinj : Function.Injective ι := fun G G' h ↦
    Subtype.ext (clsCLM_injective n (by rw [← hι G, ← hι G', h]))
  obtain ⟨e, he⟩ : ∃ e : shellS n δ ≃ₗ[ℂ] LinearMap.range ι,
      ∀ G : shellS n δ, ((e G : LinearMap.range ι) : L1N n) = ι G :=
    ⟨LinearEquiv.ofInjective ι hinj, fun _ ↦ rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : LinearMap.range ι →ₗ[ℂ] ℂ, ∀ G : shellS n δ, s (e G) = s₀ G :=
    ⟨s₀.comp e.symm.toLinearMap, fun G ↦ by
      show s₀ (e.symm (e G)) = s₀ G
      rw [LinearEquiv.symm_apply_apply]⟩
  have hbound : ∀ y : LinearMap.range ι, ‖s y‖ ≤ B * ‖y‖ := by
    intro y
    obtain ⟨G, rfl⟩ := e.surjective y
    have hn : ‖e G‖ = ∫ x : SpacetimeN n, ‖(G.1 : SchwartzMap (SpacetimeN n) ℂ) x‖ := by
      show ‖((e G : LinearMap.range ι) : L1N n)‖ = _
      rw [he G, hι G, norm_clsCLM]
    rw [hs G, hs₀ G, hn]
    exact hB G.1 G.2
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (LinearMap.range ι) (s.mkContinuous B hbound)
  refine ⟨g, fun G hG ↦ ?_⟩
  have h1 := hg (e ⟨G, hG⟩)
  rw [LinearMap.mkContinuous_apply, hs ⟨G, hG⟩, hs₀ ⟨G, hG⟩, he ⟨G, hG⟩, hι ⟨G, hG⟩] at h1
  exact h1

/-- The functional of `exists_l1_extension` on a weighted class. -/
lemma ext_smul_cls {n : ℕ} {δ : ℝ} {Sb : L1N n →L[ℂ] ℂ}
    (hSb : ∀ G : SchwartzMap (SpacetimeN n) ℂ, G ∈ shellS n δ → Sb (clsCLM n G) = svN S n G)
    (c : ℂ) (Ψ : SchwartzMap (SpacetimeN n) ℂ) (hΨ : c ≠ 0 → Ψ ∈ shellS n δ) :
    Sb (c • clsCLM n Ψ) = c * svN S n Ψ := by
  rw [map_smul, smul_eq_mul]
  by_cases h0 : c = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [hSb Ψ (hΨ h0)]

/-- **ROW E2, SECOND SENTENCE: THE FAMILY COMMUTES WITH A SUPERPOSITION.** -/
theorem superposition (hS : OffDiagOSHyp S) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {P : Type*} [MeasurableSpace P] {ν : Measure P}
    (ω : P → ℂ) (Ψ : P → SchwartzMap (SpacetimeN n) ℂ)
    (hΨ : ∀ u, ω u ≠ 0 → Ψ u ∈ shellS n δ)
    (hint : Integrable (fun u ↦ ω u • clsCLM n (Ψ u)) ν)
    {F : SchwartzMap (SpacetimeN n) ℂ} (hF : F ∈ shellS n δ)
    (h : clsCLM n F = ∫ u, ω u • clsCLM n (Ψ u) ∂ν) :
    svN S n F = ∫ u, ω u * svN S n (Ψ u) ∂ν := by
  obtain ⟨Sb, hSb⟩ := exists_l1_extension hS n hδ
  have h1 : svN S n F = Sb (∫ u, ω u • clsCLM n (Ψ u) ∂ν) := by
    rw [← hSb F hF, h]
  rw [h1, ← Sb.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  show Sb (ω u • clsCLM n (Ψ u)) = ω u * svN S n (Ψ u)
  exact ext_smul_cls hSb (ω u) (Ψ u) (hΨ u)

/-- **ROW E2, FOR TWO SUPERPOSITIONS.**  Two superpositions of classes of the shell that are one
element of `L¹` give the same superposition of the family. -/
theorem superposition_eq (hS : OffDiagOSHyp S) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {P P' : Type*} [MeasurableSpace P] [MeasurableSpace P'] {ν : Measure P} {ν' : Measure P'}
    (ω : P → ℂ) (Ψ : P → SchwartzMap (SpacetimeN n) ℂ)
    (ω' : P' → ℂ) (Ψ' : P' → SchwartzMap (SpacetimeN n) ℂ)
    (hΨ : ∀ u, ω u ≠ 0 → Ψ u ∈ shellS n δ) (hΨ' : ∀ u, ω' u ≠ 0 → Ψ' u ∈ shellS n δ)
    (hint : Integrable (fun u ↦ ω u • clsCLM n (Ψ u)) ν)
    (hint' : Integrable (fun u ↦ ω' u • clsCLM n (Ψ' u)) ν')
    (h : ∫ u, ω u • clsCLM n (Ψ u) ∂ν = ∫ u, ω' u • clsCLM n (Ψ' u) ∂ν') :
    ∫ u, ω u * svN S n (Ψ u) ∂ν = ∫ u, ω' u * svN S n (Ψ' u) ∂ν' := by
  obtain ⟨Sb, hSb⟩ := exists_l1_extension hS n hδ
  have h1 : ∫ u, ω u * svN S n (Ψ u) ∂ν = Sb (∫ u, ω u • clsCLM n (Ψ u) ∂ν) := by
    rw [← Sb.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    show ω u * svN S n (Ψ u) = Sb (ω u • clsCLM n (Ψ u))
    exact (ext_smul_cls hSb (ω u) (Ψ u) (hΨ u)).symm
  have h2 : ∫ u, ω' u * svN S n (Ψ' u) ∂ν' = Sb (∫ u, ω' u • clsCLM n (Ψ' u) ∂ν') := by
    rw [← Sb.integral_comp_comm hint']
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    show ω' u * svN S n (Ψ' u) = Sb (ω' u • clsCLM n (Ψ' u))
    exact (ext_smul_cls hSb (ω' u) (Ψ' u) (hΨ' u)).symm
  rw [h1, h2, h]

/-- **ROW E2, THE LIMIT.**  If the class of `F` is the limit in `L¹` of superpositions, the family
at `F` is the limit of the superpositions of the family. -/
theorem superposition_tendsto (hS : OffDiagOSHyp S) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {P : Type*} [MeasurableSpace P] {ν : Measure P}
    (ω : ℕ → P → ℂ) (Ψ : ℕ → P → SchwartzMap (SpacetimeN n) ℂ)
    (hΨ : ∀ k u, ω k u ≠ 0 → Ψ k u ∈ shellS n δ)
    (hint : ∀ k, Integrable (fun u ↦ ω k u • clsCLM n (Ψ k u)) ν)
    {F : SchwartzMap (SpacetimeN n) ℂ} (hF : F ∈ shellS n δ)
    (h : Tendsto (fun k ↦ ∫ u, ω k u • clsCLM n (Ψ k u) ∂ν) atTop (𝓝 (clsCLM n F))) :
    Tendsto (fun k ↦ ∫ u, ω k u * svN S n (Ψ k u) ∂ν) atTop (𝓝 (svN S n F)) := by
  obtain ⟨Sb, hSb⟩ := exists_l1_extension hS n hδ
  have h1 := (Sb.continuous.tendsto (clsCLM n F)).comp h
  rw [hSb F hF] at h1
  refine h1.congr fun k ↦ ?_
  show Sb (∫ u, ω k u • clsCLM n (Ψ k u) ∂ν) = ∫ u, ω k u * svN S n (Ψ k u) ∂ν
  rw [← Sb.integral_comp_comm (hint k)]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  show Sb (ω k u • clsCLM n (Ψ k u)) = ω k u * svN S n (Ψ k u)
  exact ext_smul_cls hSb (ω k u) (Ψ k u) (hΨ k u)

end

end Aperanton.OffDiagL1

#print axioms Aperanton.OffDiagL1.svN_bound
#print axioms Aperanton.OffDiagL1.exists_l1_extension
#print axioms Aperanton.OffDiagL1.superposition
#print axioms Aperanton.OffDiagL1.superposition_eq
#print axioms Aperanton.OffDiagL1.superposition_tendsto
