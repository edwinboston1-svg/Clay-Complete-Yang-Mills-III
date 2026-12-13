/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.SimpleLieKillingCasimir4D
import Aperanton.SimpleLieSharpRateAndE8Group4D
import Aperanton.ClayCompleteJaffeWittenTarget4D

/-!
# Finite-Center Peter–Weyl Separation and Faithful 4D Gauge Carrier Upgrade (`PW1`–`PW4`)

Preregistration:
`DOCS/III-CLAY-LAYER0-PETER-WEYL-EXCEPTIONAL-AND-UNIVERSAL-COVER-4D-PREREGISTRATION.md` (§2.2).

Constructs for every compact connected simple Lie group
`(G, L : IsCompactConnectedSimpleLieGroup G)`
an injective continuous unitary gauge carrier `F : FaithfulGaugeCarrier G d` (`2 ≤ d`) and binds it
directly to the four-dimensional Euclidean Wilson lattice measure (`linkHaar4D`, `wilsonProb4D`,
`ymExpect4D`):

1. **`PW1` (`probHaar_integral_pos_of_nonneg`):** Any non-negative continuous function `g : G → ℝ`
   strictly positive at one point `x₀ ∈ G` has strictly positive Haar integral on `probHaar G` and
   on every single-link marginal of `linkHaar4D G N` via compact finite left-translate subcovers.
2. **`PW2` (`exists_contUnitaryRep_separating_central`):** Self-adjoint symmetric-bump convolution
   endomorphisms on `C(G, ℂ)`, Rayleigh–Arzelà–Ascoli spectral eigenfunctions inside the
   `γ₀`-orthogonal invariant subspace, Bessel finite-dimensionality, and Gram–Schmidt
   orthonormalization yield a finite-dimensional `ContUnitaryRep G d` separating any central
   `γ₀ ∈ Subgroup.center G \ {1}` from `1`.
3. **`PW3` (`faithfulGaugeCarrier_of_directSum`,
   `faithfulGaugeCarrier_plaquette_largeField_evenBox`,
   `exists_faithfulGaugeCarrier_of_simple`):** Direct-sum assembly across finite
   `(carrierHom L).ker ≤ Z(G)` and exact Lie-algebra / Schur–Killing equivalence
   `lieTangent H_f ≃ₗ[ℝ] lieTangent (carrierRange L)` upgrade `L.carrier.rep ⊕ R_extra` to
   `FaithfulGaugeCarrier G d`.
4. **`PW4` (`faithful_wilsonProb4D_plaquette_largeField_of_simple`,
   `faithful_ymExpect4D_closedLoop_gauge_inv_of_simple`, `so2_no_faithfulGaugeCarrier`):**
   Even-box 4D `wilsonProb4D` single-plaquette large-field bound with intrinsic exponent
   `8 * simpleLieDim L`, 4D `ymExpect4D` gauge invariance on all `closedLoopPolyCombo F.rep`
   observables, and two-sided abelian `SO(2)` refusal.

## Attribution & Candor (Laws 29 & 51)
Peter–Weyl compact-group character separation, Arzelà–Ascoli compactness of convolution operators,
and Schur's lemma on simple Lie algebras are classical (`W = 0`). The four-dimensional continuum
Yang–Mills mass gap (`(UNB)` / `ClayCompleteYangMills4D`) is not proved in this module.

## What this file does not prove

* `faithfulGaugeCarrier_of_directSum` is a constructor: it takes the injectivity `hinj` of the
  direct-sum representation as a hypothesis. `exists_faithfulGaugeCarrier_of_simple` is the
  statement that supplies it, for every `(G, L)`.
* The large-field bound of `faithful_wilsonProb4D_plaquette_largeField_of_simple` is about one
  plaquette, on boxes of even sides, at `1 ≤ β`, with a constant `C_rate` whose value is not given.
  It bounds the probability of a large deficit of one plaquette. It is not a cold box and it bounds
  no correlation.
* The exponent `8 * simpleLieDim L` is the rank of the tangent space of the matrix range. The
  library holds its value as a theorem for `SU(2)` only (`su2_lieDim`); for no other group is it
  computed here.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.PeterWeylFiniteCenterCore

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate
open scoped Matrix BoundedContinuousFunction
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.ClayCompleteJaffeWittenTarget4D

noncomputable section

/-!
## Section 1: Strictly Positive Haar Integrals & Hermitian `L²` Pairing on `C(G, ℂ)`
-/

private lemma conj_mul_self_eq_norm_sq (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

section HaarPairing

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma integrable_of_continuous_compact {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {f : G → E} (hf : Continuous f) :
    Integrable f (probHaar G) := by
  let fc : C(G, E) := ⟨f, hf⟩
  refine (integrable_const ‖fc‖).mono' hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦ fc.norm_coe_le_norm x

private lemma integral_mul_left_probHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] (a : G) {f : G → E} (hf : Continuous f) :
    (∫ x : G, f (a * x) ∂(probHaar G)) = ∫ x : G, f x ∂(probHaar G) := by
  have hm : Measurable (fun x : G ↦ a * x) := measurable_const_mul a
  have hmap : Measure.map (fun x : G ↦ a * x) (probHaar G) = probHaar G :=
    probHaar_mul_left G a
  calc (∫ x : G, f (a * x) ∂(probHaar G))
      = ∫ y : G, f y ∂(Measure.map (fun x : G ↦ a * x) (probHaar G)) :=
        (MeasureTheory.integral_map hm.aemeasurable
          (by rw [hmap]; exact hf.aestronglyMeasurable)).symm
    _ = ∫ y : G, f y ∂(probHaar G) := by rw [hmap]

private lemma probHaar_integral_pos_aux {g : G → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ x : G, 0 ≤ g x) {x₀ : G} (hx₀ : 0 < g x₀) :
    0 < ∫ x : G, g x ∂(probHaar G) := by
  set c : ℝ := g x₀ / 2
  have hc_pos : 0 < c := half_pos hx₀
  set U : Set G := {x : G | c < g x}
  have hU_open : IsOpen U := isOpen_lt continuous_const hg_cont
  have hx₀_U : x₀ ∈ U := by change g x₀ / 2 < g x₀; linarith
  have hcov : (Set.univ : Set G) ⊆ ⋃ a : G, (fun y : G ↦ a * y) ⁻¹' U := by
    intro y _
    refine Set.mem_iUnion.mpr ⟨x₀ * y⁻¹, ?_⟩
    change (x₀ * y⁻¹) * y ∈ U
    simpa [mul_assoc] using hx₀_U
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun a : G ↦ (fun y : G ↦ a * y) ⁻¹' U)
    (fun a ↦ hU_open.preimage (continuous_const.mul continuous_id)) hcov
  have hpt : ∀ y : G, c ≤ ∑ a ∈ s, g (a * y) := by
    intro y
    have hy := hs_cov (Set.mem_univ y)
    rw [Set.mem_iUnion₂] at hy
    obtain ⟨a₀, ha₀_s, ha₀_U⟩ := hy
    have hle1 : c ≤ g (a₀ * y) := le_of_lt ha₀_U
    have hle2 : g (a₀ * y) ≤ ∑ a ∈ s, g (a * y) :=
      Finset.single_le_sum (fun a _ ↦ hg_nn (a * y)) ha₀_s
    exact hle1.trans hle2
  have hint_sum : Integrable (fun y : G ↦ ∑ a ∈ s, g (a * y)) (probHaar G) :=
    integrable_finsetSum s fun a _ ↦ integrable_of_continuous_compact
      (hg_cont.comp (continuous_const.mul continuous_id))
  have hle_int : c ≤ ∫ y : G, (∑ a ∈ s, g (a * y)) ∂(probHaar G) := by
    have hconst : (∫ _y : G, c ∂(probHaar G)) = c := by simp
    rw [← hconst]
    exact integral_mono (integrable_const c) hint_sum hpt
  have hsum_eq : (∫ y : G, (∑ a ∈ s, g (a * y)) ∂(probHaar G)) =
      (s.card : ℝ) * ∫ y : G, g y ∂(probHaar G) := by
    rw [integral_finsetSum s (f := fun a y ↦ g (a * y)) fun a _ ↦
      integrable_of_continuous_compact
        (hg_cont.comp (continuous_const.mul continuous_id))]
    have hterm :
        ∀ a ∈ s, (∫ y : G, g (a * y) ∂(probHaar G)) = ∫ y : G, g y ∂(probHaar G) :=
      fun a _ ↦ integral_mul_left_probHaar a hg_cont
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hle_int
  have hprod_pos : 0 < (s.card : ℝ) * ∫ y : G, g y ∂(probHaar G) :=
    lt_of_lt_of_le hc_pos hle_int
  have hint_nn : 0 ≤ ∫ y : G, g y ∂(probHaar G) := integral_nonneg hg_nn
  by_contra hnot
  have hzero : (∫ y : G, g y ∂(probHaar G)) = 0 :=
    le_antisymm (not_lt.mp hnot) hint_nn
  rw [hzero, mul_zero] at hprod_pos
  exact lt_irrefl 0 hprod_pos

/-- **PW1 (`probHaar_integral_pos_of_nonneg`, `W = 0`):** Any non-negative continuous function
`g : G → ℝ` taking a strictly positive value at one point `x₀ ∈ G` has strictly positive Haar
integral on `probHaar G` and on every single-link marginal of `linkHaar4D G N`. -/
theorem probHaar_integral_pos_of_nonneg {g : G → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ x : G, 0 ≤ g x) {x₀ : G} (hx₀ : 0 < g x₀) :
    (0 < ∫ x : G, g x ∂(probHaar G)) ∧
    (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ℓ : Link4D N),
      0 < ∫ U : Link4D N → G, g (U ℓ) ∂(linkHaar4D G N)) := by
  have h1 : 0 < ∫ x : G, g x ∂(probHaar G) :=
    probHaar_integral_pos_aux hg_cont hg_nn hx₀
  refine ⟨h1, fun {N} _ ℓ ↦ ?_⟩
  have hmp : MeasurePreserving (fun U : Link4D N → G ↦ U ℓ)
      (linkHaar4D G N) (probHaar G) := by
    unfold linkHaar4D
    exact MeasureTheory.measurePreserving_eval (fun _ : Link4D N ↦ probHaar G) ℓ
  have heq : (∫ U : Link4D N → G, g (U ℓ) ∂(linkHaar4D G N)) =
      ∫ x : G, g x ∂(probHaar G) := by
    rw [← hmp.map_eq]
    exact (MeasureTheory.integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hg_cont.aestronglyMeasurable)).symm
  rwa [heq]

private def haarInner (u v : C(G, ℂ)) : ℂ :=
  ∫ x : G, conj (u x) * v x ∂(probHaar G)

private def haarL2Sq (u : C(G, ℂ)) : ℝ :=
  ∫ x : G, ‖u x‖ ^ 2 ∂(probHaar G)

private lemma haarInner_self_eq_haarL2Sq (u : C(G, ℂ)) :
    haarInner u u = (haarL2Sq u : ℂ) := by
  unfold haarInner haarL2Sq
  simp_rw [conj_mul_self_eq_norm_sq]
  exact integral_ofReal

private lemma haarInner_self_re (u : C(G, ℂ)) :
    (haarInner u u).re = haarL2Sq u := by
  rw [haarInner_self_eq_haarL2Sq, Complex.ofReal_re]

private lemma haarL2Sq_nonneg (u : C(G, ℂ)) : 0 ≤ haarL2Sq u :=
  integral_nonneg fun x ↦ sq_nonneg ‖u x‖

private lemma haarL2Sq_le_norm_sq (u : C(G, ℂ)) : haarL2Sq u ≤ ‖u‖ ^ 2 := by
  unfold haarL2Sq
  have hconst : (∫ _x : G, ‖u‖ ^ 2 ∂(probHaar G)) = ‖u‖ ^ 2 := by simp
  rw [← hconst]
  refine integral_mono
    (integrable_of_continuous_compact (continuous_norm.comp u.continuous |>.pow 2))
    (integrable_const _) fun x ↦ ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (u.norm_coe_le_norm x) 2

private lemma integral_norm_le_of_haarL2Sq_le_one {u : C(G, ℂ)} (hu : haarL2Sq u ≤ 1) :
    (∫ x : G, ‖u x‖ ∂(probHaar G)) ≤ 1 := by
  have hpt : ∀ x : G, ‖u x‖ ≤ (1 + ‖u x‖ ^ 2) / 2 := fun x ↦ by
    nlinarith [sq_nonneg (‖u x‖ - 1)]
  have hint1 : Integrable (fun x : G ↦ ‖u x‖) (probHaar G) :=
    integrable_of_continuous_compact (continuous_norm.comp u.continuous)
  have hint2 : Integrable (fun x : G ↦ (1 + ‖u x‖ ^ 2) / 2) (probHaar G) :=
    integrable_of_continuous_compact (((continuous_const.add
      (continuous_norm.comp u.continuous |>.pow 2))).div_const 2)
  have hle := integral_mono hint1 hint2 hpt
  have heval : (∫ x : G, (1 + ‖u x‖ ^ 2) / 2 ∂(probHaar G)) = (1 + haarL2Sq u) / 2 := by
    have hint_sq : Integrable (fun x : G ↦ ‖u x‖ ^ 2) (probHaar G) :=
      integrable_of_continuous_compact ((continuous_norm.comp u.continuous).pow 2)
    rw [integral_div, integral_add (integrable_const (1 : ℝ)) hint_sq]
    simp [haarL2Sq]
  linarith

private lemma haarL2Sq_pos_of_ne_zero {u : C(G, ℂ)} (hu : u ≠ 0) : 0 < haarL2Sq u := by
  have hex : ∃ x₀ : G, u x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (ContinuousMap.ext hall)
  obtain ⟨x₀, hx₀⟩ := hex
  exact probHaar_integral_pos_aux
    (continuous_norm.comp u.continuous |>.pow 2)
    (fun x ↦ sq_nonneg ‖u x‖)
    (sq_pos_of_pos (norm_pos_iff.mpr hx₀))

private lemma haarL2Sq_eq_zero_iff (u : C(G, ℂ)) : haarL2Sq u = 0 ↔ u = 0 := by
  constructor
  · intro h0
    by_contra hne
    exact (haarL2Sq_pos_of_ne_zero hne).ne' h0
  · rintro rfl
    simp [haarL2Sq]

private lemma haarInner_conj_symm (u v : C(G, ℂ)) :
    conj (haarInner u v) = haarInner v u := by
  unfold haarInner
  rw [← integral_conj]
  refine congrArg (fun f : G → ℂ ↦ ∫ x : G, f x ∂(probHaar G)) (funext fun x ↦ ?_)
  simp [mul_comm]

private lemma haarInner_add_left (u₁ u₂ v : C(G, ℂ)) :
    haarInner (u₁ + u₂) v = haarInner u₁ v + haarInner u₂ v := by
  unfold haarInner
  have h : (fun x : G ↦ conj ((u₁ + u₂) x) * v x) =
      (fun x : G ↦ conj (u₁ x) * v x + conj (u₂ x) * v x) := by
    funext x; simp [add_mul]
  have hc₁ : Continuous (fun x : G ↦ conj (u₁ x) * v x) :=
    (Complex.continuous_conj.comp u₁.continuous).mul v.continuous
  have hc₂ : Continuous (fun x : G ↦ conj (u₂ x) * v x) :=
    (Complex.continuous_conj.comp u₂.continuous).mul v.continuous
  rw [h, integral_add (integrable_of_continuous_compact hc₁)
    (integrable_of_continuous_compact hc₂)]

private lemma haarInner_add_right (u v₁ v₂ : C(G, ℂ)) :
    haarInner u (v₁ + v₂) = haarInner u v₁ + haarInner u v₂ := by
  unfold haarInner
  have h : (fun x : G ↦ conj (u x) * (v₁ + v₂) x) =
      (fun x : G ↦ conj (u x) * v₁ x + conj (u x) * v₂ x) := by
    funext x; simp [mul_add]
  have hc₁ : Continuous (fun x : G ↦ conj (u x) * v₁ x) :=
    (Complex.continuous_conj.comp u.continuous).mul v₁.continuous
  have hc₂ : Continuous (fun x : G ↦ conj (u x) * v₂ x) :=
    (Complex.continuous_conj.comp u.continuous).mul v₂.continuous
  rw [h, integral_add (integrable_of_continuous_compact hc₁)
    (integrable_of_continuous_compact hc₂)]

private lemma haarInner_sub_left (u₁ u₂ v : C(G, ℂ)) :
    haarInner (u₁ - u₂) v = haarInner u₁ v - haarInner u₂ v := by
  unfold haarInner
  have h : (fun x : G ↦ conj ((u₁ - u₂) x) * v x) =
      (fun x : G ↦ conj (u₁ x) * v x - conj (u₂ x) * v x) := by
    funext x; simp [sub_mul]
  have hc₁ : Continuous (fun x : G ↦ conj (u₁ x) * v x) :=
    (Complex.continuous_conj.comp u₁.continuous).mul v.continuous
  have hc₂ : Continuous (fun x : G ↦ conj (u₂ x) * v x) :=
    (Complex.continuous_conj.comp u₂.continuous).mul v.continuous
  rw [h, integral_sub (integrable_of_continuous_compact hc₁)
    (integrable_of_continuous_compact hc₂)]

private lemma haarInner_sub_right (u v₁ v₂ : C(G, ℂ)) :
    haarInner u (v₁ - v₂) = haarInner u v₁ - haarInner u v₂ := by
  unfold haarInner
  have h : (fun x : G ↦ conj (u x) * (v₁ - v₂) x) =
      (fun x : G ↦ conj (u x) * v₁ x - conj (u x) * v₂ x) := by
    funext x; simp [mul_sub]
  have hc₁ : Continuous (fun x : G ↦ conj (u x) * v₁ x) :=
    (Complex.continuous_conj.comp u.continuous).mul v₁.continuous
  have hc₂ : Continuous (fun x : G ↦ conj (u x) * v₂ x) :=
    (Complex.continuous_conj.comp u.continuous).mul v₂.continuous
  rw [h, integral_sub (integrable_of_continuous_compact hc₁)
    (integrable_of_continuous_compact hc₂)]

private lemma haarInner_smul_left (c : ℂ) (u v : C(G, ℂ)) :
    haarInner (c • u) v = conj c * haarInner u v := by
  unfold haarInner
  have h : (fun x : G ↦ conj ((c • u) x) * v x) =
      (fun x : G ↦ conj c * (conj (u x) * v x)) := by
    funext x; simp [mul_assoc]
  rw [h, integral_const_mul]

private lemma haarInner_smul_right (c : ℂ) (u v : C(G, ℂ)) :
    haarInner u (c • v) = c * haarInner u v := by
  unfold haarInner
  have h : (fun x : G ↦ conj (u x) * (c • v) x) =
      (fun x : G ↦ c * (conj (u x) * v x)) := by
    funext x; simp [mul_left_comm]
  rw [h, integral_const_mul]

@[simp]
private lemma haarInner_zero_left (v : C(G, ℂ)) : haarInner 0 v = 0 := by
  simpa using haarInner_smul_left 0 0 v

@[simp]
private lemma haarInner_zero_right (u : C(G, ℂ)) : haarInner u 0 = 0 := by
  simpa using haarInner_smul_right 0 u 0

private lemma norm_haarInner_le (u v : C(G, ℂ)) :
    ‖haarInner u v‖ ≤ ‖u‖ * ‖v‖ := by
  unfold haarInner
  calc ‖∫ x : G, conj (u x) * v x ∂(probHaar G)‖
      ≤ ∫ x : G, ‖conj (u x) * v x‖ ∂(probHaar G) := norm_integral_le_integral_norm _
    _ ≤ ∫ _x : G, ‖u‖ * ‖v‖ ∂(probHaar G) := by
        refine integral_mono
          (integrable_of_continuous_compact (continuous_norm.comp
            ((Complex.continuous_conj.comp u.continuous).mul v.continuous)))
          (integrable_const _) fun x ↦ ?_
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (u.norm_coe_le_norm x) (v.norm_coe_le_norm x)
          (norm_nonneg _) (norm_nonneg _)
    _ = ‖u‖ * ‖v‖ := by simp

private lemma continuous_haarInner_right (u : C(G, ℂ)) :
    Continuous (fun v : C(G, ℂ) ↦ haarInner u v) := by
  rw [Metric.continuous_iff]
  intro v₀ ε hε
  refine ⟨ε / (‖u‖ + 1), div_pos hε (by positivity), fun v hv ↦ ?_⟩
  rw [dist_eq_norm, ← haarInner_sub_right]
  have h1 := norm_haarInner_le u (v - v₀)
  have h2 : ‖v - v₀‖ < ε / (‖u‖ + 1) := by rwa [← dist_eq_norm]
  have hpos : 0 < ‖u‖ + 1 := by positivity
  calc ‖haarInner u (v - v₀)‖
      ≤ ‖u‖ * ‖v - v₀‖ := h1
    _ ≤ (‖u‖ + 1) * ‖v - v₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (‖u‖ + 1) * (ε / (‖u‖ + 1)) := mul_lt_mul_of_pos_left h2 hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

private lemma continuous_haarL2Sq : Continuous (haarL2Sq : C(G, ℂ) → ℝ) := by
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  refine ⟨min 1 (ε / (2 * ‖u₀‖ + 2)), lt_min zero_lt_one (div_pos hε (by positivity)),
    fun u hu ↦ ?_⟩
  have hd1 : ‖u - u₀‖ < 1 := lt_of_lt_of_le (by rwa [← dist_eq_norm]) (min_le_left _ _)
  have hd2 : ‖u - u₀‖ < ε / (2 * ‖u₀‖ + 2) :=
    lt_of_lt_of_le (by rwa [← dist_eq_norm]) (min_le_right _ _)
  have hu_le : ‖u‖ ≤ ‖u₀‖ + 1 := by
    have htri := norm_sub_norm_le u u₀
    linarith
  rw [Real.dist_eq]
  have hdiff : haarL2Sq u - haarL2Sq u₀ =
      (haarInner (u - u₀) u).re + (haarInner u₀ (u - u₀)).re := by
    rw [← haarInner_self_re u, ← haarInner_self_re u₀]
    have hid : haarInner u u - haarInner u₀ u₀ =
        haarInner (u - u₀) u + haarInner u₀ (u - u₀) := by
      rw [haarInner_sub_left, haarInner_sub_right]
      ring
    exact congrArg Complex.re hid
  rw [hdiff]
  have hb1 : |(haarInner (u - u₀) u).re| ≤ ‖u - u₀‖ * (‖u₀‖ + 1) := by
    calc |(haarInner (u - u₀) u).re|
        ≤ ‖haarInner (u - u₀) u‖ := Complex.abs_re_le_norm _
      _ ≤ ‖u - u₀‖ * ‖u‖ := norm_haarInner_le _ _
      _ ≤ ‖u - u₀‖ * (‖u₀‖ + 1) := mul_le_mul_of_nonneg_left hu_le (norm_nonneg _)
  have hb2 : |(haarInner u₀ (u - u₀)).re| ≤ ‖u₀‖ * ‖u - u₀‖ := by
    calc |(haarInner u₀ (u - u₀)).re|
        ≤ ‖haarInner u₀ (u - u₀)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖u₀‖ * ‖u - u₀‖ := norm_haarInner_le _ _
  have hpos : 0 < 2 * ‖u₀‖ + 2 := by positivity
  calc |(haarInner (u - u₀) u).re + (haarInner u₀ (u - u₀)).re|
      ≤ |(haarInner (u - u₀) u).re| + |(haarInner u₀ (u - u₀)).re| := abs_add_le _ _
    _ ≤ (2 * ‖u₀‖ + 2) * ‖u - u₀‖ := by nlinarith [norm_nonneg (u - u₀)]
    _ < (2 * ‖u₀‖ + 2) * (ε / (2 * ‖u₀‖ + 2)) := mul_lt_mul_of_pos_left hd2 hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

end HaarPairing

/-!
## Section 2: Left Regular Action & Self-Adjoint Convolution Endomorphisms on `C(G, ℂ)`
-/

section Trans

variable {G : Type*} [Group G] [TopologicalSpace G]

private def leftTrans [ContinuousMul G] (g : G) (u : C(G, ℂ)) : C(G, ℂ) where
  toFun x := u (g⁻¹ * x)
  continuous_toFun := u.continuous.comp (continuous_const.mul continuous_id)

@[simp]
private lemma leftTrans_apply [ContinuousMul G] (g : G) (u : C(G, ℂ)) (x : G) :
    leftTrans g u x = u (g⁻¹ * x) := rfl

@[simp]
private lemma leftTrans_one [ContinuousMul G] (u : C(G, ℂ)) : leftTrans (1 : G) u = u := by
  ext x; simp

private lemma leftTrans_mul [ContinuousMul G] (g h : G) (u : C(G, ℂ)) :
    leftTrans (g * h) u = leftTrans g (leftTrans h u) := by
  ext x; simp [mul_assoc]

private lemma leftTrans_add [ContinuousMul G] (g : G) (u v : C(G, ℂ)) :
    leftTrans g (u + v) = leftTrans g u + leftTrans g v := by
  ext x; rfl

private lemma leftTrans_smul [ContinuousMul G] (g : G) (c : ℂ) (u : C(G, ℂ)) :
    leftTrans g (c • u) = c • leftTrans g u := by
  ext x; rfl

private lemma continuous_leftTrans_orbit [IsTopologicalGroup G] (u : C(G, ℂ)) :
    Continuous (fun g : G ↦ leftTrans g u) := by
  let F : C(G × G, ℂ) :=
    ⟨fun p ↦ u (p.1⁻¹ * p.2),
      u.continuous.comp ((continuous_fst.inv).mul continuous_snd)⟩
  exact F.curry.continuous

private def rightTrans [ContinuousMul G] (z : G) (u : C(G, ℂ)) : C(G, ℂ) where
  toFun x := u (x * z)
  continuous_toFun := u.continuous.comp (continuous_id.mul continuous_const)

private lemma continuous_rightTrans_orbit [ContinuousMul G] (u : C(G, ℂ)) :
    Continuous (fun z : G ↦ rightTrans z u) := by
  let F : C(G × G, ℂ) :=
    ⟨fun p ↦ u (p.2 * p.1), u.continuous.comp (continuous_snd.mul continuous_fst)⟩
  exact F.curry.continuous

end Trans

section ConvAndSeparation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma haarInner_leftTrans (g : G) (u v : C(G, ℂ)) :
    haarInner (leftTrans g u) (leftTrans g v) = haarInner u v := by
  unfold haarInner
  exact integral_mul_left_probHaar g⁻¹
    ((Complex.continuous_conj.comp u.continuous).mul v.continuous)

private lemma haarInner_leftTrans_left_adj (g : G) (u v : C(G, ℂ)) :
    haarInner (leftTrans g u) v = haarInner u (leftTrans g⁻¹ v) := by
  rw [← haarInner_leftTrans g⁻¹ (leftTrans g u) v, ← leftTrans_mul,
    inv_mul_cancel, leftTrans_one]

private def convMap (b : C(G, ℝ)) (f : C(G, ℂ)) : C(G, ℂ) where
  toFun x := ∫ z : G, (b z : ℂ) * f (x * z) ∂(probHaar G)
  continuous_toFun := by
    let Φ : C(G, C(G, ℂ)) :=
      ContinuousMap.curry
        ⟨fun p : G × G ↦ (b p.2 : ℂ) * f (p.1 * p.2),
          (Complex.continuous_ofReal.comp (b.continuous.comp continuous_snd)).mul
            (f.continuous.comp (continuous_fst.mul continuous_snd))⟩
    have hI : Continuous (fun h : C(G, ℂ) ↦ ∫ z : G, h z ∂(probHaar G)) := by
      rw [Metric.continuous_iff]
      intro h₀ ε hε
      refine ⟨ε, hε, fun h hh ↦ ?_⟩
      rw [dist_eq_norm, ← integral_sub
        (integrable_of_continuous_compact h.continuous)
        (integrable_of_continuous_compact h₀.continuous)]
      calc ‖∫ z : G, (h z - h₀ z) ∂(probHaar G)‖
          ≤ ∫ z : G, ‖(h - h₀) z‖ ∂(probHaar G) := norm_integral_le_integral_norm _
        _ ≤ ∫ _z : G, ‖h - h₀‖ ∂(probHaar G) :=
            integral_mono
              (integrable_of_continuous_compact
                (continuous_norm.comp (h - h₀).continuous))
              (integrable_const _) fun z ↦ (h - h₀).norm_coe_le_norm z
        _ = ‖h - h₀‖ := by simp
        _ < ε := by rwa [← dist_eq_norm]
    exact hI.comp Φ.continuous

private lemma convMap_apply_kernel (b : C(G, ℝ)) (f : C(G, ℂ)) (x : G) :
    convMap b f x = ∫ y : G, (b (x⁻¹ * y) : ℂ) * f y ∂(probHaar G) := by
  change (∫ z : G, (b z : ℂ) * f (x * z) ∂(probHaar G)) = _
  have hg : Continuous (fun z : G ↦ (b z : ℂ) * f (x * z)) :=
    (Complex.continuous_ofReal.comp b.continuous).mul
      (f.continuous.comp (continuous_const.mul continuous_id))
  rw [← integral_mul_left_probHaar x⁻¹ hg]
  refine congrArg (fun g : G → ℂ ↦ ∫ y : G, g y ∂(probHaar G)) (funext fun y ↦ ?_)
  simp [← mul_assoc]

private lemma convMap_leftTrans (b : C(G, ℝ)) (g : G) (f : C(G, ℂ)) :
    convMap b (leftTrans g f) = leftTrans g (convMap b f) := by
  ext x
  change (∫ z : G, (b z : ℂ) * f (g⁻¹ * (x * z)) ∂(probHaar G)) =
    ∫ z : G, (b z : ℂ) * f ((g⁻¹ * x) * z) ∂(probHaar G)
  simp_rw [mul_assoc]

private lemma convMap_add (b : C(G, ℝ)) (f₁ f₂ : C(G, ℂ)) :
    convMap b (f₁ + f₂) = convMap b f₁ + convMap b f₂ := by
  ext x
  change (∫ z : G, (b z : ℂ) * (f₁ (x * z) + f₂ (x * z)) ∂(probHaar G)) = _
  simp_rw [mul_add]
  exact integral_add
    (integrable_of_continuous_compact ((Complex.continuous_ofReal.comp b.continuous).mul
      (f₁.continuous.comp (continuous_const.mul continuous_id))))
    (integrable_of_continuous_compact ((Complex.continuous_ofReal.comp b.continuous).mul
      (f₂.continuous.comp (continuous_const.mul continuous_id))))

private lemma convMap_sub (b : C(G, ℝ)) (f₁ f₂ : C(G, ℂ)) :
    convMap b (f₁ - f₂) = convMap b f₁ - convMap b f₂ := by
  ext x
  change (∫ z : G, (b z : ℂ) * (f₁ (x * z) - f₂ (x * z)) ∂(probHaar G)) = _
  simp_rw [mul_sub]
  exact integral_sub
    (integrable_of_continuous_compact ((Complex.continuous_ofReal.comp b.continuous).mul
      (f₁.continuous.comp (continuous_const.mul continuous_id))))
    (integrable_of_continuous_compact ((Complex.continuous_ofReal.comp b.continuous).mul
      (f₂.continuous.comp (continuous_const.mul continuous_id))))

private lemma convMap_smul (b : C(G, ℝ)) (c : ℂ) (f : C(G, ℂ)) :
    convMap b (c • f) = c • convMap b f := by
  ext x
  change (∫ z : G, (b z : ℂ) * (c * f (x * z)) ∂(probHaar G)) = _
  have h : (fun z : G ↦ (b z : ℂ) * (c * f (x * z))) =
      (fun z : G ↦ c * ((b z : ℂ) * f (x * z))) := by
    funext z; ring
  rw [h, integral_const_mul]
  rfl

private lemma norm_convMap_le (b : C(G, ℝ)) (f : C(G, ℂ)) :
    ‖convMap b f‖ ≤ ‖b‖ * ‖f‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg b) (norm_nonneg f))]
  intro x
  calc ‖convMap b f x‖
      ≤ ∫ z : G, ‖(b z : ℂ) * f (x * z)‖ ∂(probHaar G) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _z : G, ‖b‖ * ‖f‖ ∂(probHaar G) := by
        refine integral_mono
          (integrable_of_continuous_compact (continuous_norm.comp
            ((Complex.continuous_ofReal.comp b.continuous).mul
              (f.continuous.comp (continuous_const.mul continuous_id)))))
          (integrable_const _) fun z ↦ ?_
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (b.norm_coe_le_norm z) (f.norm_coe_le_norm (x * z))
          (norm_nonneg _) (norm_nonneg _)
    _ = ‖b‖ * ‖f‖ := by simp

private lemma continuous_convMap (b : C(G, ℝ)) :
    Continuous (convMap b : C(G, ℂ) → C(G, ℂ)) := by
  rw [Metric.continuous_iff]
  intro f₀ ε hε
  refine ⟨ε / (‖b‖ + 1), div_pos hε (by positivity), fun f hf ↦ ?_⟩
  rw [dist_eq_norm, ← convMap_sub]
  have hd : ‖f - f₀‖ < ε / (‖b‖ + 1) := by rwa [← dist_eq_norm]
  have hpos : 0 < ‖b‖ + 1 := by positivity
  calc ‖convMap b (f - f₀)‖
      ≤ ‖b‖ * ‖f - f₀‖ := norm_convMap_le b (f - f₀)
    _ ≤ (‖b‖ + 1) * ‖f - f₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (‖b‖ + 1) * (ε / (‖b‖ + 1)) := mul_lt_mul_of_pos_left hd hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

private lemma integral_swap_probHaar [SecondCountableTopology G]
    {F : G → G → ℂ} (hF : Continuous (Function.uncurry F)) :
    (∫ x : G, (∫ y : G, F x y ∂(probHaar G)) ∂(probHaar G)) =
      ∫ y : G, (∫ x : G, F x y ∂(probHaar G)) ∂(probHaar G) := by
  let Fc : C(G × G, ℂ) := ⟨Function.uncurry F, hF⟩
  have hint : Integrable (Function.uncurry F) ((probHaar G).prod (probHaar G)) :=
    (integrable_const ‖Fc‖).mono' hF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ Fc.norm_coe_le_norm p)
  exact MeasureTheory.integral_integral_swap hint

private lemma haarInner_convMap_selfAdjoint [SecondCountableTopology G]
    {b : C(G, ℝ)} (hb_symm : ∀ z : G, b z⁻¹ = b z) (u v : C(G, ℂ)) :
    haarInner (convMap b u) v = haarInner u (convMap b v) := by
  unfold haarInner
  simp_rw [convMap_apply_kernel]
  have hleft :
      (fun x : G ↦ conj (∫ y : G, (b (x⁻¹ * y) : ℂ) * u y ∂(probHaar G)) * v x) =
      (fun x : G ↦ ∫ y : G, conj (u y) * ((b (y⁻¹ * x) : ℂ) * v x) ∂(probHaar G)) := by
    funext x
    rw [← integral_conj, ← integral_mul_const]
    refine congrArg (fun g : G → ℂ ↦ ∫ y : G, g y ∂(probHaar G)) (funext fun y ↦ ?_)
    have hbx : b (x⁻¹ * y) = b (y⁻¹ * x) := by
      have := hb_symm (x⁻¹ * y)
      rw [_root_.mul_inv_rev, inv_inv] at this
      exact this.symm
    simp [hbx, mul_assoc, mul_comm]
  have hright :
      (fun y : G ↦ conj (u y) * ∫ x : G, (b (y⁻¹ * x) : ℂ) * v x ∂(probHaar G)) =
      (fun y : G ↦ ∫ x : G, conj (u y) * ((b (y⁻¹ * x) : ℂ) * v x) ∂(probHaar G)) := by
    funext y
    rw [← integral_const_mul]
  rw [congrArg (fun f : G → ℂ ↦ ∫ x : G, f x ∂(probHaar G)) hleft,
    congrArg (fun f : G → ℂ ↦ ∫ y : G, f y ∂(probHaar G)) hright]
  refine integral_swap_probHaar ?_
  change Continuous (fun p : G × G ↦ conj (u p.2) * ((b (p.2⁻¹ * p.1) : ℂ) * v p.1))
  exact (Complex.continuous_conj.comp (u.continuous.comp continuous_snd)).mul
    ((Complex.continuous_ofReal.comp
      (b.continuous.comp (continuous_snd.inv.mul continuous_fst))).mul
        (v.continuous.comp continuous_fst))

private lemma exists_symmetric_bump_convMap_ne_zero [T2Space G] [SecondCountableTopology G]
    {u₀ : C(G, ℂ)} (hu₀ : u₀ ≠ 0) :
    ∃ b : C(G, ℝ), (∀ z : G, b z⁻¹ = b z) ∧ (∀ z : G, 0 ≤ b z ∧ b z ≤ 1) ∧
      convMap b u₀ ≠ 0 := by
  have hsq_pos : 0 < haarL2Sq u₀ := haarL2Sq_pos_of_ne_zero hu₀
  let φ : G → ℝ := fun z ↦ (haarInner u₀ (rightTrans z u₀)).re
  have hφ_cont : Continuous φ :=
    Complex.continuous_re.comp
      ((continuous_haarInner_right u₀).comp (continuous_rightTrans_orbit u₀))
  have hφ_one : φ 1 = haarL2Sq u₀ := by
    dsimp [φ]
    have hr1 : rightTrans (1 : G) u₀ = u₀ := by ext x; simp [rightTrans]
    rw [hr1, haarInner_self_re]
  set U : Set G :=
    {z : G | haarL2Sq u₀ / 2 < φ z} ∩ {z : G | haarL2Sq u₀ / 2 < φ z⁻¹}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const hφ_cont).inter
      (isOpen_lt continuous_const (hφ_cont.comp continuous_inv))
  have h1_U : (1 : G) ∈ U := by
    refine ⟨?_, ?_⟩
    · change haarL2Sq u₀ / 2 < φ 1
      linarith [hφ_one]
    · change haarL2Sq u₀ / 2 < φ (1 : G)⁻¹
      rw [inv_one]
      linarith [hφ_one]
  have hdisj : Disjoint Uᶜ ({(1 : G)} : Set G) :=
    Set.disjoint_singleton_right.mpr (fun hnot ↦ hnot h1_U)
  obtain ⟨b₀, hb₀_zero, hb₀_one, hb₀_mem⟩ :=
    exists_continuous_zero_one_of_isClosed hU_open.isClosed_compl isClosed_singleton hdisj
  let b : C(G, ℝ) :=
    ⟨fun z ↦ (b₀ z + b₀ z⁻¹) / 2,
      ((b₀.continuous.add (b₀.continuous.comp continuous_inv)).div_const 2)⟩
  have hb_symm : ∀ z : G, b z⁻¹ = b z := fun z ↦ by
    change (b₀ z⁻¹ + b₀ (z⁻¹)⁻¹) / 2 = (b₀ z + b₀ z⁻¹) / 2
    rw [inv_inv, add_comm]
  have hb_bounds : ∀ z : G, 0 ≤ b z ∧ b z ≤ 1 := fun z ↦ by
    have hz1 := hb₀_mem z
    have hz2 := hb₀_mem z⁻¹
    change 0 ≤ (b₀ z + b₀ z⁻¹) / 2 ∧ (b₀ z + b₀ z⁻¹) / 2 ≤ 1
    constructor <;> linarith [hz1.1, hz1.2, hz2.1, hz2.2]
  have hb_one : b 1 = 1 := by
    have h1 : b₀ 1 = 1 := hb₀_one (Set.mem_singleton (1 : G))
    change (b₀ 1 + b₀ (1 : G)⁻¹) / 2 = 1
    rw [inv_one, h1]
    ring
  have hb_supp : ∀ z : G, z ∉ U → b z = 0 := by
    intro z hz
    have hz_inv : z⁻¹ ∉ U := by
      intro hinv
      apply hz
      exact ⟨by simpa using hinv.2, by simpa using hinv.1⟩
    have h1 : b₀ z = 0 := hb₀_zero hz
    have h2 : b₀ z⁻¹ = 0 := hb₀_zero hz_inv
    change (b₀ z + b₀ z⁻¹) / 2 = 0
    rw [h1, h2]
    ring
  refine ⟨b, hb_symm, hb_bounds, ?_⟩
  intro hconv0
  have hinner0 : (haarInner u₀ (convMap b u₀)).re = 0 := by
    rw [hconv0, haarInner_zero_right, Complex.zero_re]
  have hfub : haarInner u₀ (convMap b u₀) =
      ∫ z : G, (b z : ℂ) * haarInner u₀ (rightTrans z u₀) ∂(probHaar G) := by
    unfold haarInner
    have hrew : (fun x : G ↦ conj (u₀ x) * convMap b u₀ x) =
        (fun x : G ↦ ∫ z : G, conj (u₀ x) * ((b z : ℂ) * u₀ (x * z)) ∂(probHaar G)) := by
      funext x
      change conj (u₀ x) * (∫ z : G, (b z : ℂ) * u₀ (x * z) ∂(probHaar G)) = _
      rw [← integral_const_mul]
    rw [congrArg (fun f : G → ℂ ↦ ∫ x : G, f x ∂(probHaar G)) hrew]
    rw [integral_swap_probHaar (by
      change Continuous
        (fun p : G × G ↦ conj (u₀ p.1) * ((b p.2 : ℂ) * u₀ (p.1 * p.2)))
      exact (Complex.continuous_conj.comp (u₀.continuous.comp continuous_fst)).mul
        ((Complex.continuous_ofReal.comp (b.continuous.comp continuous_snd)).mul
          (u₀.continuous.comp (continuous_fst.mul continuous_snd))))]
    refine congrArg (fun g : G → ℂ ↦ ∫ z : G, g z ∂(probHaar G)) (funext fun z ↦ ?_)
    have hz : (fun x : G ↦ conj (u₀ x) * ((b z : ℂ) * u₀ (x * z))) =
        (fun x : G ↦ (b z : ℂ) * (conj (u₀ x) * rightTrans z u₀ x)) := by
      funext x; dsimp [rightTrans]; ring
    rw [congrArg (fun f : G → ℂ ↦ ∫ x : G, f x ∂(probHaar G)) hz, integral_const_mul]
  have hre_eq : (haarInner u₀ (convMap b u₀)).re =
      ∫ z : G, b z * φ z ∂(probHaar G) := by
    rw [hfub]
    have hre := RCLike.re_eq_complex_re ▸
      ContinuousLinearMap.integral_comp_comm Complex.reCLM
        (integrable_of_continuous_compact
          ((Complex.continuous_ofReal.comp b.continuous).mul
            ((continuous_haarInner_right u₀).comp (continuous_rightTrans_orbit u₀))))
    have hcongr :
        (∫ z : G, ((b z : ℂ) * haarInner u₀ (rightTrans z u₀)).re ∂(probHaar G)) =
        ∫ z : G, b z * φ z ∂(probHaar G) := by
      refine congrArg (fun g : G → ℝ ↦ ∫ z : G, g z ∂(probHaar G)) (funext fun z ↦ ?_)
      simp [φ]
    exact hre.symm.trans hcongr
  have hpt_ge : ∀ z : G, (haarL2Sq u₀ / 2) * b z ≤ b z * φ z := by
    intro z
    by_cases hz : z ∈ U
    · rw [mul_comm (haarL2Sq u₀ / 2)]
      exact mul_le_mul_of_nonneg_left (le_of_lt hz.1) (hb_bounds z).1
    · rw [hb_supp z hz, mul_zero, zero_mul]
  have hb_int_pos : 0 < ∫ z : G, b z ∂(probHaar G) :=
    probHaar_integral_pos_aux b.continuous (fun z ↦ (hb_bounds z).1)
      (by rw [hb_one]; exact zero_lt_one)
  have hlow : (haarL2Sq u₀ / 2) * (∫ z : G, b z ∂(probHaar G)) ≤
      ∫ z : G, b z * φ z ∂(probHaar G) := by
    rw [← integral_const_mul]
    exact integral_mono
      (integrable_of_continuous_compact (continuous_const.mul b.continuous))
      (integrable_of_continuous_compact (b.continuous.mul hφ_cont)) hpt_ge
  rw [← hre_eq, hinner0] at hlow
  have hstrict : 0 < (haarL2Sq u₀ / 2) * (∫ z : G, b z ∂(probHaar G)) :=
    mul_pos (half_pos hsq_pos) hb_int_pos
  linarith

/-!
## Section 3: Finite-Dimensional Gram–Schmidt & Peter–Weyl Separation of Central Elements
-/

private lemma exists_haarOrthonormal_span {W : Submodule ℂ C(G, ℂ)} :
    ∀ (m : ℕ) (v : Fin m → W), LinearIndependent ℂ v →
      ∃ e : Fin m → W,
        (∀ i j : Fin m, haarInner (e i).1 (e j).1 = if i = j then 1 else 0) ∧
        Submodule.span ℂ (Set.range e) = Submodule.span ℂ (Set.range v) := by
  intro m
  induction m with
  | zero =>
      intro v _
      refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      simp [Set.range_eq_empty]
  | succ k ih =>
      intro v hv_li
      let v_init : Fin k → W := fun i ↦ v i.castSucc
      have hinit_li : LinearIndependent ℂ v_init :=
        hv_li.comp Fin.castSucc (Fin.castSucc_injective k)
      obtain ⟨e₀, he₀_orth, he₀_span⟩ := ih v_init hinit_li
      let vk : W := v (Fin.last k)
      let proj : W := ∑ j : Fin k, haarInner (e₀ j).1 vk.1 • e₀ j
      let u : W := vk - proj
      have hu_ne : u ≠ 0 := by
        intro hu0
        have hvk_eq : vk = proj := sub_eq_zero.mp hu0
        have hproj_mem : proj ∈ Submodule.span ℂ (Set.range e₀) :=
          Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
            (Submodule.subset_span ⟨j, rfl⟩)
        rw [he₀_span] at hproj_mem
        have hvk_mem : v (Fin.last k) ∈ Submodule.span ℂ (Set.range v_init) := by
          rwa [← hvk_eq] at hproj_mem
        rw [Submodule.mem_span_range_iff_exists_fun] at hvk_mem
        obtain ⟨c, hc⟩ := hvk_mem
        let d : Fin (k + 1) → ℂ := Fin.snoc c (-1)
        have hsum0 : ∑ i : Fin (k + 1), d i • v i = 0 := by
          rw [Fin.sum_univ_castSucc]
          simp only [d, Fin.snoc_castSucc, Fin.snoc_last]
          have hneg1 : (-1 : ℂ) • v (Fin.last k) = -v (Fin.last k) :=
            neg_one_smul ℂ (v (Fin.last k))
          rw [hneg1]
          change (∑ i : Fin k, c i • v_init i) + -v (Fin.last k) = 0
          rw [hc, add_neg_cancel]
        have hd0 := Fintype.linearIndependent_iff.mp hv_li d hsum0 (Fin.last k)
        dsimp [d] at hd0
        rw [Fin.snoc_last] at hd0
        norm_num at hd0
      have hu_val_ne : u.1 ≠ 0 := fun h0 ↦ hu_ne (Subtype.ext h0)
      have hsq_pos : 0 < haarL2Sq u.1 := haarL2Sq_pos_of_ne_zero hu_val_ne
      have hsqrt_pos : 0 < Real.sqrt (haarL2Sq u.1) := Real.sqrt_pos.mpr hsq_pos
      let inv_norm : ℂ := (((Real.sqrt (haarL2Sq u.1))⁻¹ : ℝ) : ℂ)
      let ek : W := inv_norm • u
      have hu_orth : ∀ j : Fin k, haarInner (e₀ j).1 u.1 = 0 := by
        intro j
        have hu_val : u.1 = vk.1 - ∑ i : Fin k, haarInner (e₀ i).1 vk.1 • (e₀ i).1 := by
          simp [u, proj, AddSubmonoidClass.coe_finsetSum]
        rw [hu_val, haarInner_sub_right]
        have hsum_in : ∀ s : Finset (Fin k),
            haarInner (e₀ j).1 (∑ i ∈ s, haarInner (e₀ i).1 vk.1 • (e₀ i).1) =
              ∑ i ∈ s, haarInner (e₀ i).1 vk.1 * haarInner (e₀ j).1 (e₀ i).1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs =>
              rw [Finset.sum_insert ha, haarInner_add_right, haarInner_smul_right, ihs,
                Finset.sum_insert ha]
        rw [hsum_in Finset.univ]
        simp_rw [he₀_orth j]
        simp
      have hek_norm : haarInner ek.1 ek.1 = 1 := by
        change haarInner (inv_norm • u.1) (inv_norm • u.1) = 1
        rw [haarInner_smul_left, haarInner_smul_right, haarInner_self_eq_haarL2Sq]
        dsimp [inv_norm]
        rw [Complex.conj_ofReal]
        push_cast
        have hsq :
            (Real.sqrt (haarL2Sq u.1))⁻¹ *
              ((Real.sqrt (haarL2Sq u.1))⁻¹ * haarL2Sq u.1) = 1 := by
          have hs := Real.mul_self_sqrt hsq_pos.le
          field_simp [hsqrt_pos.ne']
          linarith
        exact_mod_cast hsq
      let e : Fin (k + 1) → W := Fin.snoc e₀ ek
      refine ⟨e, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp [e, hek_norm]
          · have hne : Fin.last k ≠ j₀.castSucc := (Fin.castSucc_lt_last j₀).ne'
            rw [ite_eq_right hne]
            simp only [e, Fin.snoc_last, Fin.snoc_castSucc]
            have h0 : haarInner (e₀ j₀).1 ek.1 = 0 := by
              change haarInner (e₀ j₀).1 (inv_norm • u.1) = 0
              rw [haarInner_smul_right, hu_orth j₀, mul_zero]
            rw [← haarInner_conj_symm, h0, map_zero]
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · have hne : i₀.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last i₀).ne
            rw [ite_eq_right hne]
            simp only [e, Fin.snoc_castSucc, Fin.snoc_last]
            change haarInner (e₀ i₀).1 (inv_norm • u.1) = 0
            rw [haarInner_smul_right, hu_orth i₀, mul_zero]
          · simp only [e, Fin.snoc_castSucc, Fin.castSucc_inj]
            exact he₀_orth i₀ j₀
      · have hrange_v : Set.range v = insert vk (Set.range v_init) := by
          ext w
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases (Or.inl rfl) (fun i₀ ↦ Or.inr ⟨i₀, rfl⟩) i
          · rintro (rfl | ⟨i₀, rfl⟩)
            · exact ⟨Fin.last k, rfl⟩
            · exact ⟨i₀.castSucc, rfl⟩
        have hrange_e : Set.range e = insert ek (Set.range e₀) := by
          ext w
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases (Or.inl (by simp [e]))
              (fun i₀ ↦ Or.inr ⟨i₀, by simp [e]⟩) i
          · rintro (rfl | ⟨i₀, rfl⟩)
            · exact ⟨Fin.last k, by simp [e]⟩
            · exact ⟨i₀.castSucc, by simp [e]⟩
        rw [hrange_e, hrange_v, Submodule.span_insert, Submodule.span_insert, ← he₀_span]
        refine le_antisymm ?_ ?_
        · rw [sup_le_iff]
          refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_), le_sup_right⟩
          have hu_mem : u ∈ Submodule.span ℂ {vk} ⊔ Submodule.span ℂ (Set.range e₀) :=
            Submodule.sub_mem _
              (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton vk)))
              (Submodule.mem_sup_right (Submodule.sum_mem _ fun j _ ↦
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
          exact Submodule.smul_mem _ inv_norm hu_mem
        · rw [sup_le_iff]
          refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_), le_sup_right⟩
          have hinz : inv_norm ≠ 0 := by
            dsimp [inv_norm]
            exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hsqrt_pos.ne')
          have hu_eq : u = inv_norm⁻¹ • ek := by
            dsimp [ek]; rw [smul_smul, inv_mul_cancel₀ hinz, one_smul]
          have hvk_eq : vk = inv_norm⁻¹ • ek + proj := by
            rw [← hu_eq]; dsimp [u]; abel
          rw [hvk_eq]
          exact Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_singleton ek))))
            (Submodule.mem_sup_right (Submodule.sum_mem _ fun j _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))

private lemma haar_bessel_sum_le {m : ℕ} (f : Fin m → C(G, ℂ))
    (horth : ∀ i j : Fin m, haarInner (f i) (f j) = if i = j then 1 else 0)
    (k : C(G, ℂ)) :
    (∑ i : Fin m, ‖haarInner k (f i)‖ ^ 2) ≤ haarL2Sq k := by
  let c : Fin m → ℂ := fun i ↦ haarInner (f i) k
  let s : C(G, ℂ) := ∑ i : Fin m, c i • f i
  have hsum_left : ∀ (S : Finset (Fin m)) (v : C(G, ℂ)),
      haarInner (∑ i ∈ S, c i • f i) v =
        ∑ i ∈ S, conj (c i) * haarInner (f i) v := by
    intro S v
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
        rw [Finset.sum_insert ha, haarInner_add_left, haarInner_smul_left,
          ih, Finset.sum_insert ha]
  have hsum_right : ∀ (u : C(G, ℂ)) (S : Finset (Fin m)),
      haarInner u (∑ i ∈ S, c i • f i) = ∑ i ∈ S, c i * haarInner u (f i) := by
    intro u S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
        rw [Finset.sum_insert ha, haarInner_add_right, haarInner_smul_right,
          ih, Finset.sum_insert ha]
  have hks : haarInner k s = ∑ i : Fin m, ((‖haarInner k (f i)‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [s]
    rw [hsum_right k Finset.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [c]
    rw [← haarInner_conj_symm k (f i), conj_mul_self_eq_norm_sq]
  have hsk : haarInner s k = ∑ i : Fin m, ((‖haarInner k (f i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← haarInner_conj_symm k s, hks, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Complex.conj_ofReal _
  have hss : haarInner s s = ∑ i : Fin m, ((‖haarInner k (f i)‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [s]
    rw [hsum_left Finset.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsum_right (f i) Finset.univ]
    simp_rw [horth i]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    dsimp [c]
    rw [← haarInner_conj_symm k (f i), Complex.conj_conj, mul_comm,
      conj_mul_self_eq_norm_sq]
  have hnn : 0 ≤ (haarInner (k - s) (k - s)).re := by
    rw [haarInner_self_re]; exact haarL2Sq_nonneg _
  have hexp : haarInner (k - s) (k - s) =
      (haarL2Sq k : ℂ) - ∑ i : Fin m, ((‖haarInner k (f i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [haarInner_sub_left, haarInner_sub_right, haarInner_sub_right,
      haarInner_self_eq_haarL2Sq, hks, hsk, hss]
    ring
  have hre := congrArg Complex.re hexp
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_sum] at hre
  linarith

private lemma rayleigh_conv_sup_and_residual [SecondCountableTopology G]
    (E_perp : Submodule ℂ C(G, ℂ))
    {u₀ : C(G, ℂ)} (hu₀_ne : u₀ ≠ 0) (hu₀_mem : u₀ ∈ E_perp)
    {b : C(G, ℝ)} (hb_symm : ∀ z : G, b z⁻¹ = b z)
    (hb_bounds : ∀ z : G, 0 ≤ b z ∧ b z ≤ 1)
    (hTu₀_ne : convMap b u₀ ≠ 0)
    (hE_conv : ∀ {h : C(G, ℂ)}, h ∈ E_perp → convMap b h ∈ E_perp) :
    let Vset : Set ℝ :=
      {r : ℝ | ∃ h : C(G, ℂ), h ∈ E_perp ∧ haarL2Sq h ≤ 1 ∧ r = haarL2Sq (convMap b h)}
    BddAbove Vset ∧ Vset.Nonempty ∧ 0 < sSup Vset ∧
      (∀ h : C(G, ℂ), h ∈ E_perp →
        haarL2Sq (convMap b h) ≤ sSup Vset * haarL2Sq h) ∧
      (∀ h : C(G, ℂ), h ∈ E_perp →
        haarL2Sq (convMap b (convMap b h) - ((sSup Vset : ℝ) : ℂ) • h) ≤
          sSup Vset * (sSup Vset * haarL2Sq h - haarL2Sq (convMap b h))) := by
  let T : C(G, ℂ) → C(G, ℂ) := convMap b
  let S_map : C(G, ℂ) → C(G, ℂ) := fun f ↦ T (T f)
  let Vset : Set ℝ :=
    {r : ℝ | ∃ h : C(G, ℂ), h ∈ E_perp ∧ haarL2Sq h ≤ 1 ∧ r = haarL2Sq (T h)}
  have hV_bdd : BddAbove Vset := by
    refine ⟨1, ?_⟩
    rintro r ⟨h, _, hh_sq, rfl⟩
    calc haarL2Sq (T h) ≤ ‖T h‖ ^ 2 := haarL2Sq_le_norm_sq (T h)
      _ ≤ 1 ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [ContinuousMap.norm_le _ zero_le_one]
          intro x
          rw [convMap_apply_kernel]
          calc ‖∫ y : G, (b (x⁻¹ * y) : ℂ) * h y ∂(probHaar G)‖
              ≤ ∫ y : G, ‖(b (x⁻¹ * y) : ℂ) * h y‖ ∂(probHaar G) :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ y : G, ‖h y‖ ∂(probHaar G) := by
                refine integral_mono
                  (integrable_of_continuous_compact (continuous_norm.comp
                    ((Complex.continuous_ofReal.comp
                      (b.continuous.comp (continuous_const.mul continuous_id))).mul
                        h.continuous)))
                  (integrable_of_continuous_compact (continuous_norm.comp h.continuous))
                  fun y ↦ ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (hb_bounds (x⁻¹ * y)).1]
                exact mul_le_of_le_one_left (norm_nonneg _) (hb_bounds (x⁻¹ * y)).2
            _ ≤ 1 := integral_norm_le_of_haarL2Sq_le_one hh_sq
      _ = 1 := one_pow 2
  have hu₀_sq_pos : 0 < haarL2Sq u₀ := haarL2Sq_pos_of_ne_zero hu₀_ne
  let h_init : C(G, ℂ) := (((Real.sqrt (haarL2Sq u₀))⁻¹ : ℝ) : ℂ) • u₀
  have hh_init_mem : h_init ∈ E_perp := E_perp.smul_mem _ hu₀_mem
  have hh_init_sq : haarL2Sq h_init ≤ 1 := by
    rw [← haarInner_self_re, haarInner_smul_left, haarInner_smul_right,
      haarInner_self_eq_haarL2Sq, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsqrt_pos : 0 < Real.sqrt (haarL2Sq u₀) := Real.sqrt_pos.mpr hu₀_sq_pos
    have hval :
        (Real.sqrt (haarL2Sq u₀))⁻¹ *
          ((Real.sqrt (haarL2Sq u₀))⁻¹ * haarL2Sq u₀) = 1 := by
      have hs := Real.mul_self_sqrt hu₀_sq_pos.le
      field_simp [hsqrt_pos.ne']
      linarith
    exact hval.le
  have hTh_init_pos : 0 < haarL2Sq (T h_init) := by
    apply haarL2Sq_pos_of_ne_zero
    dsimp only [T, h_init]
    rw [convMap_smul]
    intro h0
    have hc_ne : (((Real.sqrt (haarL2Sq u₀))⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hu₀_sq_pos).ne')
    exact hTu₀_ne ((smul_eq_zero.mp h0).resolve_left hc_ne)
  have hV_nonempty : Vset.Nonempty :=
    ⟨haarL2Sq (T h_init), h_init, hh_init_mem, hh_init_sq, rfl⟩
  set μ_sup : ℝ := sSup Vset
  have hμ_pos : 0 < μ_sup :=
    lt_of_lt_of_le hTh_init_pos (le_csSup hV_bdd ⟨h_init, hh_init_mem, hh_init_sq, rfl⟩)
  have hT_op_bound : ∀ h : C(G, ℂ), h ∈ E_perp → haarL2Sq (T h) ≤ μ_sup * haarL2Sq h := by
    intro h hh
    by_cases hh0 : h = 0
    · subst hh0
      have hT0 : T 0 = 0 := by simpa [T] using convMap_smul b 0 0
      rw [hT0, (haarL2Sq_eq_zero_iff 0).mpr rfl, mul_zero]
    · have hpos : 0 < haarL2Sq h := haarL2Sq_pos_of_ne_zero hh0
      have hsqrt_pos : 0 < Real.sqrt (haarL2Sq h) := Real.sqrt_pos.mpr hpos
      let hn : C(G, ℂ) := (((Real.sqrt (haarL2Sq h))⁻¹ : ℝ) : ℂ) • h
      have hhn_mem : hn ∈ E_perp := E_perp.smul_mem _ hh
      have hhn_sq : haarL2Sq hn ≤ 1 := by
        rw [← haarInner_self_re, haarInner_smul_left, haarInner_smul_right,
          haarInner_self_eq_haarL2Sq, Complex.conj_ofReal,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hs := Real.mul_self_sqrt hpos.le
        have hval :
            (Real.sqrt (haarL2Sq h))⁻¹ *
              ((Real.sqrt (haarL2Sq h))⁻¹ * haarL2Sq h) = 1 := by
          field_simp [hsqrt_pos.ne']; linarith
        exact hval.le
      have hle_sup : haarL2Sq (T hn) ≤ μ_sup :=
        le_csSup hV_bdd ⟨hn, hhn_mem, hhn_sq, rfl⟩
      have hThn : haarL2Sq (T hn) = (haarL2Sq h)⁻¹ * haarL2Sq (T h) := by
        dsimp only [hn, T]
        rw [convMap_smul, ← haarInner_self_re, haarInner_smul_left, haarInner_smul_right,
          haarInner_self_eq_haarL2Sq, Complex.conj_ofReal,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le]
      rw [hThn] at hle_sup
      have hm := mul_le_mul_of_nonneg_left hle_sup hpos.le
      rw [mul_inv_cancel_left₀ hpos.ne', mul_comm] at hm
      exact hm
  have hS_residual : ∀ h : C(G, ℂ), h ∈ E_perp →
      haarL2Sq (S_map h - (μ_sup : ℂ) • h) ≤
        μ_sup * (μ_sup * haarL2Sq h - haarL2Sq (T h)) := by
    intro h hh
    let A : C(G, ℂ) → C(G, ℂ) := fun z ↦ (μ_sup : ℂ) • z - S_map z
    have hA_mem : ∀ {z : C(G, ℂ)}, z ∈ E_perp → A z ∈ E_perp := fun {z} hz ↦
      E_perp.sub_mem (E_perp.smul_mem _ hz) (hE_conv (hE_conv hz))
    have hA_self : ∀ {z : C(G, ℂ)}, z ∈ E_perp →
        0 ≤ (haarInner (A z) z).re ∧ (haarInner (A z) z).re ≤ μ_sup * haarL2Sq z := by
      intro z hz
      have h1 :
          haarInner (A z) z =
            (μ_sup : ℂ) * (haarL2Sq z : ℂ) - (haarL2Sq (T z) : ℂ) := by
        dsimp only [A, S_map, T]
        rw [haarInner_sub_left, haarInner_smul_left, Complex.conj_ofReal,
          haarInner_convMap_selfAdjoint hb_symm (convMap b z) z,
          haarInner_self_eq_haarL2Sq z, haarInner_self_eq_haarL2Sq (convMap b z)]
      have hre := congrArg Complex.re h1
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero] at hre
      rw [hre]
      exact ⟨sub_nonneg.mpr (hT_op_bound z hz), sub_le_self _ (haarL2Sq_nonneg _)⟩
    set r := A h
    have hr_mem : r ∈ E_perp := hA_mem hh
    let w : C(G, ℂ) := h - (((μ_sup⁻¹ : ℝ) : ℂ) • r)
    have hw_mem : w ∈ E_perp := E_perp.sub_mem hh (E_perp.smul_mem _ hr_mem)
    have hAw_nn : 0 ≤ (haarInner (A w) w).re := (hA_self hw_mem).1
    have hA_sub : A w = r - (((μ_sup⁻¹ : ℝ) : ℂ) • A r) := by
      have hlin : ∀ u v : C(G, ℂ),
          A (u - (((μ_sup⁻¹ : ℝ) : ℂ) • v)) = A u - (((μ_sup⁻¹ : ℝ) : ℂ) • A v) := by
        intro u v
        dsimp only [A, S_map, T]
        rw [smul_sub, smul_sub, convMap_sub, convMap_sub, convMap_smul, convMap_smul,
          smul_comm (μ_sup : ℂ) ((μ_sup⁻¹ : ℝ) : ℂ) v]
        abel
      exact hlin h r
    have hAr_sym : (haarInner (A r) h).re = haarL2Sq r := by
      have hs1 : haarInner (A r) h = haarInner r (A h) := by
        dsimp only [A, S_map, T]
        rw [haarInner_sub_left, haarInner_sub_right, haarInner_smul_left,
          haarInner_smul_right, Complex.conj_ofReal,
          haarInner_convMap_selfAdjoint hb_symm (convMap b r) h,
          haarInner_convMap_selfAdjoint hb_symm r (convMap b h)]
      rw [hs1]
      exact haarInner_self_re r
    have hexp : (haarInner (A w) w).re =
        (haarInner r h).re - 2 * μ_sup⁻¹ * haarL2Sq r +
          (μ_sup⁻¹) ^ 2 * (haarInner (A r) r).re := by
      have hw_def : w = h - (((μ_sup⁻¹ : ℝ) : ℂ) • r) := rfl
      rw [hA_sub, hw_def, haarInner_sub_left, haarInner_sub_right, haarInner_sub_right]
      simp only [haarInner_smul_left, haarInner_smul_right, Complex.conj_ofReal]
      have hrh : (haarInner r r).re = haarL2Sq r := haarInner_self_re r
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        sub_zero, zero_mul, hrh, hAr_sym]
      ring
    have hAr_le : (haarInner (A r) r).re ≤ μ_sup * haarL2Sq r := (hA_self hr_mem).2
    rw [hexp] at hAw_nn
    have h1 : (μ_sup⁻¹) ^ 2 * (haarInner (A r) r).re ≤ μ_sup⁻¹ * haarL2Sq r := by
      have hm := mul_le_mul_of_nonneg_left hAr_le (sq_nonneg μ_sup⁻¹)
      have hsimp : (μ_sup⁻¹) ^ 2 * (μ_sup * haarL2Sq r) = μ_sup⁻¹ * haarL2Sq r := by
        field_simp [hμ_pos.ne']
      rwa [hsimp] at hm
    have h2 : μ_sup⁻¹ * haarL2Sq r ≤ (haarInner r h).re := by linarith
    have hrh_eq : (haarInner r h).re = μ_sup * haarL2Sq h - haarL2Sq (T h) := by
      dsimp only [r, A, S_map, T]
      have hid : haarInner ((μ_sup : ℂ) • h - convMap b (convMap b h)) h =
          (μ_sup : ℂ) * (haarL2Sq h : ℂ) - (haarL2Sq (convMap b h) : ℂ) := by
        rw [haarInner_sub_left, haarInner_smul_left, Complex.conj_ofReal,
          haarInner_convMap_selfAdjoint hb_symm (convMap b h) h,
          haarInner_self_eq_haarL2Sq, haarInner_self_eq_haarL2Sq]
      have hre := congrArg Complex.re hid
      simpa using hre
    rw [hrh_eq] at h2
    have hm := mul_le_mul_of_nonneg_left h2 hμ_pos.le
    rw [mul_inv_cancel_left₀ hμ_pos.ne'] at hm
    have hneg : haarL2Sq (S_map h - (μ_sup : ℂ) • h) = haarL2Sq r := by
      have heq : S_map h - (μ_sup : ℂ) • h = (-1 : ℂ) • r := by
        dsimp only [r, A]; ext x; simp
      rw [heq, ← haarInner_self_re, haarInner_smul_left, haarInner_smul_right]
      have hc1 : conj (-1 : ℂ) * ((-1 : ℂ) * haarInner r r) = haarInner r r := by
        rw [map_neg, map_one]; ring
      rw [hc1, haarInner_self_re]
    rwa [hneg]
  exact ⟨hV_bdd, hV_nonempty, hμ_pos, hT_op_bound, hS_residual⟩

private lemma exists_conv_eigenfunction_in_subspace [SecondCountableTopology G]
    (E_perp : Submodule ℂ C(G, ℂ)) (hE_closed : IsClosed (E_perp : Set C(G, ℂ)))
    {u₀ : C(G, ℂ)} (hu₀_ne : u₀ ≠ 0) (hu₀_mem : u₀ ∈ E_perp)
    {b : C(G, ℝ)} (hb_symm : ∀ z : G, b z⁻¹ = b z)
    (hb_bounds : ∀ z : G, 0 ≤ b z ∧ b z ≤ 1)
    (hTu₀_ne : convMap b u₀ ≠ 0)
    (hE_conv : ∀ {h : C(G, ℂ)}, h ∈ E_perp → convMap b h ∈ E_perp) :
    ∃ (μ_sup : ℝ) (v_star : C(G, ℂ)),
      0 < μ_sup ∧ v_star ∈ E_perp ∧ v_star ≠ 0 ∧
        convMap b (convMap b v_star) = (μ_sup : ℂ) • v_star := by
  let T : C(G, ℂ) → C(G, ℂ) := convMap b
  let S_map : C(G, ℂ) → C(G, ℂ) := fun f ↦ T (T f)
  let Vset : Set ℝ :=
    {r : ℝ | ∃ h : C(G, ℂ), h ∈ E_perp ∧ haarL2Sq h ≤ 1 ∧ r = haarL2Sq (T h)}
  obtain ⟨hV_bdd, hV_nonempty, hμ_pos, hT_op_bound, hS_residual⟩ :=
    rayleigh_conv_sup_and_residual E_perp hu₀_ne hu₀_mem hb_symm hb_bounds hTu₀_ne hE_conv
  set μ_sup : ℝ := sSup Vset
  have hex_seq : ∀ n : ℕ, ∃ h : C(G, ℂ), h ∈ E_perp ∧ haarL2Sq h ≤ 1 ∧
      μ_sup - 1 / (n + 1 : ℝ) < haarL2Sq (T h) := by
    intro n
    have hlt : μ_sup - 1 / (n + 1 : ℝ) < μ_sup := sub_lt_self μ_sup (by positivity)
    obtain ⟨r, ⟨h, hh_mem, hh_sq, rfl⟩, hr_gt⟩ := exists_lt_of_lt_csSup hV_nonempty hlt
    exact ⟨h, hh_mem, hh_sq, hr_gt⟩
  choose hn hhn_mem hhn_sq hhn_gt using hex_seq
  let S₀ : Set C(G, ℂ) :=
    {v : C(G, ℂ) | ∃ h : C(G, ℂ), h ∈ E_perp ∧ haarL2Sq h ≤ 1 ∧ v = T h}
  have hK_comp : IsCompact (closure S₀) := by
    let iso := ContinuousMap.isometryEquivBoundedOfCompact G ℂ
    let A_bcf : Set (G →ᵇ ℂ) := iso '' S₀
    have hA_in_ball :
        ∀ (f : G →ᵇ ℂ) (x : G), f ∈ A_bcf → f x ∈ Metric.closedBall (0 : ℂ) 1 := by
      rintro _ x ⟨_, ⟨h, _, hh_sq, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖T h x‖ ≤ 1
      dsimp [T]
      rw [convMap_apply_kernel]
      calc ‖∫ y : G, (b (x⁻¹ * y) : ℂ) * h y ∂(probHaar G)‖
          ≤ ∫ y : G, ‖(b (x⁻¹ * y) : ℂ) * h y‖ ∂(probHaar G) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y : G, ‖h y‖ ∂(probHaar G) := by
            refine integral_mono
              (integrable_of_continuous_compact (continuous_norm.comp
                ((Complex.continuous_ofReal.comp
                  (b.continuous.comp (continuous_const.mul continuous_id))).mul
                    h.continuous)))
              (integrable_of_continuous_compact (continuous_norm.comp h.continuous))
              fun y ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (hb_bounds (x⁻¹ * y)).1]
            exact mul_le_of_le_one_left (norm_nonneg _) (hb_bounds (x⁻¹ * y)).2
        _ ≤ 1 := integral_norm_le_of_haarL2Sq_le_one hh_sq
    let Φb : C(G, C(G, ℝ)) :=
      ContinuousMap.curry
        ⟨fun p : G × G ↦ b (p.1⁻¹ * p.2),
          b.continuous.comp (continuous_fst.inv.mul continuous_snd)⟩
    have hA_equi : Equicontinuous ((↑) : A_bcf → G → ℂ) := by
      intro x₀
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      have hnhds : {x : G | dist (Φb x) (Φb x₀) < ε} ∈ 𝓝 x₀ :=
        Φb.continuous.continuousAt (Metric.ball_mem_nhds (Φb x₀) hε)
      refine Filter.mem_of_superset hnhds
        fun x hx ⟨_, ⟨_, ⟨h, _, hh_sq, rfl⟩, rfl⟩⟩ ↦ ?_
      change dist (T h x₀) (T h x) < ε
      rw [dist_comm, dist_eq_norm]
      dsimp only [T]
      have hint_x : Integrable (fun y : G ↦ (b (x⁻¹ * y) : ℂ) * h y) (probHaar G) :=
        integrable_of_continuous_compact
          ((Complex.continuous_ofReal.comp
            (b.continuous.comp (continuous_const.mul continuous_id))).mul h.continuous)
      have hint_x₀ : Integrable (fun y : G ↦ (b (x₀⁻¹ * y) : ℂ) * h y) (probHaar G) :=
        integrable_of_continuous_compact
          ((Complex.continuous_ofReal.comp
            (b.continuous.comp (continuous_const.mul continuous_id))).mul h.continuous)
      rw [convMap_apply_kernel, convMap_apply_kernel, ← integral_sub hint_x hint_x₀]
      have hdist_Φ : ‖Φb x - Φb x₀‖ < ε := by
        simpa [dist_eq_norm] using hx
      calc ‖∫ y : G, ((b (x⁻¹ * y) : ℂ) * h y - (b (x₀⁻¹ * y) : ℂ) * h y) ∂(probHaar G)‖
          ≤ ∫ y : G, ‖((b (x⁻¹ * y) - b (x₀⁻¹ * y) : ℝ) : ℂ) * h y‖ ∂(probHaar G) := by
            have heq :
                (fun y : G ↦ (b (x⁻¹ * y) : ℂ) * h y - (b (x₀⁻¹ * y) : ℂ) * h y) =
                (fun y : G ↦ ((b (x⁻¹ * y) - b (x₀⁻¹ * y) : ℝ) : ℂ) * h y) := by
              funext y; push_cast; ring
            rw [heq]
            exact norm_integral_le_integral_norm _
        _ ≤ ∫ y : G, ‖Φb x - Φb x₀‖ * ‖h y‖ ∂(probHaar G) := by
            refine integral_mono
              (integrable_of_continuous_compact (continuous_norm.comp
                ((Complex.continuous_ofReal.comp
                  ((b.continuous.comp (continuous_const.mul continuous_id)).sub
                    (b.continuous.comp (continuous_const.mul continuous_id)))).mul
                      h.continuous)))
              (integrable_of_continuous_compact
                (continuous_const.mul (continuous_norm.comp h.continuous)))
              fun y ↦ ?_
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_right
              ((Φb x - Φb x₀).norm_coe_le_norm y) (norm_nonneg _)
        _ = ‖Φb x - Φb x₀‖ * ∫ y : G, ‖h y‖ ∂(probHaar G) := integral_const_mul _ _
        _ ≤ ‖Φb x - Φb x₀‖ * 1 :=
            mul_le_mul_of_nonneg_left
              (integral_norm_le_of_haarL2Sq_le_one hh_sq) (norm_nonneg _)
        _ < ε := by linarith
    have hcomp_bcf : IsCompact (closure A_bcf) :=
      BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) 1)
        (isCompact_closedBall (0 : ℂ) 1) A_bcf hA_in_ball hA_equi
    have himg : iso.symm '' closure A_bcf = closure S₀ := by
      have h1 : (iso.symm : (G →ᵇ ℂ) → C(G, ℂ)) = iso.symm.toHomeomorph := rfl
      rw [h1, iso.symm.toHomeomorph.image_closure]
      congr 1
      dsimp only [A_bcf]
      ext f
      simp
    rw [← himg]
    exact hcomp_bcf.image iso.symm.continuous
  have hvn_mem : ∀ n : ℕ, T (hn n) ∈ closure S₀ := fun n ↦
    subset_closure ⟨hn n, hhn_mem n, hhn_sq n, rfl⟩
  obtain ⟨v_star, hv_star_cl, φ_sub, hφ_mono, hv_conv⟩ :=
    hK_comp.tendsto_subseq hvn_mem
  have hS₀_sub_E : closure S₀ ⊆ (E_perp : Set C(G, ℂ)) :=
    closure_minimal (by rintro _ ⟨h, hh, _, rfl⟩; exact hE_conv hh) hE_closed
  have hv_star_E : v_star ∈ E_perp := hS₀_sub_E hv_star_cl
  have hThn_tend : Tendsto (fun n : ℕ ↦ haarL2Sq (T (hn n))) atTop (𝓝 μ_sup) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using
        (tendsto_const_nhds (x := μ_sup)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
      tendsto_const_nhds
      (Filter.Eventually.of_forall fun n ↦ (hhn_gt n).le)
      (Filter.Eventually.of_forall fun n ↦
        le_csSup hV_bdd ⟨hn n, hhn_mem n, hhn_sq n, rfl⟩)
  have hv_star_sq : haarL2Sq v_star = μ_sup :=
    tendsto_nhds_unique ((continuous_haarL2Sq.tendsto v_star).comp hv_conv)
      (hThn_tend.comp hφ_mono.tendsto_atTop)
  have hv_star_ne : v_star ≠ 0 := by
    intro h0
    rw [h0, (haarL2Sq_eq_zero_iff 0).mpr rfl] at hv_star_sq
    linarith
  have hv_star_eig : S_map v_star = (μ_sup : ℂ) • v_star := by
    have hcont_res :
        Continuous (fun f : C(G, ℂ) ↦ haarL2Sq (S_map f - (μ_sup : ℂ) • f)) :=
      continuous_haarL2Sq.comp (((continuous_convMap b).comp (continuous_convMap b)).sub
        ((continuous_const : Continuous fun _ : C(G, ℂ) ↦ (μ_sup : ℂ)).smul
          continuous_id))
    have htend1 :
        Tendsto
          (fun k : ℕ ↦
            haarL2Sq (S_map (T (hn (φ_sub k))) - (μ_sup : ℂ) • T (hn (φ_sub k))))
          atTop (𝓝 (haarL2Sq (S_map v_star - (μ_sup : ℂ) • v_star))) :=
      (hcont_res.tendsto v_star).comp hv_conv
    have hupper0 :
        Tendsto (fun n : ℕ ↦ μ_sup ^ 2 * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds (x := μ_sup ^ 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    have htend2 :
        Tendsto
          (fun k : ℕ ↦
            haarL2Sq (S_map (T (hn (φ_sub k))) - (μ_sup : ℂ) • T (hn (φ_sub k))))
          atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ haarL2Sq_nonneg _) (fun k ↦ ?_)
        (hupper0.comp hφ_mono.tendsto_atTop)
      set m := φ_sub k
      have heq_T : S_map (T (hn m)) - (μ_sup : ℂ) • T (hn m) =
          T (S_map (hn m) - (μ_sup : ℂ) • hn m) := by
        dsimp only [S_map, T]
        rw [convMap_sub, convMap_smul]
      rw [heq_T]
      have h1 := hT_op_bound (S_map (hn m) - (μ_sup : ℂ) • hn m)
        (E_perp.sub_mem (hE_conv (hE_conv (hhn_mem m)))
          (E_perp.smul_mem (μ_sup : ℂ) (hhn_mem m)))
      have h2 := hS_residual (hn m) (hhn_mem m)
      have h3 : μ_sup * haarL2Sq (hn m) - haarL2Sq (T (hn m)) ≤ 1 / (m + 1 : ℝ) := by
        have hm_le : μ_sup * haarL2Sq (hn m) ≤ μ_sup :=
          mul_le_of_le_one_right hμ_pos.le (hhn_sq m)
        linarith [hhn_gt m]
      calc haarL2Sq (T (S_map (hn m) - (μ_sup : ℂ) • hn m))
          ≤ μ_sup * (μ_sup * (μ_sup * haarL2Sq (hn m) - haarL2Sq (T (hn m)))) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hμ_pos.le)
        _ ≤ μ_sup * (μ_sup * (1 / (m + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h3 hμ_pos.le) hμ_pos.le
        _ = μ_sup ^ 2 * (1 / (m + 1 : ℝ)) := by ring
    have hres0 : haarL2Sq (S_map v_star - (μ_sup : ℂ) • v_star) = 0 :=
      tendsto_nhds_unique htend1 htend2
    exact sub_eq_zero.mp ((haarL2Sq_eq_zero_iff _).mp hres0)
  exact ⟨μ_sup, v_star, hμ_pos, hv_star_E, hv_star_ne, hv_star_eig⟩

private lemma module_finite_conv_eigenspace [SecondCountableTopology G]
    {b : C(G, ℝ)} (hb_symm : ∀ z : G, b z⁻¹ = b z)
    (hb_bounds : ∀ z : G, 0 ≤ b z ∧ b z ≤ 1)
    {μ_sup : ℝ} (hμ_pos : 0 < μ_sup)
    (W : Submodule ℂ C(G, ℂ))
    (hW_eig : ∀ v : W, convMap b (convMap b v.1) = (μ_sup : ℂ) • v.1) :
    Module.Finite ℂ W := by
  let T : C(G, ℂ) → C(G, ℂ) := convMap b
  have hW_bessel_card :
      ∀ (m : ℕ) (v : Fin m → W), LinearIndependent ℂ v → (m : ℝ) ≤ μ_sup⁻¹ := by
    intro m v hv_li
    obtain ⟨e, he_orth, _⟩ := exists_haarOrthonormal_span m v hv_li
    have hsqrt_pos : 0 < Real.sqrt μ_sup := Real.sqrt_pos.mpr hμ_pos
    let inv_s : ℂ := (((Real.sqrt μ_sup)⁻¹ : ℝ) : ℂ)
    let f : Fin m → C(G, ℂ) := fun i ↦ inv_s • T (e i).1
    have hf_orth : ∀ i j : Fin m, haarInner (f i) (f j) = if i = j then 1 else 0 := by
      intro i j
      dsimp only [f, T]
      rw [haarInner_smul_left, haarInner_smul_right,
        haarInner_convMap_selfAdjoint hb_symm (e i).1 (convMap b (e j).1)]
      have hej : convMap b (convMap b (e j).1) = (μ_sup : ℂ) • (e j).1 := hW_eig (e j)
      rw [hej, haarInner_smul_right, he_orth i j]
      dsimp only [inv_s]
      rw [Complex.conj_ofReal]
      split_ifs with hij
      · push_cast
        have hs := Real.mul_self_sqrt hμ_pos.le
        have h1 : (Real.sqrt μ_sup)⁻¹ * ((Real.sqrt μ_sup)⁻¹ * (μ_sup * 1)) = 1 := by
          field_simp [hsqrt_pos.ne']; linarith
        exact_mod_cast h1
      · simp
    have hpt_sum : ∀ x : G, (∑ i : Fin m, ‖(e i).1 x‖ ^ 2) ≤ μ_sup⁻¹ := by
      intro x
      let kx : C(G, ℂ) := ⟨fun y ↦ (b (x⁻¹ * y) : ℂ),
        Complex.continuous_ofReal.comp
          (b.continuous.comp (continuous_const.mul continuous_id))⟩
      have hkx_sq : haarL2Sq kx ≤ 1 := by
        calc haarL2Sq kx ≤ ‖kx‖ ^ 2 := haarL2Sq_le_norm_sq kx
          _ ≤ 1 ^ 2 := by
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              rw [ContinuousMap.norm_le _ zero_le_one]
              intro y
              simp only [kx, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (hb_bounds (x⁻¹ * y)).1]
              exact (hb_bounds (x⁻¹ * y)).2
          _ = 1 := one_pow 2
      have hei_eq : ∀ i : Fin m, (e i).1 x = inv_s * haarInner kx (f i) := by
        intro i
        have heig : (e i).1 = (((μ_sup⁻¹ : ℝ) : ℂ)) • T (T (e i).1) := by
          have h := hW_eig (e i)
          dsimp only [T]
          rw [h, smul_smul]
          have hc : (((μ_sup⁻¹ : ℝ) : ℂ) * (μ_sup : ℂ)) = 1 := by
            push_cast; exact_mod_cast inv_mul_cancel₀ hμ_pos.ne'
          rw [hc, one_smul]
        have hTf : T (f i) = inv_s • T (T (e i).1) := by
          dsimp only [f, T]; rw [convMap_smul]
        have hin_kx : haarInner kx (f i) = T (f i) x := by
          unfold haarInner
          dsimp only [T]
          rw [convMap_apply_kernel]
          refine congrArg (fun g : G → ℂ ↦ ∫ y : G, g y ∂(probHaar G))
            (funext fun y ↦ ?_)
          simp [kx]
        rw [hin_kx, hTf]
        have heval := congrArg (fun g : C(G, ℂ) ↦ g x) heig
        simp only [ContinuousMap.smul_apply, smul_eq_mul] at heval ⊢
        rw [heval]
        dsimp only [inv_s]
        have hmul_inv : (Real.sqrt μ_sup)⁻¹ * (Real.sqrt μ_sup)⁻¹ = μ_sup⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hμ_pos.le]
        have hmul_c :
            (((Real.sqrt μ_sup)⁻¹ : ℝ) : ℂ) * (((Real.sqrt μ_sup)⁻¹ : ℝ) : ℂ) =
              ((μ_sup⁻¹ : ℝ) : ℂ) := by
          exact_mod_cast hmul_inv
        rw [← mul_assoc, hmul_c]
      have hterm :
          ∀ i : Fin m, ‖(e i).1 x‖ ^ 2 = μ_sup⁻¹ * ‖haarInner kx (f i)‖ ^ 2 := by
        intro i
        rw [hei_eq i, norm_mul, mul_pow]
        have hni : ‖inv_s‖ ^ 2 = μ_sup⁻¹ := by
          dsimp only [inv_s]
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hsqrt_pos), inv_pow, Real.sq_sqrt hμ_pos.le]
        rw [hni]
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      calc μ_sup⁻¹ * (∑ i : Fin m, ‖haarInner kx (f i)‖ ^ 2)
          ≤ μ_sup⁻¹ * haarL2Sq kx :=
            mul_le_mul_of_nonneg_left
              (haar_bessel_sum_le f hf_orth kx) (inv_nonneg.mpr hμ_pos.le)
        _ ≤ μ_sup⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hkx_sq (inv_nonneg.mpr hμ_pos.le)
        _ = μ_sup⁻¹ := mul_one _
    have hint_sum : (∫ x : G, (∑ i : Fin m, ‖(e i).1 x‖ ^ 2) ∂(probHaar G)) = (m : ℝ) := by
      rw [integral_finsetSum Finset.univ (f := fun i x ↦ ‖(e i).1 x‖ ^ 2) fun i _ ↦
        integrable_of_continuous_compact
          ((continuous_norm.comp (e i).1.continuous).pow 2)]
      have h1 : ∀ i : Fin m, (∫ x : G, ‖(e i).1 x‖ ^ 2 ∂(probHaar G)) = 1 := by
        intro i
        change haarL2Sq (e i).1 = 1
        rw [← haarInner_self_re, he_orth i i, ite_eq_left rfl, Complex.one_re]
      simp_rw [h1]
      simp
    have hconst : (∫ _x : G, μ_sup⁻¹ ∂(probHaar G)) = μ_sup⁻¹ := by simp
    rw [← hint_sum, ← hconst]
    exact integral_mono
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_of_continuous_compact
          ((continuous_norm.comp (e i).1.continuous).pow 2))
      (integrable_const _) hpt_sum
  classical
  by_contra hnot_fin
  set M_cap : ℕ := Nat.floor (μ_sup⁻¹) + 1
  have hgt_cap : μ_sup⁻¹ < (M_cap : ℝ) := by
    dsimp [M_cap]; push_cast; exact Nat.lt_floor_add_one _
  have hex_li : ∀ m : ℕ, ∃ v : Fin m → W, LinearIndependent ℂ v := by
    intro m
    induction m with
    | zero => exact ⟨fun i ↦ Fin.elim0 i, linearIndependent_empty_type⟩
    | succ k ih =>
        obtain ⟨v₀, hv₀_li⟩ := ih
        have hne_top : Submodule.span ℂ (Set.range v₀) ≠ ⊤ := by
          intro htop
          apply hnot_fin
          exact ⟨⟨Finset.univ.image v₀, by simpa using htop⟩⟩
        have hex_out : ∃ w : W, w ∉ Submodule.span ℂ (Set.range v₀) := by
          by_contra hall
          push Not at hall
          exact hne_top (eq_top_iff.mpr fun w _ ↦ hall w)
        obtain ⟨w, hw_not⟩ := hex_out
        let v : Fin (k + 1) → W := Fin.snoc v₀ w
        refine ⟨v, Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_⟩
        rw [Fin.sum_univ_castSucc] at hc
        simp only [v, Fin.snoc_castSucc, Fin.snoc_last] at hc
        have hck : c (Fin.last k) = 0 := by
          by_contra hck_ne
          apply hw_not
          have hw_eq :
              w = -((c (Fin.last k))⁻¹ • ∑ i : Fin k, c i.castSucc • v₀ i) := by
            have h1 : c (Fin.last k) • w = -∑ i : Fin k, c i.castSucc • v₀ i :=
              eq_neg_of_add_eq_zero_right hc
            have h2 := congrArg ((c (Fin.last k))⁻¹ • ·) h1
            simpa [smul_smul, inv_mul_cancel₀ hck_ne] using h2
          rw [hw_eq]
          exact Submodule.neg_mem _ (Submodule.smul_mem _ _
            (Submodule.sum_mem _ fun i _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
        rw [hck, zero_smul, add_zero] at hc
        have hc_init := Fintype.linearIndependent_iff.mp hv₀_li (fun i ↦ c i.castSucc) hc
        intro i
        exact Fin.lastCases hck hc_init i
  obtain ⟨vM, hvM_li⟩ := hex_li M_cap
  have hle := hW_bessel_card M_cap vM hvM_li
  linarith

/-- **PW2 (`exists_contUnitaryRep_separating_central`, `W = 0`):**
For every non-trivial central element `γ₀ ∈ Subgroup.center G` (`γ₀ ≠ 1`), there exists a positive
dimension `d ≥ 1` and a continuous unitary matrix representation `R : ContUnitaryRep G d` such that
`R.ρ γ₀ ≠ 1`. -/
theorem exists_contUnitaryRep_separating_central [T2Space G] [SecondCountableTopology G]
    {γ₀ : G} (hγ₀_cent : γ₀ ∈ Subgroup.center G) (hγ₀_ne : γ₀ ≠ 1) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (R : ContUnitaryRep G d), R.ρ γ₀ ≠ 1 := by
  let InvSet : Set C(G, ℂ) := {w : C(G, ℂ) | leftTrans γ₀ w = w}
  let E_perp : Submodule ℂ C(G, ℂ) :=
    { carrier := {h : C(G, ℂ) | ∀ w ∈ InvSet, haarInner w h = 0}
      zero_mem' := fun w _ ↦ haarInner_zero_right w
      add_mem' := fun {h₁ h₂} hh₁ hh₂ w hw ↦ by
        rw [haarInner_add_right, hh₁ w hw, hh₂ w hw, add_zero]
      smul_mem' := fun c {h} hh w hw ↦ by
        rw [haarInner_smul_right, hh w hw, mul_zero] }
  have hE_closed : IsClosed (E_perp : Set C(G, ℂ)) := by
    have heq :
        (E_perp : Set C(G, ℂ)) = ⋂ w ∈ InvSet, {h : C(G, ℂ) | haarInner w h = 0} := by
      ext h; simp [E_perp]
    rw [heq]
    exact isClosed_biInter fun w _ ↦
      isClosed_eq (continuous_haarInner_right w) continuous_const
  have hInv_leftTrans :
      ∀ (g : G) {w : C(G, ℂ)}, w ∈ InvSet → leftTrans g w ∈ InvSet := by
    intro g w hw
    change leftTrans γ₀ (leftTrans g w) = leftTrans g w
    have hcomm : γ₀ * g = g * γ₀ := (Subgroup.mem_center_iff.mp hγ₀_cent g).symm
    rw [← leftTrans_mul, hcomm, leftTrans_mul, hw]
  have hE_leftTrans :
      ∀ (g : G) {h : C(G, ℂ)}, h ∈ E_perp → leftTrans g h ∈ E_perp := by
    intro g h hh w hw
    rw [← haarInner_leftTrans g⁻¹ w (leftTrans g h), ← leftTrans_mul,
      inv_mul_cancel, leftTrans_one]
    exact hh _ (hInv_leftTrans g⁻¹ hw)
  have hdisj0 : Disjoint ({γ₀} : Set G) ({(1 : G)} : Set G) :=
    Set.disjoint_singleton.mpr hγ₀_ne
  obtain ⟨φ₀, hφ₀_γ₀, hφ₀_one, _⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hdisj0
  let f₀ : C(G, ℂ) :=
    ⟨fun x ↦ (φ₀ x : ℂ), Complex.continuous_ofReal.comp φ₀.continuous⟩
  let u₀ : C(G, ℂ) := leftTrans γ₀⁻¹ f₀ - f₀
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : C(G, ℂ) ↦ f 1) h0
    simp only [u₀, ContinuousMap.sub_apply, leftTrans_apply, inv_inv, mul_one,
      ContinuousMap.zero_apply, f₀, ContinuousMap.coe_mk] at hval
    rw [hφ₀_γ₀ (Set.mem_singleton γ₀), hφ₀_one (Set.mem_singleton 1)] at hval
    norm_num at hval
  have hu₀_mem : u₀ ∈ E_perp := by
    intro w hw
    dsimp [u₀]
    rw [haarInner_sub_right, ← haarInner_leftTrans_left_adj γ₀ w f₀]
    have hw' : leftTrans γ₀ w = w := hw
    rw [hw', sub_self]
  obtain ⟨b, hb_symm, hb_bounds, hTu₀_ne⟩ :=
    exists_symmetric_bump_convMap_ne_zero hu₀_ne
  have hE_conv : ∀ {h : C(G, ℂ)}, h ∈ E_perp → convMap b h ∈ E_perp := by
    intro h hh w hw
    rw [← haarInner_convMap_selfAdjoint hb_symm]
    refine hh (convMap b w) ?_
    change leftTrans γ₀ (convMap b w) = convMap b w
    rw [← convMap_leftTrans, hw]
  obtain ⟨μ_sup, v_star, hμ_pos, hv_star_E, hv_star_ne, hv_star_eig⟩ :=
    exists_conv_eigenfunction_in_subspace E_perp hE_closed hu₀_ne hu₀_mem
      hb_symm hb_bounds hTu₀_ne hE_conv
  let W : Submodule ℂ C(G, ℂ) :=
    { carrier := {v : C(G, ℂ) | v ∈ E_perp ∧ convMap b (convMap b v) = (μ_sup : ℂ) • v}
      zero_mem' := ⟨E_perp.zero_mem, by
        have hT0 : convMap b 0 = 0 := by simpa using convMap_smul b 0 0
        simp [hT0]⟩
      add_mem' := fun {v₁ v₂} h₁ h₂ ↦ ⟨E_perp.add_mem h₁.1 h₂.1, by
        rw [convMap_add, convMap_add, h₁.2, h₂.2, smul_add]⟩
      smul_mem' := fun c {v} h ↦ ⟨E_perp.smul_mem c h.1, by
        rw [convMap_smul, convMap_smul, h.2, smul_comm]⟩ }
  have hW_inv : ∀ (g : G) {v : C(G, ℂ)}, v ∈ W → leftTrans g v ∈ W := by
    intro g v hv
    refine ⟨hE_leftTrans g hv.1, ?_⟩
    have hv2 : convMap b (convMap b v) = (μ_sup : ℂ) • v := hv.2
    rw [convMap_leftTrans, convMap_leftTrans, hv2, leftTrans_smul]
  have hW_fin : Module.Finite ℂ W :=
    module_finite_conv_eigenspace hb_symm hb_bounds hμ_pos W (fun v ↦ v.2.2)
  set d : ℕ := Module.finrank ℂ W
  have hd_pos : 1 ≤ d := by
    have hvW : (⟨v_star, hv_star_E, hv_star_eig⟩ : W) ≠ 0 :=
      fun h0 ↦ hv_star_ne (congrArg Subtype.val h0)
    have : Nontrivial W := ⟨⟨⟨v_star, hv_star_E, hv_star_eig⟩, 0, hvW⟩⟩
    exact (Module.finrank_pos_iff_of_free ℂ W).mpr inferInstance
  let bW : Module.Basis (Fin d) ℂ W := Module.finBasis ℂ W
  obtain ⟨eW, heW_orth, heW_span⟩ :=
    exists_haarOrthonormal_span d bW bW.linearIndependent
  have heW_top : Submodule.span ℂ (Set.range eW) = ⊤ := by
    rw [heW_span, bW.span_eq]
  have heW_parseval : ∀ w : W, w = ∑ j : Fin d, haarInner (eW j).1 w.1 • eW j := by
    intro w
    have hw_mem : w ∈ Submodule.span ℂ (Set.range eW) := by rw [heW_top]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
    obtain ⟨c, hc⟩ := hw_mem
    have hci : ∀ j : Fin d, c j = haarInner (eW j).1 w.1 := by
      intro j
      have hval : w.1 = ∑ k : Fin d, c k • (eW k).1 := by
        rw [← hc]; exact AddSubmonoidClass.coe_finsetSum _ _
      rw [hval]
      have hsum_r : ∀ S : Finset (Fin d),
          haarInner (eW j).1 (∑ k ∈ S, c k • (eW k).1) =
            ∑ k ∈ S, c k * haarInner (eW j).1 (eW k).1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
            rw [Finset.sum_insert ha, haarInner_add_right, haarInner_smul_right, ih,
              Finset.sum_insert ha]
      rw [hsum_r Finset.univ]
      simp_rw [heW_orth j]
      simp
    simp_rw [← hci]
    exact hc.symm
  let ρ_fun : G → Matrix (Fin d) (Fin d) ℂ :=
    fun g i j ↦ haarInner (eW i).1 (leftTrans g (eW j).1)
  have hρ_one : ρ_fun 1 = 1 := by
    ext i j
    dsimp [ρ_fun]
    rw [leftTrans_one, heW_orth i j, Matrix.one_apply]
  have hρ_mul : ∀ g h : G, ρ_fun (g * h) = ρ_fun g * ρ_fun h := by
    intro g h
    ext i k
    simp only [ρ_fun, leftTrans_mul]
    let whk : W := ⟨leftTrans h (eW k).1, hW_inv h (eW k).2⟩
    have hexp_whk :
        leftTrans h (eW k).1 = ∑ j : Fin d, haarInner (eW j).1 (whk.1) • (eW j).1 := by
      have := congrArg Subtype.val (heW_parseval whk)
      simpa using this
    have hlg : leftTrans g (leftTrans h (eW k).1) =
        ∑ j : Fin d, haarInner (eW j).1 (leftTrans h (eW k).1) • leftTrans g (eW j).1 := by
      conv_lhs => rw [hexp_whk]
      have hsum_lt : ∀ S : Finset (Fin d),
          leftTrans g (∑ j ∈ S, haarInner (eW j).1 (whk.1) • (eW j).1) =
            ∑ j ∈ S, haarInner (eW j).1 (whk.1) • leftTrans g (eW j).1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => ext x; simp
        | insert a S ha ih =>
            rw [Finset.sum_insert ha, leftTrans_add, leftTrans_smul, ih,
              Finset.sum_insert ha]
      exact hsum_lt Finset.univ
    rw [hlg]
    have hsum_in : ∀ S : Finset (Fin d),
        haarInner (eW i).1
          (∑ j ∈ S, haarInner (eW j).1 (leftTrans h (eW k).1) • leftTrans g (eW j).1) =
          ∑ j ∈ S, haarInner (eW i).1 (leftTrans g (eW j).1) *
            haarInner (eW j).1 (leftTrans h (eW k).1) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
          rw [Finset.sum_insert ha, haarInner_add_right, haarInner_smul_right, ih,
            Finset.sum_insert ha, mul_comm]
    exact hsum_in Finset.univ
  have hρ_conj : ∀ g : G, (ρ_fun g)ᴴ = ρ_fun g⁻¹ := by
    intro g
    ext i j
    rw [Matrix.conjTranspose_apply]
    dsimp only [ρ_fun]
    rw [Complex.star_def, haarInner_conj_symm]
    exact haarInner_leftTrans_left_adj g (eW i).1 (eW j).1
  let R : ContUnitaryRep G d :=
    { ρ := ρ_fun
      ρ_one := hρ_one
      ρ_mul := hρ_mul
      ρ_unitary := fun g ↦ by rw [hρ_conj, ← hρ_mul, mul_inv_cancel, hρ_one]
      ρ_cont := fun i j ↦ (continuous_haarInner_right (eW i).1).comp
        (continuous_leftTrans_orbit (eW j).1) }
  refine ⟨d, hd_pos, R, ?_⟩
  intro hρ1
  let i₀ : Fin d := ⟨0, by omega⟩
  let e0 : W := eW i₀
  have hlt_eq : leftTrans γ₀ e0.1 = e0.1 := by
    let w0 : W := ⟨leftTrans γ₀ e0.1, hW_inv γ₀ e0.2⟩
    have hp := congrArg Subtype.val (heW_parseval w0)
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower] at hp
    have hcoeff : ∀ j : Fin d, haarInner (eW j).1 w0.1 = if j = i₀ then 1 else 0 := by
      intro j
      change R.ρ γ₀ j i₀ = _
      rw [hρ1, Matrix.one_apply]
    change w0.1 = e0.1
    rw [hp]
    simp_rw [hcoeff]
    simp [e0]
  have he0_inv : e0.1 ∈ InvSet := hlt_eq
  have he0_perp : haarInner e0.1 e0.1 = 0 := e0.2.1 e0.1 he0_inv
  have he0_one : haarInner e0.1 e0.1 = 1 := by
    simpa [e0] using heW_orth i₀ i₀
  rw [he0_perp] at he0_one
  exact zero_ne_one he0_one

end ConvAndSeparation

/-!
## Section 4: Direct-Sum Assembly & Lie-Algebra / Schur–Killing Equivalence for Faithful Carriers
-/

private def topLeftBlock {d₁ d₂ : ℕ} (M : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℂ) :
    Matrix (Fin d₁) (Fin d₁) ℂ :=
  fun i j ↦ M (Fin.castAdd d₂ i) (Fin.castAdd d₂ j)

private def botRightBlock {d₁ d₂ : ℕ} (M : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℂ) :
    Matrix (Fin d₂) (Fin d₂) ℂ :=
  fun i j ↦ M (Fin.natAdd d₁ i) (Fin.natAdd d₁ j)

private lemma topLeftBlock_directSumMat {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    topLeftBlock (directSumMat A B) = A := by
  ext i j
  simp [topLeftBlock, directSumMat, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd]

private lemma botRightBlock_directSumMat {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    botRightBlock (directSumMat A B) = B := by
  ext i j
  simp [botRightBlock, directSumMat, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd]

private lemma directSumMat_add {d₁ d₂ : ℕ}
    (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ) (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    directSumMat (A₁ + A₂) (B₁ + B₂) = directSumMat A₁ B₁ + directSumMat A₂ B₂ := by
  ext i j
  simp only [directSumMat, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

private lemma directSumMat_smul {d₁ d₂ : ℕ} (c : ℝ)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    directSumMat (c • A) (c • B) = c • directSumMat A B := by
  ext i j
  simp only [directSumMat, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

private lemma directSumMat_zero (d₁ d₂ : ℕ) :
    directSumMat (0 : Matrix (Fin d₁) (Fin d₁) ℂ) (0 : Matrix (Fin d₂) (Fin d₂) ℂ) = 0 := by
  simpa using
    directSumMat_smul 0 (0 : Matrix (Fin d₁) (Fin d₁) ℂ) (0 : Matrix (Fin d₂) (Fin d₂) ℂ)

private lemma directSumMat_pow {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) (n : ℕ) :
    (directSumMat A B) ^ n = directSumMat (A ^ n) (B ^ n) := by
  induction n with
  | zero => simp [directSumMat_one]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, directSumMat_mul]

private lemma frobNorm_topLeftBlock_le {d₁ d₂ : ℕ}
    (M : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℂ) :
    frobNorm (topLeftBlock M) ≤ frobNorm M := by
  have hsq : frobNorm (topLeftBlock M) ^ 2 ≤ frobNorm M ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq,
      frobInner_apply_sum, frobInner_apply_sum]
    let sqEntry (z : ℂ) : ℝ := z.re * z.re + z.im * z.im
    have hsq_nn : ∀ z : ℂ, 0 ≤ sqEntry z := fun z ↦ by
      dsimp only [sqEntry]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    let emb : Fin d₁ ↪ Fin (d₁ + d₂) := ⟨Fin.castAdd d₂, Fin.castAdd_injective d₁ d₂⟩
    have h1 : ∀ i : Fin d₁,
        (∑ j : Fin d₁, sqEntry (topLeftBlock M i j)) ≤
        ∑ J : Fin (d₁ + d₂), sqEntry (M (Fin.castAdd d₂ i) J) := by
      intro i
      have hmap : (∑ j : Fin d₁, sqEntry (topLeftBlock M i j)) =
          ∑ J ∈ Finset.univ.map emb, sqEntry (M (Fin.castAdd d₂ i) J) :=
        (Finset.sum_map Finset.univ emb
          (fun J ↦ sqEntry (M (Fin.castAdd d₂ i) J))).symm
      rw [hmap]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ ↦ hsq_nn _
    have hlhs :
        (∑ i : Fin d₁, ∑ j : Fin d₁,
          ((topLeftBlock M i j).re * (topLeftBlock M i j).re +
            (topLeftBlock M i j).im * (topLeftBlock M i j).im)) =
          ∑ i : Fin d₁, ∑ j : Fin d₁, sqEntry (topLeftBlock M i j) := rfl
    have hrhs :
        (∑ I : Fin (d₁ + d₂), ∑ J : Fin (d₁ + d₂),
          ((M I J).re * (M I J).re + (M I J).im * (M I J).im)) =
          ∑ I : Fin (d₁ + d₂), ∑ J : Fin (d₁ + d₂), sqEntry (M I J) := rfl
    rw [hlhs, hrhs]
    calc ∑ i : Fin d₁, ∑ j : Fin d₁, sqEntry (topLeftBlock M i j)
        ≤ ∑ i : Fin d₁, ∑ J : Fin (d₁ + d₂), sqEntry (M (Fin.castAdd d₂ i) J) :=
          Finset.sum_le_sum fun i _ ↦ h1 i
      _ = ∑ I ∈ Finset.univ.map emb, ∑ J : Fin (d₁ + d₂), sqEntry (M I J) :=
          (Finset.sum_map Finset.univ emb
            (fun I ↦ ∑ J : Fin (d₁ + d₂), sqEntry (M I J))).symm
      _ ≤ ∑ I : Fin (d₁ + d₂), ∑ J : Fin (d₁ + d₂), sqEntry (M I J) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ hsq_nn _
  nlinarith [frobNorm_nonneg (topLeftBlock M), frobNorm_nonneg M]

private lemma exp_directSumMat {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    NormedSpace.exp (directSumMat A B) =
      directSumMat (NormedSpace.exp A) (NormedSpace.exp B) := by
  have hL := matrix_exp_hasSum (directSumMat A B)
  have hA := matrix_exp_hasSum A
  have hB := matrix_exp_hasSum B
  let φ : Matrix (Fin d₁) (Fin d₁) ℂ × Matrix (Fin d₂) (Fin d₂) ℂ →+
      Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℂ :=
    { toFun := fun p ↦ directSumMat p.1 p.2
      map_zero' := directSumMat_zero d₁ d₂
      map_add' := fun p q ↦ directSumMat_add p.1 q.1 p.2 q.2 }
  have hφ_cont : Continuous φ := by
    refine continuous_matrix fun i j ↦ ?_
    change Continuous (fun p : Matrix (Fin d₁) (Fin d₁) ℂ × Matrix (Fin d₂) (Fin d₂) ℂ ↦
      (directSumMat p.1 p.2) i j)
    simp only [directSumMat, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    · exact (continuous_fst.matrix_elem _ _)
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_snd.matrix_elem _ _)
  have hpair :
      HasSum (fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹ • A ^ n, (n.factorial : ℚ)⁻¹ • B ^ n))
        (NormedSpace.exp A, NormedSpace.exp B) := hA.prodMk hB
  have hmap := hpair.map φ hφ_cont
  have hfun :
      (φ ∘ fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹ • A ^ n, (n.factorial : ℚ)⁻¹ • B ^ n)) =
        fun n : ℕ ↦ (n.factorial : ℚ)⁻¹ • (directSumMat A B) ^ n := by
    funext n
    change directSumMat ((n.factorial : ℚ)⁻¹ • A ^ n) ((n.factorial : ℚ)⁻¹ • B ^ n) = _
    rw [rat_inv_factorial_smul_eq_real, rat_inv_factorial_smul_eq_real,
      rat_inv_factorial_smul_eq_real, directSumMat_pow, directSumMat_smul]
  rw [hfun] at hmap
  exact hL.unique hmap

private lemma lieTangent_directSum_blocks
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d₂ : ℕ} (R₂ : ContUnitaryRep G d₂) :
    let R := directSumRep L.carrier.rep R₂
    let H_f : Subgroup (Matrix.unitaryGroup (Fin (L.repDim + d₂)) ℂ) :=
      (repToUnitaryHom R).range
    let hClosed_f : IsClosed (H_f : Set (Matrix.unitaryGroup (Fin (L.repDim + d₂)) ℂ)) :=
      (isCompact_range (continuous_repToUnitaryHom R)).isClosed
    ∀ Z ∈ lieTangent H_f hClosed_f,
      Z = directSumMat (topLeftBlock Z) (botRightBlock Z) ∧
        topLeftBlock Z ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) := by
  intro R H_f hClosed_f Z hZ
  have hdiff :
      Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) • (NormedSpace.exp ((1 / (n + 1 : ℝ)) • Z) - 1))
        atTop (𝓝 Z) := by
    apply tendsto_matrix_of_tendsto_frobNorm
    set C : ℝ := frobNorm Z ^ 2 * Real.exp (frobNorm Z)
    refine squeeze_zero (fun _ ↦ frobNorm_nonneg _) (fun n ↦ ?_)
      (tendsto_const_div_add_one_atTop_zero C)
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hs0 : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
    have hs1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hpos.le
    have hid : (n + 1 : ℝ) • (NormedSpace.exp ((1 / (n + 1 : ℝ)) • Z) - 1) - Z =
        (n + 1 : ℝ) •
          (NormedSpace.exp ((1 / (n + 1 : ℝ)) • Z) - 1 - (1 / (n + 1 : ℝ)) • Z) := by
      simp only [smul_sub, smul_smul, mul_one_div_cancel hpos.ne', one_smul]
    rw [hid, frobNorm_smul, abs_of_nonneg hpos.le]
    have hb := exp_sub_one_sub_self_bound ((1 / (n + 1 : ℝ)) • Z)
    rw [frobNorm_smul, abs_of_nonneg hs0] at hb
    have hexp_le : Real.exp ((1 / (n + 1 : ℝ)) * frobNorm Z) ≤ Real.exp (frobNorm Z) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left (frobNorm_nonneg Z) hs1)
    calc (n + 1 : ℝ) *
          frobNorm (NormedSpace.exp ((1 / (n + 1 : ℝ)) • Z) - 1 - (1 / (n + 1 : ℝ)) • Z)
        ≤ (n + 1 : ℝ) *
            (((1 / (n + 1 : ℝ)) * frobNorm Z) ^ 2 * Real.exp (frobNorm Z)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) hpos.le
          exact mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      _ = C * (1 / (n + 1 : ℝ)) := by dsimp [C]; field_simp [hpos.ne']
  have hseq_block : ∀ n : ℕ,
      let Mn := (n + 1 : ℝ) • (NormedSpace.exp ((1 / (n + 1 : ℝ)) • Z) - 1)
      Mn = directSumMat (topLeftBlock Mn) (botRightBlock Mn) := by
    intro n
    obtain ⟨gn, hgn⟩ := hZ.2 (1 / (n + 1 : ℝ))
    have hexp_eq : NormedSpace.exp ((1 / (n + 1 : ℝ)) • Z) =
        directSumMat (L.carrier.rep.ρ gn) (R₂.ρ gn) :=
      (congrArg Subtype.val hgn).symm
    dsimp only
    rw [hexp_eq, ← directSumMat_one L.repDim d₂]
    have hsub : directSumMat (L.carrier.rep.ρ gn) (R₂.ρ gn) - directSumMat 1 1 =
        directSumMat (L.carrier.rep.ρ gn - 1) (R₂.ρ gn - 1) := by
      have := directSumMat_add (L.carrier.rep.ρ gn - 1) 1 (R₂.ρ gn - 1) 1
      simp only [sub_add_cancel] at this
      exact (eq_sub_of_add_eq this.symm).symm
    rw [hsub, ← directSumMat_smul, topLeftBlock_directSumMat, botRightBlock_directSumMat]
  have hcl_blk : IsClosed {M : Matrix (Fin (L.repDim + d₂)) (Fin (L.repDim + d₂)) ℂ |
      M = directSumMat (topLeftBlock M) (botRightBlock M)} := by
    refine isClosed_eq continuous_id (continuous_matrix fun i j ↦ ?_)
    simp only [directSumMat, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    · exact continuous_id.matrix_elem _ _
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id.matrix_elem _ _
  have hZ_eq : Z = directSumMat (topLeftBlock Z) (botRightBlock Z) :=
    hcl_blk.mem_of_tendsto hdiff (Filter.Eventually.of_forall hseq_block)
  refine ⟨hZ_eq, ?_⟩
  have hskew1 : (topLeftBlock Z)ᴴ = -topLeftBlock Z := by
    have hZ_sk := hZ.1
    rw [hZ_eq, directSumMat_conjTranspose] at hZ_sk
    have ht := congrArg topLeftBlock hZ_sk
    rw [topLeftBlock_directSumMat] at ht
    have hneg : topLeftBlock (-directSumMat (topLeftBlock Z) (botRightBlock Z)) =
        -topLeftBlock Z := by
      have := directSumMat_smul (-1 : ℝ) (topLeftBlock Z) (botRightBlock Z)
      simp only [neg_one_smul] at this
      rw [← this, topLeftBlock_directSumMat]
    rwa [hneg] at ht
  refine ⟨hskew1, fun t ↦ ?_⟩
  obtain ⟨gt, hgt⟩ := hZ.2 t
  have hexp_t : directSumMat (L.carrier.rep.ρ gt) (R₂.ρ gt) =
      directSumMat (NormedSpace.exp (t • topLeftBlock Z))
        (NormedSpace.exp (t • botRightBlock Z)) := by
    have hv := congrArg Subtype.val hgt
    change directSumMat (L.carrier.rep.ρ gt) (R₂.ρ gt) = NormedSpace.exp (t • Z) at hv
    rw [hv]
    conv_lhs => rw [hZ_eq]
    rw [← directSumMat_smul, exp_directSumMat]
  have ht1 := congrArg topLeftBlock hexp_t
  rw [topLeftBlock_directSumMat, topLeftBlock_directSumMat] at ht1
  exact ⟨gt, Subtype.ext ht1⟩

private lemma lieTangent_directSum_bijective
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d₂ : ℕ} (R₂ : ContUnitaryRep G d₂) :
    let R := directSumRep L.carrier.rep R₂
    let H_f : Subgroup (Matrix.unitaryGroup (Fin (L.repDim + d₂)) ℂ) :=
      (repToUnitaryHom R).range
    let hClosed_f : IsClosed (H_f : Set (Matrix.unitaryGroup (Fin (L.repDim + d₂)) ℂ)) :=
      (isCompact_range (continuous_repToUnitaryHom R)).isClosed
    let hZ_blocks := lieTangent_directSum_blocks L R₂
    let π₁_lin : lieTangent H_f hClosed_f →ₗ[ℝ]
        lieTangent (carrierRange L) (isClosed_carrierRange L) :=
      { toFun := fun Z ↦ ⟨topLeftBlock Z.1, (hZ_blocks Z.1 Z.2).2⟩
        map_add' := fun _ _ ↦ Subtype.ext (by ext i j; rfl)
        map_smul' := fun _ _ ↦ Subtype.ext (by ext i j; rfl) }
    Function.Bijective π₁_lin := by
  intro R H_f hClosed_f hZ_blocks π₁_lin
  let 𝔤_f := lieTangent H_f hClosed_f
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro Z hZ_ker
    rw [Submodule.mem_bot]
    have ht0 : topLeftBlock Z.1 = 0 := congrArg Subtype.val hZ_ker
    have hZ_eq := (hZ_blocks Z.1 Z.2).1
    rw [ht0] at hZ_eq
    let S_ker : Set (Matrix.unitaryGroup (Fin (L.repDim + d₂)) ℂ) :=
      (repToUnitaryHom R) '' ((carrierHom L).ker : Set G)
    have hS_fin : S_ker.Finite := (finite_ker_carrierHom L).image (repToUnitaryHom R)
    have hZ_zero : Z.1 = 0 := by
      refine eq_zero_of_exp_seq_mem_finite Z.2.1 hS_fin fun n ↦ ?_
      set tn : ℝ := 1 / ((n + 1 : ℝ) * (10 * frobNorm Z.1 + 1))
      obtain ⟨gn, hgn⟩ := Z.2.2 tn
      have hgn_ker : gn ∈ (carrierHom L).ker := by
        rw [MonoidHom.mem_ker]
        apply Subtype.ext
        have hv := congrArg Subtype.val hgn
        change directSumMat (L.carrier.rep.ρ gn) (R₂.ρ gn) =
          NormedSpace.exp (tn • Z.1) at hv
        rw [hZ_eq, ← directSumMat_smul, smul_zero, exp_directSumMat,
          NormedSpace.exp_zero] at hv
        have ht := congrArg topLeftBlock hv
        rwa [topLeftBlock_directSumMat, topLeftBlock_directSumMat] at ht
      exact ⟨gn, hgn_ker, hgn⟩
    exact Subtype.ext hZ_zero
  · intro ⟨X, hX⟩
    obtain ⟨δ_f, hδ_f_pos, hsurj_f⟩ := exists_ball_subset_exp_lieTangent H_f hClosed_f
    choose gn hgn using fun n : ℕ ↦ hX.2 (1 / (n + 1 : ℝ))
    obtain ⟨g_lim, _, φ_sub, hφ_mono, hg_conv⟩ :=
      isCompact_univ.tendsto_subseq (fun n : ℕ ↦ Set.mem_univ (gn n))
    have hg_lim_ker : g_lim ∈ (carrierHom L).ker := by
      rw [MonoidHom.mem_ker]
      have hc1 :
          Tendsto (fun k : ℕ ↦ carrierHom L (gn (φ_sub k)))
            atTop (𝓝 (carrierHom L g_lim)) :=
        ((continuous_carrierHom L).tendsto g_lim).comp hg_conv
      have hc2 : Tendsto (fun k : ℕ ↦ carrierHom L (gn (φ_sub k))) atTop (𝓝 1) := by
        rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
        have heq_seq : (fun k : ℕ ↦ (carrierHom L (gn (φ_sub k))).1) =
            (fun k : ℕ ↦ NormedSpace.exp ((1 / (φ_sub k + 1 : ℝ)) • X)) := by
          funext k; exact congrArg Subtype.val (hgn (φ_sub k))
        change Tendsto (fun k : ℕ ↦ (carrierHom L (gn (φ_sub k))).1) atTop
          (𝓝 ((1 : carrierRange L).1))
        rw [heq_seq]
        have h0 :
            Tendsto (fun k : ℕ ↦ (1 / (φ_sub k + 1 : ℝ)) • X)
              atTop (𝓝 ((0 : ℝ) • X)) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            hφ_mono.tendsto_atTop).smul_const X
        rw [zero_smul] at h0
        have hexp0 :
            Tendsto (fun k : ℕ ↦ NormedSpace.exp ((1 / (φ_sub k + 1 : ℝ)) • X))
              atTop (𝓝 (NormedSpace.exp 0)) :=
          (continuous_matrix_exp.tendsto 0).comp h0
        rwa [NormedSpace.exp_zero] at hexp0
      exact tendsto_nhds_unique hc1 hc2
    let vk : ℕ → G := fun k ↦ g_lim⁻¹ * gn (φ_sub k)
    have hvk_tend : Tendsto vk atTop (𝓝 1) := by
      simpa [vk] using (tendsto_const_nhds (x := g_lim⁻¹)).mul hg_conv
    have hRvk_tend : Tendsto (fun k : ℕ ↦ frobNorm (R.ρ (vk k) - 1)) atTop (𝓝 0) := by
      have hm : Tendsto (fun k : ℕ ↦ R.ρ (vk k) - 1) atTop (𝓝 (R.ρ 1 - 1)) :=
        (((continuous_matrix fun i j ↦ R.ρ_cont i j).sub continuous_const).tendsto 1).comp
          hvk_tend
      rw [R.ρ_one, sub_self] at hm
      have hf0 :
          Tendsto (fun k : ℕ ↦ frobNorm (R.ρ (vk k) - 1)) atTop (𝓝 (frobNorm 0)) :=
        (continuous_frobNorm.tendsto 0).comp hm
      rwa [frobNorm_zero] at hf0
    set r_cap : ℝ := min δ_f (1 / 20)
    have hr_pos : 0 < r_cap := lt_min hδ_f_pos (by norm_num)
    have ht_tend :
        Tendsto (fun k : ℕ ↦ frobNorm ((1 / (φ_sub k + 1 : ℝ)) • X)) atTop (𝓝 0) := by
      have h0 :
          Tendsto (fun k : ℕ ↦ (1 / (φ_sub k + 1 : ℝ)) * frobNorm X)
            atTop (𝓝 (0 * frobNorm X)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          hφ_mono.tendsto_atTop).mul_const (frobNorm X)
      rw [zero_mul] at h0
      refine h0.congr fun k ↦ ?_
      rw [frobNorm_smul, abs_of_nonneg (by positivity)]
    have hev1 := hRvk_tend.eventually (gt_mem_nhds hr_pos)
    have hev2 := ht_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))
    obtain ⟨k₀, hk₁, hk₂⟩ := (hev1.and hev2).exists
    let u₀ : Matrix.unitaryGroup (Fin (L.repDim + d₂)) ℂ := repToUnitaryHom R (vk k₀)
    have hu₀_mem : u₀ ∈ H_f := ⟨vk k₀, rfl⟩
    have hu₀_lt :
        frobNorm ((u₀ : Matrix (Fin (L.repDim + d₂)) (Fin (L.repDim + d₂)) ℂ) - 1) < δ_f :=
      lt_of_lt_of_le hk₁ (min_le_left _ _)
    obtain ⟨Z₀, hZ₀_mem, hZ₀_norm, hZ₀_exp⟩ := hsurj_f u₀ hu₀_mem hu₀_lt
    have hZ₀_20 : frobNorm Z₀ ≤ 2 * (1 / 20) := by
      have hu₀_20 :
          frobNorm ((u₀ : Matrix (Fin (L.repDim + d₂)) (Fin (L.repDim + d₂)) ℂ) - 1) < 1 / 20 :=
        lt_of_lt_of_le hk₁ (min_le_right _ _)
      linarith
    have hZ₀_top_tenth : frobNorm (topLeftBlock Z₀) ≤ 1 / 10 := by
      have h1 := frobNorm_topLeftBlock_le Z₀
      linarith
    set tk : ℝ := 1 / (φ_sub k₀ + 1 : ℝ)
    have htk_pos : 0 < tk := by dsimp [tk]; positivity
    have htkX_tenth : frobNorm (tk • X) ≤ 1 / 10 := le_of_lt hk₂
    have hexp_top_eq : NormedSpace.exp (topLeftBlock Z₀) = NormedSpace.exp (tk • X) := by
      have hv := congrArg Subtype.val hZ₀_exp
      change directSumMat (L.carrier.rep.ρ (vk k₀)) (R₂.ρ (vk k₀)) =
        NormedSpace.exp Z₀ at hv
      rw [(hZ_blocks Z₀ hZ₀_mem).1, exp_directSumMat] at hv
      have ht := congrArg topLeftBlock hv
      rw [topLeftBlock_directSumMat, topLeftBlock_directSumMat] at ht
      have hvk_top : L.carrier.rep.ρ (vk k₀) = NormedSpace.exp (tk • X) := by
        dsimp [vk]
        rw [L.carrier.rep.ρ_mul]
        have hglim1 : L.carrier.rep.ρ g_lim⁻¹ = 1 := by
          have hg1 : L.carrier.rep.ρ g_lim = 1 :=
            congrArg Subtype.val (MonoidHom.mem_ker.mp hg_lim_ker)
          have hm := L.carrier.rep.ρ_mul g_lim⁻¹ g_lim
          rw [inv_mul_cancel, L.carrier.rep.ρ_one, hg1, Matrix.mul_one] at hm
          exact hm.symm
        rw [hglim1, Matrix.one_mul]
        exact congrArg Subtype.val (hgn (φ_sub k₀))
      rw [hvk_top] at ht
      exact ht.symm
    have htop_eq : topLeftBlock Z₀ = tk • X := by
      have hlip := (exp_biLipschitz_tenth hZ₀_top_tenth htkX_tenth).1
      rw [hexp_top_eq, sub_self, frobNorm_zero] at hlip
      exact sub_eq_zero.mp (frobNorm_eq_zero.mp
        (le_antisymm (by linarith) (frobNorm_nonneg _)))
    refine ⟨⟨tk⁻¹ • Z₀, 𝔤_f.smul_mem tk⁻¹ hZ₀_mem⟩, Subtype.ext ?_⟩
    change tk⁻¹ • topLeftBlock Z₀ = X
    rw [htop_eq, smul_smul, inv_mul_cancel₀ htk_pos.ne', one_smul]

private lemma exists_killing_directSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d₂ : ℕ} (R₂ : ContUnitaryRep G d₂) :
    let R := directSumRep L.carrier.rep R₂
    let H_f : Subgroup (Matrix.unitaryGroup (Fin (L.repDim + d₂)) ℂ) :=
      (repToUnitaryHom R).range
    let hClosed_f : IsClosed (H_f : Set (Matrix.unitaryGroup (Fin (L.repDim + d₂)) ℂ)) :=
      (isCompact_range (continuous_repToUnitaryHom R)).isClosed
    let 𝔤_f := lieTangent H_f hClosed_f
    3 ≤ Module.finrank ℝ 𝔤_f ∧
      ∃ c_R : ℝ, 0 < c_R ∧
        ∀ {k : ℕ} (e : Fin k → 𝔤_f),
          (∀ w : 𝔤_f, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1)) →
          ∀ Z₁ ∈ 𝔤_f, ∀ Z₂ ∈ 𝔤_f,
            killingBilinear e Z₁ Z₂ = c_R * frobInner Z₁ Z₂ := by
  intro R H_f hClosed_f 𝔤_f
  let H₀ := carrierRange L
  have hClosed₀ := isClosed_carrierRange L
  let 𝔤₀ := lieTangent H₀ hClosed₀
  have hZ_blocks := lieTangent_directSum_blocks L R₂
  let π₁_lin : 𝔤_f →ₗ[ℝ] 𝔤₀ :=
    { toFun := fun Z ↦ ⟨topLeftBlock Z.1, (hZ_blocks Z.1 Z.2).2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext i j; rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext i j; rfl) }
  let e_lie : 𝔤_f ≃ₗ[ℝ] 𝔤₀ :=
    LinearEquiv.ofBijective π₁_lin (lieTangent_directSum_bijective L R₂)
  have he_brack : ∀ Z₁ Z₂ : 𝔤_f,
      topLeftBlock (Z₁.1 * Z₂.1 - Z₂.1 * Z₁.1) =
        topLeftBlock Z₁.1 * topLeftBlock Z₂.1 - topLeftBlock Z₂.1 * topLeftBlock Z₁.1 := by
    intro Z₁ Z₂
    have h1 := (hZ_blocks Z₁.1 Z₁.2).1
    have h2 := (hZ_blocks Z₂.1 Z₂.2).1
    conv_lhs => rw [h1, h2]
    rw [← directSumMat_mul, ← directSumMat_mul]
    have hsub : directSumMat (topLeftBlock Z₁.1 * topLeftBlock Z₂.1)
          (botRightBlock Z₁.1 * botRightBlock Z₂.1) -
        directSumMat (topLeftBlock Z₂.1 * topLeftBlock Z₁.1)
          (botRightBlock Z₂.1 * botRightBlock Z₁.1) =
        directSumMat
          (topLeftBlock Z₁.1 * topLeftBlock Z₂.1 -
            topLeftBlock Z₂.1 * topLeftBlock Z₁.1)
          (botRightBlock Z₁.1 * botRightBlock Z₂.1 -
            botRightBlock Z₂.1 * botRightBlock Z₁.1) := by
      have := directSumMat_add
        (topLeftBlock Z₁.1 * topLeftBlock Z₂.1 - topLeftBlock Z₂.1 * topLeftBlock Z₁.1)
        (topLeftBlock Z₂.1 * topLeftBlock Z₁.1)
        (botRightBlock Z₁.1 * botRightBlock Z₂.1 - botRightBlock Z₂.1 * botRightBlock Z₁.1)
        (botRightBlock Z₂.1 * botRightBlock Z₁.1)
      simp only [sub_add_cancel] at this
      exact (eq_sub_of_add_eq this.symm).symm
    rw [hsub, topLeftBlock_directSumMat]
  have he_symm_brack : ∀ {X Y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
      (hX : X ∈ 𝔤₀) (hY : Y ∈ 𝔤₀),
      (e_lie.symm ⟨X * Y - Y * X, lieTangent_commutator_mem hX hY⟩).1 =
        (e_lie.symm ⟨X, hX⟩).1 * (e_lie.symm ⟨Y, hY⟩).1 -
          (e_lie.symm ⟨Y, hY⟩).1 * (e_lie.symm ⟨X, hX⟩).1 := by
    intro X Y hX hY
    let Z₁ := e_lie.symm ⟨X, hX⟩
    let Z₂ := e_lie.symm ⟨Y, hY⟩
    let Z₁₂ : 𝔤_f := ⟨Z₁.1 * Z₂.1 - Z₂.1 * Z₁.1, lieTangent_commutator_mem Z₁.2 Z₂.2⟩
    have hmap : e_lie Z₁₂ = ⟨X * Y - Y * X, lieTangent_commutator_mem hX hY⟩ := by
      apply Subtype.ext
      change topLeftBlock (Z₁.1 * Z₂.1 - Z₂.1 * Z₁.1) = X * Y - Y * X
      rw [he_brack Z₁ Z₂]
      have hX1 : topLeftBlock Z₁.1 = X :=
        congrArg Subtype.val (e_lie.apply_symm_apply ⟨X, hX⟩)
      have hY1 : topLeftBlock Z₂.1 = Y :=
        congrArg Subtype.val (e_lie.apply_symm_apply ⟨Y, hY⟩)
      rw [hX1, hY1]
    exact congrArg Subtype.val (e_lie.symm_apply_eq.mpr hmap.symm)
  let lift₀ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ →
      Matrix (Fin (L.repDim + d₂)) (Fin (L.repDim + d₂)) ℂ :=
    fun X ↦ (e_lie.symm ⟨projLie H₀ hClosed₀ X, projLie_mem H₀ hClosed₀ X⟩).1
  have hlift₀_mem : ∀ {X} (hX : X ∈ 𝔤₀), lift₀ X = (e_lie.symm ⟨X, hX⟩).1 := by
    intro X hX
    dsimp [lift₀]
    have hp : (⟨projLie H₀ hClosed₀ X, projLie_mem H₀ hClosed₀ X⟩ : 𝔤₀) = ⟨X, hX⟩ := by
      apply Subtype.ext
      refine frobOrth_unique 𝔤₀ (projLie_mem H₀ hClosed₀ X)
        (projLie_orth H₀ hClosed₀ X) hX ?_
      intro W _; rw [sub_self, frobInner_zero_right]
    rw [hp]
  let B_form :
      Matrix (Fin L.repDim) (Fin L.repDim) ℂ →
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ → ℝ :=
    fun X Y ↦ frobInner (lift₀ X) (lift₀ Y)
  have hα_ex := adInvariant_bilinear_schur_unique L B_form
    (fun X _ Y _ ↦ frobInner_symm (lift₀ X) (lift₀ Y))
    (fun X₁ hX₁ X₂ hX₂ Y _ ↦ by
      dsimp [B_form]
      rw [hlift₀_mem (𝔤₀.add_mem hX₁ hX₂), hlift₀_mem hX₁, hlift₀_mem hX₂]
      have hadd : (⟨X₁ + X₂, 𝔤₀.add_mem hX₁ hX₂⟩ : 𝔤₀) = ⟨X₁, hX₁⟩ + ⟨X₂, hX₂⟩ := rfl
      rw [hadd, map_add, Submodule.coe_add, frobInner_add_left])
    (fun c X hX Y _ ↦ by
      dsimp [B_form]
      rw [hlift₀_mem (𝔤₀.smul_mem c hX), hlift₀_mem hX]
      have hsm : (⟨c • X, 𝔤₀.smul_mem c hX⟩ : 𝔤₀) = c • ⟨X, hX⟩ := rfl
      rw [hsm, map_smul, Submodule.coe_smul_of_tower, frobInner_smul_left])
    (fun Z hZ X hX Y hY ↦ by
      dsimp [B_form]
      rw [hlift₀_mem (lieTangent_commutator_mem hZ hX),
        hlift₀_mem (lieTangent_commutator_mem hZ hY),
        hlift₀_mem hX, hlift₀_mem hY,
        he_symm_brack hZ hX, he_symm_brack hZ hY]
      exact frobInner_commutator_skew (e_lie.symm ⟨Z, hZ⟩).2.1
        (e_lie.symm ⟨X, hX⟩).1 (e_lie.symm ⟨Y, hY⟩).1)
  let α : ℝ := Classical.choose hα_ex
  have hα_eq := Classical.choose_spec hα_ex
  have hα_ge_one : 1 ≤ α := by
    have hm3 : 3 ≤ Module.finrank ℝ 𝔤₀ := three_le_finrank_lieTangent L
    obtain ⟨e₀, he₀_on, _⟩ := exists_frobOrthonormal_basis 𝔤₀
    let i₀ : Fin (Module.finrank ℝ 𝔤₀) := ⟨0, by omega⟩
    let X₀ := (e₀ i₀).1
    have hX₀_mem : X₀ ∈ 𝔤₀ := (e₀ i₀).2
    have hX₀_n : frobNorm X₀ = 1 := he₀_on.1 i₀
    have hb := hα_eq X₀ hX₀_mem X₀ hX₀_mem
    dsimp [B_form] at hb
    rw [frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq, hX₀_n, one_pow,
      mul_one, hlift₀_mem hX₀_mem] at hb
    have htop : topLeftBlock (e_lie.symm ⟨X₀, hX₀_mem⟩).1 = X₀ :=
      congrArg Subtype.val (e_lie.apply_symm_apply ⟨X₀, hX₀_mem⟩)
    have hle := frobNorm_topLeftBlock_le (e_lie.symm ⟨X₀, hX₀_mem⟩).1
    rw [htop, hX₀_n] at hle
    nlinarith [frobNorm_nonneg (e_lie.symm ⟨X₀, hX₀_mem⟩).1]
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge_one
  have hZ_inner : ∀ Z₁ Z₂ : 𝔤_f,
      frobInner Z₁.1 Z₂.1 = α * frobInner (topLeftBlock Z₁.1) (topLeftBlock Z₂.1) := by
    intro Z₁ Z₂
    have h1 : (e_lie.symm (e_lie Z₁)).1 = Z₁.1 :=
      congrArg Subtype.val (e_lie.symm_apply_apply Z₁)
    have h2 : (e_lie.symm (e_lie Z₂)).1 = Z₂.1 :=
      congrArg Subtype.val (e_lie.symm_apply_apply Z₂)
    have hb := hα_eq (e_lie Z₁).1 (e_lie Z₁).2 (e_lie Z₂).1 (e_lie Z₂).2
    dsimp [B_form] at hb
    rw [hlift₀_mem (e_lie Z₁).2, hlift₀_mem (e_lie Z₂).2] at hb
    change frobInner (e_lie.symm (e_lie Z₁)).1 (e_lie.symm (e_lie Z₂)).1 =
      α * frobInner (topLeftBlock Z₁.1) (topLeftBlock Z₂.1) at hb
    rw [h1, h2] at hb
    exact hb
  have hKilling_f : ∀ {k : ℕ} (e : Fin k → 𝔤_f),
      (∀ w : 𝔤_f, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1)) →
      ∀ Z₁ ∈ 𝔤_f, ∀ Z₂ ∈ 𝔤_f,
        killingBilinear e Z₁ Z₂ = (killingRatio L / α) * frobInner Z₁ Z₂ := by
    intro k e hspan Z₁ hZ₁ Z₂ hZ₂
    let s : ℝ := Real.sqrt α
    have hs_sq : s * s = α := Real.mul_self_sqrt hα_pos.le
    let e₀_proj : Fin k → 𝔤₀ := fun i ↦ s • e_lie (e i)
    have hspan₀ :
        ∀ w₀ : 𝔤₀, w₀.1 = linComb e₀_proj (fun i ↦ frobInner (e₀_proj i).1 w₀.1) := by
      intro w₀
      let wf : 𝔤_f := e_lie.symm w₀
      have hwf := hspan wf
      have ht := congrArg topLeftBlock hwf
      have htop_wf : topLeftBlock wf.1 = w₀.1 :=
        congrArg Subtype.val (e_lie.apply_symm_apply w₀)
      rw [htop_wf] at ht
      have htop_lc : topLeftBlock (linComb e (fun i ↦ frobInner (e i).1 wf.1)) =
          ∑ i : Fin k, frobInner (e i).1 wf.1 • topLeftBlock (e i).1 := by
        unfold linComb
        have hsum : ∀ S : Finset (Fin k),
            topLeftBlock (∑ i ∈ S, frobInner (e i).1 wf.1 • (e i).1) =
              ∑ i ∈ S, frobInner (e i).1 wf.1 • topLeftBlock (e i).1 := by
          intro S
          induction S using Finset.induction_on with
          | empty => ext a b; rfl
          | insert a S ha ih =>
              rw [Finset.sum_insert ha]
              have hadd : topLeftBlock (frobInner (e a).1 wf.1 • (e a).1 +
                  ∑ i ∈ S, frobInner (e i).1 wf.1 • (e i).1) =
                  frobInner (e a).1 wf.1 • topLeftBlock (e a).1 +
                    topLeftBlock (∑ i ∈ S, frobInner (e i).1 wf.1 • (e i).1) := by
                ext p q; rfl
              rw [hadd, ih, Finset.sum_insert ha]
        exact hsum Finset.univ
      rw [htop_lc] at ht
      conv_lhs => rw [ht]
      unfold linComb
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only
      have hi_val : (e₀_proj i).1 = s • topLeftBlock (e i).1 := rfl
      rw [hi_val, frobInner_smul_left, smul_smul]
      have hinner_eq :
          frobInner (e i).1 wf.1 = α * frobInner (topLeftBlock (e i).1) w₀.1 := by
        rw [hZ_inner (e i) wf, htop_wf]
      rw [hinner_eq]
      congr 1
      rw [← hs_sq]; ring
    have hadMat_eq :
        ∀ {W : Matrix (Fin (L.repDim + d₂)) (Fin (L.repDim + d₂)) ℂ} (hW : W ∈ 𝔤_f),
        adMat e W = adMat e₀_proj (topLeftBlock W) := by
      intro W hW
      ext i j
      simp only [adMat]
      have hcomm_mem : W * (e j).1 - (e j).1 * W ∈ 𝔤_f :=
        lieTangent_commutator_mem hW (e j).2
      rw [hZ_inner (e i) ⟨W * (e j).1 - (e j).1 * W, hcomm_mem⟩,
        he_brack ⟨W, hW⟩ (e j)]
      have hi_val : (e₀_proj i).1 = s • topLeftBlock (e i).1 := rfl
      have hj_val : (e₀_proj j).1 = s • topLeftBlock (e j).1 := rfl
      rw [hi_val, hj_val, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub,
        frobInner_smul_left, frobInner_smul_right]
      dsimp only
      rw [← hs_sq]; ring
    rw [killingBilinear_eq_neg_trace_adMat (fun _ hW ↦ lieTangent_skew hW)
        (fun _ hA _ hB ↦ lieTangent_commutator_mem hA hB) e hspan hZ₁,
      hadMat_eq hZ₁, hadMat_eq hZ₂,
      ← killingBilinear_eq_neg_trace_adMat (fun _ hW ↦ lieTangent_skew hW)
        (fun _ hA _ hB ↦ lieTangent_commutator_mem hA hB) e₀_proj hspan₀
        (hZ_blocks Z₁ hZ₁).2,
      killingBilinear_eq_killingRatio L e₀_proj hspan₀
        (hZ_blocks Z₁ hZ₁).2 (hZ_blocks Z₂ hZ₂).2,
      hZ_inner ⟨Z₁, hZ₁⟩ ⟨Z₂, hZ₂⟩]
    field_simp [hα_pos.ne']
  refine ⟨by rw [LinearEquiv.finrank_eq e_lie]; exact three_le_finrank_lieTangent L,
    killingRatio L / α, div_pos (killingRatio_pos L) hα_pos,
    fun e hspan _ hX _ hY ↦ hKilling_f e hspan _ hX _ hY⟩

/-- **PW3a (`faithfulGaugeCarrier_of_directSum`):** Upgrades any injective direct sum
`directSumRep L.carrier.rep R₂` on `(G, L)` into a `FaithfulGaugeCarrier G (L.repDim + d₂)` via
exact block-projection Lie-algebra isomorphism and Schur–Killing uniqueness. -/
def faithfulGaugeCarrier_of_directSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d₂ : ℕ} (R₂ : ContUnitaryRep G d₂)
    (hinj : Function.Injective (directSumRep L.carrier.rep R₂).ρ) :
    FaithfulGaugeCarrier G (L.repDim + d₂) where
  rep := directSumRep L.carrier.rep R₂
  two_le_dim := by have := L.hrepDim; omega
  faithful := hinj
  not_mul_comm := L.carrier.not_mul_comm
  invForm := stdHermForm
  hForm_pos := fun _ hv ↦ stdHermForm_pos hv
  hForm_inv := fun g u v ↦
    stdHermForm_unitary_inv ((directSumRep L.carrier.rep R₂).ρ_conjTranspose_mul g) u v
  lieAlg := lieTangent (repToUnitaryHom (directSumRep L.carrier.rep R₂)).range
    (isCompact_range (continuous_repToUnitaryHom (directSumRep L.carrier.rep R₂))).isClosed
  hLie_skew := fun _ hX ↦ lieTangent_skew hX
  hLie_brack := fun _ hX _ hY ↦ lieTangent_commutator_mem hX hY
  hLie_exp := fun X hX t ↦ by
    obtain ⟨g, hg⟩ := hX.2 t
    exact ⟨g, congrArg Subtype.val hg⟩
  hLie_maximal := fun X hX hexp ↦ ⟨hX, fun t ↦ by
    obtain ⟨g, hg⟩ := hexp t
    exact ⟨g, Subtype.ext hg⟩⟩
  hLie_dim := (exists_killing_directSum L R₂).1
  c_R := Classical.choose (exists_killing_directSum L R₂).2
  hc_R_pos := (Classical.choose_spec (exists_killing_directSum L R₂).2).1
  hKilling_prop := fun e hspan _ hX _ hY ↦
    (Classical.choose_spec (exists_killing_directSum L R₂).2).2 e hspan _ hX _ hY

private lemma exists_extra_rep_separating_finset
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : Finset G) (hs_cent : ∀ g ∈ s, g ∈ Subgroup.center G)
    (hs_ne : ∀ g ∈ s, g ≠ 1) :
    ∃ (d₂ : ℕ) (R₂ : ContUnitaryRep G d₂), ∀ g ∈ s, R₂.ρ g ≠ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0,
        { ρ := fun _ ↦ 1
          ρ_one := rfl
          ρ_mul := fun _ _ ↦ (Matrix.one_mul 1).symm
          ρ_unitary := fun _ ↦ by simp
          ρ_cont := fun i ↦ Fin.elim0 i }, ?_⟩
      intro g hg; exact absurd hg (Finset.notMem_empty g)
  | insert a s ha ih =>
      have ha_cent : a ∈ Subgroup.center G := hs_cent a (Finset.mem_insert_self a s)
      have ha_ne : a ≠ 1 := hs_ne a (Finset.mem_insert_self a s)
      obtain ⟨d_a, _, R_a, hRa⟩ :=
        exists_contUnitaryRep_separating_central ha_cent ha_ne
      obtain ⟨d_s, R_s, hRs⟩ := ih
        (fun g hg ↦ hs_cent g (Finset.mem_insert_of_mem hg))
        (fun g hg ↦ hs_ne g (Finset.mem_insert_of_mem hg))
      refine ⟨d_a + d_s, directSumRep R_a R_s, ?_⟩
      intro g hg h1
      have hp : (R_a.ρ g, R_s.ρ g) = (1, 1) :=
        directSumMat_injective (h1.trans (directSumMat_one d_a d_s).symm)
      rcases Finset.mem_insert.mp hg with rfl | hgs
      · exact hRa (congrArg Prod.fst hp)
      · exact hRs g hgs (congrArg Prod.snd hp)

private abbrev faithfulRange {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : Subgroup (Matrix.unitaryGroup (Fin d) ℂ) :=
  (repToUnitaryHom F.rep).range

private instance instCompactSpaceFaithfulRange {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    CompactSpace (faithfulRange F) :=
  isCompact_iff_compactSpace.mp (isCompact_range (continuous_repToUnitaryHom F.rep))

private lemma isClosed_faithfulRange {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    IsClosed (faithfulRange F : Set (Matrix.unitaryGroup (Fin d) ℂ)) :=
  (isCompact_range (continuous_repToUnitaryHom F.rep)).isClosed

private lemma lieAlg_eq_lieTangent_faithfulRange {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    F.lieAlg = lieTangent (faithfulRange F) (isClosed_faithfulRange F) := by
  ext X
  constructor
  · intro hX
    refine ⟨F.hLie_skew X hX, fun t ↦ ?_⟩
    obtain ⟨g, hg⟩ := F.hLie_exp X hX t
    exact ⟨g, Subtype.ext hg⟩
  · rintro ⟨hsk, hexp⟩
    refine F.hLie_maximal X hsk fun t ↦ ?_
    obtain ⟨g, hg⟩ := hexp t
    exact ⟨g, congrArg Subtype.val hg⟩

/-- **PW3b (`faithfulGaugeCarrier_plaquette_largeField_evenBox`):**
Sharp `C_rate * β ^ (8 * finrank ℝ F.lieAlg) * exp(-(β * δ))` four-dimensional even-box Wilson
plaquette large-field bound for ANY `F : FaithfulGaugeCarrier G d` (including reducible direct-sum
carriers such as `Spin(4k)` Dirac `S_+ ⊕ S_-`). -/
theorem faithfulGaugeCarrier_plaquette_largeField_evenBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ),
        (∀ μ, N μ = 2 * n μ) →
        ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
          wilsonProb4D G F.wilsonPlaq β N
              {U | δ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
            C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ)) := by
  set d_𝔤 := Module.finrank ℝ F.lieAlg
  have hdim_eq : Module.finrank ℝ (lieTangent (faithfulRange F) (isClosed_faithfulRange F)) =
      d_𝔤 := by rw [← lieAlg_eq_lieTangent_faithfulRange F]
  let ontoF : G →* faithfulRange F := (repToUnitaryHom F.rep).rangeRestrict
  have honto_cont : Continuous ontoF :=
    (continuous_repToUnitaryHom F.rep).subtype_mk _
  have honto_meas : Measurable ontoF := honto_cont.measurable
  have hmap_haar : Measure.map ontoF (probHaar G) = probHaar (faithfulRange F) := by
    set μM : Measure (faithfulRange F) := Measure.map ontoF (probHaar G)
    have hprob : IsProbabilityMeasure μM :=
      ⟨by rw [Measure.map_apply honto_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hleft : Measure.IsMulLeftInvariant μM := ⟨fun a ↦ by
      obtain ⟨ga, rfl⟩ := (repToUnitaryHom F.rep).rangeRestrict_surjective a
      dsimp only [μM]
      rw [Measure.map_map (measurable_const_mul (ontoF ga)) honto_meas]
      have hcomp : (fun x : faithfulRange F ↦ ontoF ga * x) ∘ ontoF =
          ontoF ∘ (fun g : G ↦ ga * g) := funext fun g ↦ (ontoF.map_mul ga g).symm
      rw [hcomp, ← Measure.map_map honto_meas (measurable_const_mul ga), probHaar_mul_left G ga]⟩
    exact @eq_probHaar_of_isMulLeftInvariant_prob (faithfulRange F) _ _ _ _ _ _ μM hleft hprob
  obtain ⟨C_lo, hClo_pos, hlo⟩ :=
    haarBall_lower_regular (faithfulRange F) (isClosed_faithfulRange F)
  rw [hdim_eq] at hlo
  set C_ball : ℝ := C_lo / (2 : ℝ) ^ d_𝔤
  have hCb_pos : 0 < C_ball := div_pos hClo_pos (by positivity)
  have hball : ∀ r : ℝ, 0 < r → r ≤ 1 →
      C_ball * r ^ d_𝔤 ≤
        ((probHaar G) {g : G | (d : ℝ) - F.wilsonPlaq g < r ^ 2}).toReal := fun r hr0 hr1 ↦ by
    have hb := hlo (r / 2) (by linarith) (by linarith)
    have hsub : ontoF ⁻¹' haarBall (faithfulRange F) (r / 2) ⊆
        {g : G | (d : ℝ) - F.wilsonPlaq g < r ^ 2} := fun g hg ↦ by
      change (d : ℝ) - F.wilsonPlaq g < r ^ 2
      change frobNorm (((ontoF g).1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤ r / 2 at hg
      have hnn := frobNorm_nonneg (((ontoF g).1 : Matrix (Fin d) (Fin d) ℂ) - 1)
      have hsq : frobNorm (((ontoF g).1 : Matrix (Fin d) (Fin d) ℂ) - 1) ^ 2 ≤ (r / 2) ^ 2 :=
        pow_le_pow_left₀ hnn hg 2
      have hdef : 2 * ((d : ℝ) - F.wilsonPlaq g) =
          frobNorm (((ontoF g).1 : Matrix (Fin d) (Fin d) ℂ) - 1) ^ 2 := by
        have h2 := CarrierSmallBallRate4D.two_deficit_eq F.rep (1 : G) g
        rw [inv_one, one_mul] at h2
        change 2 * ((d : ℝ) - charPlaq G F.rep g) = _
        rw [h2, ← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hv : ((ontoF g).1 : Matrix (Fin d) (Fin d) ℂ) i j = F.rep.ρ g i j := rfl
        have h1 : F.rep.ρ (1 : G) i j = (1 : Matrix (Fin d) (Fin d) ℂ) i j := by rw [F.rep.ρ_one]
        rw [Complex.normSq_apply, Matrix.sub_apply, hv, h1, Complex.sub_re, Complex.sub_im]
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
      nlinarith
    have hmap_eq : (probHaar (faithfulRange F)).real (haarBall (faithfulRange F) (r / 2)) =
        ((probHaar G) (ontoF ⁻¹' haarBall (faithfulRange F) (r / 2))).toReal := by
      rw [MeasureTheory.measureReal_def, ← hmap_haar,
        Measure.map_apply honto_meas (measurableSet_haarBall (faithfulRange F) (r / 2))]
    have hmono : ((probHaar G) (ontoF ⁻¹' haarBall (faithfulRange F) (r / 2))).toReal ≤
        ((probHaar G) {g : G | (d : ℝ) - F.wilsonPlaq g < r ^ 2}).toReal :=
      ENNReal.toReal_mono (measure_ne_top (probHaar G) _) (measure_mono hsub)
    have halg : C_ball * r ^ d_𝔤 = C_lo * (r / 2) ^ d_𝔤 := by
      dsimp [C_ball]; rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
    rw [halg]; exact (hb.trans_eq hmap_eq).trans hmono
  set C_rate : ℝ := C_ball⁻¹ ^ 16 * Real.exp 384
  refine ⟨C_rate, by positivity, fun {N} _ n hN {β} hβ p δ ↦ ?_⟩
  have hβ0 : 0 < β := by linarith
  have hsqrt : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  set r : ℝ := 1 / Real.sqrt β
  have hr0 : 0 < r := div_pos zero_lt_one hsqrt
  have hr1 : r ≤ 1 := (div_le_one hsqrt).mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ)
  have hr2 : r ^ 2 = 1 / β := by dsimp [r]; rw [div_pow, one_pow, Real.sq_sqrt hβ0.le]
  have hplaq_eq : F.wilsonPlaq = charPlaq G F.rep := rfl
  have hW : IsOpen {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2} :=
    isOpen_lt (continuous_const.sub (continuous_charPlaq G F.rep)) continuous_const
  have hone_dim : charPlaq G F.rep 1 = (d : ℝ) := CarrierSmallBallRate4D.charPlaq_one_dim F.rep
  have h1W : (1 : G) ∈ {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2} := by
    change (d : ℝ) - charPlaq G F.rep 1 < r ^ 2
    rw [hone_dim, sub_self]; exact sq_pos_of_pos hr0
  have hmax : ∀ g : G, charPlaq G F.rep g ≤ charPlaq G F.rep 1 := fun g ↦ by
    rw [hone_dim]; exact (le_abs_self _).trans (abs_charPlaq_le_dim G F.rep g)
  have hPC := EvenBoxPlaquetteChessboard4D.ymExpect4D_exp_plaquette_deficit_le_evenBox n hN
    (continuous_charPlaq G F.rep) (charPlaq_conj G F.rep) (charPlaq_inv G F.rep) hmax hW h1W
    (m := (d : ℝ) - 16 * r ^ 2)
    (fun a ha b hb c hc e he ↦ CarrierSmallBallRate4D.carrier_plaquette_floor F.rep ha hb hc he)
    (by linarith : (0 : ℝ) ≤ β) le_rfl p
  rw [hone_dim] at hPC
  have hexp : 24 * β * ((d : ℝ) - ((d : ℝ) - 16 * r ^ 2)) = 384 := by
    have h1 : 24 * β * ((d : ℝ) - ((d : ℝ) - 16 * r ^ 2)) = 384 * (β * r ^ 2) := by ring
    rw [h1, hr2, mul_one_div, div_self hβ0.ne', mul_one]
  rw [hexp] at hPC
  have hv := hball r hr0 hr1
  rw [hplaq_eq] at hv
  have hinv : (((probHaar G) {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2}).toReal)⁻¹ ^ 16 ≤
      ((C_ball * r ^ d_𝔤)⁻¹) ^ 16 :=
    pow_le_pow_left₀ (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (inv_anti₀ (mul_pos hCb_pos (pow_pos hr0 _)) hv) 16
  have hr_pow : ((r ^ d_𝔤)⁻¹) ^ 16 = β ^ (8 * d_𝔤) := by
    have hmul : d_𝔤 * 16 = 2 * (8 * d_𝔤) := by ring
    rw [← inv_pow, ← pow_mul, hmul, pow_mul, inv_pow, hr2, one_div, inv_inv]
  have halg : ((C_ball * r ^ d_𝔤)⁻¹) ^ 16 * Real.exp 384 = C_rate * β ^ (8 * d_𝔤) := by
    dsimp [C_rate]; rw [mul_inv, mul_pow, hr_pow]; ring
  have hmom : ymExpect4D G (charPlaq G F.rep) β N
      (fun U ↦ Real.exp (β * ((d : ℝ) - charPlaq G F.rep (plaquetteHolonomy4D U p)))) ≤
      C_rate * β ^ (8 * d_𝔤) :=
    hPC.trans ((mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le).trans_eq halg)
  have hch := PlaquetteChessboard4D.wilsonProb4D_deficit_le_of_expMoment
    (continuous_charPlaq G F.rep)
    β p (θ := β) (δ := δ) (K := C_rate * β ^ (8 * d_𝔤)) (by linarith)
    (by rw [hone_dim]; exact hmom)
  rw [hone_dim, ← hplaq_eq] at hch
  exact hch.trans (le_of_eq (mul_comm _ _))

private lemma exists_faithfulGaugeCarrier_with_finrank_of_simple
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ (d : ℕ) (F : FaithfulGaugeCarrier G d), Module.finrank ℝ F.lieAlg = simpleLieDim L := by
  classical
  have hfin_ker : ((carrierHom L).ker : Set G).Finite := finite_ker_carrierHom L
  let s : Finset G := hfin_ker.toFinset.erase 1
  have hs_cent : ∀ g ∈ s, g ∈ Subgroup.center G := fun g hg ↦
    ker_carrierHom_le_center L (hfin_ker.mem_toFinset.mp (Finset.mem_of_mem_erase hg))
  have hs_ne : ∀ g ∈ s, g ≠ 1 := fun g hg ↦ (Finset.mem_erase.mp hg).1
  obtain ⟨d₂, R₂, hR₂_sep⟩ := exists_extra_rep_separating_finset s hs_cent hs_ne
  have hinj : Function.Injective (directSumRep L.carrier.rep R₂).ρ := by
    refine directSumRep_faithful_of_disjoint_ker L.carrier.rep R₂ fun g hg1 hg2 ↦ ?_
    by_contra hg_ne
    have hg_ker : g ∈ (carrierHom L).ker := MonoidHom.mem_ker.mpr (Subtype.ext hg1)
    exact hR₂_sep g (Finset.mem_erase.mpr ⟨hg_ne, hfin_ker.mem_toFinset.mpr hg_ker⟩) hg2
  let F := faithfulGaugeCarrier_of_directSum L R₂ hinj
  refine ⟨L.repDim + d₂, F, ?_⟩
  let hZ_blocks := lieTangent_directSum_blocks L R₂
  let π₁_lin : F.lieAlg →ₗ[ℝ]
      lieTangent (carrierRange L) (isClosed_carrierRange L) :=
    { toFun := fun Z ↦ ⟨topLeftBlock Z.1, (hZ_blocks Z.1 Z.2).2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext i j; rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext i j; rfl) }
  exact LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective π₁_lin (lieTangent_directSum_bijective L R₂))

/-- **PW3c (`exists_faithfulGaugeCarrier_of_simple`, `W = 0`):**
Every compact connected simple Lie group `(G, L : IsCompactConnectedSimpleLieGroup G)` admits a
faithful continuous unitary gauge carrier `F : FaithfulGaugeCarrier G d` (`2 ≤ d`). -/
theorem exists_faithfulGaugeCarrier_of_simple
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ (d : ℕ), Nonempty (FaithfulGaugeCarrier G d) := by
  obtain ⟨d, F, _⟩ := exists_faithfulGaugeCarrier_with_finrank_of_simple G L
  exact ⟨d, ⟨F⟩⟩

/-!
## Section 5: Direct 4D Wilson Lattice Measure Bindings (`PW4`, `BIND` Class)
-/

/-- **PW4a (`faithful_wilsonProb4D_plaquette_largeField_of_simple`):**
Every compact connected simple Lie group `(G, L)` admits an injective `F : FaithfulGaugeCarrier G d`
(`2 ≤ d`) whose faithful Wilson plaquette action obeys the even-box 4D `wilsonProb4D` large-field
bound `C_rate * β ^ (8 * simpleLieDim L) * exp(-(β * δ))` for all `1 ≤ β`. -/
theorem faithful_wilsonProb4D_plaquette_largeField_of_simple
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ (d : ℕ) (F : FaithfulGaugeCarrier G d) (C_rate : ℝ),
      2 ≤ d ∧ 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ),
        (∀ μ, N μ = 2 * n μ) →
        ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
          wilsonProb4D G F.wilsonPlaq β N
              {U | δ ≤ (d : ℝ) -
                F.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
            C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ)) := by
  obtain ⟨d, F, hdim⟩ := exists_faithfulGaugeCarrier_with_finrank_of_simple G L
  obtain ⟨C_rate, hC_pos, hbound⟩ := faithfulGaugeCarrier_plaquette_largeField_evenBox F
  rw [hdim] at hbound
  exact ⟨d, F, C_rate, F.two_le_dim, hC_pos, hbound⟩

/-- **PW4b (`faithful_ymExpect4D_closedLoop_gauge_inv_of_simple`):**
Every compact connected simple Lie group `(G, L)` admits an injective `F : FaithfulGaugeCarrier G d`
(`2 ≤ d`) such that every renormalized closed-loop polynomial combination
`closedLoopPolyCombo F.rep p mix x` is strictly gauge-invariant both pointwise and under the
four-dimensional Euclidean Wilson expectation `ymExpect4D`. -/
theorem faithful_ymExpect4D_closedLoop_gauge_inv_of_simple
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ (d : ℕ) (F : FaithfulGaugeCarrier G d),
      2 ≤ d ∧ Function.Injective F.rep.ρ ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
        (p : ClosedLoopPoly4D) (mix : List (ℝ × ClosedLoopPoly4D))
        (x : Site4D N) (g : Site4D N → G),
        (∀ U : Link4D N → G,
          closedLoopPolyCombo F.rep p mix x (gaugeTransform4D g U) =
            closedLoopPolyCombo F.rep p mix x U) ∧
        ymExpect4D G F.wilsonPlaq β N
            (fun U ↦ closedLoopPolyCombo F.rep p mix x (gaugeTransform4D g U)) =
          ymExpect4D G F.wilsonPlaq β N
            (fun U ↦ closedLoopPolyCombo F.rep p mix x U) := by
  obtain ⟨d, ⟨F⟩⟩ := exists_faithfulGaugeCarrier_of_simple G L
  refine ⟨d, F, F.two_le_dim, F.faithful, fun {N} _ β p mix x g ↦ ⟨?_, ?_⟩⟩
  · intro U
    exact closedLoopPolyCombo_gauge_inv F.rep p mix x g U
  · exact ymExpect4D_gauge_invariant (G := G)
      (charPlaq_conj G F.rep) β N
      (fun U ↦ closedLoopPolyCombo F.rep p mix x U) g

/-- **PW4c (`so2_no_faithfulGaugeCarrier`):** Two-sided abelian control refusing `SO(2)` across all
matrix dimensions `d : ℕ`. -/
theorem so2_no_faithfulGaugeCarrier (d : ℕ) :
    IsEmpty (FaithfulGaugeCarrier (SONGroup 2) d) :=
  ⟨fun F ↦ F.not_mul_comm so2_mul_comm⟩

end

end Aperanton.PeterWeylFiniteCenterCore
