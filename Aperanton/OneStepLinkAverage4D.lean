/-
  Aperanton/OneStepLinkAverage4D.lean -- THE AVERAGE OVER THE TRANSLATIONS OF ONE LINK UNDER THE
  PRODUCT HAAR MEASURE: A LINK READ BY ONE FACTOR ONLY, AND A LINK READ BY TWO.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md
  (staked before this module, commit 41482cbadb), item 4 of its route and the tool of item 6;
  prediction S2.

  The tree already has the translation of one link (`linkMul`, module `ColdSetStructure4D`), its
  measure (`measurePreserving_linkMul`), `integral_comp_linkMul` and the links of a plaquette
  (`LinkIn`, lane A13's `PlaquetteSliceCumulant4D`).  This module composes them.

  Part 1.  `NoFeel ℓ W`: `W` does not change under the translations of the link `ℓ`; its calculus.
    `noFeel_hol`: a function of the holonomy of a plaquette that does not contain `ℓ`.
  Part 2.  The average.
    `integral_avg_link`: `∫ Ψ = ∫ (∫ Ψ(linkMul ℓ c U) dc) dU`.
    `integral_mul_noFeel`: `∫ Ψ W = ∫ (∫ Ψ(linkMul ℓ c U) dc) W(U) dU` when `W` does not feel `ℓ`.
  Part 3.  A link read by one factor.
    `integral_hol_linkMul`: for a symmetric central `f` and ANY of the four links of `Q`,
       `∫ f(U_Q after the translation by c) dc = ∫ f`.
    `integral_private`: `∫ f(U_Q) W = (∫ f) ∫ W` when `ℓ` is a link of `Q` that `W` does not feel.
    `integral_eq_zero_of_private`: it is `0` when `∫ f = 0`.
  Part 4.  A link read by two factors.
    `integral_two_factor_link`: if `p (linkMul ℓ c U) = c * p U` and
       `q (linkMul ℓ c U) = q U * c⁻¹`, then `∫ h(p) f(q) W = ∫ (f⋆h)(q p) W`.

  What is NOT in this module.  No expansion, no tube, no coupling.  The four-dimensional continuum
  gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepHaarConv
import Aperanton.PlaquetteSliceCumulant4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.OneStep4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes
open Aperanton.PlaquetteFourthCumulant4D Aperanton.PlaquetteSliceCumulant4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-! ## Part 1. Functions that do not feel a link -/

/-- `W` does not change under the translations of the link `ℓ`. -/
def NoFeel (ℓ : Link4D N) (W : (Link4D N → G) → ℝ) : Prop :=
  ∀ (c : G) (U : Link4D N → G), W (linkMul ℓ c U) = W U

lemma noFeel_const (ℓ : Link4D N) (r : ℝ) : NoFeel ℓ (fun _ : Link4D N → G ↦ r) :=
  fun _ _ ↦ rfl

lemma NoFeel.mul {ℓ : Link4D N} {W₁ W₂ : (Link4D N → G) → ℝ} (h1 : NoFeel ℓ W₁)
    (h2 : NoFeel ℓ W₂) : NoFeel ℓ (fun U ↦ W₁ U * W₂ U) := fun c U ↦ by
  show W₁ (linkMul ℓ c U) * W₂ (linkMul ℓ c U) = W₁ U * W₂ U
  rw [h1 c U, h2 c U]

lemma NoFeel.add {ℓ : Link4D N} {W₁ W₂ : (Link4D N → G) → ℝ} (h1 : NoFeel ℓ W₁)
    (h2 : NoFeel ℓ W₂) : NoFeel ℓ (fun U ↦ W₁ U + W₂ U) := fun c U ↦ by
  show W₁ (linkMul ℓ c U) + W₂ (linkMul ℓ c U) = W₁ U + W₂ U
  rw [h1 c U, h2 c U]

lemma NoFeel.sub {ℓ : Link4D N} {W₁ W₂ : (Link4D N → G) → ℝ} (h1 : NoFeel ℓ W₁)
    (h2 : NoFeel ℓ W₂) : NoFeel ℓ (fun U ↦ W₁ U - W₂ U) := fun c U ↦ by
  show W₁ (linkMul ℓ c U) - W₂ (linkMul ℓ c U) = W₁ U - W₂ U
  rw [h1 c U, h2 c U]

lemma NoFeel.const_mul {ℓ : Link4D N} {W : (Link4D N → G) → ℝ} (h : NoFeel ℓ W) (r : ℝ) :
    NoFeel ℓ (fun U ↦ r * W U) := fun c U ↦ by
  show r * W (linkMul ℓ c U) = r * W U
  rw [h c U]

lemma noFeel_prod {ι : Type*} {ℓ : Link4D N} (S : Finset ι) (W : ι → (Link4D N → G) → ℝ)
    (h : ∀ i ∈ S, NoFeel ℓ (W i)) : NoFeel ℓ (fun U ↦ ∏ i ∈ S, W i U) := fun c U ↦
  Finset.prod_congr rfl fun i hi ↦ h i hi c U

lemma noFeel_sum {ι : Type*} {ℓ : Link4D N} (S : Finset ι) (W : ι → (Link4D N → G) → ℝ)
    (h : ∀ i ∈ S, NoFeel ℓ (W i)) : NoFeel ℓ (fun U ↦ ∑ i ∈ S, W i U) := fun c U ↦
  Finset.sum_congr rfl fun i hi ↦ h i hi c U

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ μ, NeZero (N μ)] in
/-- The holonomy of a plaquette that does not contain the link does not feel it. -/
lemma hol_linkMul_of_not_linkIn {ℓ : Link4D N} {Q : Plaquette4D N} (h : ¬ LinkIn ℓ Q) (c : G)
    (U : Link4D N → G) : plaquetteHolonomy4D (linkMul ℓ c U) Q = plaquetteHolonomy4D U Q :=
  plaquetteHolonomy4D_linkMul_of_not_mem ℓ c U Q (fun e ↦ h (Or.inl e))
    (fun e ↦ h (Or.inr (Or.inl e))) (fun e ↦ h (Or.inr (Or.inr (Or.inl e))))
    (fun e ↦ h (Or.inr (Or.inr (Or.inr e))))

/-- A function of the holonomy of a plaquette that does not contain the link does not feel it. -/
lemma noFeel_hol {ℓ : Link4D N} {Q : Plaquette4D N} (h : ¬ LinkIn ℓ Q) (f : G → ℝ) :
    NoFeel ℓ (fun U : Link4D N → G ↦ f (plaquetteHolonomy4D U Q)) := fun c U ↦ by
  show f (plaquetteHolonomy4D (linkMul ℓ c U) Q) = f (plaquetteHolonomy4D U Q)
  rw [hol_linkMul_of_not_linkIn h]

/-! ## Part 2. The average over the translations of one link -/

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [∀ μ, NeZero (N μ)] in
lemma continuous_linkMul_joint (ℓ : Link4D N) :
    Continuous (fun p : G × (Link4D N → G) ↦ linkMul ℓ p.1 p.2) := by
  classical
  refine continuous_pi fun e ↦ ?_
  by_cases h : e = ℓ
  · simp only [linkMul, h, ↓reduceIte]
    exact continuous_fst.mul ((continuous_apply ℓ).comp continuous_snd)
  · simp only [linkMul, h, ↓reduceIte]
    exact (continuous_apply e).comp continuous_snd

/-- **THE INTEGRAL IS THE INTEGRAL OF THE AVERAGE OVER THE TRANSLATIONS OF ONE LINK.** -/
theorem integral_avg_link (ℓ : Link4D N) {Ψ : (Link4D N → G) → ℝ} (hΨ : Continuous Ψ) :
    ∫ U : Link4D N → G, Ψ U ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G, (∫ c : G, Ψ (linkMul ℓ c U) ∂(probHaar G)) ∂(linkHaar4D G N) := by
  have hF : Continuous (fun p : G × (Link4D N → G) ↦ Ψ (linkMul ℓ p.1 p.2)) :=
    hΨ.comp (continuous_linkMul_joint ℓ)
  have hint : Integrable
      (Function.uncurry fun (c : G) (U : Link4D N → G) ↦ Ψ (linkMul ℓ c U))
      ((probHaar G).prod (linkHaar4D G N)) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap := integral_integral_swap hint
  have h1 : ∀ c : G, ∫ U : Link4D N → G, Ψ U ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G, Ψ (linkMul ℓ c U) ∂(linkHaar4D G N) :=
    fun c ↦ (integral_comp_linkMul ℓ c hΨ).symm
  calc ∫ U : Link4D N → G, Ψ U ∂(linkHaar4D G N)
      = ∫ c : G, (∫ U : Link4D N → G, Ψ U ∂(linkHaar4D G N)) ∂(probHaar G) := by
        rw [integral_const, probReal_univ, one_smul]
    _ = ∫ c : G, (∫ U : Link4D N → G, Ψ (linkMul ℓ c U) ∂(linkHaar4D G N)) ∂(probHaar G) :=
        integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = ∫ U : Link4D N → G, (∫ c : G, Ψ (linkMul ℓ c U) ∂(probHaar G)) ∂(linkHaar4D G N) :=
        hswap

/-- A factor that does not feel the link comes out of the average. -/
theorem integral_mul_noFeel (ℓ : Link4D N) {Ψ W : (Link4D N → G) → ℝ} (hΨ : Continuous Ψ)
    (hW : Continuous W) (hWn : NoFeel ℓ W) :
    ∫ U : Link4D N → G, Ψ U * W U ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G, (∫ c : G, Ψ (linkMul ℓ c U) ∂(probHaar G)) * W U
        ∂(linkHaar4D G N) := by
  have hΨW : Continuous (fun U : Link4D N → G ↦ Ψ U * W U) := hΨ.mul hW
  have h0 := integral_avg_link ℓ hΨW
  calc ∫ U : Link4D N → G, Ψ U * W U ∂(linkHaar4D G N)
      = ∫ U : Link4D N → G,
          (∫ c : G, Ψ (linkMul ℓ c U) * W (linkMul ℓ c U) ∂(probHaar G)) ∂(linkHaar4D G N) := h0
    _ = ∫ U : Link4D N → G, (∫ c : G, Ψ (linkMul ℓ c U) ∂(probHaar G)) * W U
          ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        show ∫ c : G, Ψ (linkMul ℓ c U) * W (linkMul ℓ c U) ∂(probHaar G) =
          (∫ c : G, Ψ (linkMul ℓ c U) ∂(probHaar G)) * W U
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
        show Ψ (linkMul ℓ c U) * W (linkMul ℓ c U) = Ψ (linkMul ℓ c U) * W U
        rw [hWn c U]

/-! ## Part 3. A link read by one factor -/

omit [∀ μ, NeZero (N μ)] [T2Space G] [SecondCountableTopology G] in
/-- **THE AVERAGE OF A SYMMETRIC CENTRAL FUNCTION OF THE HOLONOMY OVER THE TRANSLATIONS OF ANY ONE
OF ITS FOUR LINKS IS ITS HAAR INTEGRAL.** -/
theorem integral_hol_linkMul (hN : ∀ μ : Fin 4, 2 ≤ N μ) {f : G → ℝ} (hf : IsCentralSym f)
    {ℓ : Link4D N} {Q : Plaquette4D N} (h : LinkIn ℓ Q) (U : Link4D N → G) :
    ∫ c : G, f (plaquetteHolonomy4D (linkMul ℓ c U) Q) ∂(probHaar G) =
      ∫ g : G, f g ∂(probHaar G) := by
  obtain ⟨y, ⟨⟨α, β⟩, hαβ⟩⟩ := Q
  have hne : α ≠ β := ne_of_lt hαβ
  have hsα : shiftSite4D y α ≠ y :=
    shiftSite4D_ne_self y α (by have := hN α; omega)
  have hsβ : shiftSite4D y β ≠ y :=
    shiftSite4D_ne_self y β (by have := hN β; omega)
  have d12 : ((y, α) : Link4D N) ≠ (shiftSite4D y α, β) := fun h ↦ hne (Prod.ext_iff.mp h).2
  have d13 : ((y, α) : Link4D N) ≠ (shiftSite4D y β, α) :=
    fun h ↦ hsβ (Prod.ext_iff.mp h).1.symm
  have d14 : ((y, α) : Link4D N) ≠ (y, β) := fun h ↦ hne (Prod.ext_iff.mp h).2
  have d23 : ((shiftSite4D y α, β) : Link4D N) ≠ (shiftSite4D y β, α) :=
    fun h ↦ hne (Prod.ext_iff.mp h).2.symm
  have d24 : ((shiftSite4D y α, β) : Link4D N) ≠ (y, β) := fun h ↦ hsα (Prod.ext_iff.mp h).1
  have d34 : ((shiftSite4D y β, α) : Link4D N) ≠ (y, β) := fun h ↦ hne (Prod.ext_iff.mp h).2
  unfold LinkIn at h
  dsimp only at h
  rcases h with h | h | h | h
  · subst h
    have e : ∀ c : G, f (plaquetteHolonomy4D (linkMul (y, α) c U) (y, ⟨(α, β), hαβ⟩)) =
        f (c * (U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ *
          (U (y, β))⁻¹)) := fun c ↦ by
      congr 1
      simp only [plaquetteHolonomy4D, linkMul, d12.symm, d13.symm, d14.symm, ↓reduceIte]
      group
    calc ∫ c : G, f (plaquetteHolonomy4D (linkMul (y, α) c U) (y, ⟨(α, β), hαβ⟩)) ∂(probHaar G)
        = ∫ c : G, f (c * (U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ *
            (U (y, β))⁻¹)) ∂(probHaar G) := integral_congr_ae (Filter.Eventually.of_forall e)
      _ = ∫ g : G, f g ∂(probHaar G) := integral_mul_right_eq_self (fun g : G ↦ f g) _
  · subst h
    have e : ∀ c : G,
        f (plaquetteHolonomy4D (linkMul (shiftSite4D y α, β) c U) (y, ⟨(α, β), hαβ⟩)) =
        f (c * (U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ * (U (y, β))⁻¹ *
          U (y, α))) := fun c ↦ by
      have e2 : plaquetteHolonomy4D (linkMul (shiftSite4D y α, β) c U) (y, ⟨(α, β), hαβ⟩) =
          U (y, α) * (c * (U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ *
            (U (y, β))⁻¹ * U (y, α))) * (U (y, α))⁻¹ := by
        simp only [plaquetteHolonomy4D, linkMul, d12, d23.symm, d24.symm, ↓reduceIte]
        group
      rw [e2, hf.conj]
    calc ∫ c : G,
          f (plaquetteHolonomy4D (linkMul (shiftSite4D y α, β) c U) (y, ⟨(α, β), hαβ⟩))
            ∂(probHaar G)
        = ∫ c : G, f (c * (U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ *
            (U (y, β))⁻¹ * U (y, α))) ∂(probHaar G) :=
          integral_congr_ae (Filter.Eventually.of_forall e)
      _ = ∫ g : G, f g ∂(probHaar G) := integral_mul_right_eq_self (fun g : G ↦ f g) _
  · subst h
    have e : ∀ c : G,
        f (plaquetteHolonomy4D (linkMul (shiftSite4D y β, α) c U) (y, ⟨(α, β), hαβ⟩)) =
        f (c⁻¹ * ((U (y, β))⁻¹ * U (y, α) * U (shiftSite4D y α, β) *
          (U (shiftSite4D y β, α))⁻¹)) := fun c ↦ by
      have e2 : plaquetteHolonomy4D (linkMul (shiftSite4D y β, α) c U) (y, ⟨(α, β), hαβ⟩) =
          (U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹) *
            (c⁻¹ * ((U (y, β))⁻¹ * U (y, α) * U (shiftSite4D y α, β) *
              (U (shiftSite4D y β, α))⁻¹)) *
            (U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹)⁻¹ := by
        simp only [plaquetteHolonomy4D, linkMul, d13, d23, d34.symm, ↓reduceIte]
        group
      rw [e2, hf.conj]
    calc ∫ c : G,
          f (plaquetteHolonomy4D (linkMul (shiftSite4D y β, α) c U) (y, ⟨(α, β), hαβ⟩))
            ∂(probHaar G)
        = ∫ c : G, f (c⁻¹ * ((U (y, β))⁻¹ * U (y, α) * U (shiftSite4D y α, β) *
            (U (shiftSite4D y β, α))⁻¹)) ∂(probHaar G) :=
          integral_congr_ae (Filter.Eventually.of_forall e)
      _ = ∫ c : G, f (c * ((U (y, β))⁻¹ * U (y, α) * U (shiftSite4D y α, β) *
            (U (shiftSite4D y β, α))⁻¹)) ∂(probHaar G) :=
          integral_inv_eq_self (fun c : G ↦ f (c * ((U (y, β))⁻¹ * U (y, α) *
            U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹))) (probHaar G)
      _ = ∫ g : G, f g ∂(probHaar G) := integral_mul_right_eq_self (fun g : G ↦ f g) _
  · subst h
    have e : ∀ c : G, f (plaquetteHolonomy4D (linkMul (y, β) c U) (y, ⟨(α, β), hαβ⟩)) =
        f ((U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ *
          (U (y, β))⁻¹) * c⁻¹) := fun c ↦ by
      congr 1
      simp only [plaquetteHolonomy4D, linkMul, d14, d24, d34, ↓reduceIte]
      group
    calc ∫ c : G, f (plaquetteHolonomy4D (linkMul (y, β) c U) (y, ⟨(α, β), hαβ⟩)) ∂(probHaar G)
        = ∫ c : G, f ((U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ *
            (U (y, β))⁻¹) * c⁻¹) ∂(probHaar G) :=
          integral_congr_ae (Filter.Eventually.of_forall e)
      _ = ∫ c : G, f ((U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ *
            (U (y, β))⁻¹) * c) ∂(probHaar G) :=
          integral_inv_eq_self (fun c : G ↦ f ((U (y, α) * U (shiftSite4D y α, β) *
            (U (shiftSite4D y β, α))⁻¹ * (U (y, β))⁻¹) * c)) (probHaar G)
      _ = ∫ g : G, f g ∂(probHaar G) := integral_mul_left_eq_self (fun g : G ↦ f g) _

/-- **A LINK READ BY ONE FACTOR ONLY MAKES THAT FACTOR INDEPENDENT:**
`∫ f(U_Q) W = (∫ f) ∫ W` when `ℓ` is a link of `Q` that `W` does not feel. -/
theorem integral_private (hN : ∀ μ : Fin 4, 2 ≤ N μ) {f : G → ℝ} (hf : IsCentralSym f)
    {ℓ : Link4D N} {Q : Plaquette4D N} (h : LinkIn ℓ Q)
    {W : (Link4D N → G) → ℝ} (hW : Continuous W) (hWn : NoFeel ℓ W) :
    ∫ U : Link4D N → G, f (plaquetteHolonomy4D U Q) * W U ∂(linkHaar4D G N) =
      (∫ g : G, f g ∂(probHaar G)) * ∫ U : Link4D N → G, W U ∂(linkHaar4D G N) := by
  have hΨ : Continuous (fun U : Link4D N → G ↦ f (plaquetteHolonomy4D U Q)) :=
    hf.cont.comp (continuous_plaquetteHolonomy4D G Q)
  have h0 := integral_mul_noFeel ℓ hΨ hW hWn
  calc ∫ U : Link4D N → G, f (plaquetteHolonomy4D U Q) * W U ∂(linkHaar4D G N)
      = ∫ U : Link4D N → G,
          (∫ c : G, f (plaquetteHolonomy4D (linkMul ℓ c U) Q) ∂(probHaar G)) * W U
            ∂(linkHaar4D G N) := h0
    _ = ∫ U : Link4D N → G, (∫ g : G, f g ∂(probHaar G)) * W U ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        show (∫ c : G, f (plaquetteHolonomy4D (linkMul ℓ c U) Q) ∂(probHaar G)) * W U =
          (∫ g : G, f g ∂(probHaar G)) * W U
        rw [integral_hol_linkMul hN hf h U]
    _ = (∫ g : G, f g ∂(probHaar G)) * ∫ U : Link4D N → G, W U ∂(linkHaar4D G N) :=
        integral_const_mul _ _

/-- **A LINK READ BY ONE FACTOR OF MEAN ZERO KILLS THE INTEGRAL.** -/
theorem integral_eq_zero_of_private (hN : ∀ μ : Fin 4, 2 ≤ N μ) {f : G → ℝ}
    (hf : IsCentralSym f) (hf0 : ∫ g : G, f g ∂(probHaar G) = 0)
    {ℓ : Link4D N} {Q : Plaquette4D N} (h : LinkIn ℓ Q)
    {W : (Link4D N → G) → ℝ} (hW : Continuous W) (hWn : NoFeel ℓ W) :
    ∫ U : Link4D N → G, f (plaquetteHolonomy4D U Q) * W U ∂(linkHaar4D G N) = 0 := by
  rw [integral_private hN hf h hW hWn, hf0, zero_mul]

/-! ## Part 4. A link read by two factors -/

/-- **A LINK READ BY TWO FACTORS GIVES A CONVOLUTION.**  If the translation of `ℓ` by `c`
multiplies `p` by `c` on the left and `q` by `c⁻¹` on the right, and `W` does not feel `ℓ`, then
`∫ h(p) f(q) W = ∫ (f ⋆ h)(q p) W`. -/
theorem integral_two_factor_link (ℓ : Link4D N) {p q : (Link4D N → G) → G}
    (hpc : Continuous p) (hqc : Continuous q)
    (hp : ∀ (c : G) (U : Link4D N → G), p (linkMul ℓ c U) = c * p U)
    (hq : ∀ (c : G) (U : Link4D N → G), q (linkMul ℓ c U) = q U * c⁻¹)
    {f h : G → ℝ} (hf : Continuous f) (hh : Continuous h)
    {W : (Link4D N → G) → ℝ} (hW : Continuous W) (hWn : NoFeel ℓ W) :
    ∫ U : Link4D N → G, h (p U) * f (q U) * W U ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G, cv f h (q U * p U) * W U ∂(linkHaar4D G N) := by
  have hΨ : Continuous (fun U : Link4D N → G ↦ h (p U) * f (q U)) :=
    (hh.comp hpc).mul (hf.comp hqc)
  have h0 := integral_mul_noFeel ℓ hΨ hW hWn
  calc ∫ U : Link4D N → G, h (p U) * f (q U) * W U ∂(linkHaar4D G N)
      = ∫ U : Link4D N → G,
          (∫ c : G, h (p (linkMul ℓ c U)) * f (q (linkMul ℓ c U)) ∂(probHaar G)) * W U
            ∂(linkHaar4D G N) := h0
    _ = ∫ U : Link4D N → G, cv f h (q U * p U) * W U ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        show (∫ c : G, h (p (linkMul ℓ c U)) * f (q (linkMul ℓ c U)) ∂(probHaar G)) * W U =
          cv f h (q U * p U) * W U
        have e : ∀ c : G, h (p (linkMul ℓ c U)) * f (q (linkMul ℓ c U)) =
            h (c * p U) * f (q U * c⁻¹) := fun c ↦ by rw [hp c U, hq c U]
        rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_two_factor]

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.integral_avg_link
#print axioms Aperanton.OneStep4D.integral_hol_linkMul
#print axioms Aperanton.OneStep4D.integral_eq_zero_of_private
#print axioms Aperanton.OneStep4D.integral_two_factor_link
