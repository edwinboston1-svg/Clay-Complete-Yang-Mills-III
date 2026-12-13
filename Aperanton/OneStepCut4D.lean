/-
  Aperanton/OneStepCut4D.lean -- THE CUT: UNDER THE PRODUCT HAAR MEASURE A FUNCTION OF THE LINKS
  INSIDE A BLOCK OF TIME SLICES AND A FUNCTION OF THE LINKS OUTSIDE ARE INDEPENDENT; A WEIGHT WHOSE
  PLAQUETTES ACROSS THE BOUNDARY OF THE BLOCK ARE SWITCHED OFF LEAVES NO CORRELATION.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md
  (staked before this module, commit 41482cbadb), item 3 of its route; part of prediction S4.

  Part 1.  `DependsOn R A`: `A` depends only on the links that satisfy `R`; its calculus;
    `dependsOn_hol`: a function of the holonomy of a plaquette all of whose links satisfy `R`.
  Part 2.  `integral_mul_of_dependsOn`: `∫ A B = ∫ A ∫ B` when `A` depends only on the links in
    `R` and `B` only on the others (`MeasureTheory.measurePreserving_piEquivPiSubtypeProd`).
  Part 3.  The block of a set `S` of times.  `Rin S`: the links inside (a link of space at a time
    of `S`; a time link between two times of `S`).  `PlaqIn S`, `PlaqOut S`; `rin_of_plaqIn`,
    `not_rin_of_plaqOut`.
  Part 4.  `cut_covariance_zero`: for a family `g Q` of functions of the holonomies that is the
    constant `1` at every plaquette neither inside nor outside, `A` inside and `B` outside:
       `(∫ W)(∫ A B W) = (∫ A W)(∫ B W)`, `W = ∏_Q g_Q(U_Q)`.

  What is NOT in this module.  No coupling, no expansion, no bound.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepSlab4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.OneStep4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes
open Aperanton.PlaquetteFourthCumulant4D Aperanton.PlaquetteSliceCumulant4D

noncomputable section

/-! ## Part 1. Functions of a set of links -/

section DependsOn

variable {G : Type*} [Group G] {N : Fin 4 → ℕ}

/-- `A` depends only on the links that satisfy `R`. -/
def DependsOn (R : Link4D N → Prop) (A : (Link4D N → G) → ℝ) : Prop :=
  ∀ U V : Link4D N → G, (∀ e, R e → U e = V e) → A U = A V

lemma dependsOn_const (R : Link4D N → Prop) (r : ℝ) :
    DependsOn R (fun _ : Link4D N → G ↦ r) := fun _ _ _ ↦ rfl

lemma DependsOn.mul {R : Link4D N → Prop} {A B : (Link4D N → G) → ℝ} (hA : DependsOn R A)
    (hB : DependsOn R B) : DependsOn R (fun U ↦ A U * B U) := fun U V h ↦ by
  show A U * B U = A V * B V
  rw [hA U V h, hB U V h]

lemma DependsOn.add {R : Link4D N → Prop} {A B : (Link4D N → G) → ℝ} (hA : DependsOn R A)
    (hB : DependsOn R B) : DependsOn R (fun U ↦ A U + B U) := fun U V h ↦ by
  show A U + B U = A V + B V
  rw [hA U V h, hB U V h]

lemma DependsOn.const_mul {R : Link4D N → Prop} {A : (Link4D N → G) → ℝ} (hA : DependsOn R A)
    (r : ℝ) : DependsOn R (fun U ↦ r * A U) := fun U V h ↦ by
  show r * A U = r * A V
  rw [hA U V h]

lemma dependsOn_prod {ι : Type*} {R : Link4D N → Prop} (S : Finset ι)
    (W : ι → (Link4D N → G) → ℝ) (h : ∀ i ∈ S, DependsOn R (W i)) :
    DependsOn R (fun U ↦ ∏ i ∈ S, W i U) := fun U V hUV ↦
  Finset.prod_congr rfl fun i hi ↦ h i hi U V hUV

lemma dependsOn_sum {ι : Type*} {R : Link4D N → Prop} (S : Finset ι)
    (W : ι → (Link4D N → G) → ℝ) (h : ∀ i ∈ S, DependsOn R (W i)) :
    DependsOn R (fun U ↦ ∑ i ∈ S, W i U) := fun U V hUV ↦
  Finset.sum_congr rfl fun i hi ↦ h i hi U V hUV

/-- A function of the holonomy of a plaquette depends only on its four links. -/
lemma dependsOn_hol {R : Link4D N → Prop} {Q : Plaquette4D N} (hQ : ∀ ℓ, LinkIn ℓ Q → R ℓ)
    (f : G → ℝ) : DependsOn R (fun U : Link4D N → G ↦ f (plaquetteHolonomy4D U Q)) :=
  fun U V h ↦ by
    have e : plaquetteHolonomy4D U Q = plaquetteHolonomy4D V Q := by
      show U (Q.1, Q.2.1.1) * U (shiftSite4D Q.1 Q.2.1.1, Q.2.1.2) *
          (U (shiftSite4D Q.1 Q.2.1.2, Q.2.1.1))⁻¹ * (U (Q.1, Q.2.1.2))⁻¹ =
        V (Q.1, Q.2.1.1) * V (shiftSite4D Q.1 Q.2.1.1, Q.2.1.2) *
          (V (shiftSite4D Q.1 Q.2.1.2, Q.2.1.1))⁻¹ * (V (Q.1, Q.2.1.2))⁻¹
      rw [h _ (hQ _ (linkIn_first Q)), h _ (hQ _ (linkIn_second Q)),
        h _ (hQ _ (linkIn_third Q)), h _ (hQ _ (linkIn_fourth Q))]
    show f (plaquetteHolonomy4D U Q) = f (plaquetteHolonomy4D V Q)
    rw [e]

end DependsOn

/-! ## Part 2. Independence -/

section Indep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **INDEPENDENCE ACROSS A SPLIT OF THE LINKS.**  If `A` depends only on the links in `R` and `B`
only on the others, `∫ A B = ∫ A ∫ B` under the product Haar measure. -/
theorem integral_mul_of_dependsOn (R : Link4D N → Prop)
    {A B : (Link4D N → G) → ℝ} (hA : DependsOn R A) (hB : DependsOn (fun e ↦ ¬ R e) B) :
    ∫ U : Link4D N → G, A U * B U ∂(linkHaar4D G N) =
      (∫ U : Link4D N → G, A U ∂(linkHaar4D G N)) *
        ∫ U : Link4D N → G, B U ∂(linkHaar4D G N) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : (Link4D N → G) ≃ᵐ
      ({i : Link4D N // R i} → G) × ({i : Link4D N // ¬ R i} → G),
      e = MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D N ↦ G) R := ⟨_, rfl⟩
  obtain ⟨μ₁, hμ₁⟩ : ∃ μ₁ : Measure ({i : Link4D N // R i} → G),
      μ₁ = Measure.pi fun _ ↦ probHaar G := ⟨_, rfl⟩
  obtain ⟨μ₂, hμ₂⟩ : ∃ μ₂ : Measure ({i : Link4D N // ¬ R i} → G),
      μ₂ = Measure.pi fun _ ↦ probHaar G := ⟨_, rfl⟩
  have : IsProbabilityMeasure μ₁ := by rw [hμ₁]; infer_instance
  have : IsProbabilityMeasure μ₂ := by rw [hμ₂]; infer_instance
  have hmp : MeasurePreserving e (linkHaar4D G N) (μ₁.prod μ₂) := by
    rw [he, hμ₁, hμ₂]
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D N ↦ probHaar G) R
  have key : ∀ F : (Link4D N → G) → ℝ,
      ∫ U : Link4D N → G, F U ∂(linkHaar4D G N) = ∫ p, F (e.symm p) ∂(μ₁.prod μ₂) :=
    fun F ↦ (hmp.symm.integral_comp' (f := e.symm) F).symm
  have hsym : ∀ (p : ({i : Link4D N // R i} → G) × ({i : Link4D N // ¬ R i} → G))
      (i : Link4D N), e.symm p i = if h : R i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩ := by
    intro p i
    rw [he]
    rfl
  have hAe : ∀ (u : {i : Link4D N // R i} → G) (v v' : {i : Link4D N // ¬ R i} → G),
      A (e.symm (u, v)) = A (e.symm (u, v')) := fun u v v' ↦
    hA _ _ fun i hi ↦ by
      rw [hsym, hsym]
      simp only [hi, ↓reduceDIte]
  have hBe : ∀ (u u' : {i : Link4D N // R i} → G) (v : {i : Link4D N // ¬ R i} → G),
      B (e.symm (u, v)) = B (e.symm (u', v)) := fun u u' v ↦
    hB _ _ fun i hi ↦ by
      rw [hsym, hsym]
      simp only [hi, ↓reduceDIte]
  have hA1 : ∫ p, A (e.symm p) ∂(μ₁.prod μ₂) = ∫ u, A (e.symm (u, fun _ ↦ 1)) ∂μ₁ := by
    have h := integral_prod_mul (μ := μ₁) (ν := μ₂) (fun u ↦ A (e.symm (u, fun _ ↦ 1)))
      (fun _ ↦ (1 : ℝ))
    rw [integral_const, probReal_univ, one_smul, mul_one] at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    show A (e.symm p) = A (e.symm (p.1, fun _ ↦ 1)) * 1
    rw [mul_one]
    exact hAe p.1 p.2 _
  have hB1 : ∫ p, B (e.symm p) ∂(μ₁.prod μ₂) = ∫ v, B (e.symm (fun _ ↦ 1, v)) ∂μ₂ := by
    have h := integral_prod_mul (μ := μ₁) (ν := μ₂) (fun _ ↦ (1 : ℝ))
      (fun v ↦ B (e.symm (fun _ ↦ 1, v)))
    rw [integral_const, probReal_univ, one_smul, one_mul] at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    show B (e.symm p) = 1 * B (e.symm (fun _ ↦ 1, p.2))
    rw [one_mul]
    exact hBe p.1 _ p.2
  have hAB : ∫ p, A (e.symm p) * B (e.symm p) ∂(μ₁.prod μ₂) =
      (∫ u, A (e.symm (u, fun _ ↦ 1)) ∂μ₁) * ∫ v, B (e.symm (fun _ ↦ 1, v)) ∂μ₂ := by
    have h := integral_prod_mul (μ := μ₁) (ν := μ₂) (fun u ↦ A (e.symm (u, fun _ ↦ 1)))
      (fun v ↦ B (e.symm (fun _ ↦ 1, v)))
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    show A (e.symm p) * B (e.symm p) =
      A (e.symm (p.1, fun _ ↦ 1)) * B (e.symm (fun _ ↦ 1, p.2))
    rw [hAe p.1 p.2 (fun _ ↦ 1), hBe p.1 (fun _ ↦ 1) p.2]
  rw [key (fun U ↦ A U * B U), key A, key B, hAB, hA1, hB1]

end Indep

/-! ## Part 3. The block of a set of times -/

section Block

variable {N : Fin 4 → ℕ}

/-- The links inside the block of the times in `S`: a link of space at a time of `S`, a time link
between two times of `S`. -/
def Rin (S : ZMod (N 0) → Prop) (e : Link4D N) : Prop :=
  if e.2 = 0 then S (e.1 0) ∧ S (e.1 0 + 1) else S (e.1 0)

instance instDecidablePredRin (S : ZMod (N 0) → Prop) [DecidablePred S] :
    DecidablePred (Rin S) := fun e ↦ by
  unfold Rin
  infer_instance

/-- The plaquette lies inside the block. -/
def PlaqIn (S : ZMod (N 0) → Prop) (Q : Plaquette4D N) : Prop :=
  if Q.2.1.1 = 0 then S (Q.1 0) ∧ S (Q.1 0 + 1) else S (Q.1 0)

/-- The plaquette lies outside the block. -/
def PlaqOut (S : ZMod (N 0) → Prop) (Q : Plaquette4D N) : Prop :=
  if Q.2.1.1 = 0 then ¬ S (Q.1 0) ∧ ¬ S (Q.1 0 + 1) else ¬ S (Q.1 0)

instance instDecidablePredPlaqIn (S : ZMod (N 0) → Prop) [DecidablePred S] :
    DecidablePred (PlaqIn S) := fun Q ↦ by
  unfold PlaqIn
  infer_instance

lemma rin_timeLink (S : ZMod (N 0) → Prop) (z : Site4D N) :
    Rin S (z, (0 : Fin 4)) ↔ S (z 0) ∧ S (z 0 + 1) := by
  unfold Rin
  simp only [↓reduceIte]

lemma rin_spaceLink (S : ZMod (N 0) → Prop) (z : Site4D N) {ρ : Fin 4} (hρ : ρ ≠ 0) :
    Rin S (z, ρ) ↔ S (z 0) := by
  unfold Rin
  simp only [hρ, ↓reduceIte]

/-- The time coordinate that decides where each of the four links of a plaquette lies. -/
lemma rin_of_linkIn (S : ZMod (N 0) → Prop) {Q : Plaquette4D N} {ℓ : Link4D N}
    (hℓ : LinkIn ℓ Q) :
    (Q.2.1.1 = 0 → (Rin S ℓ ↔ S (Q.1 0) ∧ S (Q.1 0 + 1)) ∨ (Rin S ℓ ↔ S (Q.1 0)) ∨
        (Rin S ℓ ↔ S (Q.1 0 + 1))) ∧
      (Q.2.1.1 ≠ 0 → (Rin S ℓ ↔ S (Q.1 0))) := by
  obtain ⟨y, ⟨⟨μ, ν⟩, hμν⟩⟩ := Q
  have hμν' : μ < ν := hμν
  have hν0 : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hμν')
  unfold LinkIn at hℓ
  dsimp only at hℓ ⊢
  constructor
  · intro hμ
    subst hμ
    rcases hℓ with rfl | rfl | rfl | rfl
    · left
      exact rin_timeLink S y
    · right
      right
      rw [rin_spaceLink S _ hν0, shift_apply_same]
    · left
      rw [rin_timeLink, shift_apply_ne y (Ne.symm hν0)]
    · right
      left
      exact rin_spaceLink S y hν0
  · intro hμ
    rcases hℓ with rfl | rfl | rfl | rfl
    · exact rin_spaceLink S y hμ
    · rw [rin_spaceLink S _ hν0, shift_apply_ne y (Ne.symm hμ)]
    · rw [rin_spaceLink S _ hμ, shift_apply_ne y (Ne.symm hν0)]
    · exact rin_spaceLink S y hν0

/-- Every link of a plaquette inside the block is inside. -/
lemma rin_of_plaqIn {S : ZMod (N 0) → Prop} {Q : Plaquette4D N} (h : PlaqIn S Q)
    {ℓ : Link4D N} (hℓ : LinkIn ℓ Q) : Rin S ℓ := by
  have key := rin_of_linkIn S hℓ
  unfold PlaqIn at h
  by_cases hQ : Q.2.1.1 = 0
  · simp only [hQ, ↓reduceIte] at h
    rcases key.1 hQ with k | k | k
    · exact k.mpr h
    · exact k.mpr h.1
    · exact k.mpr h.2
  · simp only [hQ, ↓reduceIte] at h
    exact (key.2 hQ).mpr h

/-- Every link of a plaquette outside the block is outside. -/
lemma not_rin_of_plaqOut {S : ZMod (N 0) → Prop} {Q : Plaquette4D N} (h : PlaqOut S Q)
    {ℓ : Link4D N} (hℓ : LinkIn ℓ Q) : ¬ Rin S ℓ := by
  have key := rin_of_linkIn S hℓ
  unfold PlaqOut at h
  by_cases hQ : Q.2.1.1 = 0
  · simp only [hQ, ↓reduceIte] at h
    rcases key.1 hQ with k | k | k
    · exact fun hr ↦ h.1 (k.mp hr).1
    · exact fun hr ↦ h.1 (k.mp hr)
    · exact fun hr ↦ h.2 (k.mp hr)
  · simp only [hQ, ↓reduceIte] at h
    exact fun hr ↦ h ((key.2 hQ).mp hr)

end Block

/-! ## Part 4. The cut -/

section Cut

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **THE CUT REMOVES THE CORRELATION.**  Let the weight be `W = ∏_Q g_Q(U_Q)` with `g_Q` the
constant `1` at every plaquette that is neither inside nor outside the block of the times in `S`.
If `A` depends only on the links inside and `B` only on the links outside, then
`(∫ W)(∫ A B W) = (∫ A W)(∫ B W)`. -/
theorem cut_covariance_zero (S : ZMod (N 0) → Prop)
    (g : Plaquette4D N → G → ℝ)
    (hg : ∀ Q : Plaquette4D N, ¬ PlaqIn S Q → ¬ PlaqOut S Q → g Q = fun _ ↦ 1)
    {A B : (Link4D N → G) → ℝ} (hA : DependsOn (Rin S) A)
    (hB : DependsOn (fun e ↦ ¬ Rin S e) B) :
    (∫ U : Link4D N → G, ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q) ∂(linkHaar4D G N)) *
        (∫ U : Link4D N → G,
          A U * B U * ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q) ∂(linkHaar4D G N)) =
      (∫ U : Link4D N → G,
          A U * ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q) ∂(linkHaar4D G N)) *
        (∫ U : Link4D N → G,
          B U * ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q) ∂(linkHaar4D G N)) := by
  classical
  obtain ⟨Wi, hWi⟩ : ∃ Wi : (Link4D N → G) → ℝ, Wi = fun U ↦
      ∏ Q ∈ Finset.univ.filter (fun Q : Plaquette4D N ↦ PlaqIn S Q),
        g Q (plaquetteHolonomy4D U Q) := ⟨_, rfl⟩
  obtain ⟨Wo, hWo⟩ : ∃ Wo : (Link4D N → G) → ℝ, Wo = fun U ↦
      ∏ Q ∈ Finset.univ.filter (fun Q : Plaquette4D N ↦ ¬ PlaqIn S Q),
        g Q (plaquetteHolonomy4D U Q) := ⟨_, rfl⟩
  have hW : ∀ U : Link4D N → G,
      ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q) = Wi U * Wo U := fun U ↦ by
    rw [hWi, hWo]
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun Q : Plaquette4D N ↦ PlaqIn S Q) (fun Q ↦ g Q (plaquetteHolonomy4D U Q))).symm
  have hWid : DependsOn (Rin S) Wi := by
    rw [hWi]
    exact dependsOn_prod _ (fun Q U ↦ g Q (plaquetteHolonomy4D U Q)) fun Q hQ ↦
      dependsOn_hol (fun ℓ hℓ ↦ rin_of_plaqIn (Finset.mem_filter.mp hQ).2 hℓ) (g Q)
  have hWod : DependsOn (fun e ↦ ¬ Rin S e) Wo := by
    rw [hWo]
    refine dependsOn_prod _ (fun Q U ↦ g Q (plaquetteHolonomy4D U Q)) fun Q hQ ↦ ?_
    have hnot : ¬ PlaqIn S Q := (Finset.mem_filter.mp hQ).2
    by_cases hout : PlaqOut S Q
    · exact dependsOn_hol (fun ℓ hℓ ↦ not_rin_of_plaqOut hout hℓ) (g Q)
    · rw [hg Q hnot hout]
      exact dependsOn_const _ 1
  have e1 := integral_mul_of_dependsOn (Rin S) hWid hWod
  have e2 := integral_mul_of_dependsOn (Rin S) (hA.mul hWid) (hB.mul hWod)
  have e3 := integral_mul_of_dependsOn (Rin S) (hA.mul hWid) hWod
  have e4 := integral_mul_of_dependsOn (Rin S) hWid (hB.mul hWod)
  have c1 : ∫ U : Link4D N → G, ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q)
      ∂(linkHaar4D G N) = ∫ U : Link4D N → G, Wi U * Wo U ∂(linkHaar4D G N) :=
    integral_congr_ae (Filter.Eventually.of_forall hW)
  have c2 : ∫ U : Link4D N → G,
      A U * B U * ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q) ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G, (A U * Wi U) * (B U * Wo U) ∂(linkHaar4D G N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
      show A U * B U * ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q) =
        (A U * Wi U) * (B U * Wo U)
      rw [hW U]
      ring)
  have c3 : ∫ U : Link4D N → G,
      A U * ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q) ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G, (A U * Wi U) * Wo U ∂(linkHaar4D G N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
      show A U * ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q) = (A U * Wi U) * Wo U
      rw [hW U]
      ring)
  have c4 : ∫ U : Link4D N → G,
      B U * ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q) ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G, Wi U * (B U * Wo U) ∂(linkHaar4D G N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
      show B U * ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q) = Wi U * (B U * Wo U)
      rw [hW U]
      ring)
  rw [c1, c2, c3, c4, e1, e2, e3, e4]
  ring

end Cut

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.integral_mul_of_dependsOn
#print axioms Aperanton.OneStep4D.rin_of_plaqIn
#print axioms Aperanton.OneStep4D.cut_covariance_zero
