/-
  Aperanton/OneStepReflection4D.lean -- REFLECTION POSITIVITY TURNS A COVARIANCE WITH THE SLICE
  INTO A POSITIVE REFLECTED VARIANCE.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md
  (staked before this module, commit 41482cbadb), item 1 of its route; part of prediction S5.

  Part 1.  `expect_lin4`: the expectation of a combination of four continuous functions.
  Part 2.  `rp_pos_of_cov_ne_zero`: for continuous `ψ, F` that do not read the negative half,
    with `ψ ∘ θ = ψ`: if `⟨ψ F⟩ - ⟨ψ⟩⟨F⟩ ≠ 0` then `0 < ⟨(F ∘ θ) F⟩ - ⟨F⟩²`.
  Part 3.  The plaquette of space of the slice `0`: `capObs_posHalf` (it does not read the
    negative half), `capObs_refl` (it is its own reflection).
  Part 4.  `one_step_reflected_variance_pos`: with Theorem T, the reflected variance of the
    field is positive at every small positive coupling.

  What is NOT in this module.  The cell field of a rung and its symbols (the next module).
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepLaw4D
import Aperanton.ClaySpecCellReflection4D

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
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecCellReflection4D

noncomputable section

section Reflection

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-! ## Part 1. Four terms -/

lemma expect_lin4 {s : G → ℝ} (hs : Continuous s) (β : ℝ) {f₁ f₂ f₃ f₄ : (Link4D N → G) → ℝ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) (h₄ : Continuous f₄)
    (a₁ a₂ a₃ a₄ : ℝ) :
    ymExpect4D G s β N (fun U ↦ a₁ * f₁ U + a₂ * f₂ U + a₃ * f₃ U + a₄ * f₄ U) =
      a₁ * ymExpect4D G s β N f₁ + a₂ * ymExpect4D G s β N f₂ + a₃ * ymExpect4D G s β N f₃ +
        a₄ * ymExpect4D G s β N f₄ := by
  have c₁ : Continuous (fun U : Link4D N → G ↦ a₁ * f₁ U) := continuous_const.mul h₁
  have c₂ : Continuous (fun U : Link4D N → G ↦ a₂ * f₂ U) := continuous_const.mul h₂
  have c₃ : Continuous (fun U : Link4D N → G ↦ a₃ * f₃ U) := continuous_const.mul h₃
  have c₄ : Continuous (fun U : Link4D N → G ↦ a₄ * f₄ U) := continuous_const.mul h₄
  have c12 : Continuous (fun U : Link4D N → G ↦ a₁ * f₁ U + a₂ * f₂ U) := c₁.add c₂
  have c123 : Continuous (fun U : Link4D N → G ↦ a₁ * f₁ U + a₂ * f₂ U + a₃ * f₃ U) :=
    c12.add c₃
  have e1 : ymExpect4D G s β N (fun U ↦ a₁ * f₁ U + a₂ * f₂ U + a₃ * f₃ U + a₄ * f₄ U) =
      ymExpect4D G s β N (fun U ↦ a₁ * f₁ U + a₂ * f₂ U + a₃ * f₃ U) +
        ymExpect4D G s β N (fun U ↦ a₄ * f₄ U) := ymExpect4D_add G hs β N c123 c₄
  have e2 : ymExpect4D G s β N (fun U ↦ a₁ * f₁ U + a₂ * f₂ U + a₃ * f₃ U) =
      ymExpect4D G s β N (fun U ↦ a₁ * f₁ U + a₂ * f₂ U) +
        ymExpect4D G s β N (fun U ↦ a₃ * f₃ U) := ymExpect4D_add G hs β N c12 c₃
  have e3 : ymExpect4D G s β N (fun U ↦ a₁ * f₁ U + a₂ * f₂ U) =
      ymExpect4D G s β N (fun U ↦ a₁ * f₁ U) + ymExpect4D G s β N (fun U ↦ a₂ * f₂ U) :=
    ymExpect4D_add G hs β N c₁ c₂
  rw [e1, e2, e3, ymExpect4D_const_mul G s β N a₁ f₁, ymExpect4D_const_mul G s β N a₂ f₂,
    ymExpect4D_const_mul G s β N a₃ f₃, ymExpect4D_const_mul G s β N a₄ f₄]

/-! ## Part 2. From a covariance with the slice to a reflected variance -/

/-- **A COVARIANCE WITH A FUNCTION OF THE SLICE THAT IS NOT ZERO GIVES A POSITIVE REFLECTED
VARIANCE.** -/
theorem rp_pos_of_cov_ne_zero {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {ψ F : (Link4D N → G) → ℝ} (hψ : Continuous ψ)
    (hF : Continuous F)
    (hψ_supp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      ψ U = ψ V)
    (hF_supp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      F U = F V)
    (hψ_refl : ∀ U : Link4D N → G, ψ (reflLinkConfig0 U) = ψ U)
    (hcov : ymExpect4D G s β N (fun U ↦ ψ U * F U) -
      ymExpect4D G s β N ψ * ymExpect4D G s β N F ≠ 0) :
    0 < ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) -
      ymExpect4D G s β N F ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ymExpect4D G s β N F := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ymExpect4D G s β N ψ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) :=
    ⟨_, rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = ymExpect4D G s β N (fun U ↦ ψ U * F U) - d * c := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ymExpect4D G s β N (fun U ↦ (ψ U - d) * (ψ U - d)) :=
    ⟨_, rfl⟩
  rw [← hd, ← hc, ← hκdef] at hcov
  rw [← hW, ← hc]
  have hone : Continuous (fun _ : Link4D N → G ↦ (1 : ℝ)) := continuous_const
  have E1 : ymExpect4D G s β N (fun _ : Link4D N → G ↦ (1 : ℝ)) = 1 :=
    ymExpect4D_const G hs β N 1
  have hFθ : Continuous (fun U : Link4D N → G ↦ F (reflLinkConfig0 U)) :=
    hF.comp (continuous_reflLinkConfig0 G)
  have cψF : Continuous (fun U : Link4D N → G ↦ ψ U * F U) := hψ.mul hF
  have cFθF : Continuous (fun U : Link4D N → G ↦ F (reflLinkConfig0 U) * F U) := hFθ.mul hF
  have cψ' : Continuous (fun U : Link4D N → G ↦ ψ U - d) := hψ.sub continuous_const
  have cF' : Continuous (fun U : Link4D N → G ↦ F U - c) := hF.sub continuous_const
  have cFθ' : Continuous (fun U : Link4D N → G ↦ F (reflLinkConfig0 U) - c) :=
    hFθ.sub continuous_const
  have cA : Continuous (fun U : Link4D N → G ↦ (ψ U - d) * (ψ U - d)) := cψ'.mul cψ'
  have cB : Continuous (fun U : Link4D N → G ↦ (ψ U - d) * (F U - c)) := cψ'.mul cF'
  have cC : Continuous (fun U : Link4D N → G ↦ (F (reflLinkConfig0 U) - c) * (ψ U - d)) :=
    cFθ'.mul cψ'
  have cD : Continuous (fun U : Link4D N → G ↦ (F (reflLinkConfig0 U) - c) * (F U - c)) :=
    cFθ'.mul cF'
  have ea : ymExpect4D G s β N (fun U ↦ (ψ U - d) * (F U - c)) = κ := by
    have h : (fun U : Link4D N → G ↦ (ψ U - d) * (F U - c)) =
        fun U ↦ 1 * (ψ U * F U) + (-c) * ψ U + (-d) * F U + d * c * 1 := by
      funext U
      ring
    rw [h, expect_lin4 hs β cψF hψ hF hone, E1, ← hd, ← hc, hκdef]
    ring
  have eb : ymExpect4D G s β N (fun U ↦ (F (reflLinkConfig0 U) - c) * (ψ U - d)) = κ := by
    have h : (fun U : Link4D N → G ↦ (F (reflLinkConfig0 U) - c) * (ψ U - d)) =
        fun U ↦ (ψ (reflLinkConfig0 U) - d) * (F (reflLinkConfig0 U) - c) := by
      funext U
      rw [hψ_refl]
      ring
    rw [h, ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N (fun V ↦ (ψ V - d) * (F V - c)), ea]
  have eFθ : ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U)) = c := by
    rw [ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N F, hc]
  have ec : ymExpect4D G s β N (fun U ↦ (F (reflLinkConfig0 U) - c) * (F U - c)) =
      W - c ^ 2 := by
    have h : (fun U : Link4D N → G ↦ (F (reflLinkConfig0 U) - c) * (F U - c)) =
        fun U ↦ 1 * (F (reflLinkConfig0 U) * F U) + (-c) * F (reflLinkConfig0 U) +
          (-c) * F U + c * c * 1 := by
      funext U
      ring
    rw [h, expect_lin4 hs β cFθF hFθ hF hone, E1, eFθ, ← hc, ← hW]
    ring
  have hq : ∀ t : ℝ, 0 ≤ A + t * (κ + κ) + t ^ 2 * (W - c ^ 2) := by
    intro t
    have hH : Continuous (fun U : Link4D N → G ↦ (ψ U - d) + t * (F U - c)) :=
      cψ'.add (continuous_const.mul cF')
    have hsupp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
        (ψ U - d) + t * (F U - c) = (ψ V - d) + t * (F V - c) := fun U V h ↦ by
      rw [hψ_supp U V h, hF_supp U V h]
    have hrp : 0 ≤ ymExpect4D G s β N (fun U ↦
        ((ψ (reflLinkConfig0 U) - d) + t * (F (reflLinkConfig0 U) - c)) *
          ((ψ U - d) + t * (F U - c))) :=
      ymExpect4D_site_reflection_positive G hN0 hn hs hs_conj hs_inv β hH hsupp
    have h : (fun U : Link4D N → G ↦
        ((ψ (reflLinkConfig0 U) - d) + t * (F (reflLinkConfig0 U) - c)) *
          ((ψ U - d) + t * (F U - c))) =
        fun U ↦ 1 * ((ψ U - d) * (ψ U - d)) + t * ((ψ U - d) * (F U - c)) +
          t * ((F (reflLinkConfig0 U) - c) * (ψ U - d)) +
          t ^ 2 * ((F (reflLinkConfig0 U) - c) * (F U - c)) := by
      funext U
      rw [hψ_refl]
      ring
    rw [h, expect_lin4 hs β cA cB cC cD, ea, eb, ec, ← hA] at hrp
    linarith
  have hVnn : 0 ≤ W - c ^ 2 := by
    have hrp : 0 ≤ ymExpect4D G s β N (fun U ↦ (F (reflLinkConfig0 U) - c) * (F U - c)) :=
      ymExpect4D_site_reflection_positive G hN0 hn hs hs_conj hs_inv β cF'
        (fun U V h ↦ by rw [hF_supp U V h])
    rw [ec] at hrp
    exact hrp
  by_contra hV
  have hV0 : W - c ^ 2 = 0 := le_antisymm (not_lt.mp hV) hVnn
  have h2κ : (2 : ℝ) * κ ≠ 0 := mul_ne_zero two_ne_zero hcov
  have hfin := hq (-(A + 1) * (2 * κ)⁻¹)
  have e2 : -(A + 1) * (2 * κ)⁻¹ * (κ + κ) = -(A + 1) := by
    rw [show κ + κ = 2 * κ by ring, mul_assoc, inv_mul_cancel₀ h2κ, mul_one]
  rw [hV0, mul_zero, add_zero, e2] at hfin
  linarith

/-! ## Part 3. The plaquette of space of the slice `0` -/

/-- The plaquette of space of the slice `0` does not read the negative half. -/
lemma capObs_posHalf (s : G → ℝ) {n : ℕ} {x : Site4D N} (hx : (x 0).val = 0) {i j : Fin 4}
    (hi : (0 : Fin 4) < i) (hij : i < j) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    capObs s x hij U = capObs s x hij V := by
  unfold capObs
  refine dependsOn_hol (R := fun e : Link4D N ↦ ¬ isNegHalfLink n e) (fun ℓ hℓ ↦ ?_) s U V hUV
  obtain ⟨h1, h2⟩ := cap_link hi hij hℓ
  unfold isNegHalfLink
  simp only [h2, ↓reduceIte]
  rw [h1, hx]
  omega

/-- The plaquette of space of the slice `0` is its own reflection. -/
lemma capObs_refl {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) {x : Site4D N} (hx : (x 0).val = 0) {i j : Fin 4}
    (hi : (0 : Fin 4) < i) (hij : i < j) (U : Link4D N → G) :
    capObs s x hij (reflLinkConfig0 U) = capObs s x hij U := by
  have hx0 : x 0 = 0 := (ZMod.val_eq_zero (x 0)).mp hx
  have hi0 : i ≠ 0 := hi.ne'
  have hsite : reflSite0 x = x := by
    unfold reflSite0
    rw [hx0, neg_zero, ← hx0]
    exact Function.update_eq_self 0 x
  have hperm : reflPlaq0 ((x, ⟨(i, j), hij⟩) : Plaquette4D N) = (x, ⟨(i, j), hij⟩) := by
    rw [reflPlaq0_apply]
    simp only [hi0, ↓reduceIte]
    rw [hsite]
  unfold capObs
  have h := s_plaquetteHolonomy4D_reflPlaq0 s hs_conj hs_inv U (x, ⟨(i, j), hij⟩)
  rw [hperm] at h
  exact h

/-! ## Part 4. The reflected variance of the field -/

/-- **THE REFLECTED VARIANCE OF THE FIELD IS POSITIVE AT EVERY SMALL POSITIVE COUPLING.**  The
field `κ₀ + ∑ κ(Q) s(U_Q)` reads the window and its coefficient at one plaquette of space of the
slice `2` is not zero. -/
theorem one_step_reflected_variance_pos (hN : ∀ μ : Fin 4, 3 ≤ N μ) (hev : ∀ μ : Fin 4, 2 ∣ N μ)
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 8 ≤ n) {s : G → ℝ} (hs : IsCentralSym s)
    (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (h1 : s 1 ≠ 0)
    (x : Site4D N) (hx : (x 0).val = 0) {i j : Fin 4} (hi : (0 : Fin 4) < i) (hij : i < j)
    (κ₀ : ℝ) {κ : Plaquette4D N → ℝ} (hκ : ∀ Q, κ Q ≠ 0 → Win n Q)
    (hκ2 : κ (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩) ≠ 0)
    (hF_supp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      Fobs s κ₀ κ U = Fobs s κ₀ κ V) :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ β : ℝ, 0 < β → β ≤ b₁ →
      0 < ymExpect4D G s β N (fun U ↦ Fobs s κ₀ κ (reflLinkConfig0 U) * Fobs s κ₀ κ U) -
        ymExpect4D G s β N (Fobs s κ₀ κ) ^ 2 := by
  obtain ⟨b₁, hb₁, hcov⟩ :=
    one_step_covariance_ne_zero hN hev hN0 hn hs hs0 h1 x hx hi hij κ₀ hκ hκ2
  refine ⟨b₁, hb₁, fun β hβ hβle ↦ ?_⟩
  exact rp_pos_of_cov_ne_zero hN0 (by omega) hs.cont hs.conj hs.inv β
    (continuous_capObs hs.cont x hij) (continuous_Fobs hs.cont κ₀ κ)
    (capObs_posHalf s hx hi hij) hF_supp (capObs_refl hs.conj hs.inv hx hi hij)
    (hcov β hβ hβle)

end Reflection

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.rp_pos_of_cov_ne_zero
#print axioms Aperanton.OneStep4D.capObs_refl
#print axioms Aperanton.OneStep4D.one_step_reflected_variance_pos
