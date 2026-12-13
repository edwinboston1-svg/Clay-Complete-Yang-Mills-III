/-
  Aperanton/ActionVarianceFloor4D.lean -- THE VARIANCE OF THE ACTION HAS A FLOOR THAT DOES NOT DEPEND
  ON THE BOX, AT EVERY COUPLING AND FOR EVERY COMPACT GROUP.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 47 (staked before this module, commit 8c2cd122fc).  Seat iii-6f, 2026-11-18.  Step 5 of
  the route of section 46 for the third input (V) of the lattice wall.

  `S = plaqSum s` is the sum of the plaquette values, `E` the Wilson expectation `ymExpect4D`,
  `actionVariance s β N = E[S²] - E[S]²` (the derivative of the mean action in the coupling, the
  kernel's `hasDerivAt_ymExpect4D_plaqSum`).  `haarVar s` is the variance of `s` under the Haar
  probability measure of the group, `|s| ≤ B`.

    AV1 `wilsonBoltzmann4D_resetPair_le`: setting the first and the fourth link of a plaquette to
        `1` moves the Boltzmann weight by a factor between `exp (-24 B |β|)` and `exp (24 B |β|)`.
    AV2 `plaqSum_resetPair_sub_linkMul`: the change of the action under that reset does not feel
        the translations of a link that shares no plaquette with the two links.
    AV3 `sq_dev_plaqSum_ge_of_separated`: for a finite family of plaquettes such that no plaquette
        contains the first link of one together with the first or the fourth link of another, and
        every real `m`:  `#family · exp (-48 B |β|) · haarVar s ≤ E[(S - m)²]`.
    AV4 `actionVariance_ge_of_separated`: the same floor for `actionVariance`.
    AV5 `evenPlaq_separated`: the plaquettes of the plane `(0, 1)` at the sites with every
        coordinate `2 k_μ`, `k_μ < N_μ / 2`, are such a family.
    AV6 `actionVariance_ge`: `(∏ ⌊N_μ / 2⌋) · exp (-48 B |β|) · haarVar s ≤ actionVariance s β N`.
    AV7 `actionVariance_ge_volume`: `(∏ N_μ) / 81 · exp (-48 B |β|) · haarVar s ≤ actionVariance`.

  How.  The free unit is the PAIR of the first and the fourth link of one plaquette `p`: a
  translation of the first multiplies the holonomy of `p` on the left, a translation of the fourth
  on the right, and no other plaquette contains both.  With `resetW = w ∘ resetPair p` (it does not
  feel the two translations) and `tDev = s(U_p) - ∫ s`, the kernel's one-link independence
  (`PlaquetteSliceCumulant4D.integral_plaquette_mul_of_link`) gives
  `∫ tDev · (S - m) · resetW = haarVar · ∫ resetW` and `∫ tDev² · resetW = haarVar · ∫ resetW`, and
  for two plaquettes of a separated family `∫ tDev_p resetW_p · tDev_q ratioW_q = 0`.  The features
  `tDev · ratioW · √w / ∫ resetW` are then orthogonal in `L²` of the product Haar measure, and the
  kernel's Bessel inequality (`WeightedGramBlocks.bessel`) is the floor.

  WHAT THIS IS NOT.  A sharp bound: the floor is `exp (-48 B |β|)` where the variance of the
  action per site of a Gaussian field falls like `β⁻²`.  A statement about the cube field: that the
  derivative of its mean is `actionVariance / (6 ∏ N_μ)` is not here.  Steps 2, 3 and 4 of the
  route of section 46 are not here, and (V) is not proved.  The four-dimensional continuum gap is
  not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.WeightedGramBlocks
import Aperanton.PlaquetteSliceCumulant4D
import Aperanton.SwapDefectAnalytic4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false

namespace Aperanton.ActionVarianceFloor4D

open Filter Set Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PlaquetteFourthCumulant4D
open Aperanton.PlaquetteSliceCumulant4D (LinkIn linkIn_first linkIn_second linkIn_third
  linkIn_fourth linkIn_cases planeOf_eq first_or_fourth_not_linkIn
  plaquetteHolonomy4D_linkMul_first plaquetteHolonomy4D_linkMul_fourth
  integral_plaquette_mul_of_link unshiftSite4D_injective)

noncomputable section

/-! ## Part 1. The pair of links of a plaquette, and the reset -/

section Reset

variable {G : Type*} [Group G] {N : Fin 4 → ℕ}

/-- The first link of a plaquette. -/
abbrev firstLink (p : Plaquette4D N) : Link4D N := (p.1, p.2.1.1)

/-- The fourth link of a plaquette. -/
abbrev fourthLink (p : Plaquette4D N) : Link4D N := (p.1, p.2.1.2)

lemma firstLink_ne_fourthLink (p : Plaquette4D N) : firstLink p ≠ fourthLink p := fun h ↦
  (ne_of_lt p.2.2) (Prod.ext_iff.mp h).2

open Classical in
/-- **THE RESET**: the configuration with the first and the fourth link of `p` set to `1`. -/
def resetPair (p : Plaquette4D N) (U : Link4D N → G) : Link4D N → G :=
  fun ℓ ↦ if ℓ = firstLink p ∨ ℓ = fourthLink p then 1 else U ℓ

lemma resetPair_apply_first (p : Plaquette4D N) (U : Link4D N → G) :
    resetPair p U (firstLink p) = 1 := by
  unfold resetPair
  split_ifs with h
  · rfl
  · exact absurd (Or.inl rfl) h

lemma resetPair_apply_fourth (p : Plaquette4D N) (U : Link4D N → G) :
    resetPair p U (fourthLink p) = 1 := by
  unfold resetPair
  split_ifs with h
  · rfl
  · exact absurd (Or.inr rfl) h

lemma resetPair_apply_of_ne (p : Plaquette4D N) {ℓ : Link4D N} (h1 : ℓ ≠ firstLink p)
    (h4 : ℓ ≠ fourthLink p) (U : Link4D N → G) : resetPair p U ℓ = U ℓ := by
  unfold resetPair
  split_ifs with h
  · exact absurd h (not_or.mpr ⟨h1, h4⟩)
  · rfl

lemma linkMul_of_ne (ℓ₀ : Link4D N) (c : G) (U : Link4D N → G) {ℓ : Link4D N} (h : ℓ ≠ ℓ₀) :
    linkMul ℓ₀ c U ℓ = U ℓ := by
  unfold linkMul
  split_ifs with h'
  · exact absurd h' h
  · rfl

lemma linkMul_self (ℓ₀ : Link4D N) (c : G) (U : Link4D N → G) :
    linkMul ℓ₀ c U ℓ₀ = c * U ℓ₀ := by
  unfold linkMul
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- The reset does not feel a translation of one of its two links. -/
lemma resetPair_linkMul_of_mem (p : Plaquette4D N) {ℓ₀ : Link4D N}
    (h : ℓ₀ = firstLink p ∨ ℓ₀ = fourthLink p) (c : G) (U : Link4D N → G) :
    resetPair p (linkMul ℓ₀ c U) = resetPair p U := by
  funext ℓ
  by_cases hℓ : ℓ = firstLink p ∨ ℓ = fourthLink p
  · rcases hℓ with rfl | rfl
    · rw [resetPair_apply_first, resetPair_apply_first]
    · rw [resetPair_apply_fourth, resetPair_apply_fourth]
  · have hne : ℓ ≠ ℓ₀ := fun e ↦ hℓ (by rw [e]; exact h)
    rw [resetPair_apply_of_ne p (not_or.mp hℓ).1 (not_or.mp hℓ).2,
      resetPair_apply_of_ne p (not_or.mp hℓ).1 (not_or.mp hℓ).2, linkMul_of_ne ℓ₀ c U hne]

/-- Off the translated link, the reset of the translate is the reset. -/
lemma resetPair_linkMul_agree (p : Plaquette4D N) (ℓ₀ : Link4D N) (c : G) (U : Link4D N → G)
    {ℓ : Link4D N} (h : ℓ ≠ ℓ₀) : resetPair p (linkMul ℓ₀ c U) ℓ = resetPair p U ℓ := by
  by_cases hℓ : ℓ = firstLink p ∨ ℓ = fourthLink p
  · rcases hℓ with rfl | rfl
    · rw [resetPair_apply_first, resetPair_apply_first]
    · rw [resetPair_apply_fourth, resetPair_apply_fourth]
  · rw [resetPair_apply_of_ne p (not_or.mp hℓ).1 (not_or.mp hℓ).2,
      resetPair_apply_of_ne p (not_or.mp hℓ).1 (not_or.mp hℓ).2, linkMul_of_ne ℓ₀ c U h]

/-- The reset is two one-link translations. -/
lemma resetPair_eq_linkMul (p : Plaquette4D N) (U : Link4D N → G) :
    resetPair p U = linkMul (fourthLink p) (U (fourthLink p))⁻¹
      (linkMul (firstLink p) (U (firstLink p))⁻¹ U) := by
  funext ℓ
  by_cases h4 : ℓ = fourthLink p
  · subst h4
    rw [resetPair_apply_fourth, linkMul_self,
      linkMul_of_ne _ _ _ (firstLink_ne_fourthLink p).symm, inv_mul_cancel]
  · by_cases h1 : ℓ = firstLink p
    · subst h1
      rw [resetPair_apply_first, linkMul_of_ne _ _ _ h4, linkMul_self, inv_mul_cancel]
    · rw [resetPair_apply_of_ne p h1 h4, linkMul_of_ne _ _ _ h4, linkMul_of_ne _ _ _ h1]

/-- The holonomy of a plaquette reads its four links only. -/
lemma plaquetteHolonomy4D_congr {U V : Link4D N → G} (q : Plaquette4D N)
    (h : ∀ ℓ, LinkIn ℓ q → U ℓ = V ℓ) :
    plaquetteHolonomy4D U q = plaquetteHolonomy4D V q := by
  simp only [plaquetteHolonomy4D]
  rw [h _ (linkIn_first q), h _ (linkIn_second q), h _ (linkIn_third q), h _ (linkIn_fourth q)]

lemma plaquetteHolonomy4D_linkMul_of_not_linkIn {ℓ : Link4D N} {q : Plaquette4D N}
    (h : ¬ LinkIn ℓ q) (c : G) (U : Link4D N → G) :
    plaquetteHolonomy4D (linkMul ℓ c U) q = plaquetteHolonomy4D U q := by
  unfold LinkIn at h
  push Not at h
  exact plaquetteHolonomy4D_linkMul_of_not_mem ℓ c U q h.1 h.2.1 h.2.2.1 h.2.2.2

lemma plaquetteHolonomy4D_resetPair_of_not_linkIn (p q : Plaquette4D N)
    (h1 : ¬ LinkIn (firstLink p) q) (h4 : ¬ LinkIn (fourthLink p) q) (U : Link4D N → G) :
    plaquetteHolonomy4D (resetPair p U) q = plaquetteHolonomy4D U q :=
  plaquetteHolonomy4D_congr q fun ℓ hℓ ↦
    resetPair_apply_of_ne p (fun e ↦ h1 (by rw [← e]; exact hℓ))
      (fun e ↦ h4 (by rw [← e]; exact hℓ)) U

/-- **AV2.** The change of the action under the reset of `p` does not feel the translations of a
link that shares no plaquette with the first or the fourth link of `p`. -/
theorem plaqSum_resetPair_sub_linkMul [∀ μ, NeZero (N μ)] (s : G → ℝ) (p : Plaquette4D N)
    (ℓ : Link4D N)
    (hsep : ∀ q : Plaquette4D N, LinkIn ℓ q →
      ¬ LinkIn (firstLink p) q ∧ ¬ LinkIn (fourthLink p) q)
    (c : G) (U : Link4D N → G) :
    plaqSum s (resetPair p (linkMul ℓ c U)) - plaqSum s (linkMul ℓ c U) =
      plaqSum s (resetPair p U) - plaqSum s U := by
  unfold plaqSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : LinkIn ℓ q
  · obtain ⟨h1, h4⟩ := hsep q hq
    rw [plaquetteHolonomy4D_resetPair_of_not_linkIn p q h1 h4 (linkMul ℓ c U),
      plaquetteHolonomy4D_resetPair_of_not_linkIn p q h1 h4 U, sub_self, sub_self]
  · have e1 : plaquetteHolonomy4D (resetPair p (linkMul ℓ c U)) q =
        plaquetteHolonomy4D (resetPair p U) q :=
      plaquetteHolonomy4D_congr q fun ℓ' hℓ' ↦
        resetPair_linkMul_agree p ℓ c U (fun e ↦ hq (by rw [← e]; exact hℓ'))
    rw [e1, plaquetteHolonomy4D_linkMul_of_not_linkIn hq]

/-- **AV1.** The reset moves the Boltzmann weight by a factor between `exp (-24 B |β|)` and
`exp (24 B |β|)`, in every box. -/
theorem wilsonBoltzmann4D_resetPair_le [∀ μ, NeZero (N μ)] {s : G → ℝ} {B : ℝ}
    (hB : ∀ u : G, |s u| ≤ B) (β : ℝ) (p : Plaquette4D N) (U : Link4D N → G) :
    wilsonBoltzmann4D s β (resetPair p U) ≤
        Real.exp (24 * B * |β|) * wilsonBoltzmann4D s β U ∧
      wilsonBoltzmann4D s β U ≤
        Real.exp (24 * B * |β|) * wilsonBoltzmann4D s β (resetPair p U) := by
  rw [resetPair_eq_linkMul]
  obtain ⟨a1, a2⟩ := wilsonBoltzmann4D_linkMul_le hB β (firstLink p) (U (firstLink p))⁻¹ U
  obtain ⟨b1, b2⟩ := wilsonBoltzmann4D_linkMul_le hB β (fourthLink p) (U (fourthLink p))⁻¹
    (linkMul (firstLink p) (U (firstLink p))⁻¹ U)
  have he : Real.exp (24 * B * |β|) = Real.exp (12 * B * |β|) * Real.exp (12 * B * |β|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos := Real.exp_pos (12 * B * |β|)
  rw [he]
  constructor
  · calc wilsonBoltzmann4D s β (linkMul (fourthLink p) (U (fourthLink p))⁻¹
          (linkMul (firstLink p) (U (firstLink p))⁻¹ U))
        ≤ Real.exp (12 * B * |β|) *
            wilsonBoltzmann4D s β (linkMul (firstLink p) (U (firstLink p))⁻¹ U) := b1
      _ ≤ Real.exp (12 * B * |β|) * (Real.exp (12 * B * |β|) * wilsonBoltzmann4D s β U) :=
          mul_le_mul_of_nonneg_left a1 hpos.le
      _ = Real.exp (12 * B * |β|) * Real.exp (12 * B * |β|) * wilsonBoltzmann4D s β U := by ring
  · calc wilsonBoltzmann4D s β U
        ≤ Real.exp (12 * B * |β|) *
            wilsonBoltzmann4D s β (linkMul (firstLink p) (U (firstLink p))⁻¹ U) := a2
      _ ≤ Real.exp (12 * B * |β|) * (Real.exp (12 * B * |β|) *
            wilsonBoltzmann4D s β (linkMul (fourthLink p) (U (fourthLink p))⁻¹
              (linkMul (firstLink p) (U (firstLink p))⁻¹ U))) :=
          mul_le_mul_of_nonneg_left b2 hpos.le
      _ = Real.exp (12 * B * |β|) * Real.exp (12 * B * |β|) *
            wilsonBoltzmann4D s β (linkMul (fourthLink p) (U (fourthLink p))⁻¹
              (linkMul (firstLink p) (U (firstLink p))⁻¹ U)) := by ring


/-! ### The weights of the reset (no topology is used) -/

variable [∀ μ, NeZero (N μ)]

/-- The Boltzmann weight of the reset configuration. -/
def resetW (s : G → ℝ) (β : ℝ) (p : Plaquette4D N) (U : Link4D N → G) : ℝ :=
  wilsonBoltzmann4D s β (resetPair p U)

/-- The ratio of the weight of the reset configuration to the weight. -/
def ratioW (s : G → ℝ) (β : ℝ) (p : Plaquette4D N) (U : Link4D N → G) : ℝ :=
  Real.exp (β * (plaqSum s (resetPair p U) - plaqSum s U))

/-- The square root of the Boltzmann weight. -/
def halfW (s : G → ℝ) (β : ℝ) (U : Link4D N → G) : ℝ := Real.exp (β / 2 * plaqSum s U)

lemma resetW_eq (s : G → ℝ) (β : ℝ) (p : Plaquette4D N) (U : Link4D N → G) :
    resetW s β p U = wilsonBoltzmann4D s β U * ratioW s β p U := by
  unfold resetW ratioW
  rw [wilsonBoltzmann4D_eq_exp_plaqSum, wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add]
  congr 1
  ring

lemma halfW_mul_self (s : G → ℝ) (β : ℝ) (U : Link4D N → G) :
    halfW s β U * halfW s β U = wilsonBoltzmann4D s β U := by
  unfold halfW
  rw [wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add]
  congr 1
  ring

lemma resetW_pos (s : G → ℝ) (β : ℝ) (p : Plaquette4D N) (U : Link4D N → G) :
    0 < resetW s β p U := Real.exp_pos _

lemma ratioW_le {s : G → ℝ} {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (β : ℝ) (p : Plaquette4D N)
    (U : Link4D N → G) : ratioW s β p U ≤ Real.exp (24 * B * |β|) := by
  have h := (wilsonBoltzmann4D_resetPair_le hB β p U).1
  have hw : 0 < wilsonBoltzmann4D s β U := Real.exp_pos _
  have e : wilsonBoltzmann4D s β (resetPair p U) = wilsonBoltzmann4D s β U * ratioW s β p U :=
    resetW_eq s β p U
  rw [e] at h
  exact le_of_mul_le_mul_left (h.trans_eq (mul_comm _ _)) hw

lemma resetW_linkMul_of_mem (s : G → ℝ) (β : ℝ) (p : Plaquette4D N) {ℓ₀ : Link4D N}
    (h : ℓ₀ = firstLink p ∨ ℓ₀ = fourthLink p) (c : G) (U : Link4D N → G) :
    resetW s β p (linkMul ℓ₀ c U) = resetW s β p U := by
  unfold resetW
  rw [resetPair_linkMul_of_mem p h]

lemma ratioW_linkMul_of_sep (s : G → ℝ) (β : ℝ) (p : Plaquette4D N) (ℓ : Link4D N)
    (hsep : ∀ q : Plaquette4D N, LinkIn ℓ q →
      ¬ LinkIn (firstLink p) q ∧ ¬ LinkIn (fourthLink p) q)
    (c : G) (U : Link4D N → G) : ratioW s β p (linkMul ℓ c U) = ratioW s β p U := by
  unfold ratioW
  rw [plaqSum_resetPair_sub_linkMul s p ℓ hsep c U]

end Reset

section ResetTopology

variable {G : Type*} [Group G] [TopologicalSpace G] {N : Fin 4 → ℕ}

lemma continuous_resetPair (p : Plaquette4D N) : Continuous (resetPair (G := G) p) := by
  refine continuous_pi fun ℓ ↦ ?_
  by_cases h : ℓ = firstLink p ∨ ℓ = fourthLink p
  · have e : (fun U : Link4D N → G ↦ resetPair p U ℓ) = fun _ ↦ 1 := by
      funext U
      rcases h with rfl | rfl
      · exact resetPair_apply_first p U
      · exact resetPair_apply_fourth p U
    rw [e]
    exact continuous_const
  · have e : (fun U : Link4D N → G ↦ resetPair p U ℓ) = fun U ↦ U ℓ := by
      funext U
      exact resetPair_apply_of_ne p (not_or.mp h).1 (not_or.mp h).2 U
    rw [e]
    exact continuous_apply ℓ

end ResetTopology

/-! ## Part 2. The Haar variance, and the one-link independence at the two links -/

section Analytic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE HAAR VARIANCE** of a function on the group. -/
def haarVar (s : G → ℝ) : ℝ :=
  ∫ g : G, (s g - ∫ h : G, s h ∂(probHaar G)) ^ 2 ∂(probHaar G)

omit [T2Space G] [SecondCountableTopology G] in
lemma haarVar_nonneg (s : G → ℝ) : 0 ≤ haarVar s := integral_nonneg fun _ ↦ sq_nonneg _

omit [T2Space G] [SecondCountableTopology G] in
/-- A constant action has no Haar variance. -/
lemma haarVar_const (c : ℝ) : haarVar (fun _ : G ↦ c) = 0 := by
  unfold haarVar
  have h : ∫ _h : G, c ∂(probHaar G) = c := by rw [integral_const, probReal_univ, one_smul]
  simp only [h, sub_self]
  simp

omit [T2Space G] [SecondCountableTopology G] in
lemma integrable_probHaar {f : G → ℝ} (hf : Continuous f) : Integrable f (probHaar G) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

omit [T2Space G] [SecondCountableTopology G] in
lemma integral_sub_haarMean {s : G → ℝ} (hs : Continuous s) :
    ∫ g : G, (s g - ∫ h : G, s h ∂(probHaar G)) ∂(probHaar G) = 0 := by
  rw [integral_sub (integrable_probHaar hs) (integrable_const _), integral_const, probReal_univ,
    one_smul, sub_self]

omit [T2Space G] [SecondCountableTopology G] in
lemma integral_centred_mul_self {s : G → ℝ} (hs : Continuous s) :
    ∫ g : G, (s g - ∫ h : G, s h ∂(probHaar G)) * s g ∂(probHaar G) = haarVar s := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∫ h : G, s h ∂(probHaar G) := ⟨_, rfl⟩
  have hc : Continuous fun g : G ↦ s g - m := hs.sub continuous_const
  have h0 : ∫ g : G, (s g - m) ∂(probHaar G) = 0 := by rw [hm]; exact integral_sub_haarMean hs
  have hi1 : Integrable (fun g : G ↦ (s g - m) ^ 2) (probHaar G) :=
    integrable_probHaar (hc.pow 2)
  have hi2 : Integrable (fun g : G ↦ m * (s g - m)) (probHaar G) :=
    (integrable_probHaar hc).const_mul m
  unfold haarVar
  rw [← hm]
  have h1 : (fun g : G ↦ (s g - m) * s g) = fun g ↦ (s g - m) ^ 2 + m * (s g - m) :=
    funext fun g ↦ by ring
  rw [h1, integral_add hi1 hi2, integral_const_mul, h0, mul_zero, add_zero]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **Point 2 at the first link.**  A continuous function of the holonomy of `p` is independent,
under the product Haar measure, of every continuous `K` that does not feel the translations of the
first link of `p`. -/
lemma integral_plaq_mul_first (p : Plaquette4D N) (hp : 1 < N p.2.1.2) {f : G → ℝ}
    (hf : Continuous f) {K : (Link4D N → G) → ℝ} (hK : Continuous K)
    (hinv : ∀ (c : G) (U : Link4D N → G), K (linkMul (firstLink p) c U) = K U) :
    ∫ U : Link4D N → G, f (plaquetteHolonomy4D U p) * K U ∂(linkHaar4D G N) =
      (∫ g : G, f g ∂(probHaar G)) * ∫ U : Link4D N → G, K U ∂(linkHaar4D G N) :=
  integral_plaquette_mul_of_link p (firstLink p) (fun c h ↦ c * h)
    (continuous_fst.mul continuous_snd)
    (fun c U ↦ plaquetteHolonomy4D_linkMul_first p hp c U) hf
    (fun h ↦ integral_mul_right_eq_self (fun x : G ↦ f x) h) hK hinv

/-- **Point 2 at the fourth link.** -/
lemma integral_plaq_mul_fourth (p : Plaquette4D N) (hp : 1 < N p.2.1.1) {f : G → ℝ}
    (hf : Continuous f) {K : (Link4D N → G) → ℝ} (hK : Continuous K)
    (hinv : ∀ (c : G) (U : Link4D N → G), K (linkMul (fourthLink p) c U) = K U) :
    ∫ U : Link4D N → G, f (plaquetteHolonomy4D U p) * K U ∂(linkHaar4D G N) =
      (∫ g : G, f g ∂(probHaar G)) * ∫ U : Link4D N → G, K U ∂(linkHaar4D G N) :=
  integral_plaquette_mul_of_link p (fourthLink p) (fun c h ↦ h * c⁻¹)
    (continuous_snd.mul continuous_fst.inv)
    (fun c U ↦ plaquetteHolonomy4D_linkMul_fourth p hp c U) hf
    (fun h ↦ (integral_inv_eq_self (fun c : G ↦ f (h * c)) (probHaar G)).trans
      (integral_mul_left_eq_self (fun x : G ↦ f x) h)) hK hinv

/-! ## Part 3. The centred plaquette value and the mass of the reset weight -/

/-- The centred plaquette value. -/
def tDev (s : G → ℝ) (p : Plaquette4D N) (U : Link4D N → G) : ℝ :=
  s (plaquetteHolonomy4D U p) - ∫ h : G, s h ∂(probHaar G)

/-- The mass of the reset weight. -/
def resetMass (s : G → ℝ) (β : ℝ) (p : Plaquette4D N) : ℝ :=
  ∫ U : Link4D N → G, resetW s β p U ∂(linkHaar4D G N)

omit [T2Space G] [SecondCountableTopology G] [∀ μ, NeZero (N μ)] in
lemma continuous_tDev {s : G → ℝ} (hs : Continuous s) (p : Plaquette4D N) :
    Continuous (tDev s p) := by
  show Continuous fun U : Link4D N → G ↦
    s (plaquetteHolonomy4D U p) - ∫ h : G, s h ∂(probHaar G)
  exact (hs.comp (continuous_plaquetteHolonomy4D G p)).sub continuous_const

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma continuous_resetW {s : G → ℝ} (hs : Continuous s) (β : ℝ) (p : Plaquette4D N) :
    Continuous (resetW s β p) := by
  show Continuous fun U : Link4D N → G ↦ wilsonBoltzmann4D s β (resetPair p U)
  exact (continuous_wilsonBoltzmann4D G hs β).comp (continuous_resetPair p)

lemma continuous_ratioW {s : G → ℝ} (hs : Continuous s) (β : ℝ) (p : Plaquette4D N) :
    Continuous (ratioW s β p) := by
  show Continuous fun U : Link4D N → G ↦
    Real.exp (β * (plaqSum s (resetPair p U) - plaqSum s U))
  exact Real.continuous_exp.comp (continuous_const.mul
    (((continuous_plaqSum hs).comp (continuous_resetPair p)).sub (continuous_plaqSum hs)))

lemma continuous_halfW {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    Continuous (halfW (N := N) s β) := by
  show Continuous fun U : Link4D N → G ↦ Real.exp (β / 2 * plaqSum s U)
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_plaqSum hs))

/-- The mass of the reset weight is at least `exp (-24 B |β|)` times the partition function. -/
lemma resetMass_ge {s : G → ℝ} (hs : Continuous s) {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (β : ℝ)
    (p : Plaquette4D N) :
    Real.exp (-(24 * B * |β|)) * wilsonPartition4D G s β N ≤ resetMass s β p := by
  unfold resetMass wilsonPartition4D
  rw [← integral_const_mul]
  refine integral_mono
    ((integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs β)).const_mul _)
    (integrable_continuous_linkHaar4D G (continuous_resetW hs β p)) fun U ↦ ?_
  have h := (wilsonBoltzmann4D_resetPair_le hB β p U).2
  have hpos := Real.exp_pos (-(24 * B * |β|))
  have h2 : Real.exp (-(24 * B * |β|)) * Real.exp (24 * B * |β|) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-(24 * B * |β|)) * wilsonBoltzmann4D s β U
      ≤ Real.exp (-(24 * B * |β|)) *
          (Real.exp (24 * B * |β|) * wilsonBoltzmann4D s β (resetPair p U)) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = resetW s β p U := by
        rw [← mul_assoc, h2, one_mul]
        rfl

omit [T2Space G] [SecondCountableTopology G] [∀ μ, NeZero (N μ)] in
lemma tDev_linkMul_of_not_linkIn (s : G → ℝ) {ℓ : Link4D N} {p : Plaquette4D N}
    (h : ¬ LinkIn ℓ p) (c : G) (U : Link4D N → G) : tDev s p (linkMul ℓ c U) = tDev s p U := by
  unfold tDev
  rw [plaquetteHolonomy4D_linkMul_of_not_linkIn h]

/-! ## Part 4. The three integrals -/

lemma integral_tDev_mul_first {s : G → ℝ} (hs : Continuous s) (p : Plaquette4D N)
    (hp : 1 < N p.2.1.2) {K : (Link4D N → G) → ℝ} (hK : Continuous K)
    (hinv : ∀ (c : G) (U : Link4D N → G), K (linkMul (firstLink p) c U) = K U) :
    ∫ U : Link4D N → G, tDev s p U * K U ∂(linkHaar4D G N) = 0 := by
  have h := integral_plaq_mul_first p hp (f := fun g ↦ s g - ∫ h : G, s h ∂(probHaar G))
    (hs.sub continuous_const) hK hinv
  rw [integral_sub_haarMean hs, zero_mul] at h
  exact h

lemma integral_tDev_mul_fourth {s : G → ℝ} (hs : Continuous s) (p : Plaquette4D N)
    (hp : 1 < N p.2.1.1) {K : (Link4D N → G) → ℝ} (hK : Continuous K)
    (hinv : ∀ (c : G) (U : Link4D N → G), K (linkMul (fourthLink p) c U) = K U) :
    ∫ U : Link4D N → G, tDev s p U * K U ∂(linkHaar4D G N) = 0 := by
  have h := integral_plaq_mul_fourth p hp (f := fun g ↦ s g - ∫ h : G, s h ∂(probHaar G))
    (hs.sub continuous_const) hK hinv
  rw [integral_sub_haarMean hs, zero_mul] at h
  exact h

/-- **Point 4.**  `∫ tDev² · resetW = haarVar · ∫ resetW`. -/
lemma integral_sq_tDev_resetW {s : G → ℝ} (hs : Continuous s) (β : ℝ) (p : Plaquette4D N)
    (hp : 1 < N p.2.1.2) :
    ∫ U : Link4D N → G, tDev s p U ^ 2 * resetW s β p U ∂(linkHaar4D G N) =
      haarVar s * resetMass s β p :=
  integral_plaq_mul_first p hp (f := fun g ↦ (s g - ∫ h : G, s h ∂(probHaar G)) ^ 2)
    ((hs.sub continuous_const).pow 2) (continuous_resetW hs β p)
    (fun c U ↦ resetW_linkMul_of_mem s β p (Or.inl rfl) c U)

/-- **Point 3.**  `∫ tDev · (S - m) · resetW = haarVar · ∫ resetW`, for every real `m`. -/
lemma integral_tDev_dev_resetW (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) (p : Plaquette4D N) (m : ℝ) :
    ∫ U : Link4D N → G, tDev s p U * ((plaqSum s U - m) * resetW s β p U) ∂(linkHaar4D G N) =
      haarVar s * resetMass s β p := by
  have hW := continuous_resetW hs β p
  have ht := continuous_tDev hs p
  have hq : ∀ q : Plaquette4D N, Continuous fun U : Link4D N → G ↦
      s (plaquetteHolonomy4D U q) * resetW s β p U := fun q ↦
    (hs.comp (continuous_plaquetteHolonomy4D G q)).mul hW
  have hexp : (fun U : Link4D N → G ↦ tDev s p U * ((plaqSum s U - m) * resetW s β p U)) =
      fun U ↦ (∑ q : Plaquette4D N, tDev s p U * (s (plaquetteHolonomy4D U q) * resetW s β p U)) -
        m * (tDev s p U * resetW s β p U) := by
    funext U
    unfold plaqSum
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hi3 : ∀ q ∈ (Finset.univ : Finset (Plaquette4D N)), Integrable
      (fun U : Link4D N → G ↦ tDev s p U * (s (plaquetteHolonomy4D U q) * resetW s β p U))
      (linkHaar4D G N) := fun q _ ↦ integrable_continuous_linkHaar4D G (ht.mul (hq q))
  have hi1 : Integrable (fun U : Link4D N → G ↦
      ∑ q : Plaquette4D N, tDev s p U * (s (plaquetteHolonomy4D U q) * resetW s β p U))
      (linkHaar4D G N) := integrable_finsetSum _ hi3
  have hi2 : Integrable (fun U : Link4D N → G ↦ m * (tDev s p U * resetW s β p U))
      (linkHaar4D G N) := (integrable_continuous_linkHaar4D G (ht.mul hW)).const_mul m
  rw [hexp, integral_sub hi1 hi2, integral_finsetSum _ hi3, integral_const_mul,
    integral_tDev_mul_first hs p (hN _) hW
      (fun c U ↦ resetW_linkMul_of_mem s β p (Or.inl rfl) c U), mul_zero, sub_zero]
  rw [Finset.sum_eq_single p]
  · have h := integral_plaq_mul_first p (hN _)
      (f := fun g ↦ (s g - ∫ h : G, s h ∂(probHaar G)) * s g)
      ((hs.sub continuous_const).mul hs) hW
      (fun c U ↦ resetW_linkMul_of_mem s β p (Or.inl rfl) c U)
    rw [integral_centred_mul_self hs] at h
    refine Eq.trans ?_ h
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    show tDev s p U * (s (plaquetteHolonomy4D U p) * resetW s β p U) =
      (s (plaquetteHolonomy4D U p) - ∫ h : G, s h ∂(probHaar G)) * s (plaquetteHolonomy4D U p) *
        resetW s β p U
    unfold tDev
    ring
  · intro q _ hqp
    rcases first_or_fourth_not_linkIn hN (Ne.symm hqp) with h1 | h4
    · exact integral_tDev_mul_first hs p (hN _) (hq q) fun c U ↦ by
        show s (plaquetteHolonomy4D (linkMul (firstLink p) c U) q) *
            resetW s β p (linkMul (firstLink p) c U) =
          s (plaquetteHolonomy4D U q) * resetW s β p U
        rw [plaquetteHolonomy4D_linkMul_of_not_linkIn h1,
          resetW_linkMul_of_mem s β p (Or.inl rfl)]
    · exact integral_tDev_mul_fourth hs p (hN _) (hq q) fun c U ↦ by
        show s (plaquetteHolonomy4D (linkMul (fourthLink p) c U) q) *
            resetW s β p (linkMul (fourthLink p) c U) =
          s (plaquetteHolonomy4D U q) * resetW s β p U
        rw [plaquetteHolonomy4D_linkMul_of_not_linkIn h4,
          resetW_linkMul_of_mem s β p (Or.inr rfl)]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-! ## Part 5. The floor for a separated family -/

/-- **AV3 (THE FLOOR FOR A SEPARATED FAMILY).**  For a finite family of plaquettes such that no
plaquette contains the first link of one together with the first or the fourth link of another,
the mean square deviation of the action from any real `m` is at least
`#family · exp (-48 B |β|) · haarVar s`, in every box with sides at least two. -/
theorem sq_dev_plaqSum_ge_of_separated (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ}
    (hs : Continuous s) {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (β : ℝ) {ι : Type*} [Fintype ι]
    (P : ι → Plaquette4D N)
    (hsep : ∀ i j, i ≠ j → ∀ q : Plaquette4D N, LinkIn (firstLink (P i)) q →
      ¬ LinkIn (firstLink (P j)) q ∧ ¬ LinkIn (fourthLink (P j)) q) (m : ℝ) :
    (Fintype.card ι : ℝ) * Real.exp (-(48 * B * |β|)) * haarVar s ≤
      ymExpect4D G s β N (fun U ↦ (plaqSum s U - m) ^ 2) := by
  classical
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = wilsonPartition4D G s β N := ⟨_, rfl⟩
  have hZ : 0 < Z := by rw [hZdef]; exact wilsonPartition4D_pos G hs β N
  have hZne : Z ≠ 0 := hZ.ne'
  obtain ⟨c24, hc24⟩ : ∃ c : ℝ, c = Real.exp (24 * B * |β|) := ⟨_, rfl⟩
  have hc24pos : 0 < c24 := by rw [hc24]; exact Real.exp_pos _
  have hc24ne : c24 ≠ 0 := hc24pos.ne'
  have hcinv : Real.exp (-(24 * B * |β|)) = c24⁻¹ := by rw [Real.exp_neg, hc24]
  have hc48 : Real.exp (-(48 * B * |β|)) = c24⁻¹ * c24⁻¹ := by
    rw [← hcinv, ← Real.exp_add]
    congr 1
    ring
  have hv0 : 0 ≤ haarVar s := haarVar_nonneg s
  have hJge : ∀ i, c24⁻¹ * Z ≤ resetMass s β (P i) := fun i ↦ by
    rw [← hcinv, hZdef]
    exact resetMass_ge hs hB β (P i)
  have hJpos : ∀ i, 0 < resetMass s β (P i) := fun i ↦
    lt_of_lt_of_le (mul_pos (inv_pos.mpr hc24pos) hZ) (hJge i)
  -- the features and the function
  obtain ⟨a, ha_def⟩ : ∃ a : ι → (Link4D N → G) → ℝ, a = fun i U ↦
      tDev s (P i) U * ratioW s β (P i) U * halfW s β U / resetMass s β (P i) := ⟨_, rfl⟩
  obtain ⟨f, hf_def⟩ : ∃ f : (Link4D N → G) → ℝ, f = fun U ↦
      (plaqSum s U - m) * halfW s β U := ⟨_, rfl⟩
  have ha : ∀ i, Continuous (a i) := fun i ↦ by
    rw [ha_def]
    exact (((continuous_tDev hs (P i)).mul (continuous_ratioW hs β (P i))).mul
      (continuous_halfW hs β)).div_const _
  have hf : Continuous f := by
    rw [hf_def]
    exact ((continuous_plaqSum hs).sub continuous_const).mul (continuous_halfW hs β)
  -- the pairing of a feature with the function
  have hpair : ∀ i, ∫ U : Link4D N → G, a i U * f U ∂(linkHaar4D G N) = haarVar s := by
    intro i
    have e : (fun U : Link4D N → G ↦ a i U * f U) = fun U ↦ (resetMass s β (P i))⁻¹ *
        (tDev s (P i) U * ((plaqSum s U - m) * resetW s β (P i) U)) := by
      funext U
      rw [ha_def, hf_def]
      show tDev s (P i) U * ratioW s β (P i) U * halfW s β U / resetMass s β (P i) *
          ((plaqSum s U - m) * halfW s β U) = _
      rw [resetW_eq, ← halfW_mul_self s β U]
      ring
    rw [e, integral_const_mul, integral_tDev_dev_resetW hN hs β (P i) m, mul_comm (haarVar s),
      ← mul_assoc, inv_mul_cancel₀ (hJpos i).ne', one_mul]
  -- the square of a feature
  have hdiag : ∀ i, ∫ U : Link4D N → G, a i U * a i U ∂(linkHaar4D G N) ≤
      c24 * c24 * haarVar s / Z := by
    intro i
    obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = resetMass s β (P i) := ⟨_, rfl⟩
    have hJp : 0 < J := by rw [hJ]; exact hJpos i
    have hJne : J ≠ 0 := hJp.ne'
    have e : (fun U : Link4D N → G ↦ a i U * a i U) = fun U ↦ (J⁻¹) ^ 2 *
        (tDev s (P i) U ^ 2 * ratioW s β (P i) U * resetW s β (P i) U) := by
      funext U
      rw [ha_def, hJ]
      show tDev s (P i) U * ratioW s β (P i) U * halfW s β U / resetMass s β (P i) *
          (tDev s (P i) U * ratioW s β (P i) U * halfW s β U / resetMass s β (P i)) = _
      rw [resetW_eq, ← halfW_mul_self s β U]
      ring
    have hle : ∫ U : Link4D N → G,
        tDev s (P i) U ^ 2 * ratioW s β (P i) U * resetW s β (P i) U ∂(linkHaar4D G N) ≤
        c24 * (haarVar s * J) := by
      rw [hJ, ← integral_sq_tDev_resetW hs β (P i) (hN _), ← integral_const_mul]
      refine integral_mono
        (integrable_continuous_linkHaar4D G
          ((((continuous_tDev hs (P i)).pow 2).mul (continuous_ratioW hs β (P i))).mul
            (continuous_resetW hs β (P i))))
        ((integrable_continuous_linkHaar4D G
          (((continuous_tDev hs (P i)).pow 2).mul (continuous_resetW hs β (P i)))).const_mul _)
        fun U ↦ ?_
      have hr : ratioW s β (P i) U ≤ c24 := by rw [hc24]; exact ratioW_le hB β (P i) U
      have hW : 0 ≤ resetW s β (P i) U := (resetW_pos s β (P i) U).le
      have ht : 0 ≤ tDev s (P i) U ^ 2 := sq_nonneg _
      calc tDev s (P i) U ^ 2 * ratioW s β (P i) U * resetW s β (P i) U
          = ratioW s β (P i) U * (tDev s (P i) U ^ 2 * resetW s β (P i) U) := by ring
        _ ≤ c24 * (tDev s (P i) U ^ 2 * resetW s β (P i) U) :=
            mul_le_mul_of_nonneg_right hr (mul_nonneg ht hW)
    have hZJ : Z ≤ c24 * J := by
      have h1 := mul_le_mul_of_nonneg_left (hJge i) hc24pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hc24pos.ne', one_mul, ← hJ] at h1
      exact h1
    have hJinv : J⁻¹ ≤ c24 / Z := by
      rw [inv_eq_one_div, div_le_div_iff₀ hJp hZ]
      linarith [hZJ]
    rw [e, integral_const_mul]
    calc (J⁻¹) ^ 2 * ∫ U : Link4D N → G,
          tDev s (P i) U ^ 2 * ratioW s β (P i) U * resetW s β (P i) U ∂(linkHaar4D G N)
        ≤ (J⁻¹) ^ 2 * (c24 * (haarVar s * J)) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = c24 * haarVar s * J⁻¹ := by
          field_simp
      _ ≤ c24 * haarVar s * (c24 / Z) :=
          mul_le_mul_of_nonneg_left hJinv (mul_nonneg hc24pos.le hv0)
      _ = c24 * c24 * haarVar s / Z := by
          ring
  -- two features of a separated family are orthogonal
  have horth : ∀ i j, i ≠ j → ∫ U : Link4D N → G, a i U * a j U ∂(linkHaar4D G N) = 0 := by
    intro i j hij
    have hnot : ¬ LinkIn (firstLink (P i)) (P j) := fun h ↦
      (hsep i j hij (P j) h).1 (linkIn_first (P j))
    have e : (fun U : Link4D N → G ↦ a i U * a j U) = fun U ↦
        ((resetMass s β (P i))⁻¹ * (resetMass s β (P j))⁻¹) *
          (tDev s (P i) U * (resetW s β (P i) U * (tDev s (P j) U * ratioW s β (P j) U))) := by
      funext U
      rw [ha_def]
      show tDev s (P i) U * ratioW s β (P i) U * halfW s β U / resetMass s β (P i) *
          (tDev s (P j) U * ratioW s β (P j) U * halfW s β U / resetMass s β (P j)) = _
      rw [resetW_eq, ← halfW_mul_self s β U]
      ring
    rw [e, integral_const_mul,
      integral_tDev_mul_first hs (P i) (hN _)
        (K := fun U ↦ resetW s β (P i) U * (tDev s (P j) U * ratioW s β (P j) U))
        ((continuous_resetW hs β (P i)).mul
          ((continuous_tDev hs (P j)).mul (continuous_ratioW hs β (P j))))
        (fun c U ↦ by
          show resetW s β (P i) (linkMul (firstLink (P i)) c U) *
              (tDev s (P j) (linkMul (firstLink (P i)) c U) *
                ratioW s β (P j) (linkMul (firstLink (P i)) c U)) =
            resetW s β (P i) U * (tDev s (P j) U * ratioW s β (P j) U)
          rw [resetW_linkMul_of_mem s β (P i) (Or.inl rfl), tDev_linkMul_of_not_linkIn s hnot,
            ratioW_linkMul_of_sep s β (P j) (firstLink (P i)) (hsep i j hij)]),
      mul_zero]
  -- the Gram form of the features is bounded by its diagonal
  have hlam0 : 0 ≤ c24 * c24 * haarVar s / Z :=
    div_nonneg (mul_nonneg (mul_nonneg hc24pos.le hc24pos.le) hv0) hZ.le
  have hgram : ∀ p : ι → ℝ, p ⬝ᵥ WeightedGramBlocks.gram (linkHaar4D G N) a *ᵥ p ≤
      c24 * c24 * haarVar s / Z * (p ⬝ᵥ p) := by
    intro p
    simp only [dotProduct, mulVec, WeightedGramBlocks.gram]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [horth i j (Ne.symm hj), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    calc p i * ((∫ U : Link4D N → G, a i U * a i U ∂(linkHaar4D G N)) * p i)
        = (∫ U : Link4D N → G, a i U * a i U ∂(linkHaar4D G N)) * (p i * p i) := by ring
      _ ≤ c24 * c24 * haarVar s / Z * (p i * p i) :=
          mul_le_mul_of_nonneg_right (hdiag i) (mul_self_nonneg _)
  have hb := WeightedGramBlocks.bessel (linkHaar4D G N) a ha hlam0 hgram hf
  have hpr : WeightedGramBlocks.pr (linkHaar4D G N) a f = fun _ ↦ haarVar s :=
    funext fun i ↦ hpair i
  rw [hpr] at hb
  simp only [dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
  -- the square integral of the function is the mean square deviation times the partition function
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ymExpect4D G s β N (fun U ↦ (plaqSum s U - m) ^ 2) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β N fun U ↦ sq_nonneg _
  have hff : ∫ U : Link4D N → G, f U * f U ∂(linkHaar4D G N) = Y * Z := by
    rw [hY, hZdef]
    unfold ymExpect4D
    rw [div_mul_cancel₀ _ (wilsonPartition4D_pos G hs β N).ne']
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    rw [hf_def]
    show (plaqSum s U - m) * halfW s β U * ((plaqSum s U - m) * halfW s β U) =
      wilsonBoltzmann4D s β U * (plaqSum s U - m) ^ 2
    rw [← halfW_mul_self s β U]
    ring
  rw [hff] at hb
  rw [← hY, hc48]
  rcases hv0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact hY0
  · have h2 : c24 * c24 * haarVar s / Z * (Y * Z) = haarVar s * (c24 * c24 * Y) := by
      field_simp
    rw [h2] at hb
    have h3 : haarVar s * ((Fintype.card ι : ℝ) * haarVar s) ≤ haarVar s * (c24 * c24 * Y) := by
      have e3 : haarVar s * ((Fintype.card ι : ℝ) * haarVar s) =
          (Fintype.card ι : ℝ) * (haarVar s * haarVar s) := by ring
      rw [e3]
      exact hb
    have h1 : (Fintype.card ι : ℝ) * haarVar s ≤ c24 * c24 * Y := le_of_mul_le_mul_left h3 hpos
    calc (Fintype.card ι : ℝ) * (c24⁻¹ * c24⁻¹) * haarVar s
        = c24⁻¹ * c24⁻¹ * ((Fintype.card ι : ℝ) * haarVar s) := by ring
      _ ≤ c24⁻¹ * c24⁻¹ * (c24 * c24 * Y) :=
          mul_le_mul_of_nonneg_left h1
            (mul_nonneg (inv_nonneg.mpr hc24pos.le) (inv_nonneg.mpr hc24pos.le))
      _ = Y := by
          field_simp

/-- **AV4.**  The floor for the variance of the action. -/
theorem actionVariance_ge_of_separated (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ}
    (hs : Continuous s) {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (β : ℝ) {ι : Type*} [Fintype ι]
    (P : ι → Plaquette4D N)
    (hsep : ∀ i j, i ≠ j → ∀ q : Plaquette4D N, LinkIn (firstLink (P i)) q →
      ¬ LinkIn (firstLink (P j)) q ∧ ¬ LinkIn (fourthLink (P j)) q) :
    (Fintype.card ι : ℝ) * Real.exp (-(48 * B * |β|)) * haarVar s ≤ actionVariance s β N := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ymExpect4D G s β N (plaqSum s) := ⟨_, rfl⟩
  have h := sq_dev_plaqSum_ge_of_separated hN hs hB β P hsep m
  have hS : Continuous (plaqSum s : (Link4D N → G) → ℝ) := continuous_plaqSum hs
  have e : (fun U : Link4D N → G ↦ (plaqSum s U - m) ^ 2) =
      fun U ↦ plaqSum s U ^ 2 - (2 * m * plaqSum s U - m ^ 2) := funext fun U ↦ by ring
  have hvar : ymExpect4D G s β N (fun U ↦ (plaqSum s U - m) ^ 2) = actionVariance s β N := by
    rw [e, WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N
        (F := fun U ↦ plaqSum s U ^ 2) (F' := fun U ↦ 2 * m * plaqSum s U - m ^ 2)
        (hS.pow 2) ((continuous_const.mul hS).sub continuous_const),
      WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N
        (F := fun U ↦ 2 * m * plaqSum s U) (F' := fun _ ↦ m ^ 2)
        (continuous_const.mul hS) continuous_const,
      WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (2 * m) (plaqSum s),
      WilsonTimeSymmetries4D.ymExpect4D_const G hs β N (m ^ 2)]
    unfold actionVariance
    rw [← hm]
    ring
  rwa [hvar] at h

end Analytic

/-! ## Part 6. The family of the even sites -/

section Family

/-- The site with the coordinates `2 k_μ`. -/
def evenSite (N : Fin 4 → ℕ) (k : (μ : Fin 4) → Fin (N μ / 2)) : Site4D N :=
  fun μ ↦ ((2 * (k μ : ℕ) : ℕ) : ZMod (N μ))

/-- The plaquette of the plane `(0, 1)` at the site with the coordinates `2 k_μ`. -/
def evenPlaq (N : Fin 4 → ℕ) (k : (μ : Fin 4) → Fin (N μ / 2)) : Plaquette4D N :=
  (evenSite N k, ⟨(0, 1), by decide⟩)

/-- Two even residues below the side never differ by one: no wrap, and a parity. -/
lemma even_cast_add_one_ne {n a b : ℕ} (ha : a < n / 2) (hb : b < n / 2) :
    ((2 * a : ℕ) : ZMod n) + 1 ≠ ((2 * b : ℕ) : ZMod n) := by
  intro h
  have h1 : ((2 * a + 1 : ℕ) : ZMod n) = ((2 * b : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact h
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [Nat.mod_eq_of_lt (show 2 * a + 1 < n by omega), Nat.mod_eq_of_lt (show 2 * b < n by omega)] at h1
  omega

lemma evenSite_add_one_ne (N : Fin 4 → ℕ) (k k' : (μ : Fin 4) → Fin (N μ / 2)) (μ : Fin 4) :
    evenSite N k μ + 1 ≠ evenSite N k' μ :=
  even_cast_add_one_ne (k μ).2 (k' μ).2

lemma evenSite_ne_sub_one (N : Fin 4 → ℕ) (k k' : (μ : Fin 4) → Fin (N μ / 2)) (μ : Fin 4) :
    evenSite N k μ ≠ evenSite N k' μ - 1 := fun h ↦
  evenSite_add_one_ne N k k' μ (by rw [h, sub_add_cancel])

lemma evenSite_injective (N : Fin 4 → ℕ) : Function.Injective (evenSite N) := by
  intro k k' h
  funext μ
  have h1 : ((2 * (k μ : ℕ) : ℕ) : ZMod (N μ)) = ((2 * (k' μ : ℕ) : ℕ) : ZMod (N μ)) :=
    congrFun h μ
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  have a1 := (k μ).2
  have a2 := (k' μ).2
  rw [Nat.mod_eq_of_lt (show 2 * (k μ : ℕ) < N μ by omega),
    Nat.mod_eq_of_lt (show 2 * (k' μ : ℕ) < N μ by omega)] at h1
  exact Fin.ext (by omega)

/-- **AV5.**  No plaquette contains the first link of one plaquette of the family together with
the first or the fourth link of another. -/
theorem evenPlaq_separated (N : Fin 4 → ℕ) (k k' : (μ : Fin 4) → Fin (N μ / 2)) (hk : k ≠ k')
    (q : Plaquette4D N) (h : LinkIn (firstLink (evenPlaq N k)) q) :
    ¬ LinkIn (firstLink (evenPlaq N k')) q ∧ ¬ LinkIn (fourthLink (evenPlaq N k')) q := by
  have hne : evenSite N k ≠ evenSite N k' := fun e ↦ hk (evenSite_injective N e)
  obtain ⟨σ, _hσ, hp, hs⟩ := linkIn_cases (z := evenSite N k) (ρ := 0) h
  constructor
  · intro h'
    obtain ⟨σ', hσ', hp', hs'⟩ := linkIn_cases (z := evenSite N k') (ρ := 0) h'
    rcases planeOf_eq (hp.symm.trans hp') with ⟨-, hσσ⟩ | ⟨h0, -⟩
    · subst hσσ
      rcases hs with hs | hs <;> rcases hs' with hs' | hs'
      · exact hne (hs.symm.trans hs')
      · have e := congrFun (hs.symm.trans hs') σ
        simp only [unshiftSite4D, Function.update_self] at e
        exact evenSite_ne_sub_one N k k' σ e
      · have e := congrFun (hs.symm.trans hs') σ
        simp only [unshiftSite4D, Function.update_self] at e
        exact evenSite_ne_sub_one N k' k σ e.symm
      · exact hne (unshiftSite4D_injective (hs.symm.trans hs'))
    · exact hσ' h0.symm
  · intro h'
    obtain ⟨τ, _hτ, hp', hs'⟩ := linkIn_cases (z := evenSite N k') (ρ := 1) h'
    rcases planeOf_eq (hp.symm.trans hp') with ⟨h01, -⟩ | ⟨h0τ, hσ1⟩
    · exact absurd h01 (by decide)
    · subst hσ1
      subst h0τ
      rcases hs with hs | hs <;> rcases hs' with hs' | hs'
      · exact hne (hs.symm.trans hs')
      · have e := congrFun (hs.symm.trans hs') 0
        simp only [unshiftSite4D, Function.update_self] at e
        exact evenSite_ne_sub_one N k k' 0 e
      · have e := congrFun (hs.symm.trans hs') 1
        simp only [unshiftSite4D, Function.update_self] at e
        exact evenSite_ne_sub_one N k' k 1 e.symm
      · have e := congrFun (hs.symm.trans hs') 0
        simp only [unshiftSite4D, Function.update_self] at e
        rw [Function.update_of_ne (by decide)] at e
        exact evenSite_ne_sub_one N k k' 0 e

end Family

/-! ## Part 7. The floor in every box -/

section Floor

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **AV6 (THE FLOOR).**  In every box with sides at least two, at every coupling:
`(∏ ⌊N_μ / 2⌋) · exp (-48 B |β|) · haarVar s ≤ actionVariance s β N`. -/
theorem actionVariance_ge (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ} (hs : Continuous s) {B : ℝ}
    (hB : ∀ u : G, |s u| ≤ B) (β : ℝ) :
    ((∏ μ : Fin 4, (N μ / 2) : ℕ) : ℝ) * Real.exp (-(48 * B * |β|)) * haarVar s ≤
      actionVariance s β N := by
  have h := actionVariance_ge_of_separated hN hs hB β (evenPlaq N)
    (fun k k' hk q hq ↦ evenPlaq_separated N k k' hk q hq)
  rw [Fintype.card_pi] at h
  simp only [Fintype.card_fin] at h
  exact h

/-- **AV7 (THE FLOOR PER SITE).**  `(∏ N_μ) / 81 · exp (-48 B |β|) · haarVar s ≤ actionVariance`. -/
theorem actionVariance_ge_volume (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ} (hs : Continuous s)
    {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (β : ℝ) :
    (∏ μ : Fin 4, (N μ : ℝ)) / 81 * Real.exp (-(48 * B * |β|)) * haarVar s ≤
      actionVariance s β N := by
  refine le_trans ?_ (actionVariance_ge hN hs hB β)
  have h3 : ∀ μ : Fin 4, (N μ : ℝ) / 3 ≤ ((N μ / 2 : ℕ) : ℝ) := fun μ ↦ by
    have h2 := hN μ
    have h4 : N μ ≤ 3 * (N μ / 2) := by omega
    have h5 : (N μ : ℝ) ≤ 3 * ((N μ / 2 : ℕ) : ℝ) := by exact_mod_cast h4
    linarith
  have h6 : ∏ μ : Fin 4, (N μ : ℝ) / 3 ≤ ∏ μ : Fin 4, ((N μ / 2 : ℕ) : ℝ) :=
    Finset.prod_le_prod₀ (fun μ _ ↦ by positivity) (fun μ _ ↦ h3 μ)
  have h7 : ∏ μ : Fin 4, (N μ : ℝ) / 3 = (∏ μ : Fin 4, (N μ : ℝ)) / 81 := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have h1 : (∏ μ : Fin 4, (N μ : ℝ)) / 81 ≤ ((∏ μ : Fin 4, (N μ / 2) : ℕ) : ℝ) := by
    rw [Nat.cast_prod, ← h7]
    exact h6
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (haarVar_nonneg s)

end Floor

end

end Aperanton.ActionVarianceFloor4D
