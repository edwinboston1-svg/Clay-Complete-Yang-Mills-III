/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.CancellationOfTheFourArcSquareAgainstThePinnedWilsonContact4D
import Aperanton.ActionVarianceFloor4D
import Aperanton.RegionConditionalExpectation4D
import Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
import Aperanton.HaarVarPositive4D

/-!
# Variance inside a Wilson arc with prescribed cuts

Freeze the exterior before testing the Wilson action. Simultaneous Haar
resets of two links give orthogonal tests on separated plaquettes. There
are at least N⁴ such tests supported in the open slab for N ≥ 4. The
unscaled action changes there by exactly the change in the plaquette sum.
Consequently the conditional variance V of the scaled arc satisfies

    V ≥ t² N⁴ exp(−96 t) Var_Haar(χ)

for every pair of cuts. Write f for its conditional mean. At zero endpoint
field, put p = u f² and x = u (f² + V). On 2p + x² > a the signed excess
is positive precisely for D < f² / (f² + V), where D is the density shift.

With the common multiplier l from the joint quadratic test, keep both the
original clipping and the original pinned square. For m = min V the signed
term E[(1 − l) D u m] has magnitude at most a/2. Indeed E[D] = 0 and
0 ≤ l u m ≤ √a. Center the latter at √a/2 before using E[D²] ≤ a.
The remaining tail compares (1 − D) f² with D (V − m) under one multiplier.
-/

namespace Aperanton.WilsonCutVariance

open Filter Set Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PlaquetteFourthCumulant4D Aperanton.ActionVarianceFloor4D
open Aperanton.RegionConditionalExpectation4D
open Aperanton.PlaquetteSliceCumulant4D (LinkIn linkIn_first first_or_fourth_not_linkIn
  plaquetteHolonomy4D_linkMul_first plaquetteHolonomy4D_linkMul_fourth integral_comp_linkMul)

noncomputable section

variable {G : Type*} {N : Fin 4 → ℕ} (P : Link4D N → Prop) [DecidablePred P] (W : Link4D N → G)

/-- Keep the links in the region and set the exterior to the prescribed values. -/
def fixedField (U : Link4D N → G) := patchLinks P (fun e ↦ U e.1) W

local notation "π₀" => fixedField P W

theorem continuous_fixedField [TopologicalSpace G] : Continuous (π₀) :=
  (continuous_patchLinks_left P W).comp (continuous_pi fun e ↦ continuous_apply e.1)

private theorem fixed_translate [Group G] {ℓ : Link4D N} (h : P ℓ) (c : G) (U : Link4D N → G) :
    π₀ (linkMul ℓ c U) = linkMul ℓ c (π₀ U) := by
  funext e
  by_cases he : e = ℓ
  · subst e
    simp only [fixedField, linkMul_self, patchLinks_of_mem P _ _ h]
  · rw [linkMul_of_ne ℓ c _ he]
    by_cases hP : P e
    · simp only [fixedField, patchLinks_of_mem P _ _ hP, linkMul_of_ne ℓ c _ he]
    · simp only [fixedField, patchLinks_of_not_mem P _ _ hP]

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [∀ μ, NeZero (N μ)]

local notation "Ω" => (Link4D N → G)
local notation "μ₀" => linkHaar4D G N

private theorem fixed_haar (p : Plaquette4D N)
    (ℓ : Link4D N) (hℓ : P ℓ) (φ : G → G → G) (hφc : Continuous (fun q : G × G ↦ φ q.1 q.2))
    (hφ : ∀ (c : G) (U : Ω),
      plaquetteHolonomy4D (linkMul ℓ c U) p = φ c (plaquetteHolonomy4D U p))
    {f : G → ℝ} (hf : Continuous f)
    (hφint : ∀ h : G, ∫ c : G, f (φ c h) ∂(probHaar G) = ∫ g : G, f g ∂(probHaar G))
    {K : Ω → ℝ} (hK : Continuous K)
    (hinv : ∀ (c : G) (U : Ω), K (linkMul ℓ c U) = K U) :
    ∫ U : Ω, f (plaquetteHolonomy4D (π₀ U) p) * K (π₀ U) ∂μ₀ =
      (∫ g : G, f g ∂(probHaar G)) * ∫ U : Ω, K (π₀ U) ∂μ₀ := by
  have hhol := (continuous_plaquetteHolonomy4D G p).comp (continuous_fixedField P W)
  have hK := hK.comp (continuous_fixedField P W)
  have hA : ∀ c : G,
      ∫ U : Ω, f (φ c (plaquetteHolonomy4D (π₀ U) p)) * K (π₀ U) ∂μ₀ =
        ∫ U : Ω, f (plaquetteHolonomy4D (π₀ U) p) * K (π₀ U) ∂μ₀ := fun c ↦ by
    have h := integral_comp_linkMul ℓ c
      (F := fun U : Ω ↦ f (plaquetteHolonomy4D (π₀ U) p) * K (π₀ U)) ((hf.comp hhol).mul hK)
    simp only [fixed_translate P W hℓ, hφ, hinv] at h
    exact h
  have hF : Continuous (fun q : G × Ω ↦
      f (φ q.1 (plaquetteHolonomy4D (π₀ q.2) p)) * K (π₀ q.2)) :=
    (hf.comp (hφc.comp (continuous_fst.prodMk (hhol.comp continuous_snd)))).mul
      (hK.comp continuous_snd)
  have hint : Integrable
      (Function.uncurry fun (c : G) (U : Ω) ↦
        f (φ c (plaquetteHolonomy4D (π₀ U) p)) * K (π₀ U))
      ((probHaar G).prod (μ₀)) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap := integral_integral_swap hint
  simp_rw [hA] at hswap
  rw [integral_const, probReal_univ, one_smul] at hswap
  rw [hswap]
  have h2 : ∀ U : Ω,
      ∫ c : G, f (φ c (plaquetteHolonomy4D (π₀ U) p)) * K (π₀ U) ∂(probHaar G) =
        (∫ g : G, f g ∂(probHaar G)) * K (π₀ U) := fun U ↦ by
    rw [integral_mul_const, hφint]
  simp_rw [h2]
  rw [integral_const_mul]

private theorem fixed_first (p : Plaquette4D N) (h : P (firstLink p))
    (hp : 1 < N p.2.1.2) {f : G → ℝ} (hf : Continuous f)
    {K : Ω → ℝ} (hK : Continuous K)
    (hi : ∀ c U, K (linkMul (firstLink p) c U) = K U) :
    ∫ U : Ω, f (plaquetteHolonomy4D (π₀ U) p) * K (π₀ U) ∂μ₀ =
      (∫ g : G, f g ∂(probHaar G)) * ∫ U : Ω, K (π₀ U) ∂μ₀ :=
  fixed_haar P W p (firstLink p) h (fun c u ↦ c * u) (continuous_fst.mul continuous_snd)
    (plaquetteHolonomy4D_linkMul_first p hp) hf
    (fun u ↦ integral_mul_right_eq_self (fun x : G ↦ f x) u) hK hi

private theorem fixed_center (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ}
    (hs : Continuous s) (p : Plaquette4D N) (h : P (firstLink p) ∧ P (fourthLink p))
    {ℓ : Link4D N} (hℓ : ℓ = firstLink p ∨ ℓ = fourthLink p)
    {K : Ω → ℝ} (hK : Continuous K) (hi : ∀ c U, K (linkMul ℓ c U) = K U) :
    ∫ U : Ω, tDev s p (π₀ U) * K (π₀ U) ∂μ₀ = 0 := by
  let f := fun g ↦ s g - ∫ x : G, s x ∂(probHaar G)
  have hf : Continuous f := hs.sub continuous_const
  have h0 : (∫ g : G, f g ∂(probHaar G)) * (∫ U : Ω, K (π₀ U) ∂μ₀) = 0 := by
    rw [show (∫ g : G, f g ∂(probHaar G)) = 0 from integral_sub_haarMean hs, zero_mul]
  refine Eq.trans ?_ h0
  rcases hℓ with rfl | rfl
  · exact fixed_first P W p h.1 (hN _) hf hK hi
  · exact fixed_haar P W p (fourthLink p) h.2 (fun c u ↦ u * c⁻¹)
      (continuous_snd.mul continuous_fst.inv) (plaquetteHolonomy4D_linkMul_fourth p (hN _)) hf
      (fun u ↦ (integral_inv_eq_self (fun c : G ↦ f (u * c)) (probHaar G)).trans
        (integral_mul_left_eq_self (fun x : G ↦ f x) u)) hK hi

private theorem fixed_pair (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) (p : Plaquette4D N) (m : ℝ)
    (hfree : P (firstLink p) ∧ P (fourthLink p)) :
    ∫ U : Ω, tDev s p (π₀ U) * ((plaqSum s (π₀ U) - m) * resetW s β p (π₀ U)) ∂μ₀ =
      haarVar s * (∫ U : Ω, resetW s β p (π₀ U) ∂μ₀) := by
  have hF := continuous_fixedField P W
  have hW := continuous_resetW hs β p
  have ht := continuous_tDev hs p
  have hq : ∀ q : Plaquette4D N, Continuous fun U : Ω ↦
      s (plaquetteHolonomy4D U q) * resetW s β p U := fun q ↦
    (hs.comp (continuous_plaquetteHolonomy4D G q)).mul hW
  have hexp : (fun U : Ω ↦ tDev s p (π₀ U) * ((plaqSum s (π₀ U) - m) * resetW s β p (π₀ U))) =
      fun U ↦ (∑ q : Plaquette4D N,
        tDev s p (π₀ U) * (s (plaquetteHolonomy4D (π₀ U) q) * resetW s β p (π₀ U))) -
        m * (tDev s p (π₀ U) * resetW s β p (π₀ U)) := by
    funext U
    unfold plaqSum
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hi3 : ∀ q ∈ (Finset.univ : Finset (Plaquette4D N)), Integrable
      (fun U : Ω ↦ tDev s p (π₀ U) * (s (plaquetteHolonomy4D (π₀ U) q) * resetW s β p (π₀ U)))
      μ₀ := fun q _ ↦ integrable_continuous_linkHaar4D G ((ht.mul (hq q)).comp hF)
  have hi1 : Integrable (fun U : Ω ↦
      ∑ q : Plaquette4D N,
        tDev s p (π₀ U) * (s (plaquetteHolonomy4D (π₀ U) q) * resetW s β p (π₀ U)))
      μ₀ := integrable_finsetSum _ hi3
  have hi2 : Integrable (fun U : Ω ↦ m * (tDev s p (π₀ U) * resetW s β p (π₀ U)))
      μ₀ := (integrable_continuous_linkHaar4D G ((ht.mul hW).comp hF)).const_mul m
  rw [hexp, integral_sub hi1 hi2, integral_finsetSum _ hi3, integral_const_mul,
    fixed_center P W hN hs p hfree (ℓ := firstLink p) (Or.inl rfl) hW
      (fun c U ↦ resetW_linkMul_of_mem s β p (Or.inl rfl) c U), mul_zero, sub_zero]
  rw [Finset.sum_eq_single p]
  · have h := fixed_first P W p hfree.1 (hN _)
      (f := fun g ↦ (s g - ∫ h : G, s h ∂(probHaar G)) * s g)
      ((hs.sub continuous_const).mul hs) hW
      (fun c U ↦ resetW_linkMul_of_mem s β p (Or.inl rfl) c U)
    rw [integral_centred_mul_self hs] at h
    refine Eq.trans ?_ h
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change tDev s p (π₀ U) * (s (plaquetteHolonomy4D (π₀ U) p) * resetW s β p (π₀ U)) =
      (s (plaquetteHolonomy4D (π₀ U) p) - ∫ h : G, s h ∂(probHaar G)) *
        s (plaquetteHolonomy4D (π₀ U) p) *
        resetW s β p (π₀ U)
    unfold tDev
    ring
  · intro q _ hqp
    rcases first_or_fourth_not_linkIn hN (Ne.symm hqp) with h1 | h4
    · exact fixed_center P W hN hs p hfree (ℓ := firstLink p) (Or.inl rfl) (hq q) fun c U ↦ by
        rw [plaquetteHolonomy4D_linkMul_of_not_linkIn h1,
          resetW_linkMul_of_mem s β p (Or.inl rfl)]
    · exact fixed_center P W hN hs p hfree (ℓ := fourthLink p) (Or.inr rfl) (hq q) fun c U ↦ by
        rw [plaquetteHolonomy4D_linkMul_of_not_linkIn h4,
          resetW_linkMul_of_mem s β p (Or.inr rfl)]
  · intro h
    exact absurd (Finset.mem_univ p) h

open WeightedGramBlocks in
/-- Bessel's estimate on the sum of the tests. Each diagonal entry is
at most a common factor times its pairing with the observable. -/
private theorem sum_tests {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] {a : ι → X → ℝ} {f : X → ℝ}
    (ha : ∀ i, Continuous (a i)) (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ i, ∫ x, a i x * a i x ∂μ ≤ c * ∫ x, a i x * f x ∂μ)
    (ho : ∀ i j, i ≠ j → ∫ x, a i x * a j x ∂μ = 0) :
    (∑ i, ∫ x, a i x * f x ∂μ) ≤ c * ∫ x, f x * f x ∂μ := by
  let u : ι → ℝ := fun _ ↦ 1
  have hgram : u ⬝ᵥ WeightedGramBlocks.gram μ a *ᵥ u ≤ c * (u ⬝ᵥ pr μ a f) := by
    simp only [dotProduct, mulVec, WeightedGramBlocks.gram, pr, u, one_mul, mul_one]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ ho i j hj.symm)
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    exact hd i
  have hcs := integral_mul_sq_le μ (continuous_comb a ha u) hf
  rw [← dot_pr μ a ha hf u, ← gram_dot μ a ha u u] at hcs
  have h0 : 0 ≤ ∫ x, f x * f x ∂μ := integral_nonneg fun _ ↦ mul_self_nonneg _
  have h := hcs.trans (mul_le_mul_of_nonneg_right hgram h0)
  simp only [dotProduct, pr, u, one_mul] at h
  by_cases hp : 0 < ∑ i, ∫ x, a i x * f x ∂μ
  · apply le_of_mul_le_mul_left _ hp
    rw [← sq, mul_left_comm, ← mul_assoc]
    exact h
  · exact (le_of_not_gt hp).trans (mul_nonneg hc h0)

/-- The Wilson floor under full Haar integration of the field with fixed exterior. -/
theorem fixed_sq_ge (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ}
    (hs : Continuous s) {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (β : ℝ) {ι : Type*} [Fintype ι]
    (D : ι → Plaquette4D N)
    (hsep : ∀ i j, i ≠ j → ∀ q : Plaquette4D N, LinkIn (firstLink (D i)) q →
      ¬ LinkIn (firstLink (D j)) q ∧ ¬ LinkIn (fourthLink (D j)) q) (m : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] (W : Ω)
    (hfree : ∀ i, P (firstLink (D i)) ∧ P (fourthLink (D i))) :
    (Fintype.card ι : ℝ) * Real.exp (-(48 * B * |β|)) * haarVar s ≤
      (∫ U : Ω, wilsonBoltzmann4D s β (fixedField P W U) *
        (plaqSum s (fixedField P W U) - m) ^ 2 ∂μ₀) /
      (∫ U : Ω, wilsonBoltzmann4D s β (fixedField P W U) ∂μ₀) := by
  let V := fixedField P W
  have hV : Continuous V := continuous_fixedField P W
  let Z := ∫ U : Ω, wilsonBoltzmann4D s β (V U) ∂μ₀
  have hw : Continuous (fun U ↦ wilsonBoltzmann4D s β (V U)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hV
  have hZ : 0 < Z := by
    obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw.continuousOn
    have h := integral_mono (μ := μ₀) (integrable_const (wilsonBoltzmann4D s β (V u)))
      (integrable_continuous_linkHaar4D G hw) (fun U ↦ hu (Set.mem_univ U))
    rw [integral_const, probReal_univ, one_smul] at h
    exact (wilsonBoltzmann4D_pos s β (V u)).trans_le h
  let c := Real.exp (24 * B * |β|)
  have hc : 0 < c := Real.exp_pos _
  let J := fun i ↦ ∫ U : Ω, resetW s β (D i) (V U) ∂μ₀
  have hJ (i : ι) : Z ≤ c * J i := by
    unfold J
    rw [← integral_const_mul]
    exact integral_mono (integrable_continuous_linkHaar4D G hw)
      ((integrable_continuous_linkHaar4D G ((continuous_resetW hs β (D i)).comp hV)).const_mul _)
      (fun U ↦ (wilsonBoltzmann4D_resetPair_le hB β (D i) (V U)).2)
  let a : ι → Ω → ℝ := fun i U ↦ tDev s (D i) (V U) * ratioW s β (D i) (V U) * halfW s β (V U)
  let f := fun U ↦ (plaqSum s (V U) - m) * halfW s β (V U)
  have ha (i : ι) : Continuous (a i) :=
    (((continuous_tDev hs (D i)).mul (continuous_ratioW hs β (D i))).mul
      (continuous_halfW hs β)).comp hV
  have hf : Continuous f :=
    (((continuous_plaqSum hs).sub continuous_const).mul (continuous_halfW hs β)).comp hV
  have hp (i : ι) : ∫ U, a i U * f U ∂μ₀ = haarVar s * J i := by
    refine Eq.trans ?_ (fixed_pair P W hN hs β (D i) m (hfree i))
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only [a, f, V]
    rw [resetW_eq, ← halfW_mul_self]
    ring
  have hd (i : ι) : ∫ U, a i U * a i U ∂μ₀ ≤ c * ∫ U, a i U * f U ∂μ₀ := by
    let g := fun U ↦ tDev s (D i) (V U) ^ 2 * resetW s β (D i) (V U)
    have hg : Continuous g :=
      (((continuous_tDev hs (D i)).pow 2).mul (continuous_resetW hs β (D i))).comp hV
    have he : (∫ U, g U ∂μ₀) = haarVar s * J i :=
      fixed_first P W (D i) (hfree i).1 (hN _)
        (f := fun u ↦ (s u - ∫ v : G, s v ∂(probHaar G)) ^ 2)
        ((hs.sub continuous_const).pow 2) (continuous_resetW hs β (D i))
        (fun d U ↦ resetW_linkMul_of_mem s β (D i) (Or.inl rfl) d U)
    rw [hp, ← he, ← integral_const_mul]
    refine integral_mono (integrable_continuous_linkHaar4D G ((ha i).mul (ha i)))
      ((integrable_continuous_linkHaar4D G hg).const_mul _) fun U ↦ ?_
    have hn : 0 ≤ g U := mul_nonneg (sq_nonneg _) (resetW_pos s β (D i) (V U)).le
    calc a i U * a i U = ratioW s β (D i) (V U) * g U := by
            dsimp only [a, g]
            rw [resetW_eq, ← halfW_mul_self]
            ring
      _ ≤ c * g U := mul_le_mul_of_nonneg_right (ratioW_le hB β (D i) (V U)) hn
  have ho (i j : ι) (hij : i ≠ j) : ∫ U, a i U * a j U ∂μ₀ = 0 := by
    have hnot : ¬ LinkIn (firstLink (D i)) (D j) := fun h ↦
      (hsep i j hij (D j) h).1 (linkIn_first (D j))
    let K := fun U ↦ resetW s β (D i) U * (tDev s (D j) U * ratioW s β (D j) U)
    have hK : Continuous K := (continuous_resetW hs β (D i)).mul
      ((continuous_tDev hs (D j)).mul (continuous_ratioW hs β (D j)))
    have hi : ∀ d U, K (linkMul (firstLink (D i)) d U) = K U := by
      intro d U
      dsimp only [K]
      rw [resetW_linkMul_of_mem s β (D i) (Or.inl rfl), tDev_linkMul_of_not_linkIn s hnot,
        ratioW_linkMul_of_sep s β (D j) (firstLink (D i)) (hsep i j hij)]
    refine Eq.trans ?_ (fixed_center P W hN hs (D i) (hfree i)
      (ℓ := firstLink (D i)) (Or.inl rfl) hK hi)
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only [a, K, V]
    rw [resetW_eq, ← halfW_mul_self]
    ring
  have hb := sum_tests μ₀ ha hf hc.le hd ho
  have hl : (Fintype.card ι : ℝ) * (haarVar s * Z) ≤
      c * (∑ i, ∫ U, a i U * f U ∂μ₀) := by
    have e : (Fintype.card ι : ℝ) * (haarVar s * Z) = ∑ _ : ι, haarVar s * Z := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [e, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hp, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (hJ i) (haarVar_nonneg s)
  have hff : (∫ U, f U * f U ∂μ₀) =
      ∫ U, wilsonBoltzmann4D s β (V U) * (plaqSum s (V U) - m) ^ 2 ∂μ₀ := by
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only [f]
    rw [← halfW_mul_self]
    ring
  rw [hff] at hb
  have he : Real.exp (-(48 * B * |β|)) = (c * c)⁻¹ := by
    unfold c
    rw [Real.exp_neg, ← Real.exp_add]
    congr 2
    ring
  rw [he, le_div_iff₀ hZ]
  have hh := hl.trans (mul_le_mul_of_nonneg_left hb hc.le)
  rw [← mul_assoc c c] at hh
  have hm := (div_le_iff₀' (mul_pos hc hc)).mpr hh
  refine le_of_eq_of_le ?_ hm
  rw [div_eq_mul_inv]
  ring

end

end Aperanton.WilsonCutVariance

namespace Aperanton.WilsonCutVariance
open Aperanton.LatticeGaugeModel4D Aperanton.SlabTwoSliceReduction4D
open Aperanton.TraceRung (slice4)
open Aperanton.ActionVarianceFloor4D
open Aperanton.PlaquetteSliceCumulant4D (LinkIn)
noncomputable section
set_option autoImplicit false
variable (N : ℕ) [NeZero N]
local notation "M" => slice4 N
local notation "H" => (2 * N)
local notation "P" => cons4 H M

omit [NeZero N] in
/-- Use all even spatial coordinates and the times 2, 4, …, 2⌊N/4⌋.
Both links used in a reset lie strictly inside the slab. -/
theorem slab_packing (hn : 4 ≤ N) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → Plaquette4D P),
      (N : ℝ) ^ 4 ≤ (Fintype.card ι : ℝ) ∧
      (∀ i, slabInterior (0 : ZMod H) N (firstLink (p i))) ∧
      (∀ i, slabInterior (0 : ZMod H) N (fourthLink (p i))) ∧
      (∀ i j, i ≠ j → ∀ q : Plaquette4D P, LinkIn (firstLink (p i)) q →
        ¬ LinkIn (firstLink (p j)) q ∧ ¬ LinkIn (fourthLink (p j)) q) := by
  let I := Fin (N / 4) × (Fin 3 → Fin (2 * N))
  let b : I → (μ : Fin 4) → Fin (P μ / 2) := fun i ↦
    @Fin.cons 3 (fun μ ↦ Fin (P μ / 2))
      ⟨i.1.val + 1, by change i.1.val + 1 < 2 * N / 2; omega⟩
      (fun a ↦ ⟨(i.2 a).val, by change (i.2 a).val < 4 * N / 2; omega⟩)
  have inj : Function.Injective b := by
    intro i j h
    apply Prod.ext
    · have he : i.1.val + 1 = j.1.val + 1 := congrArg Fin.val (congrFun h 0)
      exact Fin.ext (Nat.succ.inj he)
    · funext a
      have he := congrArg Fin.val (congrFun h a.succ)
      exact Fin.ext he
  refine ⟨I, inferInstance, fun i ↦ evenPlaq P (b i), ?_, ?_, ?_, ?_⟩
  · rw [← Nat.cast_pow]
    apply Nat.cast_le.mpr
    simp only [I, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    calc
      N ^ 4 = N * N ^ 3 := by ring
      _ ≤ 8 * (N / 4) * N ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = N / 4 * (2 * N) ^ 3 := by ring
  · intro i
    refine Or.inl ⟨rfl, 2 * (i.1.val + 1), by omega, ?_⟩
    rw [zero_add]
    rfl
  · intro i
    refine Or.inr ⟨show (1 : Fin 4) ≠ 0 by decide, 2 * i.1.val + 1, by omega, ?_⟩
    change ((2 * (i.1.val + 1) : ℕ) : ZMod H) = _
    push_cast
    ring
  · exact fun i j hij ↦ evenPlaq_separated P (b i) (b j) (inj.ne hij)

end
end Aperanton.WilsonCutVariance

namespace Aperanton.WilsonCutVariance
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.SlabTwoSliceReduction4D Aperanton.WilsonPinnedArcs
open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
open Aperanton.TraceRung (slice4)
open private arc_loc_at separate from
  Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D
open Finset
noncomputable section
set_option autoImplicit false
local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "χ" => charPlaq G R
variable (N : ℕ) [NeZero N]
local notation "M" => slice4 N
local notation "H" => (2 * N)
local notation "P" => cons4 H M

/-- The two short-circle arcs recover the Wilson action up to a constant. -/
theorem arc_sum (t c : ℝ) (U : Link4D P → G) :
    arc N t c H 0 U + arc N t c H 1 U =
      t * Klitys.plaqSum χ U + (t * ((2 : ℝ) + 1) * (Fintype.card (Plaquette4D P) : ℝ) -
        2 * c) := by
  have hz := sum_zmod_eq_sum_range H (fun i ↦ lay G R t H M i U)
  have hs := sum_range_add (fun j : ℕ ↦ lay G R t H M (j : ZMod H) U) N N
  rw [← two_mul] at hs
  rw [sum_lay G R t U, sum_plaqW G R t U, hs] at hz
  simp only [arc, zero_mul, Nat.cast_zero, zero_add, one_mul, Nat.cast_add, Nat.cast_ofNat]
    at hz ⊢
  linear_combination -hz

/-- Subtracting the Wilson action leaves the negative opposite arc plus a constant.
Both cuts belong to the exterior of the open slab. -/
theorem arc_diff_exterior (t c : ℝ) (U V : Link4D P → G)
    (hf : ∀ e, ¬ slabInterior (0 : ZMod H) N e → U e = V e) :
    arc N t c H 0 U - t * Klitys.plaqSum χ U =
      arc N t c H 0 V - t * Klitys.plaqSum χ V := by
  have ho : arc N t c H 1 U = arc N t c H 1 V := by
    apply arc_loc_at
    intro e he
    apply hf
    simpa only [zero_mul, Nat.cast_zero] using
      separate N H 1 0 le_rfl (by omega) (by decide) e he
  linear_combination arc_sum N t c U - arc_sum N t c V - ho

end
end Aperanton.WilsonCutVariance

namespace Aperanton.WilsonCutVariance

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.RegionConditionalExpectation4D Aperanton.ActionVarianceFloor4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
  (condLaw integral_condLaw isProbabilityMeasure_condLaw)
open Aperanton.Klitys (plaqSum)
open Aperanton.PlaquetteSliceCumulant4D (LinkIn)
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.WilsonPinnedArcs Aperanton.WilsonArcBalance
open Aperanton.TraceRung (slice4)
open Aperanton.SlabTwoSliceReduction4D
open Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D (cuts)
open Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D (half_side)
open Aperanton.WilsonSmallSlope (factor)
open private arc_ct from
  Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D

noncomputable section
set_option autoImplicit false

section Region

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [T2Space G] in
private theorem patch_integral (P : Link4D N → Prop) [DecidablePred P]
    (W : Link4D N → G) (F : (Link4D N → G) → ℝ) :
    (∫ U : Link4D N → G, F (patchLinks P (fun e ↦ U e.1) W) ∂linkHaar4D G N) =
      ∫ u : Subtype P → G, F (patchLinks P u W) ∂regionHaar G N P := by
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D N ↦ G) P
  let μ := regionHaar G N P
  let ν : Measure ({e : Link4D N // ¬ P e} → G) := Measure.pi (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hp : MeasurePreserving me (linkHaar4D G N) (μ.prod ν) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D N ↦ probHaar G) P
  let f (z : (Subtype P → G) × ({e : Link4D N // ¬ P e} → G)) := F (patchLinks P z.1 W)
  change (∫ U, f (me U) ∂linkHaar4D G N) = _
  rw [hp.integral_comp']
  unfold f
  rw [integral_fun_fst (fun u ↦ F (patchLinks P u W)), probReal_univ, one_smul]

omit [T2Space G] in
private theorem patch_mean (s : G → ℝ) (t : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (W : Link4D N → G) (F : (Link4D N → G) → ℝ) :
    (∫ U : Link4D N → G, wilsonBoltzmann4D s t (patchLinks P (fun e ↦ U e.1) W) *
        F (patchLinks P (fun e ↦ U e.1) W) ∂linkHaar4D G N) /
      (∫ U : Link4D N → G, wilsonBoltzmann4D s t (patchLinks P (fun e ↦ U e.1) W)
        ∂linkHaar4D G N) = regionCondExpect G s t P F W := by
  rw [patch_integral P W (fun U ↦ wilsonBoltzmann4D s t U * F U),
    patch_integral P W (wilsonBoltzmann4D s t)]
  rfl

private theorem patch_center {s : G → ℝ} (hs : Continuous s) (t : ℝ) (P : Link4D N → Prop)
    [DecidablePred P] (W : Link4D N → G) {F : (Link4D N → G) → ℝ} (hf : Continuous F) :
    regionCondExpect G s t P (fun U ↦ (F U - regionCondExpect G s t P F W) ^ 2) W =
      regionCondExpect G s t P (fun U ↦ F U ^ 2) W - regionCondExpect G s t P F W ^ 2 := by
  have := isProbabilityMeasure_condLaw hs t P W
  let μ := condLaw G s t P W
  let f := fun u : Subtype P → G ↦ F (patchLinks P u W)
  let m := regionCondExpect G s t P F W
  have h0 : Continuous f := hf.comp (continuous_patchLinks_left P W)
  have h1 : Integrable f μ :=
    h0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun u ↦ f u ^ 2) μ :=
    (h0.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : ∫ u, f u ∂μ = m := integral_condLaw G s t P F W
  rw [← integral_condLaw, ← integral_condLaw G s t P (fun U ↦ F U ^ 2)]
  change (∫ u, (f u - m) ^ 2 ∂μ) = (∫ u, f u ^ 2 ∂μ) - m ^ 2
  simp_rw [show ∀ u, (f u - m) ^ 2 = f u ^ 2 - 2 * m * f u + m ^ 2 by intro u; ring]
  have h3 : Integrable (fun u ↦ 2 * m * f u) μ := h1.const_mul _
  have h4 : Integrable (fun u ↦ f u ^ 2 - 2 * m * f u) μ := h2.sub h3
  rw [integral_add h4 (integrable_const (m ^ 2)), integral_sub h2 h3, integral_const_mul, hm,
    integral_const, probReal_univ, one_smul]
  ring

/-- At a fixed exterior an observable that differs from the scaled action
only there has exactly the same centered fluctuations as that action. -/
theorem conditional_variance_eq {s : G → ℝ} (hs : Continuous s)
    {t : ℝ} (ht : 0 < t) (P : Link4D N → Prop) [DecidablePred P]
    (W : Link4D N → G) {F : (Link4D N → G) → ℝ} (hf : Continuous F)
    (hx : ∀ U, (∀ e, ¬ P e → U e = W e) →
      F U - t * plaqSum s U = F W - t * plaqSum s W) :
    ∃ m : ℝ, regionCondExpect G s t P (fun U ↦ F U ^ 2) W -
        regionCondExpect G s t P F W ^ 2 =
      t ^ 2 * regionCondExpect G s t P (fun U ↦ (plaqSum s U - m) ^ 2) W := by
  let b := F W - t * plaqSum s W
  let m := (regionCondExpect G s t P F W - b) / t
  refine ⟨m, ?_⟩
  rw [← patch_center hs t P W hf, ← integral_condLaw,
    ← integral_condLaw G s t P (fun U ↦ (plaqSum s U - m) ^ 2), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  have hu : F (patchLinks P u W) - t * plaqSum s (patchLinks P u W) = b :=
    hx _ (fun _ he ↦ patchLinks_of_not_mem P u W he)
  have he : F (patchLinks P u W) - regionCondExpect G s t P F W =
      t * (plaqSum s (patchLinks P u W) - m) := by
    rw [mul_sub, show t * m = regionCondExpect G s t P F W - b from mul_div_cancel₀ _ ht.ne']
    linarith only [hu]
  dsimp only
  rw [he, mul_pow]

/-- Inside any region containing the two reset links of each selected
plaquette, the estimate is uniform in *all* the fixed exterior links. -/
theorem region_floor (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ} (hs : Continuous s)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b) (t : ℝ) {ι : Type*} [Fintype ι]
    (D : ι → Plaquette4D N)
    (hsep : ∀ i j, i ≠ j → ∀ q : Plaquette4D N, LinkIn (firstLink (D i)) q →
      ¬ LinkIn (firstLink (D j)) q ∧ ¬ LinkIn (fourthLink (D j)) q)
    (P : Link4D N → Prop) [DecidablePred P] (W : Link4D N → G)
    (hfree : ∀ i, P (firstLink (D i)) ∧ P (fourthLink (D i))) (m : ℝ) :
    (Fintype.card ι : ℝ) * Real.exp (-(48 * b * |t|)) * haarVar s ≤
      regionCondExpect G s t P (fun U ↦ (plaqSum s U - m) ^ 2) W := by
  rw [← patch_mean]
  exact fixed_sq_ge hN hs hb t D hsep m P W hfree

end Region

local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "χ" => charPlaq G R
local notation "A" => swapDefect4D G χ
local notation "E" => ymExpect4D G χ
variable (N : ℕ) [NeZero N]
local notation "M" => slice4 N
local notation "H" => (2 * N)
local notation "P" => cons4 H M
local notation "Ω" => (Link4D P → G)
local notation "Ξ" => (Link3D M → G)

/-- A lower bound independent of the cut values. -/
def reserve (t : ℝ) := t ^ 2 * ((N : ℝ) ^ 4 * Real.exp (-(96 * t)) * haarVar χ)

theorem reserve_pos {t : ℝ} (ht : 0 < t) : 0 < reserve N t := by
  have hv : 0 < haarVar χ := HaarVarPositive4D.haarVar_wilsonPlaq_pos su2GaugeCarrier
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  unfold reserve
  positivity

/-- Conditional variance of the actual arc at the two specified cuts. -/
def arcVar (t c : ℝ) (x y : Ξ) :=
  slabTwoSliceFn G χ t (0 : ZMod H) N (fun U ↦ arc N t c H 0 U ^ 2) x y -
    face N t c x y ^ 2

/-- The bound holds at each pair of slice configurations, without a
probability exception and without restrictions on the centering. -/
theorem arc_variance_floor (hn : 4 ≤ N) {t : ℝ} (ht : 0 < t) (c : ℝ) (x y : Ξ) :
    reserve N t ≤ arcVar N t c x y := by
  have hs := continuous_charPlaq G R
  let I := slabInterior (Ms := M) (0 : ZMod H) N
  let W := twoSliceConfig G (0 : ZMod H) (0 + (N : ZMod H)) x y
  obtain ⟨m, hm⟩ := conditional_variance_eq hs ht I W (arc_ct N t c H 0)
    (fun U ↦ arc_diff_exterior N t c U W)
  obtain ⟨ι, hι, D, hcard, hi, hj, hsep⟩ := slab_packing N hn
  have hside : ∀ μ : Fin 4, 2 ≤ P μ := by
    rw [← CentreFluxSlab4D.boxHalf4D_two_mul_eq_cons4 N]
    exact half_side N
  have hv := region_floor hside hs (abs_charPlaq_le_dim G R) t D hsep I W
    (fun i ↦ ⟨hi i, hj i⟩) m
  rw [abs_of_pos ht] at hv
  norm_num at hv
  unfold arcVar face slabTwoSliceFn
  rw [hm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hv) (sq_nonneg t)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)
    (haarVar_nonneg _)

/-- The projected mean and the conditional variance under exactly the
same two boundary values as in the signed comparison. -/
def reading (t : ℝ) (U : Ω) :=
  face N t (centre N t) (cuts M (N - 1) H U).1 (cuts M (N - 1) H U).2

def fluctuation (t : ℝ) (U : Ω) :=
  arcVar N t (centre N t) (cuts M (N - 1) H U).1 (cuts M (N - 1) H U).2

local notation "ø" => (fun _ : Ξ ↦ (0 : ℝ))

theorem energy_zero (t : ℝ) (U : Ω) :
    energy N t ø U = reading N t U ^ 2 := by
  simp only [energy, reading, sub_zero]

theorem contact_eq (t : ℝ) (U : Ω) :
    contactRest N t ø U = reading N t U ^ 2 + fluctuation N t U := by
  rw [contactRest_zero]
  unfold reading fluctuation arcVar
  ring

theorem fluctuation_floor (hn : 4 ≤ N) {t : ℝ} (ht : 0 < t) (U : Ω) :
    reserve N t ≤ fluctuation N t U :=
  arc_variance_floor N hn ht _ _ _

/-- At zero endpoint field the exact support of the positive excess is
the intersection of the joint size test and a conditional mean fraction
test. The latter uses the interacting variance at this pair of cuts. -/
theorem positive_excess_iff (hn : 4 ≤ N) {t a u : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hu : 0 < u) (U : Ω) :
    0 < excess N t ø 0 u a U ↔
      a < 2 * (u * reading N t U ^ 2) +
        (u * (reading N t U ^ 2 + fluctuation N t U)) ^ 2 ∧
      delta N t U < reading N t U ^ 2 / (reading N t U ^ 2 + fluctuation N t U) := by
  have hf := (reserve_pos N ht).trans_le (fluctuation_floor N hn ht U)
  have hm : 0 < reading N t U ^ 2 + fluctuation N t U := by positivity
  let p := u * reading N t U ^ 2
  let x := u * (reading N t U ^ 2 + fluctuation N t U)
  have hv := (share_bounds ha p x).2.1
  have hs : 0 < 1 - share a p x ↔ a < 2 * p + x ^ 2 := by
    rw [sub_pos, lt_iff_le_and_ne, and_iff_right hv, ne_eq, share_one_iff ha, not_le]
  have he : 0 < p - delta N t U * x ↔
      delta N t U < reading N t U ^ 2 / (reading N t U ^ 2 + fluctuation N t U) := by
    rw [sub_pos, lt_div_iff₀ hm]
    unfold p x
    rw [mul_left_comm, mul_lt_mul_iff_right₀ hu]
  rw [excess, portion, charge, energy_zero, contact_eq, sub_zero]
  change 0 < (1 - share a p x) * (p - delta N t U * x) ↔ _
  rw [← hs, ← he, mul_pos_iff]
  exact or_iff_left (fun h ↦ (not_lt_of_ge (sub_nonneg.mpr hv)) h.1)

/-- A positive contribution at positive density shift requires a large
conditional mean even when the seam and the first test both survive. -/
theorem necessary_signal (hn : 4 ≤ N) {t a u : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hu : 0 < u) (U : Ω) (he : 0 < excess N t ø 0 u a U) :
    delta N t U < 1 ∧
    delta N t U * reserve N t < (1 - delta N t U) * reading N t U ^ 2 := by
  have hf := fluctuation_floor N hn ht U
  have hv := (reserve_pos N ht).trans_le hf
  have hh := ((positive_excess_iff N hn ht ha hu U).mp he).2
  have hp : 0 < reading N t U ^ 2 + fluctuation N t U := by positivity
  refine ⟨hh.trans ((div_lt_one hp).mpr (by linarith only [hv])), ?_⟩
  rcases le_or_gt 0 (delta N t U) with h|h
  · have hq := (lt_div_iff₀ hp).mp hh
    linarith only [hq, mul_le_mul_of_nonneg_left hf h]
  · exact (mul_neg_of_neg_of_pos h (reserve_pos N ht)).trans_le
      (mul_nonneg (by linarith only [h]) (sq_nonneg _))

open private read delta_cont response_cont from
  Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D
open private energy_cont charge_ct share_ct density from
  Aperanton.CancellationOfTheFourArcSquareAgainstThePinnedWilsonContact4D
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)

theorem fluctuation_cont (t : ℝ) : Continuous (fluctuation N t) := by
  have e : fluctuation N t = fun U ↦ contactRest N t ø U - energy N t ø U := by
    funext U
    rw [contact_eq, energy_zero, add_sub_cancel_left]
  rw [e]
  have hc := energy_cont N t (h := ø) continuous_const
  exact ((response_cont N t).sub hc).sub hc

/-- Largest constant variance shared by every pair of cuts. -/
theorem common_variance (hn : 4 ≤ N) {t : ℝ} (ht : 0 < t) :
    ∃ W : Ω, reserve N t ≤ fluctuation N t W ∧
      ∀ U, fluctuation N t W ≤ fluctuation N t U := by
  obtain ⟨W, _, hW⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (fluctuation_cont N t).continuousOn
  exact ⟨W, fluctuation_floor N hn ht W, fun U ↦ hW (Set.mem_univ U)⟩

/-- Signed contribution of a common variance m to the tail. The multiplier
is computed from the entire second moment, before removing m. -/
def bulk (t a u m : ℝ) (U : Ω) :=
  (1 - portion N t ø 0 u a U) * delta N t U * (u * m)

private theorem portion_cont (t u : ℝ) {a : ℝ} (ha : 0 < a) :
    Continuous (portion N t ø 0 u a) := by
  have hp : Continuous (fun U ↦ u * energy N t ø U) :=
    continuous_const.mul (energy_cont N t continuous_const)
  exact share_ct hp (charge_ct N t (h := ø) continuous_const 0 u) ha

private theorem bulk_cont (t u m : ℝ) {a : ℝ} (ha : 0 < a) :
    Continuous (bulk N t a u m) :=
  ((continuous_const.sub (portion_cont N t u ha)).mul (delta_cont N t)).mul continuous_const

private theorem portion_cap {t a u m : ℝ} (ha : 0 < a) (hu : 0 ≤ u)
    (hm : 0 ≤ m) (U : Ω) (hv : m ≤ fluctuation N t U) :
    0 ≤ portion N t ø 0 u a U * (u * m) ∧
      portion N t ø 0 u a U * (u * m) ≤ Real.sqrt a := by
  have hx : u * m ≤ charge N t ø 0 u U := by
    rw [charge, contact_eq, sub_zero]
    exact mul_le_mul_of_nonneg_left (hv.trans (le_add_of_nonneg_left (sq_nonneg _))) hu
  have hp : 0 ≤ u * energy N t ø U := by
    rw [energy_zero]
    exact mul_nonneg hu (sq_nonneg _)
  obtain ⟨hl, _, hs, _⟩ := share_bounds ha (u * energy N t ø U) (charge N t ø 0 u U)
  refine ⟨mul_nonneg hl.le (mul_nonneg hu hm),
    (mul_le_mul_of_nonneg_left hx hl.le).trans (Real.le_sqrt_of_sq_le ?_)⟩
  exact (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hl.le) hp)).trans hs

private theorem centered_product {d v l a : ℝ} (ha : 0 < a)
    (h : 0 ≤ l * v ∧ l * v ≤ Real.sqrt a) :
    |4 * ((1 - l) * d * v - (v - Real.sqrt a / 2) * d)| ≤ d ^ 2 + a := by
  have hh := mul_nonneg h.1 (sub_nonneg.mpr h.2)
  have he := Real.sq_sqrt ha.le
  rw [abs_le]
  constructor
  · linarith only [sq_nonneg (d + (Real.sqrt a - 2 * (l * v))), hh, he]
  · linarith only [sq_nonneg (d - (Real.sqrt a - 2 * (l * v))), hh, he]

/-- Even after clipping, removing the entire common part costs at most
a/2 in the signed excess. No upper estimate on the common part enters. -/
theorem signed_bulk_bound {t a u m : ℝ} (ht : 0 < t) (he : A t H = a)
    (ha : 0 < a) (ha' : a ≤ 1 / 80) (hu : 0 ≤ u) (hm : 0 ≤ m)
    (hv : ∀ U, m ≤ fluctuation N t U) :
    |E t P (bulk N t a u m)| ≤ a / 2 := by
  let d : C(Ω, ℝ) := ⟨delta N t, delta_cont N t⟩
  let b : C(Ω, ℝ) := ⟨bulk N t a u m, bulk_cont N t u m ha⟩
  let k : C(Ω, ℝ) := ContinuousMap.const _ a
  let c := u * m - Real.sqrt a / 2
  have hd : read N t H d = 0 := delta_mean N t
  have h2 : read N t H (d ^ 2) ≤ a := density N ht he ha ha'
  have hk : read N t H k = a := ymExpect4D_const G (continuous_charPlaq G R) t P a
  have hmono {f g : C(Ω, ℝ)} (h : ∀ U, f U ≤ g U) : read N t H f ≤ read N t H g :=
    ymExpect4D_mono G (continuous_charPlaq G R) t P f.continuous g.continuous h
  have hpt (U : Ω) : |4 * (b U - c * d U)| ≤ d U ^ 2 + a :=
    centered_product ha (portion_cap N ha hu hm U (hv U))
  have hpos : read N t H ((4 : ℝ) • (b - c • d)) ≤ read N t H (d ^ 2 + k) :=
    hmono fun U ↦ (abs_le.mp (hpt U)).2
  have hneg : read N t H ((-4 : ℝ) • (b - c • d)) ≤ read N t H (d ^ 2 + k) := by
    apply hmono
    intro U
    change (-4 : ℝ) * (b U - c * d U) ≤ d U ^ 2 + a
    linarith only [(abs_le.mp (hpt U)).1]
  simp only [map_smul, map_sub, map_add, smul_eq_mul, hd, hk, mul_zero, sub_zero] at hpos hneg
  change |read N t H b| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hpos, hneg, h2]

/-- The same multiplier and pin as in the original inequality. Only
variation above the common variance enters the signed remainder. -/
def rest (t a u m : ℝ) (U : Ω) :=
  excess N t ø 0 u a U + bulk N t a u m U

theorem rest_eq (t a u m : ℝ) (U : Ω) :
    rest N t a u m U = (1 - portion N t ø 0 u a U) *
      ((1 - delta N t U) * (u * reading N t U ^ 2) -
        delta N t U * (u * (fluctuation N t U - m))) := by
  unfold rest excess bulk charge
  rw [energy_zero, contact_eq]
  ring

private theorem avg_rest {t a u m : ℝ} (ht : 0 < t) (he : A t H = a)
    (ha : 0 < a) (ha' : a ≤ 1 / 80) (hu : 0 ≤ u) (hm : 0 ≤ m)
    (hv : ∀ U, m ≤ fluctuation N t U) :
    4 * E t P (excess N t ø 0 u a) / a ≤ 2 + 4 * E t P (rest N t a u m) / a := by
  have h := (abs_le.mp (signed_bulk_bound N ht he ha ha' hu hm hv)).1
  have hp : Continuous (fun U ↦ u * energy N t ø U) :=
    continuous_const.mul (energy_cont N t continuous_const)
  have hx := charge_ct N t (h := ø) continuous_const 0 u
  have hb : Continuous (excess N t ø 0 u a) :=
    (continuous_const.sub (portion_cont N t u ha)).mul (hp.sub ((delta_cont N t).mul hx))
  unfold rest
  rw [ymExpect4D_add G (continuous_charPlaq G R) t P hb (bulk_cont N t u m ha),
    ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ ha]
  linarith only [h]

/-- The entire minimum of the interacting conditional variance can be
removed from the signed tail at cost two in the weighted inequality. -/
theorem weighted_variation (hn : 4 ≤ N) {t a : ℝ} (ht : 0 < t) (he : A t H = a)
    (ha : 0 < a) (ha' : a ≤ 1 / 80)
    (seq : ℕ → ℝ) {B : Fin 4 → ℕ} [∀ i, NeZero (B i)] {r : ℕ} (e : scaleBox4D r B = P) :
    let u := factor a * a / t ^ 2
    ∃ W : Ω, reserve N t ≤ fluctuation N t W ∧
      (∀ U, fluctuation N t W ≤ fluctuation N t U) ∧
      factor a * (weightedShift N t + slope N t ^ 2 / 2 +
          (overlap N t + surplus N t ø) / t ^ 2) +
        2 * captured seq t B r e (combined N t ø 0 u a) / a ≤
      6 + 4 * E t P (rest N t a u (fluctuation N t W)) / a := by
  intro u
  obtain ⟨W, hw, hv⟩ := common_variance N hn ht
  refine ⟨W, hw, hv, ?_⟩
  have hf := WilsonSmallSlope.factor_pos ha (by linarith only [ha'])
  have hu : 0 ≤ u := by unfold u; positivity
  refine (weighted N ht he ha ha' (h := ø) continuous_const 0 seq e).trans ?_
  have hb := avg_rest N ht he ha ha' hu ((reserve_pos N ht).le.trans hw) hv
  change 4 + 4 * E t P (excess N t ø 0 u a) / a ≤ _
  linarith only [hb]

end
end Aperanton.WilsonCutVariance
