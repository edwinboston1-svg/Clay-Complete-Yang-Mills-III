/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponentOfSU2AtTheScaleOfTheLattice4D

/-!
# A square root of distance in the Green and corner word remainders

Use the explicit lattice Green price and the quadratic remainder estimates for
the displaced continuum kernel. The extra square root in the scaled error is
summable along a dyadic sequence. The two letters and their signs stay in the sum.
-/

namespace Aperanton.WeightedGreenRemainderAndWilsonCornerWords4D

open Filter Topology
open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumO4Restoration4D (CubeFace4D)
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
open Aperanton.LimitOfTheSecondDifferencesOfTheGreenFunctionOfZ4AtLargeDistance4D
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (ax ax_zero normSq_ax)
open Aperanton.GaugeCurvatureDualAndStress4D
  (plaqDualPseudoscalarField plaqStressTensorField)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov)
open Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D
  (normSq_pos_of_infNorm)
open Aperanton.PairOfTwoCornerBilinearsAndTheLatticeProjection4D (cornerFace bilPairCost)
open Aperanton.PairOfTwoWordsOfCornerBilinears4D
open Aperanton.ScaleOfThePairOfTwoWordsOnThePowerWindow4D
  (all_pseudoscalar_pairs all_offdiag_pairs)
open scoped Real

open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D

set_option autoImplicit false
noncomputable section

open Aperanton.HeatKernelOfTheIntegerLineItsDifferencesAndTheirGaussianBounds
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
open Aperanton.EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (offset)

def weight (x : SiteZ4) : ℝ := Real.sqrt (infNormZ4 x : ℝ)

theorem zero_of_sq {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (h : Tendsto (fun x ↦ f x ^ 2) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  refine squeeze_zero_norm' (Eventually.of_forall fun x ↦ ?_) hs
  rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

theorem green_price :
    Tendsto (fun N : ℝ ↦ Real.sqrt N * errN N) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun N : ℝ ↦ Real.sqrt N * (N ^ 5 * Real.exp (-(N/2))))
      atTop (𝓝 0) := by
    apply zero_of_sq
    refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 11).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with N hN
    rw [mul_pow, Real.sq_sqrt hN, mul_pow, pow_two (Real.exp _), ← Real.exp_add,
      show -(N/2) + -(N/2) = -N by ring]
    ring
  have h₂ : Tendsto (fun N : ℝ ↦ Real.sqrt N * N⁻¹) atTop (𝓝 0) := by
    apply zero_of_sq
    refine tendsto_inv_atTop_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
    rw [mul_pow, Real.sq_sqrt hN.le]
    field_simp
  have h₃ : Tendsto (fun N : ℝ ↦ Real.sqrt N * ((48 * Real.log N)^3/N)) atTop (𝓝 0) := by
    apply zero_of_sq
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 6 one_ne_zero).const_mul ((48:ℝ)^6)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
    rw [mul_pow (Real.sqrt N), Real.sq_sqrt hN.le, one_mul, add_zero]
    field_simp
  have h := ((h₁.const_mul (cE ^ 4 / 4)).add (h₂.const_mul (16 * cK ^ 4 + 2 / π ^ 2))).add
    (h₃.const_mul (4 * (cK + cG) ^ 4))
  simp only [mul_zero, add_zero] at h
  refine h.congr fun N ↦ ?_
  unfold errN
  ring

theorem small_weight {s : SiteZ4 → ℝ} (hs : Small s) :
    Tendsto (fun x ↦ weight x * (s x / normSq x)) cofinite (𝓝 0) := by
  obtain ⟨K,hK⟩ := hs.2
  apply zero_of_sq
  have ht := (tendsto_inv_atTop_zero.comp tendsto_infNorm_cofinite).const_mul |K|
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun x ↦ sq_nonneg _) ?_ ht
  filter_upwards [hK, eventually_one_le_normSq,
    tendsto_infNorm_cofinite.eventually (eventually_gt_atTop 0)] with x h hx hy
  have hp : 0 < normSq x := lt_of_lt_of_le one_pos hx
  change _ ≤ |K| * (infNormZ4 x : ℝ)⁻¹
  rw [mul_pow, weight, Real.sq_sqrt hy.le, div_pow, ← mul_div_assoc,
    ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hy]
  have hu : s x ^ 2 ≤ |K| * normSq x :=
    h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp.le)
  have H := mul_le_mul (sq_infNorm_le_normSq x) hu (sq_nonneg _) hp.le
  linarith only [H]

theorem rem_weight {s : SiteZ4 → ℝ} (hs : Small s) :
    Tendsto (fun x ↦ weight x * rem s x) cofinite (𝓝 0) := by
  have hw := small_weight hs
  obtain ⟨hs1, K, hK⟩ := hs
  have hlim := hw.norm.const_mul (2 * K)
  rw [norm_zero, mul_zero] at hlim
  have hhalf : ∀ᶠ x in cofinite, dist (s x / normSq x) 0 < 1 / 2 :=
    (Metric.tendsto_nhds.mp hs1) (1 / 2) (by norm_num)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hK, hhalf, eventually_one_le_normSq] with x hKx hhx h1x
  have hQ : 0 < normSq x := by linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hQ, div_lt_iff₀ hQ] at hhx
  have hQs : normSq x / 2 ≤ normSq x + s x := by
    have h := neg_abs_le (s x)
    linarith
  have hQs0 : 0 < normSq x + s x := by linarith
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((sq_nonneg (s x)).trans hKx) hQ
  have hv0 : 0 ≤ s x ^ 2 / (normSq x + s x) := div_nonneg (sq_nonneg _) hQs0.le
  have hv : s x ^ 2 / (normSq x + s x) ≤ 2 * K := by
    rw [div_le_iff₀ hQs0]
    have h := mul_le_mul_of_nonneg_left hQs (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK0)
    have e : 2 * K * (normSq x / 2) = K * normSq x := by ring
    rw [e] at h
    exact hKx.trans h
  have e : ‖rem s x‖ = ‖s x / normSq x‖ * (s x ^ 2 / (normSq x + s x)) := by
    unfold rem
    rw [rem_eq hQ hQs0, norm_neg, norm_mul, Real.norm_eq_abs (s x ^ 2 / (normSq x + s x)),
      abs_of_nonneg hv0]
  rw [norm_mul, e, norm_mul, ← mul_assoc]
  simpa only [mul_comm (2*K)] using
    mul_le_mul_of_nonneg_left hv
      (mul_nonneg (norm_nonneg (weight x)) (norm_nonneg (s x / normSq x)))

theorem phi_weight (α β : Fin 4) (c : SiteZ4) :
    Tendsto (fun x : SiteZ4 => weight x * (normSq x ^ 2 * dd α β phi (x + c) - hess α β x)) cofinite
      (𝓝 0) := by
  have t1 := rem_weight (small_s1 c α)
  have t2 := rem_weight (small_s2 c α β)
  have t3 := rem_weight (small_sS c)
  have t4 := rem_weight (small_s4 c β)
  have tR := small_weight (small_sR c α β)
  have h := ((((t1.sub t2).sub t3).add t4).add tR).const_mul ((4 * π ^ 2)⁻¹)
  simp only [sub_zero, add_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_one_le_normSq] with x hx
  have hQ : normSq x ≠ 0 := (lt_of_lt_of_le one_pos hx).ne'
  rw [hess_eq α β hQ]
  unfold dd rem sR s1 s2 s4
  rw [phi_eq, phi_eq, phi_eq, phi_eq, normSq_site1, normSq_site2, normSq_site3, normSq_site4]
  unfold s1 s2 s4
  ring

theorem weighted_error (α β : Fin 4) :
    Tendsto (fun x : SiteZ4 => weight x * ((infNormZ4 x : ℝ) ^ 4 * |dd α β green x - dd α β phi x|))
      cofinite (𝓝 0) := by
  have hE := green_price.comp tendsto_infNorm_cofinite
  have hlog : ∀ᶠ N : ℝ in atTop, 48 * Real.log N ≤ N := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h' := h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 48))
    filter_upwards [h', eventually_gt_atTop (0 : ℝ)] with N hN hN0
    rw [pow_one, one_mul, add_zero, div_lt_iff₀ hN0] at hN
    linarith
  have hev : ∀ᶠ x : SiteZ4 in cofinite,
      4 ≤ infNormZ4 x ∧ 48 * Real.log (infNormZ4 x : ℝ) ≤ (infNormZ4 x : ℝ) := by
    have h4 := tendsto_infNorm_cofinite.eventually (eventually_ge_atTop (4 : ℝ))
    have hl := tendsto_infNorm_cofinite.eventually hlog
    filter_upwards [h4, hl] with x h4x hlx
    exact ⟨by exact_mod_cast h4x, hlx⟩
  refine squeeze_zero' (Eventually.of_forall fun x => by unfold weight; positivity) ?_ hE
  filter_upwards [hev] with x hx
  exact mul_le_mul_of_nonneg_left (scaled_error_le α β x hx.1 hx.2) (Real.sqrt_nonneg _)

theorem weighted_diff (α β : Fin 4) (c : SiteZ4) :
    Tendsto
      (fun x : SiteZ4 => weight x * (normSq x ^ 2 * (dd α β green (x + c) - dd α β phi (x + c))))
      cofinite (𝓝 0) := by
  have hinj : Function.Injective fun x : SiteZ4 => x + c := add_left_injective c
  have h0 := (weighted_error α β).comp hinj.tendsto_cofinite
  have h1 := h0.const_mul 512
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  have hN : ∀ᶠ x : SiteZ4 in cofinite, (infNormZ4 c : ℝ) ≤ (infNormZ4 (x + c) : ℝ) :=
    (tendsto_infNorm_cofinite.comp hinj.tendsto_cofinite).eventually (eventually_ge_atTop _)
  filter_upwards [hN] with x hx
  have htri : (infNormZ4 x : ℝ) ≤ (infNormZ4 (x + c) : ℝ) + (infNormZ4 c : ℝ) := by
    exact_mod_cast infNorm_le_add x c
  have h2 : (infNormZ4 x : ℝ) ≤ 2 * (infNormZ4 (x + c) : ℝ) := by linarith
  have h4 := normSq_le x
  have h5 : (infNormZ4 x : ℝ) ^ 2 ≤ (2 * (infNormZ4 (x + c) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
  have h3 : normSq x ≤ 16 * (infNormZ4 (x + c) : ℝ) ^ 2 := by nlinarith
  have h6 : normSq x ^ 2 ≤ 256 * (infNormZ4 (x + c) : ℝ) ^ 4 := by
    have h7 := pow_le_pow_left₀ (normSq_nonneg x) h3 2
    calc normSq x ^ 2 ≤ (16 * (infNormZ4 (x + c) : ℝ) ^ 2) ^ 2 := h7
      _ = 256 * (infNormZ4 (x + c) : ℝ) ^ 4 := by ring
  have hw : weight x ≤ 2 * weight (x + c) := by
    unfold weight
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith [Nat.cast_nonneg (α := ℝ) (infNormZ4 (x+c))]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ weight x from Real.sqrt_nonneg _),
    abs_mul, abs_of_nonneg (sq_nonneg (normSq x)), ← mul_assoc]
  have hp := mul_le_mul hw h6 (sq_nonneg _) (by unfold weight; positivity)
  refine (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans_eq ?_
  simp only [Function.comp_apply]
  ring

theorem weighted_green (α β : Fin 4) (c : SiteZ4) :
    Tendsto (fun x : SiteZ4 => weight x * (normSq x ^ 2 * dd α β green (x + c) - hess α β x))
      cofinite (𝓝 0) := by
  have h := (weighted_diff α β c).add (phi_weight α β c)
  rw [add_zero] at h
  refine h.congr fun x => ?_
  ring

theorem weighted_entry (q p : CubeFace4D) :
    Tendsto (fun x : SiteZ4 => weight x * (normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x)) cofinite
      (𝓝 0) := by
  obtain ⟨c, hc⟩ : ∃ c : SiteZ4, c = offset p - offset q := ⟨_, rfl⟩
  have t1 := (weighted_green p.1.2.1.2 q.1.2.1.1 c).const_mul (kr q.1.2.1.2 p.1.2.1.1)
  have t2 := (weighted_green p.1.2.1.2 q.1.2.1.2 c).const_mul (kr q.1.2.1.1 p.1.2.1.1)
  have t3 := (weighted_green p.1.2.1.1 q.1.2.1.1 c).const_mul (kr q.1.2.1.2 p.1.2.1.2)
  have t4 := (weighted_green p.1.2.1.1 q.1.2.1.2 c).const_mul (kr q.1.2.1.1 p.1.2.1.2)
  have h := ((t1.sub t2).sub t3).add t4
  simp only [mul_zero, sub_zero, add_zero] at h
  refine h.congr fun x => ?_
  rw [entry_eq, pim_eq, ← hc]
  ring

theorem times_pim {f : SiteZ4 → ℝ} (hf : Tendsto f cofinite (𝓝 0)) (a b : Plane) :
    Tendsto (fun x ↦ pim a b x * f x) cofinite (𝓝 0) := by
  have h := hf.norm.const_mul 4
  rw [norm_zero, mul_zero] at h
  refine squeeze_zero_norm' (Eventually.of_forall fun x ↦ ?_) h
  rw [norm_mul, Real.norm_eq_abs (pim _ _ _)]
  exact mul_le_mul_of_nonneg_right (abs_pim_le a b x) (norm_nonneg _)

theorem weighted_product (q₁ p₁ q₂ p₂ : CubeFace4D) :
    Tendsto (fun x : SiteZ4 ↦ weight x * (normSq x ^ 4 * (entry x q₁ p₁ * entry x q₂ p₂) -
      pim q₁.1.2 p₁.1.2 x * pim q₂.1.2 p₂.1.2 x)) cofinite (𝓝 0) := by
  have h₁ := weighted_entry q₁ p₁
  have h₂ := weighted_entry q₂ p₂
  have h := ((h₁.mul (tendsto_entry q₂ p₂)).add (times_pim h₁ q₂.1.2 p₂.1.2)).add
    (times_pim h₂ q₁.1.2 p₁.1.2)
  simp only [mul_zero, add_zero] at h
  refine h.congr fun x ↦ ?_
  ring

variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] [Fintype κ'] in
theorem weighted_pair (w : Word κ) (w' : Word κ') (a : (Fin 4 → Bool) × κ)
    (b : (Fin 4 → Bool) × κ') :
    Tendsto (fun x : SiteZ4 ↦ weight x * (normSq x ^ 4 * pairEntries w w' x a b -
      pairPim w w' x a.2 b.2)) cofinite (𝓝 0) := by
  have h₁ := weighted_product (cornerFace b.1 (w'.fst b.2)) (cornerFace a.1 (w.snd a.2))
    (cornerFace b.1 (w'.snd b.2)) (cornerFace a.1 (w.fst a.2))
  have h₂ := weighted_product (cornerFace b.1 (w'.fst b.2)) (cornerFace a.1 (w.fst a.2))
    (cornerFace b.1 (w'.snd b.2)) (cornerFace a.1 (w.snd a.2))
  have h := h₁.add h₂
  rw [add_zero] at h
  refine h.congr fun x ↦ ?_
  simp only [pairEntries,pairPim,cornerFace_plane]
  ring

theorem weighted_word (w : Word κ) (w' : Word κ') :
    Tendsto (fun x : SiteZ4 ↦ weight x * (normSq x ^ 4 * wordKernel w w' x -
      3072 * angWord w w' x / (4 * π ^ 2 * normSq x) ^ 2)) cofinite (𝓝 0) := by
  have h0 : Tendsto (fun x : SiteZ4 ↦ (12 : ℝ) *
      ∑ a : (Fin 4 → Bool) × κ, ∑ b : (Fin 4 → Bool) × κ', w.wt a.2 * w'.wt b.2 *
        (weight x * (normSq x ^ 4 * pairEntries w w' x a b - pairPim w w' x a.2 b.2)))
      cofinite (𝓝 0) := by
    have h := (tendsto_finsetSum (Finset.univ : Finset ((Fin 4 → Bool) × κ)) fun a _ ↦
      tendsto_finsetSum (Finset.univ : Finset ((Fin 4 → Bool) × κ')) fun b _ ↦
        (weighted_pair w w' a b).const_mul (w.wt a.2 * w'.wt b.2)).const_mul (12 : ℝ)
    simp only [mul_zero,Finset.sum_const_zero] at h
    exact h
  have key : ∀ x : SiteZ4, (12 : ℝ) *
      ∑ a : (Fin 4 → Bool) × κ, ∑ b : (Fin 4 → Bool) × κ', w.wt a.2 * w'.wt b.2 *
        (normSq x ^ 4 * pairEntries w w' x a b - pairPim w w' x a.2 b.2) =
      normSq x ^ 4 * wordKernel w w' x -
        3072 * angWord w w' x / (4 * π ^ 2 * normSq x) ^ 2 := fun x ↦ by
    have e : ∑ a : (Fin 4 → Bool) × κ, ∑ b : (Fin 4 → Bool) × κ', w.wt a.2 * w'.wt b.2 *
        (normSq x ^ 4 * pairEntries w w' x a b - pairPim w w' x a.2 b.2) =
        normSq x ^ 4 * (∑ a : (Fin 4 → Bool) × κ, ∑ b : (Fin 4 → Bool) × κ',
            w.wt a.2 * w'.wt b.2 * pairEntries w w' x a b) -
          ∑ a : (Fin 4 → Bool) × κ, ∑ b : (Fin 4 → Bool) × κ',
            w.wt a.2 * w'.wt b.2 * pairPim w w' x a.2 b.2 := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    unfold wordKernel
    rw [e,sum_pairPim]
    ring
  refine h0.congr fun x ↦ ?_
  rw [← key, mul_left_comm (weight x) 12, Finset.mul_sum (a := weight x)]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

end
end Aperanton.WeightedGreenRemainderAndWilsonCornerWords4D
