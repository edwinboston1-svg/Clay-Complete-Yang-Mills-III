import Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

/-!
# A third probe text of `Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D`

The hypothesis `KlineCoarseSymanzikKPMatchHyp F` of the row `ASGK3c` asks the matching at EVERY
admissible half side `L_half` and, at that side, beyond every bound of the coupling. The proof of
the row uses ONE half side. So the hypothesis gives cold boxes at ONE side at couplings that are
not bounded (`fixedSide_cold_of_coarseSymanzikKPMatch`). The library's hot threshold of a fixed
side (`exists_hot_threshold_of`, `SimpleLieMatrixReduction4D`) then gives `False` for a carrier
with the plaquette function of a compact connected simple Lie group
(`not_klineCoarseSymanzikKPMatchHyp`), in particular at every `SU(N)`
(`sun_not_klineCoarseSymanzikKPMatchHyp`).

The two private lemmas below are copies of the private lemmas `geom_Ioc_sum_le_asgk` and
`gradedKPPatch_trunc_diff_le` of the module (its lines 1141 and 1212). The body of the first
statement follows the module's proof of `ASGK3c` (its lines 1463 to 1589) up to the call of the
library row `klineGradedKP_singleStep_fortyEight_cold`.

Nothing here proves (UNB), `hoffB` or a cold box.
-/

set_option autoImplicit false

namespace Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DProbe3

open MeasureTheory Set Filter Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SwapDefectEnlargement
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.UnboundedCold
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.Klitys Aperanton.WilsonTimeSymmetries4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.KlineBlockStepToGradedKPDressedEntrance4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

noncomputable section

private lemma geom_Ioc_sum_le_p3 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K K_max : ℕ) :
    ∑ k ∈ Finset.Ioc K K_max, ρ ^ k ≤ ρ ^ (K + 1) / (1 - ρ) := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have htel : ∀ n : ℕ, (1 - ρ) * ∑ k ∈ Finset.Ioc K n, ρ ^ k ≤ ρ ^ (K + 1) := by
    intro n
    by_cases hKn : n ≤ K
    · rw [Finset.Ioc_eq_empty_of_le hKn, Finset.sum_empty, mul_zero]
      exact pow_nonneg hρ0 _
    · have hexact : ∀ d : ℕ,
          (1 - ρ) * ∑ k ∈ Finset.Ioc K (K + d), ρ ^ k = ρ ^ (K + 1) - ρ ^ (K + d + 1) := by
        intro d
        induction d with
        | zero => simp only [add_zero, Finset.Ioc_self, Finset.sum_empty, mul_zero, sub_self]
        | succ j ihj =>
          have hs : Finset.Ioc K (K + (j + 1)) = insert (K + j + 1) (Finset.Ioc K (K + j)) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hn : K + j + 1 ∉ Finset.Ioc K (K + j) := by simp only [Finset.mem_Ioc]; omega
          have he : K + (j + 1) + 1 = (K + j + 1) + 1 := by omega
          rw [hs, Finset.sum_insert hn, mul_add, ihj, he, pow_succ]
          ring
      have hnd : n = K + (n - K) := by omega
      rw [hnd, hexact (n - K)]
      linarith [pow_nonneg hρ0 (K + (n - K) + 1)]
  exact (le_div_iff₀' h1m).mpr (htel K_max)

private lemma gradedKPPatch_trunc_diff_le_p3 {G : Type*} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (K_s K_max : ℕ) {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_max, ∀ P, |w k P| ≤ A * ρ ^ k)
    (V : Link4D N → G) :
    |(∑ k ∈ Finset.Icc 1 K_max, ∑ x : Site4D N, w k (patchAt4D k V x)) -
      localPatchAction4D (N := N)
        (gradedKPPatchPotential K_s (fun k P ↦ if k ≤ K_max then w k P else 0)) V| ≤
      (Fintype.card (Site4D N) : ℝ) * (A * ρ ^ (K_s + 1) / (1 - ρ)) := by
  let w_ext : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ := fun k P ↦ if k ≤ K_max then w k P else 0
  have hloc_eq : localPatchAction4D (N := N) (gradedKPPatchPotential K_s w_ext) V =
      ∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N, w_ext k (patchAt4D k V x) := by
    unfold localPatchAction4D
    have hpt : ∀ x : Site4D N, gradedKPPatchPotential K_s w_ext (patchAt4D K_s V x) =
        ∑ k ∈ Finset.Icc 1 K_s, w_ext k (patchAt4D k V x) := by
      intro x; unfold gradedKPPatchPotential
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ K_s := (Finset.mem_Icc.mp hk).2
      simp only [hkle, ↓reduceDIte]
      congr 1
    simp_rw [hpt]
    exact Finset.sum_comm
  rw [hloc_eq]
  by_cases hKm : K_max ≤ K_s
  · have hsplit : Finset.Icc 1 K_s = Finset.Icc 1 K_max ∪ Finset.Ioc K_max K_s := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 K_max) (Finset.Ioc K_max K_s) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : (∑ k ∈ Finset.Icc 1 K_max, ∑ x : Site4D N, w_ext k (patchAt4D k V x)) =
        ∑ k ∈ Finset.Icc 1 K_max, ∑ x : Site4D N, w k (patchAt4D k V x) := by
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      have hle : k ≤ K_max := (Finset.mem_Icc.mp hk).2
      exact ite_eq_left hle
    have h2 : (∑ k ∈ Finset.Ioc K_max K_s, ∑ x : Site4D N, w_ext k (patchAt4D k V x)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      have hgt : ¬ k ≤ K_max := not_le.mpr (Finset.mem_Ioc.mp hk).1
      exact ite_eq_right hgt
    rw [h1, h2, add_zero, sub_self, abs_zero]
    have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
    positivity
  · have hKs_lt : K_s < K_max := not_le.mp hKm
    have hsplit : Finset.Icc 1 K_max = Finset.Icc 1 K_s ∪ Finset.Ioc K_s K_max := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 K_s) (Finset.Ioc K_s K_max) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : (∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N, w_ext k (patchAt4D k V x)) =
        ∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N, w k (patchAt4D k V x) := by
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      have hle : k ≤ K_max := ((Finset.mem_Icc.mp hk).2).trans hKs_lt.le
      exact ite_eq_left hle
    rw [h1, add_sub_cancel_left]
    calc |∑ k ∈ Finset.Ioc K_s K_max, ∑ x : Site4D N, w k (patchAt4D k V x)|
        ≤ ∑ k ∈ Finset.Ioc K_s K_max, |∑ x : Site4D N, w k (patchAt4D k V x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc K_s K_max, ∑ x : Site4D N, |w k (patchAt4D k V x)| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc K_s K_max, (Fintype.card (Site4D N) : ℝ) * (A * ρ ^ k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_icc : k ∈ Finset.Icc 1 K_max := by
            simp only [Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢; omega
          calc ∑ x : Site4D N, |w k (patchAt4D k V x)|
              ≤ ∑ _x : Site4D N, (A * ρ ^ k) :=
                Finset.sum_le_sum fun x _ ↦ hw_bd k hk_icc _
            _ = (Fintype.card (Site4D N) : ℝ) * (A * ρ ^ k) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((Fintype.card (Site4D N) : ℝ) * A) * ∑ k ∈ Finset.Ioc K_s K_max, ρ ^ k := by
          simp_rw [← mul_assoc]; rw [← Finset.mul_sum]
      _ ≤ ((Fintype.card (Site4D N) : ℝ) * A) * (ρ ^ (K_s + 1) / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left (geom_Ioc_sum_le_p3 hρ0 hρ1 K_s K_max) (by positivity)
      _ = (Fintype.card (Site4D N) : ℝ) * (A * ρ ^ (K_s + 1) / (1 - ρ)) := by ring

/-- The matching hypothesis of `ASGK3c` gives cold boxes at ONE side, `96 * L_half`, at couplings
that are not bounded. The side depends on the constants `A`, `ρ` of the hypothesis alone. -/
theorem fixedSide_cold_of_coarseSymanzikKPMatch
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (hmatch : KlineCoarseSymanzikKPMatchHyp F) :
    ∃ L_half : ℕ, 0 < L_half ∧ ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧
      swapDefect4D G F.wilsonPlaq β (96 * L_half) ≤ 1 / 80 := by
  obtain ⟨β_hi, C_rect, A, ρ, hβ_hi, hCr, hA, hρ0, hρ1, halpha_hi, hstep⟩ := hmatch
  obtain ⟨L_half, hLh_nz, hK2, hsq_L, htail32, _htrunc⟩ :=
    gradedKP_sqMargin_logCutoff_and_untruncated_tail_absorption G hA hρ0 hρ1
  let : NeZero L_half := hLh_nz
  have hLh_ge1 : 1 ≤ L_half := Nat.pos_of_ne_zero (NeZero.ne L_half)
  refine ⟨L_half, hLh_ge1, fun B ↦ ?_⟩
  set K_s : ℕ := gradedKPSqLogCutoff L_half A ρ
  obtain ⟨β, a, c_bulk, β_eff, c_rect, η_h, η_f, K_max, w,
    hB, hβ1, hβe_le, hcr_le, hw_cont, hw_bd, hη7, hm_h, hm_f⟩ := hstep L_half hsq_L htail32 B
  set ε : ℝ := klineBalabanEpsilon4D d L_half β
  obtain ⟨hε_pos, htail_2881, _⟩ :=
    (klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881.{0}).2
      d L_half hLh_ge1 hβ1
  let w_ext : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ :=
    fun k P ↦ if k ≤ K_max then w k P else 0
  have hw_ext_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w_ext k) := by
    intro k hk
    dsimp only [w_ext]
    by_cases hkm : k ≤ K_max
    · simp only [hkm, ↓reduceIte]
      exact hw_cont k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkm⟩)
    · simp only [hkm, ↓reduceIte]
      exact continuous_const
  have hw_ext_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w_ext k P| ≤ A * ρ ^ k := by
    intro k hk P
    dsimp only [w_ext]
    by_cases hkm : k ≤ K_max
    · rw [ite_eq_left hkm]
      exact hw_bd k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkm⟩) P
    · rw [ite_eq_right hkm, abs_zero]
      exact mul_nonneg hA (pow_nonneg hρ0.le k)
  have halpha : gradedKPDobrushinAlpha (d : ℝ) β_eff c_rect A ρ ≤ 1 / 2 := by
    unfold gradedKPDobrushinAlpha at halpha_hi ⊢
    rw [abs_of_nonneg hβ_hi, abs_of_nonneg hCr] at halpha_hi
    have h1 : 18 * (d : ℝ) * |β_eff| ≤ 18 * (d : ℝ) * β_hi :=
      mul_le_mul_of_nonneg_left hβe_le (by positivity)
    have h2 : 90 * (d : ℝ) * |c_rect| ≤ 90 * (d : ℝ) * C_rect :=
      mul_le_mul_of_nonneg_left hcr_le (by positivity)
    linarith
  let δ_tr_h : ℝ := (8 * ((2 * L_half : ℕ) : ℝ) ^ 4) * (A * ρ ^ (K_s + 1) / (1 - ρ))
  let δ_tr_f : ℝ := (16 * ((2 * L_half : ℕ) : ℝ) ^ 4) * (A * ρ ^ (K_s + 1) / (1 - ρ))
  have hη_tot : 2 * (η_h + δ_tr_h) + (η_f + δ_tr_f) ≤ 11 / 720 := by
    have heq_tr : 2 * δ_tr_h + δ_tr_f =
        32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ (K_s + 1) / (1 - ρ)) := by
      dsimp only [δ_tr_h, δ_tr_f]; ring
    linarith [htail32, hη7]
  let q_h := klineCanonFluctKer4D G F.rep
    (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half)) β a
  let q_f := klineCanonFluctKer4D G F.rep
    (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half)) β a
  have hqh_all := fun V_h ↦
    (klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881).1
      G F.rep (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
      β a c_bulk β_eff c_rect hε_pos K_s w_ext V_h
  have hqf_all := fun V_f ↦
    (klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881).1
      G F.rep (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
      β a c_bulk β_eff c_rect hε_pos K_s w_ext V_f
  have hlog_targ : ∀ {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (V : Link4D M → G),
      0 < klineCoarseSaddleTarget4D G F.rep c_bulk β_eff c_rect K_s w_ext V ∧
      Real.log (klineCoarseSaddleTarget4D G F.rep c_bulk β_eff c_rect K_s w_ext V) =
        c_bulk * (Fintype.card (Site4D M) : ℝ) +
          wilsonAction4D (charPlaq G F.rep) β_eff V +
          c_rect * symanzikRectAction4D (charPlaq G F.rep) V +
          localPatchAction4D (N := M) (gradedKPPatchPotential K_s w_ext) V := by
    intro M _ V
    have hexp_eq : klineCoarseSaddleTarget4D G F.rep c_bulk β_eff c_rect K_s w_ext V =
        Real.exp (c_bulk * (Fintype.card (Site4D M) : ℝ) +
          wilsonAction4D (charPlaq G F.rep) β_eff V +
          c_rect * symanzikRectAction4D (charPlaq G F.rep) V +
          localPatchAction4D (N := M) (gradedKPPatchPotential K_s w_ext) V) := by
      unfold klineCoarseSaddleTarget4D dressedBoltzmann4D wilsonBoltzmann4D symanzikPolymerTilt
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hexp_eq, Real.log_exp]
    exact ⟨Real.exp_pos _, rfl⟩
  refine ⟨β, hB, ?_⟩
  refine (klineGradedKP_singleStep_fortyEight_cold F hK2 hsq_L hβ1 (θ := β)
    (by linarith) le_rfl a c_bulk β_eff c_rect hε_pos hA hρ0.le hρ1 halpha htail_2881
    w_ext hw_ext_cont hw_ext_bd
    q_h (fun V_h ↦ (hqh_all V_h).1) (fun V_h U _ ↦ (hqh_all V_h).2.1 U)
    q_f (fun V_f ↦ (hqf_all V_f).1) (fun V_f U _ ↦ (hqf_all V_f).2.1 U)
    hη_tot (fun V_h U _ ↦ ?_) (fun V_f U _ ↦ ?_)).2
  · rw [(hqh_all V_h).2.2.2 U,
      Real.log_div (hqh_all V_h).2.2.1.ne' (hlog_targ V_h).1.ne', (hlog_targ V_h).2]
    have hdh := gradedKPPatch_trunc_diff_le_p3 K_s K_max hA hρ0.le hρ1 w hw_bd V_h
    have hch : (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) =
        8 * ((2 * L_half : ℕ) : ℝ) ^ 4 := by
      rw [card_site4D_half (2 * L_half)]; push_cast; ring
    rw [hch] at hdh
    have hm := hm_h V_h
    set X_h := Real.log (klineSmallFieldEffBoltzmann4D G F.rep
      (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half)) β a ε V_h)
    set B_h := c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
      wilsonAction4D (charPlaq G F.rep) β_eff V_h +
      c_rect * symanzikRectAction4D (charPlaq G F.rep) V_h
    set S_max := ∑ k ∈ Finset.Icc 1 K_max,
      ∑ x : Site4D (boxHalf4D (2 * L_half)), w k (patchAt4D k V_h x)
    set S_ks := localPatchAction4D (N := boxHalf4D (2 * L_half))
      (gradedKPPatchPotential K_s w_ext) V_h
    have hsplit : X_h - (B_h + S_ks) = (X_h - (B_h + S_max)) + (S_max - S_ks) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hm hdh)
  · rw [(hqf_all V_f).2.2.2 U,
      Real.log_div (hqf_all V_f).2.2.1.ne' (hlog_targ V_f).1.ne', (hlog_targ V_f).2]
    have hdf := gradedKPPatch_trunc_diff_le_p3 K_s K_max hA hρ0.le hρ1 w hw_bd V_f
    have hcf : (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) =
        16 * ((2 * L_half : ℕ) : ℝ) ^ 4 := by
      rw [card_site4D_full (2 * L_half)]; push_cast; ring
    rw [hcf] at hdf
    have hm := hm_f V_f
    set X_f := Real.log (klineSmallFieldEffBoltzmann4D G F.rep
      (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half)) β a ε V_f)
    set B_f := c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
      wilsonAction4D (charPlaq G F.rep) β_eff V_f +
      c_rect * symanzikRectAction4D (charPlaq G F.rep) V_f
    set S_max := ∑ k ∈ Finset.Icc 1 K_max,
      ∑ x : Site4D (boxFull4D (2 * L_half)), w k (patchAt4D k V_f x)
    set S_ks := localPatchAction4D (N := boxFull4D (2 * L_half))
      (gradedKPPatchPotential K_s w_ext) V_f
    have hsplit : X_f - (B_f + S_ks) = (X_f - (B_f + S_max)) + (S_max - S_ks) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hm hdf)

/-- With the library's hot threshold of a fixed side, the matching hypothesis of `ASGK3c` is
false for every faithful carrier whose plaquette function is that of a compact connected simple
Lie group datum. -/
theorem not_klineCoarseSymanzikKPMatchHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hF : F.wilsonPlaq = L.carrier.wilsonPlaq) :
    ¬ KlineCoarseSymanzikKPMatchHyp F := by
  intro hmatch
  obtain ⟨L_half, hL_pos, hcold⟩ := fixedSide_cold_of_coarseSymanzikKPMatch F hmatch
  have hN : 0 < 96 * L_half := Nat.mul_pos (by norm_num) hL_pos
  obtain ⟨b, hb⟩ := exists_hot_threshold_of G L hN
  obtain ⟨β, hBβ, hc⟩ := hcold (b + 1)
  have hhot := hb β (by linarith)
  rw [hF] at hc
  linarith

/-- The same for the carrier that the library builds from a simple Lie group datum with a
faithful representation. -/
theorem ofSimpleLieGroup_not_klineCoarseSymanzikKPMatchHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ¬ KlineCoarseSymanzikKPMatchHyp (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) :=
  not_klineCoarseSymanzikKPMatchHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl

/-- At every `SU(N)`, `2 ≤ N`: the matching hypothesis of `ASGK3c` is false. -/
theorem sun_not_klineCoarseSymanzikKPMatchHyp (N : ℕ) (hN : 2 ≤ N) :
    ¬ KlineCoarseSymanzikKPMatchHyp (sunFaithfulGaugeCarrier N hN) :=
  not_klineCoarseSymanzikKPMatchHyp (sunIsCompactConnectedSimpleLieGroup N hN)
    (sunFaithfulGaugeCarrier N hN) rfl

/-- So at `SU(2)` the row `ASGK3c` is an implication from a hypothesis that is false: every
statement follows from it. -/
theorem su2_coarseSymanzikKPMatch_gives_anything (P : Prop)
    (hmatch : KlineCoarseSymanzikKPMatchHyp (sunFaithfulGaugeCarrier 2 le_rfl)) : P :=
  absurd hmatch (sun_not_klineCoarseSymanzikKPMatchHyp 2 le_rfl)

end

#print axioms fixedSide_cold_of_coarseSymanzikKPMatch
#print axioms not_klineCoarseSymanzikKPMatchHyp
#print axioms ofSimpleLieGroup_not_klineCoarseSymanzikKPMatchHyp
#print axioms sun_not_klineCoarseSymanzikKPMatchHyp
#print axioms su2_coarseSymanzikKPMatch_gives_anything

end Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DProbe3
