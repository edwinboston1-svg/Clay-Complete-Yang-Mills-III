import Aperanton.CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D
import Aperanton.LocalCellPolymerPartitionAndVolumeFreeNonChart4D

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# The complement of the chart set in the step of one scale: the normalizer of a link kernel bounded below by the mass of a small ball, and the complement cell by cell (`Aperanton.BlockStepComplementWithSmallBallNormalizerAndCellwiseTail4D`)

Root 1394 bounds the integral of the block integrand over the complement of the chart set by
`exp (2 * a * d * |L_c|) * exp (-(min (β * ε ^ 2 / 2) (a * τ ^ 2)))`. The factor
`exp (2 * a * d)` per coarse link comes from the bound `exp (-(a * d))` of the normalizer of a
link kernel from below and the bound `exp (a * d)` of its numerator from above. With
`32 * r_f ≤ 1` and `20 * τ < r_f / 2` that product is above `exp 15` at every `a ≥ 1`. This
module replaces both bounds.

## The statements

* `stapledLinkNorm_ge_haarBumpMass_mul_exp_stapledLinkAct`,
  `stapledLinkKer_le_linkKerCap`, `stapledBlockKer_le_pow_linkKerCap`: for EVERY fine field
  `U`, every coarse link `ℓ`, every `v₀` and every `r > 0`, the normalizer of the link kernel is
  at least `haarBumpMass G F r * exp (stapledLinkAct … v₀ - a * (√(4 d) * r + r ^ 2 / 2))`.
  Hence the link kernel is at most `linkKerCap G F a r = (haarBumpMass G F r)⁻¹ *
  exp (a * (√(4 d) * r + r ^ 2 / 2))` at every point, with no condition on `U`, and the block
  kernel is at most its `|L_c|`-th power.
* `haarBumpMass_ge_half_inv_pow`, `linkKerCap_le_two_mul_pow_mul_exp`,
  `linkKerCap_at_inverse_scale_le`: for a natural `M ≥ 1` with `32 * d ^ 2 < r ^ 2 * M ^ 2` the
  Haar mass of the bump of radius `r` is at least `(1 / 2) * (M ^ (2 d²))⁻¹`, so
  `linkKerCap G F a r ≤ 2 * M ^ (2 d²) * exp (a * (√(4 d) * r + r ^ 2 / 2))`. At the radius
  `r = 1 / (a * (√(4 d) + 1))`, `a ≥ 1`, the exponent is at most one, and for
  `32 * d ^ 2 * (a * (√(4 d) + 1)) ^ 2 < M ^ 2` the cap is at most `2 * e * M ^ (2 d²)`: a
  constant of the carrier times a power of `a`, with no factor exponential in `a`.
* `blockIntegrand_le_chartComplementCap_of_not_mem_chartSet`,
  `setIntegral_compl_chartSet_wilson_le_chartComplementCap`: outside the chart set of radius
  `r_f` around the tree-fixed smooth background, with `12 * ε ≤ τ` and
  `20 * τ + 3 * ε + 27 / 2 * s < r_f / 2`, the block integrand is at most
  `chartComplementCap = linkKerCap ^ |L_c| * exp (-(β * ε ^ 2 / 2)) +
  linkKerCap ^ (|L_c| - 1) * ((haarBumpMass G F (τ / 2))⁻¹ * exp (-(a * τ ^ 2 / 2)))`, and so is
  its integral over the complement. The first term is the case of a plaquette farther than `ε`
  from one. The second is the case of every plaquette within `ε` of one and a coarse link with
  stapled deficit above `a * τ ^ 2`: there the normalizer of that link is bounded below by
  root 1311's `stapledLinkNorm_ge_haarBumpMass`.
* `stepStapledWeight_wilson_eq_chartSet_add_compl`,
  `stepStapledWeight_wilson_log_ratio_le_max_compl_ratio`: for every faithful carrier and every
  pair of coarse fields, the weight of the step at the Wilson fine weight is the integral over
  the chart set plus the integral over its complement, and the logarithm of the ratio of the
  two weights differs from the logarithm of the ratio of the two chart integrals by at most the
  larger of the two ratios complement over chart.
* `stepStapledNonChartTail_eq_sum_exactNonChartSector`,
  `setIntegral_compl_chartSet_wilson_le_sum_exactNonChartSector_add_roughCap`: for a fine
  weight supported on small fields the tail of root 1314 is the sum over the nonempty sets `Ω`
  of coarse cells of the exact sectors of root 1316. For the Wilson weight itself the integral
  over the complement of the chart set is at most that sum at the cut weight
  `coarseSmallFieldCutoff δ_f * W` plus `linkKerCap ^ |L_c| * exp (-(β * δ_f))`, and the
  integral over the coarse field of the sector of `Ω` is at most
  `(4 * (haarBumpMass G F (r_w / 12))⁻¹ * exp (-(a * r_w ^ 2 / 40))) ^ |Ω|` times the integral
  of the cut weight, with no factor of the volume.
* `stepStapledWeight_wilson_log_ratio_sandwich_relative`: the sandwich of root 1394 for the
  weight of the step, with the two ratios complement over chart in the place of the two
  quotients of the constant of root 1394 by the chart integrals.
* `covSmoothQuarter_chartIntegral_absolute_bounds_of_gradBound`: under the conditions of the
  chart-restricted sandwich of root 1394, and with its conclusions, the chart integral at `V`
  lies between `Z_pref * exp (-β * S_W - E_tot_g) * ((1 - δ_tail) * G_V)` and
  `Z_pref * exp (-β * S_W + E_tot_g) * G_V`, and the chart integral at the unit field between
  `Z_pref * exp (-E_tot_1) * ((1 - δ_tail) * G_1)` and `Z_pref * exp (E_tot_1) * G_1`, with
  `Z_pref = (freeLinkPartition G F a ^ |L_c|)⁻¹ * haarChartConst ^ |NonTree|` and
  `G = (2 π) ^ (n / 2) * (√ det H)⁻¹`. These are the two-sided bounds inside the proof of
  root 1394's theorem.
* `stepStapledWeight_wilson_log_ratio_sandwich_closedForm`: the sandwich for the weight of the
  step with `max (Cap / L_V) (Cap / L_1)` as its last term, `Cap = chartComplementCap` and
  `L_V`, `L_1` the two lower bounds of the chart integrals. Every term of the bound is a
  closed expression.

## From which hypotheses

Each statement takes the hypotheses it names. The first three items hold for every faithful
carrier of a compact group; the last is for a compact connected simple Lie group with a
faithful carrier, under the conditions of the sandwich of root 1394 for the chart integrals.
-/

set_option autoImplicit false

namespace Aperanton.BlockStepComplementWithSmallBallNormalizerAndCellwiseTail4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix.Norms.Frobenius BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.SmoothQuarterAngleBackgroundAndSaddleRelaxation4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CovariantQuarterSaddleActionAndNonlinearRelaxation4D
open Aperanton.CurvedQuarterSaddleFluctuationExpansion4D
open Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D
open Aperanton.CurvedGaussianDetEvaluationAndOddTaylorFlow4D
open Aperanton.UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D
open Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D
open Aperanton.BlockIntegralRankMTailAndLinearTransport4D
open Aperanton.CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.CoarseBlockBackgroundActionAndChartCutoff4D
open Aperanton.LocalCellPolymerPartitionAndVolumeFreeNonChart4D

noncomputable section

/-! ### The carrier -/

private def repUnitary_bscs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨F.rep.ρ g, ⟨F.rep.ρ_conjTranspose_mul g, F.rep.ρ_unitary g⟩⟩

private lemma frobNorm_rep_mul_left_bscs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * A) = frobNorm A :=
  frobNorm_unitary_mul_left (repUnitary_bscs F g) A

private lemma frobNorm_rep_sub_one_mul_le_bscs {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g h : G) :
    frobNorm (F.rep.ρ (g * h) - 1) ≤ frobNorm (F.rep.ρ g - 1) + frobNorm (F.rep.ρ h - 1) := by
  have heq : F.rep.ρ (g * h) - 1 = F.rep.ρ g * (F.rep.ρ h - 1) + (F.rep.ρ g - 1) := by
    rw [F.rep.ρ_mul, mul_sub, mul_one]; abel
  rw [heq]
  have h1 := frobNorm_add_le (F.rep.ρ g * (F.rep.ρ h - 1)) (F.rep.ρ g - 1)
  rw [frobNorm_rep_mul_left_bscs F g _] at h1
  linarith

private lemma continuous_rep_bscs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : Continuous F.rep.ρ :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ F.rep.ρ_cont i j

private lemma continuous_haarBumpFn_bscs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (r : ℝ) : Continuous (haarBumpFn F r) := by
  unfold haarBumpFn
  by_cases hr : 0 < r
  · simp only [ite_eq_left hr]
    exact continuous_const.max
      (continuous_const.sub
        ((continuous_frobNorm.comp ((continuous_rep_bscs F).sub continuous_const)).div_const r))
  · simp only [ite_eq_right hr]
    exact continuous_const

private lemma frobNorm_rep_sub_one_sq_le_bscs {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g : G) :
    frobNorm (F.rep.ρ g - 1) ^ 2 ≤ 4 * (d : ℝ) := by
  have h1sq : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 = (d : ℝ) := by
    rw [← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    simp
  have hle : frobNorm (F.rep.ρ g - 1) ≤ 2 * frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have h := frobNorm_sub_le (F.rep.ρ g) 1
    have hg : frobNorm (F.rep.ρ g) = frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have h' := frobNorm_rep_mul_left_bscs F g 1
      rwa [Matrix.mul_one] at h'
    linarith
  have h0 := frobNorm_nonneg (F.rep.ρ g - 1)
  have h2 := pow_le_pow_left₀ h0 hle 2
  nlinarith

private lemma wilsonPlaq_conj_bscs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h u : G) :
    F.wilsonPlaq (h * u * h⁻¹) = F.wilsonPlaq u := by
  unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
  rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul,
    inv_mul_cancel, F.rep.ρ_one, Matrix.one_mul]

private lemma wilsonDeficit_nonneg_bscs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : 0 ≤ (d : ℝ) - F.wilsonPlaq g := by
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g
  rw [hs1] at hid
  rw [hid]
  positivity

/-- The value of the Wilson function at `h * g` is at least its value at `h` minus
    `√(4 d) * r + r ^ 2 / 2`, for `g` within `r` of one. -/
private lemma wilsonPlaq_mul_ge_bscs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h g : G) {r : ℝ} (hr : 0 ≤ r)
    (hg : frobNorm (F.rep.ρ g - 1) ≤ r) :
    F.wilsonPlaq h - (Real.sqrt (4 * (d : ℝ)) * r + r ^ 2 / 2) ≤ F.wilsonPlaq (h * g) := by
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hx := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F h
  have hy := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F (h * g)
  rw [hs1] at hx hy
  have hx0 : 0 ≤ frobNorm (F.rep.ρ h - 1) := frobNorm_nonneg _
  have hy0 : 0 ≤ frobNorm (F.rep.ρ (h * g) - 1) := frobNorm_nonneg _
  have htri : frobNorm (F.rep.ρ (h * g) - 1) ≤ frobNorm (F.rep.ρ h - 1) + r :=
    (frobNorm_rep_sub_one_mul_le_bscs F h g).trans (by linarith)
  have hxsq : frobNorm (F.rep.ρ h - 1) ^ 2 ≤ 4 * (d : ℝ) := frobNorm_rep_sub_one_sq_le_bscs F h
  have hxle : frobNorm (F.rep.ρ h - 1) ≤ Real.sqrt (4 * (d : ℝ)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hxsq)
  have hysq : frobNorm (F.rep.ρ (h * g) - 1) ^ 2 ≤ (frobNorm (F.rep.ρ h - 1) + r) ^ 2 :=
    pow_le_pow_left₀ hy0 htri 2
  have hexp : (frobNorm (F.rep.ρ h - 1) + r) ^ 2 =
      frobNorm (F.rep.ρ h - 1) ^ 2 + 2 * (frobNorm (F.rep.ρ h - 1) * r) + r ^ 2 := by ring
  rw [hexp] at hysq
  have hxr : frobNorm (F.rep.ρ h - 1) * r ≤ Real.sqrt (4 * (d : ℝ)) * r :=
    mul_le_mul_of_nonneg_right hxle hr
  linarith

private lemma continuous_extendTreeOne_bscs {G : Type*} [One G] [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] :
    Continuous (extendTreeOne (G := G) (Nc := Nc) (Nf := Nf)) := by
  refine continuous_pi fun e ↦ ?_
  unfold extendTreeOne
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [he]
    exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)
  · simp only [he, ↓reduceDIte]
    exact continuous_const

private lemma continuous_stapledLinkAct_right_bscs {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ}
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    Continuous fun v : G ↦ stapledLinkAct F.wilsonPlaq a U ℓ v := by
  have hw : Continuous F.wilsonPlaq := F.continuous_wilsonPlaq
  have heq : (fun v : G ↦ stapledLinkAct F.wilsonPlaq a U ℓ v) =
      fun v : G ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) :=
    funext fun v ↦ stapledLinkAct_def _ _ _ _ _
  have h2 : Continuous fun v : G ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2,
      ∑ σ : Equiv.Perm (Fin 4), F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) :=
    continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦ hw.comp (continuous_const.mul continuous_id))
  exact Eq.mpr (congrArg Continuous heq) h2

/-! ### The link kernel at every fine field -/

/-- **The normalizer of a link kernel from below, at every fine field.** For every fine field
    `U`, every coarse link `ℓ`, every `v₀` and every `r > 0`, the normalizer of the link kernel
    is at least the Haar mass of the bump of radius `r` times
    `exp (stapledLinkAct … v₀ - a * (√(4 d) * r + r ^ 2 / 2))`: on the ball of radius `r`
    around `v₀` each of the 192 terms of the stapled action falls by at most
    `√(4 d) * r + r ^ 2 / 2`. -/
theorem stapledLinkNorm_ge_haarBumpMass_mul_exp_stapledLinkAct
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ}
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v₀ : G) :
    haarBumpMass G F r *
        Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v₀ -
          a * (Real.sqrt (4 * (d : ℝ)) * r + r ^ 2 / 2)) ≤
      stapledLinkNorm G F.wilsonPlaq a U ℓ := by
  set c : ℝ := Real.sqrt (4 * (d : ℝ)) * r + r ^ 2 / 2 with hc
  have hcard_face : ((faceOffsets4D ℓ.2).card : ℝ) = 8 := by
    exact_mod_cast card_faceOffsets4D ℓ.2
  have hcard_perm : (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) = 24 := by
    have : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    exact_mod_cast this
  have hpt : ∀ v : G,
      haarBumpFn F r (v₀⁻¹ * v) *
          Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v₀ - a * c) ≤
        Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v) := fun v ↦ by
    by_cases hball : frobNorm (F.rep.ρ (v₀⁻¹ * v) - 1) < r
    · have hbump_le1 : haarBumpFn F r (v₀⁻¹ * v) ≤ 1 := by
        unfold haarBumpFn
        rw [ite_eq_left hr]
        refine max_le zero_le_one ?_
        have hq : 0 ≤ frobNorm (F.rep.ρ (v₀⁻¹ * v) - 1) / r :=
          div_nonneg (frobNorm_nonneg _) hr.le
        linarith
      have hpath_ge : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v₀) - c ≤
            F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v) := by
        intro η _ σ
        have h := wilsonPlaq_mul_ge_bscs F ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v₀)
          (v₀⁻¹ * v) hr.le hball.le
        have hcan : (stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v₀ * (v₀⁻¹ * v) =
            (stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v := by group
        rwa [hcan] at h
      have hact_ge : stapledLinkAct F.wilsonPlaq a U ℓ v₀ - a * c ≤
          stapledLinkAct F.wilsonPlaq a U ℓ v := by
        rw [stapledLinkAct_def, stapledLinkAct_def]
        have hsum_ge :
            (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v₀)) - 192 * c ≤
              ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v) := by
          have h1 : ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                (F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v₀) - c) ≤
              ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v) :=
            Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hpath_ge η hη σ
          have hconst : ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                (F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v₀) - c) =
              (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v₀)) - 192 * c := by
            simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              hcard_face, hcard_perm]
            ring
          linarith
        have hm := mul_le_mul_of_nonneg_left hsum_ge
          (div_nonneg ha (by norm_num : (0 : ℝ) ≤ 192))
        linarith
      calc haarBumpFn F r (v₀⁻¹ * v) *
            Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v₀ - a * c)
          ≤ 1 * Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v₀ - a * c) :=
            mul_le_mul_of_nonneg_right hbump_le1 (Real.exp_pos _).le
        _ = Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v₀ - a * c) := one_mul _
        _ ≤ Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v) := Real.exp_le_exp.mpr hact_ge
    · push Not at hball
      have hq : 1 ≤ frobNorm (F.rep.ρ (v₀⁻¹ * v) - 1) / r := (one_le_div hr).mpr hball
      have hzero : haarBumpFn F r (v₀⁻¹ * v) = 0 := by
        unfold haarBumpFn
        rw [ite_eq_left hr]
        exact max_eq_left (by linarith)
      rw [hzero, zero_mul]
      exact (Real.exp_pos _).le
  have hcont_l : Continuous fun v : G ↦
      haarBumpFn F r (v₀⁻¹ * v) *
        Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v₀ - a * c) :=
    ((continuous_haarBumpFn_bscs F r).comp (continuous_const.mul continuous_id)).mul
      continuous_const
  have hcont_r : Continuous fun v : G ↦ Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v) :=
    Real.continuous_exp.comp (continuous_stapledLinkAct_right_bscs F a U ℓ)
  have hint := MeasureTheory.integral_mono
    (continuous_integrable_probHaar hcont_l) (continuous_integrable_probHaar hcont_r) hpt
  rw [MeasureTheory.integral_mul_const,
    MeasureTheory.integral_mul_left_eq_self (haarBumpFn F r) v₀⁻¹] at hint
  exact hint

/-- The bound of one link kernel: the reciprocal of the Haar mass of the bump of radius `r`
    times `exp (a * (√(4 d) * r + r ^ 2 / 2))`. -/
def linkKerCap (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (a r : ℝ) : ℝ :=
  (haarBumpMass G F r)⁻¹ * Real.exp (a * (Real.sqrt (4 * (d : ℝ)) * r + r ^ 2 / 2))

theorem linkKerCap_pos (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < linkKerCap G F a r := by
  unfold linkKerCap
  exact mul_pos (inv_pos.mpr (haarBumpMass_pos G F hr)) (Real.exp_pos _)

/-- **The link kernel at every fine field.** For every fine field `U`, every coarse link `ℓ`,
    every `v` and every `r > 0`, the link kernel is at most `linkKerCap G F a r`. -/
theorem stapledLinkKer_le_linkKerCap
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ}
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkKer G F.wilsonPlaq a U ℓ v ≤ linkKerCap G F a r := by
  have hN := stapledLinkNorm_ge_haarBumpMass_mul_exp_stapledLinkAct G F ha hr U ℓ v
  have hm := haarBumpMass_pos G F hr
  have hm0 : haarBumpMass G F r ≠ 0 := hm.ne'
  unfold stapledLinkKer linkKerCap
  rw [div_le_iff₀ (stapledLinkNorm_pos G F.continuous_wilsonPlaq a U ℓ)]
  have hsplit : Real.exp (a * (Real.sqrt (4 * (d : ℝ)) * r + r ^ 2 / 2)) *
      Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v -
        a * (Real.sqrt (4 * (d : ℝ)) * r + r ^ 2 / 2)) =
      Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v)
      = (haarBumpMass G F r)⁻¹ *
          Real.exp (a * (Real.sqrt (4 * (d : ℝ)) * r + r ^ 2 / 2)) *
          (haarBumpMass G F r *
            Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v -
              a * (Real.sqrt (4 * (d : ℝ)) * r + r ^ 2 / 2))) := by
        rw [← hsplit]
        field_simp
    _ ≤ (haarBumpMass G F r)⁻¹ *
          Real.exp (a * (Real.sqrt (4 * (d : ℝ)) * r + r ^ 2 / 2)) *
          stapledLinkNorm G F.wilsonPlaq a U ℓ :=
        mul_le_mul_of_nonneg_left hN
          (mul_nonneg (inv_nonneg.mpr hm.le) (Real.exp_pos _).le)

/-- **The block kernel at every fine field.** The block kernel is at most the
    `|L_c|`-th power of `linkKerCap G F a r`, for every fine field and every coarse field. -/
theorem stapledBlockKer_le_pow_linkKerCap
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    stapledBlockKer G F.wilsonPlaq a U V ≤
      linkKerCap G F a r ^ Fintype.card (Link4D Nc) := by
  unfold stapledBlockKer
  calc ∏ ℓ : Link4D Nc, stapledLinkKer G F.wilsonPlaq a U ℓ (V ℓ)
      ≤ ∏ _ℓ : Link4D Nc, linkKerCap G F a r :=
        Finset.prod_le_prod₀
          (fun ℓ _ ↦ (stapledLinkKer_pos G F.continuous_wilsonPlaq a U ℓ (V ℓ)).le)
          (fun ℓ _ ↦ stapledLinkKer_le_linkKerCap G F ha hr U ℓ (V ℓ))
    _ = linkKerCap G F a r ^ Fintype.card (Link4D Nc) := by
        rw [Finset.prod_const, Finset.card_univ]

/-! ### The block integrand outside the chart set -/

/-- The bound of the block integrand outside the chart set: the case of a plaquette farther
    than `ε` from one, plus the case of a coarse link with stapled deficit above `a * τ ^ 2`
    at a field with every plaquette within `ε` of one. -/
def chartComplementCap (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (a β ε τ r : ℝ) : ℝ :=
  linkKerCap G F a r ^ Fintype.card (Link4D Nc) * Real.exp (-(β * ε ^ 2 / 2)) +
    linkKerCap G F a r ^ (Fintype.card (Link4D Nc) - 1) *
      ((haarBumpMass G F (τ / 2))⁻¹ * Real.exp (-(a * τ ^ 2 / 2)))

theorem chartComplementCap_nonneg (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (a β ε : ℝ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) :
    0 ≤ chartComplementCap G F Nc a β ε τ r := by
  unfold chartComplementCap
  have hκ := (linkKerCap_pos G F a hr).le
  have hm := (haarBumpMass_pos G F (by positivity : 0 < τ / 2)).le
  exact add_nonneg (mul_nonneg (pow_nonneg hκ _) (Real.exp_pos _).le)
    (mul_nonneg (pow_nonneg hκ _) (mul_nonneg (inv_nonneg.mpr hm) (Real.exp_pos _).le))

/-- **The integrand of the block integral outside the chart set, with the normalizers bounded
    by small balls.** Let `V` be a coarse field whose quarter-angle shifts are at most
    `s ≤ 1 / 10`, `12 * ε ≤ τ` and `20 * τ + 3 * ε + 27 / 2 * s < r_f / 2`. For every field `W`
    on the non-tree links outside the chart set of radius `r_f` around the tree-fixed smooth
    background of `V`, the stapled block kernel times the Wilson weight is at most
    `chartComplementCap G F Nc a β ε τ r`, for every `r > 0`. -/
theorem blockIntegrand_le_chartComplementCap_of_not_mem_chartSet
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (W : NonTreeLink4D Nc Nf → G) {a β ε τ s r_f r : ℝ} (ha : 0 < a) (hβ : 0 ≤ β)
    (hε : 0 ≤ ε) (hτ : 0 < τ) (hετ : 12 * ε ≤ τ) (hr : 0 < r)
    (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hrf_pos : 0 < r_f) (hrf_le : r_f ≤ faithfulChartExtRadius F)
    (hsmall : 20 * τ + 3 * ε + 27 / 2 * s < 1 / 2 * r_f)
    (hout : ¬ ∀ w : NonTreeLink4D Nc Nf,
      faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w) ∈
        expBall (faithfulRange F) (isClosed_faithfulRange F) r_f) :
    stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
        Real.exp (-β * ∑ p : Plaquette4D Nf,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p))) ≤
      chartComplementCap G F Nc a β ε τ r := by
  classical
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hw : Continuous F.wilsonPlaq := F.continuous_wilsonPlaq
  have hκ_pos : 0 < linkKerCap G F a r := linkKerCap_pos G F a hr
  have hm := haarBumpMass_pos G F (by positivity : 0 < τ / 2)
  have hK_all : stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V ≤
      linkKerCap G F a r ^ Fintype.card (Link4D Nc) :=
    stapledBlockKer_le_pow_linkKerCap G F ha.le hr (extendTreeOne W) V
  have hK_nn : 0 ≤ stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V :=
    (stapledBlockKer_pos G hw a (extendTreeOne W) V).le
  have hδ_eq : ∀ p : Plaquette4D Nf,
      (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p) =
        (1 / 2 : ℝ) *
          frobNorm (F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W) p) - 1) ^ 2 := fun p ↦ by
    have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
      (plaquetteHolonomy4D (extendTreeOne W) p)
    rw [hs1] at hid
    exact hid
  have hδ_nn : ∀ p : Plaquette4D Nf,
      0 ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p) := fun p ↦
    wilsonDeficit_nonneg_bscs F _
  have hδsum_nn : 0 ≤ ∑ p : Plaquette4D Nf,
      ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)) :=
    Finset.sum_nonneg fun p _ ↦ hδ_nn p
  have hT1_nn : 0 ≤ linkKerCap G F a r ^ Fintype.card (Link4D Nc) *
      Real.exp (-(β * ε ^ 2 / 2)) :=
    mul_nonneg (pow_nonneg hκ_pos.le _) (Real.exp_pos _).le
  have hT2_nn : 0 ≤ linkKerCap G F a r ^ (Fintype.card (Link4D Nc) - 1) *
      ((haarBumpMass G F (τ / 2))⁻¹ * Real.exp (-(a * τ ^ 2 / 2))) :=
    mul_nonneg (pow_nonneg hκ_pos.le _)
      (mul_nonneg (inv_nonneg.mpr hm.le) (Real.exp_pos _).le)
  unfold chartComplementCap
  by_cases hpl : ∀ p : Plaquette4D Nf,
      frobNorm (F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W) p) - 1) ≤ ε
  · -- every plaquette within `ε` of one: a coarse link has stapled deficit above `a * τ ^ 2`
    have hex : ∃ ℓ : Link4D Nc, a * τ ^ 2 <
        a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ) := by
      by_contra hno
      push Not at hno
      exact hout (mem_chartSet_of_plaq_and_stapled F hNf V W ha hε hτ.le hs_nn hs10 hs hrf_pos
        hrf_le hsmall hpl hno)
    obtain ⟨ℓ₀, hℓ₀⟩ := hex
    have hWle : Real.exp (-β * ∑ p : Plaquette4D Nf,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h := mul_nonneg hβ hδsum_nn
      linarith
    have hU : ∀ p_f : Plaquette4D Nf,
        F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p_f) ≤
          ε ^ 2 / 2 := fun p ↦ by
      rw [hs1, hδ_eq]
      have h0 := frobNorm_nonneg (F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W) p) - 1)
      have h2 := pow_le_pow_left₀ h0 (hpl p) 2
      linarith
    have hN := stapledLinkNorm_ge_haarBumpMass G F hNf (a₀ := a) (δ_f := ε ^ 2 / 2)
      (r := τ / 2) ha.le (by positivity) (by positivity) hU ℓ₀
    have hm0 : haarBumpMass G F (τ / 2) ≠ 0 := hm.ne'
    have hsq : 0 ≤ τ ^ 2 - 144 * ε ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hετ) (by linarith : (0 : ℝ) ≤ τ + 12 * ε)]
    have hk₀ : stapledLinkKer G F.wilsonPlaq a (extendTreeOne W) ℓ₀ (V ℓ₀) ≤
        (haarBumpMass G F (τ / 2))⁻¹ * Real.exp (-(a * τ ^ 2 / 2)) := by
      unfold stapledLinkKer
      rw [div_le_iff₀ (stapledLinkNorm_pos G hw a (extendTreeOne W) ℓ₀)]
      have hexp : Real.exp (stapledLinkAct F.wilsonPlaq a (extendTreeOne W) ℓ₀ (V ℓ₀)) ≤
          Real.exp (-(a * τ ^ 2 / 2)) *
            Real.exp (a * ((d : ℝ) - 72 * (ε ^ 2 / 2) - (τ / 2) ^ 2)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h := mul_nonneg ha.le hsq
        linarith
      calc Real.exp (stapledLinkAct F.wilsonPlaq a (extendTreeOne W) ℓ₀ (V ℓ₀))
          ≤ Real.exp (-(a * τ ^ 2 / 2)) *
              Real.exp (a * ((d : ℝ) - 72 * (ε ^ 2 / 2) - (τ / 2) ^ 2)) := hexp
        _ = (haarBumpMass G F (τ / 2))⁻¹ * Real.exp (-(a * τ ^ 2 / 2)) *
              (haarBumpMass G F (τ / 2) *
                Real.exp (a * ((d : ℝ) - 72 * (ε ^ 2 / 2) - (τ / 2) ^ 2))) := by
            field_simp
        _ ≤ (haarBumpMass G F (τ / 2))⁻¹ * Real.exp (-(a * τ ^ 2 / 2)) *
              stapledLinkNorm G F.wilsonPlaq a (extendTreeOne W) ℓ₀ :=
            mul_le_mul_of_nonneg_left hN
              (mul_nonneg (inv_nonneg.mpr hm.le) (Real.exp_pos _).le)
    have hprod : stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V =
        stapledLinkKer G F.wilsonPlaq a (extendTreeOne W) ℓ₀ (V ℓ₀) *
          ∏ ℓ ∈ (Finset.univ : Finset (Link4D Nc)).erase ℓ₀,
            stapledLinkKer G F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ) := by
      unfold stapledBlockKer
      exact (Finset.mul_prod_erase Finset.univ
        (fun ℓ : Link4D Nc ↦ stapledLinkKer G F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ))
        (Finset.mem_univ ℓ₀)).symm
    have hrest_nn : 0 ≤ ∏ ℓ ∈ (Finset.univ : Finset (Link4D Nc)).erase ℓ₀,
        stapledLinkKer G F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ) :=
      Finset.prod_nonneg fun ℓ _ ↦ (stapledLinkKer_pos G hw a (extendTreeOne W) ℓ (V ℓ)).le
    have hrest : ∏ ℓ ∈ (Finset.univ : Finset (Link4D Nc)).erase ℓ₀,
        stapledLinkKer G F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ) ≤
        linkKerCap G F a r ^ (Fintype.card (Link4D Nc) - 1) := by
      calc ∏ ℓ ∈ (Finset.univ : Finset (Link4D Nc)).erase ℓ₀,
            stapledLinkKer G F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ)
          ≤ ∏ _ℓ ∈ (Finset.univ : Finset (Link4D Nc)).erase ℓ₀, linkKerCap G F a r :=
            Finset.prod_le_prod₀
              (fun ℓ _ ↦ (stapledLinkKer_pos G hw a (extendTreeOne W) ℓ (V ℓ)).le)
              (fun ℓ _ ↦ stapledLinkKer_le_linkKerCap G F ha.le hr (extendTreeOne W) ℓ (V ℓ))
        _ = linkKerCap G F a r ^ (Fintype.card (Link4D Nc) - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ ℓ₀),
              Finset.card_univ]
    calc stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
          Real.exp (-β * ∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ≤ stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * 1 :=
          mul_le_mul_of_nonneg_left hWle hK_nn
      _ = stapledLinkKer G F.wilsonPlaq a (extendTreeOne W) ℓ₀ (V ℓ₀) *
            ∏ ℓ ∈ (Finset.univ : Finset (Link4D Nc)).erase ℓ₀,
              stapledLinkKer G F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ) := by
          rw [mul_one, hprod]
      _ ≤ (haarBumpMass G F (τ / 2))⁻¹ * Real.exp (-(a * τ ^ 2 / 2)) *
            linkKerCap G F a r ^ (Fintype.card (Link4D Nc) - 1) :=
          mul_le_mul hk₀ hrest hrest_nn
            (mul_nonneg (inv_nonneg.mpr hm.le) (Real.exp_pos _).le)
      _ = linkKerCap G F a r ^ (Fintype.card (Link4D Nc) - 1) *
            ((haarBumpMass G F (τ / 2))⁻¹ * Real.exp (-(a * τ ^ 2 / 2))) := mul_comm _ _
      _ ≤ linkKerCap G F a r ^ Fintype.card (Link4D Nc) * Real.exp (-(β * ε ^ 2 / 2)) +
            linkKerCap G F a r ^ (Fintype.card (Link4D Nc) - 1) *
              ((haarBumpMass G F (τ / 2))⁻¹ * Real.exp (-(a * τ ^ 2 / 2))) :=
          le_add_of_nonneg_left hT1_nn
  · -- a plaquette farther than `ε` from one
    push Not at hpl
    obtain ⟨p, hp⟩ := hpl
    have hWle : Real.exp (-β * ∑ q : Plaquette4D Nf,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) q))) ≤
        Real.exp (-(β * ε ^ 2 / 2)) := by
      apply Real.exp_le_exp.mpr
      have hsqp := pow_le_pow_left₀ hε hp.le 2
      have h1 : ε ^ 2 / 2 ≤
          (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p) := by
        rw [hδ_eq]
        linarith
      have h2 : (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p) ≤
          ∑ q : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) q)) :=
        Finset.single_le_sum
          (f := fun q ↦ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) q))
          (fun q _ ↦ hδ_nn q) (Finset.mem_univ p)
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hβ
      linarith
    calc stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
          Real.exp (-β * ∑ q : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) q)))
        ≤ linkKerCap G F a r ^ Fintype.card (Link4D Nc) * Real.exp (-(β * ε ^ 2 / 2)) :=
          mul_le_mul hK_all hWle (Real.exp_pos _).le (pow_nonneg hκ_pos.le _)
      _ ≤ linkKerCap G F a r ^ Fintype.card (Link4D Nc) * Real.exp (-(β * ε ^ 2 / 2)) +
            linkKerCap G F a r ^ (Fintype.card (Link4D Nc) - 1) *
              ((haarBumpMass G F (τ / 2))⁻¹ * Real.exp (-(a * τ ^ 2 / 2))) :=
          le_add_of_nonneg_right hT2_nn

/-- **The integral over the complement of the chart set.** Under the conditions of
    `blockIntegrand_le_chartComplementCap_of_not_mem_chartSet`, the integral of the stapled
    block kernel times the Wilson weight over the complement of the chart set, against the
    Haar probability measure of the non-tree links, is at most
    `chartComplementCap G F Nc a β ε τ r`. -/
theorem setIntegral_compl_chartSet_wilson_le_chartComplementCap
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    {a β ε τ s r_f r : ℝ} (ha : 0 < a) (hβ : 0 ≤ β)
    (hε : 0 ≤ ε) (hτ : 0 < τ) (hετ : 12 * ε ≤ τ) (hr : 0 < r)
    (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hrf_pos : 0 < r_f) (hrf_le : r_f ≤ faithfulChartExtRadius F)
    (hsmall : 20 * τ + 3 * ε + 27 / 2 * s < 1 / 2 * r_f) :
    let S_cov : Set (NonTreeLink4D Nc Nf → G) :=
      { W | ∀ w : NonTreeLink4D Nc Nf,
        faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w) ∈
          expBall (faithfulRange F) (isClosed_faithfulRange F) r_f }
    (∫ W in S_covᶜ,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
          Real.exp (-β * ∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G Nc Nf)) ≤
      chartComplementCap G F Nc a β ε τ r := by
  intro S_cov
  set C : ℝ := chartComplementCap G F Nc a β ε τ r
  have hC_nn : 0 ≤ C := chartComplementCap_nonneg G F Nc a β ε hτ hr
  let Φ : (NonTreeLink4D Nc Nf → G) → ℝ := fun W ↦
    stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
      Real.exp (-β * ∑ p : Plaquette4D Nf,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
  have hΦ_cont : Continuous Φ := by
    have hext := continuous_extendTreeOne_bscs (G := G) (Nc := Nc) (Nf := Nf)
    exact ((continuous_stapledBlockKer_left G F.continuous_wilsonPlaq a V).comp hext).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        continuous_const.sub (F.continuous_wilsonPlaq.comp
          ((continuous_plaquetteHolonomy4D G p).comp hext)))))
  have hΦ_int : Integrable Φ (nonTreeHaar4D G Nc Nf) :=
    hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS_open : IsOpen S_cov := by
    have hrf_chart : r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F) :=
      hrf_le.trans (faithfulChartExtRadius_spec F).2.1
    have heq : S_cov = ⋂ w : NonTreeLink4D Nc Nf,
        (fun W : NonTreeLink4D Nc Nf → G ↦
          faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w)) ⁻¹'
          expBall (faithfulRange F) (isClosed_faithfulRange F) r_f := by
      ext W; simp [S_cov]
    rw [heq]
    exact isOpen_iInter_of_finite fun w ↦
      (isOpen_expBall (faithfulRange F) (isClosed_faithfulRange F) hrf_chart).preimage
        ((continuous_faithfulOnto F).comp (continuous_const.mul (continuous_apply w)))
  have hpt : ∀ W ∈ S_covᶜ, Φ W ≤ C := fun W hW ↦
    blockIntegrand_le_chartComplementCap_of_not_mem_chartSet G F hNf V W ha hβ hε hτ hετ hr
      hs_nn hs10 hs hrf_pos hrf_le hsmall hW
  have hmono := setIntegral_mono_on hΦ_int.integrableOn
    (integrableOn_const (hs := measure_ne_top _ _)) hS_open.measurableSet.compl hpt
  rw [setIntegral_const, smul_eq_mul] at hmono
  have hmeas_le : (nonTreeHaar4D G Nc Nf).real S_covᶜ ≤ 1 := by
    rw [Measure.real]
    have h1 : (nonTreeHaar4D G Nc Nf) S_covᶜ ≤ (nonTreeHaar4D G Nc Nf) Set.univ :=
      measure_mono (Set.subset_univ _)
    rw [measure_univ] at h1
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
  calc (∫ W in S_covᶜ, Φ W ∂(nonTreeHaar4D G Nc Nf))
      ≤ (nonTreeHaar4D G Nc Nf).real S_covᶜ * C := hmono
    _ ≤ 1 * C := mul_le_mul_of_nonneg_right hmeas_le hC_nn
    _ = C := one_mul C

/-! ### The size of the cap of a link kernel -/

/-- **The Haar mass of the bump from below, by counting.** For a natural `M ≥ 1` and `r > 0`
    with `32 * d ^ 2 < r ^ 2 * M ^ 2`, the Haar mass of the bump of radius `r` is at least
    `(1 / 2) * (M ^ (2 d²))⁻¹`: the bump is at least `1 / 2` on the set of the elements of
    deficit below `r ^ 2 / 8`, and that set has Haar mass at least `(M ^ (2 d²))⁻¹` by
    `carrier_ball_mass_ge`. -/
theorem haarBumpMass_ge_half_inv_pow
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {M : ℕ} (hM : 0 < M) {r : ℝ} (hr : 0 < r)
    (hMr : 32 * (d : ℝ) ^ 2 < r ^ 2 * (M : ℝ) ^ 2) :
    (1 / 2 : ℝ) * ((M : ℝ) ^ (d * (d * 2)))⁻¹ ≤ haarBumpMass G F r := by
  have hball := carrier_ball_mass_ge F.rep hM (ε := r ^ 2 / 8) (by nlinarith [hMr])
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hSmeas : MeasurableSet {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2 / 8} :=
    (isOpen_lt (continuous_const.sub (continuous_charPlaq G F.rep))
      continuous_const).measurableSet
  have hpt : ∀ g : G,
      ({g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2 / 8}).indicator
        (fun _ ↦ (1 / 2 : ℝ)) g ≤ haarBumpFn F r g := by
    intro g
    by_cases hg : g ∈ {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2 / 8}
    · rw [Set.indicator_apply, ite_eq_left hg]
      have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g
      rw [hs1] at hid
      have hlt : (d : ℝ) - F.wilsonPlaq g < r ^ 2 / 8 := hg
      have hfn : frobNorm (F.rep.ρ g - 1) < r / 2 := by
        by_contra hcon
        push Not at hcon
        have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ r / 2) hcon 2
        nlinarith [h2, hid, hlt]
      unfold haarBumpFn
      rw [ite_eq_left hr]
      refine le_max_of_le_right ?_
      have hq : frobNorm (F.rep.ρ g - 1) / r < 1 / 2 := by
        rw [div_lt_iff₀ hr]
        linarith
      linarith
    · rw [Set.indicator_apply, ite_eq_right hg]
      unfold haarBumpFn
      rw [ite_eq_left hr]
      exact le_max_left _ _
  have hint := MeasureTheory.integral_mono (μ := probHaar G)
    ((integrable_const (1 / 2 : ℝ)).indicator hSmeas)
    (continuous_integrable_probHaar (continuous_haarBumpFn_bscs F r)) hpt
  rw [MeasureTheory.integral_indicator hSmeas, MeasureTheory.setIntegral_const,
    smul_eq_mul] at hint
  have hreal : ((M : ℝ) ^ (d * (d * 2)))⁻¹ ≤
      (probHaar G).real {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2 / 8} := hball
  unfold haarBumpMass
  linarith

/-- **The cap of a link kernel is at most a power of `M`.** For a natural `M ≥ 1` and `r > 0`
    with `32 * d ^ 2 < r ^ 2 * M ^ 2`, `linkKerCap G F a r` is at most
    `2 * M ^ (2 d²) * exp (a * (√(4 d) * r + r ^ 2 / 2))`. -/
theorem linkKerCap_le_two_mul_pow_mul_exp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {M : ℕ} (hM : 0 < M) {a r : ℝ} (hr : 0 < r)
    (hMr : 32 * (d : ℝ) ^ 2 < r ^ 2 * (M : ℝ) ^ 2) :
    linkKerCap G F a r ≤
      2 * (M : ℝ) ^ (d * (d * 2)) *
        Real.exp (a * (Real.sqrt (4 * (d : ℝ)) * r + r ^ 2 / 2)) := by
  unfold linkKerCap
  have hlow := haarBumpMass_ge_half_inv_pow G F hM hr hMr
  have hMpos : (0 : ℝ) < (M : ℝ) ^ (d * (d * 2)) := pow_pos (Nat.cast_pos.mpr hM) _
  have hpos : 0 < (1 / 2 : ℝ) * ((M : ℝ) ^ (d * (d * 2)))⁻¹ :=
    mul_pos (by norm_num) (inv_pos.mpr hMpos)
  have hinv : (haarBumpMass G F r)⁻¹ ≤ ((1 / 2 : ℝ) * ((M : ℝ) ^ (d * (d * 2)))⁻¹)⁻¹ :=
    inv_anti₀ hpos hlow
  have heq : ((1 / 2 : ℝ) * ((M : ℝ) ^ (d * (d * 2)))⁻¹)⁻¹ = 2 * (M : ℝ) ^ (d * (d * 2)) := by
    rw [mul_inv, inv_inv]
    norm_num
  rw [heq] at hinv
  exact mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le

/-- **The cap of a link kernel at the radius `1 / (a * (√(4 d) + 1))`.** For `a ≥ 1` and a
    natural `M ≥ 1` with `32 * d ^ 2 * (a * (√(4 d) + 1)) ^ 2 < M ^ 2`, the cap of a link kernel
    at that radius is at most `2 * e * M ^ (2 d²)`: at that radius the exponent of the cap is
    at most one. The cap is then bounded by a power of `a` with exponent `2 d²` times a
    constant of the carrier, and holds no factor exponential in `a`. -/
theorem linkKerCap_at_inverse_scale_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : 1 ≤ a)
    (hMa : 32 * (d : ℝ) ^ 2 * (a * (Real.sqrt (4 * (d : ℝ)) + 1)) ^ 2 < (M : ℝ) ^ 2) :
    linkKerCap G F a (1 / (a * (Real.sqrt (4 * (d : ℝ)) + 1))) ≤
      2 * Real.exp 1 * (M : ℝ) ^ (d * (d * 2)) := by
  have hs : 0 ≤ Real.sqrt (4 * (d : ℝ)) := Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := by linarith
  have hD1 : 1 ≤ a * (Real.sqrt (4 * (d : ℝ)) + 1) := by
    nlinarith [mul_nonneg ha0 hs]
  have hDpos : 0 < a * (Real.sqrt (4 * (d : ℝ)) + 1) := by linarith
  have hr : 0 < 1 / (a * (Real.sqrt (4 * (d : ℝ)) + 1)) := one_div_pos.mpr hDpos
  have hrle : 1 / (a * (Real.sqrt (4 * (d : ℝ)) + 1)) ≤ 1 := by
    rw [div_le_one hDpos]
    exact hD1
  have hMr : 32 * (d : ℝ) ^ 2 <
      (1 / (a * (Real.sqrt (4 * (d : ℝ)) + 1))) ^ 2 * (M : ℝ) ^ 2 := by
    rw [one_div, inv_pow, inv_mul_eq_div, lt_div_iff₀ (pow_pos hDpos 2)]
    exact hMa
  have h1 := linkKerCap_le_two_mul_pow_mul_exp G F hM (a := a) hr hMr
  have hDinv : a * (Real.sqrt (4 * (d : ℝ)) + 1) *
      (1 / (a * (Real.sqrt (4 * (d : ℝ)) + 1))) = 1 := mul_one_div_cancel hDpos.ne'
  have hterm : a * ((1 / (a * (Real.sqrt (4 * (d : ℝ)) + 1))) ^ 2 / 2) ≤
      a * (1 / (a * (Real.sqrt (4 * (d : ℝ)) + 1))) := by
    refine mul_le_mul_of_nonneg_left ?_ ha0
    nlinarith [hr.le, hrle, mul_le_mul_of_nonneg_left hrle hr.le]
  have hexp : a * (Real.sqrt (4 * (d : ℝ)) * (1 / (a * (Real.sqrt (4 * (d : ℝ)) + 1))) +
      (1 / (a * (Real.sqrt (4 * (d : ℝ)) + 1))) ^ 2 / 2) ≤ 1 := by
    nlinarith [hDinv, hterm]
  have hMpos : (0 : ℝ) ≤ 2 * (M : ℝ) ^ (d * (d * 2)) :=
    mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg M) _)
  calc linkKerCap G F a (1 / (a * (Real.sqrt (4 * (d : ℝ)) + 1)))
      ≤ 2 * (M : ℝ) ^ (d * (d * 2)) *
          Real.exp (a * (Real.sqrt (4 * (d : ℝ)) * (1 / (a * (Real.sqrt (4 * (d : ℝ)) + 1))) +
            (1 / (a * (Real.sqrt (4 * (d : ℝ)) + 1))) ^ 2 / 2)) := h1
    _ ≤ 2 * (M : ℝ) ^ (d * (d * 2)) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hMpos
    _ = 2 * Real.exp 1 * (M : ℝ) ^ (d * (d * 2)) := by ring

/-! ### The weight of the step: the chart set and its complement -/

/-- **The weight of the step is the chart integral plus the complement integral.** For every
    faithful carrier, every coarse field `V` and every `r_f` at most the chart radius, the
    weight of the step at the Wilson fine weight is the integral of the block integrand over
    the chart set of radius `r_f` around the tree-fixed smooth background of `V` plus its
    integral over the complement, and the second integral is nonnegative. -/
theorem stepStapledWeight_wilson_eq_chartSet_add_compl
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) {r_f : ℝ}
    (hrf_chart : r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (V : Link4D Nc → G) :
    let W_wilson : (Link4D Nf → G) → ℝ := fun U ↦
      Real.exp (-β * ∑ p : Plaquette4D Nf,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))
    let S_cov : Set (NonTreeLink4D Nc Nf → G) :=
      { W | ∀ w : NonTreeLink4D Nc Nf,
        faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w) ∈
          expBall (faithfulRange F) (isClosed_faithfulRange F) r_f }
    UVMultiscalePolymerDescent4D.stepStapledWeight G (Nf := Nf) (Nc := Nc)
        F.wilsonPlaq a W_wilson V =
      (∫ W in S_cov,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_wilson (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf)) +
      (∫ W in S_covᶜ,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_wilson (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf)) ∧
    0 ≤ ∫ W in S_covᶜ,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_wilson (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf) := by
  intro W_wilson S_cov
  have hW_cont : Continuous W_wilson :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      continuous_const.sub (F.continuous_wilsonPlaq.comp (continuous_plaquetteHolonomy4D G p))))
  have hW_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      W_wilson (gaugeTransform4D g U) = W_wilson U := fun g U ↦ by
    dsimp only [W_wilson]; congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform]
    congr 1; unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
    rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul, inv_mul_cancel,
      F.rep.ρ_one, Matrix.one_mul]
  have hΨ_cont : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a U V * W_wilson U :=
    ((continuous_stapledBlockKer_left G F.continuous_wilsonPlaq a V).mul hW_cont)
  have hfub : UVMultiscalePolymerDescent4D.stepStapledWeight G (Nf := Nf) (Nc := Nc)
      F.wilsonPlaq a W_wilson V = ∫ W : NonTreeLink4D Nc Nf → G,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_wilson (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf) := by
    unfold UVMultiscalePolymerDescent4D.stepStapledWeight
    exact integral_linkHaar4D_eq_nonTree_integral G hNf hΨ_cont fun g hgc U ↦ by
      rw [stapledBlockKer_intraBlock_gauge_inv G hNf F.continuous_wilsonPlaq
        (fun h u ↦ by
          unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
          rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul, inv_mul_cancel,
            F.rep.ρ_one, Matrix.one_mul]) a hgc U V, hW_gi g U]
  have hext := continuous_extendTreeOne_bscs (G := G) (Nc := Nc) (Nf := Nf)
  have hΦ_int : Integrable (fun W : NonTreeLink4D Nc Nf → G ↦
      stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_wilson (extendTreeOne W))
      (nonTreeHaar4D G Nc Nf) :=
    (hΨ_cont.comp hext).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS_open : IsOpen S_cov := by
    have heq : S_cov = ⋂ w : NonTreeLink4D Nc Nf,
        (fun W : NonTreeLink4D Nc Nf → G ↦
          faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w)) ⁻¹'
          expBall (faithfulRange F) (isClosed_faithfulRange F) r_f := by
      ext W; simp [S_cov]
    rw [heq]
    exact isOpen_iInter_of_finite fun w ↦
      (isOpen_expBall (faithfulRange F) (isClosed_faithfulRange F) hrf_chart).preimage
        ((continuous_faithfulOnto F).comp (continuous_const.mul (continuous_apply w)))
  refine ⟨?_, MeasureTheory.setIntegral_nonneg hS_open.measurableSet.compl fun W _ ↦
    mul_nonneg (stapledBlockKer_pos G F.continuous_wilsonPlaq a _ V).le (Real.exp_pos _).le⟩
  rw [hfub, ← MeasureTheory.integral_add_compl hS_open.measurableSet hΦ_int]

/-- **The logarithm of the ratio of two weights of the step against the logarithm of the ratio
    of the two chart integrals.** For every faithful carrier and every pair of coarse fields
    `V₁`, `V₂` whose chart integrals are positive, the two weights of the step are positive and
    `|log (W(V₁) / W(V₂)) - log (I(V₁) / I(V₂))|` is at most the larger of the two ratios of
    the integral over the complement of the chart set to the integral over the chart set. -/
theorem stepStapledWeight_wilson_log_ratio_le_max_compl_ratio
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) {r_f : ℝ}
    (hrf_chart : r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (V₁ V₂ : Link4D Nc → G) :
    let W_wilson : (Link4D Nf → G) → ℝ := fun U ↦
      Real.exp (-β * ∑ p : Plaquette4D Nf,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))
    let W_full : (Link4D Nc → G) → ℝ := fun V' ↦
      UVMultiscalePolymerDescent4D.stepStapledWeight G (Nf := Nf) (Nc := Nc)
        F.wilsonPlaq a W_wilson V'
    let S_cov_of : (Link4D Nc → G) → Set (NonTreeLink4D Nc Nf → G) := fun V' ↦
      { W | ∀ w : NonTreeLink4D Nc Nf,
        faithfulOnto F ((covSmoothQuarterNonTree F hNf V' w)⁻¹ * W w) ∈
          expBall (faithfulRange F) (isClosed_faithfulRange F) r_f }
    let I_block : (Link4D Nc → G) → ℝ := fun V' ↦
      ∫ W in S_cov_of V',
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' * W_wilson (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf)
    let I_comp : (Link4D Nc → G) → ℝ := fun V' ↦
      ∫ W in (S_cov_of V')ᶜ,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' * W_wilson (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf)
    0 < I_block V₁ → 0 < I_block V₂ →
      0 < W_full V₁ ∧ 0 < W_full V₂ ∧ 0 ≤ I_comp V₁ ∧ 0 ≤ I_comp V₂ ∧
      |Real.log (W_full V₁ / W_full V₂) - Real.log (I_block V₁ / I_block V₂)| ≤
        max (I_comp V₁ / I_block V₁) (I_comp V₂ / I_block V₂) := by
  intro W_wilson W_full S_cov_of I_block I_comp h1 h2
  obtain ⟨he1, hc1⟩ :=
    stepStapledWeight_wilson_eq_chartSet_add_compl G F hNf a β hrf_chart V₁
  obtain ⟨he2, hc2⟩ :=
    stepStapledWeight_wilson_eq_chartSet_add_compl G F hNf a β hrf_chart V₂
  have e1 : W_full V₁ = I_block V₁ + I_comp V₁ := he1
  have e2 : W_full V₂ = I_block V₂ + I_comp V₂ := he2
  have c1 : 0 ≤ I_comp V₁ := hc1
  have c2 : 0 ≤ I_comp V₂ := hc2
  obtain ⟨hf1, hf2, _, _, hb⟩ :=
    fullBlockIntegral_log_ratio_of_smallChart_and_complement h1 c1 h2 c2
  rw [e1, e2]
  exact ⟨hf1, hf2, c1, c2, hb⟩

/-! ### The complement cell by cell -/

/-- **The tail of the step is the sum of the exact sectors.** For a fine weight that is
    continuous, nonnegative, gauge invariant and supported on fields with every plaquette
    deficit at most `2 * δ_f`, with `144 * √δ_f ≤ r_w`, the tail of the step outside the chart
    region of radius `r_w` around the block background is the sum, over the nonempty sets `Ω`
    of coarse cells, of the exact sectors in which the cells of `Ω` are out of their charts and
    every other cell is in its chart. -/
theorem stepStapledNonChartTail_eq_sum_exactNonChartSector
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a₀ δ_f r_w : ℝ} (ha₀ : 0 ≤ a₀) (hδ_f : 0 < δ_f)
    (hrw_pos : 0 < r_w) (hrw_le : r_w ≤ faithfulChartExtRadius F)
    (hsep : 144 * Real.sqrt δ_f ≤ r_w)
    {W_cut : (Link4D Nf → G) → ℝ} (hWcut_cont : Continuous W_cut) (hWcut_nn : ∀ U, 0 ≤ W_cut U)
    (hWcut_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      W_cut (gaugeTransform4D g U) = W_cut U)
    (hWcut_supp : ∀ U : Link4D Nf → G, W_cut U ≠ 0 →
      ∀ p_f : Plaquette4D Nf,
        F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ 2 * δ_f)
    (V : Link4D Nc → G) :
    stepStapledNonChartTail G F hNf a₀ W_cut r_w V =
      ∑ Ω ∈ (Finset.univ : Finset (Finset (Site4D Nc))).erase ∅,
        stepStapledExactNonChartSector G F hNf a₀ W_cut r_w Ω V := by
  have h1 := stepStapledWeight_eq_nonTreeChart_add_tail G F hNf a₀ hWcut_cont hWcut_gi hrw_pos
    (hrw_le.trans (faithfulChartExtRadius_spec F).2.1) V
  have h2 := (stepStapledWeight_eq_chart_add_exactNonChart_sum G F hNf ha₀ hδ_f hrw_pos hrw_le
    hsep hWcut_cont hWcut_nn hWcut_gi hWcut_supp).1 V
  rw [h1] at h2
  exact add_left_cancel h2

/-- **The complement of the chart set, cell by cell, at the Wilson weight.** Let `V` be a
    coarse field whose quarter-angle shifts are at most `s ≤ 1 / 10`, `144 * √δ_f ≤ r_w` and
    `3 * r_w + 27 * s < r_f`. The integral of the block integrand at the Wilson weight over the
    complement of the chart set of radius `r_f` around the tree-fixed smooth background of `V`
    is at most the sum over the nonempty sets `Ω` of coarse cells of the exact sectors of the
    cut weight `coarseSmallFieldCutoff δ_f * W`, plus
    `linkKerCap G F a r ^ |L_c| * exp (-(β * δ_f))`. The integral over the coarse field of the
    sector of `Ω` is at most `(4 * (haarBumpMass G F (r_w / 12))⁻¹ *
    exp (-(a * r_w ^ 2 / 40))) ^ |Ω|` times the integral of the cut weight. -/
theorem setIntegral_compl_chartSet_wilson_le_sum_exactNonChartSector_add_roughCap
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    {a β δ_f s r_w r_f r : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (hδ_f : 0 < δ_f)
    (hrw_pos : 0 < r_w) (hrw_le : r_w ≤ faithfulChartExtRadius F)
    (hsep : 144 * Real.sqrt δ_f ≤ r_w) (hr : 0 < r)
    (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hrf_pos : 0 < r_f) (hrf_le : r_f ≤ faithfulChartExtRadius F)
    (hnest : 3 * r_w + 27 * s < r_f) :
    let W_wilson : (Link4D Nf → G) → ℝ := fun U ↦
      Real.exp (-β * ∑ p : Plaquette4D Nf,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))
    let W_cut : (Link4D Nf → G) → ℝ := fun U ↦
      coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f U * W_wilson U
    let S_cov : Set (NonTreeLink4D Nc Nf → G) :=
      { W | ∀ w : NonTreeLink4D Nc Nf,
        faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w) ∈
          expBall (faithfulRange F) (isClosed_faithfulRange F) r_f }
    (∫ W in S_covᶜ,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_wilson (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf)) ≤
      (∑ Ω ∈ (Finset.univ : Finset (Finset (Site4D Nc))).erase ∅,
        stepStapledExactNonChartSector G F hNf a W_cut r_w Ω V) +
        linkKerCap G F a r ^ Fintype.card (Link4D Nc) * Real.exp (-(β * δ_f)) ∧
    ∀ Ω : Finset (Site4D Nc),
      ∫ V' : Link4D Nc → G,
          stepStapledExactNonChartSector G F hNf a W_cut r_w Ω V' ∂(linkHaar4D G Nc) ≤
        (4 * (haarBumpMass G F (r_w / 12))⁻¹ * Real.exp (-(a * r_w ^ 2 / 40))) ^ Ω.card *
          ∫ U : Link4D Nf → G, W_cut U ∂(linkHaar4D G Nf) := by
  intro W_wilson W_cut S_cov
  classical
  have hw : Continuous F.wilsonPlaq := F.continuous_wilsonPlaq
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  obtain ⟨hχ_cont, hχ_gi, hχ_01, hχ_one, hχ_zero, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nf) hw (wilsonPlaq_conj_bscs F) hδ_f
  have hW_cont : Continuous W_wilson :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      continuous_const.sub (hw.comp (continuous_plaquetteHolonomy4D G p))))
  have hW_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      W_wilson (gaugeTransform4D g U) = W_wilson U := fun g U ↦ by
    dsimp only [W_wilson]; congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform]
    congr 1; unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
    rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul, inv_mul_cancel,
      F.rep.ρ_one, Matrix.one_mul]
  have hW_nn : ∀ U, 0 ≤ W_wilson U := fun U ↦ (Real.exp_pos _).le
  have hδsum_nn : ∀ U : Link4D Nf → G, 0 ≤ ∑ p : Plaquette4D Nf,
      ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) := fun U ↦
    Finset.sum_nonneg fun p _ ↦ wilsonDeficit_nonneg_bscs F _
  have hWcut_cont : Continuous W_cut := hχ_cont.mul hW_cont
  have hWcut_nn : ∀ U, 0 ≤ W_cut U := fun U ↦ mul_nonneg (hχ_01 U).1 (hW_nn U)
  have hWcut_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      W_cut (gaugeTransform4D g U) = W_cut U := fun g U ↦ by
    change coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f (gaugeTransform4D g U) *
        W_wilson (gaugeTransform4D g U) =
      coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f U * W_wilson U
    rw [hχ_gi g U, hW_gi g U]
  have hWcut_supp : ∀ U : Link4D Nf → G, W_cut U ≠ 0 →
      ∀ p_f : Plaquette4D Nf,
        F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ 2 * δ_f := by
    intro U hU p
    by_contra hp
    push Not at hp
    refine hU ?_
    change coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f U * W_wilson U = 0
    rw [hχ_zero U ⟨p, hp.le⟩, zero_mul]
  -- the part of the Wilson weight that the cutoff removes
  have hrough : ∀ U : Link4D Nf → G,
      (1 - coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f U) * W_wilson U ≤
        Real.exp (-(β * δ_f)) := by
    intro U
    by_cases hall : ∀ p : Plaquette4D Nf,
        F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p) ≤ δ_f
    · rw [hχ_one U hall, sub_self, zero_mul]
      exact (Real.exp_pos _).le
    · push Not at hall
      obtain ⟨p, hp⟩ := hall
      rw [hs1] at hp
      have h1 : W_wilson U ≤ Real.exp (-(β * δ_f)) := by
        change Real.exp (-β * ∑ q : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q))) ≤ Real.exp (-(β * δ_f))
        apply Real.exp_le_exp.mpr
        have hsingle : (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p) ≤
            ∑ q : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q)) :=
          Finset.single_le_sum
            (f := fun q ↦ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q))
            (fun q _ ↦ wilsonDeficit_nonneg_bscs F _) (Finset.mem_univ p)
        have h4 := mul_le_mul_of_nonneg_left (hp.le.trans hsingle) hβ
        linarith
      have h1' : 1 - coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f U ≤ 1 := by
        linarith [(hχ_01 U).1]
      calc (1 - coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f U) * W_wilson U
          ≤ 1 * W_wilson U := mul_le_mul_of_nonneg_right h1' (hW_nn U)
        _ = W_wilson U := one_mul _
        _ ≤ Real.exp (-(β * δ_f)) := h1
  have hrough_nn : ∀ U : Link4D Nf → G,
      0 ≤ (1 - coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f U) * W_wilson U := fun U ↦
    mul_nonneg (by linarith [(hχ_01 U).2]) (hW_nn U)
  -- continuity and integrability on the non-tree links
  have hext := continuous_extendTreeOne_bscs (G := G) (Nc := Nc) (Nf := Nf)
  have hK_cont : Continuous fun W : NonTreeLink4D Nc Nf → G ↦
      stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V :=
    (continuous_stapledBlockKer_left G hw a V).comp hext
  have hΦc_cont : Continuous fun W : NonTreeLink4D Nc Nf → G ↦
      stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_cut (extendTreeOne W) :=
    hK_cont.mul (hWcut_cont.comp hext)
  have hΦr_cont : Continuous fun W : NonTreeLink4D Nc Nf → G ↦
      stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
        ((1 - coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f (extendTreeOne W)) *
          W_wilson (extendTreeOne W)) :=
    hK_cont.mul (((continuous_const.sub hχ_cont).mul hW_cont).comp hext)
  have hΦc_int : Integrable (fun W : NonTreeLink4D Nc Nf → G ↦
      stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_cut (extendTreeOne W))
      (nonTreeHaar4D G Nc Nf) :=
    hΦc_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hΦr_int : Integrable (fun W : NonTreeLink4D Nc Nf → G ↦
      stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
        ((1 - coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f (extendTreeOne W)) *
          W_wilson (extendTreeOne W)))
      (nonTreeHaar4D G Nc Nf) :=
    hΦr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS_open : IsOpen S_cov := by
    have hrf_chart : r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F) :=
      hrf_le.trans (faithfulChartExtRadius_spec F).2.1
    have heq : S_cov = ⋂ w : NonTreeLink4D Nc Nf,
        (fun W : NonTreeLink4D Nc Nf → G ↦
          faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w)) ⁻¹'
          expBall (faithfulRange F) (isClosed_faithfulRange F) r_f := by
      ext W; simp [S_cov]
    rw [heq]
    exact isOpen_iInter_of_finite fun w ↦
      (isOpen_expBall (faithfulRange F) (isClosed_faithfulRange F) hrf_chart).preimage
        ((continuous_faithfulOnto F).comp (continuous_const.mul (continuous_apply w)))
  -- the cut part is under the tail, and the tail is the sum of the sectors
  have hcut_le : (∫ W in S_covᶜ,
      stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_cut (extendTreeOne W)
      ∂(nonTreeHaar4D G Nc Nf)) ≤ stepStapledNonChartTail G F hNf a W_cut r_w V :=
    setIntegral_compl_chartSet_le_stepStapledNonChartTail G F hNf a hWcut_cont hWcut_nn V
      hs_nn hs10 hs hrf_pos hrf_le hnest
  have htail_eq := stepStapledNonChartTail_eq_sum_exactNonChartSector G F hNf ha hδ_f hrw_pos
    hrw_le hsep hWcut_cont hWcut_nn hWcut_gi hWcut_supp V
  -- the removed part under the cap of the block kernel
  have hκ_pos : 0 < linkKerCap G F a r := linkKerCap_pos G F a hr
  have hCr_nn : 0 ≤ linkKerCap G F a r ^ Fintype.card (Link4D Nc) * Real.exp (-(β * δ_f)) :=
    mul_nonneg (pow_nonneg hκ_pos.le _) (Real.exp_pos _).le
  have hr_pt : ∀ W ∈ S_covᶜ,
      stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
        ((1 - coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f (extendTreeOne W)) *
          W_wilson (extendTreeOne W)) ≤
      linkKerCap G F a r ^ Fintype.card (Link4D Nc) * Real.exp (-(β * δ_f)) := fun W _ ↦
    mul_le_mul (stapledBlockKer_le_pow_linkKerCap G F ha hr (extendTreeOne W) V)
      (hrough (extendTreeOne W)) (hrough_nn (extendTreeOne W)) (pow_nonneg hκ_pos.le _)
  have hr_le : (∫ W in S_covᶜ,
      stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
        ((1 - coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f (extendTreeOne W)) *
          W_wilson (extendTreeOne W)) ∂(nonTreeHaar4D G Nc Nf)) ≤
      linkKerCap G F a r ^ Fintype.card (Link4D Nc) * Real.exp (-(β * δ_f)) := by
    have hmono := setIntegral_mono_on hΦr_int.integrableOn
      (integrableOn_const (hs := measure_ne_top _ _)) hS_open.measurableSet.compl hr_pt
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hmeas_le : (nonTreeHaar4D G Nc Nf).real S_covᶜ ≤ 1 := by
      rw [Measure.real]
      have h1 : (nonTreeHaar4D G Nc Nf) S_covᶜ ≤ (nonTreeHaar4D G Nc Nf) Set.univ :=
        measure_mono (Set.subset_univ _)
      rw [measure_univ] at h1
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    calc _ ≤ (nonTreeHaar4D G Nc Nf).real S_covᶜ *
          (linkKerCap G F a r ^ Fintype.card (Link4D Nc) * Real.exp (-(β * δ_f))) := hmono
      _ ≤ 1 * (linkKerCap G F a r ^ Fintype.card (Link4D Nc) * Real.exp (-(β * δ_f))) :=
          mul_le_mul_of_nonneg_right hmeas_le hCr_nn
      _ = _ := one_mul _
  have hsplitW : ∀ W : NonTreeLink4D Nc Nf → G,
      stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_wilson (extendTreeOne W) =
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_cut (extendTreeOne W) +
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
          ((1 - coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f (extendTreeOne W)) *
            W_wilson (extendTreeOne W)) := fun W ↦ by
    change _ = stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
        (coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f (extendTreeOne W) *
          W_wilson (extendTreeOne W)) + _
    ring
  refine ⟨?_, fun Ω ↦ (stepStapledWeight_eq_chart_add_exactNonChart_sum G F hNf ha hδ_f hrw_pos
    hrw_le hsep hWcut_cont hWcut_nn hWcut_gi hWcut_supp).2.2 Ω⟩
  calc (∫ W in S_covᶜ,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_wilson (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf))
      = ∫ W in S_covᶜ,
          (stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_cut (extendTreeOne W) +
            stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
              ((1 - coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f (extendTreeOne W)) *
                W_wilson (extendTreeOne W))) ∂(nonTreeHaar4D G Nc Nf) :=
        integral_congr_ae (Filter.Eventually.of_forall fun W ↦ hsplitW W)
    _ = (∫ W in S_covᶜ,
          stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_cut (extendTreeOne W)
          ∂(nonTreeHaar4D G Nc Nf)) +
        ∫ W in S_covᶜ,
          stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
            ((1 - coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f (extendTreeOne W)) *
              W_wilson (extendTreeOne W)) ∂(nonTreeHaar4D G Nc Nf) :=
        integral_add hΦc_int.integrableOn hΦr_int.integrableOn
    _ ≤ stepStapledNonChartTail G F hNf a W_cut r_w V +
          linkKerCap G F a r ^ Fintype.card (Link4D Nc) * Real.exp (-(β * δ_f)) :=
        add_le_add hcut_le hr_le
    _ = (∑ Ω ∈ (Finset.univ : Finset (Finset (Site4D Nc))).erase ∅,
          stepStapledExactNonChartSector G F hNf a W_cut r_w Ω V) +
          linkKerCap G F a r ^ Fintype.card (Link4D Nc) * Real.exp (-(β * δ_f)) := by
        rw [htail_eq]

/-! ### The sandwich for the weight of the step, with the two ratios complement over chart -/

/-- **The sandwich for the weight of the step, in relative form.** Under the conditions of the
    sandwich of root 1394 for the chart integrals
    (`covSmoothQuarter_effectiveAction_detRatio_rankMTail_of_gradBound`), the two weights of
    the step at the Wilson fine weight are positive, the two determinants are positive, and
    `log (W(V) / W(1))` differs from `-β * S_W(V) - (1 / 2) * (log det H_V - log det H_1)` by
    at most `(E_tot_g + E_tot_1) - log (1 - δ_tail)` plus the larger of the two ratios of the
    integral over the complement of the chart set to the integral over the chart set, at `V`
    and at the unit field. The statement takes no `ε`, no `τ` and no bound of the shifts: a
    bound of a complement integral enters as a bound of its ratio. -/
theorem stepStapledWeight_wilson_log_ratio_sandwich_relative
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    let F := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {β a δ_V η_g r_f θ : ℝ},
        0 < β → 1 ≤ a → 0 ≤ δ_V → 0 ≤ η_g →
        2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F →
        12 * Real.sqrt (2 * δ_V) + 8 * η_g ≤ 1 / 10 →
        1053 * Real.sqrt (2 * δ_V) ≤ 1 →
        0 < r_f → 32 * r_f ≤ 1 →
        r_f ≤ faithfulChartExtRadius F →
        0 < θ → θ < 1 →
        ∀ {V : Link4D Nc → G},
          (∀ p_c : Plaquette4D Nc, (L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V) →
          (∀ (z : Site4D Nc) (α p q : Fin 4), frobNorm (covCurvGrad F V z α p q) ≤ η_g) →
          200 * r_f ^ 2 +
            ((56 * δ_V + 8 * η_g) + 30 * r_f * (12 * Real.sqrt (2 * δ_V) + 8 * η_g) + 12000 * r_f ^ 3) +
            a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2 →
          (Fintype.card (Site4D Nc × CellNonTreeIdx) : ℝ) *
            (1 - θ) ^ (-(lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F) : ℝ) / 2) *
            Real.exp (-(θ * (min (β / 2691840) (a / 192) + F.c_R / 12) / 2) * r_f ^ 2) < 1 →
          let H := faithfulRange F
          let hCl := isClosed_faithfulRange F
          let I := Site4D Nc × CellNonTreeIdx
          let m : ℕ := lieDimSubgroup H hCl
          let c : ℝ := min (β / 2691840) (a / 192) + F.c_R / 12
          let S_W : ℝ := ∑ p_c : Plaquette4D Nc,
            ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
          let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
          let h₀_g : ℝ := 12 * Real.sqrt (2 * δ_V) + 8 * η_g
          let r_rem_g : ℝ := (56 * δ_V + 8 * η_g) + 30 * r_f * h₀_g + 12000 * r_f ^ 3
          let ε_link_g : ℝ := 200 * r_f ^ 2 + r_rem_g + a * (100 * r_f ^ 2) ^ 2
          let E_link_g : ℝ := 2 * ε_link_g * L_free +
            a * (r_rem_g / 2 + 10 * r_f * r_rem_g + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_rel_g : ℝ := (Fintype.card (Plaquette4D Nc) : ℝ) *
            (16 * (2 * η_g + 400 * δ_V) * (2 * Real.sqrt (2 * δ_V) + 2 * η_g + 400 * δ_V) +
              16 * δ_V ^ 2)
          let E_wilson_g : ℝ := β * (E_rel_g +
            (15 * η_g + 2450 * δ_V) * (Fintype.card (Link4D Nf) : ℝ) * r_f +
            240 * (3 * Real.sqrt (2 * δ_V) + 2 * η_g + r_f) *
              (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2)
          let E_tot_g : ℝ := E_wilson_g + (Fintype.card (Link4D Nc) : ℝ) * E_link_g +
            C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let r_rem1 : ℝ := 12000 * r_f ^ 3
          let ε_link1 : ℝ := 200 * r_f ^ 2 + r_rem1 + a * (100 * r_f ^ 2) ^ 2
          let E_link1 : ℝ := 2 * ε_link1 * L_free +
            a * (r_rem1 / 2 + 10 * r_f * r_rem1 + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_tot_1 : ℝ := β * (240 * r_f * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
            (Fintype.card (Link4D Nc) : ℝ) * E_link1 + C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let δ_tail : ℝ := (Fintype.card I : ℝ) * (1 - θ) ^ (-(m : ℝ) / 2) *
            Real.exp (-(θ * c / 2) * r_f ^ 2)
          let W_wilson : (Link4D Nf → G) → ℝ := fun U ↦
            Real.exp (-β * ∑ p : Plaquette4D Nf,
              ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))
          let W_full : (Link4D Nc → G) → ℝ := fun V' ↦
            UVMultiscalePolymerDescent4D.stepStapledWeight G (Nf := Nf) (Nc := Nc)
              F.wilsonPlaq a W_wilson V'
          let S_cov_of : (Link4D Nc → G) → Set (NonTreeLink4D Nc Nf → G) := fun V' ↦
            { W | ∀ w : NonTreeLink4D Nc Nf,
              faithfulOnto F ((covSmoothQuarterNonTree F hNf V' w)⁻¹ * W w) ∈ expBall H hCl r_f }
          let I_block : (Link4D Nc → G) → ℝ := fun V' ↦
            ∫ W in S_cov_of V',
              stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' * W_wilson (extendTreeOne W)
              ∂(nonTreeHaar4D G Nc Nf)
          let I_comp : (Link4D Nc → G) → ℝ := fun V' ↦
            ∫ W in (S_cov_of V')ᶜ,
              stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' * W_wilson (extendTreeOne W)
              ∂(nonTreeHaar4D G Nc Nf)
          let H_V := curvedQuadHessMat F hNf (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a
          let H_1 := curvedQuadHessMat F hNf
            (extendTreeOne (covSmoothQuarterNonTree F hNf (fun _ ↦ (1 : G)))) β a
          0 < W_full V ∧ 0 < W_full (fun _ ↦ 1) ∧ 0 < H_V.det ∧ 0 < H_1.det ∧
          |Real.log (W_full V / W_full (fun _ ↦ 1)) -
              (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))| ≤
            (E_tot_g + E_tot_1) + (-Real.log (1 - δ_tail)) +
              max (I_comp V / I_block V) (I_comp (fun _ ↦ 1) / I_block (fun _ ↦ 1)) := by
  intro F
  obtain ⟨C_J, hCJ_pos, hcore⟩ :=
    covSmoothQuarter_effectiveAction_detRatio_rankMTail_of_gradBound G L hfaith
  refine ⟨C_J, hCJ_pos, ?_⟩
  intro Nc Nf _ _ hNf β a δ_V η_g r_f θ hβ ha hδ_nn hη_nn hrad hδ_10 hδ_co hrf_pos hrf_32
    hrf_ext hθ0 hθ1 V hV hgrad hsmall_tot htail H hCl I m c S_W L_free h₀_g
    r_rem_g ε_link_g E_link_g E_rel_g E_wilson_g E_tot_g r_rem1 ε_link1 E_link1 E_tot_1 δ_tail
    W_wilson W_full S_cov_of I_block I_comp H_V H_1
  have hrf_chart : r_f ≤ haarChartRadius H hCl :=
    hrf_ext.trans (faithfulChartExtRadius_spec F).2.1
  obtain ⟨hdetV_pos, hdet1_pos, hIV_pos, hI1_pos, hrat_lo, hrat_hi⟩ :=
    hcore hNf hβ ha hδ_nn hη_nn hrad hδ_10 hδ_co hrf_pos hrf_32 hrf_chart hθ0 hθ1 hV hgrad
      hsmall_tot htail
  have h1mδ : 0 < 1 - δ_tail := by linarith
  have hlog_block : |Real.log (I_block V / I_block (fun _ ↦ 1)) -
      (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))| ≤
      (E_tot_g + E_tot_1) + (-Real.log (1 - δ_tail)) := by
    have hdet_log : Real.log ((H_1.det / H_V.det) ^ (1 / 2 : ℝ)) =
        -(1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det) := by
      rw [Real.log_rpow (div_pos hdet1_pos hdetV_pos), Real.log_div hdet1_pos.ne' hdetV_pos.ne']
      ring
    have hlo_log := Real.log_le_log (by positivity) hrat_lo
    have hhi_log := Real.log_le_log (div_pos hIV_pos hI1_pos) hrat_hi
    change Real.log ((1 - δ_tail) * Real.exp (-β * S_W - (E_tot_g + E_tot_1)) *
        (H_1.det / H_V.det) ^ (1 / 2 : ℝ)) ≤ Real.log (I_block V / I_block (fun _ ↦ 1)) at hlo_log
    change Real.log (I_block V / I_block (fun _ ↦ 1)) ≤
        Real.log ((1 - δ_tail)⁻¹ * Real.exp (-β * S_W + (E_tot_g + E_tot_1)) *
          (H_1.det / H_V.det) ^ (1 / 2 : ℝ)) at hhi_log
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul h1mδ.ne' (Real.exp_pos _).ne', Real.log_exp, hdet_log] at hlo_log
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (inv_pos.mpr h1mδ).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
      hdet_log] at hhi_log
    rw [abs_le]; constructor <;> linarith only [hlo_log, hhi_log]
  have hb := stepStapledWeight_wilson_log_ratio_le_max_compl_ratio G F hNf a β hrf_chart V
    (fun _ ↦ 1) hIV_pos hI1_pos
  have hfullV_pos : 0 < W_full V := hb.1
  have hfull1_pos : 0 < W_full (fun _ ↦ 1) := hb.2.1
  have hbridge : |Real.log (W_full V / W_full (fun _ ↦ 1)) -
      Real.log (I_block V / I_block (fun _ ↦ 1))| ≤
      max (I_comp V / I_block V) (I_comp (fun _ ↦ 1) / I_block (fun _ ↦ 1)) := hb.2.2.2.2
  refine ⟨hfullV_pos, hfull1_pos, hdetV_pos, hdet1_pos, ?_⟩
  have htri := abs_add_le
    (Real.log (W_full V / W_full (fun _ ↦ 1)) - Real.log (I_block V / I_block (fun _ ↦ 1)))
    (Real.log (I_block V / I_block (fun _ ↦ 1)) -
      (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det)))
  have hrew : (Real.log (W_full V / W_full (fun _ ↦ 1)) -
        Real.log (I_block V / I_block (fun _ ↦ 1))) +
      (Real.log (I_block V / I_block (fun _ ↦ 1)) -
        (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))) =
      Real.log (W_full V / W_full (fun _ ↦ 1)) -
        (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det)) := by ring
  rw [hrew] at htri
  linarith only [htri, hbridge, hlog_block]

/-! ### The coordinates of the fluctuation field -/

private noncomputable def coordIdxEquiv_bscs (I : Type*) [Fintype I] (m : ℕ) :
    I × Fin m ≃ Fin (Fintype.card I * m) :=
  ((Fintype.equivFin I).prodCongr (Equiv.refl (Fin m))).trans finProdFinEquiv

private noncomputable def fluctToCoord_bscs (I : Type*) [Fintype I] (m : ℕ)
    (ξ : I → EuclideanSpace ℝ (Fin m)) : Fin (Fintype.card I * m) → ℝ :=
  fun k ↦ (ξ ((coordIdxEquiv_bscs I m).symm k).1).ofLp ((coordIdxEquiv_bscs I m).symm k).2

private lemma measurePreserving_fluctToCoord_bscs (I : Type*) [Fintype I] (m : ℕ) :
    let e_meas : (I → EuclideanSpace ℝ (Fin m)) ≃ᵐ (Fin (Fintype.card I * m) → ℝ) :=
      (euclFlattenEquiv I m).trans
        (MeasurableEquiv.arrowCongr' (coordIdxEquiv_bscs I m) (MeasurableEquiv.refl ℝ))
    (∀ ξ : I → EuclideanSpace ℝ (Fin m), e_meas ξ = fluctToCoord_bscs I m ξ) ∧
    MeasurePreserving e_meas volume volume := by
  intro e_meas
  have hmp1 : MeasurePreserving (euclFlattenEquiv I m) volume volume := by
    let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    let me_eucl : EuclideanSpace ℝ (Fin m) ≃ᵐ (Fin m → ℝ) :=
      (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.toMeasurableEquiv
    have hm1 : MeasurePreserving (MeasurableEquiv.arrowCongr' eI me_eucl) volume volume :=
      MeasureTheory.volume_preserving_arrowCongr' eI me_eucl (PiLp.volume_preserving_ofLp (Fin m))
    let unc : ∀ n : ℕ, (Fin n → Fin m → ℝ) ≃ᵐ (Fin n × Fin m → ℝ) := fun n ↦
      { toFun := fun f p ↦ f p.1 p.2
        invFun := fun g i c ↦ g (i, c)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_pi_iff.mpr fun p ↦
          (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
        measurable_invFun := measurable_pi_iff.mpr fun i ↦
          measurable_pi_iff.mpr fun c ↦ measurable_pi_apply (i, c) }
    have hfun_unc : ∀ n : ℕ, MeasurePreserving (unc n) volume volume := by
      intro n; induction n with
      | zero =>
          let e1 : (Fin 0 → Fin m → ℝ) ≃ᵐ Unit :=
            MeasurableEquiv.ofUniqueOfUnique (Fin 0 → Fin m → ℝ) Unit
          let e2 : (Fin 0 × Fin m → ℝ) ≃ᵐ Unit :=
            MeasurableEquiv.ofUniqueOfUnique (Fin 0 × Fin m → ℝ) Unit
          have hm1' : MeasurePreserving e1 volume (Measure.dirac ()) :=
            MeasureTheory.volume_preserving_pi_empty (fun _ : Fin 0 ↦ Fin m → ℝ)
          have hm2' : MeasurePreserving e2 volume (Measure.dirac ()) :=
            MeasureTheory.volume_preserving_pi_empty (fun _ : Fin 0 × Fin m ↦ ℝ)
          have hcomp : unc 0 = e1.trans e2.symm := by
            ext f ⟨i, _⟩; exact Fin.elim0 i
          rw [hcomp]; exact hm2'.symm.comp hm1'
      | succ k ih =>
          let s1 : (Fin (k + 1) → Fin m → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin k → Fin m → ℝ) :=
            MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin m → ℝ) 0
          have hms1 : MeasurePreserving s1 volume volume :=
            MeasureTheory.measurePreserving_piFinSuccAbove
              (fun _ : Fin (k + 1) ↦ (volume : Measure (Fin m → ℝ))) 0
          let s2 : (Fin m → ℝ) × (Fin k → Fin m → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin k × Fin m → ℝ) :=
            (MeasurableEquiv.refl (Fin m → ℝ)).prodCongr (unc k)
          have hms2 : MeasurePreserving s2 volume volume :=
            (MeasurePreserving.id volume).prod ih
          let s3 : (Fin m → ℝ) × (Fin k × Fin m → ℝ) ≃ᵐ (Fin m ⊕ (Fin k × Fin m) → ℝ) :=
            (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ (Fin k × Fin m) ↦ ℝ)).symm
          have hms3 : MeasurePreserving s3 volume volume :=
            MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm
              (fun _ : Fin m ⊕ (Fin k × Fin m) ↦ ℝ)
          let eqvIdx : (Fin m ⊕ (Fin k × Fin m)) ≃ (Fin (k + 1) × Fin m) :=
            { toFun := fun s ↦ match s with
                | Sum.inl c => (0, c)
                | Sum.inr (i, c) => (i.succ, c)
              invFun := fun p ↦ Fin.cases (Sum.inl p.2) (fun i ↦ Sum.inr (i, p.2)) p.1
              left_inv := fun s ↦ by
                cases s with
                | inl c => rfl
                | inr ic => rcases ic with ⟨i, c⟩; simp
              right_inv := fun ⟨j, c⟩ ↦ by
                refine Fin.cases ?_ (fun i ↦ ?_) j <;> rfl }
          let s4 : (Fin m ⊕ (Fin k × Fin m) → ℝ) ≃ᵐ (Fin (k + 1) × Fin m → ℝ) :=
            MeasurableEquiv.arrowCongr' eqvIdx (MeasurableEquiv.refl ℝ)
          have hms4 : MeasurePreserving s4 volume volume :=
            MeasureTheory.volume_preserving_arrowCongr' eqvIdx (MeasurableEquiv.refl ℝ)
              (MeasurePreserving.id volume)
          have hfn : (unc (k + 1) : (Fin (k + 1) → Fin m → ℝ) → (Fin (k + 1) × Fin m → ℝ)) =
              s4 ∘ s3 ∘ s2 ∘ s1 := by
            funext f ⟨j, c⟩
            refine Fin.cases ?_ (fun i ↦ ?_) j <;> rfl
          change MeasurePreserving
            (unc (k + 1) : (Fin (k + 1) → Fin m → ℝ) → (Fin (k + 1) × Fin m → ℝ)) volume volume
          rw [hfn]
          exact hms4.comp (hms3.comp (hms2.comp hms1))
    have hm3 : MeasurePreserving
        (MeasurableEquiv.arrowCongr' (Equiv.prodCongrLeft fun _ : Fin m ↦ eI.symm)
          (MeasurableEquiv.refl ℝ)) volume volume :=
      MeasureTheory.volume_preserving_arrowCongr' (Equiv.prodCongrLeft fun _ : Fin m ↦ eI.symm)
        (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
    exact hm3.comp ((hfun_unc (Fintype.card I)).comp hm1)
  have hmp2 : MeasurePreserving
      (MeasurableEquiv.arrowCongr' (coordIdxEquiv_bscs I m) (MeasurableEquiv.refl ℝ))
      volume volume :=
    MeasureTheory.volume_preserving_arrowCongr' (coordIdxEquiv_bscs I m)
      (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  refine ⟨fun ξ ↦ ?_, hmp2.comp hmp1⟩
  funext k
  have h := (Fintype.equivFin I).symm_apply_apply ((coordIdxEquiv_bscs I m).symm k).1
  exact congrArg (fun i ↦ (ξ i).ofLp ((coordIdxEquiv_bscs I m).symm k).2) h

set_option maxHeartbeats 1600000 in
-- Large finite sum over 24 permutations and 8 face offsets plus 2nd-order Taylor remainder algebra.

/-! ### The chart integral between two closed expressions, and the complement ratios in closed form -/

/-- **The chart integral between two closed expressions.** Under the conditions of
    `covSmoothQuarter_effectiveAction_detRatio_rankMTail_of_gradBound` of root 1394, and with its
    conclusions, the chart integral at `V` lies between
    `Z_pref * exp (-β * S_W - E_tot_g) * ((1 - δ_tail) * G_V)` and
    `Z_pref * exp (-β * S_W + E_tot_g) * G_V`, and the chart integral at the unit field between
    `Z_pref * exp (-E_tot_1) * ((1 - δ_tail) * G_1)` and `Z_pref * exp (E_tot_1) * G_1`, where
    `Z_pref = (freeLinkPartition G F a ^ |L_c|)⁻¹ * haarChartConst ^ |NonTree|` and
    `G = (2 π) ^ (n / 2) * (√ det H)⁻¹`, `n = |I| * m`. These are the two-sided bounds of the
    proof of root 1394's theorem, stated. -/
theorem covSmoothQuarter_chartIntegral_absolute_bounds_of_gradBound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    let F := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {β a δ_V η_g r_f θ : ℝ},
        0 < β → 1 ≤ a → 0 ≤ δ_V → 0 ≤ η_g →
        2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F →
        12 * Real.sqrt (2 * δ_V) + 8 * η_g ≤ 1 / 10 →
        1053 * Real.sqrt (2 * δ_V) ≤ 1 →
        0 < r_f → 32 * r_f ≤ 1 →
        r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F) →
        0 < θ → θ < 1 →
        ∀ {V : Link4D Nc → G},
          (∀ p_c : Plaquette4D Nc, (L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V) →
          (∀ (z : Site4D Nc) (α p q : Fin 4), frobNorm (covCurvGrad F V z α p q) ≤ η_g) →
          200 * r_f ^ 2 +
            ((56 * δ_V + 8 * η_g) + 30 * r_f * (12 * Real.sqrt (2 * δ_V) + 8 * η_g) + 12000 * r_f ^ 3) +
            a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2 →
          (Fintype.card (Site4D Nc × CellNonTreeIdx) : ℝ) *
            (1 - θ) ^ (-(lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F) : ℝ) / 2) *
            Real.exp (-(θ * (min (β / 2691840) (a / 192) + F.c_R / 12) / 2) * r_f ^ 2) < 1 →
          let H := faithfulRange F
          let hCl := isClosed_faithfulRange F
          let I := Site4D Nc × CellNonTreeIdx
          let m : ℕ := lieDimSubgroup H hCl
          let c : ℝ := min (β / 2691840) (a / 192) + F.c_R / 12
          let S_W : ℝ := ∑ p_c : Plaquette4D Nc,
            ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
          let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
          let h₀_g : ℝ := 12 * Real.sqrt (2 * δ_V) + 8 * η_g
          let r_rem_g : ℝ := (56 * δ_V + 8 * η_g) + 30 * r_f * h₀_g + 12000 * r_f ^ 3
          let ε_link_g : ℝ := 200 * r_f ^ 2 + r_rem_g + a * (100 * r_f ^ 2) ^ 2
          let E_link_g : ℝ := 2 * ε_link_g * L_free +
            a * (r_rem_g / 2 + 10 * r_f * r_rem_g + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_rel_g : ℝ := (Fintype.card (Plaquette4D Nc) : ℝ) *
            (16 * (2 * η_g + 400 * δ_V) * (2 * Real.sqrt (2 * δ_V) + 2 * η_g + 400 * δ_V) +
              16 * δ_V ^ 2)
          let E_wilson_g : ℝ := β * (E_rel_g +
            (15 * η_g + 2450 * δ_V) * (Fintype.card (Link4D Nf) : ℝ) * r_f +
            240 * (3 * Real.sqrt (2 * δ_V) + 2 * η_g + r_f) *
              (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2)
          let E_tot_g : ℝ := E_wilson_g + (Fintype.card (Link4D Nc) : ℝ) * E_link_g +
            C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let r_rem1 : ℝ := 12000 * r_f ^ 3
          let ε_link1 : ℝ := 200 * r_f ^ 2 + r_rem1 + a * (100 * r_f ^ 2) ^ 2
          let E_link1 : ℝ := 2 * ε_link1 * L_free +
            a * (r_rem1 / 2 + 10 * r_f * r_rem1 + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_tot_1 : ℝ := β * (240 * r_f * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
            (Fintype.card (Link4D Nc) : ℝ) * E_link1 + C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let δ_tail : ℝ := (Fintype.card I : ℝ) * (1 - θ) ^ (-(m : ℝ) / 2) *
            Real.exp (-(θ * c / 2) * r_f ^ 2)
          let S_cov_of : (Link4D Nc → G) → Set (NonTreeLink4D Nc Nf → G) := fun V' ↦
            { W | ∀ w : NonTreeLink4D Nc Nf,
              faithfulOnto F ((covSmoothQuarterNonTree F hNf V' w)⁻¹ * W w) ∈ expBall H hCl r_f }
          let I_block : (Link4D Nc → G) → ℝ := fun V' ↦
            ∫ W in S_cov_of V',
              stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' *
                Real.exp (-β * ∑ p : Plaquette4D Nf,
                  ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
              ∂(nonTreeHaar4D G Nc Nf)
          let H_V := curvedQuadHessMat F hNf (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a
          let H_1 := curvedQuadHessMat F hNf
            (extendTreeOne (covSmoothQuarterNonTree F hNf (fun _ ↦ (1 : G)))) β a
          let Z_pref : ℝ := ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
            (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))
          let G_V : ℝ := (2 * Real.pi) ^ (((Fintype.card I * m : ℕ) : ℝ) / 2) *
            (Real.sqrt H_V.det)⁻¹
          let G_1 : ℝ := (2 * Real.pi) ^ (((Fintype.card I * m : ℕ) : ℝ) / 2) *
            (Real.sqrt H_1.det)⁻¹
          0 < H_V.det ∧ 0 < H_1.det ∧ 0 < I_block V ∧ 0 < I_block (fun _ ↦ 1) ∧
          (1 - δ_tail) * Real.exp (-β * S_W - (E_tot_g + E_tot_1)) *
              (H_1.det / H_V.det) ^ (1 / 2 : ℝ) ≤ I_block V / I_block (fun _ ↦ 1) ∧
          I_block V / I_block (fun _ ↦ 1) ≤
            (1 - δ_tail)⁻¹ * Real.exp (-β * S_W + (E_tot_g + E_tot_1)) *
              (H_1.det / H_V.det) ^ (1 / 2 : ℝ) ∧
          0 < Z_pref ∧
          Z_pref * Real.exp (-β * S_W - E_tot_g) * ((1 - δ_tail) * G_V) ≤ I_block V ∧
          I_block V ≤ Z_pref * Real.exp (-β * S_W + E_tot_g) * G_V ∧
          Z_pref * Real.exp (-E_tot_1) * ((1 - δ_tail) * G_1) ≤ I_block (fun _ ↦ 1) ∧
          I_block (fun _ ↦ 1) ≤ Z_pref * Real.exp E_tot_1 * G_1 := by
  intro F
  obtain ⟨C_J, hCJ_pos, hlog_J⟩ := haarExpJacobian_log_bound_of_simple L hfaith
  refine ⟨C_J, hCJ_pos, ?_⟩
  intro Nc Nf _ _ hNf β a δ_V η_g r_f θ hβ ha hδ_nn hη_nn hrad hδ_10 hδ_co hrf_pos hrf_32 hrf_chart
    hθ0 hθ1 V hV hgrad hsmall_tot htail H hCl I m c S_W L_free h₀_g r_rem_g ε_link_g E_link_g
    E_rel_g E_wilson_g E_tot_g r_rem1 ε_link1 E_link1 E_tot_1 δ_tail S_cov_of I_block H_V H_1 Z_pref G_V G_1
  have hrf_10 : r_f ≤ 1 / 10 := by linarith
  have hCJ_nn : 0 ≤ C_J := hCJ_pos.le
  have hrJ_10 : (1 / 10 : ℝ) ≤ 1 / 10 := le_rfl
  have hrf_J : r_f ≤ 1 / 10 := hrf_10
  have ha_pos : 0 < a := by linarith
  have hc_pos : 0 < c := by
    have hcR := F.hc_R_pos
    dsimp only [c]; exact add_pos (lt_min (by positivity) (by positivity)) (by positivity)
  have hδ_10' : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10 := by linarith
  have hco_V : ∀ x, c * (∑ i, x i ^ 2) ≤ dotProduct x (H_V.mulVec x) :=
    curvedQuadHessMat_smoothBackground_coercive_of_wilsonDeficit G F hNf hβ ha_pos hδ_nn hrad
      hδ_co hV
  have hco_1 : ∀ x, c * (∑ i, x i ^ 2) ≤ dotProduct x (H_1.mulVec x) := by
    have hc_le : c ≤ min (β / 46208) (a / 32) + F.c_R / 12 := by
      dsimp only [c]
      have h1 : min (β / 2691840) (a / 192) ≤ min (β / 46208) (a / 32) :=
        min_le_min (by linarith) (by linarith)
      linarith
    exact hco_one_of_le F hNf hβ ha_pos hc_le
  -- Pullback sandwich at `V` (general `η_g`) and at `V₀ = 1` (`δ_V = 0, η_g = 0`).
  obtain ⟨hV_lo, hV_hi⟩ := covSmoothQuarter_normalized_stapledSaddle_pullback_of_gradBound G F hNf
    hβ ha hδ_nn hη_nn hrad hδ_10 hrf_pos hrf_32 hrf_chart hrf_J hrJ_10 hCJ_nn hlog_J hV hgrad
    hsmall_tot
  have hV0_rad : 2 * Real.sqrt (2 * (0 : ℝ)) < faithfulChartExtRadius F := by
    simpa using (faithfulChartExtRadius_spec F).1
  have hV0_def : ∀ p_c : Plaquette4D Nc,
      (L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) p_c) ≤ 0 := by
    intro p_c; have hp : plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) p_c = 1 := by
      unfold plaquetteHolonomy4D; simp
    rw [hp]; change (L.repDim : ℝ) - charPlaq G F.rep 1 ≤ 0
    rw [charPlaq_one_dim F.rep, sub_self]
  have hV0_grad : ∀ (z : Site4D Nc) (α p q : Fin 4),
      covCurvGrad F (fun _ : Link4D Nc ↦ (1 : G)) z α p q = 0 := by
    intro z α p q
    unfold covCurvGrad coarseCurvMat
    simp only [coarseCurvVec_one, map_zero, ZeroMemClass.coe_zero, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero]
  have hsmall_1 : 200 * r_f ^ 2 +
      (48 * (0 : ℝ) + 30 * r_f * (12 * Real.sqrt (2 * 0)) + 12000 * r_f ^ 3) +
      a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2 := by
    have h1 : (0 : ℝ) ≤ (56 * δ_V + 8 * η_g) +
        30 * r_f * (12 * Real.sqrt (2 * δ_V) + 8 * η_g) := by positivity
    simp only [mul_zero, Real.sqrt_zero, zero_add]; linarith
  obtain ⟨h1_lo, h1_hi⟩ := covSmoothQuarter_normalized_stapledSaddle_pullback G F hNf hβ ha le_rfl
    hV0_rad (by norm_num) hrf_pos hrf_32 hrf_chart hrf_J hrJ_10 hCJ_nn hlog_J hV0_def hV0_grad
    hsmall_1
  have hSW1 : (∑ p_c : Plaquette4D Nc,
      ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) p_c))) = 0 :=
    Finset.sum_eq_zero fun p_c _ ↦ by
      have hp : plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) p_c = 1 := by
        unfold plaquetteHolonomy4D; simp
      rw [hp]; change (L.repDim : ℝ) - charPlaq G F.rep 1 = 0
      rw [charPlaq_one_dim F.rep, sub_self]
  simp only [hSW1, mul_zero, zero_mul, zero_sub, zero_add, add_zero, Real.sqrt_zero,
    show (0 : ℝ) ^ (3 / 2 : ℝ) = 0 from Real.zero_rpow (by norm_num)] at h1_lo h1_hi
  -- Evaluate both restricted Gaussian integrals `I_gauss_V` and `I_gauss_1` via `BIRT1` (`spd_gaussian_product_ball_tail_bound`).
  let E_sp := EuclideanSpace ℝ (Fin m)
  let B_fluct : Set (I → E_sp) := { ξ | ∀ i : I, ‖ξ i‖ < r_f }
  let coordIdx := coordIdxEquiv_bscs I m
  let n : ℕ := Fintype.card I * m
  have heval_gauss : ∀ (U_bg : Link4D Nf → G),
      let H_M := curvedQuadHessMat F hNf U_bg β a
      (∀ x, c * (∑ k, x k ^ 2) ≤ dotProduct x (H_M.mulVec x)) →
      let Q_M : (I → E_sp) → ℝ := fun ξ ↦
        let X_e : Link4D Nf → E_sp := extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))
        let X := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))
        (β / 2 : ℝ) * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_bg X_e p) ^ 2) +
        (a / 2 : ℝ) * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_bg X ℓ).1 ^ 2) +
        (F.c_R / 24 : ℝ) * (∑ i : I, ‖ξ i‖ ^ 2)
      0 < H_M.det ∧
      (1 - δ_tail) * ((2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H_M.det)⁻¹) ≤
        (∫ ξ in B_fluct, Real.exp (-Q_M ξ) ∂volume) ∧
      (∫ ξ in B_fluct, Real.exp (-Q_M ξ) ∂volume) ≤
        (2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H_M.det)⁻¹ := by
    intro U_bg H_M hco_M Q_M
    obtain ⟨hM_symm, hM_quad, _⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U_bg hβ.le ha_pos.le
    obtain ⟨hdet_pos, _, hbd_lo, hbd_hi⟩ := spd_gaussian_product_ball_tail_bound coordIdx H_M
      hM_symm hc_pos hrf_pos.le hθ0 hθ1 hco_M
    obtain ⟨he_eq, hmp⟩ := measurePreserving_fluctToCoord_bscs I m
    let e_meas := (euclFlattenEquiv I m).trans
      (MeasurableEquiv.arrowCongr' (coordIdxEquiv_bscs I m) (MeasurableEquiv.refl ℝ))
    let B_prod : Set (Fin n → ℝ) := { x | ∀ i : I, ∑ j : Fin m, x (coordIdx (i, j)) ^ 2 < r_f ^ 2 }
    have hpre : e_meas ⁻¹' B_prod = B_fluct := by
      ext ξ
      simp only [Set.mem_preimage, B_prod, B_fluct]
      refine forall_congr' fun i ↦ ?_
      have hsum_eq : (∑ j : Fin m, (e_meas ξ) (coordIdx (i, j)) ^ 2) = ‖ξ i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [he_eq ξ, Real.norm_eq_abs, sq_abs]
        dsimp only [fluctToCoord_bscs, coordIdx]
        rw [(coordIdxEquiv_bscs I m).symm_apply_apply (i, j)]
      rw [hsum_eq]
      constructor
      · intro hlt; nlinarith [norm_nonneg (ξ i), hrf_pos]
      · intro hlt; exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : 2 ≠ 0)
    have hmeas_Bp : MeasurableSet B_prod := by
      have hE_m : ∀ i : I, MeasurableSet
          { x : Fin n → ℝ | (∑ j : Fin m, x (coordIdx (i, j)) ^ 2) < r_f ^ 2 } :=
        fun i ↦ (isOpen_lt
          (continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply (coordIdx (i, j))).pow 2)
          continuous_const).measurableSet
      have heq : B_prod = ⋂ i : I,
          { x : Fin n → ℝ | (∑ j : Fin m, x (coordIdx (i, j)) ^ 2) < r_f ^ 2 } := by
        ext x; simp [B_prod]
      rw [heq]; exact MeasurableSet.iInter hE_m
    have hint_eq : (∫ ξ in B_fluct, Real.exp (-Q_M ξ) ∂volume) =
        ∫ x in B_prod, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H_M.mulVec x)) ∂volume := by
      have hmp_res : MeasurePreserving e_meas (volume.restrict B_fluct) (volume.restrict B_prod) := by
        rw [← hpre]; exact hmp.restrict_preimage hmeas_Bp
      have hcomp := hmp_res.integral_comp e_meas.measurableEmbedding
        (fun x : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H_M.mulVec x)))
      rw [← hcomp]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      have hξ : e_meas ξ = fluctToCoord_bscs I m ξ := he_eq ξ
      have hq : (1 / 2 : ℝ) * dotProduct (fluctToCoord_bscs I m ξ)
          (H_M.mulVec (fluctToCoord_bscs I m ξ)) = Q_M ξ := hM_quad ξ
      change Real.exp (-Q_M ξ) =
        Real.exp (-(1 / 2 : ℝ) * dotProduct (e_meas ξ) (H_M.mulVec (e_meas ξ)))
      rw [hξ, ← hq]; congr 1; ring
    rw [hint_eq]
    exact ⟨hdet_pos, hbd_lo, hbd_hi⟩
  obtain ⟨hdetV_pos, hGV_lo, hGV_hi⟩ := heval_gauss _ hco_V
  obtain ⟨hdet1_pos, hG1_lo, hG1_hi⟩ := heval_gauss _ hco_1
  have h1mδ : 0 < 1 - δ_tail := by linarith
  have hZ_pos : 0 < ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) :=
    mul_pos (inv_pos.mpr (pow_pos (freeLinkPartition_pos G F a).1 _))
      (pow_pos (haarChartConst_pos H hCl) _)
  have hfp_ne : freeLinkPartition G F a ≠ 0 := (freeLinkPartition_pos G F a).1.ne'
  have hch_ne : haarChartConst H hCl ≠ 0 := (haarChartConst_pos H hCl).ne'
  have h2pi_pos : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hIV_lo : (((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))) *
      Real.exp (-β * S_W - E_tot_g) *
      ((1 - δ_tail) * ((2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H_V.det)⁻¹)) ≤ I_block V :=
    (mul_le_mul_of_nonneg_left hGV_lo (by positivity)).trans hV_lo
  have hIV_hi : I_block V ≤ (((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))) *
      Real.exp (-β * S_W + E_tot_g) *
      ((2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H_V.det)⁻¹) :=
    hV_hi.trans (mul_le_mul_of_nonneg_left hGV_hi (by positivity))
  have hI1_lo : (((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))) *
      Real.exp (-E_tot_1) *
      ((1 - δ_tail) * ((2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹)) ≤
        I_block (fun _ ↦ 1) :=
    (mul_le_mul_of_nonneg_left hG1_lo (by positivity)).trans h1_lo
  have hI1_hi : I_block (fun _ ↦ 1) ≤ (((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))) *
      Real.exp E_tot_1 *
      ((2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹) :=
    h1_hi.trans (mul_le_mul_of_nonneg_left hG1_hi (by positivity))
  have hIV_pos : 0 < I_block V := lt_of_lt_of_le (by positivity) hIV_lo
  have hI1_pos : 0 < I_block (fun _ ↦ 1) := lt_of_lt_of_le (by positivity) hI1_lo
  have hdet_rpow : (H_1.det / H_V.det) ^ (1 / 2 : ℝ) = Real.sqrt H_1.det / Real.sqrt H_V.det := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div hdet1_pos.le]
  refine ⟨hdetV_pos, hdet1_pos, hIV_pos, hI1_pos, ?_, ?_, hZ_pos, hIV_lo, hIV_hi, hI1_lo, hI1_hi⟩
  · have hdiv := div_le_div₀ (by positivity) hIV_lo hI1_pos hI1_hi
    refine le_trans (le_of_eq ?_) hdiv
    rw [hdet_rpow, show -β * S_W - (E_tot_g + E_tot_1) = (-β * S_W - E_tot_g) - E_tot_1 by ring,
      Real.exp_sub]
    field_simp [hfp_ne, hch_ne, h2pi_pos.ne', (Real.sqrt_pos.mpr hdetV_pos).ne',
      (Real.sqrt_pos.mpr hdet1_pos).ne', (Real.exp_pos E_tot_1).ne']
  · have hdiv := div_le_div₀ (by positivity) hIV_hi (by positivity) hI1_lo
    refine hdiv.trans (le_of_eq ?_)
    rw [hdet_rpow, show -β * S_W + (E_tot_g + E_tot_1) = (-β * S_W + E_tot_g) - (-E_tot_1) by ring,
      Real.exp_sub]
    field_simp [hfp_ne, hch_ne, h2pi_pos.ne', (Real.sqrt_pos.mpr hdetV_pos).ne',
      (Real.sqrt_pos.mpr hdet1_pos).ne', (Real.exp_pos (-E_tot_1)).ne', h1mδ.ne']

/-- **The sandwich for the weight of the step, with the complement ratios in closed form.**
    Under the conditions of the chart-restricted sandwich, with `ε ≥ 0`, `τ > 0`, `12 * ε ≤ τ`,
    `r > 0`, a bound `s ≤ 1 / 10` of the quarter-angle shifts of `V` and
    `20 * τ + 3 * ε + 27 / 2 * s < r_f / 2`: the chart integrals at `V` and at the unit field are
    at least `L_V = Z_pref * exp (-β * S_W - E_tot_g) * ((1 - δ_tail) * (2 π) ^ (n / 2) *
    (√ det H_V)⁻¹)` and `L_1 = Z_pref * exp (-E_tot_1) * ((1 - δ_tail) * (2 π) ^ (n / 2) *
    (√ det H_1)⁻¹)`, both positive, and `log (W(V) / W(1))` differs from
    `-β * S_W(V) - (1 / 2) * (log det H_V - log det H_1)` by at most
    `(E_tot_g + E_tot_1) - log (1 - δ_tail) + max (Cap / L_V) (Cap / L_1)`,
    `Cap = chartComplementCap G F Nc a β ε τ r`. Every term of the bound is a closed
    expression of `a`, `β`, the radii, the Haar masses of two small balls, the free link
    partition, the chart constant and the two determinants. -/
theorem stepStapledWeight_wilson_log_ratio_sandwich_closedForm
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    let F := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {β a δ_V η_g r_f θ ε τ s r : ℝ},
        0 < β → 1 ≤ a → 0 ≤ δ_V → 0 ≤ η_g →
        2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F →
        12 * Real.sqrt (2 * δ_V) + 8 * η_g ≤ 1 / 10 →
        1053 * Real.sqrt (2 * δ_V) ≤ 1 →
        0 < r_f → 32 * r_f ≤ 1 →
        r_f ≤ faithfulChartExtRadius F →
        0 < θ → θ < 1 →
        0 ≤ ε → 0 < τ → 12 * ε ≤ τ → 0 < r → 0 ≤ s → s ≤ 1 / 10 →
        20 * τ + 3 * ε + 27 / 2 * s < 1 / 2 * r_f →
        ∀ {V : Link4D Nc → G},
          (∀ p_c : Plaquette4D Nc, (L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V) →
          (∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
            ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s) →
          (∀ (z : Site4D Nc) (α p q : Fin 4), frobNorm (covCurvGrad F V z α p q) ≤ η_g) →
          200 * r_f ^ 2 +
            ((56 * δ_V + 8 * η_g) + 30 * r_f * (12 * Real.sqrt (2 * δ_V) + 8 * η_g) + 12000 * r_f ^ 3) +
            a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2 →
          (Fintype.card (Site4D Nc × CellNonTreeIdx) : ℝ) *
            (1 - θ) ^ (-(lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F) : ℝ) / 2) *
            Real.exp (-(θ * (min (β / 2691840) (a / 192) + F.c_R / 12) / 2) * r_f ^ 2) < 1 →
          let H := faithfulRange F
          let hCl := isClosed_faithfulRange F
          let I := Site4D Nc × CellNonTreeIdx
          let m : ℕ := lieDimSubgroup H hCl
          let c : ℝ := min (β / 2691840) (a / 192) + F.c_R / 12
          let S_W : ℝ := ∑ p_c : Plaquette4D Nc,
            ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
          let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
          let h₀_g : ℝ := 12 * Real.sqrt (2 * δ_V) + 8 * η_g
          let r_rem_g : ℝ := (56 * δ_V + 8 * η_g) + 30 * r_f * h₀_g + 12000 * r_f ^ 3
          let ε_link_g : ℝ := 200 * r_f ^ 2 + r_rem_g + a * (100 * r_f ^ 2) ^ 2
          let E_link_g : ℝ := 2 * ε_link_g * L_free +
            a * (r_rem_g / 2 + 10 * r_f * r_rem_g + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_rel_g : ℝ := (Fintype.card (Plaquette4D Nc) : ℝ) *
            (16 * (2 * η_g + 400 * δ_V) * (2 * Real.sqrt (2 * δ_V) + 2 * η_g + 400 * δ_V) +
              16 * δ_V ^ 2)
          let E_wilson_g : ℝ := β * (E_rel_g +
            (15 * η_g + 2450 * δ_V) * (Fintype.card (Link4D Nf) : ℝ) * r_f +
            240 * (3 * Real.sqrt (2 * δ_V) + 2 * η_g + r_f) *
              (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2)
          let E_tot_g : ℝ := E_wilson_g + (Fintype.card (Link4D Nc) : ℝ) * E_link_g +
            C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let r_rem1 : ℝ := 12000 * r_f ^ 3
          let ε_link1 : ℝ := 200 * r_f ^ 2 + r_rem1 + a * (100 * r_f ^ 2) ^ 2
          let E_link1 : ℝ := 2 * ε_link1 * L_free +
            a * (r_rem1 / 2 + 10 * r_f * r_rem1 + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
          let E_tot_1 : ℝ := β * (240 * r_f * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
            (Fintype.card (Link4D Nc) : ℝ) * E_link1 + C_J * (Fintype.card I : ℝ) * r_f ^ 4
          let δ_tail : ℝ := (Fintype.card I : ℝ) * (1 - θ) ^ (-(m : ℝ) / 2) *
            Real.exp (-(θ * c / 2) * r_f ^ 2)
          let W_wilson : (Link4D Nf → G) → ℝ := fun U ↦
            Real.exp (-β * ∑ p : Plaquette4D Nf,
              ((L.repDim : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))
          let W_full : (Link4D Nc → G) → ℝ := fun V' ↦
            UVMultiscalePolymerDescent4D.stepStapledWeight G (Nf := Nf) (Nc := Nc)
              F.wilsonPlaq a W_wilson V'
          let S_cov_of : (Link4D Nc → G) → Set (NonTreeLink4D Nc Nf → G) := fun V' ↦
            { W | ∀ w : NonTreeLink4D Nc Nf,
              faithfulOnto F ((covSmoothQuarterNonTree F hNf V' w)⁻¹ * W w) ∈ expBall H hCl r_f }
          let I_block : (Link4D Nc → G) → ℝ := fun V' ↦
            ∫ W in S_cov_of V',
              stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' * W_wilson (extendTreeOne W)
              ∂(nonTreeHaar4D G Nc Nf)
          let Cap : ℝ := chartComplementCap G F Nc a β ε τ r
          let Z_pref : ℝ := ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
            (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))
          let H_V := curvedQuadHessMat F hNf (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a
          let H_1 := curvedQuadHessMat F hNf
            (extendTreeOne (covSmoothQuarterNonTree F hNf (fun _ ↦ (1 : G)))) β a
          let L_V : ℝ := Z_pref * Real.exp (-β * S_W - E_tot_g) *
            ((1 - δ_tail) * ((2 * Real.pi) ^ (((Fintype.card I * m : ℕ) : ℝ) / 2) *
              (Real.sqrt H_V.det)⁻¹))
          let L_1 : ℝ := Z_pref * Real.exp (-E_tot_1) *
            ((1 - δ_tail) * ((2 * Real.pi) ^ (((Fintype.card I * m : ℕ) : ℝ) / 2) *
              (Real.sqrt H_1.det)⁻¹))
          0 < W_full V ∧ 0 < W_full (fun _ ↦ 1) ∧ 0 < H_V.det ∧ 0 < H_1.det ∧
          0 < L_V ∧ L_V ≤ I_block V ∧ 0 < L_1 ∧ L_1 ≤ I_block (fun _ ↦ 1) ∧
          |Real.log (W_full V / W_full (fun _ ↦ 1)) -
              (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))| ≤
            (E_tot_g + E_tot_1) + (-Real.log (1 - δ_tail)) +
              max (Cap / L_V) (Cap / L_1) := by
  intro F
  obtain ⟨C_J, hCJ_pos, hcore⟩ :=
    covSmoothQuarter_chartIntegral_absolute_bounds_of_gradBound G L hfaith
  refine ⟨C_J, hCJ_pos, ?_⟩
  intro Nc Nf _ _ hNf β a δ_V η_g r_f θ ε τ s r hβ ha hδ_nn hη_nn hrad hδ_10 hδ_co hrf_pos hrf_32
    hrf_ext hθ0 hθ1 hε hτ hετ hr hs_nn hs10 hpeierls_small V hV hs hgrad hsmall_tot htail H hCl I
    m c S_W L_free h₀_g r_rem_g ε_link_g E_link_g E_rel_g E_wilson_g E_tot_g r_rem1 ε_link1
    E_link1 E_tot_1 δ_tail W_wilson W_full S_cov_of I_block Cap Z_pref H_V H_1 L_V L_1
  have hrf_chart : r_f ≤ haarChartRadius H hCl :=
    hrf_ext.trans (faithfulChartExtRadius_spec F).2.1
  obtain ⟨hdetV_pos, hdet1_pos, hIV_pos, hI1_pos, hrat_lo, hrat_hi, hZ_pos, hLV_le, _, hL1_le, _⟩ :=
    hcore hNf hβ ha hδ_nn hη_nn hrad hδ_10 hδ_co hrf_pos hrf_32 hrf_chart hθ0 hθ1 hV hgrad
      hsmall_tot htail
  have ha_pos : 0 < a := by linarith
  have h1mδ : 0 < 1 - δ_tail := by linarith
  have hlog_block : |Real.log (I_block V / I_block (fun _ ↦ 1)) -
      (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))| ≤
      (E_tot_g + E_tot_1) + (-Real.log (1 - δ_tail)) := by
    have hdet_log : Real.log ((H_1.det / H_V.det) ^ (1 / 2 : ℝ)) =
        -(1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det) := by
      rw [Real.log_rpow (div_pos hdet1_pos hdetV_pos), Real.log_div hdet1_pos.ne' hdetV_pos.ne']
      ring
    have hlo_log := Real.log_le_log (by positivity) hrat_lo
    have hhi_log := Real.log_le_log (div_pos hIV_pos hI1_pos) hrat_hi
    change Real.log ((1 - δ_tail) * Real.exp (-β * S_W - (E_tot_g + E_tot_1)) *
        (H_1.det / H_V.det) ^ (1 / 2 : ℝ)) ≤ Real.log (I_block V / I_block (fun _ ↦ 1)) at hlo_log
    change Real.log (I_block V / I_block (fun _ ↦ 1)) ≤
        Real.log ((1 - δ_tail)⁻¹ * Real.exp (-β * S_W + (E_tot_g + E_tot_1)) *
          (H_1.det / H_V.det) ^ (1 / 2 : ℝ)) at hhi_log
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul h1mδ.ne' (Real.exp_pos _).ne', Real.log_exp, hdet_log] at hlo_log
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (inv_pos.mpr h1mδ).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
      hdet_log] at hhi_log
    rw [abs_le]; constructor <;> linarith only [hlo_log, hhi_log]
  have hb := stepStapledWeight_wilson_log_ratio_le_max_compl_ratio G F hNf a β hrf_chart V
    (fun _ ↦ 1) hIV_pos hI1_pos
  have hfullV_pos : 0 < W_full V := hb.1
  have hfull1_pos : 0 < W_full (fun _ ↦ 1) := hb.2.1
  have hcompV_le : (∫ W in (S_cov_of V)ᶜ,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V * W_wilson (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf)) ≤ Cap :=
    setIntegral_compl_chartSet_wilson_le_chartComplementCap G F hNf V ha_pos hβ.le hε hτ hετ hr
      hs_nn hs10 hs hrf_pos hrf_ext hpeierls_small
  have hsh_1 : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F (fun _ : Link4D Nc ↦ (1 : G))) x η μ‖ ≤ 0 := by
    intro x η μ; unfold smoothQuarterLinShift
    simp only [coarseCurvVec_one, smul_zero, Finset.sum_const_zero, norm_zero, le_rfl]
  have hcomp1_le : (∫ W in (S_cov_of (fun _ ↦ 1))ᶜ,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) (fun _ ↦ 1) * W_wilson (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf)) ≤ Cap :=
    setIntegral_compl_chartSet_wilson_le_chartComplementCap G F hNf (fun _ ↦ 1) ha_pos hβ.le hε hτ
      hετ hr le_rfl (by norm_num) hsh_1 hrf_pos hrf_ext (by linarith only [hpeierls_small, hs_nn])
  have hCap_nn : 0 ≤ Cap := chartComplementCap_nonneg G F Nc a β ε hτ hr
  have h2pi_pos : 0 < (2 * Real.pi) ^ (((Fintype.card I * m : ℕ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hLV_pos : 0 < L_V :=
    mul_pos (mul_pos hZ_pos (Real.exp_pos _))
      (mul_pos h1mδ (mul_pos h2pi_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdetV_pos))))
  have hL1_pos : 0 < L_1 :=
    mul_pos (mul_pos hZ_pos (Real.exp_pos _))
      (mul_pos h1mδ (mul_pos h2pi_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdet1_pos))))
  have hLV : L_V ≤ I_block V := hLV_le
  have hL1 : L_1 ≤ I_block (fun _ ↦ 1) := hL1_le
  have hbridge : |Real.log (W_full V / W_full (fun _ ↦ 1)) -
      Real.log (I_block V / I_block (fun _ ↦ 1))| ≤ max (Cap / L_V) (Cap / L_1) :=
    hb.2.2.2.2.trans (max_le_max (div_le_div₀ hCap_nn hcompV_le hLV_pos hLV)
      (div_le_div₀ hCap_nn hcomp1_le hL1_pos hL1))
  refine ⟨hfullV_pos, hfull1_pos, hdetV_pos, hdet1_pos, hLV_pos, hLV, hL1_pos, hL1, ?_⟩
  have htri := abs_add_le
    (Real.log (W_full V / W_full (fun _ ↦ 1)) - Real.log (I_block V / I_block (fun _ ↦ 1)))
    (Real.log (I_block V / I_block (fun _ ↦ 1)) -
      (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det)))
  have hrew : (Real.log (W_full V / W_full (fun _ ↦ 1)) -
        Real.log (I_block V / I_block (fun _ ↦ 1))) +
      (Real.log (I_block V / I_block (fun _ ↦ 1)) -
        (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))) =
      Real.log (W_full V / W_full (fun _ ↦ 1)) -
        (-β * S_W - (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det)) := by ring
  rw [hrew] at htri
  linarith only [htri, hbridge, hlog_block]

end

end Aperanton.BlockStepComplementWithSmallBallNormalizerAndCellwiseTail4D
