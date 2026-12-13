/-
  Aperanton/FineFibreGaussianShift4D.lean -- THE FINE FIBRE OF THE SOFT BLOCK STEP AT ONE COARSE
  LINK: THE SECOND VARIATION OF THE COARSE WEIGHT IS A FIBRE MEAN PLUS `a²` TIMES A FIBRE
  VARIANCE; AND THE TILTED MEANS UNDER THE SHIFTS OF THE TORUS.

  The page: DOCS/III-OS-RESCALED-SCHEDULE-AND-FINE-FIBRE-4D-PREREGISTRATION.md, section 4
  (staked at 46adde33f9, before any line of this file).  Lane PRELIM, a fork of seat iii-5e,
  2026-11-20.  The name is the plan's (its Cut β-1); what the file holds is the exact part of
  that cut, and no Gaussian enclosure.

   FF0  `tiltedExpect4D_shiftConfig`, `tiltedExpect4D_site_independent`,
        `tilted_bulk_sum_cancels_of_shift_invariant`: a tilt that is invariant under the shifts
        of the torus has shift-invariant means, so the means of covariant site terms do not
        depend on the site; PB2c of `PolymerSoftBlockAndCovariantWalsh4D` with its two
        site-independence hypotheses derived.
   FF1  `hasDerivAt_ymExpect4D_param`: one domination lemma for a parameter under the Wilson
        expectation.
   FF2  `softFibreMean`, `softFibreVar`, `softFibreVar_nonneg`.
   FF3  `hasDerivAt_log_fibreWeight`, `hasDerivAt_softFibreMean`: for a weight
        `κ₀ · exp (a · f τ)`, the first variation of the logarithm of its Wilson mean is `a`
        times the fibre mean of `f'`, and the second is `a` times the fibre mean of `f''` plus
        `a²` times the fibre variance of `f'`.
   FF4  `second_variation_ge_first_cumulant`, `second_variation_ge_of_var_floor`.
   FF5  `softBlockKer_update`, `softBlockRest`, `coarseBoltzmann4D_eq_partition_mul`.
   FF6  `hasDerivAt_log_coarseBoltzmann4D_oneParam`,
        `hasDerivAt_coarse_first_variation_oneParam`: the block row on the matrix range of a
        simple group, one coarse link moved along a one-parameter subgroup.

  EVERY STATEMENT HERE HOLDS FOR THE CIRCLE ALSO (FF0 to FF5 are stated for every compact
  group).  The file separates no group from another and shortens no open statement of the
  lattice half.

  WHAT IS NOT PROVED.  A bound of the fibre variance; the Gaussian form of the fibre; (UNB);
  `hoffB`, `hrot`, `hUrsell4_lb`.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.PolymerSoftBlockAndCovariantWalsh4D
import Aperanton.KillingBasisForceIdentity4D

set_option linter.style.header false
set_option linter.style.setOption false

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.KillingBasisForceIdentity4D

namespace Aperanton.FineFibreGaussianShift4D

noncomputable section

/-! ## Part 0. FF0: the tilted means under the shifts of the torus -/

/-- **FF0a.**  If the tilt `R` is invariant under the shift by `v`, the tilted mean is invariant
under that shift. -/
theorem tiltedExpect4D_shiftConfig {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (b t : ℝ) {R : (Link4D N → G) → ℝ} (v : Site4D N)
    (hR : ∀ V : Link4D N → G, R (shiftConfig v V) = R V) (F : (Link4D N → G) → ℝ) :
    tiltedExpect4D G s b R t (fun V ↦ F (shiftConfig v V)) = tiltedExpect4D G s b R t F := by
  have hZ : wilsonPartition4D G s b N ≠ 0 := (wilsonPartition4D_pos G hs b N).ne'
  have h : (∫ V : Link4D N → G, wilsonBoltzmann4D s b V *
        (Real.exp (t * R (shiftConfig v V)) * F (shiftConfig v V)) ∂(linkHaar4D G N)) /
        wilsonPartition4D G s b N =
      (∫ V : Link4D N → G, wilsonBoltzmann4D s b V * (Real.exp (t * R V) * F V)
        ∂(linkHaar4D G N)) / wilsonPartition4D G s b N :=
    ymExpect4D_shiftConfig (G := G) s b v (fun V ↦ Real.exp (t * R V) * F V)
  have h2 := (div_left_inj' hZ).mp h
  unfold tiltedExpect4D
  congr 1
  calc (∫ V : Link4D N → G, tiltedBoltzmann4D G s b R t V * F (shiftConfig v V)
        ∂(linkHaar4D G N))
      = ∫ V : Link4D N → G, wilsonBoltzmann4D s b V *
          (Real.exp (t * R (shiftConfig v V)) * F (shiftConfig v V)) ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
        change Real.exp (wilsonAction4D s b V + t * R V) * F (shiftConfig v V) =
          Real.exp (wilsonAction4D s b V) *
            (Real.exp (t * R (shiftConfig v V)) * F (shiftConfig v V))
        rw [hR V, Real.exp_add]
        ring
    _ = ∫ V : Link4D N → G, wilsonBoltzmann4D s b V * (Real.exp (t * R V) * F V)
          ∂(linkHaar4D G N) := h2
    _ = ∫ V : Link4D N → G, tiltedBoltzmann4D G s b R t V * F V ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
        change Real.exp (wilsonAction4D s b V) * (Real.exp (t * R V) * F V) =
          Real.exp (wilsonAction4D s b V + t * R V) * F V
        rw [Real.exp_add]
        ring

/-- **FF0b.**  Under a tilt that is invariant under every shift, the tilted means of site terms
that are covariant under the shifts do not depend on the site. -/
theorem tiltedExpect4D_site_independent {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (b t : ℝ) {R : (Link4D N → G) → ℝ}
    (hR : ∀ (v : Site4D N) (V : Link4D N → G), R (shiftConfig v V) = R V)
    {r : Site4D N → (Link4D N → G) → ℝ}
    (hcov : ∀ (x v : Site4D N) (V : Link4D N → G), r (x + v) (shiftConfig v V) = r x V)
    (x : Site4D N) :
    tiltedExpect4D G s b R t (r x) = tiltedExpect4D G s b R t (r 0) := by
  have h := tiltedExpect4D_shiftConfig hs b t x (hR x) (r x)
  have hfun : (fun V : Link4D N → G ↦ r x (shiftConfig x V)) = r 0 := by
    funext V
    have h1 := hcov 0 x V
    rwa [zero_add] at h1
  rw [hfun] at h
  exact h.symm

/-- **FF0c.**  PB2c of the polymer module with its two site-independence hypotheses derived:
they follow from the invariance of the two tilts under the shifts and the covariance of the
site terms. -/
theorem tilted_bulk_sum_cancels_of_shift_invariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {L_c : ℕ} [NeZero L_c]
    {s : G → ℝ} (hs : Continuous s) (b t c₀ : ℝ)
    {R_h : (Link4D (boxHalf4D L_c) → G) → ℝ} {R_f : (Link4D (boxFull4D L_c) → G) → ℝ}
    (hRh : Continuous R_h) (hRf : Continuous R_f)
    (r_h : Site4D (boxHalf4D L_c) → (Link4D (boxHalf4D L_c) → G) → ℝ)
    (r_f : Site4D (boxFull4D L_c) → (Link4D (boxFull4D L_c) → G) → ℝ)
    (R_wind_h : (Link4D (boxHalf4D L_c) → G) → ℝ)
    (R_wind_f : (Link4D (boxFull4D L_c) → G) → ℝ)
    (hrh_cont : ∀ x, Continuous (r_h x)) (hrf_cont : ∀ x, Continuous (r_f x))
    (hwh_cont : Continuous R_wind_h) (hwf_cont : Continuous R_wind_f)
    (hRh_decomp : ∀ V, R_h V = (8 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_h x V) + R_wind_h V)
    (hRf_decomp : ∀ V, R_f V = (16 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_f x V) + R_wind_f V)
    (hRh_inv : ∀ (v : Site4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → G),
      R_h (shiftConfig v V) = R_h V)
    (hRf_inv : ∀ (v : Site4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → G),
      R_f (shiftConfig v V) = R_f V)
    (hrh_cov : ∀ (x v : Site4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → G),
      r_h (x + v) (shiftConfig v V) = r_h x V)
    (hrf_cov : ∀ (x v : Site4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → G),
      r_f (x + v) (shiftConfig v V) = r_f x V) :
    2 * tiltedExpect4D G s b R_h t R_h - tiltedExpect4D G s b R_f t R_f =
      16 * (L_c : ℝ) ^ 4 *
        (tiltedExpect4D G s b R_h t (r_h 0) - tiltedExpect4D G s b R_f t (r_f 0)) +
      (2 * tiltedExpect4D G s b R_h t R_wind_h - tiltedExpect4D G s b R_f t R_wind_f) :=
  tilted_bulk_sum_cancels_exact G hs b t c₀ hRh hRf r_h r_f R_wind_h R_wind_f hrh_cont
    hrf_cont hwh_cont hwf_cont hRh_decomp hRf_decomp
    (fun x ↦ tiltedExpect4D_site_independent hs b t hRh_inv hrh_cov x)
    (fun x ↦ tiltedExpect4D_site_independent hs b t hRf_inv hrf_cov x)

/-! ## Part 1. Real numbers -/

private lemma abs_exp_mul_le {a x y C0 C1 : ℝ} (hx : |x| ≤ C0) (hy : |y| ≤ C1) :
    |Real.exp (a * x) * (a * y)| ≤ Real.exp (|a| * C0) * (|a| * C1) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
  have h1 : a * x ≤ |a| * C0 := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg a))
  exact mul_le_mul (Real.exp_le_exp.mpr h1) (mul_le_mul_of_nonneg_left hy (abs_nonneg a))
    (by positivity) (Real.exp_pos _).le

private lemma abs_second_le {a x y z C0 C1 C2 : ℝ} (hx : |x| ≤ C0) (hy : |y| ≤ C1)
    (hz : |z| ≤ C2) :
    |Real.exp (a * x) * (a * y) * (a * y) + Real.exp (a * x) * (a * z)| ≤
      Real.exp (|a| * C0) * (|a| * C1) * (|a| * C1) + Real.exp (|a| * C0) * (|a| * C2) := by
  have h1 := abs_exp_mul_le (a := a) hx hy
  have h2 := abs_exp_mul_le (a := a) hx hz
  have h3 : |a * y| ≤ |a| * C1 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg a)
  calc |Real.exp (a * x) * (a * y) * (a * y) + Real.exp (a * x) * (a * z)|
      ≤ |Real.exp (a * x) * (a * y) * (a * y)| + |Real.exp (a * x) * (a * z)| :=
        abs_add_le _ _
    _ = |Real.exp (a * x) * (a * y)| * |a * y| + |Real.exp (a * x) * (a * z)| := by
        rw [abs_mul (Real.exp (a * x) * (a * y)) (a * y)]
    _ ≤ Real.exp (|a| * C0) * (|a| * C1) * (|a| * C1) + Real.exp (|a| * C0) * (|a| * C2) :=
        add_le_add (mul_le_mul h1 h3 (abs_nonneg _) ((abs_nonneg _).trans h1)) h2

private lemma var_nonneg_of_quadratic {A11 A1 D : ℝ} (hD : 0 < D)
    (h : ∀ m : ℝ, 0 ≤ A11 - 2 * m * A1 + m ^ 2 * D) : 0 ≤ A11 / D - (A1 / D) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = A1 / D := ⟨_, rfl⟩
  have hA1 : A1 = m * D := by rw [hm, div_mul_cancel₀ A1 hD.ne']
  have h1 := h m
  rw [hA1] at h1
  rw [← hm, sub_nonneg, le_div_iff₀ hD]
  nlinarith [h1]

private lemma var_floor_of_cross {v₀ A11 A1 D : ℝ} (hD : 0 < D)
    (h : v₀ * D ^ 2 ≤ A11 * D - A1 ^ 2) : v₀ ≤ A11 / D - (A1 / D) ^ 2 := by
  have h1 : A11 / D - (A1 / D) ^ 2 = (A11 * D - A1 ^ 2) / D ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hD.ne'), div_pow]
    have h2 : A11 / D * D ^ 2 = A11 * D := by
      rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hD.ne']
    have h3 : A1 ^ 2 / D ^ 2 * D ^ 2 = A1 ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hD.ne')
    linear_combination h2 - h3
  rw [h1, le_div_iff₀ (pow_pos hD 2)]
  exact h

private lemma second_variation_algebra {a A1 A11 A2 D : ℝ} (hD : D ≠ 0) :
    a * (A2 / D) + a ^ 2 * (A11 / D - (A1 / D) ^ 2) =
      ((a ^ 2 * A11 + a * A2) * D - a * A1 * (a * A1)) / D ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hD), div_pow]
  have h1 : A2 / D * D ^ 2 = A2 * D := by rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hD]
  have h2 : A11 / D * D ^ 2 = A11 * D := by rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hD]
  have h3 : A1 ^ 2 / D ^ 2 * D ^ 2 = A1 ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hD)
  linear_combination a * h1 + a ^ 2 * h2 - a ^ 2 * h3

/-! ## Part 2. FF1: one domination lemma; positivity -/

/-- The integral of a continuous positive function against the product Haar measure is
positive. -/
theorem integral_linkHaar4D_pos {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) (hpos : ∀ U, 0 < F U) :
    0 < ∫ U : Link4D N → G, F U ∂(linkHaar4D G N) := by
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
  have hle : ∀ U : Link4D N → G, F u₀ ≤ F U := fun U ↦ hu₀ (Set.mem_univ U)
  have hint : Integrable F (linkHaar4D G N) := integrable_continuous_linkHaar4D G hF
  have h := integral_mono (integrable_const _) hint hle
  simp only [integral_const, probReal_univ, one_smul] at h
  exact lt_of_lt_of_le (hpos u₀) h

/-- The Wilson mean of a continuous positive function is positive. -/
theorem ymExpect4D_pos_of_pos {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hpos : ∀ U, 0 < F U) : 0 < ymExpect4D G s β N F := by
  unfold ymExpect4D
  exact div_pos (integral_linkHaar4D_pos ((continuous_wilsonBoltzmann4D G hs β).mul hF)
    (fun U ↦ mul_pos (wilsonBoltzmann4D_pos s β U) (hpos U))) (wilsonPartition4D_pos G hs β N)

/-- **FF1.**  A parameter under the Wilson expectation: for a continuous weight `ρ` and a family
`g` with a derivative `g'` in the parameter, continuous in the configuration and bounded
uniformly, the mean of `ρ · g τ` has the derivative the mean of `ρ · g' t` at `t`. -/
theorem hasDerivAt_ymExpect4D_param {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {ρ : (Link4D N → G) → ℝ} (hρ : Continuous ρ)
    {g g' : ℝ → (Link4D N → G) → ℝ} (hg : ∀ t, Continuous (g t))
    (hg' : ∀ t, Continuous (g' t)) {C : ℝ} (hC : ∀ t U, |g' t U| ≤ C)
    (hd : ∀ t U, HasDerivAt (fun τ : ℝ ↦ g τ U) (g' t U) t) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ymExpect4D G s β N (fun U ↦ ρ U * g τ U))
      (ymExpect4D G s β N (fun U ↦ ρ U * g' t U)) t := by
  have hwρ : Continuous fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * ρ U :=
    (continuous_wilsonBoltzmann4D G hs β).mul hρ
  obtain ⟨B, hB⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Link4D N → G))).exists_bound_of_continuousOn
      hwρ.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (fun _ ↦ 1) (Set.mem_univ _))
  have h_bound : ∀ᵐ U ∂(linkHaar4D G N), ∀ τ ∈ (Set.univ : Set ℝ),
      ‖wilsonBoltzmann4D s β U * (ρ U * g' τ U)‖ ≤ B * C := by
    refine Filter.Eventually.of_forall fun U τ _ ↦ ?_
    have h1 : ‖wilsonBoltzmann4D s β U * ρ U‖ ≤ B := hB U (Set.mem_univ U)
    have h2 : ‖wilsonBoltzmann4D s β U * (ρ U * g' τ U)‖ =
        ‖wilsonBoltzmann4D s β U * ρ U‖ * |g' τ U| := by
      rw [← mul_assoc, norm_mul, Real.norm_eq_abs (g' τ U)]
    rw [h2]
    exact mul_le_mul h1 (hC τ U) (abs_nonneg _) hB0
  have h_diff : ∀ᵐ U ∂(linkHaar4D G N), ∀ τ ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun x : ℝ ↦ wilsonBoltzmann4D s β U * (ρ U * g x U))
        (wilsonBoltzmann4D s β U * (ρ U * g' τ U)) τ :=
    Filter.Eventually.of_forall fun U τ _ ↦ ((hd τ U).const_mul (ρ U)).const_mul _
  have hmain : HasDerivAt
      (fun τ : ℝ ↦ ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (ρ U * g τ U)
        ∂(linkHaar4D G N))
      (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (ρ U * g' t U) ∂(linkHaar4D G N)) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := linkHaar4D G N)
      (F := fun (τ : ℝ) (U : Link4D N → G) ↦ wilsonBoltzmann4D s β U * (ρ U * g τ U))
      (F' := fun (τ : ℝ) (U : Link4D N → G) ↦ wilsonBoltzmann4D s β U * (ρ U * g' τ U))
      (x₀ := t) (bound := fun _ ↦ B * C) Filter.univ_mem
      (Filter.Eventually.of_forall fun τ ↦
        ((continuous_wilsonBoltzmann4D G hs β).mul (hρ.mul (hg τ))).aestronglyMeasurable)
      (integrable_continuous_linkHaar4D G
        ((continuous_wilsonBoltzmann4D G hs β).mul (hρ.mul (hg t))))
      ((continuous_wilsonBoltzmann4D G hs β).mul (hρ.mul (hg' t))).aestronglyMeasurable
      h_bound (integrable_const _) h_diff).2
  exact hmain.div_const _

/-! ## Part 3. FF2: the fibre mean and the fibre variance -/

/-- The fibre mean of `F` under the fine Wilson measure weighted by `κ`. -/
def softFibreMean (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (κ F : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (fun U ↦ κ U * F U) / ymExpect4D G s β N κ

/-- The fibre variance of `F` under the fine Wilson measure weighted by `κ`. -/
def softFibreVar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (κ F : (Link4D N → G) → ℝ) : ℝ :=
  softFibreMean G s β κ (fun U ↦ F U ^ 2) - softFibreMean G s β κ F ^ 2

/-- **FF2.**  The fibre variance is not negative. -/
theorem softFibreVar_nonneg {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {κ F : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (hF : Continuous F) : 0 ≤ softFibreVar G s β κ F := by
  have hD : 0 < ymExpect4D G s β N κ := ymExpect4D_pos_of_pos hs β hκ hκpos
  have hκF : Continuous fun U : Link4D N → G ↦ κ U * F U := hκ.mul hF
  have hκF2 : Continuous fun U : Link4D N → G ↦ κ U * F U ^ 2 := hκ.mul (hF.pow 2)
  have key : ∀ m : ℝ, 0 ≤ ymExpect4D G s β N (fun U ↦ κ U * F U ^ 2) -
      2 * m * ymExpect4D G s β N (fun U ↦ κ U * F U) + m ^ 2 * ymExpect4D G s β N κ := by
    intro m
    have h0 : 0 ≤ ymExpect4D G s β N (fun U ↦ κ U * (F U - m) ^ 2) :=
      WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β N
        fun U ↦ mul_nonneg (hκpos U).le (sq_nonneg _)
    have hfun : (fun U : Link4D N → G ↦ κ U * (F U - m) ^ 2) =
        fun U ↦ (κ U * F U ^ 2 - 2 * m * (κ U * F U)) + m ^ 2 * κ U := by
      funext U
      ring
    have e1 : ymExpect4D G s β N
          (fun U ↦ (κ U * F U ^ 2 - 2 * m * (κ U * F U)) + m ^ 2 * κ U) =
        ymExpect4D G s β N (fun U ↦ κ U * F U ^ 2 - 2 * m * (κ U * F U)) +
          ymExpect4D G s β N (fun U ↦ m ^ 2 * κ U) :=
      WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
        (hκF2.sub (continuous_const.mul hκF)) (continuous_const.mul hκ)
    have e2 : ymExpect4D G s β N (fun U ↦ κ U * F U ^ 2 - 2 * m * (κ U * F U)) =
        ymExpect4D G s β N (fun U ↦ κ U * F U ^ 2) -
          ymExpect4D G s β N (fun U ↦ 2 * m * (κ U * F U)) :=
      WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hκF2 (continuous_const.mul hκF)
    have e3 : ymExpect4D G s β N (fun U ↦ 2 * m * (κ U * F U)) =
        2 * m * ymExpect4D G s β N (fun U ↦ κ U * F U) :=
      WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (2 * m) _
    have e4 : ymExpect4D G s β N (fun U ↦ m ^ 2 * κ U) = m ^ 2 * ymExpect4D G s β N κ :=
      WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (m ^ 2) κ
    rw [hfun, e1, e2, e3, e4] at h0
    exact h0
  exact var_nonneg_of_quadratic (A11 := ymExpect4D G s β N (fun U ↦ κ U * F U ^ 2))
    (A1 := ymExpect4D G s β N (fun U ↦ κ U * F U)) (D := ymExpect4D G s β N κ) hD key

/-- The quotient that the first variation produces is `a` times a fibre mean. -/
theorem first_variation_value (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (β a : ℝ) (κ₀ φ F : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * φ U) * (a * F U))) /
        ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * φ U)) =
      a * softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * φ U)) F := by
  have h1 : ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * φ U) * (a * F U))) =
      a * ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * φ U) * F U) := by
    have hfun : (fun U : Link4D N → G ↦ κ₀ U * (Real.exp (a * φ U) * (a * F U))) =
        fun U ↦ a * (κ₀ U * Real.exp (a * φ U) * F U) := by
      funext U
      ring
    rw [hfun]
    exact WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N a _
  rw [h1, mul_div_assoc]
  rfl

/-! ## Part 4. FF3: the two variations of the logarithm of the fibre weight -/

/-- The derivative of the fibre weight `τ ↦ E[κ₀ · exp (a · f τ)]`. -/
theorem hasDerivAt_fibreWeight {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β a : ℝ) {κ₀ : (Link4D N → G) → ℝ} (hκ : Continuous κ₀)
    {f f1 : ℝ → (Link4D N → G) → ℝ} (hf : ∀ t, Continuous (f t))
    (hf1 : ∀ t, Continuous (f1 t)) {C0 C1 : ℝ} (hC0 : ∀ t U, |f t U| ≤ C0)
    (hC1 : ∀ t U, |f1 t U| ≤ C1)
    (hd : ∀ t U, HasDerivAt (fun τ : ℝ ↦ f τ U) (f1 t U) t) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f τ U)))
      (ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U)))) t :=
  hasDerivAt_ymExpect4D_param hs β hκ
    (g := fun τ U ↦ Real.exp (a * f τ U))
    (g' := fun τ U ↦ Real.exp (a * f τ U) * (a * f1 τ U))
    (fun τ ↦ Real.continuous_exp.comp (continuous_const.mul (hf τ)))
    (fun τ ↦ (Real.continuous_exp.comp (continuous_const.mul (hf τ))).mul
      (continuous_const.mul (hf1 τ)))
    (C := Real.exp (|a| * C0) * (|a| * C1))
    (fun τ U ↦ abs_exp_mul_le (hC0 τ U) (hC1 τ U))
    (fun τ U ↦ ((hd τ U).const_mul a).exp) t

/-- **FF3a. THE FIRST VARIATION.**  The logarithm of the fibre weight has the derivative `a`
times the fibre mean of `f'`. -/
theorem hasDerivAt_log_fibreWeight {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β a : ℝ) {κ₀ : (Link4D N → G) → ℝ} (hκ : Continuous κ₀)
    (hκpos : ∀ U, 0 < κ₀ U)
    {f f1 : ℝ → (Link4D N → G) → ℝ} (hf : ∀ t, Continuous (f t))
    (hf1 : ∀ t, Continuous (f1 t)) {C0 C1 : ℝ} (hC0 : ∀ t U, |f t U| ≤ C0)
    (hC1 : ∀ t U, |f1 t U| ≤ C1)
    (hd : ∀ t U, HasDerivAt (fun τ : ℝ ↦ f τ U) (f1 t U) t) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ Real.log (ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f τ U))))
      (a * softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f1 t)) t := by
  have hpos : 0 < ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U)) :=
    ymExpect4D_pos_of_pos hs β
      (hκ.mul (Real.continuous_exp.comp (continuous_const.mul (hf t))))
      (fun U ↦ mul_pos (hκpos U) (Real.exp_pos _))
  have h : HasDerivAt
      (fun τ : ℝ ↦ Real.log (ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f τ U))))
      (ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U))) /
        ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U))) t :=
    (hasDerivAt_fibreWeight hs β a hκ hf hf1 hC0 hC1 hd t).log hpos.ne'
  rw [first_variation_value G s β a κ₀ (f t) (f1 t)] at h
  exact h

/-- **FF3b. THE SECOND VARIATION.**  The first variation `a · (fibre mean of f')` has the
derivative `a · (fibre mean of f'') + a² · (fibre variance of f')`. -/
theorem hasDerivAt_softFibreMean {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β a : ℝ) {κ₀ : (Link4D N → G) → ℝ} (hκ : Continuous κ₀)
    (hκpos : ∀ U, 0 < κ₀ U)
    {f f1 f2 : ℝ → (Link4D N → G) → ℝ} (hf : ∀ t, Continuous (f t))
    (hf1 : ∀ t, Continuous (f1 t)) (hf2 : ∀ t, Continuous (f2 t)) {C0 C1 C2 : ℝ}
    (hC0 : ∀ t U, |f t U| ≤ C0) (hC1 : ∀ t U, |f1 t U| ≤ C1) (hC2 : ∀ t U, |f2 t U| ≤ C2)
    (hd : ∀ t U, HasDerivAt (fun τ : ℝ ↦ f τ U) (f1 t U) t)
    (hd1 : ∀ t U, HasDerivAt (fun τ : ℝ ↦ f1 τ U) (f2 t U) t) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ a * softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f τ U)) (f1 τ))
      (a * softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f2 t) +
        a ^ 2 * softFibreVar G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f1 t)) t := by
  have hE : ∀ τ : ℝ, Continuous fun U : Link4D N → G ↦ Real.exp (a * f τ U) := fun τ ↦
    Real.continuous_exp.comp (continuous_const.mul (hf τ))
  have hWpos : 0 < ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U)) :=
    ymExpect4D_pos_of_pos hs β (hκ.mul (hE t)) (fun U ↦ mul_pos (hκpos U) (Real.exp_pos _))
  have hW := hasDerivAt_fibreWeight hs β a hκ hf hf1 hC0 hC1 hd t
  have hW1 : HasDerivAt
      (fun τ : ℝ ↦ ymExpect4D G s β N
        (fun U ↦ κ₀ U * (Real.exp (a * f τ U) * (a * f1 τ U))))
      (ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U) *
        (a * f1 t U) + Real.exp (a * f t U) * (a * f2 t U)))) t :=
    hasDerivAt_ymExpect4D_param hs β hκ
      (g := fun τ U ↦ Real.exp (a * f τ U) * (a * f1 τ U))
      (g' := fun τ U ↦ Real.exp (a * f τ U) * (a * f1 τ U) * (a * f1 τ U) +
        Real.exp (a * f τ U) * (a * f2 τ U))
      (fun τ ↦ (hE τ).mul (continuous_const.mul (hf1 τ)))
      (fun τ ↦ (((hE τ).mul (continuous_const.mul (hf1 τ))).mul
        (continuous_const.mul (hf1 τ))).add ((hE τ).mul (continuous_const.mul (hf2 τ))))
      (C := Real.exp (|a| * C0) * (|a| * C1) * (|a| * C1) +
        Real.exp (|a| * C0) * (|a| * C2))
      (fun τ U ↦ abs_second_le (hC0 τ U) (hC1 τ U) (hC2 τ U))
      (fun τ U ↦ (((hd τ U).const_mul a).exp).mul ((hd1 τ U).const_mul a)) t
  have hq : HasDerivAt
      (fun τ : ℝ ↦
        ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f τ U) * (a * f1 τ U))) /
          ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f τ U)))
      ((ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U) *
            (a * f1 t U) + Real.exp (a * f t U) * (a * f2 t U))) *
          ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U)) -
        ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U))) *
          ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U)))) /
        ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U)) ^ 2) t :=
    hW1.div hW hWpos.ne'
  have hfun : (fun τ : ℝ ↦
        a * softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f τ U)) (f1 τ)) =
      fun τ : ℝ ↦
        ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f τ U) * (a * f1 τ U))) /
          ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f τ U)) := by
    funext τ
    exact (first_variation_value G s β a κ₀ (f τ) (f1 τ)).symm
  have hW2 : ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U) *
        (a * f1 t U) + Real.exp (a * f t U) * (a * f2 t U))) =
      a ^ 2 * ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * f1 t U ^ 2) +
        a * ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * f2 t U) := by
    have hfun2 : (fun U : Link4D N → G ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U) *
          (a * f1 t U) + Real.exp (a * f t U) * (a * f2 t U))) =
        fun U ↦ a ^ 2 * (κ₀ U * Real.exp (a * f t U) * f1 t U ^ 2) +
          a * (κ₀ U * Real.exp (a * f t U) * f2 t U) := by
      funext U
      ring
    have hc1 : Continuous fun U : Link4D N → G ↦
        κ₀ U * Real.exp (a * f t U) * f1 t U ^ 2 := (hκ.mul (hE t)).mul ((hf1 t).pow 2)
    have hc2 : Continuous fun U : Link4D N → G ↦
        κ₀ U * Real.exp (a * f t U) * f2 t U := (hκ.mul (hE t)).mul (hf2 t)
    have e1 : ymExpect4D G s β N
          (fun U ↦ a ^ 2 * (κ₀ U * Real.exp (a * f t U) * f1 t U ^ 2) +
            a * (κ₀ U * Real.exp (a * f t U) * f2 t U)) =
        ymExpect4D G s β N (fun U ↦ a ^ 2 * (κ₀ U * Real.exp (a * f t U) * f1 t U ^ 2)) +
          ymExpect4D G s β N (fun U ↦ a * (κ₀ U * Real.exp (a * f t U) * f2 t U)) :=
      WilsonTimeSymmetries4D.ymExpect4D_add G hs β N (continuous_const.mul hc1)
        (continuous_const.mul hc2)
    have e2 : ymExpect4D G s β N
          (fun U ↦ a ^ 2 * (κ₀ U * Real.exp (a * f t U) * f1 t U ^ 2)) =
        a ^ 2 * ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * f1 t U ^ 2) :=
      WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (a ^ 2) _
    have e3 : ymExpect4D G s β N (fun U ↦ a * (κ₀ U * Real.exp (a * f t U) * f2 t U)) =
        a * ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * f2 t U) :=
      WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N a _
    rw [hfun2, e1, e2, e3]
  have hW1v : ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U))) =
      a * ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * f1 t U) := by
    have hfun3 : (fun U : Link4D N → G ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U))) =
        fun U ↦ a * (κ₀ U * Real.exp (a * f t U) * f1 t U) := by
      funext U
      ring
    rw [hfun3]
    exact WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N a _
  have hval : a * softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f2 t) +
        a ^ 2 * softFibreVar G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f1 t) =
      (ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U) *
            (a * f1 t U) + Real.exp (a * f t U) * (a * f2 t U))) *
          ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U)) -
        ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U))) *
          ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U)))) /
        ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U)) ^ 2 := by
    rw [hW2, hW1v]
    exact second_variation_algebra (a := a)
      (A1 := ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * f1 t U))
      (A11 := ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * f1 t U ^ 2))
      (A2 := ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * f2 t U))
      (D := ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U))) hWpos.ne'
  rw [hfun, hval]
  exact hq

/-! ## Part 5. FF4: the consumers -/

/-- **FF4a.**  The second variation is at least its first-cumulant value: integrating out the
fine links lowers the coarse stiffness. -/
theorem second_variation_ge_first_cumulant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β a : ℝ) {κ₀ : (Link4D N → G) → ℝ} (hκ : Continuous κ₀)
    (hκpos : ∀ U, 0 < κ₀ U)
    {f f1 f2 : ℝ → (Link4D N → G) → ℝ} (hf : ∀ t, Continuous (f t))
    (hf1 : ∀ t, Continuous (f1 t)) (hf2 : ∀ t, Continuous (f2 t)) {C0 C1 C2 : ℝ}
    (hC0 : ∀ t U, |f t U| ≤ C0) (hC1 : ∀ t U, |f1 t U| ≤ C1) (hC2 : ∀ t U, |f2 t U| ≤ C2)
    (hd : ∀ t U, HasDerivAt (fun τ : ℝ ↦ f τ U) (f1 t U) t)
    (hd1 : ∀ t U, HasDerivAt (fun τ : ℝ ↦ f1 τ U) (f2 t U) t) (t : ℝ) :
    ∃ d : ℝ, HasDerivAt
        (fun τ : ℝ ↦ a * softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f τ U)) (f1 τ))
        d t ∧
      a * softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f2 t) ≤ d :=
  ⟨_, hasDerivAt_softFibreMean hs β a hκ hκpos hf hf1 hf2 hC0 hC1 hC2 hd hd1 t,
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg a)
      (softFibreVar_nonneg hs β
        (hκ.mul (Real.continuous_exp.comp (continuous_const.mul (hf t))))
        (fun U ↦ mul_pos (hκpos U) (Real.exp_pos _)) (hf1 t)))⟩

/-- **FF4b.**  Under a floor of the fibre variance, written on the Wilson expectation with no
division, the second variation is at least the first-cumulant value plus `a²` times the
floor. -/
theorem second_variation_ge_of_var_floor {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β a : ℝ) {κ₀ : (Link4D N → G) → ℝ} (hκ : Continuous κ₀)
    (hκpos : ∀ U, 0 < κ₀ U)
    {f f1 f2 : ℝ → (Link4D N → G) → ℝ} (hf : ∀ t, Continuous (f t))
    (hf1 : ∀ t, Continuous (f1 t)) (hf2 : ∀ t, Continuous (f2 t)) {C0 C1 C2 : ℝ}
    (hC0 : ∀ t U, |f t U| ≤ C0) (hC1 : ∀ t U, |f1 t U| ≤ C1) (hC2 : ∀ t U, |f2 t U| ≤ C2)
    (hd : ∀ t U, HasDerivAt (fun τ : ℝ ↦ f τ U) (f1 t U) t)
    (hd1 : ∀ t U, HasDerivAt (fun τ : ℝ ↦ f1 τ U) (f2 t U) t) (t : ℝ) {v₀ : ℝ}
    (hv : v₀ * ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U)) ^ 2 ≤
      ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * f1 t U ^ 2) *
          ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U)) -
        ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * f1 t U) ^ 2) :
    ∃ d : ℝ, HasDerivAt
        (fun τ : ℝ ↦ a * softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f τ U)) (f1 τ))
        d t ∧
      a * softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f2 t) + a ^ 2 * v₀ ≤
        d := by
  refine ⟨_, hasDerivAt_softFibreMean hs β a hκ hκpos hf hf1 hf2 hC0 hC1 hC2 hd hd1 t, ?_⟩
  have hD : 0 < ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U)) :=
    ymExpect4D_pos_of_pos hs β
      (hκ.mul (Real.continuous_exp.comp (continuous_const.mul (hf t))))
      (fun U ↦ mul_pos (hκpos U) (Real.exp_pos _))
  have hvar : v₀ ≤ softFibreVar G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f1 t) :=
    var_floor_of_cross hD hv
  have h := mul_le_mul_of_nonneg_left hvar (sq_nonneg a)
  linarith

/-! ## Part 6. FF5: the soft block kernel at one coarse link -/

/-- The block kernel without the factor of the coarse link `ℓ₀`: the product of the link
kernels over the other coarse links, over one normalisation. -/
def softBlockRest (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (a : ℝ)
    (B : (Link4D Nf → G) → (Link4D Nc → G)) (ℓ₀ : Link4D Nc) (V : Link4D Nc → G)
    (U : Link4D Nf → G) : ℝ :=
  (∏ ℓ ∈ ({ℓ₀}ᶜ : Finset (Link4D Nc)), softLinkKer G s a (V ℓ) (B U ℓ)) / softLinkNorm G s a

theorem softBlockRest_pos {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (B : (Link4D Nf → G) → (Link4D Nc → G))
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → G) (U : Link4D Nf → G) :
    0 < softBlockRest G s a B ℓ₀ V U :=
  div_pos (Finset.prod_pos fun ℓ _ ↦ softLinkKer_pos G hs a (V ℓ) (B U ℓ))
    (softLinkNorm_pos G hs a)

theorem continuous_softBlockRest {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) {B : (Link4D Nf → G) → (Link4D Nc → G)}
    (hB : Continuous B) (ℓ₀ : Link4D Nc) (V : Link4D Nc → G) :
    Continuous (softBlockRest G s a B ℓ₀ V) := by
  change Continuous fun U : Link4D Nf → G ↦
    (∏ ℓ ∈ ({ℓ₀}ᶜ : Finset (Link4D Nc)), softLinkKer G s a (V ℓ) (B U ℓ)) /
      softLinkNorm G s a
  refine Continuous.div_const (continuous_finsetProd _ fun ℓ _ ↦ ?_) _
  exact (continuous_softLinkKer G hs a).comp
    (continuous_const.prodMk ((continuous_apply ℓ).comp hB))

/-- **FF5a.**  The block kernel at a coarse configuration changed at one link `ℓ₀`: the rest
times the exponential of `a` times the plaquette function of the link's factor. -/
theorem softBlockKer_update {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (B : (Link4D Nf → G) → (Link4D Nc → G)) (ℓ₀ : Link4D Nc)
    (V : Link4D Nc → G) (g : G) (U : Link4D Nf → G) :
    softBlockKer G s a B U (Function.update V ℓ₀ g) =
      softBlockRest G s a B ℓ₀ V U * Real.exp (a * s ((B U ℓ₀)⁻¹ * g)) := by
  unfold softBlockKer softBlockRest
  rw [Fintype.prod_eq_mul_prod_compl ℓ₀]
  have h1 : softLinkKer G s a (Function.update V ℓ₀ g ℓ₀) (B U ℓ₀) =
      Real.exp (a * s ((B U ℓ₀)⁻¹ * g)) / softLinkNorm G s a := by
    rw [Function.update_self]
    rfl
  have h2 : ∏ ℓ ∈ ({ℓ₀}ᶜ : Finset (Link4D Nc)),
        softLinkKer G s a (Function.update V ℓ₀ g ℓ) (B U ℓ) =
      ∏ ℓ ∈ ({ℓ₀}ᶜ : Finset (Link4D Nc)), softLinkKer G s a (V ℓ) (B U ℓ) := by
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    have hne : ℓ ≠ ℓ₀ := by simpa using hℓ
    rw [Function.update_of_ne hne]
  rw [h1, h2]
  ring

/-- **FF5b.**  The coarse weight is the fine partition function times the Wilson mean of the
kernel. -/
theorem coarseBoltzmann4D_eq_partition_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ) (V : Link4D Nc → G) :
    coarseBoltzmann4D G K s β V =
      wilsonPartition4D G s β Nf * ymExpect4D G s β Nf (fun U ↦ K U V) := by
  unfold coarseBoltzmann4D ymExpect4D
  rw [mul_comm (wilsonPartition4D G s β Nf),
    div_mul_cancel₀ _ (wilsonPartition4D_pos G hs β Nf).ne']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  exact mul_comm _ _

/-! ## Part 7. FF6: the block row on the matrix range of a simple group -/

/-- The coarse configuration with the link `ℓ₀` moved along the one-parameter subgroup of
`X`. -/
def coarseCurve {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ} (ℓ₀ : Link4D Nc)
    (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    Link4D Nc → carrierRange L :=
  Function.update V ℓ₀ (V ℓ₀ * oneParam L X t)

/-- The pairing of a matrix `A` with the factor of the coarse link `ℓ₀` on the fibre. -/
def fibrePair {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    (B : (Link4D Nf → carrierRange L) → (Link4D Nc → carrierRange L)) (ℓ₀ : Link4D Nc)
    (V : Link4D Nc → carrierRange L) (X : rangeTangent L)
    (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (t : ℝ)
    (U : Link4D Nf → carrierRange L) : ℝ :=
  trPair L A ((B U ℓ₀)⁻¹ * V ℓ₀ * oneParam L X t)

theorem continuous_fibrePair {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} {B : (Link4D Nf → carrierRange L) → (Link4D Nc → carrierRange L)}
    (hB : Continuous B) (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L)
    (X : rangeTangent L) (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (t : ℝ) :
    Continuous (fibrePair L B ℓ₀ V X A t) := by
  have h : Continuous fun U : Link4D Nf → carrierRange L ↦
      (B U ℓ₀)⁻¹ * V ℓ₀ * oneParam L X t :=
    (((continuous_apply ℓ₀).comp hB).inv.mul continuous_const).mul continuous_const
  exact (continuous_trPair L A).comp h

theorem abs_fibrePair_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (B : (Link4D Nf → carrierRange L) → (Link4D Nc → carrierRange L))
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L)
    (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (t : ℝ) (U : Link4D Nf → carrierRange L) :
    |fibrePair L B ℓ₀ V X A t U| ≤ entrySum A :=
  abs_trPair_le L A _

theorem hasDerivAt_fibrePair {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (B : (Link4D Nf → carrierRange L) → (Link4D Nc → carrierRange L))
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L)
    (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (t : ℝ) (U : Link4D Nf → carrierRange L) :
    HasDerivAt (fun τ : ℝ ↦ fibrePair L B ℓ₀ V X A τ U)
      (fibrePair L B ℓ₀ V X (X.1 * A) t U) t :=
  hasDerivAt_trPair L A ((B U ℓ₀)⁻¹ * V ℓ₀) X t

/-- The block kernel along the curve is the rest times the exponential of `a` times the
pairing with the identity matrix. -/
theorem softBlockKer_coarseCurve {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ)
    (B : (Link4D Nf → carrierRange L) → (Link4D Nc → carrierRange L)) (ℓ₀ : Link4D Nc)
    (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    (fun U : Link4D Nf → carrierRange L ↦
        softBlockKer (carrierRange L) (matrixPlaq L) a B U (coarseCurve L ℓ₀ V X t)) =
      fun U ↦ softBlockRest (carrierRange L) (matrixPlaq L) a B ℓ₀ V U *
        Real.exp (a * fibrePair L B ℓ₀ V X 1 t U) := by
  funext U
  have h := softBlockKer_update (matrixPlaq L) a B ℓ₀ V (V ℓ₀ * oneParam L X t) U
  rw [matrixPlaq_eq_trPair L, ← mul_assoc] at h
  exact h

/-- **FF6a. THE BLOCK ROW, FIRST VARIATION.**  The logarithm of the coarse weight of the soft
block kernel, one coarse link moved along a one-parameter subgroup: its derivative is `a` times
the fibre mean of the pairing with `X`. -/
theorem hasDerivAt_log_coarseBoltzmann4D_oneParam {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a β : ℝ)
    {B : (Link4D Nf → carrierRange L) → (Link4D Nc → carrierRange L)} (hB : Continuous B)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ Real.log (coarseBoltzmann4D (carrierRange L)
        (softBlockKer (carrierRange L) (matrixPlaq L) a B) (matrixPlaq L) β
        (coarseCurve L ℓ₀ V X τ)))
      (a * softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ softBlockKer (carrierRange L) (matrixPlaq L) a B U (coarseCurve L ℓ₀ V X t))
        (fibrePair L B ℓ₀ V X (X.1 * 1) t)) t := by
  have hs := continuous_matrixPlaq L
  have hZ : 0 < wilsonPartition4D (carrierRange L) (matrixPlaq L) β Nf :=
    wilsonPartition4D_pos (carrierRange L) hs β Nf
  have hκ := continuous_softBlockRest hs a hB ℓ₀ V
  have hκpos := softBlockRest_pos hs a B ℓ₀ V
  have hEpos : ∀ τ : ℝ, 0 < ymExpect4D (carrierRange L) (matrixPlaq L) β Nf
      (fun U ↦ softBlockRest (carrierRange L) (matrixPlaq L) a B ℓ₀ V U *
        Real.exp (a * fibrePair L B ℓ₀ V X 1 τ U)) := fun τ ↦
    ymExpect4D_pos_of_pos hs β
      (hκ.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_fibrePair L hB ℓ₀ V X 1 τ))))
      (fun U ↦ mul_pos (hκpos U) (Real.exp_pos _))
  have h := hasDerivAt_log_fibreWeight hs β a hκ hκpos
    (f := fibrePair L B ℓ₀ V X 1) (f1 := fibrePair L B ℓ₀ V X (X.1 * 1))
    (fun τ ↦ continuous_fibrePair L hB ℓ₀ V X 1 τ)
    (fun τ ↦ continuous_fibrePair L hB ℓ₀ V X (X.1 * 1) τ)
    (fun τ U ↦ abs_fibrePair_le L B ℓ₀ V X 1 τ U)
    (fun τ U ↦ abs_fibrePair_le L B ℓ₀ V X (X.1 * 1) τ U)
    (fun τ U ↦ hasDerivAt_fibrePair L B ℓ₀ V X 1 τ U) t
  have hfun : (fun τ : ℝ ↦ Real.log (coarseBoltzmann4D (carrierRange L)
        (softBlockKer (carrierRange L) (matrixPlaq L) a B) (matrixPlaq L) β
        (coarseCurve L ℓ₀ V X τ))) =
      fun τ : ℝ ↦ Real.log (wilsonPartition4D (carrierRange L) (matrixPlaq L) β Nf) +
        Real.log (ymExpect4D (carrierRange L) (matrixPlaq L) β Nf
          (fun U ↦ softBlockRest (carrierRange L) (matrixPlaq L) a B ℓ₀ V U *
            Real.exp (a * fibrePair L B ℓ₀ V X 1 τ U))) := by
    funext τ
    rw [coarseBoltzmann4D_eq_partition_mul hs β, softBlockKer_coarseCurve L a B ℓ₀ V X τ,
      Real.log_mul hZ.ne' (hEpos τ).ne']
  rw [hfun, softBlockKer_coarseCurve L a B ℓ₀ V X t]
  exact h.const_add _

/-- **FF6b. THE BLOCK ROW, SECOND VARIATION.**  The derivative of the first variation is `a`
times the fibre mean of the pairing with `X · X` plus `a²` times the fibre variance of the
pairing with `X`, the fibre taken with the kernel at the moved configuration. -/
theorem hasDerivAt_coarse_first_variation_oneParam {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a β : ℝ)
    {B : (Link4D Nf → carrierRange L) → (Link4D Nc → carrierRange L)} (hB : Continuous B)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ a * softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ softBlockKer (carrierRange L) (matrixPlaq L) a B U (coarseCurve L ℓ₀ V X τ))
        (fibrePair L B ℓ₀ V X (X.1 * 1) τ))
      (a * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ softBlockKer (carrierRange L) (matrixPlaq L) a B U
            (coarseCurve L ℓ₀ V X t))
          (fibrePair L B ℓ₀ V X (X.1 * (X.1 * 1)) t) +
        a ^ 2 * softFibreVar (carrierRange L) (matrixPlaq L) β
          (fun U ↦ softBlockKer (carrierRange L) (matrixPlaq L) a B U
            (coarseCurve L ℓ₀ V X t))
          (fibrePair L B ℓ₀ V X (X.1 * 1) t)) t := by
  have hs := continuous_matrixPlaq L
  have h := hasDerivAt_softFibreMean hs β a (continuous_softBlockRest hs a hB ℓ₀ V)
    (softBlockRest_pos hs a B ℓ₀ V)
    (f := fibrePair L B ℓ₀ V X 1) (f1 := fibrePair L B ℓ₀ V X (X.1 * 1))
    (f2 := fibrePair L B ℓ₀ V X (X.1 * (X.1 * 1)))
    (fun τ ↦ continuous_fibrePair L hB ℓ₀ V X 1 τ)
    (fun τ ↦ continuous_fibrePair L hB ℓ₀ V X (X.1 * 1) τ)
    (fun τ ↦ continuous_fibrePair L hB ℓ₀ V X (X.1 * (X.1 * 1)) τ)
    (fun τ U ↦ abs_fibrePair_le L B ℓ₀ V X 1 τ U)
    (fun τ U ↦ abs_fibrePair_le L B ℓ₀ V X (X.1 * 1) τ U)
    (fun τ U ↦ abs_fibrePair_le L B ℓ₀ V X (X.1 * (X.1 * 1)) τ U)
    (fun τ U ↦ hasDerivAt_fibrePair L B ℓ₀ V X 1 τ U)
    (fun τ U ↦ hasDerivAt_fibrePair L B ℓ₀ V X (X.1 * 1) τ U) t
  have hfun : (fun τ : ℝ ↦ a * softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ softBlockKer (carrierRange L) (matrixPlaq L) a B U (coarseCurve L ℓ₀ V X τ))
        (fibrePair L B ℓ₀ V X (X.1 * 1) τ)) =
      fun τ : ℝ ↦ a * softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ softBlockRest (carrierRange L) (matrixPlaq L) a B ℓ₀ V U *
          Real.exp (a * fibrePair L B ℓ₀ V X 1 τ U))
        (fibrePair L B ℓ₀ V X (X.1 * 1) τ) := by
    funext τ
    rw [softBlockKer_coarseCurve L a B ℓ₀ V X τ]
  rw [hfun, softBlockKer_coarseCurve L a B ℓ₀ V X t]
  exact h

end

end Aperanton.FineFibreGaussianShift4D
