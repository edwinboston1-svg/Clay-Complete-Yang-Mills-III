/-
  Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
  The marginal step of the ladder of block steps: midpoint convexity with a defect in the coarse
  displacement passes from a two-level density on a product of boxes to its integral over the
  fine box.  (UNB) is not proved; (A) is not proved; `hmgf` and `hoffB` are not proved.
-/
import Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D

/-!
# The marginal of a jointly midpoint-convex density keeps the coarse defect

WHAT THIS MODULE IS FOR.  The library derives `hoffB` from the increment bound `hmgf`
(`Aperanton.FarGeometryOneLemmaHmgfHoffB4D`, row `OL2`).  The chain of step 2.2 proves moment
bounds level by level along a tower of block steps (`Aperanton.` rows `SBCL`, `TSCM`, `MIST`).
At the top level the density of a fibre is Wilson's weight times a block kernel and its midpoint
strong convexity is row `TSCM`.  At every level below the top the weight is an EFFECTIVE weight:
an integral over the finer level.  This module proves the step that carries convexity through
that integral.

WHAT IT HOLDS, WITH NO ANALYTIC PREMISE, ON BOXES `[a, b]^D`.

* `SMSC1` (`neg_log_boxIterIntegral_midpoint_le`).  For three continuous functions with
  `Fm ((x + x') / 2) + c ≤ (F₁ x + F₂ x') / 2` on the box, the negative logarithms of the three
  box integrals of `exp (-F)` satisfy the same inequality with the same constant `c`.
* `SMSC2` (`boxMarginalNegLog_midpoint_le`) and `SMSC3`
  (`boxMarginalNegLog_strong_midpoint_convex_of_joint_schur`).  For a density `Φ x y` of a fine
  block `x` and a coarse variable `y`: if `Φ` is jointly midpoint convex with a defect
  `q (x - x') (y - y') / 8` and `qS v ≤ q u v` for every `u`, then
  `y ↦ -log ∫ exp (-Φ x y) dx` is midpoint convex with the defect `qS (y - y') / 8`.  For a
  quadratic `q` the largest such `qS` is the Schur complement of `q` onto the coarse block.
* `SMSC4` (`coarseBlock_subgaussian_mgf_of_joint_midpoint_convex`).  Under the law on the coarse
  box whose density is that integral, a function with the Lipschitz constant `L` has the
  centred moment bound `exp (L ^ 2 * t ^ 2 / κ)`, `κ` the modulus of the coarse defect (the
  library's Maurey bound, row `PLHJ2`, at the marginal).
* `SMSC5` (`gaussianTwoBlock_coarse_subgaussian_parallelSum`).  THE KNOWN ANSWER: for the
  quadratic two-block density `(κ₀ / 2) |x|² + (α / 2) |y - x|²` the modulus is the parallel sum
  `κ₀ α / (κ₀ + α)`, which is the exact precision of that Gaussian's marginal.

WHAT IT IS NOT.  It binds neither `ymExpect4D` nor `swapDefect4D`: it is a tool, and its
consumer is the hypothesis of row `MIST3` at a level below the top.  The joint midpoint
convexity of the two-level chart density of the tower is not proved here or elsewhere.
-/

namespace Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D

noncomputable section

/-! ## Section 0. The box integral: continuity in a parameter, positivity, constants -/

private lemma continuous_finCons_pair (D : ℕ) :
    Continuous (fun p : ℝ × (Fin D → ℝ) ↦ @Fin.cons D (fun _ ↦ ℝ) p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  refine @Fin.cases D (fun k ↦ Continuous fun p : ℝ × (Fin D → ℝ) ↦
    @Fin.cons D (fun _ ↦ ℝ) p.1 p.2 k) ?_ ?_ i
  · exact continuous_fst
  · intro j
    exact (continuous_apply j).comp continuous_snd

private lemma continuous_finCons_fixed (D : ℕ) (c : ℝ) :
    Continuous (fun xs : Fin D → ℝ ↦ @Fin.cons D (fun _ ↦ ℝ) c xs) := by
  refine continuous_pi fun i ↦ ?_
  refine @Fin.cases D (fun k ↦ Continuous fun xs : Fin D → ℝ ↦
    @Fin.cons D (fun _ ↦ ℝ) c xs k) ?_ ?_ i
  · exact continuous_const
  · intro j
    exact continuous_apply j

/-- Continuity of `y ↦ ∫ x in a..b, F y x` for a jointly continuous `F` on a pseudo-metric
    parameter space (by the compactness of the interval). -/
private lemma continuous_param_intervalIntegral
    {α : Type*} [PseudoMetricSpace α] (a b : ℝ) {F : α → ℝ → ℝ}
    (hF : Continuous (fun p : α × ℝ ↦ F p.1 p.2)) :
    Continuous (fun y : α ↦ ∫ x in a..b, F y x) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  rcases eq_or_ne a b with rfl | hab_ne
  · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    simp only [intervalIntegral.integral_same, dist_self]
    exact hε
  · have hlen_pos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab_ne.symm)
    set δ_f : ℝ := ε / (2 * |b - a|)
    have hδ_f : 0 < δ_f := div_pos hε (mul_pos zero_lt_two hlen_pos)
    have h_tube : ∀ x : ℝ, ∃ r > (0 : ℝ),
        ∀ y : α, dist y y₀ < r → ∀ x' : ℝ, dist x' x < r →
          |F y x' - F y₀ x'| < δ_f := fun x ↦ by
      have hcont_at : ContinuousAt (fun p : α × ℝ ↦ F p.1 p.2) (y₀, x) := hF.continuousAt
      rw [Metric.continuousAt_iff] at hcont_at
      obtain ⟨r, hr_pos, hr⟩ := hcont_at (δ_f / 2) (half_pos hδ_f)
      refine ⟨r, hr_pos, fun y hy x' hx' ↦ ?_⟩
      have h1 : dist (y, x') (y₀, x) < r := by
        rw [Prod.dist_eq]; exact max_lt hy hx'
      have h2 : dist (y₀, x') (y₀, x) < r := by
        rw [Prod.dist_eq, dist_self]; exact max_lt hr_pos hx'
      have d1 := hr h1
      have d2 := hr h2
      rw [Real.dist_eq] at d1 d2
      have htri := abs_sub_le (F y x') (F y₀ x) (F y₀ x')
      have hcomm := abs_sub_comm (F y₀ x') (F y₀ x)
      linarith
    choose rad hrad_pos hrad_bd using h_tube
    obtain ⟨t_fin, _, ht_cov⟩ := isCompact_uIcc (a := a) (b := b) |>.elim_nhds_subcover
      (fun x ↦ Metric.ball x (rad x))
      (fun x _ ↦ Metric.ball_mem_nhds x (hrad_pos x))
    rcases t_fin.eq_empty_or_nonempty with h_emp | h_ne
    · exfalso
      have hc := ht_cov (Set.left_mem_uIcc (a := a) (b := b))
      rw [h_emp] at hc
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.mem_empty_iff_false] at hc
    · set δ_y : ℝ := t_fin.inf' h_ne rad
      have hδ_y : 0 < δ_y := (Finset.lt_inf'_iff h_ne).mpr fun x _ ↦ hrad_pos x
      refine ⟨δ_y, hδ_y, fun y hy ↦ ?_⟩
      have hpt : ∀ x' ∈ Set.uIoc a b, ‖F y x' - F y₀ x'‖ ≤ δ_f := by
        intro x' hx'
        obtain ⟨x_c, hx_c_in, hx'_ball⟩ :=
          Set.mem_iUnion₂.mp (ht_cov (Set.uIoc_subset_uIcc hx'))
        have hy_lt : dist y y₀ < rad x_c := lt_of_lt_of_le hy (Finset.inf'_le rad hx_c_in)
        rw [Metric.mem_ball] at hx'_ball
        rw [Real.norm_eq_abs]
        exact (hrad_bd x_c y hy_lt x' hx'_ball).le
      have hint_y : IntervalIntegrable (F y) volume a b :=
        (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
      have hint_y0 : IntervalIntegrable (F y₀) volume a b :=
        (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_y hint_y0]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs] at hnorm
      have hprod : δ_f * |b - a| = ε / 2 := by
        dsimp only [δ_f]; field_simp [hlen_pos.ne']
      linarith

/-- **`SMSC0a`.** The box integral of a jointly continuous family is continuous in the
    parameter. -/
theorem continuous_boxIterIntegral_parameter
    {α : Type*} [PseudoMetricSpace α] :
    ∀ (D : ℕ) (a b : ℝ) {F : α → (Fin D → ℝ) → ℝ},
      Continuous (fun p : α × (Fin D → ℝ) ↦ F p.1 p.2) →
      Continuous (fun y : α ↦ boxIterIntegral D a b (F y))
  | 0, _, _, _, hF =>
      hF.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : α ↦ (@Fin.elim0 ℝ)))
  | D + 1, a, b, F, hF => by
      dsimp only [boxIterIntegral]
      refine continuous_param_intervalIntegral a b ?_
      refine continuous_boxIterIntegral_parameter D a b
        (F := fun (p : α × ℝ) xs ↦ F p.1 (Fin.cons p.2 xs)) ?_
      have hq1 : Continuous (fun q : (α × ℝ) × (Fin D → ℝ) ↦ q.1) := continuous_fst
      have hq2 : Continuous (fun q : (α × ℝ) × (Fin D → ℝ) ↦ q.2) := continuous_snd
      have hc1 : Continuous (fun q : (α × ℝ) × (Fin D → ℝ) ↦ q.1.1) :=
        continuous_fst.comp hq1
      have hc2 : Continuous (fun q : (α × ℝ) × (Fin D → ℝ) ↦ (q.1.2, q.2)) :=
        (continuous_snd.comp hq1).prodMk hq2
      exact hF.comp (hc1.prodMk ((continuous_finCons_pair D).comp hc2))

/-- **`SMSC0b`.** The box integral of a continuous function that is positive on the box is
    positive. -/
theorem boxIterIntegral_pos_of_continuous_pos
    {a b : ℝ} (hlt : a < b) :
    ∀ (D : ℕ) {f : (Fin D → ℝ) → ℝ},
      Continuous f →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 < f x) →
      0 < boxIterIntegral D a b f
  | 0, f, _, hpos => hpos Fin.elim0 (fun i ↦ Fin.elim0 i)
  | D + 1, f, hf_cont, hpos => by
      dsimp only [boxIterIntegral]
      let G : ℝ → ℝ := fun x₀ ↦ boxIterIntegral D a b (fun xs ↦ f (Fin.cons x₀ xs))
      have hG_cont : Continuous G :=
        continuous_boxIterIntegral_parameter D a b (hf_cont.comp (continuous_finCons_pair D))
      have hG_pos : ∀ x₀ ∈ Set.Icc a b, 0 < G x₀ := fun x₀ hx₀ ↦
        boxIterIntegral_pos_of_continuous_pos hlt D
          (hf_cont.comp (continuous_finCons_fixed D x₀))
          (fun xs hxs ↦ hpos (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i))
      obtain ⟨x_m, hx_m_mem, hx_m_min⟩ :=
        isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hlt.le) hG_cont.continuousOn
      have hcm : 0 < G x_m := hG_pos x_m hx_m_mem
      have hlo : (∫ _t in a..b, G x_m) ≤ ∫ x₀ in a..b, G x₀ :=
        intervalIntegral.integral_mono_on hlt.le
          ((continuous_const : Continuous fun _ : ℝ ↦
            G x_m).intervalIntegrable (μ := volume) a b)
          (hG_cont.intervalIntegrable a b) (fun t ht ↦ hx_m_min ht)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
      have hp : 0 < (b - a) * G x_m := mul_pos (sub_pos.mpr hlt) hcm
      linarith

/-- **`SMSC0c`.** A constant factor leaves the box integral. -/
theorem boxIterIntegral_const_mul_left
    (D : ℕ) (a b c : ℝ) {f : (Fin D → ℝ) → ℝ} (hf : Continuous f) :
    boxIterIntegral D a b (fun x ↦ c * f x) = c * boxIterIntegral D a b f := by
  induction D with
  | zero => rfl
  | succ n ih =>
    dsimp only [boxIterIntegral]
    have hpt : ∀ x₀ : ℝ,
        boxIterIntegral n a b (fun xs ↦ c * f (Fin.cons x₀ xs)) =
          c * boxIterIntegral n a b (fun xs ↦ f (Fin.cons x₀ xs)) :=
      fun x₀ ↦ ih (hf.comp (continuous_finCons_fixed n x₀))
    simp_rw [hpt]
    exact intervalIntegral.integral_const_mul c _

/-! ## Section 1 (`SMSC1`). Three functions on one box -/

private lemma neg_log_midpoint_of_sqrt_le {I₁ I₂ Im c : ℝ}
    (h₁ : 0 < I₁) (h₂ : 0 < I₂) (hm : 0 < Im)
    (h : Real.sqrt (I₁ * I₂) ≤ Real.exp (-c) * Im) :
    -Real.log Im + c ≤ (-Real.log I₁ + -Real.log I₂) / 2 := by
  have hsqrt_pos : 0 < Real.sqrt (I₁ * I₂) := Real.sqrt_pos.mpr (mul_pos h₁ h₂)
  have hlog := Real.log_le_log hsqrt_pos h
  rw [Real.log_sqrt (mul_pos h₁ h₂).le, Real.log_mul h₁.ne' h₂.ne',
    Real.log_mul (Real.exp_pos _).ne' hm.ne', Real.log_exp] at hlog
  linarith

/-- **`SMSC1` (`neg_log_boxIterIntegral_midpoint_le`).** Three continuous functions on the box
    `[a, b]^D` with `Fm ((x + x') / 2) + c ≤ (F₁ x + F₂ x') / 2` at every pair of points of the
    box: the negative logarithms of the box integrals of `exp (-F)` satisfy the same inequality
    with the same `c` (Prékopa–Leindler, row `PLHJ1b`). -/
theorem neg_log_boxIterIntegral_midpoint_le
    {a b : ℝ} (hlt : a < b) (D : ℕ) {F₁ F₂ Fm : (Fin D → ℝ) → ℝ}
    (h₁ : Continuous F₁) (h₂ : Continuous F₂) (hm : Continuous Fm) (c : ℝ)
    (hjoint : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      Fm (fun i ↦ (x i + x' i) / 2) + c ≤ (F₁ x + F₂ x') / 2) :
    -Real.log (boxIterIntegral D a b (fun x ↦ Real.exp (-Fm x))) + c ≤
      (-Real.log (boxIterIntegral D a b (fun x ↦ Real.exp (-F₁ x))) +
        -Real.log (boxIterIntegral D a b (fun x ↦ Real.exp (-F₂ x)))) / 2 := by
  have hg₁ : Continuous (fun x ↦ Real.exp (-F₁ x)) := Real.continuous_exp.comp h₁.neg
  have hg₂ : Continuous (fun x ↦ Real.exp (-F₂ x)) := Real.continuous_exp.comp h₂.neg
  have hgm : Continuous (fun x ↦ Real.exp (-Fm x)) := Real.continuous_exp.comp hm.neg
  have hh : Continuous (fun u : Fin D → ℝ ↦ Real.exp (-c) * Real.exp (-Fm u)) :=
    continuous_const.mul hgm
  have hmid : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      Real.sqrt (Real.exp (-F₁ x) * Real.exp (-F₂ y)) ≤
        Real.exp (-c) * Real.exp (-Fm (fun i ↦ (x i + y i) / 2)) := by
    intro x y hx hy
    have hj := hjoint x y hx hy
    have e1 : Real.exp (-F₁ x) * Real.exp (-F₂ y) = Real.exp (-F₁ x + -F₂ y) :=
      (Real.exp_add _ _).symm
    have e2 : Real.exp (-c) * Real.exp (-Fm (fun i ↦ (x i + y i) / 2)) =
        Real.exp (-c + -Fm (fun i ↦ (x i + y i) / 2)) := (Real.exp_add _ _).symm
    rw [e1, e2, ← Real.exp_half]
    exact Real.exp_le_exp.mpr (by linarith)
  have hPL := prekopa_leindler_box_pos_midpoint hlt D hg₁ hg₂ hh
    (fun x _ ↦ Real.exp_pos _) (fun y _ ↦ Real.exp_pos _) hmid
  rw [boxIterIntegral_const_mul_left D a b (Real.exp (-c)) hgm] at hPL
  exact neg_log_midpoint_of_sqrt_le
    (boxIterIntegral_pos_of_continuous_pos hlt D hg₁ (fun x _ ↦ Real.exp_pos _))
    (boxIterIntegral_pos_of_continuous_pos hlt D hg₂ (fun x _ ↦ Real.exp_pos _))
    (boxIterIntegral_pos_of_continuous_pos hlt D hgm (fun x _ ↦ Real.exp_pos _)) hPL

/-! ## Section 2 (`SMSC2`, `SMSC3`). A density of a fine block and a coarse variable -/

/-- The negative logarithm of the integral of `exp (-Φ x y)` over the fine box: the effective
    potential of the coarse variable `y`. -/
def boxMarginalNegLog (D : ℕ) (a b : ℝ) {Y : Type*} (Φ : (Fin D → ℝ) → Y → ℝ) (y : Y) : ℝ :=
  -Real.log (boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x y)))

/-- `exp` of minus the effective potential is the integral over the fine box. -/
theorem exp_neg_boxMarginalNegLog
    {a b : ℝ} (hlt : a < b) (D : ℕ) {Y : Type*} {Φ : (Fin D → ℝ) → Y → ℝ} (y : Y)
    (hΦ : Continuous fun x ↦ Φ x y) :
    Real.exp (-boxMarginalNegLog D a b Φ y) =
      boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x y)) := by
  unfold boxMarginalNegLog
  rw [neg_neg]
  exact Real.exp_log (boxIterIntegral_pos_of_continuous_pos hlt D
    (Real.continuous_exp.comp hΦ.neg) (fun x _ ↦ Real.exp_pos _))

/-- **`SMSC2` (`boxMarginalNegLog_midpoint_le`).** Three values `y`, `y'`, `ym` of the coarse
    variable with `Φ ((x + x') / 2) ym + c ≤ (Φ x y + Φ x' y') / 2` on the fine box: the
    effective potentials satisfy the same inequality. No structure is asked of the type of the
    coarse variable. -/
theorem boxMarginalNegLog_midpoint_le
    {a b : ℝ} (hlt : a < b) (D : ℕ) {Y : Type*} {Φ : (Fin D → ℝ) → Y → ℝ}
    {y y' ym : Y} (hy : Continuous fun x ↦ Φ x y) (hy' : Continuous fun x ↦ Φ x y')
    (hym : Continuous fun x ↦ Φ x ym) (c : ℝ)
    (hjoint : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      Φ (fun i ↦ (x i + x' i) / 2) ym + c ≤ (Φ x y + Φ x' y') / 2) :
    boxMarginalNegLog D a b Φ ym + c ≤
      (boxMarginalNegLog D a b Φ y + boxMarginalNegLog D a b Φ y') / 2 :=
  neg_log_boxIterIntegral_midpoint_le hlt D hy hy' hym c hjoint

/-- **`SMSC3` (`boxMarginalNegLog_strong_midpoint_convex_of_joint_schur`).** A density `Φ x y`
    that is jointly midpoint convex on a product of the fine box and a set `S` of coarse
    variables, with the defect `q (x - x') (y - y') / 8`, and a function `qS` of the coarse
    displacement below `q` at every fine displacement: the effective potential is midpoint
    convex on `S` with the defect `qS (y - y') / 8`. For a quadratic `q` the largest `qS` is
    the Schur complement of `q` onto the coarse block. -/
theorem boxMarginalNegLog_strong_midpoint_convex_of_joint_schur
    {a b : ℝ} (hlt : a < b) (D₁ D₂ : ℕ)
    {Φ : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ} (hΦ : ∀ y, Continuous fun x ↦ Φ x y)
    {q : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ} {qS : (Fin D₂ → ℝ) → ℝ}
    (hschur : ∀ u v, qS v ≤ q u v)
    {S : Set (Fin D₂ → ℝ)}
    (hjoint : ∀ x x' : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      ∀ y ∈ S, ∀ y' ∈ S,
        Φ (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) ≤
          (Φ x y + Φ x' y') / 2 - q (fun i ↦ x i - x' i) (fun j ↦ y j - y' j) / 8)
    {y y' : Fin D₂ → ℝ} (hy : y ∈ S) (hy' : y' ∈ S) :
    boxMarginalNegLog D₁ a b Φ (fun j ↦ (y j + y' j) / 2) ≤
      (boxMarginalNegLog D₁ a b Φ y + boxMarginalNegLog D₁ a b Φ y') / 2 -
        qS (fun j ↦ y j - y' j) / 8 := by
  have h := boxMarginalNegLog_midpoint_le hlt D₁ (hΦ y) (hΦ y') (hΦ fun j ↦ (y j + y' j) / 2)
    (qS (fun j ↦ y j - y' j) / 8) (fun x x' hx hx' ↦ by
      have hj := hjoint x x' hx hx' y hy y' hy'
      have hs := hschur (fun i ↦ x i - x' i) (fun j ↦ y j - y' j)
      linarith)
  linarith

/-! ## Section 3 (`SMSC4`). The moment bound of a function of the coarse block -/

/-- **`SMSC0d`.** The effective potential is continuous in the coarse variable. -/
theorem continuous_boxMarginalNegLog
    {a b : ℝ} (hlt : a < b) (D₁ D₂ : ℕ)
    {Φ : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ}
    (hΦ : Continuous (fun p : (Fin D₂ → ℝ) × (Fin D₁ → ℝ) ↦ Φ p.2 p.1)) :
    Continuous (boxMarginalNegLog D₁ a b Φ) := by
  have hI : Continuous (fun y : Fin D₂ → ℝ ↦
      boxIterIntegral D₁ a b (fun x ↦ Real.exp (-Φ x y))) :=
    continuous_boxIterIntegral_parameter D₁ a b
      (F := fun (y : Fin D₂ → ℝ) (x : Fin D₁ → ℝ) ↦ Real.exp (-Φ x y))
      (Real.continuous_exp.comp hΦ.neg)
  have hne : ∀ y : Fin D₂ → ℝ,
      boxIterIntegral D₁ a b (fun x ↦ Real.exp (-Φ x y)) ≠ 0 := fun y ↦
    (boxIterIntegral_pos_of_continuous_pos hlt D₁
      (Real.continuous_exp.comp
        (hΦ.comp (continuous_const.prodMk continuous_id)).neg)
      (fun x _ ↦ Real.exp_pos _)).ne'
  exact (hI.log hne).neg

/-- **`SMSC4` (`coarseBlock_subgaussian_mgf_of_joint_midpoint_convex`).** A jointly continuous
    density `Φ x y` on the product of a fine box and a coarse box that is jointly midpoint
    convex with the defect `(κ / 8) |y - y'|²` in the coarse displacement: under the law on the
    coarse box with the density `∫ exp (-Φ x y) dx`, a continuous function with the Lipschitz
    constant `L_lip` on the coarse box has the centred moment bound
    `exp (L_lip ^ 2 * t ^ 2 / κ)` at every `t`. -/
theorem coarseBlock_subgaussian_mgf_of_joint_midpoint_convex
    (D₁ D₂ : ℕ) {a b κ L_lip : ℝ} (hlt : a < b) (hκ : 0 < κ) (hL : 0 ≤ L_lip)
    {Φ : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ}
    (hΦ : Continuous (fun p : (Fin D₂ → ℝ) × (Fin D₁ → ℝ) ↦ Φ p.2 p.1))
    {f : (Fin D₂ → ℝ) → ℝ} (hf : Continuous f)
    (hjoint : ∀ x x' : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      ∀ y y' : Fin D₂ → ℝ, (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
        Φ (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) ≤
          (Φ x y + Φ x' y') / 2 - (κ / 8) * ∑ j : Fin D₂, (y j - y' j) ^ 2)
    (hf_lip : ∀ y y' : Fin D₂ → ℝ, (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      |f y - f y'| ≤ L_lip * Real.sqrt (∑ j : Fin D₂, (y j - y' j) ^ 2))
    (t : ℝ) :
    boxProbExpect D₂ a b (boxMarginalNegLog D₁ a b Φ)
        (fun y ↦ Real.exp (t * (f y -
          boxProbExpect D₂ a b (boxMarginalNegLog D₁ a b Φ) f))) ≤
      Real.exp (L_lip ^ 2 * t ^ 2 / κ) := by
  have hslice : ∀ y : Fin D₂ → ℝ, Continuous fun x ↦ Φ x y := fun y ↦
    hΦ.comp (continuous_const.prodMk continuous_id)
  have hG_sc : ∀ y y' : Fin D₂ → ℝ,
      (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      boxMarginalNegLog D₁ a b Φ (fun j ↦ (y j + y' j) / 2) ≤
        (boxMarginalNegLog D₁ a b Φ y + boxMarginalNegLog D₁ a b Φ y') / 2 -
          (κ / 8) * ∑ j : Fin D₂, (y j - y' j) ^ 2 := by
    intro y y' hy hy'
    have h := boxMarginalNegLog_midpoint_le hlt D₁ (hslice y) (hslice y')
      (hslice fun j ↦ (y j + y' j) / 2) ((κ / 8) * ∑ j : Fin D₂, (y j - y' j) ^ 2)
      (fun x x' hx hx' ↦ by
        have hj := hjoint x x' hx hx' y y' hy hy'
        linarith)
    linarith
  have hM := maurey_box_strong_midpoint_convex_subgaussian_mgf D₂ hlt hκ hL
    (continuous_boxMarginalNegLog hlt D₁ D₂ hΦ) hf hG_sc hf_lip t
  exact hM.2

/-! ## Section 4 (`SMSC5`). The known answer: two quadratic blocks and the parallel sum -/

/-- The quadratic density of a fine block with the stiffness `κ₀` tied to a coarse block by a
    penalty of the sharpness `α`. -/
def gaussianTwoBlock (D : ℕ) (κ₀ α : ℝ) (x y : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, ((κ₀ / 2) * x i ^ 2 + (α / 2) * (y i - x i) ^ 2)

private lemma parallelSum_le_coord {κ₀ α : ℝ} (hκ₀ : 0 < κ₀) (hα : 0 < α) (u v : ℝ) :
    κ₀ * α / (κ₀ + α) * v ^ 2 ≤ κ₀ * u ^ 2 + α * (v - u) ^ 2 := by
  have hpos : 0 < κ₀ + α := add_pos hκ₀ hα
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith [sq_nonneg ((κ₀ + α) * u - α * v)]

private lemma gaussianTwoBlock_coord {κ₀ α : ℝ} (hκ₀ : 0 < κ₀) (hα : 0 < α)
    (x x' y y' : ℝ) :
    (κ₀ / 2) * ((x + x') / 2) ^ 2 + (α / 2) * ((y + y') / 2 - (x + x') / 2) ^ 2 ≤
      (((κ₀ / 2) * x ^ 2 + (α / 2) * (y - x) ^ 2) +
        ((κ₀ / 2) * x' ^ 2 + (α / 2) * (y' - x') ^ 2)) / 2 -
        (κ₀ * α / (κ₀ + α) / 8) * (y - y') ^ 2 := by
  have hid : (κ₀ / 2) * ((x + x') / 2) ^ 2 + (α / 2) * ((y + y') / 2 - (x + x') / 2) ^ 2 =
      (((κ₀ / 2) * x ^ 2 + (α / 2) * (y - x) ^ 2) +
        ((κ₀ / 2) * x' ^ 2 + (α / 2) * (y' - x') ^ 2)) / 2 -
        (κ₀ * (x - x') ^ 2 + α * ((y - y') - (x - x')) ^ 2) / 8 := by ring
  have hs := parallelSum_le_coord hκ₀ hα (x - x') (y - y')
  rw [hid]
  linarith

/-- **`SMSC5a`.** The quadratic two-block density is jointly midpoint convex with the defect of
    the parallel sum `κ₀ α / (κ₀ + α)` in the coarse displacement, at every pair of points. -/
theorem gaussianTwoBlock_joint_midpoint_parallelSum
    (D : ℕ) {κ₀ α : ℝ} (hκ₀ : 0 < κ₀) (hα : 0 < α) (x x' y y' : Fin D → ℝ) :
    gaussianTwoBlock D κ₀ α (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) ≤
      (gaussianTwoBlock D κ₀ α x y + gaussianTwoBlock D κ₀ α x' y') / 2 -
        (κ₀ * α / (κ₀ + α) / 8) * ∑ j : Fin D, (y j - y' j) ^ 2 := by
  unfold gaussianTwoBlock
  have hrhs : (∑ i : Fin D, ((κ₀ / 2) * x i ^ 2 + (α / 2) * (y i - x i) ^ 2) +
        ∑ i : Fin D, ((κ₀ / 2) * x' i ^ 2 + (α / 2) * (y' i - x' i) ^ 2)) / 2 -
        (κ₀ * α / (κ₀ + α) / 8) * ∑ j : Fin D, (y j - y' j) ^ 2 =
      ∑ i : Fin D, ((((κ₀ / 2) * x i ^ 2 + (α / 2) * (y i - x i) ^ 2) +
        ((κ₀ / 2) * x' i ^ 2 + (α / 2) * (y' i - x' i) ^ 2)) / 2 -
        (κ₀ * α / (κ₀ + α) / 8) * (y i - y' i) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
  rw [hrhs]
  exact Finset.sum_le_sum fun i _ ↦
    gaussianTwoBlock_coord hκ₀ hα (x i) (x' i) (y i) (y' i)

private lemma continuous_gaussianTwoBlock (D : ℕ) (κ₀ α : ℝ) :
    Continuous (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ gaussianTwoBlock D κ₀ α p.2 p.1) := by
  unfold gaussianTwoBlock
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hx : Continuous (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hy : Continuous (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ p.1 i) :=
    (continuous_apply i).comp continuous_fst
  exact (continuous_const.mul (hx.pow 2)).add (continuous_const.mul ((hy.sub hx).pow 2))

/-- **`SMSC5` (`gaussianTwoBlock_coarse_subgaussian_parallelSum`).** THE KNOWN ANSWER. For the
    quadratic two-block density on `[a, b]^D × [a, b]^D`, a function of the coarse block with
    the Lipschitz constant `L_lip` has the centred moment bound with the parallel sum
    `κ₀ α / (κ₀ + α)` as its modulus: `1 / κ = 1 / κ₀ + 1 / α`, the rule of one step of the
    quadratic block transformation. -/
theorem gaussianTwoBlock_coarse_subgaussian_parallelSum
    (D : ℕ) {a b κ₀ α L_lip : ℝ} (hlt : a < b) (hκ₀ : 0 < κ₀) (hα : 0 < α) (hL : 0 ≤ L_lip)
    {f : (Fin D → ℝ) → ℝ} (hf : Continuous f)
    (hf_lip : ∀ y y' : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      |f y - f y'| ≤ L_lip * Real.sqrt (∑ j : Fin D, (y j - y' j) ^ 2))
    (t : ℝ) :
    boxProbExpect D a b (boxMarginalNegLog D a b (gaussianTwoBlock D κ₀ α))
        (fun y ↦ Real.exp (t * (f y -
          boxProbExpect D a b (boxMarginalNegLog D a b (gaussianTwoBlock D κ₀ α)) f))) ≤
      Real.exp (L_lip ^ 2 * t ^ 2 / (κ₀ * α / (κ₀ + α))) :=
  coarseBlock_subgaussian_mgf_of_joint_midpoint_convex D D hlt
    (div_pos (mul_pos hκ₀ hα) (add_pos hκ₀ hα)) hL
    (continuous_gaussianTwoBlock D κ₀ α) hf
    (fun x x' _ _ y y' _ _ ↦ gaussianTwoBlock_joint_midpoint_parallelSum D hκ₀ hα x x' y y')
    hf_lip t

end

end Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
