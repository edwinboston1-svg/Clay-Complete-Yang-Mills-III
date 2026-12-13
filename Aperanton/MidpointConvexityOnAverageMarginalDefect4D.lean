/-
  Aperanton.MidpointConvexityOnAverageMarginalDefect4D
  Convexity on average: the midpoint defect of an effective potential is bounded from below by
  the fibre's MEAN of a lower envelope of the density's defect, with a second-order price for
  the envelope's fluctuation. (UNB) is not proved; (A) is not proved; `hmgf` and `hoffB` are not
  proved.
-/
import Aperanton.MidpointBrascampLiebMarginalDefect4D

/-!
# The midpoint defect of a marginal from the mean of the density's defect

WHY. Row `MBLD1` (root 853) asks the defect `D x = (Φ x y + Φ x y') / 2 - Φ x ym` of the density
from below at EVERY fine point `x` of the box. Along the ladder of block steps the defect has a
part that is linear in the fine fluctuation (the cubic term of the action: one fluctuation
field, two coarse displacements). Pointwise that part costs an amount of the order `β r`; its
mean under the fibre is of the second order. This module proves the bound in which the mean
enters.

WHAT THE MODULE HOLDS, WITH NO ANALYTIC PREMISE, ON BOXES.

* `MCOA0` (`boxIterIntegral_add_cont`). The box integral is additive on continuous functions.
* `MCOA1` (`log_boxIterIntegral_exp_neg_le_of_envelope`). One side: for a continuous `f` with
  the Lipschitz constant `Lf` on the box and `d + f x + W x ≤ Ψ x` there, with `W` midpoint
  strongly convex of modulus `κ`:
  `log ∫ exp (-Ψ) ≤ -d - E_W[f] + Lf ^ 2 * (-1) ^ 2 / κ + log ∫ exp (-W)`
  (the centred moment bound of the library, row `PLHJ2`, at `t = -1`).
* `MCOA2` (`boxMarginalNegLog_midpoint_defect_ge_on_average`). CONVEXITY ON AVERAGE. If the
  fibre at `ym` has the modulus `κ`, the odd difference `s` of the density has the Lipschitz
  constant `L`, and `d + lam x ≤ D x` on the box for a continuous `lam` with the Lipschitz
  constant `Λ`, then
  `G ym + (d + E_ym[lam] - (Λ + L) ^ 2 / κ) ≤ (G y + G y') / 2`.
  The envelope `lam` may be negative on part of the box: only its mean under the fibre and the
  square of its Lipschitz constant enter.

WHAT IT IS NOT. It binds neither `ymExpect4D` nor `swapDefect4D`. At `lam = 0` it is weaker than
`MBLD1` by a factor two in the cross term (`L ^ 2 / κ` against `L ^ 2 / (2 κ)`): it is the tool
when the cross term is small, which is the case in coordinates centred at the linear minimiser
of the fibre. The inputs are not proved for the tower of the library.
-/

namespace Aperanton.MidpointConvexityOnAverageMarginalDefect4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D

noncomputable section

/-! ## Section 0 (`MCOA0`). Additivity of the box integral -/

private lemma continuous_cons_pair (D : ℕ) :
    Continuous (fun p : ℝ × (Fin D → ℝ) ↦ @Fin.cons D (fun _ ↦ ℝ) p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  refine @Fin.cases D (fun k ↦ Continuous fun p : ℝ × (Fin D → ℝ) ↦
    @Fin.cons D (fun _ ↦ ℝ) p.1 p.2 k) ?_ ?_ i
  · exact continuous_fst
  · intro j
    exact (continuous_apply j).comp continuous_snd

private lemma continuous_cons_fixed (D : ℕ) (c : ℝ) :
    Continuous (fun xs : Fin D → ℝ ↦ @Fin.cons D (fun _ ↦ ℝ) c xs) := by
  refine continuous_pi fun i ↦ ?_
  refine @Fin.cases D (fun k ↦ Continuous fun xs : Fin D → ℝ ↦
    @Fin.cons D (fun _ ↦ ℝ) c xs k) ?_ ?_ i
  · exact continuous_const
  · intro j
    exact continuous_apply j

/-- **`MCOA0` (`boxIterIntegral_add_cont`).** The box integral of a sum of two continuous
    functions is the sum of their box integrals. -/
theorem boxIterIntegral_add_cont {a b : ℝ} :
    ∀ (D : ℕ) {f g : (Fin D → ℝ) → ℝ}, Continuous f → Continuous g →
      boxIterIntegral D a b (fun x ↦ f x + g x) =
        boxIterIntegral D a b f + boxIterIntegral D a b g
  | 0, _, _, _, _ => rfl
  | D + 1, f, g, hf, hg => by
      dsimp only [boxIterIntegral]
      have hF : Continuous fun x₀ : ℝ ↦
          boxIterIntegral D a b (fun xs ↦ f (Fin.cons x₀ xs)) :=
        continuous_boxIterIntegral_parameter D a b (hf.comp (continuous_cons_pair D))
      have hG : Continuous fun x₀ : ℝ ↦
          boxIterIntegral D a b (fun xs ↦ g (Fin.cons x₀ xs)) :=
        continuous_boxIterIntegral_parameter D a b (hg.comp (continuous_cons_pair D))
      have hpt : ∀ x₀ : ℝ,
          boxIterIntegral D a b (fun xs ↦ f (Fin.cons x₀ xs) + g (Fin.cons x₀ xs)) =
            boxIterIntegral D a b (fun xs ↦ f (Fin.cons x₀ xs)) +
              boxIterIntegral D a b (fun xs ↦ g (Fin.cons x₀ xs)) := fun x₀ ↦
        boxIterIntegral_add_cont D (hf.comp (continuous_cons_fixed D x₀))
          (hg.comp (continuous_cons_fixed D x₀))
      simp_rw [hpt]
      exact intervalIntegral.integral_add (hF.intervalIntegrable a b)
        (hG.intervalIntegrable a b)

/-! ## Section 1 (`MCOA1`). One side -/

/-- **`MCOA1` (`log_boxIterIntegral_exp_neg_le_of_envelope`).** For `W` midpoint strongly convex
    of modulus `κ` on the box, a continuous `f` with the Lipschitz constant `Lf` there, and a
    continuous `Ψ` with `d + f x + W x ≤ Ψ x` on the box:
    `log ∫ exp (-Ψ) ≤ -d - E_W[f] + Lf ^ 2 * (-1) ^ 2 / κ + log ∫ exp (-W)`. -/
theorem log_boxIterIntegral_exp_neg_le_of_envelope
    {a b : ℝ} (hlt : a < b) (D : ℕ) {W f Ψ : (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hf : Continuous f) (hΨ : Continuous Ψ)
    {κ Lf d : ℝ} (hκ : 0 < κ) (hLf : 0 ≤ Lf)
    (hW_sc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤
        (W x + W x') / 2 - (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hf_lip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |f x - f x'| ≤ Lf * Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (hpt : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → d + f x + W x ≤ Ψ x) :
    Real.log (boxIterIntegral D a b (fun x ↦ Real.exp (-Ψ x))) ≤
      -d - boxProbExpect D a b W f + Lf ^ 2 * (-1) ^ 2 / κ +
        Real.log (boxIterIntegral D a b (fun x ↦ Real.exp (-W x))) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = boxProbExpect D a b W f := ⟨_, rfl⟩
  have hM := maurey_box_strong_midpoint_convex_subgaussian_mgf D hlt hκ hLf
    hW hf hW_sc hf_lip (-1)
  have hM2 : boxProbExpect D a b W
      (fun x ↦ Real.exp (-1 * (f x - boxProbExpect D a b W f))) ≤
      Real.exp (Lf ^ 2 * (-1) ^ 2 / κ) := hM.2
  rw [← hμ] at hM2 ⊢
  have hgW : Continuous fun x : Fin D → ℝ ↦ Real.exp (-W x) :=
    Real.continuous_exp.comp hW.neg
  have hgΨ : Continuous fun x : Fin D → ℝ ↦ Real.exp (-Ψ x) :=
    Real.continuous_exp.comp hΨ.neg
  have hg : Continuous fun x : Fin D → ℝ ↦
      Real.exp (-1 * (f x - μ)) * Real.exp (-W x) :=
    (Real.continuous_exp.comp (continuous_const.mul (hf.sub continuous_const))).mul hgW
  have hZm := boxIterIntegral_pos_of_continuous_pos hlt D hgW (fun x _ ↦ Real.exp_pos _)
  have hZΨ := boxIterIntegral_pos_of_continuous_pos hlt D hgΨ (fun x _ ↦ Real.exp_pos _)
  have hIg := boxIterIntegral_pos_of_continuous_pos hlt D hg
    (fun x _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hptw : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      Real.exp (-Ψ x) ≤ Real.exp (-d - μ) *
        (Real.exp (-1 * (f x - μ)) * Real.exp (-W x)) := fun x hx ↦ by
    have h := hpt x hx
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmono : boxIterIntegral D a b (fun x ↦ Real.exp (-Ψ x)) ≤
      boxIterIntegral D a b (fun x ↦ Real.exp (-d - μ) *
        (Real.exp (-1 * (f x - μ)) * Real.exp (-W x))) :=
    boxIterIntegral_mono_on_box hlt.le D hgΨ (continuous_const.mul hg) hptw
  have hcm : boxIterIntegral D a b (fun x ↦ Real.exp (-d - μ) *
        (Real.exp (-1 * (f x - μ)) * Real.exp (-W x))) =
      Real.exp (-d - μ) * boxIterIntegral D a b
        (fun x ↦ Real.exp (-1 * (f x - μ)) * Real.exp (-W x)) :=
    boxIterIntegral_const_mul_left D a b (Real.exp (-d - μ)) hg
  have hE_def : boxProbExpect D a b W (fun x ↦ Real.exp (-1 * (f x - μ))) *
      boxIterIntegral D a b (fun x ↦ Real.exp (-W x)) =
      boxIterIntegral D a b (fun x ↦ Real.exp (-1 * (f x - μ)) * Real.exp (-W x)) := by
    change boxIterIntegral D a b (fun x ↦ Real.exp (-1 * (f x - μ)) * Real.exp (-W x)) /
        boxIterIntegral D a b (fun x ↦ Real.exp (-W x)) *
        boxIterIntegral D a b (fun x ↦ Real.exp (-W x)) = _
    rw [div_mul_cancel₀ _ hZm.ne']
  have hE_pos : 0 < boxProbExpect D a b W (fun x ↦ Real.exp (-1 * (f x - μ))) := by
    change 0 < boxIterIntegral D a b
          (fun x ↦ Real.exp (-1 * (f x - μ)) * Real.exp (-W x)) /
        boxIterIntegral D a b (fun x ↦ Real.exp (-W x))
    exact div_pos hIg hZm
  have hle : boxIterIntegral D a b (fun x ↦ Real.exp (-Ψ x)) ≤
      Real.exp (-d - μ) * (boxProbExpect D a b W (fun x ↦ Real.exp (-1 * (f x - μ))) *
        boxIterIntegral D a b (fun x ↦ Real.exp (-W x))) := by
    rw [hE_def]
    exact hmono.trans_eq hcm
  have hlog := Real.log_le_log hZΨ hle
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hE_pos hZm).ne',
    Real.log_mul hE_pos.ne' hZm.ne', Real.log_exp] at hlog
  have hlogE := Real.log_le_log hE_pos hM2
  rw [Real.log_exp] at hlogE
  linarith

/-! ## Section 2 (`MCOA2`). Convexity on average -/

/-- **`MCOA2` (`boxMarginalNegLog_midpoint_defect_ge_on_average`).** CONVEXITY ON AVERAGE.
    Three values `y`, `y'`, `ym` of the coarse variable; the fibre at `ym` midpoint strongly
    convex of modulus `κ`; the odd difference `(Φ x y - Φ x y') / 2` with the Lipschitz constant
    `L`; a continuous envelope `lam` with the Lipschitz constant `Λ` and
    `d + lam x ≤ (Φ x y + Φ x y') / 2 - Φ x ym` on the box. Then
    `G ym + (d + E_ym[lam] - (Λ + L) ^ 2 / κ) ≤ (G y + G y') / 2`. -/
theorem boxMarginalNegLog_midpoint_defect_ge_on_average
    {a b : ℝ} (hlt : a < b) (D : ℕ) {Y : Type*} {Φ : (Fin D → ℝ) → Y → ℝ} {y y' ym : Y}
    (hy : Continuous fun x ↦ Φ x y) (hy' : Continuous fun x ↦ Φ x y')
    (hym : Continuous fun x ↦ Φ x ym) {lam : (Fin D → ℝ) → ℝ} (hlam : Continuous lam)
    {κ L Λ d : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ)
    (hfib : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      Φ (fun i ↦ (x i + x' i) / 2) ym ≤
        (Φ x ym + Φ x' ym) / 2 - (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hs_lip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2| ≤
        L * Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (hlam_lip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |lam x - lam x'| ≤ Λ * Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (hdef : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      d + lam x ≤ (Φ x y + Φ x y') / 2 - Φ x ym) :
    boxMarginalNegLog D a b Φ ym +
        (d + boxProbExpect D a b (fun x ↦ Φ x ym) lam - (Λ + L) ^ 2 / κ) ≤
      (boxMarginalNegLog D a b Φ y + boxMarginalNegLog D a b Φ y') / 2 := by
  have hs_c : Continuous fun x : Fin D → ℝ ↦ (Φ x y - Φ x y') / 2 :=
    (hy.sub hy').div_const 2
  have hf1 : Continuous fun x : Fin D → ℝ ↦ lam x + (Φ x y - Φ x y') / 2 := hlam.add hs_c
  have hf2 : Continuous fun x : Fin D → ℝ ↦ lam x - (Φ x y - Φ x y') / 2 := hlam.sub hs_c
  have hΛL : 0 ≤ Λ + L := add_nonneg hΛ hL
  have hlip1 : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(lam x + (Φ x y - Φ x y') / 2) - (lam x' + (Φ x' y - Φ x' y') / 2)| ≤
        (Λ + L) * Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2) := fun x x' hx hx' ↦ by
    have h1 := hlam_lip x x' hx hx'
    have h2 := hs_lip x x' hx hx'
    have h3 := abs_add_le (lam x - lam x')
      ((Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2)
    have heq : (lam x + (Φ x y - Φ x y') / 2) - (lam x' + (Φ x' y - Φ x' y') / 2) =
        (lam x - lam x') + ((Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2) := by ring
    rw [heq, add_mul]
    linarith
  have hlip2 : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(lam x - (Φ x y - Φ x y') / 2) - (lam x' - (Φ x' y - Φ x' y') / 2)| ≤
        (Λ + L) * Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2) := fun x x' hx hx' ↦ by
    have h1 := hlam_lip x x' hx hx'
    have h2 := hs_lip x x' hx hx'
    have h3 := abs_sub (lam x - lam x')
      ((Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2)
    have heq : (lam x - (Φ x y - Φ x y') / 2) - (lam x' - (Φ x' y - Φ x' y') / 2) =
        (lam x - lam x') - ((Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2) := by ring
    rw [heq, add_mul]
    linarith
  have hA := log_boxIterIntegral_exp_neg_le_of_envelope hlt D hym hf1 hy hκ hΛL hfib hlip1
    (d := d) (fun x hx ↦ by
      have h := hdef x hx
      linarith)
  have hB := log_boxIterIntegral_exp_neg_le_of_envelope hlt D hym hf2 hy' hκ hΛL hfib hlip2
    (d := d) (fun x hx ↦ by
      have h := hdef x hx
      linarith)
  -- the two means add up to twice the mean of the envelope
  have hgm : Continuous fun x : Fin D → ℝ ↦ Real.exp (-Φ x ym) :=
    Real.continuous_exp.comp hym.neg
  have hZm := boxIterIntegral_pos_of_continuous_pos hlt D hgm (fun x _ ↦ Real.exp_pos _)
  have hadd : boxIterIntegral D a b (fun x ↦
        (lam x + (Φ x y - Φ x y') / 2) * Real.exp (-Φ x ym) +
          (lam x - (Φ x y - Φ x y') / 2) * Real.exp (-Φ x ym)) =
      boxIterIntegral D a b (fun x ↦ (lam x + (Φ x y - Φ x y') / 2) * Real.exp (-Φ x ym)) +
        boxIterIntegral D a b
          (fun x ↦ (lam x - (Φ x y - Φ x y') / 2) * Real.exp (-Φ x ym)) :=
    boxIterIntegral_add_cont D (hf1.mul hgm) (hf2.mul hgm)
  have hfun : (fun x : Fin D → ℝ ↦
        (lam x + (Φ x y - Φ x y') / 2) * Real.exp (-Φ x ym) +
          (lam x - (Φ x y - Φ x y') / 2) * Real.exp (-Φ x ym)) =
      fun x ↦ 2 * (lam x * Real.exp (-Φ x ym)) := by
    funext x
    ring
  have hmul : boxIterIntegral D a b (fun x ↦ 2 * (lam x * Real.exp (-Φ x ym))) =
      2 * boxIterIntegral D a b (fun x ↦ lam x * Real.exp (-Φ x ym)) :=
    boxIterIntegral_const_mul_left D a b 2 (hlam.mul hgm)
  have hmeans : boxProbExpect D a b (fun x ↦ Φ x ym)
        (fun x ↦ lam x + (Φ x y - Φ x y') / 2) +
      boxProbExpect D a b (fun x ↦ Φ x ym) (fun x ↦ lam x - (Φ x y - Φ x y') / 2) =
      2 * boxProbExpect D a b (fun x ↦ Φ x ym) lam := by
    change boxIterIntegral D a b
          (fun x ↦ (lam x + (Φ x y - Φ x y') / 2) * Real.exp (-Φ x ym)) /
        boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym)) +
        boxIterIntegral D a b
          (fun x ↦ (lam x - (Φ x y - Φ x y') / 2) * Real.exp (-Φ x ym)) /
        boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym)) =
      2 * (boxIterIntegral D a b (fun x ↦ lam x * Real.exp (-Φ x ym)) /
        boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym)))
    rw [← add_div, ← hadd, hfun, hmul, mul_div_assoc]
  have hsq : (Λ + L) ^ 2 * (-1) ^ 2 / κ = (Λ + L) ^ 2 / κ := by
    rw [neg_one_sq, mul_one]
  rw [hsq] at hA hB
  unfold boxMarginalNegLog
  linarith

end

end Aperanton.MidpointConvexityOnAverageMarginalDefect4D
