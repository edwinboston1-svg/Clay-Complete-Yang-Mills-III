/-
  Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
  The inductive step of the ladder of block steps, in abstract form: if the negative logarithm
  of the weight of one level is midpoint convex with a defect and has bounded first differences,
  then so is the negative logarithm of the next level's weight (the integral over the fibre).
  (UNB) is not proved; (A) is not proved; `hmgf` and `hoffB` are not proved.
-/
import Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D

/-!
# One step of the ladder: the statement `T_j` gives the statement `T_{j+1}`

WHY. On the line that gives `hoffB`, the moment bound of a level below the top needs the
convexity of that level's EFFECTIVE weight (an integral over the finer level). Row `SMSC3` carries
convexity through one integral when the two-level density is jointly convex. This module proves
the step in the form that can be repeated: a statement about a weight that the next weight
inherits (the desk note `unify/schur/HOFFB_LADDER_PROOF_LINE_2026-12-07.md`, section 8).

THE STATEMENT CARRIED (`MidpointCoercive Ψ C q G N`): on a set `C`,
(mid) `Ψ ((u + u') / 2) ≤ (Ψ u + Ψ u') / 2 - q (u - u') / 8`, and
(lip) `|Ψ u - Ψ u'| ≤ G * N (u - u')` (the force).
`q` is any function of the displacement: it may be negative in some directions (a
gauge-invariant weight is not convex along the rotations in a chart).

WHAT THE MODULE HOLDS, WITH NO ANALYTIC PREMISE, ON BOXES.

* `LSMC1` (`boxIterIntegral_mono_on_box`) and `LSMC2` (`boxMarginalNegLog_sub_le`): the box
  integral is monotone; a bound of the first differences of the density in the coarse variable
  passes to the effective potential.
* `LSMC3` (`midpointCoercive_boxMarginal_of_ladder_step`). THE STEP. For a weight `Ψ` with the
  statement on `C`, a chart map `φ x y` into `C`, a fibre penalty `P x`, and
  (i)   the chart map is affine up to `r (x - x') (y - y') / 8` in the norm `N`,
  (ii)  the penalty is midpoint convex with the defect `qP`,
  (iii) THE BLOCK COERCIVITY: `qS (y - y') ≤ q (φ x y - φ x' y') + qP (x - x') - G r`,
  (iv)  a bound `G'` of the first differences of `Ψ (φ x y)` in `y`,
  the effective potential `y ↦ -log ∫ exp (-(Ψ (φ x y) + P x)) dx` has the statement on the coarse
  set with the defect `qS` and the force `G'`.

WHAT IT IS NOT. It binds neither `ymExpect4D` nor `swapDefect4D`. The four inputs of the step are
not proved for the tower of the library: (iii) is a statement of linear algebra on one block and
(iv) in the crude form grows by the number of carriers of a coarse link.
-/

namespace Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D

noncomputable section

/-- The statement carried along the ladder: midpoint convexity with the defect `q` and a bound
    `G * N` of the first differences, on the set `C`. -/
structure MidpointCoercive {n : ℕ} (Ψ : (Fin n → ℝ) → ℝ) (C : Set (Fin n → ℝ))
    (q : (Fin n → ℝ) → ℝ) (G : ℝ) (N : (Fin n → ℝ) → ℝ) : Prop where
  mid : ∀ u ∈ C, ∀ u' ∈ C, (fun i ↦ (u i + u' i) / 2) ∈ C →
    Ψ (fun i ↦ (u i + u' i) / 2) ≤ (Ψ u + Ψ u') / 2 - q (fun i ↦ u i - u' i) / 8
  lip : ∀ u ∈ C, ∀ u' ∈ C, |Ψ u - Ψ u'| ≤ G * N (fun i ↦ u i - u' i)

/-! ## Section 1 (`LSMC1`, `LSMC2`). Monotonicity, and the force of the effective potential -/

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

/-- **`LSMC1` (`boxIterIntegral_mono_on_box`).** The box integral is monotone for continuous
    functions ordered on the box. -/
theorem boxIterIntegral_mono_on_box {a b : ℝ} (hab : a ≤ b) :
    ∀ (D : ℕ) {f g : (Fin D → ℝ) → ℝ}, Continuous f → Continuous g →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → f x ≤ g x) →
      boxIterIntegral D a b f ≤ boxIterIntegral D a b g
  | 0, _, _, _, _, h => h Fin.elim0 (fun i ↦ Fin.elim0 i)
  | D + 1, f, g, hf, hg, h => by
      dsimp only [boxIterIntegral]
      have hF : Continuous fun x₀ : ℝ ↦
          boxIterIntegral D a b (fun xs ↦ f (Fin.cons x₀ xs)) :=
        continuous_boxIterIntegral_parameter D a b (hf.comp (continuous_cons_pair D))
      have hG : Continuous fun x₀ : ℝ ↦
          boxIterIntegral D a b (fun xs ↦ g (Fin.cons x₀ xs)) :=
        continuous_boxIterIntegral_parameter D a b (hg.comp (continuous_cons_pair D))
      exact intervalIntegral.integral_mono_on hab (hF.intervalIntegrable a b)
        (hG.intervalIntegrable a b)
        (fun x₀ hx₀ ↦ boxIterIntegral_mono_on_box hab D
          (hf.comp (continuous_cons_fixed D x₀)) (hg.comp (continuous_cons_fixed D x₀))
          (fun xs hxs ↦ h (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i)))

/-- **`LSMC2` (`boxMarginalNegLog_sub_le`).** If the density at `y'` is at most the density at
    `y` plus `L` at every point of the fine box, the effective potential at `y'` is at most the
    effective potential at `y` plus `L`. -/
theorem boxMarginalNegLog_sub_le {a b : ℝ} (hlt : a < b) (D : ℕ) {Y : Type*}
    {Φ : (Fin D → ℝ) → Y → ℝ} {y y' : Y} (hy : Continuous fun x ↦ Φ x y)
    (hy' : Continuous fun x ↦ Φ x y') {L : ℝ}
    (hL : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → Φ x y' ≤ Φ x y + L) :
    boxMarginalNegLog D a b Φ y' ≤ boxMarginalNegLog D a b Φ y + L := by
  have hg : Continuous fun x ↦ Real.exp (-Φ x y) := Real.continuous_exp.comp hy.neg
  have hg' : Continuous fun x ↦ Real.exp (-Φ x y') := Real.continuous_exp.comp hy'.neg
  have hmono : boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x y)) ≤
      boxIterIntegral D a b (fun x ↦ Real.exp L * Real.exp (-Φ x y')) :=
    boxIterIntegral_mono_on_box hlt.le D hg (continuous_const.mul hg') (fun x hx ↦ by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hL x hx]))
  have hcm : boxIterIntegral D a b (fun x ↦ Real.exp L * Real.exp (-Φ x y')) =
      Real.exp L * boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x y')) :=
    boxIterIntegral_const_mul_left D a b (Real.exp L) hg'
  rw [hcm] at hmono
  have hI := boxIterIntegral_pos_of_continuous_pos hlt D hg (fun x _ ↦ Real.exp_pos _)
  have hI' := boxIterIntegral_pos_of_continuous_pos hlt D hg' (fun x _ ↦ Real.exp_pos _)
  have hlog := Real.log_le_log hI hmono
  rw [Real.log_mul (Real.exp_pos _).ne' hI'.ne', Real.log_exp] at hlog
  unfold boxMarginalNegLog
  linarith

/-! ## Section 2 (`LSMC3`). The step -/

/-- **`LSMC3` (`midpointCoercive_boxMarginal_of_ladder_step`).** THE STEP OF THE LADDER. A weight
    `Ψ` with the statement `MidpointCoercive Ψ C qΨ G N`; a chart map `φ` of a fine box and a
    coarse set `S` into `C` that is affine up to `r / 8` in `N`; a fibre penalty `P` that is
    midpoint convex with the defect `qP`; the block coercivity
    `qS (y - y') ≤ qΨ (φ x y - φ x' y') + qP (x - x') - G * r (x - x') (y - y')`; and a bound
    `G' * N₂ (y - y')` of the first differences of `Ψ (φ x y)` in `y`. Then the effective
    potential of the coarse variable has the statement `MidpointCoercive _ S qS G' N₂`. -/
theorem midpointCoercive_boxMarginal_of_ladder_step
    {a b : ℝ} (hlt : a < b) (D₁ D₂ n : ℕ)
    {Ψ : (Fin n → ℝ) → ℝ} {C : Set (Fin n → ℝ)} {qΨ : (Fin n → ℝ) → ℝ} {G : ℝ}
    (hG : 0 ≤ G) {N : (Fin n → ℝ) → ℝ} (hT : MidpointCoercive Ψ C qΨ G N)
    {φ : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → (Fin n → ℝ)}
    {P qP : (Fin D₁ → ℝ) → ℝ}
    {r : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ} {qS : (Fin D₂ → ℝ) → ℝ}
    {S : Set (Fin D₂ → ℝ)} {G' : ℝ} {N₂ : (Fin D₂ → ℝ) → ℝ}
    (hc : ∀ y : Fin D₂ → ℝ, Continuous fun x ↦ Ψ (φ x y) + P x)
    (hφC : ∀ x : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → ∀ y ∈ S, φ x y ∈ C)
    (hφmid : ∀ x x' : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      ∀ y ∈ S, ∀ y' ∈ S,
        (fun k ↦ (φ x y k + φ x' y' k) / 2) ∈ C ∧
        φ (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) ∈ C ∧
        N (fun k ↦ φ (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) k -
            (φ x y k + φ x' y' k) / 2) ≤
          r (fun i ↦ x i - x' i) (fun j ↦ y j - y' j) / 8)
    (hP : ∀ x x' : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      P (fun i ↦ (x i + x' i) / 2) ≤ (P x + P x') / 2 - qP (fun i ↦ x i - x' i) / 8)
    (hcoer : ∀ x x' : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      ∀ y ∈ S, ∀ y' ∈ S,
        qS (fun j ↦ y j - y' j) ≤
          qΨ (fun k ↦ φ x y k - φ x' y' k) + qP (fun i ↦ x i - x' i) -
            G * r (fun i ↦ x i - x' i) (fun j ↦ y j - y' j))
    (hlipΦ : ∀ x : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → ∀ y ∈ S, ∀ y' ∈ S,
      |Ψ (φ x y) - Ψ (φ x y')| ≤ G' * N₂ (fun j ↦ y j - y' j)) :
    MidpointCoercive (boxMarginalNegLog D₁ a b (fun x y ↦ Ψ (φ x y) + P x)) S qS G' N₂ := by
  refine ⟨fun y hy y' hy' _ ↦ ?_, fun y hy y' hy' ↦ ?_⟩
  · have h := boxMarginalNegLog_midpoint_le hlt D₁
      (Φ := fun x y ↦ Ψ (φ x y) + P x) (hc y) (hc y') (hc fun j ↦ (y j + y' j) / 2)
      (qS (fun j ↦ y j - y' j) / 8) (fun x x' hx hx' ↦ by
        obtain ⟨hmC, hφmC, hN⟩ := hφmid x x' hx hx' y hy y' hy'
        have h1 : Ψ (fun k ↦ (φ x y k + φ x' y' k) / 2) ≤
            (Ψ (φ x y) + Ψ (φ x' y')) / 2 - qΨ (fun k ↦ φ x y k - φ x' y' k) / 8 :=
          hT.mid (φ x y) (hφC x hx y hy) (φ x' y') (hφC x' hx' y' hy') hmC
        have h2 : Ψ (φ (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2)) -
            Ψ (fun k ↦ (φ x y k + φ x' y' k) / 2) ≤
            G * N (fun k ↦ φ (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) k -
              (φ x y k + φ x' y' k) / 2) :=
          (abs_le.mp (hT.lip _ hφmC _ hmC)).2
        have h3 := hP x x' hx hx'
        have h4 := hcoer x x' hx hx' y hy y' hy'
        have h5 := mul_le_mul_of_nonneg_left hN hG
        linarith)
    linarith
  · have hl := hlipΦ
    have hA := boxMarginalNegLog_sub_le hlt D₁ (Φ := fun x y ↦ Ψ (φ x y) + P x) (hc y) (hc y')
      (L := G' * N₂ (fun j ↦ y j - y' j)) (fun x hx ↦ by
        have h := (abs_le.mp (hl x hx y hy y' hy')).1
        change Ψ (φ x y') + P x ≤ Ψ (φ x y) + P x + G' * N₂ (fun j ↦ y j - y' j)
        linarith)
    have hB := boxMarginalNegLog_sub_le hlt D₁ (Φ := fun x y ↦ Ψ (φ x y) + P x) (hc y') (hc y)
      (L := G' * N₂ (fun j ↦ y j - y' j)) (fun x hx ↦ by
        have h := (abs_le.mp (hl x hx y hy y' hy')).2
        change Ψ (φ x y) + P x ≤ Ψ (φ x y') + P x + G' * N₂ (fun j ↦ y j - y' j)
        linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
