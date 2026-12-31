/-
  Aperanton.StepLawFromEntryBoxAndTwoLoopStepMatching4D
  The step law of the last cold coupling, the second form of the first two statements, follows from
  one proposition about the swap defect alone: one box crossing the bar with a slope, and the
  matching of the box tests of consecutive sides along the explicit two-loop step.
-/
import Aperanton.InverseStepWithOneDerivativeGivesTheFlowBoundsOfTheShadowing4D
import Aperanton.FourClausesFromTheSummableTwoLoopStepsByTheSharpnessZero4D
import Aperanton.LastColdTwoLoopStepsFromOneStepMatchingOfBoxTests4D

set_option linter.style.header false

/-
  THE STEP LAW OF THE LAST COLD COUPLING FROM ONE BOX AND THE MATCHING OF THE BOX TESTS ALONG
  THE EXPLICIT TWO-LOOP STEP.

  WHAT IT PROVES.
  (1) twoLoopStep, twoLoopStep_ge, hasDerivAt_twoLoopStep, abs_twoLoopStep_sub_le.  The explicit
      step  R y = y + gamma + nu / y  on the positive reals: it raises y by at least gamma, has
      the derivative 1 - nu / y^2, and for X <= y, X <= b, nu <= X^2:
      |R y - b - gamma - nu / b| <= |y - b|.  (Statements on real numbers: a tool.)
  (2) EntryBoxAndMatchingAlongTheTwoLoopStep L M1 gamma nu.  ONE proposition about the swap
      defect swapDefect4D and the last cold coupling lastColdOf alone: a threshold X; the box of
      the side M1 crosses the bar with slope kappa0 on a window w0 about its last cold coupling
      and stays above the bar by eta0 beyond it; for every x >= X and every k the box tests at
      (R^[k+1] x, 2^(k+1) M1) and (R^[k] x, 2^k M1) differ by at most delta k, with sums at most
      Delta < min (kappa0 t, eta0); the differences of these errors between two base couplings
      are at most eps k (x - x'), with sums at most E < kappa0; and the fit of the window.
      It names no kernel, no sharpness, no ladder and no free step map.
  (3) lastColdOf_twoLoopSteps_of_entryBox_and_matching.  FROM the clauses of (2) with gamma > 0,
      nu >= 0, at the sides 2^k M1: delta is summable, X + gamma k <= lastColdOf (2^k M1), and
      |lastColdOf (2^(k+1) M1) - lastColdOf (2^k M1) - gamma - nu / lastColdOf (2^k M1)|
        <= delta k / kappa,  kappa = (kappa0 - E) / exp (nu (1/X^2 + 1/(gamma X))) > 0.
  (4) summableTwoLoopSteps_of_entryBoxAndMatching.  FROM (2) at gamma = c1 log 2 and
      nu = (51/121) c1^2 log 2, c1 the one-loop slope of a faithful carrier: the step law
      LastColdSummableTwoLoopSteps L F M1 of root 1170.

  FROM WHICH HYPOTHESES.  (1): none.  (3), (4): the proposition (2) and M1 >= 1; nothing else.
  The proofs bind root 1146 (the shadowing), root 1148 (the iterates of a step with one
  derivative, the slope and the window at every rung) and root 1079 (the one-step bound).
  Against root 1153 (the entry form with 26 hypotheses): the inverse step, its two-loop form
  with a summable remainder, the bounds on its iterates and the two-ladder base data are no
  longer asked; they are proved here for the explicit step.

  DOMAIN.  Every compact connected simple Lie group datum, every faithful carrier, every base
  side M1 >= 1.

  ITS HYPOTHESIS.  The proposition (2) is a hypothesis of the module's statements at every
  threshold; no statement of the module derives it for Wilson's weight.
-/

namespace Aperanton.StepLawFromTheEntryBoxAndTheMatchingAlongTheTwoLoopStep4D

noncomputable section

/-- The explicit two-loop step with the coefficients `γ` and `ν`. -/
def twoLoopStep (γ ν y : ℝ) : ℝ := y + γ + ν / y

/-- The step raises every positive coupling by at least `γ`. -/
theorem twoLoopStep_ge (γ : ℝ) {ν y : ℝ} (hν : 0 ≤ ν) (hy : 0 < y) :
    y + γ ≤ twoLoopStep γ ν y := by
  unfold twoLoopStep
  have h : 0 ≤ ν / y := div_nonneg hν hy.le
  linarith

/-- The derivative of the step. -/
theorem hasDerivAt_twoLoopStep (γ ν : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (twoLoopStep γ ν) (1 - ν / y ^ 2) y := by
  have h1 : HasDerivAt (fun z : ℝ => z + γ) 1 y := (hasDerivAt_id' y).add_const γ
  have h2 : HasDerivAt (fun z : ℝ => ν * z⁻¹) (ν * -(y ^ 2)⁻¹) y :=
    (hasDerivAt_inv hy).const_mul ν
  have h3 : HasDerivAt (fun z : ℝ => z + γ + ν * z⁻¹) (1 + ν * -(y ^ 2)⁻¹) y := h1.add h2
  have hfun : twoLoopStep γ ν = fun z : ℝ => z + γ + ν * z⁻¹ := by
    funext z
    change z + γ + ν / z = z + γ + ν * z⁻¹
    rw [div_eq_mul_inv]
  have hval : (1 - ν / y ^ 2 : ℝ) = 1 + ν * -(y ^ 2)⁻¹ := by ring
  rw [hfun, hval]
  exact h3

/-- Above a threshold `X` with `ν ≤ X ^ 2`, the step moves the two-loop error of a coupling by
    at most its distance from the reference coupling. -/
theorem abs_twoLoopStep_sub_le {γ ν X y b e : ℝ} (hν : 0 ≤ ν) (hX : 0 < X)
    (hsmall : ν / X ^ 2 ≤ 1) (hy : X ≤ y) (hb : X ≤ b) (he : |y - b| ≤ e) :
    |twoLoopStep γ ν y - b - γ - ν / b| ≤ e := by
  have hy0 : 0 < y := lt_of_lt_of_le hX hy
  have hb0 : 0 < b := lt_of_lt_of_le hX hb
  have hy' : y ≠ 0 := hy0.ne'
  have hb' : b ≠ 0 := hb0.ne'
  have hyb : 0 < y * b := mul_pos hy0 hb0
  have hprod : X ^ 2 ≤ y * b := by
    rw [pow_two]
    exact mul_le_mul hy hb hX.le hy0.le
  have hfrac0 : 0 ≤ ν / (y * b) := div_nonneg hν hyb.le
  have hfrac1 : ν / (y * b) ≤ 1 :=
    (div_le_div_of_nonneg_left hν (pow_pos hX 2) hprod).trans hsmall
  have hkey : twoLoopStep γ ν y - b - γ - ν / b = (y - b) * (1 - ν / (y * b)) := by
    unfold twoLoopStep
    have hy1 : y * y⁻¹ = 1 := mul_inv_cancel₀ hy'
    have hb1 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb'
    linear_combination (ν * b⁻¹) * hy1 - (ν * y⁻¹) * hb1
  have h1 : |1 - ν / (y * b)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [hkey, abs_mul]
  calc |y - b| * |1 - ν / (y * b)| ≤ |y - b| * 1 :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |y - b| := mul_one _
    _ ≤ e := he

/-- (2) THE ENTRY BOX AND THE MATCHING ALONG THE EXPLICIT TWO-LOOP STEP, as one proposition
    about the swap defect and the last cold coupling alone. -/
def EntryBoxAndMatchingAlongTheTwoLoopStep
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (M₁ : ℕ) (γ ν : ℝ) : Prop :=
  ∃ (X w₀ κ₀ η₀ t Δ E : ℝ) (δ ε : ℕ → ℝ),
    0 < X ∧ ν / X ^ 2 ≤ 1 ∧ ν * (1 / X ^ 2 + 1 / (γ * X)) < 1 ∧
    X ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L M₁ - w₀ ∧ 0 ≤ t ∧ t ≤ w₀ ∧ 0 < κ₀ ∧
    (∀ x' x : ℝ, Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L M₁ - w₀ ≤ x' → x' ≤ x →
      x ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L M₁ + w₀ →
      κ₀ * (x - x') ≤
        Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x M₁ -
          Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x' M₁) ∧
    (∀ x : ℝ, Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L M₁ + w₀ ≤ x →
      1 / 80 + η₀ ≤ Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x M₁) ∧
    (∀ (k : ℕ) (x : ℝ), X ≤ x →
      |Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
            ((twoLoopStep γ ν)^[k + 1] x) (2 ^ (k + 1) * M₁) -
          Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
            ((twoLoopStep γ ν)^[k] x) (2 ^ k * M₁)| ≤ δ k) ∧
    (∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ Δ) ∧ Δ < κ₀ * t ∧ Δ < η₀ ∧
    (∀ (k : ℕ) (x' x : ℝ), X ≤ x' → x' ≤ x →
      |(Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
              ((twoLoopStep γ ν)^[k + 1] x) (2 ^ (k + 1) * M₁) -
            Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
              ((twoLoopStep γ ν)^[k] x) (2 ^ k * M₁)) -
          (Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
              ((twoLoopStep γ ν)^[k + 1] x') (2 ^ (k + 1) * M₁) -
            Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
              ((twoLoopStep γ ν)^[k] x') (2 ^ k * M₁))| ≤ ε k * (x - x')) ∧
    (∀ k : ℕ, ∑ j ∈ Finset.range k, ε j ≤ E) ∧ E < κ₀ ∧
    Real.exp (ν * (1 / X ^ 2 + 1 / (γ * X))) * (2 * t) ≤
      (1 - ν * (1 / X ^ 2 + 1 / (γ * X))) * (w₀ - t)

open Aperanton.InverseStepWithOneDerivativeGivesTheFlowBoundsOfTheShadowing4D in
/-- (3) THE TWO-LOOP STEPS OF THE LAST COLD COUPLING AT THE SIDES `2 ^ k * M₁`, with the error
    `δ k / κ`, FROM the entry box and the matching along the explicit step. -/
theorem lastColdOf_twoLoopSteps_of_entryBox_and_matching
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    {M₁ : ℕ} (hM₁ : 0 < M₁) {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν)
    {X w₀ κ₀ η₀ t Δ E : ℝ} {δ ε : ℕ → ℝ}
    (hXpos : 0 < X) (hsmall : ν / X ^ 2 ≤ 1)
    (hSig : ν * (1 / X ^ 2 + 1 / (γ * X)) < 1)
    (hX : X ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L M₁ - w₀)
    (ht0 : 0 ≤ t) (ht : t ≤ w₀) (hκ₀ : 0 < κ₀)
    (hslope0 : ∀ x' x : ℝ,
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L M₁ - w₀ ≤ x' → x' ≤ x →
      x ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L M₁ + w₀ →
      κ₀ * (x - x') ≤
        Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x M₁ -
          Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x' M₁)
    (hmargin0 : ∀ x : ℝ, Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L M₁ + w₀ ≤ x →
      1 / 80 + η₀ ≤ Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x M₁)
    (hmatch : ∀ (k : ℕ) (x : ℝ), X ≤ x →
      |Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
            ((twoLoopStep γ ν)^[k + 1] x) (2 ^ (k + 1) * M₁) -
          Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
            ((twoLoopStep γ ν)^[k] x) (2 ^ k * M₁)| ≤ δ k)
    (hΔ : ∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ Δ) (hΔκ : Δ < κ₀ * t) (hΔη : Δ < η₀)
    (hlip : ∀ (k : ℕ) (x' x : ℝ), X ≤ x' → x' ≤ x →
      |(Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
              ((twoLoopStep γ ν)^[k + 1] x) (2 ^ (k + 1) * M₁) -
            Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
              ((twoLoopStep γ ν)^[k] x) (2 ^ k * M₁)) -
          (Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
              ((twoLoopStep γ ν)^[k + 1] x') (2 ^ (k + 1) * M₁) -
            Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
              ((twoLoopStep γ ν)^[k] x') (2 ^ k * M₁))| ≤ ε k * (x - x'))
    (hE : ∀ k : ℕ, ∑ j ∈ Finset.range k, ε j ≤ E) (hEκ : E < κ₀)
    (hfit : Real.exp (ν * (1 / X ^ 2 + 1 / (γ * X))) * (2 * t) ≤
      (1 - ν * (1 / X ^ 2 + 1 / (γ * X))) * (w₀ - t)) :
    Summable δ ∧
    (∀ k : ℕ, X + γ * (k : ℝ) ≤
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ k * M₁)) ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℕ,
      |Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ (k + 1) * M₁) -
          Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ k * M₁) - γ -
          ν / Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ k * M₁)| ≤ δ k / κ := by
  have hstep : ∀ y : ℝ, X ≤ y → y + γ ≤ twoLoopStep γ ν y := fun y hy =>
    twoLoopStep_ge γ hν (lt_of_lt_of_le hXpos hy)
  have hderiv : ∀ y : ℝ, X ≤ y → HasDerivAt (twoLoopStep γ ν) (1 - ν / y ^ 2) y := fun y hy =>
    hasDerivAt_twoLoopStep γ ν (lt_of_lt_of_le hXpos hy).ne'
  have hR' : ∀ y : ℝ, X ≤ y → |(1 - ν / y ^ 2) - 1| ≤ ν / y ^ 2 := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hXpos hy
    have h0 : 0 ≤ ν / y ^ 2 := div_nonneg hν (pow_pos hy0 2).le
    have e : (1 - ν / y ^ 2) - 1 = -(ν / y ^ 2) := by ring
    exact le_of_eq (by rw [e, abs_neg, abs_of_nonneg h0])
  have hbi :=
    iterate_biLipschitz_of_step
      (R := twoLoopStep γ ν) (R' := fun y => 1 - ν / y ^ 2) hXpos hγ hν hstep hderiv hR' hsmall
  have hstrict : ∀ (k : ℕ) (x' x : ℝ), X ≤ x' → x' < x →
      (twoLoopStep γ ν)^[k] x' < (twoLoopStep γ ν)^[k] x := by
    intro k x' x hx' hlt
    have h := (hbi k x' x hx' hlt.le).1
    have hpos : 0 < (1 - ν * (1 / X ^ 2 + 1 / (γ * X))) * (x - x') :=
      mul_pos (by linarith) (sub_pos.mpr hlt)
    linarith
  have hsurj :=
    Aperanton.InverseStepWithOneDerivativeGivesTheFlowBoundsOfTheShadowing4D.iterate_surj_of_step
      (R := twoLoopStep γ ν) (R' := fun y => 1 - ν / y ^ 2) hγ hstep hderiv
  have horb : ∀ (k : ℕ) (x : ℝ), X ≤ x → X ≤ (twoLoopStep γ ν)^[k] x := by
    intro k x hx
    have h := Aperanton.LastColdCouplingShadowsTheInverseFlowOfTheEntryBox4D.iterate_ge_of_step
      hγ.le hstep k x hx
    have h0 : 0 ≤ γ * (k : ℝ) := mul_nonneg hγ.le (Nat.cast_nonneg k)
    linarith
  have hinj : Set.InjOn (twoLoopStep γ ν) (Set.Ici X) := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hstrict 1 a b (Set.mem_Ici.mp ha) h
      rw [Function.iterate_one] at h1
      exact absurd hab (ne_of_lt h1)
    · have h1 := hstrict 1 b a (Set.mem_Ici.mp hb) h
      rw [Function.iterate_one] at h1
      exact absurd hab.symm (ne_of_lt h1)
  obtain ⟨S, hS_left⟩ : ∃ S : ℝ → ℝ, ∀ y : ℝ, X ≤ y → S (twoLoopStep γ ν y) = y :=
    ⟨Function.invFunOn (twoLoopStep γ ν) (Set.Ici X), fun y hy =>
      hinj.leftInvOn_invFunOn (Set.mem_Ici.mpr hy)⟩
  have hSR : ∀ (k : ℕ) (x : ℝ), X ≤ x →
      S ((twoLoopStep γ ν)^[k + 1] x) = (twoLoopStep γ ν)^[k] x := by
    intro k x hx
    have h1 : (twoLoopStep γ ν)^[k + 1] x = twoLoopStep γ ν ((twoLoopStep γ ν)^[k] x) :=
      Function.iterate_succ_apply' (twoLoopStep γ ν) k x
    rw [h1]
    exact hS_left _ (horb k x hx)
  obtain ⟨hsl, hwn⟩ :=
    slope_and_window_at_every_rung_of_entry_box_and_step
      G L hM₁ (R := twoLoopStep γ ν) (R' := fun y => 1 - ν / y ^ 2) (S := S)
      hXpos hγ hν hstep hderiv hR' hsmall hSig hSR hX ht0 ht hκ₀ hslope0 hmargin0 hmatch
      hΔ hΔκ hΔη hlip hE hEκ.le
  have hpos : ∀ k : ℕ, 0 < 2 ^ k * M₁ := fun k => Nat.mul_pos (pow_pos two_pos k) hM₁
  have hshadow : ∀ k : ℕ, ∃ x : ℝ, X ≤ x ∧
      (twoLoopStep γ ν)^[k] x =
        Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ k * M₁) := by
    intro k
    obtain ⟨x, hx1, hx2⟩ :=
      Aperanton.LastColdCouplingShadowsTheInverseFlowOfTheEntryBox4D.lastCold_shadows_inverse_flow
        (B := fun (j : ℕ) (β : ℝ) =>
          Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq β (2 ^ j * M₁))
        (Lc := fun j : ℕ => Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ j * M₁))
        (R := twoLoopStep γ ν) (bar := 1 / 80) (X := X) (w₀ := w₀) (κ₀ := κ₀) (η₀ := η₀)
        (t := t) (Δ := Δ) (δ := δ)
        (fun j => Aperanton.SimpleLieMatrixReduction4D.lastColdOf_bar G L (hpos j))
        (fun j β h => Aperanton.SimpleLieMatrixReduction4D.hot_above_lastColdOf G L (hpos j) h)
        hstrict hsurj
        (by simpa only [pow_zero, one_mul] using hX) ht0 ht hκ₀
        (fun x' x h1 h2 h3 => by
          have h1' : Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L M₁ - w₀ ≤ x' := by
            simpa only [pow_zero, one_mul] using h1
          have h3' : x ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L M₁ + w₀ := by
            simpa only [pow_zero, one_mul] using h3
          simpa only [pow_zero, one_mul] using hslope0 x' x h1' h2 h3')
        (fun x h => by
          have h' : Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L M₁ + w₀ ≤ x := by
            simpa only [pow_zero, one_mul] using h
          simpa only [pow_zero, one_mul] using hmargin0 x h')
        hmatch hΔ hΔκ hΔη k
    have hx1' : |x - Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L M₁| ≤ t := by
      simpa only [pow_zero, one_mul] using hx1
    refine ⟨x, ?_, hx2⟩
    have hlo := (abs_le.mp hx1').1
    linarith
  have hκ : 0 < (κ₀ - E) / Real.exp (ν * (1 / X ^ 2 + 1 / (γ * X))) :=
    div_pos (by linarith) (Real.exp_pos _)
  have hδ0 : ∀ k : ℕ, 0 ≤ δ k := fun k => (abs_nonneg _).trans (hmatch k X le_rfl)
  have hδs : Summable δ := summable_of_sum_range_le hδ0 hΔ
  have hgrow : ∀ k : ℕ, X + γ * (k : ℝ) ≤
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ k * M₁) := by
    intro k
    obtain ⟨x, hxX, hxk⟩ := hshadow k
    have h := Aperanton.LastColdCouplingShadowsTheInverseFlowOfTheEntryBox4D.iterate_ge_of_step
      hγ.le hstep k x hxX
    rw [hxk] at h
    linarith
  refine ⟨hδs, hgrow, (κ₀ - E) / Real.exp (ν * (1 / X ^ 2 + 1 / (γ * X))), hκ, fun k => ?_⟩
  obtain ⟨x, hxX, hxk1⟩ := hshadow (k + 1)
  have hyX : X ≤ (twoLoopStep γ ν)^[k] x := horb k x hxX
  have hRy : twoLoopStep γ ν ((twoLoopStep γ ν)^[k] x) =
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ (k + 1) * M₁) :=
    (Function.iterate_succ_apply' (twoLoopStep γ ν) k x).symm.trans hxk1
  have hSy : S (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ (k + 1) * M₁)) =
      (twoLoopStep γ ν)^[k] x := by
    rw [← hxk1]
    exact hSR k x hxX
  have hm : |Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
        (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ (k + 1) * M₁))
        (2 ^ (k + 1) * M₁) -
      Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
        (S (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ (k + 1) * M₁)))
        (2 ^ k * M₁)| ≤ δ k := by
    rw [hSy, ← hxk1]
    exact hmatch k x hxX
  have hw : |S (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ (k + 1) * M₁)) -
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ k * M₁)| ≤
      (1 - ν * (1 / X ^ 2 + 1 / (γ * X))) * (w₀ - t) := (hwn k).trans hfit
  have hone : |S (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ (k + 1) * M₁)) -
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ k * M₁)| ≤
      δ k / ((κ₀ - E) / Real.exp (ν * (1 / X ^ 2 + 1 / (γ * X)))) :=
    Aperanton.LastColdTwoLoopStepsFromOneStepMatchingOfBoxTests4D.abs_step_sub_le_of_matching
      (B := fun (j : ℕ) (β : ℝ) =>
        Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq β (2 ^ j * M₁))
      (L := fun j : ℕ => Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ j * M₁))
      (S := S) (bar := 1 / 80)
      (κ := (κ₀ - E) / Real.exp (ν * (1 / X ^ 2 + 1 / (γ * X))))
      (w := (1 - ν * (1 / X ^ 2 + 1 / (γ * X))) * (w₀ - t)) (ε := δ) (m := k)
      hκ
      (Aperanton.SimpleLieMatrixReduction4D.lastColdOf_bar G L (hpos k))
      (Aperanton.SimpleLieMatrixReduction4D.lastColdOf_bar G L (hpos (k + 1)))
      (fun β β' h1 h2 => hsl k β β' h1 h2) hw hm
  have hLkX : X ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ k * M₁) := by
    have h := hgrow k
    have h0 : 0 ≤ γ * (k : ℝ) := mul_nonneg hγ.le (Nat.cast_nonneg k)
    linarith
  have he : |(twoLoopStep γ ν)^[k] x -
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ k * M₁)| ≤
      δ k / ((κ₀ - E) / Real.exp (ν * (1 / X ^ 2 + 1 / (γ * X)))) := by
    rw [← hSy]
    exact hone
  have hfin := abs_twoLoopStep_sub_le (γ := γ) hν hXpos hsmall hyX hLkX he
  rw [hRy] at hfin
  exact hfin

open Aperanton.FourClausesFromTheSummableTwoLoopStepsByTheSharpnessZero4D in
/-- (4) THE STEP LAW OF THE LAST COLD COUPLING FROM THE ENTRY BOX AND THE MATCHING ALONG THE
    EXPLICIT TWO-LOOP STEP of a faithful carrier. -/
theorem summableTwoLoopSteps_of_entryBoxAndMatching
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d)
    {M₁ : ℕ} (hM₁ : 0 < M₁)
    (h : EntryBoxAndMatchingAlongTheTwoLoopStep L M₁
      (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F * Real.log 2)
      ((51 / 121 : ℝ) * (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F) ^ 2 *
        Real.log 2)) :
    LastColdSummableTwoLoopSteps
      L F M₁ := by
  obtain ⟨X, w₀, κ₀, η₀, t, Δ, E, δ, ε, hXpos, hsmall, hSig, hX, ht0, ht, hκ₀, hslope0,
    hmargin0, hmatch, hΔ, hΔκ, hΔη, hlip, hE, hEκ, hfit⟩ := h
  have hc₁ : 0 < Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F := by
    unfold Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
    have := F.hc_R_pos
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ : 0 < Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F *
      Real.log 2 := mul_pos hc₁ hlog2
  have hν : 0 ≤ (51 / 121 : ℝ) *
      (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F) ^ 2 * Real.log 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hlog2.le
  obtain ⟨hδs, hgrow, κ, hκ, hstep⟩ :=
    lastColdOf_twoLoopSteps_of_entryBox_and_matching L hM₁ hγ hν hXpos hsmall hSig hX ht0 ht
      hκ₀ hslope0 hmargin0 hmatch hΔ hΔκ hΔη hlip hE hEκ hfit
  have hfloor : ∀ᶠ m : ℕ in Filter.atTop,
      Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤
        Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
          G L M₁ m := by
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge
      ((Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F - X) /
        (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F * Real.log 2))
    refine Filter.eventually_atTop.mpr ⟨k₀, fun k hk => ?_⟩
    have h1 : X + Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F *
        Real.log 2 * (k : ℝ) ≤
        Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ k * M₁) := hgrow k
    have hk' : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have h3 : (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F - X) /
        (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F * Real.log 2) ≤
        (k : ℝ) := hk₀.trans hk'
    rw [div_le_iff₀ hγ] at h3
    have h4 : Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤
        Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ k * M₁) := by
      nlinarith [h1, h3]
    exact h4
  have hstep' : ∀ᶠ m : ℕ in Filter.atTop,
      |Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
            G L M₁ (m + 1) -
          Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
            G L M₁ m -
          Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F * Real.log 2 -
          ((51 / 121 : ℝ) *
            (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F) ^ 2 *
            Real.log 2) /
          Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
            G L M₁ m| ≤ δ m / κ :=
    Filter.Eventually.of_forall fun k => hstep k
  exact ⟨fun m => δ m / κ, hδs.div_const κ, hfloor, hstep'⟩

end

end Aperanton.StepLawFromTheEntryBoxAndTheMatchingAlongTheTwoLoopStep4D
