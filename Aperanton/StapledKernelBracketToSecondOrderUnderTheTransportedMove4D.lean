/-
  Aperanton.StapledKernelBracketToSecondOrderUnderTheTransportedMove4D
  The kernel's bracket along the transported co-moving move, to the second order in the turn:
  the first-order changes of the stapled link action under the turn `W` and under `W⁻¹` are
  opposite, and with the chord of the exponential the two normalisers pay only the square of
  the first-order change. The second difference of the integrated slice along any coarse
  field, in every group, is then at most the fibre mean of the second difference of Wilson's
  action under the move plus a kernel term of the second order in the turn.
-/
import Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D

set_option linter.style.header false

/-!
# The kernel's bracket to the second order under the transported move

## What it binds

The transported co-moving move `transMove`, the loop of the far cell `farLoop`, the action of
the moved field in its commutator form and the second difference of the integrated slice
with the kernel's bracket (root 1014); the stapled link action `stapledLinkAct`, its
normaliser `stapledLinkNorm`, the kernels `stapledLinkKer` and `stapledBlockKer`; Wilson's
action `wilsonAction4D`, Wilson's expectation `ymExpect4D` and the fibre mean `softFibreMean`.

## What it proves

* `KB0` (`exp_le_cosh_add_sinh_div_mul`). The chord of the exponential: for `|x| ≤ ε`,
  `exp x ≤ cosh ε + (sinh ε / ε) x`.
* `KB1` (`integral_mul_exp_pair_le`). For a continuous positive weight `w` on the group and
  continuous `dp`, `dm` with `|dp| ≤ ε₁` and `|dp + dm| ≤ ε₂`:
  `(∫ w exp dp) (∫ w exp dm) ≤ exp (ε₂ + ε₁²) (∫ w)²`.
* `KB2` (`stapledLinkKer_bracket_le`, `stapledBlockKer_bracket_le`). THE KERNEL'S BRACKET TO
  THE SECOND ORDER: FROM a bound `ε₁ ℓ` of the change of the action of the coarse link `ℓ`
  under the turn and a bound `ε₂ ℓ` of the SUM of its changes under the turn and under the
  inverse turn, at every `v`: the bracket
  `2 log ker(U, V) − log ker(T_W U, V W) − log ker(T_W⁻¹ U, V W⁻¹)` is at most
  `Σ (2 ε₂ ℓ + (ε₁ ℓ)²)`.
* `KB3` (`stapledLinkAct_transMove_pair_abs_le`). For a class function `s`, FROM
  `|s (h (w g w⁻¹ g⁻¹)) + s (h (w⁻¹ g w g⁻¹)) − 2 s h| ≤ d₂ w g`: the sum of the two changes of
  the action is at most `(a / 192)` times the sum over the wires of `d₂` at the turn and the
  loop of the far cell.
* `KB4` (`stapled_integratedSlice_secondDifference_le_wilson_add_secondOrder`). IN EVERY
  GROUP, for a continuous class function `s`, `0 ≤ a`, a continuous `d₁` with
  `|s (h c) − s h| ≤ d₁ c` and a `d₂` as in `KB3`, continuous in the loop:
  `F(V W) + F(V W⁻¹) − 2 F(V)` is at most the fibre mean at `V` of the second difference of
  Wilson's action under the transported move plus the sum over the coarse links of
  `2 (a / 192) Σ d₂ (W ℓ) g` and of the square of `(a / 192) Σ d₁ ((W ℓ) g (W ℓ)⁻¹ g⁻¹)`, the
  inner sums over the wires, `g` the loop of the far cell.

## How it meets the other roots

Root 1014 bounds the bracket to the first order in the turn: `(a / 96) Σ d₁` at the
commutators of the two signs. Here the two signs are paired: the term `d₂` is the second
difference of `s` along the turn at a commutator (for a unitary carrier it is of the second
order in the turn and of the first order in the loop), and the first-order term enters
squared. This is the kernel half of the upper side of part (d1) of the rung tool on the
lattice's own measure, for every turn of every group (Task B1 of the plan of the seven
statements, act (2) of the list under root 1004's entry). The count read from root 961
stays seven.

## Its strength

`KB0` and `KB1` are real-variable and integral inequalities. `KB2` takes the two bounds as
hypotheses; `KB3` and `KB4` take the functions `d₁`, `d₂`. No statement bounds a loop of the
far cell: the right side of `KB4` reads the loops as they are, inside the fibre mean.

## The domain of the theorems

`KB0` on the reals; `KB1` for every compact second countable Hausdorff group with its Haar
probability; `KB2` to `KB4` on every doubled four-dimensional torus, for every order `σ₀`,
every coarse fields `W`, `V`, every coupling and every sharpness `0 ≤ a` (any sharpness for
`KB2`).
-/

set_option autoImplicit false

namespace Aperanton.StapledKernelBracketToSecondOrderUnderTheTransportedMove4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D
open Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D

noncomputable section

/-! ## Section 0 (`KB0`). The chord of the exponential -/

/-- **`KB0` (`exp_le_cosh_add_sinh_div_mul`).** THE CHORD OF THE EXPONENTIAL on `[−ε, ε]`. -/
theorem exp_le_cosh_add_sinh_div_mul {ε x : ℝ} (hε : 0 ≤ ε) (hx : |x| ≤ ε) :
    Real.exp x ≤ Real.cosh ε + Real.sinh ε / ε * x := by
  rcases hε.eq_or_lt with h0 | hpos
  · subst h0
    have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm hx (abs_nonneg x))
    subst hx0
    simp
  · have hx' := abs_le.mp hx
    have hne : ε ≠ 0 := hpos.ne'
    have h2ne : (2 : ℝ) * ε ≠ 0 := mul_ne_zero two_ne_zero hne
    have ht0 : 0 ≤ (x + ε) / (2 * ε) := div_nonneg (by linarith) (by linarith)
    have ht1 : (x + ε) / (2 * ε) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have key : (x + ε) / (2 * ε) * (2 * ε) = x + ε := div_mul_cancel₀ _ h2ne
    have hconv := convexOn_exp.2 (Set.mem_univ (-ε)) (Set.mem_univ ε)
      (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hconv
    have hxe : (1 - (x + ε) / (2 * ε)) * (-ε) + (x + ε) / (2 * ε) * ε = x := by
      linear_combination key
    have hrhs : (1 - (x + ε) / (2 * ε)) * Real.exp (-ε) + (x + ε) / (2 * ε) * Real.exp ε =
        Real.cosh ε + Real.sinh ε / ε * x := by
      rw [Real.cosh_eq, Real.sinh_eq]
      linear_combination (Real.exp ε - Real.exp (-ε)) / 2 * mul_inv_cancel₀ hne
    rw [hxe, hrhs] at hconv
    exact hconv

/-! ## Section 1 (`KB1`). Two weighted integrals of exponentials -/

/-- **`KB1` (`integral_mul_exp_pair_le`).** TWO WEIGHTED INTEGRALS OF EXPONENTIALS WHOSE
    EXPONENTS ARE OPPOSITE UP TO `ε₂`: for a continuous positive weight `w` and continuous
    `dp`, `dm` with `|dp| ≤ ε₁` and `|dp + dm| ≤ ε₂`, the product of the integrals of
    `w exp dp` and of `w exp dm` is at most `exp (ε₂ + ε₁²)` times the square of the integral
    of `w`. -/
theorem integral_mul_exp_pair_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {w dp dm : G → ℝ} (hw : Continuous w)
    (hwpos : ∀ v, 0 < w v) (hdp : Continuous dp) (hdm : Continuous dm) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (h1 : ∀ v, |dp v| ≤ ε₁) (h2 : ∀ v, |dp v + dm v| ≤ ε₂) :
    (∫ v : G, w v * Real.exp (dp v) ∂(probHaar G)) *
        (∫ v : G, w v * Real.exp (dm v) ∂(probHaar G)) ≤
      Real.exp (ε₂ + ε₁ ^ 2) *
        ((∫ v : G, w v ∂(probHaar G)) * (∫ v : G, w v ∂(probHaar G))) := by
  have hint : ∀ {f : G → ℝ}, Continuous f → Integrable f (probHaar G) := fun hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiw : Integrable (fun v : G ↦ w v) (probHaar G) := hint hw
  have hiwd : Integrable (fun v : G ↦ w v * dp v) (probHaar G) := hint (hw.mul hdp)
  have hiwp : Integrable (fun v : G ↦ w v * Real.exp (dp v)) (probHaar G) :=
    hint (hw.mul (Real.continuous_exp.comp hdp))
  have hiwm : Integrable (fun v : G ↦ w v * Real.exp (dm v)) (probHaar G) :=
    hint (hw.mul (Real.continuous_exp.comp hdm))
  have hiwn : Integrable (fun v : G ↦ w v * Real.exp (-dp v)) (probHaar G) :=
    hint (hw.mul (Real.continuous_exp.comp hdp.neg))
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∫ v : G, w v ∂(probHaar G) := ⟨_, rfl⟩
  obtain ⟨Np, hNp⟩ : ∃ Np : ℝ, Np = ∫ v : G, w v * Real.exp (dp v) ∂(probHaar G) :=
    ⟨_, rfl⟩
  obtain ⟨Nm, hNm⟩ : ∃ Nm : ℝ, Nm = ∫ v : G, w v * Real.exp (dm v) ∂(probHaar G) :=
    ⟨_, rfl⟩
  obtain ⟨Mm, hMm⟩ : ∃ Mm : ℝ, Mm = ∫ v : G, w v * Real.exp (-dp v) ∂(probHaar G) :=
    ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∫ v : G, w v * dp v ∂(probHaar G) := ⟨_, rfl⟩
  rw [← hNp, ← hNm, ← hN]
  have hNp0 : 0 ≤ Np := by
    rw [hNp]
    exact integral_nonneg fun v ↦ mul_nonneg (hwpos v).le (Real.exp_pos _).le
  have hMm0 : 0 ≤ Mm := by
    rw [hMm]
    exact integral_nonneg fun v ↦ mul_nonneg (hwpos v).le (Real.exp_pos _).le
  have hNm_le : Nm ≤ Real.exp ε₂ * Mm := by
    rw [hNm, hMm, ← integral_const_mul]
    refine integral_mono hiwm (hiwn.const_mul _) fun v ↦ ?_
    change w v * Real.exp (dm v) ≤ Real.exp ε₂ * (w v * Real.exp (-dp v))
    have he : Real.exp (dm v) ≤ Real.exp ε₂ * Real.exp (-dp v) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (h2 v)).2])
    calc w v * Real.exp (dm v) ≤ w v * (Real.exp ε₂ * Real.exp (-dp v)) :=
          mul_le_mul_of_nonneg_left he (hwpos v).le
      _ = Real.exp ε₂ * (w v * Real.exp (-dp v)) := by ring
  have hNp_le : Np ≤ Real.cosh ε₁ * N + Real.sinh ε₁ / ε₁ * D := by
    rw [hNp, hN, hD, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hiw.const_mul _) (hiwd.const_mul _)]
    refine integral_mono hiwp ((hiw.const_mul _).add (hiwd.const_mul _)) fun v ↦ ?_
    change w v * Real.exp (dp v) ≤
      Real.cosh ε₁ * w v + Real.sinh ε₁ / ε₁ * (w v * dp v)
    have he := mul_le_mul_of_nonneg_left (exp_le_cosh_add_sinh_div_mul hε₁ (h1 v))
      (hwpos v).le
    calc w v * Real.exp (dp v) ≤ w v * (Real.cosh ε₁ + Real.sinh ε₁ / ε₁ * dp v) := he
      _ = Real.cosh ε₁ * w v + Real.sinh ε₁ / ε₁ * (w v * dp v) := by ring
  have hMm_le : Mm ≤ Real.cosh ε₁ * N - Real.sinh ε₁ / ε₁ * D := by
    rw [hMm, hN, hD, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hiw.const_mul _) (hiwd.const_mul _)]
    refine integral_mono hiwn ((hiw.const_mul _).sub (hiwd.const_mul _)) fun v ↦ ?_
    change w v * Real.exp (-dp v) ≤
      Real.cosh ε₁ * w v - Real.sinh ε₁ / ε₁ * (w v * dp v)
    have habs : |(-dp v)| ≤ ε₁ := by
      rw [abs_neg]
      exact h1 v
    have he := mul_le_mul_of_nonneg_left (exp_le_cosh_add_sinh_div_mul hε₁ habs)
      (hwpos v).le
    calc w v * Real.exp (-dp v) ≤ w v * (Real.cosh ε₁ + Real.sinh ε₁ / ε₁ * (-dp v)) := he
      _ = Real.cosh ε₁ * w v - Real.sinh ε₁ / ε₁ * (w v * dp v) := by ring
  have hA : 0 ≤ Real.cosh ε₁ * N + Real.sinh ε₁ / ε₁ * D := hNp0.trans hNp_le
  have hprod : Np * Mm ≤ (Real.cosh ε₁ * N) ^ 2 := by
    calc Np * Mm ≤ (Real.cosh ε₁ * N + Real.sinh ε₁ / ε₁ * D) * Mm :=
          mul_le_mul_of_nonneg_right hNp_le hMm0
      _ ≤ (Real.cosh ε₁ * N + Real.sinh ε₁ / ε₁ * D) *
            (Real.cosh ε₁ * N - Real.sinh ε₁ / ε₁ * D) :=
          mul_le_mul_of_nonneg_left hMm_le hA
      _ ≤ (Real.cosh ε₁ * N) ^ 2 := by nlinarith [sq_nonneg (Real.sinh ε₁ / ε₁ * D)]
  have hC2 : Real.cosh ε₁ * Real.cosh ε₁ ≤ Real.exp (ε₁ ^ 2) := by
    have h := mul_self_le_mul_self (Real.cosh_pos ε₁).le (Real.cosh_le_exp_half_sq ε₁)
    rwa [← Real.exp_add, add_halves] at h
  have hNN : 0 ≤ N * N := mul_self_nonneg N
  calc Np * Nm ≤ Np * (Real.exp ε₂ * Mm) := mul_le_mul_of_nonneg_left hNm_le hNp0
    _ = Real.exp ε₂ * (Np * Mm) := by ring
    _ ≤ Real.exp ε₂ * ((Real.cosh ε₁ * N) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp ε₂ * ((Real.cosh ε₁ * Real.cosh ε₁) * (N * N)) := by ring
    _ ≤ Real.exp ε₂ * (Real.exp (ε₁ ^ 2) * (N * N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC2 hNN) (Real.exp_pos _).le
    _ = Real.exp (ε₂ + ε₁ ^ 2) * (N * N) := by
        rw [Real.exp_add]
        ring

/-! ## Section 2 (`KB2`). The kernel's bracket to the second order -/

/-- **`KB2` (`stapledLinkKer_bracket_le`).** THE BRACKET OF ONE LINK KERNEL: FROM a bound `ε₁`
    of the change of the action of the coarse link under the turn and a bound `ε₂` of the sum
    of its changes under the turn and under the inverse turn, at every `v`, the bracket of the
    link kernel is at most `2 ε₂ + ε₁²`. -/
theorem stapledLinkKer_bracket_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁)
    (h1 : ∀ v : G, |stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) -
      stapledLinkAct s a U ℓ v| ≤ ε₁)
    (h2 : ∀ v : G, |(stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) -
        stapledLinkAct s a U ℓ v) +
      (stapledLinkAct s a (transMove hNf σ₀ W⁻¹ U) ℓ (v * (W ℓ)⁻¹) -
        stapledLinkAct s a U ℓ v)| ≤ ε₂) (v : G) :
    2 * Real.log (stapledLinkKer G s a U ℓ v) -
        Real.log (stapledLinkKer G s a (transMove hNf σ₀ W U) ℓ (v * W ℓ)) -
        Real.log (stapledLinkKer G s a (transMove hNf σ₀ W⁻¹ U) ℓ (v * (W ℓ)⁻¹)) ≤
      2 * ε₂ + ε₁ ^ 2 := by
  have hN := stapledLinkNorm_pos G hs a U ℓ
  have hNp := stapledLinkNorm_pos G hs a (transMove hNf σ₀ W U) ℓ
  have hNm := stapledLinkNorm_pos G hs a (transMove hNf σ₀ W⁻¹ U) ℓ
  have hcA : Continuous fun v : G ↦ stapledLinkAct s a U ℓ v := by
    have h := continuous_stapledLinkAct_mul_right hs a U ℓ (1 : G)
    simp only [mul_one] at h
    exact h
  have hcAp := continuous_stapledLinkAct_mul_right hs a (transMove hNf σ₀ W U) ℓ (W ℓ)
  have hcAm := continuous_stapledLinkAct_mul_right hs a (transMove hNf σ₀ W⁻¹ U) ℓ (W ℓ)⁻¹
  have hsplit : ∀ x y : ℝ, Real.exp y = Real.exp x * Real.exp (y - x) := fun x y ↦ by
    rw [← Real.exp_add]
    congr 1
    ring
  have hNpeq : stapledLinkNorm G s a (transMove hNf σ₀ W U) ℓ =
      ∫ v : G, Real.exp (stapledLinkAct s a U ℓ v) *
        Real.exp (stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) -
          stapledLinkAct s a U ℓ v) ∂(probHaar G) := by
    have h := (integral_mul_right_eq_self (μ := probHaar G)
      (fun v : G ↦ Real.exp (stapledLinkAct s a (transMove hNf σ₀ W U) ℓ v)) (W ℓ)).symm
    refine h.trans (congrArg (fun f : G → ℝ ↦ ∫ v : G, f v ∂(probHaar G))
      (funext fun v ↦ ?_))
    exact hsplit _ _
  have hNmeq : stapledLinkNorm G s a (transMove hNf σ₀ W⁻¹ U) ℓ =
      ∫ v : G, Real.exp (stapledLinkAct s a U ℓ v) *
        Real.exp (stapledLinkAct s a (transMove hNf σ₀ W⁻¹ U) ℓ (v * (W ℓ)⁻¹) -
          stapledLinkAct s a U ℓ v) ∂(probHaar G) := by
    have h := (integral_mul_right_eq_self (μ := probHaar G)
      (fun v : G ↦ Real.exp (stapledLinkAct s a (transMove hNf σ₀ W⁻¹ U) ℓ v))
      (W ℓ)⁻¹).symm
    refine h.trans (congrArg (fun f : G → ℝ ↦ ∫ v : G, f v ∂(probHaar G))
      (funext fun v ↦ ?_))
    exact hsplit _ _
  have hNeq : stapledLinkNorm G s a U ℓ =
      ∫ v : G, Real.exp (stapledLinkAct s a U ℓ v) ∂(probHaar G) := rfl
  have hpair := integral_mul_exp_pair_le G
    (w := fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v))
    (dp := fun v : G ↦ stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) -
      stapledLinkAct s a U ℓ v)
    (dm := fun v : G ↦ stapledLinkAct s a (transMove hNf σ₀ W⁻¹ U) ℓ (v * (W ℓ)⁻¹) -
      stapledLinkAct s a U ℓ v)
    (Real.continuous_exp.comp hcA) (fun v ↦ Real.exp_pos _) (hcAp.sub hcA) (hcAm.sub hcA)
    hε₁ h1 h2
  have hprod : stapledLinkNorm G s a (transMove hNf σ₀ W U) ℓ *
      stapledLinkNorm G s a (transMove hNf σ₀ W⁻¹ U) ℓ ≤
      Real.exp (ε₂ + ε₁ ^ 2) *
        (stapledLinkNorm G s a U ℓ * stapledLinkNorm G s a U ℓ) := by
    rw [hNpeq, hNmeq, hNeq]
    exact hpair
  have hlog := Real.log_le_log (mul_pos hNp hNm) hprod
  rw [Real.log_mul hNp.ne' hNm.ne',
    Real.log_mul (Real.exp_pos _).ne' (mul_pos hN hN).ne', Real.log_exp,
    Real.log_mul hN.ne' hN.ne'] at hlog
  have hv := abs_le.mp (h2 v)
  unfold stapledLinkKer
  rw [Real.log_div (Real.exp_pos _).ne' hN.ne', Real.log_div (Real.exp_pos _).ne' hNp.ne',
    Real.log_div (Real.exp_pos _).ne' hNm.ne', Real.log_exp, Real.log_exp, Real.log_exp]
  linarith [hv.1]

/-- **`KB2` (`stapledBlockKer_bracket_le`).** THE KERNEL'S BRACKET TO THE SECOND ORDER: FROM
    the bounds `ε₁ ℓ`, `ε₂ ℓ` at every coarse link and every `v`, the bracket of the block
    kernel along the transported move is at most `Σ (2 ε₂ ℓ + (ε₁ ℓ)²)`. -/
theorem stapledBlockKer_bracket_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (V : Link4D Nc → G) {ε₁ ε₂ : Link4D Nc → ℝ}
    (hε₁ : ∀ ℓ, 0 ≤ ε₁ ℓ)
    (h1 : ∀ (ℓ : Link4D Nc) (v : G),
      |stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) -
        stapledLinkAct s a U ℓ v| ≤ ε₁ ℓ)
    (h2 : ∀ (ℓ : Link4D Nc) (v : G),
      |(stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) -
          stapledLinkAct s a U ℓ v) +
        (stapledLinkAct s a (transMove hNf σ₀ W⁻¹ U) ℓ (v * (W ℓ)⁻¹) -
          stapledLinkAct s a U ℓ v)| ≤ ε₂ ℓ) :
    2 * Real.log (stapledBlockKer G s a U V) -
        Real.log (stapledBlockKer G s a (transMove hNf σ₀ W U) (V * W)) -
        Real.log (stapledBlockKer G s a (transMove hNf σ₀ W⁻¹ U) (V * W⁻¹)) ≤
      ∑ ℓ : Link4D Nc, (2 * ε₂ ℓ + ε₁ ℓ ^ 2) := by
  rw [log_stapledBlockKer_eq_sum G hs a U V,
    log_stapledBlockKer_eq_sum G hs a (transMove hNf σ₀ W U) (V * W),
    log_stapledBlockKer_eq_sum G hs a (transMove hNf σ₀ W⁻¹ U) (V * W⁻¹), Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  exact stapledLinkKer_bracket_le G hNf hs a σ₀ W U ℓ (hε₁ ℓ) (h1 ℓ) (h2 ℓ) (V ℓ)

/-! ## Section 3 (`KB3`). The sum of the two changes of the action -/

/-- **`KB3` (`stapledLinkAct_transMove_pair_abs_le`).** THE TWO SIGNS PAIRED: for a class
    function `s`, FROM `|s (h (w g w⁻¹ g⁻¹)) + s (h (w⁻¹ g w g⁻¹)) − 2 s h| ≤ d₂ w g`, the sum of
    the changes of the action of the coarse link under the turn and under the inverse turn is
    at most `(a / 192)` times the sum over the wires of `d₂` at the turn and the loop of the
    far cell. -/
theorem stapledLinkAct_transMove_pair_abs_le {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : ∀ x y : G, s (x * y) = s (y * x)) {a : ℝ} (ha : 0 ≤ a)
    {d₂ : G → G → ℝ}
    (hd2 : ∀ h w g : G, |s (h * (w * g * w⁻¹ * g⁻¹)) + s (h * (w⁻¹ * g * w * g⁻¹)) -
      2 * s h| ≤ d₂ w g)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) (ℓ : Link4D Nc)
    (v : G) :
    |(stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) - stapledLinkAct s a U ℓ v) +
      (stapledLinkAct s a (transMove hNf σ₀ W⁻¹ U) ℓ (v * (W ℓ)⁻¹) -
        stapledLinkAct s a U ℓ v)| ≤
      (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        d₂ (W ℓ) (farLoop σ₀ U ℓ η σ) := by
  have ha' : (0 : ℝ) ≤ a / 192 := div_nonneg ha (by norm_num)
  have hp := stapledLinkAct_transMove hNf hs a σ₀ W U ℓ v
  have hm := stapledLinkAct_transMove hNf hs a σ₀ W⁻¹ U ℓ v
  simp only [Pi.inv_apply, inv_inv] at hm
  have h0 := stapledLinkAct_def s a U ℓ v
  have hcomb : (stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) -
        stapledLinkAct s a U ℓ v) +
      (stapledLinkAct s a (transMove hNf σ₀ W⁻¹ U) ℓ (v * (W ℓ)⁻¹) -
        stapledLinkAct s a U ℓ v) =
      (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v *
            (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ * (farLoop σ₀ U ℓ η σ)⁻¹)) +
          s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v *
            ((W ℓ)⁻¹ * farLoop σ₀ U ℓ η σ * W ℓ * (farLoop σ₀ U ℓ η σ)⁻¹)) -
          2 * s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)) := by
    rw [hp, hm, h0]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hcomb, abs_mul, abs_of_nonneg ha']
  refine mul_le_mul_of_nonneg_left ?_ ha'
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  exact hd2 _ _ _

/-! ## Section 4 (`KB4`). The second difference with a kernel term of the second order -/

/-- **`KB4` (`stapled_integratedSlice_secondDifference_le_wilson_add_secondOrder`).** THE SECOND
    DIFFERENCE OF THE INTEGRATED SLICE ALONG ANY COARSE FIELD, IN EVERY GROUP, WITH THE KERNEL
    TERM OF THE SECOND ORDER: for a continuous class function `s`, `0 ≤ a`, a continuous `d₁`
    with `|s (h c) − s h| ≤ d₁ c` and a `d₂`, continuous in the loop, that bounds the second
    difference of `s` along the turn at a commutator, the second difference is at most the
    fibre mean at `V` of the second difference of Wilson's action under the transported move
    plus the sum over the coarse links of twice `(a / 192) Σ d₂ (W ℓ) g` and of the square of
    `(a / 192) Σ d₁ ((W ℓ) g (W ℓ)⁻¹ g⁻¹)`, the inner sums over the wires. -/
theorem stapled_integratedSlice_secondDifference_le_wilson_add_secondOrder (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hcl : ∀ x y : G, s (x * y) = s (y * x)) {a : ℝ}
    (ha : 0 ≤ a) (β : ℝ) {d₁ : G → ℝ} (hd1c : Continuous d₁)
    (hd1 : ∀ h c : G, |s (h * c) - s h| ≤ d₁ c) {d₂ : G → G → ℝ}
    (hd2c : ∀ w : G, Continuous (d₂ w))
    (hd2 : ∀ h w g : G, |s (h * (w * g * w⁻¹ * g⁻¹)) + s (h * (w⁻¹ * g * w * g⁻¹)) -
      2 * s h| ≤ d₂ w g)
    (σ₀ : Equiv.Perm (Fin 4)) (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W))) +
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) ≤
      softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
        (fun U ↦
          (2 * wilsonAction4D s β U - wilsonAction4D s β (transMove hNf σ₀ W U) -
            wilsonAction4D s β (transMove hNf σ₀ W⁻¹ U)) +
          ∑ ℓ : Link4D Nc,
            (2 * ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                d₂ (W ℓ) (farLoop σ₀ U ℓ η σ)) +
              ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                d₁ (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ * (farLoop σ₀ U ℓ η σ)⁻¹)) ^ 2)) := by
  have ha' : (0 : ℝ) ≤ a / 192 := div_nonneg ha (by norm_num)
  have hd1nn : ∀ c : G, 0 ≤ d₁ c := fun c ↦ (abs_nonneg _).trans (hd1 1 c)
  have hcK : ∀ Y : Link4D Nc → G,
      Continuous fun U : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Y :=
    fun Y ↦ continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Y
  have hp : ∀ (Y : Link4D Nc → G) (U : Link4D Nf → G),
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Y :=
    fun Y U ↦ stapledBlockKer_pos G hs a U Y
  have hcA : Continuous fun U : Link4D Nf → G ↦ wilsonAction4D s β U := by
    have h := (continuous_wilsonBoltzmann4D G (N := Nf) hs β).log
      (fun U ↦ (wilsonBoltzmann4D_pos s β U).ne')
    have he : (fun U : Link4D Nf → G ↦ Real.log (wilsonBoltzmann4D s β U)) =
        fun U ↦ wilsonAction4D s β U := funext fun U ↦ by
      unfold wilsonBoltzmann4D
      exact Real.log_exp _
    rw [he] at h
    exact h
  have hcT : ∀ Y : Link4D Nc → G, Continuous (transMove hNf σ₀ Y :
      (Link4D Nf → G) → (Link4D Nf → G)) := fun Y ↦ continuous_transMove hNf σ₀ Y
  have hcLoop : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → G ↦ farLoop σ₀ U ℓ η σ := fun ℓ η σ ↦ by
    unfold farLoop farTrans
    exact (continuous_fwdTransPath' _ _ _).mul (continuous_fwdTransPath' _ _ _).inv
  have hcWil : Continuous fun U : Link4D Nf → G ↦
      2 * wilsonAction4D s β U - wilsonAction4D s β (transMove hNf σ₀ W U) -
        wilsonAction4D s β (transMove hNf σ₀ W⁻¹ U) :=
    ((continuous_const.mul hcA).sub (hcA.comp (hcT W))).sub (hcA.comp (hcT W⁻¹))
  have hcKer : Continuous fun U : Link4D Nf → G ↦
      2 * Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) -
        Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (transMove hNf σ₀ W U) (V * W)) -
        Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (transMove hNf σ₀ W⁻¹ U) (V * W⁻¹)) :=
    ((continuous_const.mul ((hcK V).log fun U ↦ (hp V U).ne')).sub
      (((hcK (V * W)).comp (hcT W)).log fun U ↦ (hp (V * W) _).ne')).sub
      (((hcK (V * W⁻¹)).comp (hcT W⁻¹)).log fun U ↦ (hp (V * W⁻¹) _).ne')
  have hcSec : Continuous fun U : Link4D Nf → G ↦
      ∑ ℓ : Link4D Nc,
        (2 * ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            d₂ (W ℓ) (farLoop σ₀ U ℓ η σ)) +
          ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            d₁ (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ * (farLoop σ₀ U ℓ η σ)⁻¹)) ^ 2) := by
    refine continuous_finsetSum _ fun ℓ _ ↦ ?_
    refine (continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦ ?_))).add ((continuous_const.mul
        (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦ ?_)).pow 2)
    · exact (hd2c (W ℓ)).comp (hcLoop ℓ η σ)
    · exact hd1c.comp (((continuous_const.mul (hcLoop ℓ η σ)).mul continuous_const).mul
        (hcLoop ℓ η σ).inv)
  refine (stapled_integratedSlice_secondDifference_le_wilson_add_kernel G hNf hs a β σ₀
    W V).trans ?_
  refine softFibreMean_mono' G hs β (hcK V) (hp V) (hcWil.add hcKer) (hcWil.add hcSec)
    fun U ↦ ?_
  have hbr := stapledBlockKer_bracket_le G hNf hs a σ₀ W U V
    (ε₁ := fun ℓ ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      d₁ (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ * (farLoop σ₀ U ℓ η σ)⁻¹))
    (ε₂ := fun ℓ ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      d₂ (W ℓ) (farLoop σ₀ U ℓ η σ))
    (fun ℓ ↦ mul_nonneg ha' (Finset.sum_nonneg fun η _ ↦
      Finset.sum_nonneg fun σ _ ↦ hd1nn _))
    (fun ℓ v ↦ stapledLinkAct_transMove_sub_abs_le hNf hcl ha hd1 σ₀ W U ℓ v)
    (fun ℓ v ↦ stapledLinkAct_transMove_pair_abs_le hNf hcl ha hd2 σ₀ W U ℓ v)
  linarith [hbr]

end

end Aperanton.StapledKernelBracketToSecondOrderUnderTheTransportedMove4D
