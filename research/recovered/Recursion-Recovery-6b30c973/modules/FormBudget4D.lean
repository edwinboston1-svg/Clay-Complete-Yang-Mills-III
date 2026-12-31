import Aperanton.ErrorOfTheFormOfALevelComesBackHalvedAndTheSharpnessIsItsCurlNumber4D
import Aperanton.MarginalNumbersOfTwoPotentialsJoinedByABoundedFieldAgreeUpToASmallPart4D
import Aperanton.LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D
import Aperanton.ChartModulusOfTheWeightOfALevelFromItsLocalBoundsAndItsMixedDifference4D

/- Additive candidate for III. No change to any imported theorem.
   The analytic estimate on the two moment increments is a paper lemma. -/
set_option autoImplicit false
namespace Aperanton.FormBudget4D
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe (cube4)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.ABlockStepOfSU2CarriesAChangeOfTheFineFieldToAChangeOfTheCoarseField4D (Mat2)
open Aperanton.LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D
open Aperanton.MarginalNumbersOfTwoPotentialsJoinedByABoundedFieldAgreeUpToASmallPart4D
open Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D
open Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
  (pairPow pairPow_pos distPow_sub_eq)
open Aperanton.FormOfTheTowerIsUnchangedByThePermutationsOfTheAxesAndItsKernelIsSymmetricNull4D
open Aperanton.ErrorOfTheFormOfALevelComesBackHalvedAndTheSharpnessIsItsCurlNumber4D
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (step_modulus_arith)
noncomputable section

/-- The axis of the joined ladder has squared Frobenius norm 1/2.
    This works also at t = 1. No use of the reflection at t = 0. -/
theorem joined_kernel {M : ℕ} [NeZero M]
    {F : ℝ × (Link4D (cube4 M) → Mat2) → ℝ}
    {Y : Link4D (cube4 M) → Fin 3 → ℝ × (Link4D (cube4 M) → Mat2) → ℝ}
    (h : JoinedOnCube F Y) (t : ℝ) :
    SymNullKernel (fun i j ↦ 2 * unitKer (fun U ↦ F (t, U)) su2Axis i j) := by
  have hc : CubeInvariant (fun U ↦ F (t, U)) su2Carrier :=
    ⟨fun z U hU ↦ h.shift t z U hU, fun π U hU ↦ h.perm t π U hU⟩
  have hs := symNullKernel_unitKer (h.gauge t) su2_groupAxis hc
  simpa only [zero_mul, add_zero] using symNullKernel_combo hs hs 2 0

/-- Use a positive error ceiling even at the first Wilson step. -/
theorem fresh_split {K ε X w d ρ : ℝ} (hK : 0 ≤ K) (hX : 0 ≤ X) (hx : X ≤ ε)
    (hw : w + d ≤ ρ * ε) :
    K * (ε + X) ^ 2 + w + d ≤ (4 * K) * ε ^ 2 + ρ * ε := by
  have ht : (ε + X) ^ 2 ≤ (2 * ε) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith [mul_le_mul_of_nonneg_left ht hK]

/-- A Schur upper bound on the three binary Fourier entries rules out the half floor. -/
theorem binary_floor_obstruction {a d u v c : ℝ} (ha : a ≤ 1 / 2)
    (hd : d ≤ a) (hu : |u| ≤ a / 2) (hv : |v| ≤ a / 2)
    (hc : c = d / 4 + (u - v) / 2) : c < 1 / 2 := by
  linarith [(abs_le.mp hu).2, (abs_le.mp hv).1]

/-- The lift bound of 2892 with both moments, in fixed units.
    The first argument of the kernel goes with the first lift. -/
theorem raw_step {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M m : ℕ}
    {A S γ η b w : ℝ} (hN : ∀ μ, N μ = M)
    (hS : 0 ≤ S) (hg : 0 < γ) (hg1 : γ ≤ 1 / 64) (hm : 1 ≤ m)
    {D : Link4D (scaleBox4D m N) → Link4D (scaleBox4D m N) → ℝ}
    {D' : Link4D N → Link4D N → ℝ}
    (hη : 0 ≤ η) (hs : SymNullKernel D)
    (hp : ∀ i j, |D i j| ≤ η * pairPow 20 i.1 j.1)
    (hc : |margCurl D| ≤ b) (ha : |margAniso D| ≤ b)
    (hnear : ∀ i j, ∃ x y, GaugedTail N m A S γ i x ∧ GaugedTail N m A S γ j y ∧
      |D' i j - kerForm D x y| ≤ w * pairPow 20 i.1 j.1)
    (i j : Link4D N) :
    |D' i j| ≤ (irrFactor A S γ m * irrConst * η +
       (|curlNum A S γ m| + |anisoNum A S γ m|) * b + w) * pairPow 20 i.1 j.1 := by
  obtain ⟨x, y, hx, hy, hr⟩ := hnear i j
  have hl := abs_kerForm_gaugedTails_le hN hS hg hg1 hm hx hy hη hs hp
  have hn : 0 ≤ curlNum A S γ m := by
    have hnear0 := nearPairFactor_nonneg hg m
    have hfar0 := farPairConst_nonneg hg S
    unfold curlNum
    positivity
  have h1 := mul_le_mul hc (le_abs_self (curlNum A S γ m)) hn ((abs_nonneg _).trans hc)
  have h2 := mul_le_mul ha (le_abs_self (anisoNum A S γ m))
    (anisoNum_nonneg hg A S m) ((abs_nonneg _).trans ha)
  calc
    |D' i j| ≤ |kerForm D x y| + |D' i j - kerForm D x y| := by
      have he : kerForm D x y + (D' i j - kerForm D x y) = D' i j := by ring
      have ht := abs_add_le (kerForm D x y) (D' i j - kerForm D x y)
      rw [he] at ht
      exact ht
    _ ≤ _ := by
      refine (add_le_add hl hr).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (pairPow_pos 20 _ _).le

/-- Budget for every prefix. u measures the raw weighted norm, v bounds both
    absolute moments. g is the cumulative allowance for moment leakage and noise. -/
theorem budget_induction (u v g : ℕ → ℝ) {B τ η : ℝ} (hB : 0 ≤ B)
    (hu : u 0 ≤ η) (hv : v 0 ≤ g 0)
    (hcap : ∀ n, g n ≤ τ) (hroom : B * τ ≤ η / 4)
    (hstep : ∀ n, u n ≤ η → v n ≤ τ →
      u (n+1) ≤ u n / 4 + B * v n + η / 2 ∧
      v (n+1) ≤ v n + (g (n+1) - g n)) :
    ∀ n, u n ≤ η ∧ v n ≤ g n := by
  intro n
  induction n with
  | zero => exact ⟨hu, hv⟩
  | succ n ih =>
    have h := ih.2.trans (hcap n)
    obtain ⟨h1,h2⟩ := hstep n ih.1 h
    exact ⟨by linarith [ih.1, mul_le_mul_of_nonneg_left h hB], by linarith [ih.2]⟩

section Readout
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
variable {K Q : Link4D N → Link4D N → ℝ}

/-- Convert fixed-unit error to the next anisotropy premise. -/
theorem read_aniso {β δ P ε ρ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (hP : 0 ≤ P)
    (hs : β / 2 ≤ levelSharp K Q)
    (hd : |levelSharp K Q - β| ≤ β * (640 * δ))
    (ha : |margAniso K - β * margAniso Q| ≤ 128 * (β * δ))
    (hq : |margAniso Q| ≤ 128 * P)
    (hb : (256 + 163840 * P) * δ ≤ ρ * ε) :
    |margAniso (levelErr K Q)| ≤ ρ * ε := by
  have hs0 : 0 < levelSharp K Q := (half_pos hβ).trans_le hs
  have h1 : |(β - levelSharp K Q) * margAniso Q| ≤ β * (640 * δ) * (128 * P) := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hd hq (abs_nonneg _) (by positivity)
  have he : levelSharp K Q * margAniso (levelErr K Q) =
      (margAniso K - β * margAniso Q) + (β - levelSharp K Q) * margAniso Q := by
    rw [margAniso_levelErr, mul_sub, ← mul_assoc, mul_inv_cancel₀ hs0.ne']
    ring
  have hx := (abs_add_le _ _).trans (add_le_add ha h1)
  rw [← he, abs_mul, abs_of_pos hs0] at hx
  refine le_trans ?_ hb
  refine le_of_mul_le_mul_left ?_ (half_pos hβ)
  exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans (hx.trans (le_of_eq (by ring)))

theorem read_form {M : ℕ} [NeZero M] (hN : N = cube4 M) (hM : 2 ≤ M)
    {β δ P ε ρ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (hP : 0 ≤ P)
    (hsmall : 1280 * δ ≤ 1) (hK : SymNullKernel K) (hQ : SymNullKernel Q)
    (hfloor : 1 / 2 ≤ margCurl Q)
    (h : ∀ i j, |K i j - β * Q i j| ≤ β * δ * pairPow 20 i.1 j.1)
    (hp : ∀ i j, |Q i j| ≤ P * pairPow 20 i.1 j.1)
    (hsize : (2 + 1280 * P) * δ ≤ ε / 2)
    (hbudget : (256 + 163840 * P) * δ ≤ ρ * ε) :
    β / 2 ≤ levelSharp K Q ∧ levelSharp K Q ≤ 3 * β / 2 ∧
      SymNullKernel (levelErr K Q) ∧ margCurl (levelErr K Q) = 0 ∧
      |margAniso (levelErr K Q)| ≤ ρ * ε ∧
      ∀ i j, |levelErr K Q i j| ≤ ε / 2 * pairPow 20 i.1 j.1 := by
  have hs := half_le_levelSharp hN hM hK hQ hfloor hβ.le hδ hsmall h
  have hd := abs_levelSharp_sub_le hN hM hK hQ hfloor hβ.le hδ h
  have ha := (margNumbers_near hN hM hK hQ hβ.le hδ h).2
  have hq := (irrKer_bounds hN hM hP hQ (fun i j ↦ by
    rw [distPow_sub_eq]; exact hp i j)).1.2
  refine ⟨hs, ?_, symNullKernel_levelErr hK hQ,
    margCurl_levelErr ((half_pos hβ).trans_le hs).ne',
    read_aniso hβ hδ hP hs hd ha hq hbudget, fun i j ↦ ?_⟩
  · linarith [(abs_le.mp hd).2, mul_le_mul_of_nonneg_left hsmall hβ.le]
  · exact (abs_levelErr_le hN hM hK hQ hfloor hβ hδ hsmall h hp i j).trans
      (mul_le_mul_of_nonneg_right hsize (pairPow_pos 20 _ _).le)
end Readout

/-- Chart modulus arithmetic with a signed mass loss. -/
theorem step_with_loss {c E L K κ e1 R2 B q1 W2 S2 Sy F0 Fx Fy D0 Dx Dy : ℝ}
    (hq1 : 0 ≤ q1) (hW2 : 0 ≤ W2) (hS2 : 0 ≤ S2)
    (he1 : (E + L) / 2 + K + κ / 2 ≤ e1) (hc1 : 0 ≤ e1)
    (hq : 65900 * e1 + R2 ≤ c / 2) (hW : 256 * e1 ≤ B)
    (hco : S2 ≤ 65900 * q1 + 256 * W2)
    (hF : c * q1 - L * S2 - E * S2 ≤ Fx + Fy - 2 * F0)
    (hker : D0 + (B * W2 - R2 * q1 - K * S2) ≤ (Dx + Dy) / 2) (hy : S2 = 1 / 4 * Sy) :
    D0 + F0 ≤ (Dx + Fx + (Dy + Fy)) / 2 - κ / 8 * Sy :=
  step_modulus_arith hq1 hW2 hS2 he1 hc1 hq hW hco (by linarith) hker hy

section Assemble
open Aperanton.ChartModulusOfTheWeightOfALevelFromItsLocalBoundsAndItsMixedDifference4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDers)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (atLink GaugeFun BoundTwo BoundThree)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.OneLoopBackgroundDetShift4D

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- A sufficient split for the exact form field. The first part is the
    constant sector and the second part needs only a mean-zero estimate. -/
theorem assemble_level {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
    {w : Link4D N → Link4D N → ℝ} {R : ℕ} {r₀ b₂ b₃ m₂ m₃ δ c : ℝ}
    (hg : GaugeFun F S₀ T₀)
    (h2 : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → (∀ e, ‖U e - 1‖ ≤ r₀) → ∀ e,
      BoundTwo F T₀ U e fun e' ↦ b₂ * w e e')
    (h3 : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → (∀ e, ‖U e - 1‖ ≤ r₀) → ∀ e,
      BoundThree F T₀ U e fun e' e'' ↦ b₃ * (w e e' * w e e''))
    (hc2 : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → ∀ e, ∀ a ∈ T₀,
      |rightDers [atLink e a, atLink e a] F U| ≤ m₂ * ‖a‖ ^ 2)
    (hc3 : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → ∀ e e', ∀ a ∈ T₀, ∀ b ∈ T₀,
      |rightDers [atLink e a, atLink e a, atLink e' b] F U| ≤ m₃ * ‖a‖ ^ 2 * ‖b‖)
    (hm : ∀ z : Site4D N, ∀ ρ : ℕ, ρ ≤ R → MixedLe F S₀ z ρ (ρ + R) r₀ δ)
    (hs : ∀ Y : Link4D N → M, (∀ e, Y e ∈ T₀) →
      ∃ (a : Fin 4 → M) (Z : Link4D N → M), (∀ μ, a μ ∈ T₀) ∧ (∀ e, Z e ∈ T₀) ∧
        (∀ μ, ∑ x : Site4D N, Z (x, μ) = 0) ∧ (∀ p, linPlaqCurl Y p = linPlaqCurl Z p) ∧
        rightDers [Y, Y] F 1 = rightDers [Z, Z] F 1 +
          rightDers [fun e : Link4D N ↦ a e.2, fun e : Link4D N ↦ a e.2] F 1)
    (hh : ∀ a : Fin 4 → M, (∀ μ, a μ ∈ T₀) →
      0 ≤ rightDers [fun e : Link4D N ↦ a e.2, fun e : Link4D N ↦ a e.2] F 1)
    (hz : ∀ Z : Link4D N → M, (∀ e, Z e ∈ T₀) → (∀ μ, ∑ x : Site4D N, Z (x, μ) = 0) →
      c * ∑ p : Plaquette4D N, ‖linPlaqCurl Z p‖ ^ 2 ≤ rightDers [Z, Z] F 1) :
    LevelBounds F S₀ T₀ w R r₀ b₂ b₃ m₂ m₃ δ c := by
  refine ⟨hg, h2, h3, hc2, hc3, hm, fun Y hY ↦ ?_⟩
  obtain ⟨a, Z, ha, hZ, h0, hp, he⟩ := hs Y hY
  rw [he]
  simp only [hp]
  exact (hz Z hZ h0).trans (le_add_of_nonneg_right (hh a ha))

end Assemble
end
end Aperanton.FormBudget4D
