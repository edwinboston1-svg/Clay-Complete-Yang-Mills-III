/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DialResponseOfTheHessianFormAtEveryDialAndOfTheStiffnessTensor4D
import Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

/-!
# A microscopic source through two stapled Wilson integrations

Insert the source before either integration. The entire first marginal
is the weight at the second step. Its logarithmic derivative is the
conditional mean on the first fiber and generally depends on the source.
Fubini moves any continuous middle insertion back to the original box,
so no differentiability estimate for a guessed effective action is needed.
-/
namespace Aperanton.SourceThroughTwoWilsonBlocks4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N M L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
  {s : G → ℝ}

local notation "Cfg" n:max => (Link4D n → G)

def fine (s : G → ℝ) (β : ℝ) (φ : Cfg N → ℝ) (t : ℝ) (U : Cfg N) : ℝ :=
  Real.exp (wilsonAction4D s β U + t * φ U)

def middle (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] (s : G → ℝ)
    (β a : ℝ) (φ : Cfg N → ℝ) (t : ℝ) : Cfg M → ℝ :=
  stepStapledWeight G s a (fine s β φ t)

/-- Conditional expectation of the microscopic insertion on the first fiber. -/
def score (s : G → ℝ) (β a : ℝ) (φ : Cfg N → ℝ) (t : ℝ) (V : Cfg M) : ℝ :=
  stepStapledWeight G s a (fun U ↦ fine s β φ t U * φ U) V / middle M s β a φ t V

def second (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] (s : G → ℝ)
    (β a b : ℝ) (φ : Cfg N → ℝ) (t : ℝ) : Cfg L → ℝ :=
  stepStapledWeight G s b (middle M s β a φ t)

theorem fine_cont (hs : Continuous s) (β : ℝ) {φ : Cfg N → ℝ} (hφ : Continuous φ)
    (t : ℝ) : Continuous (fine s β φ t) :=
  ((continuous_wilsonAction4D_tilt G hs β).add (continuous_const.mul hφ)).rexp

theorem middle_cont (hs : Continuous s) (β a : ℝ) {φ : Cfg N → ℝ} (hφ : Continuous φ)
    (t : ℝ) : Continuous (middle M s β a φ t) :=
  continuous_stepStapledWeight G hs a (fine_cont hs β hφ t)

theorem middle_pos (hs : Continuous s) (β a : ℝ) {φ : Cfg N → ℝ} (hφ : Continuous φ)
    (t : ℝ) (V : Cfg M) : 0 < middle M s β a φ t V :=
  stepStapledWeight_pos G hs a (fine_cont hs β hφ t) (fun _ ↦ Real.exp_pos _) V

theorem score_cont (hs : Continuous s) (β a : ℝ) {φ : Cfg N → ℝ} (hφ : Continuous φ)
    (t : ℝ) : Continuous (score (M := M) s β a φ t) :=
  (continuous_stepStapledWeight G hs a ((fine_cont hs β hφ t).mul hφ)).div
    (middle_cont hs β a hφ t) (fun V ↦ (middle_pos hs β a hφ t V).ne')

theorem second_pos (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] (hs : Continuous s)
    (β a b : ℝ) {φ : Cfg N → ℝ} (hφ : Continuous φ) (t : ℝ) (Z : Cfg L) :
    0 < second M s β a b φ t Z :=
  stepStapledWeight_pos G hs b (middle_cont hs β a hφ t) (middle_pos hs β a hφ t) Z

theorem middle_mul_score (hs : Continuous s) (β a : ℝ) {φ : Cfg N → ℝ}
    (hφ : Continuous φ) (t : ℝ) (V : Cfg M) :
    middle M s β a φ t V * score s β a φ t V =
      stepStapledWeight G s a (fun U ↦ fine s β φ t U * φ U) V :=
  mul_div_cancel₀ _ (middle_pos hs β a hφ t V).ne'

omit [T2Space G] in
/-- Integration against a test on the middle box transposes the first kernel. -/
theorem transpose_step (hs : Continuous s) (a : ℝ)
    {W : Cfg N → ℝ} (hW : Continuous W) {H : Cfg M → ℝ} (hH : Continuous H) :
    (∫ V, stepStapledWeight G s a W V * H V ∂linkHaar4D G M) =
      ∫ U, W U * (∫ V, stapledBlockKer G s a U V * H V ∂linkHaar4D G M) ∂linkHaar4D G N := by
  have hc : Continuous (fun x : Cfg M × Cfg N ↦
      stapledBlockKer G s a x.2 x.1 * W x.2 * H x.1) :=
    (((continuous_stapledBlockKer G hs a).comp
      (continuous_snd.prodMk continuous_fst)).mul (hW.comp continuous_snd)).mul
      (hH.comp continuous_fst)
  have hi := hc.integrable_of_hasCompactSupport
    (μ := (linkHaar4D G M).prod (linkHaar4D G N)) (HasCompactSupport.of_compactSpace _)
  unfold stepStapledWeight
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by dsimp only; ring)

/-- The test may include the second kernel and any signed middle observable. -/
theorem test_derivative (hs : Continuous s) (β a : ℝ)
    {φ : Cfg N → ℝ} (hφ : Continuous φ) {H : Cfg M → ℝ} (hH : Continuous H) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ V, middle M s β a φ u V * H V ∂linkHaar4D G M)
      (∫ V, middle M s β a φ t V * score s β a φ t V * H V ∂linkHaar4D G M) t := by
  let F := fun U : Cfg N ↦ ∫ V, stapledBlockKer G s a U V * H V ∂linkHaar4D G M
  have hF : Continuous F :=
    continuous_integral_compact (linkHaar4D G M)
      (fun U V ↦ stapledBlockKer G s a U V * H V)
      ((continuous_stapledBlockKer G hs a).mul (hH.comp continuous_snd))
  have hd := hasDerivAt_integral_exp_tilt_mul G (continuous_wilsonAction4D_tilt G hs β) hφ hF t
  simp_rw [middle_mul_score hs β a hφ t]
  rw [transpose_step (W := fun U ↦ fine s β φ t U * φ U) hs a ((fine_cont hs β hφ t).mul hφ) hH]
  have he (u : ℝ) : (∫ V, middle M s β a φ u V * H V ∂linkHaar4D G M) =
      ∫ U, fine s β φ u U * F U ∂linkHaar4D G N :=
    transpose_step hs a (fine_cont hs β hφ u) hH
  simp_rw [he]
  have heq : (fun U ↦ fine s β φ t U * φ U * F U) =
      (fun U ↦ fine s β φ t U * (F U * φ U)) := by
    funext U
    ring
  rw [heq]
  exact hd

theorem second_derivative (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)]
    (hs : Continuous s) (β a b : ℝ) {φ : Cfg N → ℝ} (hφ : Continuous φ)
    (t : ℝ) (Z : Cfg L) :
    HasDerivAt (fun u ↦ second M s β a b φ u Z)
      (stepStapledWeight G s b (fun V : Cfg M ↦ middle M s β a φ t V * score s β a φ t V) Z)
      t := by
  have h := test_derivative hs β a hφ
    (continuous_stapledBlockKer_left G (Nf := M) hs b Z) t
  unfold second stepStapledWeight
  simpa only [mul_comm (stapledBlockKer G s b _ Z)] using h

/-- Logarithmic response after both integrations, with the exact first score. -/
theorem log_second_derivative (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)]
    (hs : Continuous s) (β a b : ℝ) {φ : Cfg N → ℝ} (hφ : Continuous φ)
    (t : ℝ) (Z : Cfg L) :
    HasDerivAt (fun u ↦ Real.log (second M s β a b φ u Z))
      (stepStapledWeight G s b (fun V : Cfg M ↦ middle M s β a φ t V * score s β a φ t V) Z /
        second M s β a b φ t Z) t :=
  (second_derivative M hs β a b hφ t Z).log (second_pos M hs β a b hφ t Z).ne'

/-- At every value of the fine source, differentiating a second-fiber
expectation inserts the first score and subtracts its disconnected part. -/
theorem fibre_derivative (hs : Continuous s) (β a : ℝ) {φ : Cfg N → ℝ}
    (hφ : Continuous φ) {K F : Cfg M → ℝ} (hK : Continuous K) (hp : ∀ V, 0 < K V)
    (hF : Continuous F) (t : ℝ) :
    let κ := fun u V ↦ middle M s β a φ u V * K V
    let E := softFibreMean G s 0 (κ t)
    HasDerivAt (fun u ↦ softFibreMean G s 0 (κ u) F)
      (E (fun V ↦ F V * score s β a φ t V) - E F * E (score s β a φ t)) t := by
  intro κ E
  let I := fun u (H : Cfg M → ℝ) ↦ ∫ V, κ u V * H V ∂linkHaar4D G M
  let Z := fun u ↦ ∫ V, κ u V ∂linkHaar4D G M
  have hz : 0 < Z t :=
    ColdTiltTransferBetweenTwoWeightPairs4D.integral_pos_linkHaar G
      ((middle_cont hs β a hφ t).mul hK) fun V ↦ mul_pos (middle_pos hs β a hφ t V) (hp V)
  have hd : HasDerivAt Z (I t (score s β a φ t)) t := by
    have h := test_derivative hs β a hφ hK t
    simpa only [Z,I,κ,mul_right_comm _ (score s β a φ t _) (K _)] using h
  have hn : HasDerivAt (fun u ↦ I u F) (I t (fun V ↦ F V * score s β a φ t V)) t := by
    have h := test_derivative hs β a hφ (H := fun V ↦ K V * F V) (hK.mul hF) t
    simp only [I,κ,mul_assoc] at h ⊢
    simpa only [mul_comm (score s β a φ t _) (K _ * F _),mul_assoc] using h
  have hm (u) (H : Cfg M → ℝ) : softFibreMean G s 0 (κ u) H = I u H / Z u := by
    unfold softFibreMean ymExpect4D
    simp only [wilsonPartition4D_beta_zero, div_one, wilsonBoltzmann4D_beta_zero, one_mul]
    rfl
  unfold E
  simp_rw [hm]
  convert hn.div hd hz.ne' using 1
  field_simp

end
end Aperanton.SourceThroughTwoWilsonBlocks4D
