/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedSourcesOfTwoWilsonBlocks4D

/-!
# A retained Wilson response with prescribed fine links

Use the same configuration P U in the full action, insertion and first
kernel. This allows the exterior to stay fixed during both integrations.
The sharpness parameters and the retained configuration are unrestricted.
-/
namespace Aperanton.RetainedWilsonResponsesWithFixedLinks4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.SourceThroughTwoWilsonBlocks4D
open Aperanton.SignedSourcesOfTwoWilsonBlocks4D

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N M L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
  {s : G → ℝ}

local notation "Cfg" n:max => (Link4D n → G)

def firstWith (P : Cfg N → Cfg N) (s : G → ℝ) (a : ℝ) (W : Cfg N → ℝ) (V : Cfg M) :=
  ∫ U, stapledBlockKer G s a (P U) V * W (P U) ∂linkHaar4D G N

def retain (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] (P : Cfg N → Cfg N)
    (s : G → ℝ) (a b : ℝ) (W : Cfg N → ℝ) : Cfg L → ℝ :=
  stepStapledWeight G s b (firstWith (M := M) P s a W)

omit [T2Space G] [SecondCountableTopology G] in
theorem retain_id (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] (s : G → ℝ)
    (a b : ℝ) (W : Cfg N → ℝ) (Z : Cfg L) :
    retain M id s a b W Z = pushTwo M s a b W Z := rfl

theorem firstWith_cont {P : Cfg N → Cfg N} {W : Cfg N → ℝ}
    (hP : Continuous P) (hs : Continuous s) (a : ℝ) (hW : Continuous W) :
    Continuous (firstWith (M := M) P s a W) :=
  continuous_integral_compact (linkHaar4D G N)
    (fun V U ↦ stapledBlockKer G s a (P U) V * W (P U))
    (((continuous_stapledBlockKer G hs a).comp
      ((hP.comp continuous_snd).prodMk continuous_fst)).mul
        ((hW.comp hP).comp continuous_snd))

omit [T2Space G] in
/-- Moving an arbitrary middle observable back to the patched fine field. -/
theorem transpose_with {P : Cfg N → Cfg N} {W : Cfg N → ℝ}
    (hP : Continuous P) (hs : Continuous s) (a : ℝ) (hW : Continuous W)
    {H : Cfg M → ℝ} (hH : Continuous H) :
    (∫ V, firstWith P s a W V * H V ∂linkHaar4D G M) =
      ∫ U, W (P U) * (∫ V, stapledBlockKer G s a (P U) V * H V ∂linkHaar4D G M)
        ∂linkHaar4D G N := by
  have hc : Continuous (fun x : Cfg M × Cfg N ↦
      stapledBlockKer G s a (P x.2) x.1 * W (P x.2) * H x.1) :=
    (((continuous_stapledBlockKer G hs a).comp
      ((hP.comp continuous_snd).prodMk continuous_fst)).mul
        ((hW.comp hP).comp continuous_snd)).mul (hH.comp continuous_fst)
  have hi := hc.integrable_of_hasCompactSupport
    (μ := (linkHaar4D G M).prod (linkHaar4D G N)) (HasCompactSupport.of_compactSpace _)
  unfold firstWith
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by dsimp only; ring)

variable (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]

theorem retain_mass {P : Cfg N → Cfg N} {W : Cfg N → ℝ}
    (hP : Continuous P) (hs : Continuous s) (a b : ℝ) (hW : Continuous W) :
    (∫ Z, retain M P s a b W Z ∂linkHaar4D G L) = ∫ U, W (P U) ∂linkHaar4D G N := by
  unfold retain
  rw [integral_stepStapledWeight G hs b (firstWith_cont hP hs a hW)]
  have h := transpose_with hP hs a hW (continuous_const : Continuous fun _ : Cfg M ↦ (1 : ℝ))
  simpa only [mul_one, integral_stapledBlockKer G hs a] using h

def chain (s : G → ℝ) (a b : ℝ) (Z : Cfg L) (U : Cfg N) :=
  ∫ V, stapledBlockKer G s a U V * stapledBlockKer G s b V Z ∂linkHaar4D G M

omit [T2Space G] in
theorem retain_chain {P : Cfg N → Cfg N} {W : Cfg N → ℝ}
    (hP : Continuous P) (hs : Continuous s) (a b : ℝ)
    (hW : Continuous W) (Z : Cfg L) :
    retain M P s a b W Z =
      ∫ U, W (P U) * chain M L s a b Z (P U) ∂linkHaar4D G N := by
  have h := transpose_with hP hs a hW (continuous_stapledBlockKer_left G (Nf := M) hs b Z)
  simpa only [retain, stepStapledWeight, chain, mul_comm (stapledBlockKer G s b _ Z)] using h

theorem chain_pos (hs : Continuous s) (a b : ℝ) (Z : Cfg L) (U : Cfg N) :
    0 < chain M L s a b Z U := by
  have hk : Continuous (fun V : Cfg M ↦ stapledBlockKer G s a U V) :=
    (continuous_stapledBlockKer G hs a).comp (continuous_const.prodMk continuous_id)
  exact integral_pos_linkHaar G (hk.mul (continuous_stapledBlockKer_left G hs b Z))
    fun V ↦ mul_pos (stapledBlockKer_pos G hs a U V) (stapledBlockKer_pos G hs b V Z)

def base (P : Cfg N → Cfg N) (s : G → ℝ) (β a b : ℝ) (Z : Cfg L) (U : Cfg N) :=
  wilsonAction4D s β (P U) + Real.log (chain M L s a b Z (P U))

theorem base_cont {P : Cfg N → Cfg N}
    (hP : Continuous P) (hs : Continuous s) (β a b : ℝ) (Z : Cfg L) :
    Continuous (base M L P s β a b Z) := by
  have hc : Continuous (chain M L (N := N) s a b Z) :=
    continuous_integral_compact (linkHaar4D G M)
      (fun U V ↦ stapledBlockKer G s a U V * stapledBlockKer G s b V Z)
      ((continuous_stapledBlockKer G hs a).mul
        ((continuous_stapledBlockKer_left G hs b Z).comp continuous_snd))
  exact ((continuous_wilsonAction4D_tilt G hs β).comp hP).add
    ((hc.comp hP).log fun U ↦ (chain_pos M L hs a b Z (P U)).ne')

theorem retain_partition {P : Cfg N → Cfg N} {φ : Cfg N → ℝ}
    (hP : Continuous P) (hs : Continuous s) (β a b : ℝ)
    (hφ : Continuous φ) (t : ℝ) (Z : Cfg L) :
    retain M P s a b (fine s β φ t) Z =
      expZ G (fun U ↦ base M L P s β a b Z U + t * φ (P U)) := by
  rw [retain_chain M L hP hs a b (fine_cont hs β hφ t)]
  unfold expZ
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only [fine, base]
  rw [add_right_comm, Real.exp_add (_ + _), Real.exp_log (chain_pos M L hs a b Z (P U))]

def readout (P : Cfg N → Cfg N) (s : G → ℝ) (β a b : ℝ)
    (φ : Cfg N → ℝ) (t : ℝ) (F : Cfg N → ℝ) (Z : Cfg L) :=
  retain M P s a b (fun U ↦ fine s β φ t U * F U) Z / retain M P s a b (fine s β φ t) Z

theorem readout_eq {P : Cfg N → Cfg N} {φ F : Cfg N → ℝ}
    (hP : Continuous P) (hs : Continuous s) (β a b : ℝ)
    (hφ : Continuous φ) (t : ℝ) (hF : Continuous F) (Z : Cfg L) :
    readout M L P s β a b φ t F Z =
      expMean G (fun U ↦ base M L P s β a b Z U + t * φ (P U)) (F ∘ P) := by
  unfold readout expMean
  rw [retain_partition M L hP hs β a b hφ t,
    retain_chain M L hP hs a b (W := fun U ↦ fine s β φ t U * F U)
      ((fine_cont hs β hφ t).mul hF)]
  apply congrArg (· / _)
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only [fine, base, Function.comp_apply]
  rw [add_right_comm, Real.exp_add (_ + _), Real.exp_log (chain_pos M L hs a b Z (P U))]
  ring

theorem retain_log_derivative {P : Cfg N → Cfg N} {φ : Cfg N → ℝ}
    (hP : Continuous P) (hs : Continuous s) (β a b : ℝ)
    (hφ : Continuous φ) (t : ℝ) (Z : Cfg L) :
    HasDerivAt (fun u ↦ Real.log (retain M P s a b (fine s β φ u) Z))
      (readout M L P s β a b φ t φ Z) t := by
  simp_rw [retain_partition M L hP hs β a b hφ, readout_eq M L hP hs β a b hφ t hφ]
  exact hasDerivAt_log_expZ_tilt G (base_cont M L hP hs β a b Z) (hφ.comp hP) t

theorem readout_derivative {P : Cfg N → Cfg N} {φ F : Cfg N → ℝ}
    (hP : Continuous P) (hs : Continuous s) (β a b : ℝ)
    (hφ : Continuous φ) (t : ℝ) (hF : Continuous F) (Z : Cfg L) :
    HasDerivAt (fun u ↦ readout M L P s β a b φ u F Z)
      (readout M L P s β a b φ t (fun U ↦ F U * φ U) Z -
        readout M L P s β a b φ t F Z * readout M L P s β a b φ t φ Z) t := by
  simp_rw [readout_eq M L hP hs β a b hφ t (F := fun U ↦ F U * φ U) (hF.mul hφ),
    readout_eq M L hP hs β a b hφ _ hF, readout_eq M L hP hs β a b hφ t hφ]
  exact hasDerivAt_expMean_tilt G (base_cont M L hP hs β a b Z) (hφ.comp hP) (hF.comp hP) t

theorem readout_slope {P : Cfg N → Cfg N} {φ : Cfg N → ℝ}
    (hP : Continuous P) (hs : Continuous s) (β a b : ℝ)
    (hφ : Continuous φ) {c ρ : ℝ} (hc : ∀ U, |φ U - c| ≤ ρ) (t : ℝ) (Z : Cfg L) :
    deriv (fun u ↦ readout M L P s β a b φ u φ Z) t ∈ Set.Icc 0 (ρ ^ 2) := by
  have hS : Continuous (fun U ↦ base M L P s β a b Z U + t * φ (P U)) :=
    (base_cont M L hP hs β a b Z).add (continuous_const.mul (hφ.comp hP))
  simp_rw [readout_eq M L hP hs β a b hφ _ hφ]
  have hd := (hasDerivAt_expMean_tilt G (base_cont M L hP hs β a b Z)
    (hφ.comp hP) (hφ.comp hP) t).deriv
  simp only [Function.comp_apply] at hd
  rw [hd]
  exact ⟨expVar_nonneg G hS (hφ.comp hP),
    expVar_le_sq_of_abs_sub_le G hS (hφ.comp hP) (c := c) (fun U ↦ hc (P U))⟩

end
end Aperanton.RetainedWilsonResponsesWithFixedLinks4D
