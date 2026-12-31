/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheJointSeparatingLayerAtAWilsonPivot4D
import Aperanton.OptimizedPairCorrectionAtTheWilsonWall4D

/-!
# The two Wilson responses with the optimal wall correction

Use the exterior prediction of the actual three force coordinates on
one joint belt. The whole site mass is centered at this trial, and
the tilt has its own normalizer. The second density is the signed
difference before squaring. There is no inverse wall overlap.
-/

namespace Aperanton.SignedForceOnTheCorrectedWilsonWall4D

open MeasureTheory
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D
open Aperanton.OptimizedPairCorrectionAtTheWilsonWall4D

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

section Wall
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable {μ : Measure Y} [IsProbabilityMeasure μ]
variable {p q s : Y → ℝ} {F : Fin 3 → Y → ℝ}

/-- Lower bound on the simultaneous price, independent of the size of
the tilt. The signed cancellation in the second density is allowed. -/
theorem joint_lower (hp : Continuous p) (hq : Continuous q) (hs : Continuous s)
    (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y)
    (np : (∫ y, p y ∂μ) = 1) (nq : (∫ y, q y ∂μ) = 1) (ns : (∫ y, s y ∂μ) = 0)
    {ω : ℝ} (hw : 0 ≤ ω) (hu : ω ≤ 1) :
    ω^2 * signal μ p q s ≤ 6 * (ω * cost μ p q (fun y ↦ p y - q y) +
      ω^2 * cost μ p q (fun y ↦ p y + s y - q y)) := by
  let l := fun y ↦ p y - q y
  let a := fun y ↦ p y + s y - q y
  have cl : Continuous l := hp.sub hq
  have ca : Continuous a := (hp.add hs).sub hq
  have zl : (∫ y, l y ∂μ) = 0 := by
    unfold l
    erw [integral_sub (intC hp) (intC hq), np, nq, sub_self]
  have za : (∫ y, a y ∂μ) = 0 := by
    unfold a
    erw [integral_sub (intC (hp.add hs)) (intC hq), integral_add (intC hp) (intC hs),
      np, nq, ns, add_zero, sub_self]
  have cv : Continuous (fun y ↦ p y + q y) := hp.add hq
  have hv := fun y ↦ add_pos (pa y) (pb y)
  have nv := fun y ↦ (hv y).ne'
  have hl := (cl.pow 2).div cv nv
  have ha := (ca.pow 2).div cv nv
  have hi : (∫ y, s y ^ 2 / (p y + q y) ∂μ) ≤
      ∫ y, 2 * (l y ^ 2 / (p y + q y) + a y ^ 2 / (p y + q y)) ∂μ := by
    refine integral_mono (intC ((hs.pow 2).div cv nv))
      (intC (continuous_const.mul (hl.add ha))) ?_
    intro y
    change s y ^ 2 / (p y + q y) ≤ 2 * (l y ^ 2 / (p y + q y) + a y ^ 2 / (p y + q y))
    rw [← add_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hv y).le
    unfold l a
    linarith only [sq_nonneg (2*(p y - q y) + s y)]
  erw [integral_const_mul, integral_add (intC hl) (intC ha)] at hi
  have he : signal μ p q s ≤ 6 * (cost μ p q l + cost μ p q a) := by
    have h₁ := (sandwich μ hp hq cl pa pb np nq zl).1
    have h₂ := (sandwich μ hp hq ca pa pb np nq za).1
    unfold signal at h₁ h₂ ⊢
    simp only [Pi.div_apply, Pi.pow_apply] at hi
    linarith only [hi, h₁, h₂]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg ω)).trans ?_
  have hk := mul_le_mul_of_nonneg_right (show ω^2 ≤ ω by nlinarith)
    (cost_nonneg μ pa pb l)
  change _ ≤ 6 * (ω * cost μ p q l + ω^2 * cost μ p q a)
  linarith only [hk]

theorem compare {a b x : ℝ} {da db dx : Fin 3 → ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hp : Continuous p) (hq : Continuous q) (hs : Continuous s) (hf : ∀ i, Continuous (F i))
    (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y)
    (np : (∫ y, p y ∂μ) = 1) (nq : (∫ y, q y ∂μ) = 1) (ns : (∫ y, s y ∂μ) = 0)
    (h₀ : ∀ i, response μ p (F i) = da i / a) (h₁ : ∀ i, response μ q (F i) = db i / b)
    (hX : ∀ i, response μ s (F i) = dx i / a - x / a * (da i / a)) :
    let V := ∑ i, variance μ p q (F i)
    let L := cost μ p q (fun y ↦ p y - q y)
    let C := cost μ p q (fun y ↦ p y + s y - q y)
    (∑ i, (likeCurrent a b (da i) (db i) / (a^2*b))^2) ≤ L * V ∧
    (∑ i, (signedCurrent a b x (da i) (db i) (dx i) / (a^2*b))^2) ≤ C * V ∧
    ∀ ω : ℝ, 0 ≤ ω → ω ≤ 1 → ω^2 * signal μ p q s ≤ 6 * (ω * L + ω^2 * C) := by
  intro V L C
  have he (i) := project ha hb hp hq hs (hf i) (h₀ i) (h₁ i) (hX i)
  refine ⟨?_, ?_, fun _ hw hu ↦ joint_lower hp hq hs pa pb np nq ns hw hu⟩
  · unfold V
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hz : (∫ y, p y - q y ∂μ) = 0 := by
      erw [integral_sub (intC hp) (intC hq), np, nq, sub_self]
    have hd := force_bound μ (r := fun y ↦ p y - q y) hp hq (hp.sub hq) (hf i) pa pb hz np
    erw [(he i).1, neg_sq] at hd
    exact hd
  unfold V
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hz : (∫ y, p y + s y - q y ∂μ) = 0 := by
    erw [integral_sub (intC (hp.add hs)) (intC hq), integral_add (intC hp) (intC hs),
      np, nq, ns, add_zero, sub_self]
  rw [← (he i).2]
  exact force_bound μ hp hq ((hp.add hs).sub hq) (hf i) pa pb hz np

end Wall

open Aperanton.TheJointSeparatingLayerAtAWilsonPivot4D
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.Peristrophe Aperanton.ContinuumO4Restoration4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
open Aperanton.PeriodicCirclePinByPinTwistBridge4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D

variable {M : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "L" => Link4D N
local notation "Ω" => (L → G₂)
local notation "Λ" => Site4D N

local notation "π₀" => linkHaar4D G₂ N

variable {n : ℕ}

set_option maxHeartbeats 1500000 in
-- Normalize three separate integrals and their fluxes on the complete link space.
/-- Both physical angular bounds and the simultaneous site lower bound
for the scalar costs, before any assumption on their size. -/
theorem corrected_wilson_currents (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    (h : L → Option G₂) (e : L) (z : G₂)
    (R : ℕ) (hr : R / 2 + 2 ≤ r) (he : ¬near x (r+2) e.1)
    (c : Bool → ℝ) (b ε : Fin n → Bool) :
    let X := site β R c b ε x
    let T := fun U ↦ Real.exp (source β R c b ε x U)
    let a := mass β h e (fun _ ↦ 1) z
    let t := mass β h e T z
    let g := mass β h e X z
    let da := flux β h e (fun _ ↦ 1) z
    let dt := flux β h e T z
    let dg := flux β h e X z
    let p := fun y ↦ belt x r β h e z (fun _ ↦ 1) y / a
    let q := fun y ↦ belt x r β h e z T y / t
    let s := fun y ↦ belt x r β h e z X y / a - (g/a) * p y
    let V := ∑ i, variance π₀ p q (force x r β h e z i)
    let J₀ := cost π₀ p q (fun y ↦ p y - q y)
    let J₁ := cost π₀ p q (fun y ↦ p y + s y - q y)
    (∑ i, (likeCurrent a t (da i) (dt i) / (a^2*t))^2) ≤ J₀ * V ∧
    (∑ i, (signedCurrent a t g (da i) (dt i) (dg i) / (a^2*t))^2) ≤ J₁ * V ∧
    ∀ ω : ℝ, 0 ≤ ω → ω ≤ 1 → ω^2 * signal π₀ p q s ≤ 6 * (ω * J₀ + ω^2 * J₁) := by
  intro X T a t g da dt dg p q s V J₀ J₁
  obtain ⟨hX,hT⟩ := core_internal x r β R hr c b ε
  have h₀ : Continuous (fun _ : Ω ↦ (1 : ℝ)) := continuous_const
  have ct : Continuous T := Real.continuous_exp.comp (source_cont β R c b ε x)
  have cx : Continuous X := site_cont β R c b ε x
  have pt : ∀ U, 0 < T U := fun _ ↦ Real.exp_pos _
  have ha : 0 < a := mass_pos β h e h₀ (fun _ ↦ one_pos) z
  have ht : 0 < t := mass_pos β h e ct pt z
  have cp : Continuous p := (belt_cont x r β h e z h₀).div_const a
  have cq : Continuous q := (belt_cont x r β h e z ct).div_const t
  have cs : Continuous s :=
    ((belt_cont x r β h e z cx).div_const a).sub (continuous_const.mul cp)
  have np : (∫ y, p y ∂π₀) = 1 := by
    unfold p
    rw [integral_div, belt_mass x r β h e z h₀, div_self ha.ne']
  have nq : (∫ y, q y ∂π₀) = 1 := by
    unfold q
    rw [integral_div, belt_mass x r β h e z ct, div_self ht.ne']
  have ns : (∫ y, s y ∂π₀) = 0 := by
    unfold s
    erw [integral_sub (intC ((belt_cont x r β h e z cx).div_const a))
      (intC (continuous_const.mul cp)), integral_div, integral_const_mul,
      np, mul_one, belt_mass x r β h e z cx, sub_self]
  have hp (i) : response π₀ p (force x r β h e z i) = da i / a := by
    have hu := layer_integral x r β h e z he h₀ (fun _ _ _ ↦ rfl) i
    unfold response at hu ⊢
    unfold p
    simp_rw [div_mul_eq_mul_div, integral_div, hu]
    rfl
  refine Aperanton.SignedForceOnTheCorrectedWilsonWall4D.compare ha ht cp cq cs
    (force_cont x r β h e z)
    (fun y ↦ div_pos (belt_pos x r β h e z h₀ (fun _ ↦ one_pos) y) ha)
    (fun y ↦ div_pos (belt_pos x r β h e z ct pt y) ht) np nq ns hp ?_ ?_
  · intro i
    have hu := layer_integral x r β h e z he ct hT i
    unfold response at hu ⊢
    unfold q
    simp_rw [div_mul_eq_mul_div, integral_div, hu]
    rfl
  intro i
  have hv := layer_integral x r β h e z he cx hX i
  have hu := hp i
  unfold response at hv hu ⊢
  unfold s
  have cf := force_cont x r β h e z i
  simp only [sub_mul]
  erw [integral_sub (intC (((belt_cont x r β h e z cx).div_const a).mul cf))
    (intC ((continuous_const.mul cp).mul cf))]
  change (∫ y, belt x r β h e z X y / a * force x r β h e z i y ∂π₀) -
    (∫ y, g/a * p y * force x r β h e z i y ∂π₀) = _
  simp_rw [mul_assoc (g/a), integral_const_mul, hu]
  rw [show (fun y ↦ belt x r β h e z X y / a * force x r β h e z i y) =
      fun y ↦ belt x r β h e z X y * force x r β h e z i y / a from
      funext fun _ ↦ div_mul_eq_mul_div _ _ _, integral_div, hv]

end
end Aperanton.SignedForceOnTheCorrectedWilsonWall4D
