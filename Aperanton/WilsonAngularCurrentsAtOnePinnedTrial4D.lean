/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
import Aperanton.ExponentialMomentsOfProjectedWilsonElectricMagneticHeads4D
import Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D
import Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
import Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D

/-!
# The ordinary and tilted angular currents at one raw Wilson pivot

Use the full link Haar space, with the held links and the trial overwritten.
The unused Haar coordinates integrate to one. The record can be incomplete.
Both denominators are computed at that same pinning. The two insertions have
their original ordinary centers. Their support is required to miss the fresh
link. All angular derivatives use the same invariant Pauli frame.

This proves the differential identities in CG418 (3), (4), (9) and (10)
with the full Wilson weight. A factor shared by the three integrals is
handled separately. No size or frequency bound on the response is assumed.
-/

namespace Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D

open Filter Topology MeasureTheory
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

set_option autoImplicit false
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (integral_eq_integral_integral_update)
noncomputable section

variable {M : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "L" => Link4D N
local notation "Ω" => (L → G₂)
local notation "Λ" => Site4D N

/-- False selects F112 and true selects F123. -/
def electricMagnetic (b : Bool) (x : Λ) : Ω → ℝ :=
  icnrCurvQuadCovDerivRem su2FundRep 1 (if b then 2 else 1) (if b then 3 else 2) x

def centeredHead (β : ℝ) (b : Bool) (x : Λ) (U : Ω) : ℝ :=
  electricMagnetic b x U - ymExpect4D G₂ χ β N (electricMagnetic b 0)

variable {n : ℕ}

/-- One coefficient per ordered head, with repetitions allowed. -/
def amplitude (R : ℕ) (c : Bool → ℝ) (b ε : Fin n → Bool) (j : Fin n) : ℝ :=
  (if ε j then 1 else -1) * 32 * (R : ℝ) / c (b j)

def site (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b ε : Fin n → Bool)
    (x : Fin n → Λ) (U : Ω) : ℝ :=
  (((R / 2 + 1 : ℕ) : ℝ) ^ 4) *
    ∑ j, amplitude R c b ε j * centeredHead β (b j) (x j) U

def source (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b ε : Fin n → Bool)
    (x : Fin n → Λ) (U : Ω) : ℝ :=
  ∑ j, amplitude R c b ε j * ∑ y ∈ coreBoxAt M R (x j), centeredHead β (b j) y U

omit [NeZero M] in
theorem head_cont (b : Bool) (x : Λ) : Continuous (electricMagnetic b x) := by
  exact Aperanton.WilsonContactHead.raw_cont (if b then 2 else 1) (if b then 3 else 2) x

theorem site_cont (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b ε : Fin n → Bool)
    (x : Fin n → Λ) : Continuous (site β R c b ε x) :=
  continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((head_cont (b j) (x j)).sub continuous_const))

theorem source_cont (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b ε : Fin n → Bool)
    (x : Fin n → Λ) : Continuous (source β R c b ε x) :=
  continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    (continuous_finsetSum _ fun y _ ↦ (head_cont (b j) y).sub continuous_const)

/-- Only exact raw links already disclosed are supplied in the record. -/
def pin (h : L → Option G₂) (e : L) (z : G₂) (U : Ω) : Ω :=
  fun l ↦ if l = e then z else (h l).getD (U l)

omit [NeZero M] in
theorem pin_cont (h : L → Option G₂) (e : L) (z : G₂) : Continuous (pin h e z) := by
  refine continuous_pi fun l ↦ ?_
  by_cases hl : l = e
  · simp only [pin, hl, ↓reduceIte]
    exact continuous_const
  simp only [pin, ite_eq_right hl]
  cases h l with
  | none => exact continuous_apply l
  | some _ => exact continuous_const

omit [NeZero M] in
theorem pin_right (h : L → Option G₂) (e : L) (z g : G₂) (U : Ω) :
    pin h e (z * g) U = linkRightMul e g (pin h e z U) := by
  funext l
  by_cases hl : l = e
  · simp [hl, pin, linkRightMul]
  simp [pin, linkRightMul, hl]

/-- The insertion is independent of the varied link. -/
def Misses (e : L) (f : Ω → ℝ) : Prop := ∀ U g, f (linkRightMul e g U) = f U

def mass (β : ℝ) (h : L → Option G₂) (e : L) (f : Ω → ℝ) (z : G₂) : ℝ :=
  ∫ U : Ω, wilsonBoltzmann4D χ β (pin h e z U) * f (pin h e z U) ∂linkHaar4D G₂ N

omit [NeZero M] in
theorem pin_joint (h : L → Option G₂) (e : L) :
    Continuous (fun w : G₂ × Ω ↦ pin h e w.1 w.2) := by
  refine continuous_pi fun l ↦ ?_
  by_cases hl : l = e
  · simp only [pin, hl, ↓reduceIte]
    exact continuous_fst
  simp only [pin, ite_eq_right hl]
  cases h l with
  | none => exact (continuous_apply l).comp continuous_snd
  | some _ => exact continuous_const

theorem mass_cont (β : ℝ) (h : L → Option G₂) (e : L) {f : Ω → ℝ}
    (hf : Continuous f) : Continuous (mass β h e f) :=
  continuous_integral_compact (linkHaar4D G₂ N) _ (((continuous_wilsonBoltzmann4D G₂
    (continuous_charPlaq G₂ su2FundRep) β).mul hf).comp (pin_joint h e))

def parent (β : ℝ) (h : L → Option G₂) (f : Ω → ℝ) :=
  ∫ U : Ω, wilsonBoltzmann4D χ β (fun l ↦ (h l).getD (U l)) *
    f (fun l ↦ (h l).getD (U l)) ∂linkHaar4D G₂ N

/-- Each predictive normalizer includes every held factor. The same
identity also fixes the parent mean for the ordinary site insertion. -/
theorem parent_mass (β : ℝ) (h : L → Option G₂) (e : L) (he : h e = none)
    {f : Ω → ℝ} (hf : Continuous f) :
    parent β h f = ∫ z, mass β h e f z ∂probHaar G₂ := by
  let F := fun U : Ω ↦ wilsonBoltzmann4D χ β U * f U
  let P := fun U : Ω ↦ fun l ↦ (h l).getD (U l)
  have hc : Continuous F :=
    (continuous_wilsonBoltzmann4D G₂ (continuous_charPlaq G₂ su2FundRep) β).mul hf
  have cp : Continuous P := by
    refine continuous_pi fun l ↦ ?_
    unfold P
    cases h l with
    | none => exact continuous_apply l
    | some _ => exact continuous_const
  have eq (U : Ω) (z : G₂) : P (Function.update U e z) = pin h e z U := by
    funext l
    by_cases hl : l = e
    · simp [P, pin, hl, he]
    simp [P, pin, hl]
  have ht := integral_eq_integral_integral_update
    (probHaar G₂) e (hc.comp cp).measurable (integrable_continuous_linkHaar4D G₂ (hc.comp cp))
  simp only [Function.comp_apply, eq] at ht
  unfold mass
  rw [integral_integral_swap]
  · exact ht
  exact (hc.comp (pin_joint h e)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The derivative of that same integral, in the left-invariant frame. -/
def flux (β : ℝ) (h : L → Option G₂) (e : L) (f : Ω → ℝ) (z : G₂) (i : Fin 3) : ℝ :=
  mass β h e (fun U ↦ su2WilsonScore β e i U * f U) z

theorem mass_pos (β : ℝ) (h : L → Option G₂) (e : L) {f : Ω → ℝ}
    (hf : Continuous f) (hp : ∀ U, 0 < f U) (z : G₂) : 0 < mass β h e f z := by
  let w := fun U : Ω ↦ wilsonBoltzmann4D χ β (pin h e z U) * f (pin h e z U)
  have hw : Continuous w := ((continuous_wilsonBoltzmann4D G₂
    (continuous_charPlaq G₂ su2FundRep) β).mul hf).comp (pin_cont h e z)
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw.continuousOn
  have hmin : 0 < w u := mul_pos (wilsonBoltzmann4D_pos χ β _) (hp _)
  have hle : (∫ _ : Ω, w u ∂linkHaar4D G₂ N) ≤ ∫ U, w U ∂linkHaar4D G₂ N :=
    integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G₂ hw)
      (fun U ↦ hu (Set.mem_univ U))
  simp only [integral_const, probReal_univ, one_smul] at hle
  exact hmin.trans_le hle

theorem continuous_pair {A B D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] {g : A → B → ℝ} {a : D → A} {b : D → B}
    (hg : Continuous (Function.uncurry g)) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun y ↦ g (a y) (b y)) :=
  hg.comp (ha.prodMk hb)

theorem compact_derivative {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (F dF : ℝ → Y → ℝ) (hc : Continuous (Function.uncurry F))
    (hd : Continuous (Function.uncurry dF))
    (hdiff : ∀ U s, HasDerivAt (fun t ↦ F t U) (dF s U) s) :
    HasDerivAt (fun t ↦ ∫ U, F t U ∂μ) (∫ U, dF 0 U ∂μ) 0 := by
  have hct (t : ℝ) : Continuous (F t) :=
    continuous_pair hc (continuous_const (y := t)) continuous_id
  have hdt : Continuous (dF 0) :=
    continuous_pair hd (continuous_const (y := (0 : ℝ))) continuous_id
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod isCompact_univ
    ).exists_bound_of_continuousOn hd.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := (0 : ℝ)) (F := F) (F' := dF) (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t ↦ (hct t).aestronglyMeasurable)
    ((hct 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hdt.aestronglyMeasurable
    (Eventually.of_forall fun U s hs ↦
      hB (s, U) ⟨Metric.ball_subset_closedBall hs, Set.mem_univ U⟩)
    (integrable_const _) (Eventually.of_forall fun U s _ ↦ hdiff U s)).2

set_option maxHeartbeats 600000 in
-- Simultaneous differentiation and repinning in the full link product.
theorem mass_deriv (β : ℝ) (h : L → Option G₂) (e : L) {f : Ω → ℝ}
    (hf : Continuous f) (hoff : Misses e f) (z : G₂) (i : Fin 3) :
    HasDerivAt (fun t ↦ mass β h e f (z * su2PauliRot i t)) (flux β h e f z i) 0 := by
  let V := pin h e z
  let W := fun t U ↦ wilsonBoltzmann4D χ β (linkRightMul e (su2PauliRot i t) (V U))
  let F := fun t U ↦ W t U * f (V U)
  let dF := fun t U ↦ W t U * su2WilsonActionLieDerivAt β e i t (V U) * f (V U)
  have hV : Continuous V := pin_cont h e z
  have hr : Continuous (fun p : ℝ × Ω ↦ linkRightMul e (su2PauliRot i p.1) (V p.2)) :=
    (continuous_linkRightMul_joint G₂ e).comp
      (((continuous_su2PauliRot i).comp continuous_fst).prodMk (hV.comp continuous_snd))
  have hw : Continuous (Function.uncurry W) :=
    (continuous_wilsonBoltzmann4D G₂ (continuous_charPlaq G₂ su2FundRep) β).comp hr
  have hc : Continuous (Function.uncurry F) := hw.mul (hf.comp (hV.comp continuous_snd))
  have hd : Continuous (Function.uncurry dF) :=
    (hw.mul (continuous_pair (continuous_su2WilsonActionLieDerivAt β e i)
      continuous_fst (hV.comp continuous_snd))).mul (hf.comp (hV.comp continuous_snd))
  have hdiff (U : Ω) (s : ℝ) : HasDerivAt (fun t ↦ F t U) (dF s U) s :=
    (hasDerivAt_wilsonBoltzmann4D_pauliRot β e i s (V U)).mul_const (f (V U))
  have hdint := compact_derivative (linkHaar4D G₂ N) F dF hc hd hdiff
  have heq (t : ℝ) : mass β h e f (z * su2PauliRot i t) =
      ∫ U, F t U ∂linkHaar4D G₂ N := by
    simp only [mass, pin_right, show ∀ U g, f (linkRightMul e g U) = f U from hoff, F, W, V]
  rw [show (fun t ↦ mass β h e f (z * su2PauliRot i t)) =
      (fun t ↦ ∫ U, F t U ∂linkHaar4D G₂ N) from funext heq]
  refine hdint.congr_deriv ?_
  unfold flux mass
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  simp only [dF, W, su2PauliRot_zero, linkRightMul_one, V, su2WilsonScore, mul_assoc]

theorem head_local (β : ℝ) (b : Bool) (x : Λ) {U V : Ω}
    (same : ∀ (y : Λ) (j : Fin 4), torusInfDist M x y ≤ 2 → U (y, j) = V (y, j)) :
    centeredHead β b x U = centeredHead β b x V := by
  have step (y : Λ) (j : Fin 4) : torusInfDist M x (shiftSite4D y j) ≤
      torusInfDist M x y + 1 :=
    (torusInfDist_triangle x y _).trans
      (Nat.add_le_add_left (torusInfDist_shiftSite4D_le_one y j) _)
  have hp (y : Λ) (hy : torusInfDist M x y ≤ 1) (j k : Fin 4) :
      orientedPlaqHolonomy4D U y j k = orientedPlaqHolonomy4D V y j k := by
    unfold orientedPlaqHolonomy4D
    rw [same y j (by omega), same _ k ((step y j).trans (by omega)),
      same _ j ((step y k).trans (by omega)), same y k (by omega)]
  have hx := torusInfDist_self M x
  simp only [centeredHead, electricMagnetic, icnrCurvQuadCovDerivRem, icnrCurvQuadParTrans,
    latticeCurvQuadRaw, icnrParTransSpatialPlaq, hp x (by omega), same x 0 (by omega),
    hp _ (torusInfDist_shiftSite4D_le_one x 0)]

theorem head_misses (β : ℝ) (b : Bool) (x : Λ) (e : L)
    (he : 2 < torusInfDist M x e.1) : Misses e (centeredHead β b x) := by
  intro U g
  refine head_local β b x fun y j hy ↦ ?_
  have hne : (y, j) ≠ e := by
    intro h
    rw [← h] at he
    exact (not_lt_of_ge hy) he
  exact Function.update_of_ne hne _ _

theorem both_miss (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b ε : Fin n → Bool)
    (x : Fin n → Λ) (e : L) (he : ∀ j, R / 2 + 2 < torusInfDist M (x j) e.1) :
    Misses e (site β R c b ε x) ∧ Misses e (source β R c b ε x) := by
  constructor
  · intro U g
    unfold site
    apply congrArg (fun t : ℝ ↦ (((R / 2 + 1 : ℕ) : ℝ) ^ 4) * t)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [head_misses β (b j) (x j) e (by have := he j; omega) U g]
  intro U g
  unfold source
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  apply congrArg (fun t : ℝ ↦ amplitude R c b ε j * t)
  refine Finset.sum_congr rfl fun y hy ↦ head_misses β (b j) y e ?_ U g
  have hdist := torusInfDist_le_of_mem_coreBoxAt hy
  have htri := torusInfDist_triangle (x j) y e.1
  have hfar := he j
  omega

/-- Likelihood and signed site numerators with common denominator a²b. -/
def likeCurrent (a b da db : ℝ) := a * (a * db - b * da)

def signedCurrent (a b x da db dx : ℝ) :=
  b * (a * dx - x * da) - likeCurrent a b da db

/-- A completely held face has the same log derivative in all three integrals.
Its trial value still belongs in each predictive normalizer. -/
theorem common_factor (a b x da db dx w dw : ℝ) :
    likeCurrent (w*a) (w*b) (dw*a+w*da) (dw*b+w*db) = w^3 * likeCurrent a b da db ∧
    signedCurrent (w*a) (w*b) (w*x) (dw*a+w*da) (dw*b+w*db) (dw*x+w*dx) =
      w^3 * signedCurrent a b x da db dx ∧
    (w*a)^2 * (w*b) = w^3 * (a^2*b) := by
  unfold signedCurrent likeCurrent
  constructor
  · ring
  constructor <;> ring

/-- Parent mass ratio and parent site are fixed during this angular derivative. -/
theorem normalized_derivatives {a b x : ℝ → ℝ} {da db dx : ℝ}
    (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0) (hx : HasDerivAt x dx 0)
    (pa : 0 < a 0) (pb : 0 < b 0) {Z : ℝ} (hZ : 0 < Z) (m : ℝ) :
    HasDerivAt (fun t ↦ Real.log (b t / a t / Z))
      (likeCurrent (a 0) (b 0) da db / (a 0 ^ 2 * b 0)) 0 ∧
    HasDerivAt (fun t ↦ x t / a t - m - Real.log (b t / a t / Z))
      (signedCurrent (a 0) (b 0) (x 0) da db dx / (a 0 ^ 2 * b 0)) 0 := by
  have hd := (((hb.div ha pa.ne').div_const Z).log
    (show b 0 / a 0 / Z ≠ 0 from (div_pos (div_pos pb pa) hZ).ne'))
  constructor
  · refine hd.congr_deriv ?_
    unfold likeCurrent
    simp only [Pi.div_apply]
    field_simp
  refine (((hx.div ha pa.ne').sub_const m).sub hd).congr_deriv ?_
  unfold signedCurrent likeCurrent
  simp only [Pi.div_apply]
  field_simp

/-- Both actual responses at every trial, with no tilt of the site. -/
theorem wilson_currents (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b ε : Fin n → Bool)
    (x : Fin n → Λ) (h : L → Option G₂) (e : L)
    (he : ∀ j, R / 2 + 2 < torusInfDist M (x j) e.1)
    (z : G₂) (i : Fin 3) {Z : ℝ} (hZ : 0 < Z) (m : ℝ) :
    let X := site β R c b ε x
    let T := fun U ↦ Real.exp (source β R c b ε x U)
    let a := mass β h e (fun _ ↦ 1)
    let q := mass β h e T
    let p := mass β h e X
    let da := flux β h e (fun _ ↦ 1) z i
    let dq := flux β h e T z i
    let dp := flux β h e X z i
    let u := fun t ↦ z * su2PauliRot i t
    0 < a z ∧ 0 < q z ∧
      HasDerivAt (fun t ↦ Real.log (q (u t) / a (u t) / Z))
        (likeCurrent (a z) (q z) da dq / (a z ^ 2 * q z)) 0 ∧
      HasDerivAt (fun t ↦ p (u t) / a (u t) - m - Real.log (q (u t) / a (u t) / Z))
        (signedCurrent (a z) (q z) (p z) da dq dp / (a z ^ 2 * q z)) 0 := by
  intro X T a q p da dq dp u
  obtain ⟨hX, hS⟩ := both_miss β R c b ε x e he
  have hT : Misses e T := fun U g ↦ congrArg Real.exp (hS U g)
  have ct : Continuous T := Real.continuous_exp.comp (source_cont β R c b ε x)
  have pa : 0 < a z := mass_pos β h e continuous_const (fun _ ↦ one_pos) z
  have pq : 0 < q z := mass_pos β h e ct (fun _ ↦ Real.exp_pos _) z
  have ha : HasDerivAt (fun t ↦ a (u t)) da 0 :=
    mass_deriv β h e continuous_const (fun _ _ ↦ rfl) z i
  have hq : HasDerivAt (fun t ↦ q (u t)) dq 0 := mass_deriv β h e ct hT z i
  have hp : HasDerivAt (fun t ↦ p (u t)) dp 0 :=
    mass_deriv β h e (site_cont β R c b ε x) hX z i
  have hz : u 0 = z := by simp [u, su2PauliRot_zero]
  refine ⟨pa, pq, ?_⟩
  have hd := normalized_derivatives ha hq hp (by rw [hz]; exact pa) (by rw [hz]; exact pq) hZ m
  rw [hz] at hd
  exact hd

end

end Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
