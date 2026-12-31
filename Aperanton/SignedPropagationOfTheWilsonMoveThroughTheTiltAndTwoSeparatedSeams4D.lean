/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedConditionalTraceDerivativesOfTheSU2WilsonMove4D
import Aperanton.MeanSquareSweepCovarianceAndComparisonAlongAFamilyOfWeights4D
import Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
import Aperanton.WeightedMoveCurvatureOnEverySideAtTheEndOfTheWilsonHierarchy4D
import Aperanton.CutSlabHeatBathCrossover4D

/-!
# Signed propagation of the Wilson move

At a link, pair the innovations of the propagated first observable and the
original second observable under the same conditional law. Iterate to the
end of the sweep and continue with the transported observable. A finite
box minorisation proves absolute convergence and removes the terminal
covariance. Its rate depends on the box.

The direct expansion works at every tilt. At each update the moving energy
in the second slot reduces to the incident faces with their signed charges.
A second expansion starts with the two differences of log partitions.
Opening a middle slab cancels the cut mean exactly. Two applications of
the mean value theorem to the signed differences give common parameters
for all four boxes. Only hits on the middle time slices can contribute,
and every unpropagated contact vanishes.
-/

set_option autoImplicit false
noncomputable section

namespace Aperanton.WilsonPropagation
open MeasureTheory Finset
open Aperanton.Measure
open Aperanton.CutSlabHeatBathCrossover4D (gibbsCov obs_sub obs_const obs_mul)

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]
  (W : (S → G) → ℝ)

local notation "Y" => (S → G) → ℝ
local notation "P" => (Measure.condExp μ W)
local notation "C" => (gibbsCov μ W)

/-- The conditional cross term at one link. -/
def hit (e : S) (f g : Y) : ℝ :=
  Measure.gibbs μ W fun ω ↦ (f ω - P e f ω) * (g ω - P e g ω)

/-- The first test passes in order through the conditional projections. -/
def through : List S → Y → Y → ℝ
  | [], _, _ => 0
  | e :: L, f, g => hit μ W e f g + through L (P e f) g

def term (f g : Y) (n : ℕ) : ℝ :=
  through μ W univ.toList (Measure.sweep μ W (fullSweeps S n) f) g

variable {W} {m M : ℝ} (hw : Measure.Weight W m M) {f g : (S → G) → ℝ} {K J : ℝ}
  (hf : Measure.Obs f K) (hg : Measure.Obs g J)

include hw hf hg in
theorem hit_eq (e : S) : hit μ W e f g = C f g - C (P e f) g := by
  let a := Measure.gibbs μ W f
  let b := Measure.gibbs μ W g
  have hp := Measure.condExp_obs (μ := μ) hw e hf
  have hq := Measure.condExp_obs (μ := μ) hw e hg
  have hz := gibbs_dev_mul_indep_eq_zero (μ := μ) hw e hf
    (obs_sub hq (obs_const b)) (fun ω z ↦ by rw [Measure.condExp_update W e g])
  have h₁ := obs_mul (obs_sub hf (obs_const a)) (obs_sub hg (obs_const b))
  have h₂ := obs_mul (obs_sub hp (obs_const a)) (obs_sub hg (obs_const b))
  have h₃ := obs_mul (obs_sub hf hp) (obs_sub hq (obs_const b))
  have he := Measure.gibbs_sub (μ := μ) hw (obs_sub h₁ h₂) h₃
  rw [Measure.gibbs_sub hw h₁ h₂, hz, sub_zero] at he
  unfold hit gibbsCov
  rw [Measure.gibbs_condExp hw e hf, ← he]
  congr 1
  funext ω
  ring

include hw hf hg in
theorem through_eq (L : List S) : through μ W L f g = C f g - C (Measure.sweep μ W L f) g := by
  induction L generalizing f with
  | nil => simp [through, Measure.sweep]
  | cons e L ih =>
    rw [through, hit_eq μ hw hf hg, ih (Measure.condExp_obs hw e hf), Measure.sweep]
    ring

omit [DecidableEq S] in
private lemma round_eq (n : ℕ) :
    fullSweeps S (n + 1) = fullSweeps S n ++ univ.toList := by
  induction n with
  | zero => simp [fullSweeps]
  | succ n ih =>
    change univ.toList ++ fullSweeps S (n + 1) = (univ.toList ++ fullSweeps S n) ++ univ.toList
    rw [ih, List.append_assoc]

include hw hf hg in
theorem term_eq (n : ℕ) :
    term μ W f g n =
      C (Measure.sweep μ W (fullSweeps S n) f) g -
        C (Measure.sweep μ W (fullSweeps S (n + 1)) f) g := by
  rw [term, through_eq μ hw (Measure.sweep_obs hw _ hf) hg, round_eq, sweep_append_lists]

include hw hf hg in
theorem remainder_le (n : ℕ) :
    |C (Measure.sweep μ W (fullSweeps S n) f) g| ≤
      (1 - (m / M) ^ (univ : Finset S).toList.length) ^ n * (2 * K) * (2 * J) := by
  unfold gibbsCov
  rw [Measure.gibbs_sweep hw _ hf]
  apply Measure.abs_gibbs_le hw
    (obs_mul (obs_sub (Measure.sweep_obs hw _ hf) (obs_const _)) (obs_sub hg (obs_const _)))
  intro ω
  rw [abs_mul]
  refine mul_le_mul (abs_sweep_fullSweeps_sub_gibbs_le (μ := μ) hw hf n ω) ?_ (abs_nonneg _)
    ((abs_nonneg _).trans (abs_sweep_fullSweeps_sub_gibbs_le (μ := μ) hw hf n ω))
  exact (abs_sub _ _).trans ((add_le_add (hg.bd ω)
    (Measure.abs_gibbs_le (μ := μ) hw hg J hg.bd)).trans
    (by linarith))

include hw hf hg in
theorem propagation : HasSum (term μ W f g) (C f g) := by
  let q := 1 - (m / M) ^ (univ : Finset S).toList.length
  let R (n : ℕ) := C (Measure.sweep μ W (fullSweeps S n) f) g
  let ω : S → G := fun _ ↦ Classical.arbitrary G
  have hM : 0 < M := (hw.pos ω).trans_le (hw.hi ω)
  have h₀ : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ (div_nonneg hw.mpos.le hM.le)
    ((div_le_one hM).mpr ((hw.lo ω).trans (hw.hi ω))))
  have h₁ : q < 1 := sub_lt_self _ (pow_pos (div_pos hw.mpos hM) _)
  have hr : Summable R := by
    refine Summable.of_norm_bounded
      (((summable_geometric_of_lt_one h₀ h₁).mul_right (2 * K)).mul_right (2 * J)) ?_
    intro n
    rw [Real.norm_eq_abs]
    exact remainder_le μ hw hf hg n
  have hu := hr.hasSum.sub ((hasSum_nat_add_iff' 1).mpr hr.hasSum)
  rw [sum_range_one, sub_sub_cancel] at hu
  have hterm : term μ W f g = fun n ↦ R n - R (n+1) := funext (term_eq μ hw hf hg)
  rw [hterm]
  exact hu

end Aperanton.WilsonPropagation

namespace Aperanton.WilsonPropagation
open MeasureTheory

open Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs (IsCompactConnectedSimpleLieGroup)
open Aperanton.SimpleLieMatrixReduction4D (carrierRange carrierOnto carrierRangeRep matrixPlaq
  continuous_matrixPlaq)
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
  (tiltMom tiltVar hasDerivAt_tiltMom tiltMom_zero_pos)
open Aperanton.WeightedMoveCurvature4D (weightedMove weightedMove_eq)
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelSet levelFun continuous_levelFun)
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
  (gibbsVar_eq_gibbs_sq_sub_sq)

open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveCurv moveEnergy continuous_moveEnergy)
section Tilt

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {B : Fin 4 → ℕ} [∀ i, NeZero (B i)]

def tilted (s : G → ℝ) (β : ℝ) (X : (Link4D B → G) → ℝ) (t : ℝ)
    (V : Link4D B → G) : ℝ := Real.exp (t * X V) * wilsonBoltzmann4D s β V

/-- Each term pairs a transported response with the same original observable. -/
def transport (s : G → ℝ) (β : ℝ) (X : (Link4D B → G) → ℝ) (t : ℝ) : ℕ → ℝ :=
  term (probHaar G) (tilted s β X t) X X

omit [T2Space G] in
theorem tilt_expansion {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {X : (Link4D B → G) → ℝ} (hX : Continuous X) (t : ℝ) :
    HasSum (transport s β X t) (tiltVar G (wilsonBoltzmann4D s β) X t) := by
  have hc : Continuous (tilted s β X t) :=
    ((continuous_const (y := t)).mul hX).rexp.mul (continuous_wilsonBoltzmann4D G hs β)
  obtain ⟨v, _, hv⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  obtain ⟨w, _, hw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hX.abs.continuousOn
  have hW : Measure.Weight (tilted s β X t) (tilted s β X t v) (tilted s β X t w) :=
    ⟨hc.measurable, mul_pos (Real.exp_pos _) (wilsonBoltzmann4D_pos _ _ _),
      fun z ↦ hv (Set.mem_univ z), fun z ↦ hw (Set.mem_univ z)⟩
  have ho : Measure.Obs X |X x| := ⟨hX.measurable, fun z ↦ hx (Set.mem_univ z)⟩
  have he := propagation (probHaar G) hW ho ho
  have hV := gibbsVar_eq_gibbs_sq_sub_sq (probHaar G) hW ho
  rw [Aperanton.CutSlabHeatBathCrossover4D.gibbsVar] at hV
  unfold Aperanton.CutSlabHeatBathCrossover4D.gibbsCov at he
  simp_rw [← pow_two] at he
  rw [hV] at he
  have hm (j : ℕ) :
      Measure.gibbs (probHaar G) (tilted s β X t) (fun z ↦ X z ^ j) =
        tiltMom G (wilsonBoltzmann4D s β) X j t /
          tiltMom G (wilsonBoltzmann4D s β) X 0 t := by
    unfold Measure.gibbs tiltMom tilted
    simp only [pow_zero, one_mul, mul_comm, mul_left_comm, Measure.conf, linkHaar4D]
  have hm1 := hm 1
  simp only [pow_one] at hm1
  rw [hm 2, hm1] at he
  exact he

/-- The subtraction is inside each round of propagation. -/
def signedRound (s : G → ℝ) (β : ℝ) (N : ℕ) [NeZero N] (t : ℝ) (n : ℕ) : ℝ :=
  2 * transport s β (moveEnergy (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s β) t n -
    transport s β (moveEnergy (boxFull4D N) (Nf := boxFull4D (2 * N)) s β) t n

theorem moveCurv_expansion {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : ℕ) [NeZero N] (t : ℝ) :
    HasSum (signedRound s β N t) (moveCurv G s β N t) :=
  ((tilt_expansion hs β (continuous_moveEnergy (Nc := boxHalf4D N)
    (Nf := boxHalf4D (2 * N)) hs β) t).mul_left (2 : ℝ)).sub
      (tilt_expansion hs β (continuous_moveEnergy (Nc := boxFull4D N)
        (Nf := boxFull4D (2 * N)) hs β) t)

theorem weightedMove_expansion {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (k N : ℕ) [NeZero N] :
    weightedMove s β k N =
      ∫ t in (0 : ℝ)..1, (1 - t) *
        ∑' n, signedRound (levelFun s β k) (levelSet β k) N t n := by
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [(moveCurv_expansion (continuous_levelFun hs β k) (levelSet β k) N t).tsum_eq]

end Tilt

end Aperanton.WilsonPropagation

namespace Aperanton.WilsonPropagation

open MeasureTheory Finset

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys Aperanton.Peristrophe
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.CutSlabHeatBathCrossover4D
open private hasDerivAt_log_exp_tilt hasDerivAt_gibbs_exp_tilt cutMidSlab_weight
  splitPlaqEquiv gibbs_comp_shiftConfig isCutPlaq4D_embedSite0 isCutPlaq4D_embedSite1
  from Aperanton.CutSlabHeatBathCrossover4D

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

def cut (L : ℕ) (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)]
    (U : Link4D N → G) : ℝ :=
  β * ∑ p ∈ cutPlaquettes4D N L, s (plaquetteHolonomy4D U p)

def middle (L : ℕ) (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)]
    (U : Link4D N → G) : ℝ :=
  β * ∑ p ∈ midSlabPlaquettes4D N L, s (plaquetteHolonomy4D U p)

def seamSlope (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (τ u : ℝ) : ℝ :=
  2 * Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D L s β τ u)
    (cut L s β (boxHalf4D L)) -
    Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D L s β τ u)
      (cut L s β (boxFull4D L))

theorem seamSlope_zero {L : ℕ} [NeZero L] (hL : 6 ≤ L) {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (β τ₀ : ℝ) :
    seamSlope s β L τ₀ 0 = 0 := by
  let vL : Site4D (boxFull4D L) := Fin.cases ((L : ℕ) : ZMod (boxFull4D L 0)) (fun _ ↦ 0)
  have hvL0 : (vL 0).val = L := ZMod.val_natCast_of_lt (by simp only [boxFull4D_zero]; omega)
  have hWf_vL : ∀ u : ℝ, ∀ V : Link4D (boxFull4D L) → G,
      cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ u (shiftConfig vL V) =
        cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ u V := by
    intro u V
    unfold cutMidSlabBoltzmann4D
    congr 1
    rw [← Equiv.sum_comp ((Equiv.addRight vL).prodCongr (Equiv.refl _))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change cutMidPlaqCoupling L β τ₀ u (q.1 + vL, q.2) *
        s (plaquetteHolonomy4D (shiftConfig vL V) (q.1 + vL, q.2)) = _
    rw [plaquetteHolonomy4D_shiftConfig]
    congr 1
    unfold cutMidPlaqCoupling isCutPlaq4D isMidSlabPlaq4D
    dsimp only
    have hmod_vL : ((q.1 + vL) 0).val % L = (q.1 0).val % L := by
      change (q.1 0 + vL 0).val % L = (q.1 0).val % L
      rw [ZMod.val_add, hvL0]
      change ((q.1 0).val + L) % (2 * L) % L = (q.1 0).val % L
      have hq_lt : (q.1 0).val < 2 * L := ZMod.val_lt (q.1 0)
      rcases Nat.lt_or_ge ((q.1 0).val + L) (2 * L) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt, Nat.add_mod_right]
      · have hsub : ((q.1 0).val + L) % (2 * L) = (q.1 0).val - L := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hsub]
        have hlt2 : (q.1 0).val - L < L := by omega
        rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_sub_mod (by omega : L ≤ (q.1 0).val),
            Nat.mod_eq_of_lt hlt2]
    rw [hmod_vL]
  have hemb0_add_vL : ∀ y : Site4D (boxHalf4D L), embedSite0 L y + vL = embedSite1 L y := by
    intro y
    funext ρ
    refine Fin.cases ?_ (fun i ↦ by change y i.succ + 0 = y i.succ; exact add_zero _) ρ
    change embedSite0 L y 0 + vL 0 = embedSite1 L y 0
    apply ZMod.val_injective
    have hy : (y 0).val < L := ZMod.val_lt (y 0)
    have hc := zmod_val_add_nat_cases (embedSite0 L y 0)
      (u := L) (by simp only [boxFull4D_zero]; omega)
    have heq_vL : vL 0 = ((L : ℕ) : ZMod (boxFull4D L 0)) := rfl
    rw [← heq_vL] at hc
    have he0 := embedSite0_val_zero L y
    have he1 := embedSite1_val_zero L y
    have hbf : boxFull4D L 0 = 2 * L := rfl
    rcases hc with hc | hc <;> omega
  obtain ⟨mh1, Mh1, hWh1⟩ := cutMidSlab_weight (N := boxHalf4D L) L hs hb β τ₀ 0
  obtain ⟨mf1, Mf1, hWf1⟩ := cutMidSlab_weight (N := boxFull4D L) L hs hb β τ₀ 0
  have hKf_fold :
      Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ 0)
          (cut L s β (boxFull4D L)) =
        2 * β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
          Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ 0)
            (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2))) := by
    have hK_split : ∀ V : Link4D (boxFull4D L) → G,
        cut L s β (boxFull4D L) V = β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
          (s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) +
            s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2))) := by
      intro V
      unfold cut
      congr 1
      rw [cutPlaquettes4D, cutPlaquettes4D, Finset.sum_filter,
          ← Equiv.sum_comp (splitPlaqEquiv L), Fintype.sum_sum_type,
          ← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change (if isCutPlaq4D L (embedSite0 L p.1, p.2) then _ else 0) +
          (if isCutPlaq4D L (embedSite1 L p.1, p.2) then _ else 0) = _
      rw [isCutPlaq4D_embedSite0, isCutPlaq4D_embedSite1]
      cases isCutPlaq4D L p
      · simp
      · simp; rfl
    have hpt_eq : cut L s β (boxFull4D L) = fun V ↦ β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        (s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) +
          s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2))) := funext hK_split
    rw [hpt_eq, gibbs_smul β _ _,
        gibbs_finset_sum _ hWf1 (fun p _ ↦ obs_add
          (plaq_obs hs hb (embedSite0 L p.1, p.2))
          (plaq_obs hs hb (embedSite1 L p.1, p.2)))]
    have hpair : ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ 0)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) +
            s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2))) =
        2 * Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ 0)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2))) := by
      intro p _
      rw [gibbs_add hWf1 (plaq_obs hs hb _) (plaq_obs hs hb _)]
      have hsh := gibbs_comp_shiftConfig vL
        (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ 0)
        (fun V ↦ s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2)))
      simp_rw [hWf_vL 0] at hsh
      have hhol : (fun V : Link4D (boxFull4D L) → G ↦
          s (plaquetteHolonomy4D (shiftConfig vL V) (embedSite1 L p.1, p.2))) =
            fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) := by
        funext V
        rw [← hemb0_add_vL p.1, plaquetteHolonomy4D_shiftConfig]
      rw [hhol] at hsh
      linarith
    rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum]
    ring
  have hKh_sum :
      Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ 0)
          (cut L s β (boxHalf4D L)) =
        β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
          Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ 0)
            (fun U ↦ s (plaquetteHolonomy4D U p)) := by
    unfold cut
    rw [gibbs_smul β _ _, gibbs_finset_sum _ hWh1 (fun p _ ↦ plaq_obs hs hb p)]
  unfold seamSlope
  rw [hKh_sum, hKf_fold]
  rw [Finset.sum_congr rfl (fun p hp ↦ cutMidSlab_zero_expect_eq hL hs hb β τ₀ hp)]
  ring

def seamResponse (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (τ u : ℝ) : ℝ :=
  2 * gibbsCov (probHaar G) (cutMidSlabBoltzmann4D L s β τ u)
    (cut L s β (boxHalf4D L)) (middle L s β (boxHalf4D L)) -
    gibbsCov (probHaar G) (cutMidSlabBoltzmann4D L s β τ u)
      (cut L s β (boxFull4D L)) (middle L s β (boxFull4D L))

private theorem seam_calculus {L : ℕ} [NeZero L] (hL : 6 ≤ L) {s : G → ℝ}
    (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ p : ℝ → ℝ, p 0 = 0 ∧ p 1 = swapDefect4D G s β L ∧
      (∀ τ : ℝ, HasDerivAt p (seamSlope s β L τ 1) τ) ∧
      (∀ τ : ℝ, seamSlope s β L τ 0 = 0) ∧
      (∀ τ u : ℝ, HasDerivAt (seamSlope s β L τ) (seamResponse s β L τ u) u) := by
  obtain ⟨b, hb⟩ := (isCompact_range hs.abs).bddAbove
  have hb : ∀ g, |s g| ≤ b := fun g ↦ hb (Set.mem_range_self g)
  have hL_pos : 0 < L := by omega
  have hdisj : ∀ {N : Fin 4 → ℕ} (p : Plaquette4D N),
      isCutPlaq4D L p = true → isMidSlabPlaq4D L p = false := by
    intro N p hcut
    obtain ⟨hm1, _⟩ := of_decide_eq_true hcut
    unfold isMidSlabPlaq4D
    rw [decide_eq_false_iff_not]
    intro ⟨hm2, _⟩
    rw [hm1] at hm2
    omega
  -- Action decomposition into base + τ * K + u * D
  let K_act : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (Link4D N → G) → ℝ :=
    fun N _ U ↦ β * ∑ p ∈ cutPlaquettes4D N L, s (plaquetteHolonomy4D U p)
  let D_act : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (Link4D N → G) → ℝ :=
    fun N _ U ↦ β * ∑ q ∈ midSlabPlaquettes4D N L, s (plaquetteHolonomy4D U q)
  let B_act : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (Link4D N → G) → ℝ :=
    fun N _ U ↦ β * ∑ p ∈ Finset.univ.filter
      (fun p : Plaquette4D N ↦ !isCutPlaq4D L p && !isMidSlabPlaq4D L p),
        s (plaquetteHolonomy4D U p)
  have hact_eq : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ u : ℝ) (U : Link4D N → G),
      (∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D U p)) =
        B_act N U + τ * K_act N U + u * D_act N U := by
    intro N _ τ u U
    dsimp only [B_act, K_act, D_act]
    rw [← mul_assoc, ← mul_assoc, cutPlaquettes4D, midSlabPlaquettes4D,
        Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold cutMidPlaqCoupling
    cases hc : isCutPlaq4D L p
    · cases hm : isMidSlabPlaq4D L p <;> simp
    · rw [hdisj p hc]
      simp
  have hobs_B : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      ∃ KB, Measure.Obs (B_act N) KB := fun N _ ↦
    ⟨_, obs_smul β (obs_finset_sum _ fun p _ ↦ plaq_obs hs hb p)⟩
  have hobs_K : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      ∃ KK, Measure.Obs (K_act N) KK := fun N _ ↦
    ⟨_, obs_smul β (obs_finset_sum _ fun p _ ↦ plaq_obs hs hb p)⟩
  have hobs_D : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      ∃ KD, Measure.Obs (D_act N) KD := fun N _ ↦
    ⟨_, obs_smul β (obs_finset_sum _ fun q _ ↦ plaq_obs hs hb q)⟩
  obtain ⟨KBh, hKBh⟩ := hobs_B (boxHalf4D L)
  obtain ⟨KBf, hKBf⟩ := hobs_B (boxFull4D L)
  obtain ⟨KKh, hKKh⟩ := hobs_K (boxHalf4D L)
  obtain ⟨KKf, hKKf⟩ := hobs_K (boxFull4D L)
  obtain ⟨KDh, hKDh⟩ := hobs_D (boxHalf4D L)
  obtain ⟨KDf, hKDf⟩ := hobs_D (boxFull4D L)
  -- Step 1: Differentiate along τ ∈ [0, 1] at u = 1
  let Z_h : ℝ → ℝ := fun τ ↦
    ∫ U, Real.exp ((B_act (boxHalf4D L) U + D_act (boxHalf4D L) U) +
      τ * K_act (boxHalf4D L) U) ∂(Measure.conf (probHaar G))
  let Z_f : ℝ → ℝ := fun τ ↦
    ∫ V, Real.exp ((B_act (boxFull4D L) V + D_act (boxFull4D L) V) +
      τ * K_act (boxFull4D L) V) ∂(Measure.conf (probHaar G))
  have hZh_eq : ∀ τ : ℝ, Z_h τ =
      ∫ U, cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ U
        ∂(linkHaar4D G (boxHalf4D L)) := by
    intro τ
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D
    rw [hact_eq _ τ 1 U]
    exact congrArg Real.exp (by ring)
  have hZf_eq : ∀ τ : ℝ, Z_f τ =
      ∫ V, cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ V
        ∂(linkHaar4D G (boxFull4D L)) := by
    intro τ
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D
    rw [hact_eq _ τ 1 V]
    exact congrArg Real.exp (by ring)
  let g_τ : ℝ → ℝ := fun τ ↦ 2 * Real.log (Z_h τ) - Real.log (Z_f τ)
  let g_τ' : ℝ → ℝ := fun τ ↦
    2 * Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
          (K_act (boxHalf4D L)) -
      Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
          (K_act (boxFull4D L))
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g_τ (g_τ' τ) τ := by
    intro τ
    have hd_h := hasDerivAt_log_exp_tilt (probHaar G) (obs_add hKBh hKDh) hKKh τ
    have hd_f := hasDerivAt_log_exp_tilt (probHaar G) (obs_add hKBf hKDf) hKKf τ
    have hw_h : (fun U ↦ Real.exp ((B_act (boxHalf4D L) U + D_act (boxHalf4D L) U) +
        τ * K_act (boxHalf4D L) U)) = cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ := by
      funext U; unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D
      rw [hact_eq _ τ 1 U]; exact congrArg Real.exp (by ring)
    have hw_f : (fun V ↦ Real.exp ((B_act (boxFull4D L) V + D_act (boxFull4D L) V) +
        τ * K_act (boxFull4D L) V)) = cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ := by
      funext V; unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D
      rw [hact_eq _ τ 1 V]; exact congrArg Real.exp (by ring)
    rw [hw_h] at hd_h
    rw [hw_f] at hd_f
    exact (hd_h.const_mul 2).sub hd_f
  have hg0 : g_τ 0 = 0 := by
    dsimp only [g_τ]
    rw [hZh_eq 0, hZf_eq 0]
    exact cutOpened_swapDefect_eq_zero G L hs hb β
  have hg1 : g_τ 1 = swapDefect4D G s β L := by
    dsimp only [g_τ]
    rw [hZh_eq 1, hZf_eq 1, swapDefect4D_of_nonneg G s hβ hL_pos]
    have hW1 : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
        cutOpenedBoltzmann4D (N := N) L s β 1 = wilsonBoltzmann4D s β := by
      intro N _
      funext U
      unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D cutMidPlaqCoupling
        wilsonBoltzmann4D wilsonAction4D
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    unfold wilsonPartition4D
    rw [hW1 (boxHalf4D L), hW1 (boxFull4D L)]
  refine ⟨g_τ, hg0, hg1, hg_deriv, seamSlope_zero hL hs hb β, ?_⟩
  intro τ u
  have ht (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (x : ℝ) :
      (fun U ↦ Real.exp (B_act N U + τ * K_act N U + x * D_act N U)) =
        cutMidSlabBoltzmann4D (N := N) L s β τ x := by
    funext U
    unfold cutMidSlabBoltzmann4D
    rw [hact_eq]
  have dh := hasDerivAt_gibbs_exp_tilt (probHaar G)
    (obs_add hKBh (obs_smul τ hKKh)) hKDh hKKh u
  have df := hasDerivAt_gibbs_exp_tilt (probHaar G)
    (obs_add hKBf (obs_smul τ hKKf)) hKDf hKKf u
  simp_rw [ht] at dh df
  exact (dh.const_mul 2).sub df


open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelSet levelFun continuous_levelFun levelSet_nonneg)
open Aperanton.WeightedMoveCurvature4D (weightedMove weightedMove_eq)

private lemma unit_slope {p q : ℝ → ℝ} (h : ∀ x, HasDerivAt p (q x) x) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, q t = p 1 - p 0 := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope p q zero_lt_one
    (fun x _ ↦ (h x).continuousAt.continuousWithinAt) (fun x _ ↦ h x)
  rw [sub_zero, div_one] at he
  exact ⟨t, ht, he⟩

/-- The same two interpolation parameters serve all four interacting boxes. -/
theorem weightedMove_separated {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β)
    (k N : ℕ) [NeZero N] (hN : 6 ≤ N) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1, ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      weightedMove s β k N =
        seamResponse (levelFun s β (k + 1)) (levelSet β (k + 1)) N τ u -
          seamResponse (levelFun s β k) (levelSet β k) (2 * N) τ u := by
  obtain ⟨p, hp₀, hp₁, hp, ep, dp⟩ :=
    seam_calculus hN (continuous_levelFun hs β (k + 1)) (levelSet_nonneg hβ (k + 1))
  obtain ⟨q, hq₀, hq₁, hq, eq, dq⟩ :=
    seam_calculus (L := 2 * N) (by omega) (continuous_levelFun hs β k) (levelSet_nonneg hβ k)
  obtain ⟨τ, hτ, eτ⟩ := unit_slope (p := fun x ↦ p x - q x)
    (q := fun x ↦ seamSlope (levelFun s β (k + 1)) (levelSet β (k + 1)) N x 1 -
      seamSlope (levelFun s β k) (levelSet β k) (2 * N) x 1)
    (fun x ↦ (hp x).sub (hq x))
  obtain ⟨u, hu, eu⟩ := unit_slope
    (p := fun x ↦ seamSlope (levelFun s β (k + 1)) (levelSet β (k + 1)) N τ x -
      seamSlope (levelFun s β k) (levelSet β k) (2 * N) τ x)
    (q := fun x ↦ seamResponse (levelFun s β (k + 1)) (levelSet β (k + 1)) N τ x -
      seamResponse (levelFun s β k) (levelSet β k) (2 * N) τ x)
    (fun x ↦ (dp τ x).sub (dq τ x))
  refine ⟨τ, hτ, u, hu, ?_⟩
  rw [hp₀, hq₀, sub_zero, sub_zero, hp₁, hq₁] at eτ
  rw [ep, eq, sub_zero, sub_zero, eτ] at eu
  rw [weightedMove_eq hs hsc hβ]
  exact eu.symm

def seamRound (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (τ u : ℝ) (n : ℕ) : ℝ :=
  2 * term (probHaar G) (cutMidSlabBoltzmann4D L s β τ u)
    (cut L s β (boxHalf4D L)) (middle L s β (boxHalf4D L)) n -
    term (probHaar G) (cutMidSlabBoltzmann4D L s β τ u)
      (cut L s β (boxFull4D L)) (middle L s β (boxFull4D L)) n

theorem seam_series {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) [NeZero L] (τ u : ℝ) :
    HasSum (seamRound s β L τ u) (seamResponse s β L τ u) := by
  obtain ⟨b, hb⟩ := (isCompact_range hs.abs).bddAbove
  have hb : ∀ g, |s g| ≤ b := fun g ↦ hb (Set.mem_range_self g)
  have h (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :
      HasSum (term (probHaar G) (cutMidSlabBoltzmann4D L s β τ u)
        (cut L s β N) (middle L s β N))
      (gibbsCov (probHaar G) (cutMidSlabBoltzmann4D L s β τ u)
        (cut L s β N) (middle L s β N)) := by
    obtain ⟨m, M, hw⟩ := cutMidSlab_weight (N := N) L hs hb β τ u
    exact propagation (probHaar G) hw
      (obs_smul β (obs_finset_sum (cutPlaquettes4D N L) fun p _ ↦ plaq_obs hs hb p))
      (obs_smul β (obs_finset_sum (midSlabPlaquettes4D N L) fun p _ ↦ plaq_obs hs hb p))
  exact ((h (boxHalf4D L)).mul_left (2 : ℝ)).sub (h (boxFull4D L))

/-- Each summand has coefficients +2, -1, -2, +1 on coarse half, coarse full,
fine half and fine full. Both seams are evaluated at a common pair of parameters. -/
theorem weightedMove_seam_series {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β)
    (k N : ℕ) [NeZero N] (hN : 6 ≤ N) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1, ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun n ↦
        seamRound (levelFun s β (k + 1)) (levelSet β (k + 1)) N τ u n -
          seamRound (levelFun s β k) (levelSet β k) (2 * N) τ u n)
        (weightedMove s β k N) := by
  obtain ⟨τ, ht, u, hu, he⟩ := weightedMove_separated hs hsc hβ k N hN
  refine ⟨τ, ht, u, hu, ?_⟩
  rw [he]
  exact (seam_series (continuous_levelFun hs β (k + 1)) _ N τ u).sub
    (seam_series (continuous_levelFun hs β k) _ (2 * N) τ u)

private lemma link_time {L : ℕ} (hL : 6 ≤ L) {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
    (hd : L ∣ N 0) {p : Plaquette4D N} {e : Link4D N} (he : e ∈ plaqBoundary p) :
    (e.1 0).val % L = (p.1 0).val % L ∨
    (e.1 0).val % L = ((p.1 0).val % L + 1) % L := by
  have h (i : Fin 4) : (shiftSite4D p.1 i 0).val % L = (p.1 0).val % L ∨
      (shiftSite4D p.1 i 0).val % L = ((p.1 0).val % L + 1) % L := by
    by_cases hi : 0 = i
    · subst i
      have : Fact (1 < N 0) := ⟨lt_of_lt_of_le (by omega : 1 < L)
        (Nat.le_of_dvd (NeZero.pos _) hd)⟩
      right
      rw [shiftSite4D, Function.update_self, ZMod.val_add, ZMod.val_one,
        Nat.mod_mod_of_dvd _ hd, Nat.mod_add_mod]
    · left
      rw [shiftSite4D, Function.update_of_ne hi]
  simp only [plaqBoundary, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact h _
  · exact h _
  · exact Or.inl rfl

omit [T2Space G] [SecondCountableTopology G] in
private lemma unchanged {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
    {W : (Link4D N → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : G → ℝ) (β : ℝ) (e : Link4D N) (T : Finset (Plaquette4D N))
    (he : ∀ p ∈ T, e ∉ plaqBoundary p) (U : Link4D N → G) :
    Measure.condExp (probHaar G) W e
      (fun V ↦ β * ∑ p ∈ T, s (plaquetteHolonomy4D V p)) U =
        β * ∑ p ∈ T, s (plaquetteHolonomy4D U p) := by
  have hc (x : G) : (∑ p ∈ T, s (plaquetteHolonomy4D (Function.update U e x) p)) =
      ∑ p ∈ T, s (plaquetteHolonomy4D U p) :=
    Finset.sum_congr rfl fun p hp ↦ congrArg s (plaquetteHolonomy4D_update_of_not_mem U (he p hp) x)
  unfold Measure.condExp
  simp_rw [hc]
  rw [integral_mul_const, Measure.cond_integral hW, one_mul]

omit [T2Space G] [SecondCountableTopology G] in
/-- Outside the two middle time slices, every term vanishes even after an
arbitrary sequence of updates of the first observable. -/
theorem off_middle {L : ℕ} (hL : 6 ≤ L) {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
    (hd : L ∣ N 0) {W : (Link4D N → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : G → ℝ) (β : ℝ) (e : Link4D N)
    (h₁ : (e.1 0).val % L ≠ L / 2 - 1) (h₂ : (e.1 0).val % L ≠ L / 2)
    (f : (Link4D N → G) → ℝ) :
    hit (probHaar G) W e f (middle L s β N) = 0 := by
  have hx : ∀ p ∈ midSlabPlaquettes4D N L, e ∉ plaqBoundary p := by
    intro p hp he
    have h := (of_decide_eq_true (mem_filter.mp hp).2).1
    have ht := link_time hL hd he
    rw [h, Nat.mod_eq_of_lt (by omega : L / 2 - 1 + 1 < L)] at ht
    omega
  unfold hit middle
  simp_rw [unchanged hW s β e _ hx, sub_self, mul_zero]
  exact Measure.gibbs_zero_fun W

omit [T2Space G] [SecondCountableTopology G] in
/-- Before propagation there is no contact term at any link. -/
theorem no_contact {L : ℕ} (hL : 6 ≤ L) {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
    (hd : L ∣ N 0) {W : (Link4D N → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : G → ℝ) (β : ℝ) (e : Link4D N) :
    hit (probHaar G) W e (cut L s β N) (middle L s β N) = 0 := by
  by_cases he : (e.1 0).val % L = L / 2 - 1 ∨ (e.1 0).val % L = L / 2
  · have hx : ∀ p ∈ cutPlaquettes4D N L, e ∉ plaqBoundary p := by
      intro p hp hb
      have h := (of_decide_eq_true (mem_filter.mp hp).2).1
      have ht := link_time hL hd hb
      rw [h, show L - 1 + 1 = L by omega, Nat.mod_self] at ht
      omega
    unfold hit cut
    simp_rw [unchanged hW s β e _ hx, sub_self, zero_mul]
    exact Measure.gibbs_zero_fun W
  · exact off_middle hL hd hW s β e (fun h ↦ he (.inl h)) (fun h ↦ he (.inr h)) _

end Aperanton.WilsonPropagation

namespace Aperanton.WilsonPropagation
open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OneLinkDobrushinColdWindow4D (plaquetteHolonomy4D_update_of_not_mem plaq_obs)
open Aperanton.WilsonTraceDerivative (charge)
open Aperanton.Klitys (plaqSum)
open Aperanton.OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D
  (offPlaneSet offPlaneSum plaqSum_eq_coarsePlaneSum_add_offPlaneSum)
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveEnergy continuous_moveEnergy)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]

local notation "X" => Link4D N → G
local notation "μH" => probHaar G

omit [T2Space G] [SecondCountableTopology G] in
private lemma hit_left {W : X → ℝ} {m R : ℝ} (hw : Measure.Weight W m R)
    (e : Link4D N) {f g : X → ℝ} {K J : ℝ} (hf : Measure.Obs f K) (hg : Measure.Obs g J) :
    hit μH W e f g = Measure.gibbs μH W (fun U ↦ (f U - Measure.condExp μH W e f U) * g U) := by
  have hp := Measure.condExp_obs (μ := μH) hw e hf
  have hq := Measure.condExp_obs (μ := μH) hw e hg
  have hz := Measure.gibbs_dev_mul_indep_eq_zero (μ := μH) hw e hf hq
    (fun U z ↦ Measure.condExp_update W e g U z)
  have ha := Measure.gibbs_sub (μ := μH) hw
    (obs_mul (obs_sub hf hp) hg) (obs_mul (obs_sub hf hp) hq)
  rw [hz, sub_zero] at ha
  unfold hit
  simp_rw [mul_sub]
  exact ha

omit [T2Space G] in
/-- Every link term of the propagated series pairs only with the signed
incident faces. The first observable may already have undergone any
number of conditional projections. This works also at nonzero tilt. -/
theorem hit_move {W : X → ℝ} {m R : ℝ} (hw : Measure.Weight W m R)
    (hn : ∀ i, N i = 2 * M i) {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) (e : Link4D N) {f : X → ℝ} {K : ℝ} (hf : Measure.Obs f K) :
    hit μH W e f (moveEnergy M s β) =
      ∑ p ∈ linkStaplePlaquettes N e, charge p *
        hit μH W e f (fun V ↦ β * s (plaquetteHolonomy4D V p)) := by
  let F (p : Plaquette4D N) (U : X) := β * s (plaquetteHolonomy4D U p)
  have hsum (U : X) : moveEnergy M s β U = ∑ p, charge p * F p U := by
    have h (p : Plaquette4D N) : charge p * F p U =
        β * (3 * s (plaquetteHolonomy4D U p) -
          (if p ∈ offPlaneSet N then 4 * s (plaquetteHolonomy4D U p) else 0)) := by
      unfold charge F
      split <;> ring
    simp_rw [h]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      Finset.filter_mem_eq_of_subset (Finset.subset_univ _), ← Finset.mul_sum]
    change moveEnergy M s β U = β * (3 * plaqSum s U - 4 * offPlaneSum s U)
    unfold moveEnergy
    rw [plaqSum_eq_coarsePlaneSum_add_offPlaneSum hn]
    ring
  obtain ⟨b,hb⟩ := (isCompact_range hs.abs).bddAbove
  have hF (p : Plaquette4D N) : Measure.Obs (F p) (|β| * b) :=
    obs_smul β (plaq_obs hs (fun g ↦ hb (Set.mem_range_self g)) p)
  have hg := obs_finset_sum univ (fun p _ ↦ obs_smul (charge p) (hF p))
  let D := fun U ↦ f U - Measure.condExp μH W e f U
  have hd : Measure.Obs D (K+K) := obs_sub hf (Measure.condExp_obs hw e hf)
  have hpt (U : X) : D U * (∑ p, charge p * F p U) =
      ∑ p, charge p * (D U * F p U) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  have hz (p : Plaquette4D N) (hp : p ∉ linkStaplePlaquettes N e) :
      Measure.gibbs μH W (fun U ↦ D U * F p U) = 0 := by
    have ho := mt (mem_linkStaplePlaquettes_iff e p).mpr hp
    exact Measure.gibbs_dev_mul_indep_eq_zero hw e hf (hF p)
      (fun U g ↦ by unfold F; rw [plaquetteHolonomy4D_update_of_not_mem U ho])
  rw [funext hsum, hit_left hw e hf hg]
  change Measure.gibbs μH W (fun U ↦ D U * ∑ p, charge p * F p U) = _
  simp_rw [hpt]
  rw [gibbs_finset_sum univ hw (fun p _ ↦ obs_smul (charge p) (obs_mul hd (hF p)))]
  simp_rw [gibbs_smul]
  calc
    _ = ∑ p ∈ linkStaplePlaquettes N e, charge p *
        Measure.gibbs μH W (fun U ↦ D U * F p U) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      rw [hz p hp, mul_zero]
    _ = _ := Finset.sum_congr rfl fun p _ ↦
      congrArg (charge p * ·) (hit_left hw e hf (hF p)).symm

end Aperanton.WilsonPropagation
