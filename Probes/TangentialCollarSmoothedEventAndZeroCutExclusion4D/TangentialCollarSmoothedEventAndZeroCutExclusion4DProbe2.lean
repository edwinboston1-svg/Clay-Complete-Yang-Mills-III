import Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D

set_option autoImplicit false

namespace Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4DProbe2

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.CentreFluxSU2Sectors4D Aperanton.CentreFluxEater4D
open Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of each control of this
-- folder: the same binder list and the same call, with the bent place as the module's row has
-- it. If one of these did not compile, the refusal of its control would decide nothing.

-- The unbent copy of `Forged1` (the control asks `4 < δ_col` for `δ_col ≤ 4`).
theorem unbent_forged1
    {M r : ℕ} [NeZero M] (hr : 1 ≤ r) (hfit : 4 * r + 3 ≤ M)
    {δ_col : ℝ} (hδ_le : δ_col ≤ 4) :
    (∀ e : Link4D (cube4 M), 2 * r + 3 ≤ torusInfDist M 0 e.1 →
      collarCutoffConfig4D M (2 * r) 0 (su2LandauCollarFoil4D M) e = 1) ∧
    smoothedTangentialCollarDeficit4D (charPlaq SU2Group su2FundRep) M r
      (su2LandauCollarFoil4D M) = 4 ∧
    smoothedTangentialCollarDeficit4D (charPlaq SU2Group su2FundRep) M r
      (collarCutoffConfig4D M (2 * r) 0 (su2LandauCollarFoil4D M)) = 4 ∧
    su2LandauCollarFoil4D M ∉
      smoothedTangentialCollarGoodEvent4D (charPlaq SU2Group su2FundRep) δ_col M r ∧
    collarCutoffConfig4D M (2 * r) 0 (su2LandauCollarFoil4D M) ∉
      smoothedTangentialCollarGoodEvent4D (charPlaq SU2Group su2FundRep) δ_col M r :=
  @su2LandauCollarFoil_cutoff_refused_by_tangentialCollar M r inferInstance hr hfit δ_col hδ_le

-- The unbent copy of `Forged2` (the control asks `r ≤ M` for `4 * r + 3 ≤ M`).
theorem unbent_forged2
    {M r : ℕ} [NeZero M] (hfit : 4 * r + 3 ≤ M) (u : Fin 3 → Fin (2 * r)) :
    (¬ ballLinkPred M (2 * r) 0 (tangentialCollarSite4D M r u, 1) ∧
      torusInfDist M 0 (tangentialCollarSite4D M r u) = 2 * r + 1) ∧
    (¬ ballLinkPred M (2 * r) 0 (shiftSite4D (tangentialCollarSite4D M r u) 1, 2) ∧
      torusInfDist M 0 (shiftSite4D (tangentialCollarSite4D M r u) 1) = 2 * r + 1) ∧
    (¬ ballLinkPred M (2 * r) 0 (shiftSite4D (tangentialCollarSite4D M r u) 2, 1) ∧
      torusInfDist M 0 (shiftSite4D (tangentialCollarSite4D M r u) 2) = 2 * r + 1) ∧
    (¬ ballLinkPred M (2 * r) 0 (tangentialCollarSite4D M r u, 2) ∧
      torusInfDist M 0 (tangentialCollarSite4D M r u) = 2 * r + 1) :=
  @tangentialCollarPlaq_links_in_thinCollar M r inferInstance hfit u

-- The unbent copy of `Forged3` (the control asks that the trivial configuration be OUTSIDE the
-- event).
theorem unbent_forged3
    (s : SU2Group → ℝ) (β : ℝ) {M r₁ r₂ : ℕ} [NeZero M] (hr : r₁ ≤ r₂)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → SU2Group) → ℝ}
    (hΦ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → SU2Group,
      (∀ e : Link4D (cube4 M), ballLinkPred M r₁ z e → U₁ e = U₂ e) → Φ U₁ = Φ U₂)
    {E : Set (Link4D (cube4 M) → SU2Group)}
    (h1_mem : (fun _ : Link4D (cube4 M) ↦ (1 : SU2Group)) ∈ E)
    (hE_far : ∀ U₁ U₂ : Link4D (cube4 M) → SU2Group,
      (∀ e : Link4D (cube4 M), r₂ + 3 ≤ torusInfDist M z e.1 → U₁ e = U₂ e) →
        (U₁ ∈ E ↔ U₂ ∈ E))
    (g : ℝ → ℝ) (B : ℝ) :
    (∀ W ∈ E,
      ballCondExpect SU2Group s β M r₂ z
        (fun V ↦ g (ballIncrement SU2Group s β M r₁ r₂ z Φ V)) W ≤ B) ↔
    (∀ W : Link4D (cube4 M) → SU2Group,
      ballCondExpect SU2Group s β M r₂ z
        (fun V ↦ g (ballIncrement SU2Group s β M r₁ r₂ z Φ V)) W ≤ B) :=
  @outerDisjointEvent_shellBound_iff_unconditioned SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance
    s β M r₁ r₂ inferInstance hr z Φ hΦ_loc E h1_mem hE_far g B

-- The unbent copy of `Forged4` (the control asks `δ_col ≤ 0` for `0 < δ_col`).
theorem unbent_forged4
    {s : SU2Group → ℝ} (hs : Continuous s) (hs_le : ∀ g : SU2Group, s g ≤ s 1)
    (β : ℝ) {δ_col : ℝ} (hδ : 0 < δ_col)
    {M r : ℕ} [NeZero M] (hfit : 4 * r + 3 ≤ M) :
    ymExpect4D SU2Group s β (cube4 M)
        ((smoothedTangentialCollarGoodEvent4D s δ_col M r)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
      ymExpect4D SU2Group s β (cube4 M) (smoothedTangentialCollarDeficit4D s M r) / δ_col :=
  @smoothedTangentialCollar_markov_compl_le SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    s hs hs_le β δ_col hδ M r inferInstance hfit

-- The unbent copy of `Forged5` and of `Forged6`: `TCSE3b`, the row of the module that carries
-- its two open hypotheses (`hshell`, the conditional bound of the shell on the collar event;
-- `hbad`, the bad part of the exponential moment), kept whole at the kernel's SU(2) objects.
theorem unbent_forged5_6
    (β δ_col : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (C_sh M_bad : ℝ)
    (hshell : ∀ r : ℕ, R ≤ r → r < M → ∀ {t : ℝ}, |t| * C_sh ≤ (r : ℝ) ^ 4 →
      ∀ W ∈ piecewiseCollarShellEvent4D (charPlaq SU2Group su2FundRep) δ_col M r,
        ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β M (2 * r) 0
          (fun V ↦ Real.exp (t * ballIncrement SU2Group (charPlaq SU2Group su2FundRep) β M r
            (2 * r) 0 (plaqCubeCellField (charPlaq SU2Group su2FundRep) 0) V)) W ≤
            Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2))
    (hbad : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 M)
      ((⋂ j ∈ Finset.range (dyadicStepsTo R hR M),
          piecewiseCollarShellEvent4D (charPlaq SU2Group su2FundRep) δ_col M
            (2 ^ j * R))ᶜ.indicator
        (fun U ↦ Real.exp ((C_sh⁻¹ * (R : ℝ) ^ 4) *
          |ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β M R 0
              (plaqCubeCellField (charPlaq SU2Group su2FundRep) 0) U -
            fieldMean (charPlaq SU2Group su2FundRep) β (cube4 M)
              (plaqCubeCellField (charPlaq SU2Group su2FundRep))|))) ≤ M_bad) :
    DyadicShellGoodEventMGF4D SU2Group (charPlaq SU2Group su2FundRep) β M R hR C_sh M_bad :=
  dyadicShellGoodEventMGF4D_of_tangentialCollar SU2Group
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep)
    β δ_col hR C_sh M_bad hshell hbad

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms unbent_forged5_6

end Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4DProbe2
