/-
  Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
  Two fine fields that agree outside the links based in the blocks of a region: the density of
  the block step compared on the region's active coarse links and the plaquettes of its
  1-collar; and the one-rung conditional weight of an event in the region bounded by the
  exponential of (the cost near a centre) minus (the cost on the event).
-/
import Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D

/-!
# The density ratio and the conditional weight of an event, on a region of blocks

For a region `Λ` of coarse blocks: `regActiveCoarseLinks Nc Λ` are the coarse links with an end
block in `Λ` (root 852), `regCollarPlaquettes hNf Λ` the fine plaquettes based in the 1-collar
of `Λ`, `regNonTreeLinkSet hNf Λ` the non-tree fine links based in the blocks of `Λ` (root 898).

WHAT THE MODULE PROVES.

* `RDR0` (`regCollarPlaquettes`, `plaquetteHolonomy4D_congr_off_region`,
  `stapledLinkKer_congr_off_region`). LOCALITY. If two fine fields agree on every fine link
  based outside the blocks of `Λ`, then every plaquette based outside the 1-collar of `Λ` has
  the same holonomy in both, and every coarse link that is not active for `Λ` has the same
  link kernel.
* `RDR1` (`regional_blockStepDensity_le`). THE DENSITY RATIO ON A REGION: for two such fine
  fields, `d ≥ 1`, `a ≥ 0` and any reference values `v₀`,

      w(U₁) ≤ C_K ^ |active Λ| *
        exp (a Σ_{ℓ active} (Δ₂ ℓ (V ℓ) - (Δ₁ ℓ (V ℓ) - Δ₁ ℓ (v₀ ℓ)))
             + β Σ_{p in the 1-collar} ((d - s₂ p) - (d - s₁ p))) * w(U₂).

* `RDR2` (`regional_stepSetCondExpect_indicator_le`). THE CONDITIONAL WEIGHT OF AN EVENT IN A
  REGION. Let `A` be a measurable event, `c` centres on the non-tree links of `Λ`, `M ≥ 1`,
  `4 d² < ε M²`. If on every patch in `A` the cost
  `β Σ_p (d - s p) + a Σ_ℓ (Δ ℓ (V ℓ) - Δ ℓ (v₀ ℓ))` is at least `Gain` for some reference
  values `v₀`, and on every patch within the deficit `ε` of the centres the cost
  `β Σ_p (d - s p) + a Σ_ℓ Δ ℓ (V ℓ)` is at most `Cost`, then

      stepSetCondExpect (regNonTreeLinkSet hNf Λ) 1_A
        ≤ C_K ^ |active Λ| * exp (Cost - Gain) * (M ^ (2 d²)) ^ |non-tree links of Λ|,

  at every coarse field and every configuration outside.

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure and every continuous
unitary representation of dimension `d ≥ 1`; every doubled 4D torus `Nf = 2 Nc`, region of
blocks, coarse field and fine configuration; `a ≥ 0`, `β` real.
-/

set_option autoImplicit false

namespace Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.StapledLinkKernelUniformSupBound4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D

noncomputable section

/-! ## Section 0 (`RDR0`). Locality -/

/-- The fine plaquettes based in the 1-collar of a region of blocks. -/
def regCollarPlaquettes {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    Finset (Plaquette4D Nf) :=
  Finset.univ.filter fun p ↦ fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ

/-- **`RDR0` (`plaquetteHolonomy4D_congr_off_region`).** Two fine fields that agree on the
    links based outside the blocks of `Λ` have the same holonomy at every plaquette based
    outside the 1-collar of `Λ`. -/
theorem plaquetteHolonomy4D_congr_off_region {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → U₁ e = U₂ e)
    {p : Plaquette4D Nf} (hp : fineBlock4D hNf p.1 ∉ regCollarBlocks Nc 1 Λ) :
    plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
  have hx : fineBlock4D hNf p.1 ∉ Λ := fun h ↦ hp (subset_regCollarBlocks 1 Λ h)
  have hshift : ∀ ρ : Fin 4, fineBlock4D hNf (shiftSite4D p.1 ρ) ∉ Λ := fun ρ h ↦ by
    apply hp
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fineBlock4D hNf (shiftSite4D p.1 ρ), h, ?_⟩
    rcases fineBlock4D_shiftSite4D_eq_or_shift hNf p.1 ρ with he | he
    · rw [he, siteInfDist_self]
      exact Nat.zero_le 1
    · rw [he]
      exact siteInfDist_shiftSite4D_le_one _ ρ
  unfold plaquetteHolonomy4D
  dsimp only
  rw [hU (p.1, p.2.1.1) hx, hU (shiftSite4D p.1 p.2.1.1, p.2.1.2) (hshift _),
    hU (shiftSite4D p.1 p.2.1.2, p.2.1.1) (hshift _), hU (p.1, p.2.1.2) hx]

/-- **`RDR0` (`stapledLinkKer_congr_off_region`).** Two fine fields that agree on the links
    based outside the blocks of `Λ` have the same link kernel at every coarse link that is not
    active for `Λ`. -/
theorem stapledLinkKer_congr_off_region (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a : ℝ) (Λ : Finset (Site4D Nc))
    {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → U₁ e = U₂ e)
    {ℓ : Link4D Nc} (hℓ : ℓ ∉ regActiveCoarseLinks Nc Λ) (v : G) :
    stapledLinkKer G s a U₁ ℓ v = stapledLinkKer G s a U₂ ℓ v := by
  have hnot : ℓ.1 ∉ Λ ∧ shiftSite4D ℓ.1 ℓ.2 ∉ Λ := by
    have h := hℓ
    simp only [regActiveCoarseLinks, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at h
    exact h
  refine (stapledLinkKer_congr_pair G hNf s a ℓ (fun e he ↦ hU e ?_) v).2.2
  rcases he with h | h
  · rw [h]
    exact hnot.1
  · rw [h]
    exact hnot.2

/-! ## Section 1 (`RDR1`). The density ratio on a region -/

/-- **`RDR1` (`regional_blockStepDensity_le`).** THE DENSITY OF THE BLOCK STEP AT TWO FINE
    FIELDS THAT AGREE OUTSIDE THE LINKS BASED IN THE BLOCKS OF A REGION. -/
theorem regional_blockStepDensity_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a) (β : ℝ)
    (Λ : Finset (Site4D Nc)) (U₁ U₂ : Link4D Nf → G) (V : Link4D Nc → G)
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → U₁ e = U₂ e)
    (v₀ : Link4D Nc → G) :
    stapledBlockKer G (charPlaq G R) a U₁ V * wilsonBoltzmann4D (charPlaq G R) β U₁ ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp (a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, (stapledPathDeficit R U₂ ℓ (V ℓ) -
              (stapledPathDeficit R U₁ ℓ (V ℓ) - stapledPathDeficit R U₁ ℓ (v₀ ℓ))) +
            β * ∑ p ∈ regCollarPlaquettes hNf Λ,
              (((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) -
                ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₁ p)))) *
        (stapledBlockKer G (charPlaq G R) a U₂ V * wilsonBoltzmann4D (charPlaq G R) β U₂) :=
  blockStepDensity_le_of_two_fields G R hd ha β U₁ U₂ V (regActiveCoarseLinks Nc Λ)
    (regCollarPlaquettes hNf Λ)
    (fun ℓ hℓ ↦ stapledLinkKer_congr_off_region G hNf (charPlaq G R) a Λ hU hℓ (V ℓ))
    (fun p hp ↦ by
      rw [plaquetteHolonomy4D_congr_off_region hNf Λ hU
        (fun h ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩))])
    v₀

/-! ## Section 2 (`RDR2`). The conditional weight of an event in a region -/

/-- **`RDR2` (`regional_stepSetCondExpect_indicator_le`).** THE ONE-RUNG CONDITIONAL WEIGHT OF
    AN EVENT IN A REGION: at most the polynomial constants per active link and per non-tree
    link times `exp (Cost - Gain)`, `Gain` a lower bound of the cost on the event and `Cost` an
    upper bound of the cost near the centres. -/
theorem regional_stepSetCondExpect_indicator_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a) (β : ℝ)
    (Λ : Finset (Site4D Nc))
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {A : Set (Link4D Nf → G)} (hA : MeasurableSet A)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (c : Subtype (regNonTreeLinkSet hNf Λ) → G) {Gain Cost : ℝ}
    (hgain : ∀ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
      patchLinks (regNonTreeLinkSet hNf Λ) u U ∈ A →
      ∃ v₀ : Link4D Nc → G, Gain ≤
        β * ∑ p ∈ regCollarPlaquettes hNf Λ, ((d : ℝ) - charPlaq G R
          (plaquetteHolonomy4D (patchLinks (regNonTreeLinkSet hNf Λ) u U) p)) +
        a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          (stapledPathDeficit R (patchLinks (regNonTreeLinkSet hNf Λ) u U) ℓ (Vc ℓ) -
            stapledPathDeficit R (patchLinks (regNonTreeLinkSet hNf Λ) u U) ℓ (v₀ ℓ)))
    (hcost : ∀ u' : Subtype (regNonTreeLinkSet hNf Λ) → G,
      (∀ i : Subtype (regNonTreeLinkSet hNf Λ),
        (d : ℝ) - charPlaq G R ((c i)⁻¹ * u' i) < ε) →
      β * ∑ p ∈ regCollarPlaquettes hNf Λ, ((d : ℝ) - charPlaq G R
          (plaquetteHolonomy4D (patchLinks (regNonTreeLinkSet hNf Λ) u' U) p)) +
        a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          stapledPathDeficit R (patchLinks (regNonTreeLinkSet hNf Λ) u' U) ℓ (Vc ℓ) ≤ Cost) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β (regNonTreeLinkSet hNf Λ)
        (A.indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card * Real.exp (Cost - Gain) *
        ((M : ℝ) ^ (d * (d * 2))) ^ Fintype.card (Subtype (regNonTreeLinkSet hNf Λ)) := by
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK =
      Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2)) := ⟨_, rfl⟩
  have hCK0 : 0 ≤ CK := by rw [hCK]; positivity
  rw [← hCK]
  have hθ : 0 ≤ CK ^ (regActiveCoarseLinks Nc Λ).card * Real.exp (Cost - Gain) :=
    mul_nonneg (pow_nonneg hCK0 _) (Real.exp_pos _).le
  refine stepSetCondExpect_indicator_le_of_ball G R a β (regNonTreeLinkSet hNf Λ) hM hMε hA
    hθ Vc U c (fun u u' hu hu' ↦ ?_)
  obtain ⟨v₀, hg⟩ := hgain u hu
  have hc := hcost u' hu'
  -- the two patches agree outside the links based in the blocks of `Λ`
  have hagree : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ →
      patchLinks (regNonTreeLinkSet hNf Λ) u U e =
        patchLinks (regNonTreeLinkSet hNf Λ) u' U e := fun e he ↦ by
    have hnS : ¬ regNonTreeLinkSet hNf Λ e := fun hS ↦ he hS.2
    rw [patchLinks_of_neg _ u U hnS, patchLinks_of_neg _ u' U hnS]
  have hratio := regional_blockStepDensity_le G R hd hNf ha β Λ
    (patchLinks (regNonTreeLinkSet hNf Λ) u U) (patchLinks (regNonTreeLinkSet hNf Λ) u' U)
    Vc hagree v₀
  rw [← hCK] at hratio
  -- the exponent
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      stapledPathDeficit R (patchLinks (regNonTreeLinkSet hNf Λ) u' U) ℓ (Vc ℓ) := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      (stapledPathDeficit R (patchLinks (regNonTreeLinkSet hNf Λ) u U) ℓ (Vc ℓ) -
        stapledPathDeficit R (patchLinks (regNonTreeLinkSet hNf Λ) u U) ℓ (v₀ ℓ)) := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂ : ℝ, B₂ = ∑ p ∈ regCollarPlaquettes hNf Λ, ((d : ℝ) - charPlaq G R
      (plaquetteHolonomy4D (patchLinks (regNonTreeLinkSet hNf Λ) u' U) p)) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, B₁ = ∑ p ∈ regCollarPlaquettes hNf Λ, ((d : ℝ) - charPlaq G R
      (plaquetteHolonomy4D (patchLinks (regNonTreeLinkSet hNf Λ) u U) p)) := ⟨_, rfl⟩
  have e1 : ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      (stapledPathDeficit R (patchLinks (regNonTreeLinkSet hNf Λ) u' U) ℓ (Vc ℓ) -
        (stapledPathDeficit R (patchLinks (regNonTreeLinkSet hNf Λ) u U) ℓ (Vc ℓ) -
          stapledPathDeficit R (patchLinks (regNonTreeLinkSet hNf Λ) u U) ℓ (v₀ ℓ))) =
      A₂ - A₁ := by
    rw [Finset.sum_sub_distrib, hA₂, hA₁]
  have e2 : ∑ p ∈ regCollarPlaquettes hNf Λ,
      (((d : ℝ) - charPlaq G R
          (plaquetteHolonomy4D (patchLinks (regNonTreeLinkSet hNf Λ) u' U) p)) -
        ((d : ℝ) - charPlaq G R
          (plaquetteHolonomy4D (patchLinks (regNonTreeLinkSet hNf Λ) u U) p))) =
      B₂ - B₁ := by
    rw [Finset.sum_sub_distrib, hB₂, hB₁]
  rw [e1, e2] at hratio
  rw [← hB₁, ← hA₁] at hg
  rw [← hB₂, ← hA₂] at hc
  have hexp : a * (A₂ - A₁) + β * (B₂ - B₁) ≤ Cost - Gain := by
    have hrw : a * (A₂ - A₁) + β * (B₂ - B₁) = (β * B₂ + a * A₂) - (β * B₁ + a * A₁) := by
      ring
    rw [hrw]
    linarith
  have hwpos : 0 ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a
        (patchLinks (regNonTreeLinkSet hNf Λ) u' U) Vc *
      wilsonBoltzmann4D (charPlaq G R) β (patchLinks (regNonTreeLinkSet hNf Λ) u' U) :=
    (mul_pos (stapledBlockKer_pos G (continuous_charPlaq G R) a _ Vc)
      (wilsonBoltzmann4D_pos _ β _)).le
  exact hratio.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (pow_nonneg hCK0 _)) hwpos)

end

end Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
