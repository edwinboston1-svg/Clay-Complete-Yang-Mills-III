/-
  Aperanton/ColdBoxSectorMeans4D.lean -- THE SECTORS OF AN EXPECTATION, AT THE LEVEL OF THE MEASURE:
  THE MEAN OF AN OBSERVABLE IS THE SUM OF ITS SECTOR PARTS, AND THE DIFFERENCE BETWEEN A SECTOR MEAN
  AND THE MEAN IS A COVARIANCE WITH THE RATIOS OF THE TWISTS, EACH OF WHICH MAY BE CARRIED TO ANOTHER
  SHEET.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 79
  (staked alone, `4f6de8758b`, 2026-11-18 17:16 EST, before any line of this file), rows SM1 to
  SM6: rows L1 and L4 of its section 65, restaked as identities of Wilson's measure.

  For a compact group `G`, a continuous plaquette function `s`, a coupling `β`, a periodic
  lattice `N`, twists `τ : A → Fin 4 → G` over a finite commutative group and a character `ψ`:

      sectorRatio G s β τ ψ U = |A|⁻¹ Σ_a Re ψ(a) · twRatio s β (timeTwist 0 (τ a)) U.

   SM1  `sum_sectorRatio`: if `τ 0 = 1`, the sector weights sum to `1` at every configuration.
   SM2  `ymExpect4D_sectorRatio`: the mean of `sectorRatio ψ` is `sector ψ / Z`;
        `ymExpect4D_sectorRatio_eq_weight`: it is the weight of the sector.
   SM3  `ymExpect4D_eq_sum_sectorRatio_mul` (row L1): THE SECTORS OF AN EXPECTATION.
   SM4  `sectorPart_sub_eq_cov` (row L4): THE BETWEEN-SECTOR TERM IS A COVARIANCE WITH THE
        TWISTS; `sectorMean`, `sectorMean_sub`.
   SM5  `integral_twBoltzmann_mul_central`, `ymExpect4D_twRatio_mul_central`: THE SHEET MOVES;
        `ymExpect4D_twRatio_mul_step`: from the step `0 → 1` to the step `-1 → 0`.
   SM6  `abs_cov_le_sector_split`: THE COVARIANCE SPLIT, under positive sector weights (the form
        of `Aperanton.Weak.vacuum_cov_le` on Wilson's measure, through
        `Aperanton.mixture_cov_le`).

  Every statement is an identity of the measure, or the mixture inequality: `W = 0`.  What is
  claimed is the dictionary: "the sectors agree on a local field" is a clustering statement
  between the field and a far sheet.
  NOT proved here: that a sector mean is close to the mean, that a covariance with a sheet is
  small, or that a sector is pure, at any coupling.  The four-dimensional continuum gap is not
  proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ColdBoxCompanionSpecs4D
import Aperanton.LatticeSchwingerO4

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.ColdBoxSectorMeans4D

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D Aperanton.SectorPurity

noncomputable section

section Means

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {A : Type*} [AddCommGroup A] [Fintype A]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The weight function of the sector of the character `ψ`: the `ψ`-transform of the ratios of
the twisted weights to the weight. -/
def sectorRatio (s : G → ℝ) (β : ℝ) (τ : A → Fin 4 → G) (ψ : AddChar A ℂ)
    (U : Link4D N → G) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (ψ a).re * twRatio s β (timeTwist 0 (τ a)) U

/-- The ratio of the trivial twist is `1`. -/
lemma twRatio_timeTwist_one (s : G → ℝ) (β : ℝ) (U : Link4D N → G) :
    twRatio s β (timeTwist 0 (1 : Fin 4 → G)) U = 1 := by
  unfold twRatio
  have h : ∀ p : Plaquette4D N,
      s (timeTwist 0 (1 : Fin 4 → G) p * plaquetteHolonomy4D U p) -
        s (plaquetteHolonomy4D U p) = 0 := by
    intro p
    rw [timeTwist_one, one_mul, sub_self]
  simp only [h, Finset.sum_const_zero, mul_zero, Real.exp_zero]

lemma continuous_sectorRatio {s : G → ℝ} (hs : Continuous s) (β : ℝ) (τ : A → Fin 4 → G)
    (ψ : AddChar A ℂ) : Continuous (sectorRatio G s β τ ψ : (Link4D N → G) → ℝ) := by
  have h : (sectorRatio G s β τ ψ : (Link4D N → G) → ℝ) = fun U ↦
      (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (ψ a).re * twRatio s β (timeTwist 0 (τ a)) U := rfl
  rw [h]
  exact continuous_const.mul (continuous_finsetSum _ fun a _ ↦
    continuous_const.mul (continuous_twRatio G hs β _))

/-! ## SM1. The sector weights sum to one at every configuration -/

/-- **SM1, THE SECTOR WEIGHTS SUM TO ONE AT EVERY CONFIGURATION.** -/
theorem sum_sectorRatio (s : G → ℝ) (β : ℝ) {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1)
    (U : Link4D N → G) : ∑ ψ : AddChar A ℂ, sectorRatio G s β τ ψ U = 1 := by
  classical
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hre : ∀ a : A,
      ∑ ψ : AddChar A ℂ, (ψ a).re = if a = 0 then (Fintype.card A : ℝ) else 0 := by
    intro a
    have h := congrArg Complex.re (AddChar.sum_apply_eq_ite a)
    rw [Complex.re_sum] at h
    rw [h]
    split_ifs <;> simp
  unfold sectorRatio
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.sum_mul, hre, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [hτ0, twRatio_timeTwist_one, mul_one, inv_mul_cancel₀ hcard]

/-! ## Linearity of the expectation -/

/-- The expectation of a finite combination of continuous functions: the library's finite
additivity (`Peristrophe.ymExpect4D_sum`) with its rule for a constant factor
(`WilsonTimeSymmetries4D.ymExpect4D_const_mul`); no integral is taken here. -/
lemma ymExpect4D_linear_comb {s : G → ℝ} (hs : Continuous s) (β : ℝ) {ι : Type*}
    (t : Finset ι) (c : ι → ℝ) (F : ι → (Link4D N → G) → ℝ)
    (hF : ∀ i ∈ t, Continuous (F i)) :
    ymExpect4D G s β N (fun U ↦ ∑ i ∈ t, c i * F i U) =
      ∑ i ∈ t, c i * ymExpect4D G s β N (F i) := by
  have h := Aperanton.Peristrophe.ymExpect4D_sum (G := G) (N := N) hs β t
    (fun i U ↦ c i * F i U) (fun i hi ↦ continuous_const.mul (hF i hi))
  exact h.trans (Finset.sum_congr rfl fun i _ ↦
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (c i) (F i))

/-! ## SM2. The mean of the weight function of a sector is the weight of the sector -/

/-- The mean of the weight function of a sector, as the transform of the means of the ratios. -/
lemma ymExpect4D_sectorRatio_eq_sum {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (τ : A → Fin 4 → G) (ψ : AddChar A ℂ) :
    ymExpect4D G s β N (sectorRatio G s β τ ψ) =
      (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (ψ a).re *
        ymExpect4D G s β N (twRatio s β (timeTwist 0 (τ a))) := by
  have hlin := ymExpect4D_linear_comb G (N := N) hs β (Finset.univ : Finset A)
    (fun a : A ↦ (Fintype.card A : ℝ)⁻¹ * (ψ a).re)
    (fun a : A ↦ twRatio s β (timeTwist 0 (τ a)))
    (fun a _ ↦ continuous_twRatio G hs β _)
  have hfun : (sectorRatio G s β τ ψ : (Link4D N → G) → ℝ) = fun U ↦
      ∑ a : A, (Fintype.card A : ℝ)⁻¹ * (ψ a).re * twRatio s β (timeTwist 0 (τ a)) U := by
    funext U
    unfold sectorRatio
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hfun, hlin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- **SM2**: the mean of the weight function of a sector is the sector over the partition
function. -/
theorem ymExpect4D_sectorRatio {s : G → ℝ} (hs : Continuous s) (β : ℝ) (τ : A → Fin 4 → G)
    (ψ : AddChar A ℂ) :
    ymExpect4D G s β N (sectorRatio G s β τ ψ) =
      sector G s β N τ ψ / wilsonPartition4D G s β N := by
  rw [ymExpect4D_sectorRatio_eq_sum G hs β τ ψ]
  unfold sector
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ymExpect4D_twRatio]
  unfold Zt
  ring

/-- **SM2**: the mean of the weight function of a sector is the weight of the sector, in the
vocabulary of `SectorPurityOptions`. -/
theorem ymExpect4D_sectorRatio_eq_weight {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1) (ψ : AddChar A ℂ) :
    ymExpect4D G s β N (sectorRatio G s β τ ψ) =
      weight (fun χ : AddChar A ℂ ↦ sector G s β N τ χ) ψ := by
  rw [ymExpect4D_sectorRatio G hs β τ ψ]
  unfold weight
  rw [sum_sector G s β N τ hτ0]

/-! ## SM3. The sectors of an expectation -/

/-- **SM3 (row L1), THE SECTORS OF AN EXPECTATION.** The mean of a continuous observable is the
sum over the sectors of the means of the observable times the weight function of the sector. -/
theorem ymExpect4D_eq_sum_sectorRatio_mul {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1) {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    ymExpect4D G s β N F =
      ∑ ψ : AddChar A ℂ, ymExpect4D G s β N (fun U ↦ sectorRatio G s β τ ψ U * F U) := by
  have hlin := ymExpect4D_linear_comb G (N := N) hs β (Finset.univ : Finset (AddChar A ℂ))
    (fun _ ↦ (1 : ℝ)) (fun ψ U ↦ sectorRatio G s β τ ψ U * F U)
    (fun ψ _ ↦ (continuous_sectorRatio G hs β τ ψ).mul hF)
  have hfun : F = fun U : Link4D N → G ↦
      ∑ ψ : AddChar A ℂ, (1 : ℝ) * (sectorRatio G s β τ ψ U * F U) := by
    funext U
    simp only [one_mul]
    rw [← Finset.sum_mul, sum_sectorRatio G s β hτ0 U, one_mul]
  have h1 : ymExpect4D G s β N F = ymExpect4D G s β N (fun U : Link4D N → G ↦
      ∑ ψ : AddChar A ℂ, (1 : ℝ) * (sectorRatio G s β τ ψ U * F U)) :=
    congrArg (ymExpect4D G s β N) hfun
  rw [h1, hlin]
  exact Finset.sum_congr rfl fun ψ _ ↦ one_mul _

/-! ## SM4. The between-sector term is a covariance with the twists -/

/-- The sector part of an observable, as the transform of its twisted means. -/
lemma ymExpect4D_sectorRatio_mul {s : G → ℝ} (hs : Continuous s) (β : ℝ) (τ : A → Fin 4 → G)
    (ψ : AddChar A ℂ) {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    ymExpect4D G s β N (fun U ↦ sectorRatio G s β τ ψ U * F U) =
      (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (ψ a).re *
        ymExpect4D G s β N (fun U ↦ twRatio s β (timeTwist 0 (τ a)) U * F U) := by
  have hlin := ymExpect4D_linear_comb G (N := N) hs β (Finset.univ : Finset A)
    (fun a : A ↦ (Fintype.card A : ℝ)⁻¹ * (ψ a).re)
    (fun a U ↦ twRatio s β (timeTwist 0 (τ a)) U * F U)
    (fun a _ ↦ (continuous_twRatio G hs β _).mul hF)
  have hfun : (fun U : Link4D N → G ↦ sectorRatio G s β τ ψ U * F U) = fun U ↦
      ∑ a : A, (Fintype.card A : ℝ)⁻¹ * (ψ a).re *
        (twRatio s β (timeTwist 0 (τ a)) U * F U) := by
    funext U
    unfold sectorRatio
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hfun, hlin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- **SM4 (row L4), THE BETWEEN-SECTOR TERM IS A COVARIANCE WITH THE TWISTS.** The sector part
of an observable less the weight of the sector times its mean is the transform of the
covariances of the observable with the ratios of the twists. -/
theorem sectorPart_sub_eq_cov {s : G → ℝ} (hs : Continuous s) (β : ℝ) (τ : A → Fin 4 → G)
    (ψ : AddChar A ℂ) {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    ymExpect4D G s β N (fun U ↦ sectorRatio G s β τ ψ U * F U) -
        ymExpect4D G s β N (sectorRatio G s β τ ψ) * ymExpect4D G s β N F =
      (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (ψ a).re *
        (ymExpect4D G s β N (fun U ↦ twRatio s β (timeTwist 0 (τ a)) U * F U) -
          ymExpect4D G s β N (twRatio s β (timeTwist 0 (τ a))) * ymExpect4D G s β N F) := by
  have hsum : ∑ a : A, (ψ a).re *
        (ymExpect4D G s β N (fun U ↦ twRatio s β (timeTwist 0 (τ a)) U * F U) -
          ymExpect4D G s β N (twRatio s β (timeTwist 0 (τ a))) * ymExpect4D G s β N F) =
      (∑ a : A, (ψ a).re *
          ymExpect4D G s β N (fun U ↦ twRatio s β (timeTwist 0 (τ a)) U * F U)) -
        (∑ a : A, (ψ a).re * ymExpect4D G s β N (twRatio s β (timeTwist 0 (τ a)))) *
          ymExpect4D G s β N F := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [ymExpect4D_sectorRatio_mul G hs β τ ψ hF, ymExpect4D_sectorRatio_eq_sum G hs β τ ψ, hsum]
  ring

/-- The mean of an observable in the sector of the character `ψ`. -/
def sectorMean (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G)
    (ψ : AddChar A ℂ) (F : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (fun U ↦ sectorRatio G s β τ ψ U * F U) /
    ymExpect4D G s β N (sectorRatio G s β τ ψ)

/-- **SM4**: for a sector of nonzero weight, the mean in the sector less the mean is the
between-sector term over the weight. -/
theorem sectorMean_sub (s : G → ℝ) (β : ℝ) (τ : A → Fin 4 → G) (ψ : AddChar A ℂ)
    (hw : ymExpect4D G s β N (sectorRatio G s β τ ψ) ≠ 0) (F : (Link4D N → G) → ℝ) :
    sectorMean G s β N τ ψ F - ymExpect4D G s β N F =
      (ymExpect4D G s β N (fun U ↦ sectorRatio G s β τ ψ U * F U) -
        ymExpect4D G s β N (sectorRatio G s β τ ψ) * ymExpect4D G s β N F) /
        ymExpect4D G s β N (sectorRatio G s β τ ψ) := by
  unfold sectorMean
  rw [eq_div_iff hw, sub_mul, div_mul_cancel₀ _ hw]
  ring

/-! ## SM5. The sheet moves -/

/-- **SM5, THE SHEET MOVES** (the coboundary law with an observable): a central link field that
the observable does not see carries the twist to its product with the holonomy of the field. -/
theorem integral_twBoltzmann_mul_central {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (ζ : Plaquette4D N → G) (m : Link4D N → G) (hm : ∀ e, m e ∈ Subgroup.center G)
    {F : (Link4D N → G) → ℝ} (hFc : Continuous F) (hF : ∀ U, F (m * U) = F U) :
    (∫ U : Link4D N → G, twBoltzmann s β ζ U * F U ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G, twBoltzmann s β (fun p ↦ ζ p * plaquetteHolonomy4D m p) U * F U
        ∂(linkHaar4D G N) := by
  have hmp := measurePreserving_link_mul G (N := N) m
  have hmap := integral_map (μ := linkHaar4D G N) hmp.measurable.aemeasurable
    (f := fun U : Link4D N → G ↦ twBoltzmann s β ζ U * F U)
    (by rw [hmp.map_eq]
        exact ((continuous_twBoltzmann G hs β ζ).mul hFc).aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  simp_rw [twBoltzmann_central_mul s β ζ m _ hm, hF] at hmap
  exact hmap

/-- The mean of a ratio times an observable is the twisted integral over the partition
function. -/
lemma ymExpect4D_twRatio_mul {s : G → ℝ} (β : ℝ) (ζ : Plaquette4D N → G)
    (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ twRatio s β ζ U * F U) =
      (∫ U : Link4D N → G, twBoltzmann s β ζ U * F U ∂(linkHaar4D G N)) /
        wilsonPartition4D G s β N := by
  change (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (twRatio s β ζ U * F U)
      ∂(linkHaar4D G N)) / wilsonPartition4D G s β N = _
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change wilsonBoltzmann4D s β U * (twRatio s β ζ U * F U) = twBoltzmann s β ζ U * F U
  rw [twBoltzmann_eq_mul_twRatio, mul_assoc]

/-- **SM5**, for the means. -/
theorem ymExpect4D_twRatio_mul_central {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (ζ : Plaquette4D N → G) (m : Link4D N → G) (hm : ∀ e, m e ∈ Subgroup.center G)
    {F : (Link4D N → G) → ℝ} (hFc : Continuous F) (hF : ∀ U, F (m * U) = F U) :
    ymExpect4D G s β N (fun U ↦ twRatio s β ζ U * F U) =
      ymExpect4D G s β N
        (fun U ↦ twRatio s β (fun p ↦ ζ p * plaquetteHolonomy4D m p) U * F U) := by
  rw [ymExpect4D_twRatio_mul G β ζ F,
    ymExpect4D_twRatio_mul G β (fun p ↦ ζ p * plaquetteHolonomy4D m p) F,
    integral_twBoltzmann_mul_central G hs β ζ m hm hFc hF]

/-- **SM5, the step**: for an observable that does not see the slice field of a central `w`,
the twist of the step `0 → 1` and the twist of the step `-1 → 0` have the same mean against
the observable. -/
theorem ymExpect4D_twRatio_mul_step {s : G → ℝ} (hs : Continuous s) (β : ℝ) (w : Fin 4 → G)
    (hw : ∀ ν, w ν ∈ Subgroup.center G) {F : (Link4D N → G) → ℝ} (hFc : Continuous F)
    (hF : ∀ U : Link4D N → G, F (sliceField w * U) = F U) :
    ymExpect4D G s β N (fun U ↦ twRatio s β (timeTwist 0 w) U * F U) =
      ymExpect4D G s β N (fun U ↦ twRatio s β (timeTwist (-1) w) U * F U) := by
  have hm : ∀ e : Link4D N, sliceField w e ∈ Subgroup.center G :=
    fun e ↦ sliceField_mem_center hw e
  have hζ : (fun p : Plaquette4D N ↦ timeTwist 0 w p * plaquetteHolonomy4D (sliceField w) p) =
      timeTwist (-1) w := by
    funext p
    rw [plaquetteHolonomy4D_sliceField w hw p]
    have hc := central_comm (timeTwist_mem_center (N := N) 0 hw p) (timeTwist (-1) w p)
    calc timeTwist 0 w p * (timeTwist (-1) w p * (timeTwist 0 w p)⁻¹)
        = (timeTwist 0 w p * timeTwist (-1) w p) * (timeTwist 0 w p)⁻¹ := by group
      _ = (timeTwist (-1) w p * timeTwist 0 w p) * (timeTwist 0 w p)⁻¹ := by rw [hc]
      _ = timeTwist (-1) w p := by group
  rw [ymExpect4D_twRatio_mul_central G hs β (timeTwist 0 w) (sliceField w) hm hFc hF, hζ]

/-! ## SM6. The covariance split -/

/-- **SM6, THE COVARIANCE SPLIT.** If every sector has positive weight, the covariance of two
continuous observables is at most the weighted sum of their covariances in the sectors plus the
between-sector term. -/
theorem abs_cov_le_sector_split {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1)
    (hpos : ∀ ψ : AddChar A ℂ, 0 < ymExpect4D G s β N (sectorRatio G s β τ ψ))
    {F H : (Link4D N → G) → ℝ} (hF : Continuous F) (hH : Continuous H) :
    |ymExpect4D G s β N (fun U ↦ F U * H U) -
        ymExpect4D G s β N F * ymExpect4D G s β N H| ≤
      ∑ ψ : AddChar A ℂ, ymExpect4D G s β N (sectorRatio G s β τ ψ) *
          |sectorMean G s β N τ ψ (fun U ↦ F U * H U) -
            sectorMean G s β N τ ψ F * sectorMean G s β N τ ψ H| +
        ∑ ψ : AddChar A ℂ, ymExpect4D G s β N (sectorRatio G s β τ ψ) *
          (|sectorMean G s β N τ ψ F - ymExpect4D G s β N F| *
            |sectorMean G s β N τ ψ H - ymExpect4D G s β N H|) := by
  have hmix : ∀ {K : (Link4D N → G) → ℝ}, Continuous K →
      ∑ ψ : AddChar A ℂ, ymExpect4D G s β N (sectorRatio G s β τ ψ) *
        sectorMean G s β N τ ψ K = ymExpect4D G s β N K := by
    intro K hK
    rw [ymExpect4D_eq_sum_sectorRatio_mul G hs β hτ0 hK]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    have hw := (hpos ψ).ne'
    unfold sectorMean
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hw]
  have hsum1 : ∑ ψ : AddChar A ℂ, ymExpect4D G s β N (sectorRatio G s β τ ψ) = 1 := by
    have h1 := ymExpect4D_eq_sum_sectorRatio_mul G (N := N) (A := A) hs β hτ0
      (F := fun _ ↦ (1 : ℝ)) continuous_const
    rw [ymExpect4D_one G hs β N] at h1
    simp only [mul_one] at h1
    exact h1.symm
  have h := Aperanton.mixture_cov_le
    (fun ψ : AddChar A ℂ ↦ ymExpect4D G s β N (sectorRatio G s β τ ψ))
    (fun ψ ↦ sectorMean G s β N τ ψ F) (fun ψ ↦ sectorMean G s β N τ ψ H)
    (fun ψ ↦ sectorMean G s β N τ ψ (fun U ↦ F U * H U))
    (fun ψ ↦ (hpos ψ).le) hsum1
  have hFH : Continuous (fun U : Link4D N → G ↦ F U * H U) := hF.mul hH
  rw [hmix hFH, hmix hF, hmix hH] at h
  exact h

end Means

/-! ## SU(2) -/

section SU2

/-- For SU(2) with its eight twists the weight function of the sector of the trivial character
has a positive mean on every lattice, at every coupling. -/
theorem su2_ymExpect4D_sectorRatio_zero_pos (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    0 < ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (sectorRatio SU2Group (charPlaq SU2Group su2FundRep) β su2Twist
        (0 : AddChar SU2Twists ℂ)) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  rw [ymExpect4D_sectorRatio SU2Group hs β su2Twist 0]
  exact div_pos (sector_zero_pos SU2Group hs β N su2Twist)
    (wilsonPartition4D_pos SU2Group hs β N)

end SU2

end

end Aperanton.ColdBoxSectorMeans4D

#print axioms Aperanton.ColdBoxSectorMeans4D.sum_sectorRatio
#print axioms Aperanton.ColdBoxSectorMeans4D.ymExpect4D_sectorRatio
#print axioms Aperanton.ColdBoxSectorMeans4D.ymExpect4D_sectorRatio_eq_weight
#print axioms Aperanton.ColdBoxSectorMeans4D.ymExpect4D_eq_sum_sectorRatio_mul
#print axioms Aperanton.ColdBoxSectorMeans4D.sectorPart_sub_eq_cov
#print axioms Aperanton.ColdBoxSectorMeans4D.sectorMean_sub
#print axioms Aperanton.ColdBoxSectorMeans4D.integral_twBoltzmann_mul_central
#print axioms Aperanton.ColdBoxSectorMeans4D.ymExpect4D_twRatio_mul_central
#print axioms Aperanton.ColdBoxSectorMeans4D.ymExpect4D_twRatio_mul_step
#print axioms Aperanton.ColdBoxSectorMeans4D.abs_cov_le_sector_split
#print axioms Aperanton.ColdBoxSectorMeans4D.su2_ymExpect4D_sectorRatio_zero_pos
