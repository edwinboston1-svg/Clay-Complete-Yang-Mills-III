import Aperanton.TheTurnOfABlockAndTheRoughPlacesOfALevelUnderCostsOfAnyCoefficient4D
import Aperanton.NormaliserOfAStepWithACostIsHarmlessInTheClassOfALevelAndInItsChartModulus4D
import Aperanton.OneRungFourPointRatioEnlargement4D

/- Candidate addition against III 23bedc242f. Not compiled.
   The geometric energy saving is a separate paper result. -/
set_option autoImplicit false
namespace Aperanton.LocalPlaquetteComparison4D
open MeasureTheory Finset Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist_self)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks patchLinks_of_pos)
open Aperanton.OneRungFourPointRatioEnlargement4D (integral_patchLinks_union_eq continuous_patchLinks_pair)
open Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D
open Aperanton.MomentsOfTheAnnulusMeanFromTheMixingOfEveryStepOfALadderWithAnyLinkKernels4D
  (ladMean_mul_ladStep_eq_ladBack continuous_ladBack)
open Aperanton.TurnOfABlockAndRoughPlacesUnderCostsOfAnyCoefficient4D
open Aperanton.BlockStepsWithAnyAverageOverWeightedPathsOfLinksAndTheirFreeEnergies4D
  (PathAverage pathMean)
open Aperanton.IndependentLinksWithLocalCostsOfRoughLinksFadeExponentiallyAtAnyOutside4D
open Aperanton.FreeEnergyOfLinksWithLocalCostsReadsFarDataThroughTheCollarsBetween4D
open Aperanton.NormaliserOfAStepWithACostOfRoughPlaquettesReadsFarDataThroughCleanWalls4D
open Aperanton.NormaliserOfAStepWithACostIsHarmlessInTheClassOfALevelAndInItsChartModulus4D
noncomputable section

theorem turn_floor {q a : ℝ}
    (h : Real.exp (-(16 * |a| * 2)) * (1 - q) ≤ q) :
    1 / (1 + Real.exp (32 * |a|)) ≤ q := by
  have e : 16 * |a| * 2 = 32 * |a| := by ring
  rw [e, Real.exp_neg, mul_comm _ (1 - q), ← div_eq_mul_inv] at h
  have h' := (div_le_iff₀ (Real.exp_pos _)).mp h
  rw [div_le_iff₀ (by positivity : 0 < 1 + Real.exp (32 * |a|))]
  linarith

/-- Uniform error of the smooth Wilson approximation, including the transition zone. -/
theorem smooth_wilson {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    x - 2 * t ≤ t * powerCharge t 1 x ∧ t * powerCharge t 1 x ≤ x := by
  have he : t * powerCharge t 1 x = Real.smoothTransition (x / t - 1) * x := by
    unfold powerCharge
    rw [pow_one]
    field_simp <;> ring
  constructor
  · by_cases h : 2 * t ≤ x
    · have hx1 : 1 ≤ x / t - 1 := by linarith [(le_div_iff₀ ht).2 h]
      rw [he, Real.smoothTransition.one_of_one_le hx1, one_mul]
      linarith
    · rw [he]
      exact le_trans (by linarith : x - 2 * t ≤ 0)
        (mul_nonneg (Real.smoothTransition.nonneg _) hx)
  · rw [he]
    exact mul_le_of_le_one_left hx (Real.smoothTransition.le_one _)

/-- A Wilson comparison survives smoothing on the terms that can change. -/
theorem smooth_patch_gap {ι : Type*} (S : Finset ι) {t d : ℝ} (ht : 0 < t)
    (x y : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i) (hy : ∀ i ∈ S, 0 ≤ y i)
    (hdrop : (∑ i ∈ S, y i) + d ≤ ∑ i ∈ S, x i) :
    (∑ i ∈ S, t * powerCharge t 1 (y i)) + (d - S.card * (2 * t)) ≤
      ∑ i ∈ S, t * powerCharge t 1 (x i) := by
  have hl : (∑ i ∈ S, (x i - 2 * t)) ≤ ∑ i ∈ S, t * powerCharge t 1 (x i) :=
    Finset.sum_le_sum fun i hi ↦ (smooth_wilson ht (hx i hi)).1
  have hu : (∑ i ∈ S, t * powerCharge t 1 (y i)) ≤ ∑ i ∈ S, y i :=
    Finset.sum_le_sum fun i hi ↦ (smooth_wilson ht (hy i hi)).2
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hl
  linarith

section Fibre
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {W g : X → ℝ} {v C : ℝ}

/-- No choice of a measurable family of good sets is required. -/
theorem fibre_le (hi : Integrable W μ) (hi' : Integrable (fun x ↦ W x * g x) μ)
    (hW : ∀ x, 0 ≤ W x) (hg : ∀ x, g x ≤ 1) (hv : 0 < v) (hC : 0 ≤ C)
    (hcomp : ∀ x, g x ≠ 0 → ∃ A : Set X, MeasurableSet A ∧ v ≤ μ.real A ∧
      ∀ y ∈ A, W x ≤ C * W y) :
    (∫ x, W x * g x ∂μ) ≤ C / v * ∫ x, W x ∂μ := by
  have hI : 0 ≤ ∫ x, W x ∂μ := integral_nonneg hW
  calc
    _ ≤ ∫ _x, C / v * (∫ y, W y ∂μ) ∂μ := by
      refine integral_mono hi' (integrable_const _) fun x ↦ ?_
      by_cases hx : g x = 0
      · rw [hx, mul_zero]
        exact mul_nonneg (div_nonneg hC hv.le) hI
      obtain ⟨A, hA, hm, hc⟩ := hcomp x hx
      refine (mul_le_of_le_one_right (hW x) (hg x)).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hv]
      calc
        W x * v ≤ W x * μ.real A := mul_le_mul_of_nonneg_left hm (hW x)
        _ = ∫ _y in A, W x ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in A, C * W y ∂μ :=
          setIntegral_mono_on (integrable_const _).integrableOn (hi.const_mul C).integrableOn hA hc
        _ ≤ ∫ y, C * W y ∂μ := setIntegral_le_integral (hi.const_mul C)
          (Eventually.of_forall fun y ↦ mul_nonneg hC (hW y))
        _ = _ := integral_const_mul _ _
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

/-- Convert a local log oscillation and an energy drop into the comparison factor. -/
theorem density_ratio {b b' E E' A lam d : ℝ} (hb : 0 ≤ b')
    (hr : b ≤ Real.exp A * b') (hlam : 0 ≤ lam) (hd : E' + d ≤ E) :
    b * Real.exp (-(lam * E)) ≤ Real.exp (A - lam * d) * (b' * Real.exp (-(lam * E'))) := by
  refine (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans ?_
  rw [mul_comm (Real.exp A), mul_assoc, ← Real.exp_add, mul_left_comm (Real.exp (A - lam * d)),
    ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hd hlam])) hb
end Fibre

/-- Count only changed coordinates in the product kernel. -/
theorem prod_ratio_on {ι : Type*} [Fintype ι] (I : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) {A : ℝ} (hon : ∀ i ∈ I, f i ≤ Real.exp A * g i)
    (hoff : ∀ i ∉ I, f i = g i) :
    (∏ i, f i) ≤ Real.exp (I.card * A) * ∏ i, g i := by
  classical
  calc
    _ ≤ ∏ i, (Real.exp (if i ∈ I then A else 0) * g i) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ hf i) fun i _ ↦ ?_
      by_cases hi : i ∈ I
      · rw [if_pos hi]
        exact hon i hi
      · rw [if_neg hi, Real.exp_zero, one_mul, hoff i hi]
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_filter]
      have he : (Finset.univ.filter fun i ↦ i ∈ I) = I := by ext i; simp
      rw [he, Finset.sum_const, nsmul_eq_mul]

section Patch
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Patchwise nonpositivity passes to the full product. -/
theorem integral_nonpos_from_patch (S : Link4D N → Prop) [DecidablePred S]
    {f : (Link4D N → G) → ℝ} (hf : Continuous f)
    (h : ∀ V, (∫ u : Subtype S → G, f (patchLinks S u V)
      ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) ≤ 0) :
    (∫ V, f V ∂(linkHaar4D G N)) ≤ 0 := by
  let T : Link4D N → Prop := fun i ↦ ¬ S i
  letI : DecidablePred T := fun i ↦ inferInstanceAs (Decidable (¬ S i))
  let P : Link4D N → Prop := fun i ↦ S i ∨ T i
  letI : DecidablePred P := fun i ↦ inferInstanceAs (Decidable (S i ∨ T i))
  have hp : ∀ i, P i := fun i ↦ Classical.em (S i)
  let e : Subtype P ≃ Link4D N := Equiv.subtypeUnivEquiv hp
  have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Link4D N ↦ probHaar G) e
  let U : Link4D N → G := fun _ ↦ 1
  have he : ∀ u : Subtype P → G, patchLinks P u U =
      MeasurableEquiv.piCongrLeft (fun _ : Link4D N ↦ G) e u := by
    intro u
    funext i
    rw [patchLinks_of_pos P u U (hp i)]
    change u ⟨i, hp i⟩ = Equiv.piCongrLeft (fun _ : Link4D N ↦ G) e u (e ⟨i, hp i⟩)
    rw [Equiv.piCongrLeft_apply_apply]
  unfold linkHaar4D
  rw [← hmp.integral_comp' f]
  calc
    _ = ∫ u : Subtype P → G, f (patchLinks P u U)
        ∂(Measure.pi fun _ : Subtype P ↦ probHaar G) := by
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [he u]
    _ ≤ 0 := by
      refine le_trans (integral_patchLinks_union_eq G S T (fun _ hi hn ↦ hn hi) hf U).le ?_
      exact integral_nonpos fun u ↦ h (patchLinks T u U)

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}

/-- Use on the costed ladder itself. C is a ratio on a single patch including the cost. -/
theorem ladBack_local_le (hKr : LadderLaws G Nc Kr Rd) {j : ℕ}
    (U : Link4D (scaleBox4D (j + 1) Nc) → G)
    (S : Link4D (scaleBox4D j Nc) → Prop) [DecidablePred S]
    {g : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hg : Continuous g) (hg1 : ∀ V, g V ≤ 1)
    {C v : ℝ} (hC : 0 ≤ C) (hv : 0 < v)
    (hcomp : ∀ V (u : Subtype S → G), g (patchLinks S u V) ≠ 0 →
      ∃ A : Set (Subtype S → G), MeasurableSet A ∧
        v ≤ (Measure.pi fun _ : Subtype S ↦ probHaar G).real A ∧
        ∀ y ∈ A, facKer G (Kr.ker j) (Kr.cost j) U (patchLinks S u V) ≤
          C * facKer G (Kr.ker j) (Kr.cost j) U (patchLinks S y V)) :
    ladBack Nc Kr j g U ≤ C / v := by
  let W := facKer G (Kr.ker j) (Kr.cost j) U
  have hw : Continuous W := ((hKr.step j).continuous_facKer (hKr.cost_cont j)
    (hKr.cost_pos j)).comp (continuous_const.prodMk continuous_id)
  have hw0 : ∀ V, 0 ≤ W V := fun V ↦
    ((hKr.step j).facKer_pos (hKr.cost_cont j) (hKr.cost_pos j) U V).le
  have hw1 : (∫ V, W V ∂(linkHaar4D G (scaleBox4D j Nc))) = 1 :=
    (hKr.step j).integral_facKer (hKr.cost_cont j) (hKr.cost_pos j) U
  have h := integral_nonpos_from_patch S ((hw.mul hg).sub (continuous_const.mul hw :
      Continuous fun V ↦ C / v * W V)) (by
    intro V
    have hp : Continuous fun u : Subtype S → G ↦ patchLinks S u V :=
      (continuous_patchLinks_pair G S).comp ((continuous_const (y := V)).prodMk continuous_id)
    let μ := Measure.pi fun _ : Subtype S ↦ probHaar G
    have hi : Integrable (fun u ↦ W (patchLinks S u V)) μ :=
      (hw.comp hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi' : Integrable (fun u ↦ W (patchLinks S u V) * g (patchLinks S u V)) μ :=
      ((hw.mul hg).comp hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ u, W (patchLinks S u V) * g (patchLinks S u V) - C / v * W (patchLinks S u V) ∂μ) ≤ 0
    rw [integral_sub hi' (hi.const_mul _), integral_const_mul, sub_nonpos]
    exact fibre_le (g := fun u ↦ g (patchLinks S u V)) hi hi' (fun _ ↦ hw0 _)
      (fun _ ↦ hg1 _) hv hC (hcomp V))
  rw [integral_sub (integrable_continuous_linkHaar4D G (hw.mul hg))
    ((integrable_continuous_linkHaar4D G hw).const_mul _), integral_const_mul, hw1,
    mul_one, sub_nonpos] at h
  exact h

theorem weighted_of_local {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (hKr : LadderLaws G Nc Kr Rd) {r j : ℕ} (hj : j < r)
    {g : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hg : Continuous g)
    {ε : ℝ} (hb : ∀ U, ladBack Nc Kr j g U ≤ ε)
    {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (h0 : ∀ U, 0 ≤ H U) :
    ladMean s β Nc Kr r j (fun V ↦ g V * ladBlock s β Nc Kr r H j V) ≤
      ε * ymExpect4D G s β (scaleBox4D r Nc) H := by
  have hc := continuous_ladBlock hs β Nc hKr r hH (j + 1) hj
  have hn := ladBlock_nonneg hs β hKr h0 (r - (j + 1)) (j + 1) (by omega)
  rw [ladBlock_step s β Nc Kr hj H, ladMean_mul_ladStep_eq_ladBack hs β Nc hKr hj hg hc]
  refine le_trans (ladMean_mono hs β Nc hKr r (j + 1) ((continuous_ladBack Nc hKr j hg).mul hc)
    ((continuous_const (y := ε)).mul hc) fun U ↦ mul_le_mul_of_nonneg_right (hb U) (hn U)) ?_
  rw [ladMean_const_mul, ladMean_ladBlock_eq hs β hKr hH (r - (j + 1)) (j + 1) (by omega)]
end Patch

section Charge
variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
  {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  [StarModule ℝ M] [FiniteDimensional ℝ M] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] {φ : M →L[ℝ] ℝ} {ρ : G →* M}

/-- Use the same three-ball data as root 2903, with coinciding centres.
    charged_le needs an extra smallness inequality beyond WallNumbers.small. -/
theorem charged_plaquette {a lam t Q r η δ : ℝ} {K m' n' R' n : ℕ} {χ : ℝ → ℝ}
    (hw : WallNumbers φ ρ a lam t Q r η δ K m' n' R')
    (h : TraceNorm φ ρ) (hχ : ChargeShape φ ρ χ t Q)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (hn : 1 ≤ n)
    (hg : (2 * K) ^ (n - 1) * (12 * (8 * n + 5) ^ 4) < (2 * K + 1) ^ (n - 1))
    (p : Plaquette4D Nc) (U : Link4D Nf → G)
    (hflat : ∀ w, NearThree p.1 p.1 p.1 (4 * n + 2) w → LocallyFlat ρ U η w)
    (hs : 3 * (2 : ℝ) ^ ((linkDegree + 1) * (threeLinks p.1 p.1 p.1).card) *
      (2 ^ (linkDegree + 1) * δ) ≤ 1 / 2) (d : ℝ) :
    let μ := costLaw (stepLaws Nc a φ ρ (matField ρ U)) (termCosts (plaqCost φ ρ lam χ))
    μ.real {V | d ≤ χ (trDef φ ρ (plaquetteHolonomy4D V p))} ≤
      2 * Real.exp (-(lam * d)) * μ.real Set.univ := by
  have hQ : 0 ≤ Q := (hχ.nonneg _).trans (hχ.le 1)
  have hL := rareLaw_three (n := n) hw h hχ hNf hflat
  have hR := rareRough_three hw h.unitary hQ (m := 1) le_rfl hn hg p.1 p.1 p.1
    (pathMean (Nc := Nc) 1 (matField ρ U))
  have ht : ∃ i ∈ plaqReads p, i ∈ threeLinks p.1 p.1 p.1 := by
    refine ⟨(p.1, p.2.1.1), mem_plaqReads.2 ⟨0, rfl⟩, mem_threeLinks.2 (Or.inl ?_)⟩
    rw [siteInfDist_self]
    exact Nat.zero_le _
  have hch := hR.charged_le hL hs ht (Real.exp_pos (-(lam * d))).le
  have := hL.prob
  haveI : IsFiniteMeasure (costLaw (stepLaws Nc a φ ρ (matField ρ U))
      (termCosts (plaqCost φ ρ lam χ))) := hL.costs.isFiniteMeasure
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hch
  intro V hV
  change Real.exp (-(lam * plaqCharge φ χ p (fun ℓ ↦ ρ (V ℓ)))) ≤ Real.exp (-(lam * d))
  rw [plaqCharge_group h.unitary.inv]
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hV hw.cost_nonneg))
end Charge

#print axioms turn_floor
#print axioms smooth_wilson
#print axioms smooth_patch_gap
#print axioms fibre_le
#print axioms density_ratio
#print axioms prod_ratio_on
#print axioms integral_nonpos_from_patch
#print axioms ladBack_local_le
#print axioms weighted_of_local
#print axioms charged_plaquette

end
end Aperanton.LocalPlaquetteComparison4D
