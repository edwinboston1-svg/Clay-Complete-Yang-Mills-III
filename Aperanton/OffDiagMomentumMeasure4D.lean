/-
  Aperanton/OffDiagMomentumMeasure4D.lean -- THE MEASURE OF A VECTOR OF A DATUM IN THE ENERGY AND
  THE THREE MOMENTA, AND THE TARGET'S SPECTRAL STATEMENTS WITH THE SLAB IN PLACE OF THE SHELL.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 44
  (staked alone, `cdf149f3e3`, before any line of this file), rows E2 to E6.

  `U(x) = osRealTime(-x₀)·V(x_space)` is the translation by `x` with the sign of the time of the
  page's 43.2; here `stOp U x`.  `m(q, x)` is `minkowskiInner4 q x`.

  What is proved.
   E2  `existsUnique_momentumMeasure`: for a datum with the laws of the translations
       (`OSSpaceTimeLaws`) and every complex `v`, exactly one finite measure `μ` on `Spacetime4`
       with `⟪v, U(x) v⟫ = ∫ e^{i·m(q,x)} dμ(q)`.  `momentumMeasure`, `momentumMeasure_spec`,
       `momentumMeasure_unique`, `momentumMeasure_real_univ` (the mass is `‖v‖²`).
       `measure_ext_of_minkowski`: a finite measure on the momenta is determined by its
       Minkowski transform.
   E3  `momentumMeasure_map_energy`: with no mass of the energy measure at `λ = 0`, the image of
       the measure under `q ↦ q₀` is the image of section 41's energy measure under `-log λ`.
   E4  `momentumMeasure_nonneg`, `momentumMeasure_gap`: no mass at `q₀ < 0`; with the gap `Δ` and
       `⟪Ω, v⟫ = 0`, none at `q₀ < Δ`.
   E5  `integral_mul_inner_stOp`: `∫ f(x)⟪v, U(x)v⟫ dx = ∫ minkowskiFourier f q dμ_v(q)`.
       `spec_all_slab`, `spec_perp_slab`: the statements of the target's `hFourier_spec_all` and
       `hFourier_spec_perp` with the slab `q₀ ≥ 0`, `q₀ ≥ Δ` in place of the shell.
       `offDiag_slabSpectrum`: all of it for the datum of a family with the four properties.
   E6  `carrier_cube_slab_ball`: on A3's hypotheses, for the limit.

  NOT proved: the cone or the shell in place of the slab (it needs the boosts); so neither
  `hFourier_spec_all` nor `hFourier_spec_perp` of the target.  Classical: Bochner's theorem, of
  `BochnerUnitaryGroup`.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OSEnergyRealTime4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped Classical FourierTransform ComplexConjugate

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime Aperanton.LorentzForwardTube4D Aperanton.BochnerUnitary

noncomputable section

/-! ## The coordinates: a momentum as a point of Euclidean `ℝ⁴` -/

/-- The reflection of the three momenta. -/
def spaceFlip (q : Spacetime4) : Spacetime4 := fun μ ↦ if μ = 0 then q 0 else -q μ

lemma spaceFlip_zero (q : Spacetime4) : spaceFlip q 0 = q 0 := by simp [spaceFlip]

lemma spaceFlip_one (q : Spacetime4) : spaceFlip q 1 = -q 1 := by simp [spaceFlip]

lemma spaceFlip_two (q : Spacetime4) : spaceFlip q 2 = -q 2 := by simp [spaceFlip]

lemma spaceFlip_three (q : Spacetime4) : spaceFlip q 3 = -q 3 := by simp [spaceFlip]

lemma spaceFlip_spaceFlip (q : Spacetime4) : spaceFlip (spaceFlip q) = q := by
  funext μ
  by_cases h : μ = 0
  · show (if μ = 0 then spaceFlip q 0 else -spaceFlip q μ) = q μ
    rw [ite_eq_left h, spaceFlip_zero, h]
  · show (if μ = 0 then spaceFlip q 0 else -spaceFlip q μ) = q μ
    rw [ite_eq_right h]
    show -(if μ = 0 then q 0 else -q μ) = q μ
    rw [ite_eq_right h, neg_neg]

lemma continuous_spaceFlip : Continuous spaceFlip := by
  refine continuous_pi fun μ ↦ ?_
  by_cases h : μ = 0
  · have e : (fun q : Spacetime4 ↦ spaceFlip q μ) = fun q ↦ q 0 := by
      funext q
      show (if μ = 0 then q 0 else -q μ) = q 0
      rw [ite_eq_left h]
    rw [e]
    exact continuous_apply 0
  · have e : (fun q : Spacetime4 ↦ spaceFlip q μ) = fun q ↦ -q μ := by
      funext q
      show (if μ = 0 then q 0 else -q μ) = -q μ
      rw [ite_eq_right h]
    rw [e]
    exact (continuous_apply μ).neg

/-- A momentum as a point of Euclidean `ℝ⁴`, the three momenta reflected. -/
def eucOf (q : Spacetime4) : EuclideanSpace ℝ (Fin 4) := toEuc (spaceFlip q)

/-- Its inverse. -/
def momOf (y : EuclideanSpace ℝ (Fin 4)) : Spacetime4 := spaceFlip (toEuc.symm y)

lemma momOf_eucOf (q : Spacetime4) : momOf (eucOf q) = q := by
  unfold momOf eucOf
  rw [ContinuousLinearEquiv.symm_apply_apply, spaceFlip_spaceFlip]

lemma eucOf_momOf (y : EuclideanSpace ℝ (Fin 4)) : eucOf (momOf y) = y := by
  unfold momOf eucOf
  rw [spaceFlip_spaceFlip, ContinuousLinearEquiv.apply_symm_apply]

lemma continuous_eucOf : Continuous eucOf := toEuc.continuous.comp continuous_spaceFlip

lemma continuous_momOf : Continuous momOf := continuous_spaceFlip.comp toEuc.symm.continuous

lemma measurable_eucOf : Measurable eucOf := continuous_eucOf.measurable

lemma measurable_momOf : Measurable momOf := continuous_momOf.measurable

lemma inner_toEuc_toEuc (a b : Spacetime4) :
    inner ℝ (toEuc a) (toEuc b) = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := by
  have e : ∀ μ : Fin 4, inner ℝ (toEuc a μ) (toEuc b μ) = a μ * b μ := fun μ ↦ by
    show inner ℝ (a μ) (b μ) = a μ * b μ
    simp [mul_comm]
  rw [PiLp.inner_apply, Fin.sum_univ_four, e, e, e, e]

/-- The Euclidean product with the reflected momentum is the Minkowski product. -/
lemma inner_eucOf (q x : Spacetime4) : inner ℝ (eucOf q) (toEuc x) = minkowskiInner4 q x := by
  unfold eucOf
  rw [inner_toEuc_toEuc, spaceFlip_zero, spaceFlip_one, spaceFlip_two, spaceFlip_three]
  unfold minkowskiInner4
  ring

/-- The Minkowski transform of a measure on the momenta is the characteristic function of its
image in Euclidean `ℝ⁴`. -/
lemma integral_minkowski_eq_charFun (μ : Measure Spacetime4) (x : Spacetime4) :
    ∫ q : Spacetime4, Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) ∂μ =
      charFun (μ.map eucOf) (toEuc x) := by
  have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 4) ↦ inner ℝ z (toEuc x) :=
    continuous_id.inner continuous_const
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin 4) ↦
      Complex.exp (((inner ℝ z (toEuc x) : ℝ) : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h1).mul continuous_const)
  have hmap : ∫ z : EuclideanSpace ℝ (Fin 4),
        Complex.exp (((inner ℝ z (toEuc x) : ℝ) : ℂ) * Complex.I) ∂(μ.map eucOf) =
      ∫ q : Spacetime4,
        Complex.exp (((inner ℝ (eucOf q) (toEuc x) : ℝ) : ℂ) * Complex.I) ∂μ :=
    integral_map measurable_eucOf.aemeasurable hc.aestronglyMeasurable
  rw [charFun_apply, hmap]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  show Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) =
    Complex.exp (((inner ℝ (eucOf q) (toEuc x) : ℝ) : ℂ) * Complex.I)
  rw [inner_eucOf, mul_comm]

/-- **A FINITE MEASURE ON THE MOMENTA IS DETERMINED BY ITS MINKOWSKI TRANSFORM.** -/
theorem measure_ext_of_minkowski {μ ν : Measure Spacetime4} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ x : Spacetime4,
      ∫ q : Spacetime4, Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) ∂μ =
        ∫ q : Spacetime4, Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) ∂ν) : μ = ν := by
  have hE : μ.map eucOf = ν.map eucOf := by
    refine Measure.ext_of_charFun (funext fun y ↦ ?_)
    have hx := h (toEuc.symm y)
    rw [integral_minkowski_eq_charFun, integral_minkowski_eq_charFun,
      ContinuousLinearEquiv.apply_symm_apply] at hx
    exact hx
  have e : momOf ∘ eucOf = id := funext momOf_eucOf
  have hμ : (μ.map eucOf).map momOf = μ := by
    rw [Measure.map_map measurable_momOf measurable_eucOf, e, Measure.map_id]
  have hν : (ν.map eucOf).map momOf = ν := by
    rw [Measure.map_map measurable_momOf measurable_eucOf, e, Measure.map_id]
  calc μ = (μ.map eucOf).map momOf := hμ.symm
    _ = (ν.map eucOf).map momOf := by rw [hE]
    _ = ν := hν

lemma continuous_minkowski :
    Continuous fun z : Spacetime4 × Spacetime4 ↦ minkowskiInner4 z.2 z.1 := by
  have c : ∀ μ : Fin 4, Continuous fun z : Spacetime4 × Spacetime4 ↦ z.2 μ * z.1 μ := fun μ ↦
    ((continuous_apply μ).comp continuous_snd).mul ((continuous_apply μ).comp continuous_fst)
  exact (((c 0).sub (c 1)).sub (c 2)).sub (c 3)

lemma minkowskiInner4_right_timeVec (q : Spacetime4) (s : ℝ) :
    minkowskiInner4 q (timeVec s) = q 0 * s := by
  unfold minkowskiInner4 timeVec
  simp

lemma minkowskiInner4_right_zero (q : Spacetime4) : minkowskiInner4 q 0 = 0 := by
  unfold minkowskiInner4
  simp

/-- The polarisation of a matrix element into four diagonal ones. -/
lemma inner_polarization {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : K →L[ℂ] K) (a b : K) :
    inner ℂ a (T b) = (1 / 4 : ℂ) *
      (inner ℂ (a + b) (T (a + b)) - inner ℂ (a - b) (T (a - b))
        - Complex.I * inner ℂ (a + Complex.I • b) (T (a + Complex.I • b))
        + Complex.I * inner ℂ (a - Complex.I • b) (T (a - Complex.I • b))) := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
  linear_combination ((1 / 2 : ℂ) * (inner ℂ a (T b) - inner ℂ b (T a))) * Complex.I_mul_I

/-- The integral of a combination of four integrable functions. -/
lemma integral_four {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B C D : α → ℂ}
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) (hD : Integrable D μ) :
    ∫ x, (A x - B x - C x + D x) ∂μ =
      ∫ x, A x ∂μ - ∫ x, B x ∂μ - ∫ x, C x ∂μ + ∫ x, D x ∂μ := by
  have h1 : ∫ x, (A x - B x - C x + D x) ∂μ = ∫ x, (A x - B x - C x) ∂μ + ∫ x, D x ∂μ :=
    integral_add ((hA.sub hB).sub hC) hD
  have h2 : ∫ x, (A x - B x - C x) ∂μ = ∫ x, (A x - B x) ∂μ - ∫ x, C x ∂μ :=
    integral_sub (hA.sub hB) hC
  have h3 : ∫ x, (A x - B x) ∂μ = ∫ x, A x ∂μ - ∫ x, B x ∂μ := integral_sub hA hB
  rw [h1, h2, h3]

/-! ## E2. The measure of a vector, for a datum with the laws of the translations -/

section Laws

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {D : OSData E}
  {U : ℝ → (Fin 3 → ℝ) → (OSHilbertC D →L[ℂ] OSHilbertC D)}

/-- The translation by a vector of spacetime, with the sign of the time of the page's 43.2:
`U(x) = U(-x₀, x_space)`. -/
def stOp (U : ℝ → (Fin 3 → ℝ) → (OSHilbertC D →L[ℂ] OSHilbertC D)) (x : Spacetime4) :
    OSHilbertC D →L[ℂ] OSHilbertC D := U (-(x 0)) (spacePart x)

lemma stOp_zero (hL : OSSpaceTimeLaws D U) : stOp U 0 = 1 := by
  have e : stOp U 0 = U (-(0 : ℝ)) 0 := rfl
  rw [e, neg_zero]
  exact hL.zero

lemma stOp_add (hL : OSSpaceTimeLaws D U) (x y : Spacetime4) :
    stOp U (x + y) = (stOp U x).comp (stOp U y) := by
  have e : stOp U (x + y) = U (-(x 0 + y 0)) (spacePart x + spacePart y) := rfl
  rw [e, neg_add, hL.add]
  rfl

lemma continuous_stOp (hL : OSSpaceTimeLaws D U) (w : OSHilbertC D) :
    Continuous fun x : Spacetime4 ↦ stOp U x w := by
  have hmap : Continuous fun a : Spacetime4 ↦ ((-(a 0), spacePart a) : ℝ × (Fin 3 → ℝ)) :=
    (continuous_apply 0).neg.prodMk continuous_spacePart
  exact (hL.cont w).comp hmap

lemma norm_stOp (hL : OSSpaceTimeLaws D U) (x : Spacetime4) (w : OSHilbertC D) :
    ‖stOp U x w‖ = ‖w‖ := hL.norm _ _ w

lemma inner_stOp (hL : OSSpaceTimeLaws D U) (x : Spacetime4) (a b : OSHilbertC D) :
    inner ℂ (stOp U x a) (stOp U x b) = inner ℂ a b :=
  (LinearMap.norm_map_iff_inner_map_map (stOp U x)).mp (fun z ↦ norm_stOp hL x z) a b

lemma stOp_vacuum (hL : OSSpaceTimeLaws D U) (x : Spacetime4) :
    stOp U x (osVacuumC D) = osVacuumC D := hL.vacuum _ _

lemma stOp_timeVec (hL : OSSpaceTimeLaws D U) (s : ℝ) : stOp U (timeVec s) = osRealTime D (-s) := by
  have e0 : timeVec s 0 = s := by
    unfold timeVec
    simp
  have e1 : spacePart (timeVec s) = 0 := by
    funext k
    show timeVec s k.succ = 0
    unfold timeVec
    rw [ite_eq_right (Fin.succ_ne_zero k)]
  have e : stOp U (timeVec s) = U (-(timeVec s 0)) (spacePart (timeVec s)) := rfl
  rw [e, e0, e1]
  exact hL.time _

/-- **E2: THE MEASURE OF A VECTOR IN THE ENERGY AND THE THREE MOMENTA, AND IT IS UNIQUE.** -/
theorem existsUnique_momentumMeasure (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D) :
    ∃! μ : Measure Spacetime4, IsFiniteMeasure μ ∧ ∀ x : Spacetime4,
      inner ℂ v (stOp U x v) =
        ∫ q : Spacetime4, Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) ∂μ := by
  have h0 : (fun y : EuclideanSpace ℝ (Fin 4) ↦ stOp U (toEuc.symm y)) 0 = 1 := by
    show stOp U (toEuc.symm 0) = 1
    rw [map_zero]
    exact stOp_zero hL
  have hadd : ∀ x y : EuclideanSpace ℝ (Fin 4),
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ stOp U (toEuc.symm y)) (x + y) =
        ((fun y : EuclideanSpace ℝ (Fin 4) ↦ stOp U (toEuc.symm y)) x).comp
          ((fun y : EuclideanSpace ℝ (Fin 4) ↦ stOp U (toEuc.symm y)) y) := by
    intro x y
    show stOp U (toEuc.symm (x + y)) = (stOp U (toEuc.symm x)).comp (stOp U (toEuc.symm y))
    rw [map_add]
    exact stOp_add hL _ _
  obtain ⟨μ', ⟨hμ', hc⟩, -⟩ := unitaryGroup_existsUnique_measure
    (V := EuclideanSpace ℝ (Fin 4)) (fun y ↦ stOp U (toEuc.symm y)) h0 hadd
    (fun x w ↦ norm_stOp hL _ w)
    (fun w ↦ (continuous_stOp hL w).comp toEuc.symm.continuous) v
  have hfin : IsFiniteMeasure (μ'.map momOf) := Measure.isFiniteMeasure_map _ _
  have e : eucOf ∘ momOf = id := funext eucOf_momOf
  have hE : (μ'.map momOf).map eucOf = μ' := by
    rw [Measure.map_map measurable_eucOf measurable_momOf, e, Measure.map_id]
  have hspec : ∀ x : Spacetime4, inner ℂ v (stOp U x v) =
      ∫ q : Spacetime4, Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) ∂(μ'.map momOf) := by
    intro x
    have hcx : charFun μ' (toEuc x) = inner ℂ v (stOp U (toEuc.symm (toEuc x)) v) := hc (toEuc x)
    rw [ContinuousLinearEquiv.symm_apply_apply] at hcx
    rw [integral_minkowski_eq_charFun, hE, hcx]
  refine ⟨μ'.map momOf, ⟨hfin, hspec⟩, fun ν hν ↦ ?_⟩
  have hν1 : IsFiniteMeasure ν := hν.1
  exact measure_ext_of_minkowski fun x ↦ (hν.2 x).symm.trans (hspec x)

/-- **THE MEASURE OF A VECTOR IN THE ENERGY AND THE THREE MOMENTA.** -/
def momentumMeasure (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D) : Measure Spacetime4 :=
  (existsUnique_momentumMeasure hL v).exists.choose

instance (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D) : IsFiniteMeasure (momentumMeasure hL v) :=
  (existsUnique_momentumMeasure hL v).exists.choose_spec.1

/-- **E2: THE REPRESENTATION.** -/
theorem momentumMeasure_spec (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D) (x : Spacetime4) :
    inner ℂ v (stOp U x v) =
      ∫ q : Spacetime4, Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ))
        ∂(momentumMeasure hL v) :=
  (existsUnique_momentumMeasure hL v).exists.choose_spec.2 x

/-- **E2: THE UNIQUENESS.** -/
theorem momentumMeasure_unique (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D)
    {ν : Measure Spacetime4} [IsFiniteMeasure ν]
    (h : ∀ x : Spacetime4, inner ℂ v (stOp U x v) =
      ∫ q : Spacetime4, Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) ∂ν) :
    momentumMeasure hL v = ν :=
  measure_ext_of_minkowski fun x ↦ (momentumMeasure_spec hL v x).symm.trans (h x)

/-- **E2: THE MASS IS `‖v‖²`.** -/
theorem momentumMeasure_real_univ (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D) :
    (momentumMeasure hL v).real Set.univ = ‖v‖ ^ 2 := by
  have h := momentumMeasure_spec hL v 0
  rw [stOp_zero hL] at h
  have e : (fun q : Spacetime4 ↦ Complex.exp (Complex.I * (minkowskiInner4 q 0 : ℂ))) =
      fun _ ↦ (1 : ℂ) := by
    funext q
    rw [minkowskiInner4_right_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [e, integral_const, Complex.real_smul, mul_one] at h
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [← h2]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) v

/-! ## E3. The image in the energy is section 41's measure -/

/-- **E3: THE IMAGE OF THE MEASURE UNDER `q ↦ q₀` IS THE IMAGE OF THE ENERGY MEASURE UNDER
`E = -log λ`**, when the energy measure has no mass at `λ = 0`. -/
theorem momentumMeasure_map_energy (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D)
    (h0 : energyMeasure D v {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0) :
    (momentumMeasure hL v).map (fun q : Spacetime4 ↦ q 0) =
      (energyMeasure D v).map energyOf := by
  refine Measure.ext_of_charFun (funext fun s ↦ ?_)
  have hc : Continuous fun y : ℝ ↦ Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)
  have hmap : ∫ y : ℝ, Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I)
        ∂((momentumMeasure hL v).map fun q : Spacetime4 ↦ q 0) =
      ∫ q : Spacetime4, Complex.exp ((s : ℂ) * ((q 0 : ℝ) : ℂ) * Complex.I)
        ∂(momentumMeasure hL v) :=
    integral_map (measurable_pi_apply 0).aemeasurable hc.aestronglyMeasurable
  have hspec := momentumMeasure_spec hL v (timeVec s)
  rw [stOp_timeVec hL, inner_osRealTime_eq_charFun D v h0, neg_neg] at hspec
  rw [charFun_apply_real, hmap, hspec]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  show Complex.exp ((s : ℂ) * ((q 0 : ℝ) : ℂ) * Complex.I) =
    Complex.exp (Complex.I * (minkowskiInner4 q (timeVec s) : ℂ))
  rw [minkowskiInner4_right_timeVec]
  congr 1
  push_cast
  ring

/-! ## E4. The support in the energy -/

/-- The mass of `q₀ < c` is the mass of `-log λ < c` for the energy measure. -/
theorem momentumMeasure_energy_lt (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D)
    (h0 : energyMeasure D v {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0) (c : ℝ) :
    momentumMeasure hL v {q : Spacetime4 | q 0 < c} =
      energyMeasure D v {x : Set.Icc (0 : ℝ) 1 | energyOf x < c} := by
  have h : ((momentumMeasure hL v).map fun q : Spacetime4 ↦ q 0) (Set.Iio c) =
      ((energyMeasure D v).map energyOf) (Set.Iio c) := by
    rw [momentumMeasure_map_energy hL v h0]
  rw [Measure.map_apply (measurable_pi_apply 0) measurableSet_Iio,
    Measure.map_apply measurable_energyOf measurableSet_Iio] at h
  exact h

/-- **E4: NO MASS AT A NEGATIVE ENERGY.** -/
theorem momentumMeasure_nonneg (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D)
    (h0 : energyMeasure D v {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0) :
    momentumMeasure hL v {q : Spacetime4 | q 0 < 0} = 0 := by
  rw [momentumMeasure_energy_lt hL v h0]
  have he : {x : Set.Icc (0 : ℝ) 1 | energyOf x < 0} = ∅ := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ absurd hx (Set.notMem_empty x)⟩
    have h1 : -Real.log (x : ℝ) < 0 := hx
    have h2 := Real.log_nonpos x.2.1 x.2.2
    linarith
  rw [he, measure_empty]

/-- **E4: WITH THE GAP `Δ`, THE MEASURE OF A VECTOR ORTHOGONAL TO THE VACUUM HAS NO MASS AT AN
ENERGY BELOW `Δ`.** -/
theorem momentumMeasure_gap (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D)
    (h0 : energyMeasure D v {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0) {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap D Δ) (hv : inner ℂ (osVacuumC D) v = 0) :
    momentumMeasure hL v {q : Spacetime4 | q 0 < Δ} = 0 := by
  rw [momentumMeasure_energy_lt hL v h0]
  have hsub : {x : Set.Icc (0 : ℝ) 1 | energyOf x < Δ} ⊆
      {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} ∪
        {x : Set.Icc (0 : ℝ) 1 | Real.exp (-Δ) < (x : ℝ)} := by
    intro x hx
    by_cases hx0 : (x : ℝ) = 0
    · exact Or.inl hx0
    · refine Or.inr ?_
      have hpos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
      have hx' : -Real.log (x : ℝ) < Δ := hx
      have hlog : -Δ < Real.log (x : ℝ) := by linarith
      exact (Real.lt_log_iff_exp_lt hpos).mp hlog
  exact measure_mono_null hsub
    (measure_union_null h0 (energyMeasure_gap_complex D hgap v hv))

/-! ## E5. The pairing with a test function, and the slab -/

/-- **E5: THE PAIRING OF A TEST FUNCTION WITH A DIAGONAL MATRIX ELEMENT IS THE INTEGRAL OF ITS
MINKOWSKI TRANSFORM AGAINST THE MEASURE OF THE VECTOR.** -/
theorem integral_mul_inner_stOp (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D)
    (f : SchwartzMap Spacetime4 ℂ) :
    ∫ x : Spacetime4, f x * inner ℂ v (stOp U x v) =
      ∫ q : Spacetime4, minkowskiFourier f q ∂(momentumMeasure hL v) := by
  have hk : Integrable (Function.uncurry fun (x q : Spacetime4) ↦
      f x * Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)))
      ((volume : Measure Spacetime4).prod (momentumMeasure hL v)) := by
    have c1 : Continuous fun z : Spacetime4 × Spacetime4 ↦ f z.1 :=
      f.continuous.comp continuous_fst
    have c2 : Continuous fun z : Spacetime4 × Spacetime4 ↦
        Complex.exp (Complex.I * (minkowskiInner4 z.2 z.1 : ℂ)) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_minkowski))
    have hcont : Continuous (Function.uncurry fun (x q : Spacetime4) ↦
        f x * Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ))) := c1.mul c2
    have hb : Integrable (fun z : Spacetime4 × Spacetime4 ↦ ‖f z.1‖)
        ((volume : Measure Spacetime4).prod (momentumMeasure hL v)) :=
      (f.integrable (μ := volume)).norm.comp_fst (momentumMeasure hL v)
    refine Integrable.mono' hb hcont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    show ‖f z.1 * Complex.exp (Complex.I * (minkowskiInner4 z.2 z.1 : ℂ))‖ ≤ ‖f z.1‖
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  calc ∫ x : Spacetime4, f x * inner ℂ v (stOp U x v)
      = ∫ x : Spacetime4, ∫ q : Spacetime4,
          f x * Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ))
            ∂(momentumMeasure hL v) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        show f x * inner ℂ v (stOp U x v) = ∫ q : Spacetime4,
          f x * Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) ∂(momentumMeasure hL v)
        rw [integral_const_mul, momentumMeasure_spec hL v x]
    _ = ∫ q : Spacetime4, (∫ x : Spacetime4,
          f x * Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)))
            ∂(momentumMeasure hL v) := integral_integral_swap hk
    _ = ∫ q : Spacetime4, minkowskiFourier f q ∂(momentumMeasure hL v) := rfl

/-- A diagonal pairing vanishes when the Minkowski transform of the test function vanishes on a
slab that carries the measure. -/
theorem diag_eq_zero_of_slab (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D)
    (f : SchwartzMap Spacetime4 ℂ) {c : ℝ}
    (hμ : momentumMeasure hL v {q : Spacetime4 | q 0 < c} = 0)
    (hf : ∀ q : Spacetime4, c ≤ q 0 → minkowskiFourier f q = 0) :
    ∫ x : Spacetime4, f x * inner ℂ v (stOp U x v) = 0 := by
  rw [integral_mul_inner_stOp hL v f]
  refine integral_eq_zero_of_ae ?_
  have hsub : {q : Spacetime4 | ¬ minkowskiFourier f q = (0 : Spacetime4 → ℂ) q} ⊆
      {q : Spacetime4 | q 0 < c} := by
    intro q hq
    by_contra hlt
    exact hq (hf q (not_lt.mp hlt))
  exact measure_mono_null hsub hμ

/-- The pairing with any two vectors vanishes when the four diagonal pairings of the polarisation
vanish. -/
theorem pairing_eq_zero_of_diag (hL : OSSpaceTimeLaws D U) (f : SchwartzMap Spacetime4 ℂ)
    (φ ψ : OSHilbertC D)
    (h1 : ∫ x : Spacetime4, f x * inner ℂ (φ + ψ) (stOp U x (φ + ψ)) = 0)
    (h2 : ∫ x : Spacetime4, f x * inner ℂ (φ - ψ) (stOp U x (φ - ψ)) = 0)
    (h3 : ∫ x : Spacetime4, f x *
      inner ℂ (φ + Complex.I • ψ) (stOp U x (φ + Complex.I • ψ)) = 0)
    (h4 : ∫ x : Spacetime4, f x *
      inner ℂ (φ - Complex.I • ψ) (stOp U x (φ - Complex.I • ψ)) = 0) :
    ∫ x : Spacetime4, f x * inner ℂ φ (stOp U x ψ) = 0 := by
  have hint : ∀ w : OSHilbertC D,
      Integrable (fun x : Spacetime4 ↦ f x * inner ℂ w (stOp U x w)) := by
    intro w
    refine Integrable.mono' ((f.integrable (μ := volume)).norm.mul_const (‖w‖ * ‖w‖))
      (f.continuous.mul (continuous_const.inner (continuous_stOp hL w))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖inner ℂ w (stOp U x w)‖ ≤ ‖w‖ * ‖stOp U x w‖ := norm_inner_le_norm _ _
      _ = ‖w‖ * ‖w‖ := by rw [norm_stOp hL x w]
  have hpt : ∀ x : Spacetime4, f x * inner ℂ φ (stOp U x ψ) =
      (1 / 4 : ℂ) * (f x * inner ℂ (φ + ψ) (stOp U x (φ + ψ)))
        - (1 / 4 : ℂ) * (f x * inner ℂ (φ - ψ) (stOp U x (φ - ψ)))
        - (Complex.I / 4) * (f x *
            inner ℂ (φ + Complex.I • ψ) (stOp U x (φ + Complex.I • ψ)))
        + (Complex.I / 4) * (f x *
            inner ℂ (φ - Complex.I • ψ) (stOp U x (φ - Complex.I • ψ))) := by
    intro x
    rw [inner_polarization (stOp U x) φ ψ]
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_four ((hint (φ + ψ)).const_mul (1 / 4 : ℂ)) ((hint (φ - ψ)).const_mul (1 / 4 : ℂ))
      ((hint (φ + Complex.I • ψ)).const_mul (Complex.I / 4))
      ((hint (φ - Complex.I • ψ)).const_mul (Complex.I / 4)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    h1, h2, h3, h4]
  ring

/-- **E5, ALL: THE STATEMENT OF THE TARGET'S `hFourier_spec_all` WITH THE SLAB `q₀ ≥ 0` IN PLACE OF
THE VACUUM AND THE SHELL.** -/
theorem spec_all_slab (hL : OSSpaceTimeLaws D U)
    (h0 : ∀ v : OSHilbertC D, energyMeasure D v {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0)
    (φ ψ : OSHilbertC D) (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ q : Spacetime4, 0 ≤ q 0 → minkowskiFourier f q = 0) :
    ∫ x : Spacetime4, f x * inner ℂ φ (stOp U x ψ) = 0 := by
  have hd : ∀ w : OSHilbertC D, ∫ x : Spacetime4, f x * inner ℂ w (stOp U x w) = 0 := fun w ↦
    diag_eq_zero_of_slab hL w f (momentumMeasure_nonneg hL w (h0 w)) hf
  exact pairing_eq_zero_of_diag hL f φ ψ (hd _) (hd _) (hd _) (hd _)

/-- **E5, PERP: THE STATEMENT OF THE TARGET'S `hFourier_spec_perp` WITH THE SLAB `q₀ ≥ Δ` IN PLACE
OF THE SHELL.** -/
theorem spec_perp_slab (hL : OSSpaceTimeLaws D U)
    (h0 : ∀ v : OSHilbertC D, energyMeasure D v {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap D Δ) (φ ψ : OSHilbertC D)
    (f : SchwartzMap Spacetime4 ℂ) (hψ : inner ℂ (osVacuumC D) ψ = 0)
    (hf : ∀ q : Spacetime4, Δ ≤ q 0 → minkowskiFourier f q = 0) :
    ∫ x : Spacetime4, f x * inner ℂ φ (stOp U x ψ) = 0 := by
  have hd : ∀ w : OSHilbertC D, inner ℂ (osVacuumC D) w = 0 →
      ∫ x : Spacetime4, f x * inner ℂ w (stOp U x w) = 0 := fun w hw ↦
    diag_eq_zero_of_slab hL w f (momentumMeasure_gap hL w (h0 w) hgap hw) hf
  have hΩΩ : inner ℂ (osVacuumC D) (osVacuumC D) = 1 := by
    apply Complex.ext
    · rw [Complex.one_re]
      have h := inner_self_eq_norm_sq (𝕜 := ℂ) (osVacuumC D)
      rw [norm_osVacuumC, one_pow] at h
      exact h
    · rw [Complex.one_im]
      exact inner_self_im (𝕜 := ℂ) (osVacuumC D)
  -- the component of `φ` along the vacuum drops
  obtain ⟨c, φ', hφ, hφ'⟩ : ∃ (c : ℂ) (φ' : OSHilbertC D),
      φ = φ' + c • osVacuumC D ∧ inner ℂ (osVacuumC D) φ' = 0 := by
    refine ⟨inner ℂ (osVacuumC D) φ, φ - inner ℂ (osVacuumC D) φ • osVacuumC D,
      (sub_add_cancel _ _).symm, ?_⟩
    rw [inner_sub_right, inner_smul_right, hΩΩ, mul_one, sub_self]
  have hvac : ∀ x : Spacetime4, inner ℂ (osVacuumC D) (stOp U x ψ) = 0 := by
    intro x
    have h := inner_stOp hL x (osVacuumC D) ψ
    rw [stOp_vacuum hL x, hψ] at h
    exact h
  have hred : ∀ x : Spacetime4, f x * inner ℂ φ (stOp U x ψ) =
      f x * inner ℂ φ' (stOp U x ψ) := by
    intro x
    rw [hφ, inner_add_left, inner_smul_left, hvac x, mul_zero, add_zero]
  rw [integral_congr_ae (Eventually.of_forall hred)]
  refine pairing_eq_zero_of_diag hL f φ' ψ (hd _ ?_) (hd _ ?_) (hd _ ?_) (hd _ ?_)
  · rw [inner_add_right, hφ', hψ, add_zero]
  · rw [inner_sub_right, hφ', hψ, sub_zero]
  · rw [inner_add_right, inner_smul_right, hφ', hψ, mul_zero, add_zero]
  · rw [inner_sub_right, inner_smul_right, hφ', hψ, mul_zero, sub_zero]

end Laws

/-! ## E5, for the datum of a family -/

section Family

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)

/-- **THE SPECTRUM OF THE TRANSLATIONS OF THE DATUM OF A FAMILY, IN A SLAB**: the measure of every
vector with its representation, its mass, its image in the energy, its support, and the two
statements of the target's shape. -/
structure SlabSpectrum (Δ : ℝ) : Prop where
  spec : ∀ (v : OSHilbertC (osDataOfOffDiag hS)) (x : Spacetime4),
    inner ℂ v (osST (osDataOfOffDiag hS) (spaceOp hS) (-(x 0)) (spacePart x) v) =
      ∫ q : Spacetime4, Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ))
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS) v)
  mass : ∀ v : OSHilbertC (osDataOfOffDiag hS),
    (momentumMeasure (offDiag_spaceTimeLaws hS) v).real Set.univ = ‖v‖ ^ 2
  marginal : ∀ v : OSHilbertC (osDataOfOffDiag hS),
    (momentumMeasure (offDiag_spaceTimeLaws hS) v).map (fun q : Spacetime4 ↦ q 0) =
      (energyMeasure (osDataOfOffDiag hS) v).map energyOf
  nonneg : ∀ v : OSHilbertC (osDataOfOffDiag hS),
    momentumMeasure (offDiag_spaceTimeLaws hS) v {q : Spacetime4 | q 0 < 0} = 0
  gap : ∀ v : OSHilbertC (osDataOfOffDiag hS),
    inner ℂ (osVacuumC (osDataOfOffDiag hS)) v = 0 →
      momentumMeasure (offDiag_spaceTimeLaws hS) v {q : Spacetime4 | q 0 < Δ} = 0
  all : ∀ (φ ψ : OSHilbertC (osDataOfOffDiag hS)) (f : SchwartzMap Spacetime4 ℂ),
    (∀ q : Spacetime4, 0 ≤ q 0 → minkowskiFourier f q = 0) →
      ∫ x : Spacetime4, f x * inner ℂ φ
        (osST (osDataOfOffDiag hS) (spaceOp hS) (-(x 0)) (spacePart x) ψ) = 0
  perp : ∀ (φ ψ : OSHilbertC (osDataOfOffDiag hS)) (f : SchwartzMap Spacetime4 ℂ),
    inner ℂ (osVacuumC (osDataOfOffDiag hS)) ψ = 0 →
      (∀ q : Spacetime4, Δ ≤ q 0 → minkowskiFourier f q = 0) →
        ∫ x : Spacetime4, f x * inner ℂ φ
          (osST (osDataOfOffDiag hS) (spaceOp hS) (-(x 0)) (spacePart x) ψ) = 0

/-- **E2 TO E5 FOR THE DATUM OF EVERY FAMILY WITH THE FOUR PROPERTIES AND THE GAP `Δ`.** -/
theorem offDiag_slabSpectrum {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ) : SlabSpectrum hS Δ := by
  have h0 : ∀ v : OSHilbertC (osDataOfOffDiag hS),
      energyMeasure (osDataOfOffDiag hS) v {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0 := fun v ↦
    energyMeasure_zero_eq_zero (osDataOfOffDiag hS) (offDiag_hcont hS) v
  exact ⟨fun v x ↦ momentumMeasure_spec (offDiag_spaceTimeLaws hS) v x,
    fun v ↦ momentumMeasure_real_univ (offDiag_spaceTimeLaws hS) v,
    fun v ↦ momentumMeasure_map_energy (offDiag_spaceTimeLaws hS) v (h0 v),
    fun v ↦ momentumMeasure_nonneg (offDiag_spaceTimeLaws hS) v (h0 v),
    fun v hv ↦ momentumMeasure_gap (offDiag_spaceTimeLaws hS) v (h0 v) hgap hv,
    fun φ ψ f hf ↦ spec_all_slab (offDiag_spaceTimeLaws hS) h0 φ ψ f hf,
    fun φ ψ f hψ hf ↦ spec_perp_slab (offDiag_spaceTimeLaws hS) h0 hgap φ ψ f hψ hf⟩

end Family

/-! ## E6. On A3's hypotheses -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **E6: THE MEASURE OF A VECTOR OF A3'S LIMIT IN THE ENERGY AND THE THREE MOMENTA, AND THE
SLAB.**  On the hypotheses of A3 and nothing more, on A3's one subsequence: the datum of the limit
has `SlabSpectrum` at A3's `Δ`, and there is a vector orthogonal to the vacuum, not `0`, whose
measure has the mass `‖ψ‖² > 0` and gives none to the energies below `Δ`.  The slab, not the cone:
no boost.  None of the three hypotheses on the lattice is proved. -/
theorem carrier_cube_slab_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k
            (schwartzO4N k
              (Aperanton.ContinuumO4Restoration4D.rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
              F.1) -
          latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
        atTop (𝓝 0))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
      |form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (shiftLin t x) -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2| ≤
        (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x x -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2) *
          Real.exp (-Δ * t)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        ∃ hS : OffDiagOSHyp S,
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧
          SlabSpectrum hS Δ ∧
          ∃ ψ : OSHilbert (osDataOfOffDiag hS),
            inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 ∧
            0 < (momentumMeasure (offDiag_spaceTimeLaws hS) (Cx.ofReal ψ)).real Set.univ ∧
            momentumMeasure (offDiag_spaceTimeLaws hS) (Cx.ofReal ψ)
              {q : Spacetime4 | q 0 < Δ} = 0 := by
  obtain ⟨ν, hν, S, hconv, hEuc, hS, hgapD, ψ, hperp, hne⟩ :=
    carrier_cube_euclidean_gap_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
      hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hgap
  have hslab := offDiag_slabSpectrum hS hgapD
  have hperpC : inner ℂ (osVacuumC (osDataOfOffDiag hS)) (Cx.ofReal ψ) = 0 := by
    unfold osVacuumC
    rw [Cx.inner_ofReal, hperp, Complex.ofReal_zero]
  refine ⟨ν, hν, S, hconv, hEuc, hS, hgapD, hslab, ψ, hperp, hne, ?_, hslab.gap _ hperpC⟩
  rw [hslab.mass, Cx.norm_ofReal]
  exact pow_pos (norm_pos_iff.mpr hne) 2

end Lattice

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.measure_ext_of_minkowski
#print axioms Aperanton.OffDiagOSDatum.existsUnique_momentumMeasure
#print axioms Aperanton.OffDiagOSDatum.momentumMeasure_real_univ
#print axioms Aperanton.OffDiagOSDatum.momentumMeasure_map_energy
#print axioms Aperanton.OffDiagOSDatum.momentumMeasure_nonneg
#print axioms Aperanton.OffDiagOSDatum.momentumMeasure_gap
#print axioms Aperanton.OffDiagOSDatum.integral_mul_inner_stOp
#print axioms Aperanton.OffDiagOSDatum.spec_all_slab
#print axioms Aperanton.OffDiagOSDatum.spec_perp_slab
#print axioms Aperanton.OffDiagOSDatum.offDiag_slabSpectrum
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_slab_ball
