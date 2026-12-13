import Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D

/- KNOWN ANSWERS. -/

/-- The field of one link is one at that link. -/
theorem probe_linkDelta_self {N : Fin 4 → ℕ} (e : Link4D N) : linkDelta e e = 1 := by
  simp [linkDelta]

/-- The field of one link is zero at every other link. -/
theorem probe_linkDelta_ne {N : Fin 4 → ℕ} (e ℓ : Link4D N) (h : ℓ ≠ e) :
    linkDelta e ℓ = 0 := by
  simp [linkDelta, h]

/-- A profile of one direction carries its profile on the links of that direction. -/
theorem probe_profileField_same {N : Fin 4 → ℕ} (μ : Fin 4) (u : Site4D N → ℝ)
    (x : Site4D N) : profileField μ u (x, μ) = u x := by
  simp [profileField]

/-- A profile of one direction is zero on the links of the other directions. -/
theorem probe_profileField_other {N : Fin 4 → ℕ} (μ ν : Fin 4) (h : ν ≠ μ)
    (u : Site4D N → ℝ) (x : Site4D N) : profileField μ u (x, ν) = 0 := by
  simp [profileField, h]

/-- THE CONSTANT PROFILE READS THE TOTAL OF THE KERNEL: on the constant profile one the
    Hessian form is the total of the kernel of that direction times the number of the
    sites (the squared increments vanish). -/
theorem probe_hessForm_const_profile (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (a β : ℝ) (R : OneParamRegular G s) (μ : Fin 4) :
    hessForm G a β Nf R (profileField μ (fun _ : Site4D Nc ↦ (1 : ℝ)))
        (profileField μ (fun _ : Site4D Nc ↦ (1 : ℝ))) =
      (∑ z : Site4D Nc, dirKernel (hessKernel G a β Nf R) μ z) *
        (Fintype.card (Site4D Nc) : ℝ) := by
  rw [hessForm_profileField_eq_total_sub_half_increments G hNf hs a β R μ
    (fun _ : Site4D Nc ↦ (1 : ℝ))]
  simp

/-- The gauge-null law of the kernel on the matrix range of a simple group, at an instance
    of its statement: every group of the target, every doubled pair of boxes, every vector of
    the tangent space. -/
theorem probe_simpleGroup_hessKernel_gaugeNull {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (X : rangeTangent L)
    (φ : Site4D Nc → ℝ) (e' : Link4D Nc) :
    ∑ e : Link4D Nc,
        hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X) e' e *
          (φ (shiftSite4D e.1 e.2) - φ e.1) = 0 :=
  hessKernel_gaugeNull (carrierRange L) hNf (continuous_matrixPlaq L)
    (charPlaq_conj (carrierRange L) (carrierRangeRep L)) a β (simpleGroupOneParamRegular L X)
    φ e'

/-- The bound of the total of the kernel by its second moment on the matrix range of a simple
    group, at an instance of its statement. -/
theorem probe_simpleGroup_total_bound {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (X : rangeTangent L) (μ : Fin 4) :
    |∑ z : Site4D Nc, dirKernel
          (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ z| *
        ∑ t : ZMod (Nc μ), centredCoord t ^ 2 ≤
      (Nc μ : ℝ) * ∑ z : Site4D Nc,
        |dirKernel (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ z| *
          centredCoord (z μ) ^ 2 :=
  abs_hessKernel_total_mul_circleSecondMoment_le (carrierRange L) hNf
    (continuous_matrixPlaq L) (charPlaq_conj (carrierRange L) (carrierRangeRep L)) a β
    (simpleGroupOneParamRegular L X) μ

#print axioms softFibreMean_finset_sum
#print axioms softFibreMean_const_mul
#print axioms softFibreMean_forceSum
#print axioms softFibreMean_mul_forceSum
#print axioms forceSum_linkDelta
#print axioms forceSum_mul_linkDelta
#print axioms hessForm_comm
#print axioms hessForm_linkDelta_right
#print axioms hessForm_eq_sum_right
#print axioms hessForm_eq_sum_hessKernel
#print axioms hessKernel_eq
#print axioms hessKernel_gaugeNull
#print axioms stapledLinkAct_shiftConfig
#print axioms shiftConfig_const_one
#print axioms softFibreMean_unit_shiftConfig
#print axioms hessKernel_translation
#print axioms hessForm_profileField
#print axioms hessForm_profileField_eq_total_sub_half_increments
#print axioms abs_hessKernel_total_mul_circleSecondMoment_le
#print axioms hasDerivAt_ray_force_mean_profileField
#print axioms hessForm_profileField_simpleGroup
#print axioms probe_linkDelta_self
#print axioms probe_linkDelta_ne
#print axioms probe_profileField_same
#print axioms probe_profileField_other
#print axioms probe_hessForm_const_profile
#print axioms probe_simpleGroup_hessKernel_gaugeNull
#print axioms probe_simpleGroup_total_bound
