import Aperanton.MultiChannelGlaserBoostAndOPE4D
import Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

set_option linter.style.header false
set_option linter.style.setOption false

/-!
# A Centred Renormalization Tower that Keeps the Curvature Mixing
  (`Aperanton.MixCenteredCurvatureRenormTower4D`, `MXC1`–`MXC5`)

`mcFullyCenteredRenormTower4D` sets the curvature mixing of its base tower to zero. Under it the
curvature channel `(i, j, k, l)` is ONE raw component `latticeCurvQuadRaw … i j k l` under ONE
scale. This module defines the centred tower that KEEPS the base tower's mixing, and proves for it
what the theorems of the Layer-3B route use of a centred tower.

* `MXC1` (`mcMixCenteredRenormTower4D`), a definition: the tower `mcFullyCenteredRenormTower4D`
  with `curvQuadMix` the base tower's, and with `c_curvQuad_sub` the mean of the whole combination
  (the scale times the mean of the raw component, plus the mixing applied to the means of the raw
  components).
* `MXC2` (`mcMixCentered_latticeChannelObs_eq_of_not_curvQuad`,
  `mcMixCentered_latticeChannelObs_eq_of_mix_zero`): a channel that is not a curvature tag has the
  same lattice observable under both towers; if the base mixing is zero, every channel has.
* `MXC3` (`mcMixCenteredRenormTower_primary_expect_eq_zero`): for a continuous scalar field of
  mean zero, each of the 274 tags has expectation zero at every level and every site under the
  new tower; and the trace identity of the stress channels.
* `MXC4` (`mcMixCenteredRenormTower_mix_and_sub_symmetries`): if the base scales and the base
  mixing have the three index symmetries, then the new tower's mixing, its subtraction and its
  curvature observables have them.
* `MXC5` (`mcMixCenteredRenormTower_curvQuad_sub_and_vac_orthog`): the second part of `MCGS1a`
  for the new tower. In a limit of the lattice functionals with a forward-tube bridge, the
  curvature channel states have the three index symmetries, and every tag has the zero one-point
  functional, the zero tube function at no difference variable, and a channel state orthogonal
  to the vacuum.

## Why (the Clay-synthesis page, sections 9H and 9I)

The clause `hExcited_curvQuad_weyl` of the target asks a curvature channel state outside the span
of the scalar, the pseudoscalar and the stress channel states. A single component `tr F_ij F_kl`
is a sum of parts of different kinds, which scale differently under the renormalization group;
under one scale and no mixing its finite limit is its leading part, which lies in that span. That
is argued on the page from one-loop values read at a source; it is not a statement of this
library. With the mixing kept, a combination with no scalar, pseudoscalar or stress part can be
formed and given its own scale. The target has the mixing; the tower of the route did not.

## What this module does not prove

No hypothesis of any route to `ClayCompleteYangMills4D` is proved here, and no statement about a
limit of the lattice. `MXC3` and `MXC4` use the linearity and the translation invariance of the
Wilson expectation at one level and nothing else; they hold for every compact group, the circle
among them. `MXC5` takes its limit as a hypothesis. `(UNB)` is not proved. `hoffB` is not proved.
`hseq` and `hmgf` are not proved. The four-dimensional continuum Yang-Mills mass gap is not
proved.

No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.MixCenteredCurvatureRenormTower4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.L1Translates (trS)
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime
open Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

noncomputable section

/-! ## Section 1 (`MXC1`). The tower -/

/-- **`MXC1` (`mcMixCenteredRenormTower4D`).** The centred tower that keeps the curvature mixing
    of its base tower: `mcFullyCenteredRenormTower4D` with `curvQuadMix` the base tower's and with
    `c_curvQuad_sub` the mean of the whole combination. -/
def mcMixCenteredRenormTower4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D) : CurvatureRenormTower4D :=
  { mcFullyCenteredRenormTower4D C N_lat β_lat base with
    curvQuadMix := base.curvQuadMix
    c_curvQuad_sub := fun i j k l m ↦
      base.Z_curvQuad i j k l m *
          fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (latticeCurvQuadRaw C.rep i j k l) +
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
          base.curvQuadMix i j k l m a b c d' *
            fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep a b c d') }

/-! ## Section 2. Three facts used below -/

/-- The raw curvature component is covariant under translations (as in the module of the fully
    centred tower, where the statement is private). -/
private lemma latticeCurvQuadRaw_shift_mxc
    {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ}
    (i j k l : Fin 4) (x v : Site4D N) (U : Link4D N → G) :
    latticeCurvQuadRaw R i j k l (x + v) (shiftConfig v U) = latticeCurvQuadRaw R i j k l x U := by
  have hop : ∀ μ ν : Fin 4,
      orientedPlaqHolonomy4D (shiftConfig v U) (x + v) μ ν = orientedPlaqHolonomy4D U x μ ν := by
    intro μ ν
    have hsh : ∀ α : Fin 4, shiftSite4D (x + v) α = shiftSite4D x α + v := fun α ↦ by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]
    unfold orientedPlaqHolonomy4D
    rw [hsh μ, hsh ν, shiftConfig_apply, shiftConfig_apply, shiftConfig_apply, shiftConfig_apply]
  unfold latticeCurvQuadRaw
  rw [hop i j, hop j i, hop k l, hop l k]

/-- A scaled observable minus the scale times its mean has expectation zero. -/
private lemma ymExpect4D_scaled_centred_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (c : ℝ) {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    ymExpect4D G s β N (fun U ↦ c * F U - c * ymExpect4D G s β N F) = 0 := by
  have hcF : Continuous (fun U : Link4D N → G ↦ c * F U) := continuous_const.mul hF
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hcF continuous_const,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N c F, sub_self]

/-- A finite combination of observables minus the same combination of their means has
    expectation zero. -/
private lemma ymExpect4D_comb_centred_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (F : ι → (Link4D N → G) → ℝ)
    (hF : ∀ q, Continuous (F q)) :
    ymExpect4D G s β N
      (fun U ↦ (∑ q, c q * F q U) - ∑ q, c q * ymExpect4D G s β N (F q)) = 0 := by
  have hcont : Continuous (fun U : Link4D N → G ↦ ∑ q, c q * F q U) :=
    continuous_finsetSum _ fun q _ ↦ continuous_const.mul (hF q)
  have hterm : ∀ q, ymExpect4D G s β N (fun U ↦ c q * F q U) =
      c q * ymExpect4D G s β N (F q) := fun q ↦
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (c q) (F q)
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hcont continuous_const,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N,
    Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ (fun q U ↦ c q * F q U)
      (fun q _ ↦ continuous_const.mul (hF q))]
  simp_rw [hterm]
  exact sub_self _

private lemma sum4_swap_pairs_mxc (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, f a b c d') =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, f c d' a b := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d', f a b c d') = ∑ a, ∑ c, ∑ b, ∑ d', f a b c d' :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h2 : (∑ a, ∑ b, ∑ d', f a b c d') = ∑ a, ∑ d', ∑ b, f a b c d' :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [h2, Finset.sum_comm]

/-- The index symmetries of a mixing applied to a four-index family that has them (the statement
    of the Glaser module's `curvQuadMix_sum_symmetries`, there private and for the raw curvature
    components, here for any family). -/
private lemma mixSum_symmetries
    (M_mix : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hr : ∀ a b c d' : Fin 4,
      r b a c d' = -r a b c d' ∧ r a b d' c = -r a b c d' ∧ r c d' a b = r a b c d')
    (i j k l : Fin 4)
    (hMix : ∀ a b c d' : Fin 4,
      M_mix j i k l b a c d' = M_mix i j k l a b c d' ∧
      M_mix i j l k a b d' c = M_mix i j k l a b c d' ∧
      M_mix k l i j c d' a b = M_mix i j k l a b c d') :
    (∑ a, ∑ b, ∑ c, ∑ d', M_mix j i k l a b c d' * r a b c d') =
      -(∑ a, ∑ b, ∑ c, ∑ d', M_mix i j k l a b c d' * r a b c d') ∧
    (∑ a, ∑ b, ∑ c, ∑ d', M_mix i j l k a b c d' * r a b c d') =
      -(∑ a, ∑ b, ∑ c, ∑ d', M_mix i j k l a b c d' * r a b c d') ∧
    (∑ a, ∑ b, ∑ c, ∑ d', M_mix k l i j a b c d' * r a b c d') =
      ∑ a, ∑ b, ∑ c, ∑ d', M_mix i j k l a b c d' * r a b c d' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [(hMix a b c d').1, (hr a b c d').1, mul_neg]
  · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [(hMix a b c d').2.1, (hr a b c d').2.1, mul_neg]
  · rw [sum4_swap_pairs_mxc (fun a b c d' ↦ M_mix k l i j a b c d' * r a b c d')]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [(hMix a b c d').2.2, (hr a b c d').2.2]

/-! ## Section 3 (`MXC2`). The two towers on the channels -/

/-- **`MXC2`, first part (`mcMixCentered_latticeChannelObs_eq_of_not_curvQuad`).** A channel that
    is not a curvature tag has the same lattice observable under the new tower and under
    `mcFullyCenteredRenormTower4D`. -/
theorem mcMixCentered_latticeChannelObs_eq_of_not_curvQuad
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (α : FullChannelIdx4D)
    (hα : ∀ i j k l : Fin 4, α ≠ embedTag4D (.curvQuad i j k l)) (m : ℕ) :
    latticeChannelObs4D C R_aux N_lat φ_0pp
        (mcMixCenteredRenormTower4D C N_lat β_lat base) α m =
      latticeChannelObs4D C R_aux N_lat φ_0pp
        (mcFullyCenteredRenormTower4D C N_lat β_lat base) α m := by
  rcases α with t | w | p | p
  · cases t with
    | scalar0pp => rfl
    | pseudoscalar0mp => rfl
    | stress2pp μ ν => rfl
    | curvQuad i j k l => exact absurd rfl (hα i j k l)
  · rfl
  · rfl
  · rfl

/-- **`MXC2`, second part (`mcMixCentered_latticeChannelObs_eq_of_mix_zero`).** If the mixing of
    the base tower is zero, every channel has the same lattice observable under the new tower and
    under `mcFullyCenteredRenormTower4D`. -/
theorem mcMixCentered_latticeChannelObs_eq_of_mix_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D)
    (hMix_zero : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base.curvQuadMix i j k l m a b c d' = 0)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
    (U : Link4D (cube4 (N_lat m)) → G) :
    latticeChannelObs4D C R_aux N_lat φ_0pp
        (mcMixCenteredRenormTower4D C N_lat β_lat base) α m x U =
      latticeChannelObs4D C R_aux N_lat φ_0pp
        (mcFullyCenteredRenormTower4D C N_lat β_lat base) α m x U := by
  rcases α with t | w | p | p
  · cases t with
    | scalar0pp => rfl
    | pseudoscalar0mp => rfl
    | stress2pp μ ν => rfl
    | curvQuad i j k l =>
        change base.Z_curvQuad i j k l m * latticeCurvQuadRaw C.rep i j k l x U +
            (∑ a, ∑ b, ∑ c, ∑ d', base.curvQuadMix i j k l m a b c d' *
              latticeCurvQuadRaw C.rep a b c d' x U) +
            (0 : ℝ) * φ_0pp m x U -
            (base.Z_curvQuad i j k l m *
                fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (latticeCurvQuadRaw C.rep i j k l) +
              ∑ a, ∑ b, ∑ c, ∑ d', base.curvQuadMix i j k l m a b c d' *
                fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (latticeCurvQuadRaw C.rep a b c d')) =
          base.Z_curvQuad i j k l m * latticeCurvQuadRaw C.rep i j k l x U +
            (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
              (0 : ℝ) * latticeCurvQuadRaw C.rep a b c d' x U) +
            (0 : ℝ) * φ_0pp m x U -
            base.Z_curvQuad i j k l m *
              fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                (latticeCurvQuadRaw C.rep i j k l)
        simp [hMix_zero]
  · rfl
  · rfl
  · rfl

/-! ## Section 4 (`MXC3`). Every tag has expectation zero -/

/-- **`MXC3` (`mcMixCenteredRenormTower_primary_expect_eq_zero`).** For a continuous scalar field
    of mean zero, under the new tower each of the 274 tags has expectation zero at every level
    and every site, and the diagonal stress channels sum to the trace term. -/
theorem mcMixCenteredRenormTower_primary_expect_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x))
    (hφ_mean0 : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (φ_0pp m x) = 0) :
    let P_mix := mcMixCenteredRenormTower4D C N_lat β_lat base
    (∀ (t : CurvatureChannelTag4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (latticeChannelObs4D C R_aux N_lat φ_0pp P_mix (embedTag4D t) m x) = 0) ∧
    (∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      (∑ μ : Fin 4, latticeChannelObs4D C R_aux N_lat φ_0pp P_mix
          (embedTag4D (.stress2pp μ μ)) m x U) =
        base.Z_trace_mix m * φ_0pp m x U) := by
  intro P_mix
  have hold := mcFullyCenteredRenormTower_primary_expect_eq_zero C R_aux N_lat β_lat base
    φ_0pp hφ_cont hφ_mean0
  refine ⟨fun t m x ↦ ?_, fun m x U ↦ hold.2.2.2.1 m x U⟩
  cases t with
  | scalar0pp => exact hold.2.2.1 .scalar0pp m x
  | pseudoscalar0mp => exact hold.2.2.1 .pseudoscalar0mp m x
  | stress2pp μ ν => exact hold.2.2.1 (.stress2pp μ ν) m x
  | curvQuad i j k l =>
      have hs := C.continuous_wilsonPlaq
      have hrawc : ∀ a b c d' : Fin 4,
          Continuous (latticeCurvQuadRaw C.rep a b c d' x) :=
        fun a b c d' ↦ continuous_latticeCurvQuadRaw C.rep a b c d' x
      have hmean : ∀ a b c d' : Fin 4,
          ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep a b c d' x) =
            fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep a b c d') :=
        fun a b c d' ↦ ymExpect4D_site_const (G := G) (N := cube4 (N_lat m)) C.wilsonPlaq
          (β_lat m) (latticeCurvQuadRaw C.rep a b c d')
          (latticeCurvQuadRaw_shift_mxc C.rep a b c d') x
      have hfn : latticeChannelObs4D C R_aux N_lat φ_0pp P_mix
            (embedTag4D (.curvQuad i j k l)) m x =
          fun U ↦
            (base.Z_curvQuad i j k l m * latticeCurvQuadRaw C.rep i j k l x U -
              base.Z_curvQuad i j k l m *
                ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (latticeCurvQuadRaw C.rep i j k l x)) +
            ((∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
                base.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2 *
                  latticeCurvQuadRaw C.rep q.1 q.2.1 q.2.2.1 q.2.2.2 x U) -
              ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
                base.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2 *
                  ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                    (latticeCurvQuadRaw C.rep q.1 q.2.1 q.2.2.1 q.2.2.2 x)) := by
        funext U
        change base.Z_curvQuad i j k l m * latticeCurvQuadRaw C.rep i j k l x U +
            (∑ a, ∑ b, ∑ c, ∑ d', base.curvQuadMix i j k l m a b c d' *
              latticeCurvQuadRaw C.rep a b c d' x U) +
            (0 : ℝ) * φ_0pp m x U -
            (base.Z_curvQuad i j k l m *
                fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (latticeCurvQuadRaw C.rep i j k l) +
              ∑ a, ∑ b, ∑ c, ∑ d', base.curvQuadMix i j k l m a b c d' *
                fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (latticeCurvQuadRaw C.rep a b c d')) = _
        simp only [Fintype.sum_prod_type, hmean]
        ring
      have hc1 : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
          base.Z_curvQuad i j k l m * latticeCurvQuadRaw C.rep i j k l x U -
            base.Z_curvQuad i j k l m *
              ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                (latticeCurvQuadRaw C.rep i j k l x)) :=
        (continuous_const.mul (hrawc i j k l)).sub continuous_const
      have hc2 : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
          (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              base.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2 *
                latticeCurvQuadRaw C.rep q.1 q.2.1 q.2.2.1 q.2.2.2 x U) -
            ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              base.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2 *
                ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (latticeCurvQuadRaw C.rep q.1 q.2.1 q.2.2.1 q.2.2.2 x)) :=
        (continuous_finsetSum _ fun q _ ↦
          continuous_const.mul (hrawc q.1 q.2.1 q.2.2.1 q.2.2.2)).sub continuous_const
      have h1 := ymExpect4D_scaled_centred_eq_zero hs (β_lat m) (cube4 (N_lat m))
        (base.Z_curvQuad i j k l m) (hrawc i j k l)
      have h2 := ymExpect4D_comb_centred_eq_zero hs (β_lat m) (cube4 (N_lat m))
        (fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          base.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2)
        (fun q ↦ latticeCurvQuadRaw C.rep q.1 q.2.1 q.2.2.1 q.2.2.2 x)
        (fun q ↦ hrawc q.1 q.2.1 q.2.2.1 q.2.2.2)
      rw [hfn]
      exact (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs (β_lat m) (cube4 (N_lat m))
        hc1 hc2).trans ((congrArg₂ (· + ·) h1 h2).trans (add_zero (0 : ℝ)))

/-! ## Section 5 (`MXC4`). The index symmetries -/

/-- **`MXC4` (`mcMixCenteredRenormTower_mix_and_sub_symmetries`).** If the scales and the mixing
    of the base tower have the three index symmetries, then under the new tower: the trace
    subtraction and the trace term are zero, the mixing and the subtraction have the three index
    symmetries, and so has the curvature observable at every level, site and configuration. -/
theorem mcMixCenteredRenormTower_mix_and_sub_symmetries
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D)
    (hZ_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      base.Z_curvQuad j i k l m = base.Z_curvQuad i j k l m ∧
      base.Z_curvQuad i j l k m = base.Z_curvQuad i j k l m ∧
      base.Z_curvQuad k l i j m = base.Z_curvQuad i j k l m)
    (hMix_symm : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base.curvQuadMix j i k l m b a c d' = base.curvQuadMix i j k l m a b c d' ∧
      base.curvQuadMix i j l k m a b d' c = base.curvQuadMix i j k l m a b c d' ∧
      base.curvQuadMix k l i j m c d' a b = base.curvQuadMix i j k l m a b c d') :
    let P_mix := mcMixCenteredRenormTower4D C N_lat β_lat base
    (∀ m : ℕ, P_mix.c_trace_sub m = 0) ∧
    (∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      P_mix.curvQuadMix j i k l m b a c d' = P_mix.curvQuadMix i j k l m a b c d' ∧
      P_mix.curvQuadMix i j l k m a b d' c = P_mix.curvQuadMix i j k l m a b c d' ∧
      P_mix.curvQuadMix k l i j m c d' a b = P_mix.curvQuadMix i j k l m a b c d') ∧
    (∀ (i j k l : Fin 4) (m : ℕ), P_mix.c_curvQuad_trace i j k l m = 0) ∧
    (∀ (i j k l : Fin 4) (m : ℕ),
      P_mix.c_curvQuad_sub j i k l m = -P_mix.c_curvQuad_sub i j k l m ∧
      P_mix.c_curvQuad_sub i j l k m = -P_mix.c_curvQuad_sub i j k l m ∧
      P_mix.c_curvQuad_sub k l i j m = P_mix.c_curvQuad_sub i j k l m) ∧
    (∀ (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
      (i j k l : Fin 4) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      latticeChannelObs4D C R_aux N_lat φ_0pp P_mix (embedTag4D (.curvQuad j i k l)) m x U =
        -latticeChannelObs4D C R_aux N_lat φ_0pp P_mix (embedTag4D (.curvQuad i j k l)) m x U ∧
      latticeChannelObs4D C R_aux N_lat φ_0pp P_mix (embedTag4D (.curvQuad i j l k)) m x U =
        -latticeChannelObs4D C R_aux N_lat φ_0pp P_mix (embedTag4D (.curvQuad i j k l)) m x U ∧
      latticeChannelObs4D C R_aux N_lat φ_0pp P_mix (embedTag4D (.curvQuad k l i j)) m x U =
        latticeChannelObs4D C R_aux N_lat φ_0pp P_mix (embedTag4D (.curvQuad i j k l)) m x U) := by
  intro P_mix
  -- the means of the raw components have the three index symmetries
  have hμ : ∀ (m : ℕ) (a b c d' : Fin 4),
      fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (latticeCurvQuadRaw C.rep b a c d') =
        -fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (latticeCurvQuadRaw C.rep a b c d') ∧
      fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (latticeCurvQuadRaw C.rep a b d' c) =
        -fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (latticeCurvQuadRaw C.rep a b c d') ∧
      fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (latticeCurvQuadRaw C.rep c d' a b) =
        fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (latticeCurvQuadRaw C.rep a b c d') := by
    intro m a b c d'
    have hsymm := fun U : Link4D (cube4 (N_lat m)) → G ↦
      latticeCurvQuadRaw_gauge_inv_and_symm C.rep a b c d' (0 : Site4D (cube4 (N_lat m)))
        (fun _ ↦ 1) U
    refine ⟨?_, ?_, ?_⟩
    · unfold fieldMean
      have hpt : latticeCurvQuadRaw C.rep b a c d' (0 : Site4D (cube4 (N_lat m))) =
          fun U ↦ -latticeCurvQuadRaw C.rep a b c d' 0 U := funext fun U ↦ (hsymm U).2.1
      rw [hpt, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_neg G C.wilsonPlaq (β_lat m)
        (cube4 (N_lat m))]
    · unfold fieldMean
      have hpt : latticeCurvQuadRaw C.rep a b d' c (0 : Site4D (cube4 (N_lat m))) =
          fun U ↦ -latticeCurvQuadRaw C.rep a b c d' 0 U := funext fun U ↦ (hsymm U).2.2.1
      rw [hpt, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_neg G C.wilsonPlaq (β_lat m)
        (cube4 (N_lat m))]
    · unfold fieldMean
      have hpt : latticeCurvQuadRaw C.rep c d' a b (0 : Site4D (cube4 (N_lat m))) =
          latticeCurvQuadRaw C.rep a b c d' 0 := funext fun U ↦ (hsymm U).2.2.2
      rw [hpt]
  have hsub : ∀ (i j k l : Fin 4) (m : ℕ),
      P_mix.c_curvQuad_sub j i k l m = -P_mix.c_curvQuad_sub i j k l m ∧
      P_mix.c_curvQuad_sub i j l k m = -P_mix.c_curvQuad_sub i j k l m ∧
      P_mix.c_curvQuad_sub k l i j m = P_mix.c_curvQuad_sub i j k l m := by
    intro i j k l m
    have hs4 := mixSum_symmetries
      (fun i j k l a b c d' ↦ base.curvQuadMix i j k l m a b c d')
      (fun a b c d' ↦ fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (latticeCurvQuadRaw C.rep a b c d'))
      (fun a b c d' ↦ hμ m a b c d') i j k l (fun a b c d' ↦ hMix_symm i j k l m a b c d')
    beta_reduce at hs4
    refine ⟨?_, ?_, ?_⟩
    · change base.Z_curvQuad j i k l m *
            fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep j i k l) +
          (∑ a, ∑ b, ∑ c, ∑ d', base.curvQuadMix j i k l m a b c d' *
            fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep a b c d')) =
        -(base.Z_curvQuad i j k l m *
            fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep i j k l) +
          ∑ a, ∑ b, ∑ c, ∑ d', base.curvQuadMix i j k l m a b c d' *
            fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep a b c d'))
      rw [(hZ_symm i j k l m).1, (hμ m i j k l).1, hs4.1]
      ring
    · change base.Z_curvQuad i j l k m *
            fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep i j l k) +
          (∑ a, ∑ b, ∑ c, ∑ d', base.curvQuadMix i j l k m a b c d' *
            fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep a b c d')) =
        -(base.Z_curvQuad i j k l m *
            fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep i j k l) +
          ∑ a, ∑ b, ∑ c, ∑ d', base.curvQuadMix i j k l m a b c d' *
            fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep a b c d'))
      rw [(hZ_symm i j k l m).2.1, (hμ m i j k l).2.1, hs4.2.1]
      ring
    · change base.Z_curvQuad k l i j m *
            fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep k l i j) +
          (∑ a, ∑ b, ∑ c, ∑ d', base.curvQuadMix k l i j m a b c d' *
            fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep a b c d')) =
        base.Z_curvQuad i j k l m *
            fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep i j k l) +
          ∑ a, ∑ b, ∑ c, ∑ d', base.curvQuadMix i j k l m a b c d' *
            fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep a b c d')
      rw [(hZ_symm i j k l m).2.2, (hμ m i j k l).2.2, hs4.2.2]
  have hobs : ∀ (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
      (i j k l : Fin 4) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      latticeChannelObs4D C R_aux N_lat φ_0pp P_mix (embedTag4D (.curvQuad i j k l)) m x U =
        base.Z_curvQuad i j k l m * latticeCurvQuadRaw C.rep i j k l x U +
          (∑ a, ∑ b, ∑ c, ∑ d', base.curvQuadMix i j k l m a b c d' *
            latticeCurvQuadRaw C.rep a b c d' x U) -
          P_mix.c_curvQuad_sub i j k l m := by
    intro φ_0pp i j k l m x U
    change base.Z_curvQuad i j k l m * latticeCurvQuadRaw C.rep i j k l x U +
        (∑ a, ∑ b, ∑ c, ∑ d', base.curvQuadMix i j k l m a b c d' *
          latticeCurvQuadRaw C.rep a b c d' x U) +
        (0 : ℝ) * φ_0pp m x U - P_mix.c_curvQuad_sub i j k l m = _
    rw [zero_mul, add_zero]
  refine ⟨fun _ ↦ rfl, hMix_symm, fun _ _ _ _ _ ↦ rfl, hsub, fun φ_0pp i j k l m x U ↦ ?_⟩
  have hraw := fun a b c d' : Fin 4 ↦
    latticeCurvQuadRaw_gauge_inv_and_symm C.rep a b c d' x (fun _ ↦ 1) U
  have hr4 := mixSum_symmetries
    (fun i j k l a b c d' ↦ base.curvQuadMix i j k l m a b c d')
    (fun a b c d' ↦ latticeCurvQuadRaw C.rep a b c d' x U)
    (fun a b c d' ↦ ⟨(hraw a b c d').2.1, (hraw a b c d').2.2.1, (hraw a b c d').2.2.2⟩)
    i j k l (fun a b c d' ↦ hMix_symm i j k l m a b c d')
  beta_reduce at hr4
  refine ⟨?_, ?_, ?_⟩
  · rw [hobs, hobs, (hZ_symm i j k l m).1, (hraw i j k l).2.1, hr4.1, (hsub i j k l m).1]
    ring
  · rw [hobs, hobs, (hZ_symm i j k l m).2.1, (hraw i j k l).2.2.1, hr4.2.1, (hsub i j k l m).2.1]
    ring
  · rw [hobs, hobs, (hZ_symm i j k l m).2.2, (hraw i j k l).2.2.2, hr4.2.2, (hsub i j k l m).2.2]

/-! ## Section 6 (`MXC5`). The limit: index symmetries and vacuum orthogonality -/

/-- **`MXC5` (`mcMixCenteredRenormTower_curvQuad_sub_and_vac_orthog`).** The second part of
    `MCGS1a` for the tower that keeps the mixing. If the scales and the mixing of the base tower
    have the three index symmetries, then in every limit `S_mix` of the lattice functionals of
    the new tower with a forward-tube bridge: the curvature channel states have the three index
    symmetries, and every tag has the zero one-point functional, the zero tube function at no
    difference variable, and a channel state orthogonal to the vacuum. -/
theorem mcMixCenteredRenormTower_curvQuad_sub_and_vac_orthog
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D)
    (hZ_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      base.Z_curvQuad j i k l m = base.Z_curvQuad i j k l m ∧
      base.Z_curvQuad i j l k m = base.Z_curvQuad i j k l m ∧
      base.Z_curvQuad k l i j m = base.Z_curvQuad i j k l m)
    (hMix_symm : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base.curvQuadMix j i k l m b a c d' = base.curvQuadMix i j k l m a b c d' ∧
      base.curvQuadMix i j l k m a b d' c = base.curvQuadMix i j k l m a b c d' ∧
      base.curvQuadMix k l i j m c d' a b = base.curvQuadMix i j k l m a b c d') :
    let P_mix := mcMixCenteredRenormTower4D C N_lat β_lat base
    ∀ (a_lat : ℕ → ℝ)
      (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ),
      (∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x)) →
      (∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))),
        ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (φ_0pp m x) = 0) →
      ∀ (wickPhase_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → ℂ),
        (∀ s, ‖wickPhase_inr s‖ = 1) →
        ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
            Tendsto (fun m : ℕ ↦
              latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun r ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P_mix (αs r) m) F_s.1)
              atTop (𝓝 (S_mix n αs F_s))) →
          ∀ (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
            (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
              DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
            (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
              HasBoundedImTubePolyBound m (tubeFn_mixed m αs)),
            (∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
              (F_s : OffDiagSchwartzSubmodule (m + 1)),
              (∀ x : SpacetimeN (m + 1), F_s.1 x ≠ 0 →
                ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
              (∏ r : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs r)) *
                  S_mix (m + 1) αs F_s =
                ∫ x : SpacetimeN (m + 1), F_s.1 x * tubeFn_mixed m αs (wickDiff m x)) →
            ∀ (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly)),
              let W_mix := boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly
              let ch := mcGNSChannelState W_mix hpos_W
              let Ω_f := mcGNSVacuum W_mix hpos_W
              ((∀ i j k l : Fin 4,
                  ch (embedTag4D (.curvQuad j i k l)) =
                    -ch (embedTag4D (.curvQuad i j k l))) ∧
                (∀ i j k l : Fin 4,
                  ch (embedTag4D (.curvQuad i j l k)) =
                    -ch (embedTag4D (.curvQuad i j k l))) ∧
                (∀ i j k l : Fin 4,
                  ch (embedTag4D (.curvQuad k l i j)) =
                    ch (embedTag4D (.curvQuad i j k l)))) ∧
              (∀ t : CurvatureChannelTag4D,
                (∀ F_s : OffDiagSchwartzSubmodule 1, S_mix 1 ![embedTag4D t] F_s = 0) ∧
                (∀ ζ : Fin 0 → Fin 4 → ℂ, tubeFn_mixed 0 ![embedTag4D t] ζ = 0) ∧
                (∀ f : SchwartzMap Spacetime4 ℂ, ⟪Ω_f, ch (embedTag4D t) f⟫_ℂ = 0)) := by
  intro P_mix a_lat φ_0pp hφ_cont hφ_mean0 wickPhase_inr hw_norm S_mix hLat_mix
    tubeFn_mixed hHolo hPoly hBridge hpos_W
  have hfacts := mcMixCenteredRenormTower_mix_and_sub_symmetries C R_aux N_lat β_lat base
    hZ_symm hMix_symm
  have hcurv_ch := curvQuad_channelState_symmetries_with_sub C R_aux N_lat a_lat β_lat φ_0pp
    P_mix hZ_symm hfacts.2.1 hfacts.2.2.1 hfacts.2.2.2.1
    wickPhase_inr hw_norm S_mix hLat_mix tubeFn_mixed hHolo hPoly hBridge hpos_W
  have hexp0 := (mcMixCenteredRenormTower_primary_expect_eq_zero C R_aux N_lat β_lat base
    φ_0pp hφ_cont hφ_mean0).1
  refine ⟨hcurv_ch, fun t ↦ ?_⟩
  have hS1_zero : ∀ F_s : OffDiagSchwartzSubmodule 1, S_mix 1 ![embedTag4D t] F_s = 0 := by
    intro F_s
    have hlat0 : ∀ m : ℕ,
        latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) 1
          (fun r ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P_mix (![embedTag4D t] r) m) F_s.1 =
          0 := by
      intro m
      rw [latticeMixedSchwinger_apply_siteCorr]
      have hcorr0 : ∀ y : SpacetimeN 1,
          latticeMixedSiteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) 1
            (fun r ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P_mix (![embedTag4D t] r) m) y =
            0 := by
        intro y
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
        exact hexp0 t m _
      simp_rw [hcorr0, Complex.ofReal_zero, mul_zero, integral_zero]
    exact tendsto_nhds_unique (hLat_mix 1 ![embedTag4D t] F_s)
      (tendsto_const_nhds.congr fun m ↦ (hlat0 m).symm)
  have hT0_zero : ∀ ζ : Fin 0 → Fin 4 → ℂ, tubeFn_mixed 0 ![embedTag4D t] ζ = 0 := by
    intro ζ
    refine eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero (hHolo 0 ![embedTag4D t])
      (fun G_s {_τ₀} _hτ₀ _hgap ↦ ?_) ζ (fun j ↦ j.elim0)
    have hb := hBridge 0 ![embedTag4D t] G_s (fun _ _ j ↦ j.elim0)
    rw [hS1_zero G_s, mul_zero] at hb
    exact hb.symm
  have hW1_zero : ∀ F : SchwartzMap (SpacetimeN 1) ℂ,
      boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly 1 ![embedTag4D t] F = 0 := by
    intro F
    have hbdry := (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hHolo hPoly).2.1
      0 ![embedTag4D t] timeAxisEta timeAxisEta_mem_forwardCone4D F
    have hev0 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (∫ x : SpacetimeN 1, F x *
          tubeFn_mixed 0 ![embedTag4D t] (minkowskiTubeDiff 0 timeAxisEta ε x)) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp_rw [hT0_zero _, mul_zero, integral_zero]
    exact tendsto_nhds_unique hbdry (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
  refine ⟨hS1_zero, hT0_zero, fun f ↦ ?_⟩
  let f1 := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f
  change ⟪mcGNSVacuum _ hpos_W, mcGNSState _ hpos_W 1 ![embedTag4D t] f1⟫_ℂ = 0
  have hvac : mcGNSVacuum _ hpos_W =
      mcGNSState _ hpos_W 0 Fin.elim0
        (schwartzProdOfCpt 0 1 Fin.elim0 one_pos (fun k ↦ Fin.elim0 k)) := by
    rw [mcGNSState_zero]
    have h1 : schwartzProdOfCpt 0 1 Fin.elim0 one_pos (fun k ↦ Fin.elim0 k) 0 = 1 := by
      rw [schwartzProdOfCpt_apply]; simp
    rw [h1, one_smul]
  rw [hvac, mcGNSState_inner_general]
  have hα : Fin.append (fun k : Fin 0 ↦ Fin.elim0 (Fin.rev k)) ![embedTag4D t] =
      ![embedTag4D t] := by
    funext k; fin_cases k; rfl
  rw [hα]
  exact hW1_zero _

end

end Aperanton.MixCenteredCurvatureRenormTower4D
