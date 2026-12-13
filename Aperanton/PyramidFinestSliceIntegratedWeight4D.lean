/-
  Aperanton.PyramidFinestSliceIntegratedWeight4D
  The pyramid's conditional mean is the conditional mean over the pyramid's links of the
  coarser levels, under the weight in which the finest slice is integrated, of the conditional
  mean over the finest slice; and the weight of the integrated finest slice is the product of
  the coarser kernels times a one-rung partition integral.
-/
import Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
import Aperanton.LadderDisjointSetsMarginalWeightRule4D

/-!
# The pyramid with its finest slice integrated

Roots 893, 894 and 895 are composed on the pyramid of root 566.

WHAT THE MODULE PROVES.

* `PFS0` (`trajCondExpect_congr_pred`). The conditional mean over a set of the ladder's links
  depends on the set only, not on the way membership is decided.
* `PFS1` (`stepSetPartition`, `trajCondPartition_finestLevel_eq`). The one-rung partition
  integral over a set `S` of fine links, `∫ stapledBlockKer(patch, Vc) · wilsonBoltzmann4D(patch)`;
  and for a set `P` of the ladder's links in the finest level,

      trajCondPartition P V ω =
        coarserKerProd V ω · stepSetPartition (finestLinkSet P) (level r of ω) (top of ω).

* `PFS2` (`pyrLowerPred`, `pyrLinkPred_iff_slice_or_lower`,
  `pyrCondExpect_eq_lower_mean_of_slice_mean`). THE PYRAMID WITH ITS FINEST SLICE INTEGRATED:

      pyrCondExpect F V ω =
        trajCondExpectW (trajCondPartition pyrSlicePred V) pyrLowerPred
          (trajCondExpect pyrSlicePred (F ∘ top) V) ω,

  the mean over the pyramid's links of the coarser levels, under the weight in which the finest
  slice is integrated, of the conditional mean over the finest slice.

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure, every continuous `s`,
every sequence `aSeq` and coupling `β₀`; `PFS0`, `PFS1` on every coarsest box with nonzero
sides, `PFS1` for every number `r + 1 ≥ 1` of block steps; `PFS2` on the coarsest boxes
`cube4 M`, every number of block steps, every coarse radius and centre, every continuous `F`.
-/

set_option autoImplicit false

namespace Aperanton.PyramidFinestSliceIntegratedWeight4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.LadderDisjointSetsMarginalWeightRule4D

noncomputable section

/-! ## Section 0 (`PFS0`). The set, not the way membership is decided -/

/-- **`PFS0` (`trajCondExpect_congr_pred`).** Two sets of the ladder's links with the same
    members have the same conditional mean. -/
theorem trajCondExpect_congr_pred
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P P' : TrajLink4D Nc r → Prop) [i₁ : DecidablePred P] [i₂ : DecidablePred P']
    (h : ∀ q : TrajLink4D Nc r, P q ↔ P' q)
    (Ψ : (TrajLink4D Nc r → G) → ℝ) (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β₀ Nc r P Ψ V ω = trajCondExpect G s aSeq β₀ Nc r P' Ψ V ω := by
  have hP : P = P' := funext fun q ↦ propext (h q)
  subst hP
  have hi : i₁ = i₂ := Subsingleton.elim _ _
  subst hi
  rfl

/-! ## Section 1 (`PFS1`). The weight of an integrated set of the finest level -/

/-- The one-rung partition integral over the links of a set `S` of the fine lattice, given the
    coarse field `Vc` and the fine links off `S`. -/
def stepSetPartition (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  ∫ u : Subtype S → G,
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
      wilsonBoltzmann4D s β (patchLinks S u U)
      ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G))

/-- **`PFS1` (`trajCondPartition_finestLevel_eq`).** THE WEIGHT OF AN INTEGRATED SET OF THE
    FINEST LEVEL: the product of the kernels of the coarser block steps times the one-rung
    partition integral over the fine links of the set. -/
theorem trajCondPartition_finestLevel_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc (r + 1) → Prop) [DecidablePred P]
    (hP : ∀ p : TrajLink4D Nc (r + 1), P p → p.1.1 = r)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc (r + 1) → G) :
    trajCondPartition G s aSeq β₀ Nc (r + 1) P V ω =
      coarserKerProd G s aSeq Nc r V ω *
        stepSetPartition G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
          s (aSeq r) β₀ (finestLinkSet P)
          (trajLevelConfig V ω r (Nat.le_succ r)) (trajTopConfig V ω) := by
  have hmp := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Subtype P ↦ probHaar G) (finestLinkEquiv P hP)
  have hW : ∀ u : Subtype (finestLinkSet P) → G,
      iterTrajBoltzmann G s aSeq β₀ Nc (r + 1) V (patchTraj P
          (MeasurableEquiv.piCongrLeft (fun _ : Subtype P ↦ G) (finestLinkEquiv P hP) u) ω) =
        coarserKerProd G s aSeq Nc r V ω *
          (stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
              s (aSeq r) (patchLinks (finestLinkSet P) u (trajTopConfig V ω))
              (trajLevelConfig V ω r (Nat.le_succ r)) *
            wilsonBoltzmann4D s β₀ (patchLinks (finestLinkSet P) u (trajTopConfig V ω))) := by
    intro u
    rw [iterTrajBoltzmann_succ_eq, trajTopConfig_patchTraj_finest P hP V u ω,
      trajLevelConfig_patchTraj_of_le P hP V _ ω r (Nat.le_succ r) le_rfl]
    congr 1
    unfold coarserKerProd
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [trajLevelConfig_patchTraj_of_le P hP V _ ω (j.1 + 1) (Nat.le_succ_of_le j.isLt) j.isLt,
      trajLevelConfig_patchTraj_of_le P hP V _ ω j.1 (Nat.le_succ_of_le j.isLt.le) j.isLt.le]
  change (∫ y : Subtype P → G,
      iterTrajBoltzmann G s aSeq β₀ Nc (r + 1) V (patchTraj P y ω)
      ∂(Measure.pi (fun _ : Subtype P ↦ probHaar G))) = _
  unfold stepSetPartition
  rw [← hmp.integral_comp' (fun y : Subtype P → G ↦
    iterTrajBoltzmann G s aSeq β₀ Nc (r + 1) V (patchTraj P y ω)), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [hW u]

/-! ## Section 2 (`PFS2`). The pyramid with its finest slice integrated -/

/-- The links of the pyramid at the levels below the finest. -/
def pyrLowerPred (M r R : ℕ) (z : Site4D (cube4 M)) (p : TrajLink4D (cube4 M) r) : Prop :=
  pyrLinkPred M r R z p ∧ ¬ (p.1.1 + 1 = r)

instance instDecidablePredPyrLowerPred (M r R : ℕ) (z : Site4D (cube4 M)) :
    DecidablePred (pyrLowerPred M r R z) :=
  fun p ↦ inferInstanceAs (Decidable (pyrLinkPred M r R z p ∧ ¬ (p.1.1 + 1 = r)))

/-- The pyramid's links are its finest slice and its links of the coarser levels. -/
theorem pyrLinkPred_iff_slice_or_lower (M r R : ℕ) (z : Site4D (cube4 M))
    (q : TrajLink4D (cube4 M) r) :
    pyrLinkPred M r R z q ↔ (pyrSlicePred M r R z q ∨ pyrLowerPred M r R z q) := by
  constructor
  · intro h
    by_cases hl : q.1.1 + 1 = r
    · exact Or.inl ⟨h, hl⟩
    · exact Or.inr ⟨h, hl⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1

/-- **`PFS2` (`pyrCondExpect_eq_lower_mean_of_slice_mean`).** THE PYRAMID WITH ITS FINEST SLICE
    INTEGRATED: THE PYRAMID'S CONDITIONAL MEAN IS THE CONDITIONAL MEAN OVER ITS LINKS OF THE
    COARSER LEVELS, UNDER THE WEIGHT IN WHICH THE FINEST SLICE IS INTEGRATED, OF THE CONDITIONAL
    MEAN OVER THE FINEST SLICE. -/
theorem pyrCondExpect_eq_lower_mean_of_slice_mean
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F)
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) :
    pyrCondExpect G s aSeq β₀ M r R z F V ω =
      trajCondExpectW G (cube4 M) r
        (trajCondPartition G s aSeq β₀ (cube4 M) r (pyrSlicePred M r R z) V)
        (pyrLowerPred M r R z)
        (trajCondExpect G s aSeq β₀ (cube4 M) r (pyrSlicePred M r R z)
          (fun ω' ↦ F (trajTopConfig V ω')) V) ω := by
  have hΨ : Continuous (fun ω' : TrajLink4D (cube4 M) r → G ↦ F (trajTopConfig V ω')) :=
    hF.comp (continuous_trajTopConfig G V)
  have hΦ : Continuous (trajCondExpect G s aSeq β₀ (cube4 M) r (pyrSlicePred M r R z)
      (fun ω' ↦ F (trajTopConfig V ω')) V) :=
    (continuous_trajCondExpect G hs aSeq β₀ (cube4 M) r (pyrSlicePred M r R z) V hΨ).2
  have hΦ_off : ∀ ω₁ ω₂ : TrajLink4D (cube4 M) r → G,
      (∀ q : TrajLink4D (cube4 M) r, ¬ pyrSlicePred M r R z q → ω₁ q = ω₂ q) →
      trajCondExpect G s aSeq β₀ (cube4 M) r (pyrSlicePred M r R z)
          (fun ω' ↦ F (trajTopConfig V ω')) V ω₁ =
        trajCondExpect G s aSeq β₀ (cube4 M) r (pyrSlicePred M r R z)
          (fun ω' ↦ F (trajTopConfig V ω')) V ω₂ :=
    fun ω₁ ω₂ h ↦ trajCondExpect_congr_off G s aSeq β₀ (cube4 M) r (pyrSlicePred M r R z)
      (fun ω' ↦ F (trajTopConfig V ω')) V h
  have hdisj : ∀ q : TrajLink4D (cube4 M) r,
      pyrSlicePred M r R z q → ¬ pyrLowerPred M r R z q := fun q h1 h2 ↦ h2.2 h1.2
  rw [pyrCondExpect_eq_trajCondExpect_slice G hs aSeq β₀ M r R z hF V ω,
    trajCondExpect_congr_pred G s aSeq β₀ (cube4 M) r (pyrLinkPred M r R z)
      (fun q ↦ pyrSlicePred M r R z q ∨ pyrLowerPred M r R z q)
      (pyrLinkPred_iff_slice_or_lower M r R z) _ V ω]
  exact trajCondExpect_union_eq_trajCondExpectW G hs aSeq β₀ (cube4 M) r
    (pyrSlicePred M r R z) (pyrLowerPred M r R z) hdisj V hΦ hΦ_off ω

end

end Aperanton.PyramidFinestSliceIntegratedWeight4D
