/-
  Aperanton.LadderDisjointSetsMarginalWeightRule4D
  For two disjoint sets of the ladder's links, the integral of a patched function over their
  union is the iterated integral; so the conditional mean over the union of a function that
  does not read the first set is the conditional mean over the second set under the weight in
  which the first set is integrated.
-/
import Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D

/-!
# The marginal-weight rule for two disjoint sets of the ladder's links

Root 893 gives the conditional mean over any set of the ladder's links and its tower rule. This
module integrates one set into the weight, inside ONE trajectory space.

WHAT THE MODULE PROVES.

* `LDM0` (`trajCondExpectW`, `trajCondExpectW_iterTrajBoltzmann`). The conditional mean over
  the links of a set under a general weight on trajectories; with the ladder's weight it is
  `trajCondExpect`.
* `LDM1` (`integral_patchTraj_union_eq`). FUBINI FOR PATCHES: for disjoint `P_a`, `P_b` and a
  continuous `g`,

      ∫ g(patch_{a∪b} u ω) du = ∫ ∫ g(patch_a u_a (patch_b u_b ω)) du_a du_b.

* `LDM2` (`trajCondPartition_union_eq`, `trajCondExpect_union_eq_trajCondExpectW`). THE
  MARGINAL-WEIGHT RULE: the partition integral over `P_a ∪ P_b` is the integral over `P_b` of
  the partition integral over `P_a`; and for a continuous `Ψ` that does not read the links of
  `P_a`,

      trajCondExpect (P_a ∪ P_b) Ψ V ω =
        trajCondExpectW (trajCondPartition P_a V) P_b Ψ ω.

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure, every continuous `s`,
every sequence `aSeq` and coupling `β₀`, every coarsest box `Nc` with nonzero sides, every
number `r` of block steps, every pair of disjoint decidable sets of the ladder's links, every
continuous function of the trajectory (in `LDM2`: one that does not read the links of `P_a`).
-/

set_option autoImplicit false

namespace Aperanton.LadderDisjointSetsMarginalWeightRule4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D

noncomputable section

/-! ## Section 0 (`LDM0`). The conditional mean under a general weight -/

/-- The conditional mean of `Ψ` over the links of `P` under a weight on trajectories. -/
def trajCondExpectW (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (weight : (TrajLink4D Nc r → G) → ℝ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (Ψ : (TrajLink4D Nc r → G) → ℝ) (ω : TrajLink4D Nc r → G) : ℝ :=
  (∫ u_in : Subtype P → G,
      weight (patchTraj P u_in ω) * Ψ (patchTraj P u_in ω) ∂(trajSetHaar G Nc r P)) /
    (∫ u_in : Subtype P → G, weight (patchTraj P u_in ω) ∂(trajSetHaar G Nc r P))

/-- **`LDM0` (`trajCondExpectW_iterTrajBoltzmann`).** Under the ladder's weight the conditional
    mean with a general weight is `trajCondExpect`. -/
theorem trajCondExpectW_iterTrajBoltzmann
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (Ψ : (TrajLink4D Nc r → G) → ℝ) (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    trajCondExpectW G Nc r (iterTrajBoltzmann G s aSeq β₀ Nc r V) P Ψ ω =
      trajCondExpect G s aSeq β₀ Nc r P Ψ V ω :=
  rfl

/-! ## Section 1 (`LDM1`). Fubini for patches -/

/-- The links of two disjoint sets, as the links of their union. -/
def unionLinkEquiv {ι : Type*} (P_a P_b : ι → Prop) (hdisj : ∀ q : ι, P_a q → ¬ P_b q) :
    Subtype P_a ⊕ Subtype P_b ≃ Subtype (fun q ↦ P_a q ∨ P_b q) :=
  Equiv.ofBijective
    (Sum.elim (fun x ↦ ⟨x.1, Or.inl x.2⟩) (fun x ↦ ⟨x.1, Or.inr x.2⟩))
    ⟨by
      rintro (⟨q, ha⟩ | ⟨q, hb⟩) (⟨q', ha'⟩ | ⟨q', hb'⟩) h
      · have hq : q = q' := congrArg Subtype.val h
        subst hq
        rfl
      · have hq : q = q' := congrArg Subtype.val h
        subst hq
        exact absurd hb' (hdisj q ha)
      · have hq : q = q' := congrArg Subtype.val h
        subst hq
        exact absurd hb (hdisj q ha')
      · have hq : q = q' := congrArg Subtype.val h
        subst hq
        rfl,
     by
      rintro ⟨q, h | h⟩
      · exact ⟨Sum.inl ⟨q, h⟩, rfl⟩
      · exact ⟨Sum.inr ⟨q, h⟩, rfl⟩⟩

/-- **`LDM1` (`integral_patchTraj_union_eq`).** FUBINI FOR PATCHES OVER TWO DISJOINT SETS OF
    THE LADDER'S LINKS. -/
theorem integral_patchTraj_union_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P_a P_b : TrajLink4D Nc r → Prop) [DecidablePred P_a] [DecidablePred P_b]
    (hdisj : ∀ q : TrajLink4D Nc r, P_a q → ¬ P_b q)
    {g : (TrajLink4D Nc r → G) → ℝ} (hg : Continuous g) (ω : TrajLink4D Nc r → G) :
    (∫ u : Subtype (fun q ↦ P_a q ∨ P_b q) → G,
        g (patchTraj (fun q ↦ P_a q ∨ P_b q) u ω)
        ∂(trajSetHaar G Nc r (fun q ↦ P_a q ∨ P_b q))) =
      ∫ u_b : Subtype P_b → G, ∫ u_a : Subtype P_a → G,
        g (patchTraj P_a u_a (patchTraj P_b u_b ω))
        ∂(trajSetHaar G Nc r P_a) ∂(trajSetHaar G Nc r P_b) := by
  have hpa : IsProbabilityMeasure (trajSetHaar G Nc r P_a) := by
    unfold trajSetHaar; infer_instance
  have hpb : IsProbabilityMeasure (trajSetHaar G Nc r P_b) := by
    unfold trajSetHaar; infer_instance
  let idx : Subtype P_a ⊕ Subtype P_b ≃ Subtype (fun q ↦ P_a q ∨ P_b q) :=
    unionLinkEquiv P_a P_b hdisj
  let Θ : ((Subtype P_a → G) × (Subtype P_b → G)) ≃ᵐ
      (Subtype (fun q ↦ P_a q ∨ P_b q) → G) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Subtype P_a ⊕ Subtype P_b ↦ G)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Subtype (fun q ↦ P_a q ∨ P_b q) ↦ G) idx)
  have hΘ : MeasurePreserving Θ
      ((trajSetHaar G Nc r P_a).prod (trajSetHaar G Nc r P_b))
      (trajSetHaar G Nc r (fun q ↦ P_a q ∨ P_b q)) := by
    unfold trajSetHaar
    exact (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Subtype (fun q ↦ P_a q ∨ P_b q) ↦ probHaar G) idx).comp
      (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
        (fun _ : Subtype P_a ⊕ Subtype P_b ↦ probHaar G))
  have hpatch : ∀ (u_a : Subtype P_a → G) (u_b : Subtype P_b → G),
      patchTraj (fun q ↦ P_a q ∨ P_b q) (Θ (u_a, u_b)) ω =
        patchTraj P_a u_a (patchTraj P_b u_b ω) := by
    intro u_a u_b
    funext q
    by_cases ha : P_a q
    · rw [patchTraj_of_pos (fun q ↦ P_a q ∨ P_b q) _ ω (Or.inl ha),
        patchTraj_of_pos P_a u_a _ ha]
      change Equiv.piCongrLeft (fun _ : Subtype (fun q ↦ P_a q ∨ P_b q) ↦ G) idx
        ((Equiv.sumPiEquivProdPi (fun _ : Subtype P_a ⊕ Subtype P_b ↦ G)).symm (u_a, u_b))
        (idx (Sum.inl ⟨q, ha⟩)) = u_a ⟨q, ha⟩
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    · by_cases hb : P_b q
      · rw [patchTraj_of_pos (fun q ↦ P_a q ∨ P_b q) _ ω (Or.inr hb),
          patchTraj_of_neg P_a u_a _ ha, patchTraj_of_pos P_b u_b ω hb]
        change Equiv.piCongrLeft (fun _ : Subtype (fun q ↦ P_a q ∨ P_b q) ↦ G) idx
          ((Equiv.sumPiEquivProdPi (fun _ : Subtype P_a ⊕ Subtype P_b ↦ G)).symm (u_a, u_b))
          (idx (Sum.inr ⟨q, hb⟩)) = u_b ⟨q, hb⟩
        rw [Equiv.piCongrLeft_apply_apply]
        rfl
      · rw [patchTraj_of_neg (fun q ↦ P_a q ∨ P_b q) _ ω (fun h ↦ h.elim ha hb),
          patchTraj_of_neg P_a u_a _ ha, patchTraj_of_neg P_b u_b ω hb]
  have hin : Continuous (fun p : (Subtype P_a → G) × (Subtype P_b → G) ↦
      patchTraj P_b p.2 ω) :=
    (continuous_patchTraj_pair G P_b).comp
      ((continuous_const : Continuous
        fun _ : (Subtype P_a → G) × (Subtype P_b → G) ↦ ω).prodMk continuous_snd)
  have hout : Continuous (fun p : (Subtype P_a → G) × (Subtype P_b → G) ↦
      patchTraj P_a p.1 (patchTraj P_b p.2 ω)) :=
    (continuous_patchTraj_pair G P_a).comp (hin.prodMk continuous_fst)
  have hint : Integrable (fun p : (Subtype P_a → G) × (Subtype P_b → G) ↦
      g (patchTraj P_a p.1 (patchTraj P_b p.2 ω)))
      ((trajSetHaar G Nc r P_a).prod (trajSetHaar G Nc r P_b)) :=
    (hg.comp hout).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc (∫ u : Subtype (fun q ↦ P_a q ∨ P_b q) → G,
        g (patchTraj (fun q ↦ P_a q ∨ P_b q) u ω)
        ∂(trajSetHaar G Nc r (fun q ↦ P_a q ∨ P_b q)))
      = ∫ p : (Subtype P_a → G) × (Subtype P_b → G),
          g (patchTraj (fun q ↦ P_a q ∨ P_b q) (Θ p) ω)
          ∂((trajSetHaar G Nc r P_a).prod (trajSetHaar G Nc r P_b)) :=
        (hΘ.integral_comp' (fun u : Subtype (fun q ↦ P_a q ∨ P_b q) → G ↦
          g (patchTraj (fun q ↦ P_a q ∨ P_b q) u ω))).symm
    _ = ∫ p : (Subtype P_a → G) × (Subtype P_b → G),
          g (patchTraj P_a p.1 (patchTraj P_b p.2 ω))
          ∂((trajSetHaar G Nc r P_a).prod (trajSetHaar G Nc r P_b)) := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        change g (patchTraj (fun q ↦ P_a q ∨ P_b q) (Θ (p.1, p.2)) ω) =
          g (patchTraj P_a p.1 (patchTraj P_b p.2 ω))
        rw [hpatch p.1 p.2]
    _ = ∫ u_b : Subtype P_b → G, ∫ u_a : Subtype P_a → G,
          g (patchTraj P_a u_a (patchTraj P_b u_b ω))
          ∂(trajSetHaar G Nc r P_a) ∂(trajSetHaar G Nc r P_b) :=
        MeasureTheory.integral_prod_symm _ hint

/-! ## Section 2 (`LDM2`). The marginal-weight rule -/

/-- **`LDM2` (`trajCondPartition_union_eq`).** The partition integral over the union of two
    disjoint sets is the integral over the second set of the partition integral over the
    first. -/
theorem trajCondPartition_union_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P_a P_b : TrajLink4D Nc r → Prop) [DecidablePred P_a] [DecidablePred P_b]
    (hdisj : ∀ q : TrajLink4D Nc r, P_a q → ¬ P_b q)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    trajCondPartition G s aSeq β₀ Nc r (fun q ↦ P_a q ∨ P_b q) V ω =
      ∫ u_b : Subtype P_b → G,
        trajCondPartition G s aSeq β₀ Nc r P_a V (patchTraj P_b u_b ω)
        ∂(trajSetHaar G Nc r P_b) :=
  integral_patchTraj_union_eq G Nc r P_a P_b hdisj
    (continuous_iterTrajBoltzmann G hs aSeq β₀ Nc r V) ω

/-- **`LDM2` (`trajCondExpect_union_eq_trajCondExpectW`).** THE MARGINAL-WEIGHT RULE: THE
    CONDITIONAL MEAN OVER THE UNION OF TWO DISJOINT SETS, OF A FUNCTION THAT DOES NOT READ THE
    FIRST SET, IS THE CONDITIONAL MEAN OVER THE SECOND SET UNDER THE WEIGHT IN WHICH THE FIRST
    SET IS INTEGRATED. -/
theorem trajCondExpect_union_eq_trajCondExpectW
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P_a P_b : TrajLink4D Nc r → Prop) [DecidablePred P_a] [DecidablePred P_b]
    (hdisj : ∀ q : TrajLink4D Nc r, P_a q → ¬ P_b q)
    (V : Link4D Nc → G) {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ)
    (hΨ_off : ∀ ω₁ ω₂ : TrajLink4D Nc r → G,
      (∀ q : TrajLink4D Nc r, ¬ P_a q → ω₁ q = ω₂ q) → Ψ ω₁ = Ψ ω₂)
    (ω : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β₀ Nc r (fun q ↦ P_a q ∨ P_b q) Ψ V ω =
      trajCondExpectW G Nc r (trajCondPartition G s aSeq β₀ Nc r P_a V) P_b Ψ ω := by
  have hB := continuous_iterTrajBoltzmann G hs aSeq β₀ Nc r V
  have hBΨ : Continuous (fun ω' : TrajLink4D Nc r → G ↦
      iterTrajBoltzmann G s aSeq β₀ Nc r V ω' * Ψ ω') := hB.mul hΨ
  have hinner : ∀ u_b : Subtype P_b → G,
      (∫ u_a : Subtype P_a → G,
          iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P_a u_a (patchTraj P_b u_b ω)) *
            Ψ (patchTraj P_a u_a (patchTraj P_b u_b ω)) ∂(trajSetHaar G Nc r P_a)) =
        trajCondPartition G s aSeq β₀ Nc r P_a V (patchTraj P_b u_b ω) *
          Ψ (patchTraj P_b u_b ω) := by
    intro u_b
    have hΨc : ∀ u_a : Subtype P_a → G,
        Ψ (patchTraj P_a u_a (patchTraj P_b u_b ω)) = Ψ (patchTraj P_b u_b ω) :=
      fun u_a ↦ hΨ_off _ _ fun q hq ↦ patchTraj_of_neg P_a u_a _ hq
    simp_rw [hΨc]
    rw [integral_mul_const]
    rfl
  have hnum : (∫ u : Subtype (fun q ↦ P_a q ∨ P_b q) → G,
        iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj (fun q ↦ P_a q ∨ P_b q) u ω) *
          Ψ (patchTraj (fun q ↦ P_a q ∨ P_b q) u ω)
        ∂(trajSetHaar G Nc r (fun q ↦ P_a q ∨ P_b q))) =
      ∫ u_b : Subtype P_b → G,
        trajCondPartition G s aSeq β₀ Nc r P_a V (patchTraj P_b u_b ω) *
          Ψ (patchTraj P_b u_b ω) ∂(trajSetHaar G Nc r P_b) :=
    (integral_patchTraj_union_eq G Nc r P_a P_b hdisj hBΨ ω).trans
      (integral_congr_ae (Eventually.of_forall fun u_b ↦ hinner u_b))
  have hden := trajCondPartition_union_eq G hs aSeq β₀ Nc r P_a P_b hdisj V ω
  unfold trajCondExpect trajCondExpectW
  rw [hnum, hden]

end

end Aperanton.LadderDisjointSetsMarginalWeightRule4D
