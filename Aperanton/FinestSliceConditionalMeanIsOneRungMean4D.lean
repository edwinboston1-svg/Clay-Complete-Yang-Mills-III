/-
  Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
  The conditional mean of a function of the finest configuration over a set of the ladder's
  links of the finest level is a ONE-RUNG conditional mean: the integral of the last block
  step's kernel times Wilson's weight times the function over the links of the set, over the
  same integral without the function. The kernels of the coarser block steps cancel.
-/
import Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D

/-!
# The conditional mean over a finest slice of the ladder is a one-rung conditional mean

Root 893 writes the pyramid's conditional mean as the pyramid's mean of the conditional mean
over its finest slice. This module identifies the conditional mean over ANY set of the ladder's
links of the finest level with an object of ONE block step.

WHAT THE MODULE PROVES.

* `FSO0` (`patchLinks` and its rules; `stepSetCondExpect`). The links of a set `S` of one
  lattice patched onto a configuration; the one-rung conditional mean of `F` over the links of
  `S`, given the coarse field `Vc` and the fine links off `S`:

      stepSetCondExpect S F Vc U =
        ∫ stapledBlockKer(patch, Vc) · wilsonBoltzmann4D(patch) · F(patch) du /
          ∫ stapledBlockKer(patch, Vc) · wilsonBoltzmann4D(patch) du.

* `FSO1` (`coarserKerProd`, `coarserKerProd_pos`, `iterTrajBoltzmann_succ_eq`). The ladder's
  weight on a trajectory of `r + 1` block steps is the product of the kernels of the first `r`
  block steps times the kernel of the last block step times Wilson's weight of the finest
  configuration.
* `FSO2` (`trajLevelConfig_patchTraj_of_le`, `finestLinkSet`, `finestLinkEquiv`,
  `trajTopConfig_patchTraj_finest`). A patch on links of the finest level leaves every coarser
  level as it was and patches the finest configuration on the set `finestLinkSet P` of fine
  links.
* `FSO3` (`trajCondExpect_finestLevel_eq_stepSetCondExpect`). THE SLICE IS ONE RUNG: for a set
  `P` of the ladder's links that lies in the finest level,

      trajCondExpect P (F ∘ top) V ω =
        stepSetCondExpect (finestLinkSet P) F (the level below the finest of ω) (top of ω),

  the one-rung mean at the sharpness `aSeq r` and the coupling `β₀`.

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure, every continuous `s`,
every sequence `aSeq` and coupling `β₀`, every coarsest box `Nc` with nonzero sides, every
number `r + 1 ≥ 1` of block steps, every decidable set of the ladder's links in the finest
level, every function `F` of the finest configuration, every coarsest field and trajectory.
-/

set_option autoImplicit false

namespace Aperanton.FinestSliceConditionalMeanIsOneRungMean4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D

noncomputable section

/-! ## Section 0 (`FSO0`). The one-rung conditional mean over a set of fine links -/

/-- The links of a set `S` of one lattice, taken from `u`, patched onto a configuration `U`. -/
def patchLinks {G : Type*} {N : Fin 4 → ℕ} (S : Link4D N → Prop) [DecidablePred S]
    (u : Subtype S → G) (U : Link4D N → G) : Link4D N → G :=
  fun e ↦ if h : S e then u ⟨e, h⟩ else U e

/-- On a link of `S` the patch is the patched value. -/
theorem patchLinks_of_pos {G : Type*} {N : Fin 4 → ℕ} (S : Link4D N → Prop) [DecidablePred S]
    (u : Subtype S → G) (U : Link4D N → G) {e : Link4D N} (h : S e) :
    patchLinks S u U e = u ⟨e, h⟩ := by
  unfold patchLinks
  simp only [h, ↓reduceDIte]

/-- Off `S` the patch is the configuration. -/
theorem patchLinks_of_neg {G : Type*} {N : Fin 4 → ℕ} (S : Link4D N → Prop) [DecidablePred S]
    (u : Subtype S → G) (U : Link4D N → G) {e : Link4D N} (h : ¬ S e) :
    patchLinks S u U e = U e := by
  unfold patchLinks
  simp only [h, ↓reduceDIte]

/-- The one-rung conditional mean of `F` over the links of a set `S` of the fine lattice, given
    the coarse field `Vc` and the fine links off `S`, at the sharpness `a` and the coupling
    `β`. -/
def stepSetCondExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (F : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  (∫ u : Subtype S → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
        wilsonBoltzmann4D s β (patchLinks S u U) * F (patchLinks S u U)
        ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G))) /
    (∫ u : Subtype S → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
        wilsonBoltzmann4D s β (patchLinks S u U)
        ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)))

/-! ## Section 1 (`FSO1`). The ladder's weight with the last block step split off -/

/-- The product of the kernels of the first `r` block steps of a trajectory of `r + 1` block
    steps. -/
def coarserKerProd (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc (r + 1) → G) : ℝ :=
  ∏ j : Fin r,
    stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc)
      s (aSeq j.1)
      (trajLevelConfig V ω (j.1 + 1) (Nat.le_succ_of_le j.isLt))
      (trajLevelConfig V ω j.1 (Nat.le_succ_of_le j.isLt.le))

/-- **`FSO1` (`coarserKerProd_pos`).** The product of the coarser kernels is positive. -/
theorem coarserKerProd_pos (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc (r + 1) → G) :
    0 < coarserKerProd G s aSeq Nc r V ω :=
  Finset.prod_pos fun j _ ↦ stapledBlockKer_pos G hs (aSeq j.1) _ _

/-- **`FSO1` (`iterTrajBoltzmann_succ_eq`).** The ladder's weight on a trajectory of `r + 1`
    block steps: the kernels of the first `r` block steps, times the kernel of the last block
    step, times Wilson's weight of the finest configuration. -/
theorem iterTrajBoltzmann_succ_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc (r + 1) → G) :
    iterTrajBoltzmann G s aSeq β₀ Nc (r + 1) V ω =
      coarserKerProd G s aSeq Nc r V ω *
        (stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
            s (aSeq r) (trajTopConfig V ω) (trajLevelConfig V ω r (Nat.le_succ r)) *
          wilsonBoltzmann4D s β₀ (trajTopConfig V ω)) := by
  unfold iterTrajBoltzmann
  rw [Fin.prod_univ_castSucc]
  change wilsonBoltzmann4D s β₀ (trajTopConfig V ω) *
      (coarserKerProd G s aSeq Nc r V ω *
        stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
          s (aSeq r) (trajTopConfig V ω) (trajLevelConfig V ω r (Nat.le_succ r))) = _
  ring

/-! ## Section 2 (`FSO2`). A patch on the finest level -/

/-- **`FSO2` (`trajLevelConfig_patchTraj_of_le`).** A patch on links of the finest level leaves
    every coarser level as it was. -/
theorem trajLevelConfig_patchTraj_of_le {G : Type*} {Nc : Fin 4 → ℕ} {r : ℕ}
    (P : TrajLink4D Nc (r + 1) → Prop) [DecidablePred P]
    (hP : ∀ p : TrajLink4D Nc (r + 1), P p → p.1.1 = r)
    (V : Link4D Nc → G) (u' : Subtype P → G) (ω : TrajLink4D Nc (r + 1) → G) :
    ∀ (k : ℕ) (hk : k ≤ r + 1), k ≤ r →
      trajLevelConfig V (patchTraj P u' ω) k hk = trajLevelConfig V ω k hk
  | 0, _, _ => rfl
  | j + 1, hk, hkr => by
      funext e
      change patchTraj P u' ω ⟨⟨j, Nat.lt_of_succ_le hk⟩, e⟩ =
        ω ⟨⟨j, Nat.lt_of_succ_le hk⟩, e⟩
      refine patchTraj_of_neg P u' ω fun hp ↦ ?_
      have h := hP _ hp
      change j = r at h
      omega

/-- The fine links that a set `P` of the ladder's links holds at the finest level. -/
def finestLinkSet {Nc : Fin 4 → ℕ} {r : ℕ} (P : TrajLink4D Nc (r + 1) → Prop) :
    Link4D (scaleBox4D (r + 1) Nc) → Prop :=
  fun e ↦ P ⟨Fin.last r, e⟩

instance instDecidablePredFinestLinkSet {Nc : Fin 4 → ℕ} {r : ℕ}
    (P : TrajLink4D Nc (r + 1) → Prop) [DecidablePred P] :
    DecidablePred (finestLinkSet P) :=
  fun e ↦ inferInstanceAs (Decidable (P ⟨Fin.last r, e⟩))

/-- The fine links of `finestLinkSet P` are the links of `P`, when `P` lies in the finest
    level. -/
def finestLinkEquiv {Nc : Fin 4 → ℕ} {r : ℕ} (P : TrajLink4D Nc (r + 1) → Prop)
    (hP : ∀ p : TrajLink4D Nc (r + 1), P p → p.1.1 = r) :
    Subtype (finestLinkSet P) ≃ Subtype P :=
  Equiv.ofBijective (fun e ↦ ⟨⟨Fin.last r, e.1⟩, e.2⟩)
    ⟨fun e₁ e₂ h ↦ by
        have h1 : (⟨Fin.last r, e₁.1⟩ : TrajLink4D Nc (r + 1)) = ⟨Fin.last r, e₂.1⟩ :=
          congrArg Subtype.val h
        exact Subtype.ext (eq_of_heq (Sigma.mk.inj h1).2),
      fun q ↦ by
        obtain ⟨⟨j, e⟩, hp⟩ := q
        have hj : j = Fin.last r := Fin.ext (hP _ hp)
        subst hj
        exact ⟨⟨e, hp⟩, rfl⟩⟩

/-- The reindexed patch values at a link of the finest level. -/
theorem piCongrLeft_finestLinkEquiv_apply {G : Type*} [MeasurableSpace G]
    {Nc : Fin 4 → ℕ} {r : ℕ} (P : TrajLink4D Nc (r + 1) → Prop)
    (hP : ∀ p : TrajLink4D Nc (r + 1), P p → p.1.1 = r)
    (u : Subtype (finestLinkSet P) → G) (e : Link4D (scaleBox4D (r + 1) Nc))
    (h : P ⟨Fin.last r, e⟩) :
    MeasurableEquiv.piCongrLeft (fun _ : Subtype P ↦ G) (finestLinkEquiv P hP) u
        ⟨⟨Fin.last r, e⟩, h⟩ = u ⟨e, h⟩ := by
  have hl : (⟨⟨Fin.last r, e⟩, h⟩ : Subtype P) = finestLinkEquiv P hP ⟨e, h⟩ := rfl
  rw [hl]
  change Equiv.piCongrLeft (fun _ : Subtype P ↦ G) (finestLinkEquiv P hP) u
    (finestLinkEquiv P hP ⟨e, h⟩) = u ⟨e, h⟩
  rw [Equiv.piCongrLeft_apply_apply]

/-- **`FSO2` (`trajTopConfig_patchTraj_finest`).** A patch on links of the finest level patches
    the finest configuration on `finestLinkSet P`. -/
theorem trajTopConfig_patchTraj_finest {G : Type*} [MeasurableSpace G]
    {Nc : Fin 4 → ℕ} {r : ℕ} (P : TrajLink4D Nc (r + 1) → Prop) [DecidablePred P]
    (hP : ∀ p : TrajLink4D Nc (r + 1), P p → p.1.1 = r)
    (V : Link4D Nc → G) (u : Subtype (finestLinkSet P) → G)
    (ω : TrajLink4D Nc (r + 1) → G) :
    trajTopConfig V (patchTraj P
        (MeasurableEquiv.piCongrLeft (fun _ : Subtype P ↦ G) (finestLinkEquiv P hP) u) ω) =
      patchLinks (finestLinkSet P) u (trajTopConfig V ω) := by
  funext e
  change patchTraj P
      (MeasurableEquiv.piCongrLeft (fun _ : Subtype P ↦ G) (finestLinkEquiv P hP) u) ω
      ⟨Fin.last r, e⟩ = patchLinks (finestLinkSet P) u (trajTopConfig V ω) e
  by_cases h : P ⟨Fin.last r, e⟩
  · rw [patchTraj_of_pos P _ ω h, patchLinks_of_pos (finestLinkSet P) u _ h]
    exact piCongrLeft_finestLinkEquiv_apply P hP u e h
  · rw [patchTraj_of_neg P _ ω h, patchLinks_of_neg (finestLinkSet P) u _ h]
    rfl

/-! ## Section 3 (`FSO3`). The slice is one rung -/

/-- **`FSO3` (`trajCondExpect_finestLevel_eq_stepSetCondExpect`).** THE CONDITIONAL MEAN OF A
    FUNCTION OF THE FINEST CONFIGURATION OVER A SET OF THE LADDER'S LINKS OF THE FINEST LEVEL IS
    THE ONE-RUNG CONDITIONAL MEAN OVER THE FINE LINKS OF THE SET, GIVEN THE LEVEL BELOW THE
    FINEST AND THE FINE LINKS OFF THE SET. -/
theorem trajCondExpect_finestLevel_eq_stepSetCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc (r + 1) → Prop) [DecidablePred P]
    (hP : ∀ p : TrajLink4D Nc (r + 1), P p → p.1.1 = r)
    (F : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc (r + 1) → G) :
    trajCondExpect G s aSeq β₀ Nc (r + 1) P (fun ω' ↦ F (trajTopConfig V ω')) V ω =
      stepSetCondExpect G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
        s (aSeq r) β₀ (finestLinkSet P) F
        (trajLevelConfig V ω r (Nat.le_succ r)) (trajTopConfig V ω) := by
  have hmp := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Subtype P ↦ probHaar G) (finestLinkEquiv P hP)
  have hC := coarserKerProd_pos G hs aSeq Nc r V ω
  -- the weight at a patched trajectory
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
  -- the numerator
  have hnum : (∫ y : Subtype P → G,
        iterTrajBoltzmann G s aSeq β₀ Nc (r + 1) V (patchTraj P y ω) *
          F (trajTopConfig V (patchTraj P y ω))
        ∂(Measure.pi (fun _ : Subtype P ↦ probHaar G))) =
      coarserKerProd G s aSeq Nc r V ω *
        ∫ u : Subtype (finestLinkSet P) → G,
          stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
              s (aSeq r) (patchLinks (finestLinkSet P) u (trajTopConfig V ω))
              (trajLevelConfig V ω r (Nat.le_succ r)) *
            wilsonBoltzmann4D s β₀ (patchLinks (finestLinkSet P) u (trajTopConfig V ω)) *
            F (patchLinks (finestLinkSet P) u (trajTopConfig V ω))
          ∂(Measure.pi (fun _ : Subtype (finestLinkSet P) ↦ probHaar G)) := by
    rw [← hmp.integral_comp' (fun y : Subtype P → G ↦
      iterTrajBoltzmann G s aSeq β₀ Nc (r + 1) V (patchTraj P y ω) *
        F (trajTopConfig V (patchTraj P y ω))), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [hW u, trajTopConfig_patchTraj_finest P hP V u ω]
    ring
  -- the denominator
  have hden : (∫ y : Subtype P → G,
        iterTrajBoltzmann G s aSeq β₀ Nc (r + 1) V (patchTraj P y ω)
        ∂(Measure.pi (fun _ : Subtype P ↦ probHaar G))) =
      coarserKerProd G s aSeq Nc r V ω *
        ∫ u : Subtype (finestLinkSet P) → G,
          stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
              s (aSeq r) (patchLinks (finestLinkSet P) u (trajTopConfig V ω))
              (trajLevelConfig V ω r (Nat.le_succ r)) *
            wilsonBoltzmann4D s β₀ (patchLinks (finestLinkSet P) u (trajTopConfig V ω))
          ∂(Measure.pi (fun _ : Subtype (finestLinkSet P) ↦ probHaar G)) := by
    rw [← hmp.integral_comp' (fun y : Subtype P → G ↦
      iterTrajBoltzmann G s aSeq β₀ Nc (r + 1) V (patchTraj P y ω)), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [hW u]
  change (∫ y : Subtype P → G,
        iterTrajBoltzmann G s aSeq β₀ Nc (r + 1) V (patchTraj P y ω) *
          F (trajTopConfig V (patchTraj P y ω))
        ∂(Measure.pi (fun _ : Subtype P ↦ probHaar G))) /
      (∫ y : Subtype P → G,
        iterTrajBoltzmann G s aSeq β₀ Nc (r + 1) V (patchTraj P y ω)
        ∂(Measure.pi (fun _ : Subtype P ↦ probHaar G))) = _
  rw [hnum, hden]
  unfold stepSetCondExpect
  exact mul_div_mul_left _ _ hC.ne'

end

end Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
