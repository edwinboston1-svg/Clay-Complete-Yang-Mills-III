/-
  Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
  The conditional mean of a function of the ladder's trajectory over ANY set of the ladder's
  links, the coarsest field and the other links held fixed: its law, its tower rule for nested
  sets, and the pyramid's conditional mean as one instance, so that the pyramid's mean is the
  pyramid's mean of the conditional mean over its finest slice.
-/
import Aperanton.ExteriorMeanJensenOntoLadderPyramid4D

/-!
# The conditional mean over a set of the ladder's links, and its tower rule

Root 566 defines the conditional mean over the pyramid (`pyrCondExpect`) for a function of the
finest configuration. This module defines the same object for ANY decidable set `P` of the
ladder's links (`TrajLink4D Nc r`) and ANY function `Ψ` of the trajectory, on every coarsest
box `Nc`, and proves the rule that an estimate level by level needs.

WHAT THE MODULE PROVES.

* `LLS0` (`patchTraj` and its rules). The links of `P` patched onto a trajectory; the patch
  reads the trajectory off `P` only, and is continuous.
* `LLS1` (`trajSetHaar`, `trajCondPartition`, `trajCondExpect`, `trajCondPartition_pos`,
  `continuous_trajCondExpect`, `trajCondExpect_congr_off`, `trajCondExpect_const`). The
  conditional mean of `Ψ` over the links of `P`: it is continuous in the trajectory for a
  continuous `Ψ`, it reads the trajectory off `P` only, and the mean of a constant is the
  constant.
* `LLS2` (`iterTrajExpect_mul_trajCondExpect_eq`). THE LAW: for a continuous `G_ext` that reads
  the trajectory off `P` only and a continuous `Ψ`, at every coarsest field `V`,

      iterTrajExpect V (G_ext · Ψ) = iterTrajExpect V (G_ext · trajCondExpect P Ψ V).

* `LLS3` (`eq_zero_of_iterTrajExpect_sq_eq_zero`, `trajCondExpect_tower`). THE TOWER RULE: for
  `P₁ ⊆ P₂` and a continuous `Ψ`, at every coarsest field and every trajectory,

      trajCondExpect P₂ (trajCondExpect P₁ Ψ V) V ω = trajCondExpect P₂ Ψ V ω.

  (The law three times with the difference of the two sides as the test function; a continuous
  function whose square has the ladder's mean zero vanishes at every point.)
* `LLS4` (`pyrCondExpect_eq_trajCondExpect`, `pyrSlicePred`,
  `pyrCondExpect_eq_trajCondExpect_slice`). The pyramid's conditional mean is `trajCondExpect`
  over `pyrLinkPred`; with `pyrSlicePred` the links of the pyramid at the finest level, THE
  PYRAMID'S MEAN IS THE PYRAMID'S MEAN OF THE CONDITIONAL MEAN OVER ITS FINEST SLICE:

      pyrCondExpect F V ω =
        trajCondExpect pyrLinkPred (trajCondExpect pyrSlicePred (F ∘ top) V) V ω.

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure, every continuous `s`,
every sequence `aSeq` and coupling `β₀`, every coarsest box `Nc` with nonzero sides, every
number `r` of block steps, every decidable set of the ladder's links, every continuous function
of the trajectory; `LLS4` on the coarsest boxes `cube4 M`, every coarse radius and centre.
-/

set_option autoImplicit false

namespace Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D

noncomputable section

/-! ## Section 0 (`LLS0`). Patching the links of a set onto a trajectory -/

/-- The links of a set `P` of the ladder's links, taken from `u_in`, patched onto a trajectory
    `ω`. -/
def patchTraj {G : Type*} {Nc : Fin 4 → ℕ} {r : ℕ} (P : TrajLink4D Nc r → Prop)
    [DecidablePred P] (u_in : Subtype P → G) (ω : TrajLink4D Nc r → G) :
    TrajLink4D Nc r → G :=
  fun p ↦ if hp : P p then u_in ⟨p, hp⟩ else ω p

/-- On a link of `P` the patch is the patched value. -/
theorem patchTraj_of_pos {G : Type*} {Nc : Fin 4 → ℕ} {r : ℕ} (P : TrajLink4D Nc r → Prop)
    [DecidablePred P] (u_in : Subtype P → G) (ω : TrajLink4D Nc r → G)
    {p : TrajLink4D Nc r} (hp : P p) : patchTraj P u_in ω p = u_in ⟨p, hp⟩ := by
  unfold patchTraj
  simp only [hp, ↓reduceDIte]

/-- Off `P` the patch is the trajectory. -/
theorem patchTraj_of_neg {G : Type*} {Nc : Fin 4 → ℕ} {r : ℕ} (P : TrajLink4D Nc r → Prop)
    [DecidablePred P] (u_in : Subtype P → G) (ω : TrajLink4D Nc r → G)
    {p : TrajLink4D Nc r} (hp : ¬ P p) : patchTraj P u_in ω p = ω p := by
  unfold patchTraj
  simp only [hp, ↓reduceDIte]

/-- The patch reads the trajectory off `P` only. -/
theorem patchTraj_congr_off {G : Type*} {Nc : Fin 4 → ℕ} {r : ℕ} (P : TrajLink4D Nc r → Prop)
    [DecidablePred P] (u_in : Subtype P → G) {ω₁ ω₂ : TrajLink4D Nc r → G}
    (h : ∀ q : TrajLink4D Nc r, ¬ P q → ω₁ q = ω₂ q) :
    patchTraj P u_in ω₁ = patchTraj P u_in ω₂ := by
  funext p
  by_cases hp : P p
  · rw [patchTraj_of_pos P u_in ω₁ hp, patchTraj_of_pos P u_in ω₂ hp]
  · rw [patchTraj_of_neg P u_in ω₁ hp, patchTraj_of_neg P u_in ω₂ hp, h p hp]

/-- The patch is continuous jointly in the trajectory and the patched values. -/
theorem continuous_patchTraj_pair (G : Type*) [TopologicalSpace G] {Nc : Fin 4 → ℕ} {r : ℕ}
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] :
    Continuous (fun p : (TrajLink4D Nc r → G) × (Subtype P → G) ↦ patchTraj P p.2 p.1) := by
  refine continuous_pi fun q ↦ ?_
  by_cases hq : P q
  · have h1 : (fun p : (TrajLink4D Nc r → G) × (Subtype P → G) ↦ patchTraj P p.2 p.1 q) =
        fun p ↦ p.2 ⟨q, hq⟩ := by
      funext p
      exact patchTraj_of_pos P p.2 p.1 hq
    rw [h1]
    exact (continuous_apply (⟨q, hq⟩ : Subtype P)).comp continuous_snd
  · have h2 : (fun p : (TrajLink4D Nc r → G) × (Subtype P → G) ↦ patchTraj P p.2 p.1 q) =
        fun p ↦ p.1 q := by
      funext p
      exact patchTraj_of_neg P p.2 p.1 hq
    rw [h2]
    exact (continuous_apply q).comp continuous_fst

/-! ## Section 1 (`LLS1`). The conditional mean over the links of a set -/

/-- The product Haar probability measure on the links of a set `P` of the ladder's links. -/
def trajSetHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (P : TrajLink4D Nc r → Prop)
    [DecidablePred P] : Measure (Subtype P → G) :=
  Measure.pi (fun _ : Subtype P ↦ probHaar G)

/-- The partition integral over the links of `P`, the coarsest field and the other links
    fixed. -/
def trajCondPartition (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) : ℝ :=
  ∫ u_in : Subtype P → G,
    iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in ω) ∂(trajSetHaar G Nc r P)

/-- The conditional mean of a function `Ψ` of the trajectory over the links of `P`, the
    coarsest field and the other links fixed. -/
def trajCondExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (Ψ : (TrajLink4D Nc r → G) → ℝ)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) : ℝ :=
  (∫ u_in : Subtype P → G,
      iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in ω) * Ψ (patchTraj P u_in ω)
        ∂(trajSetHaar G Nc r P)) /
    trajCondPartition G s aSeq β₀ Nc r P V ω

/-- **`LLS1` (`trajCondPartition_pos`).** The partition integral over the links of `P` is
    positive. -/
theorem trajCondPartition_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    0 < trajCondPartition G s aSeq β₀ Nc r P V ω := by
  have : IsProbabilityMeasure (trajSetHaar G Nc r P) := by
    unfold trajSetHaar; infer_instance
  let f : (Subtype P → G) → ℝ :=
    fun u_in ↦ iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in ω)
  have hf_cont : Continuous f :=
    (continuous_iterTrajBoltzmann G hs aSeq β₀ Nc r V).comp
      ((continuous_patchTraj_pair G P).comp
        ((continuous_const : Continuous fun _ : Subtype P → G ↦ ω).prodMk continuous_id))
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hu₀_pos : 0 < f u₀ := iterTrajBoltzmann_pos G hs aSeq β₀ Nc r V _
  have hmono : (∫ _u : Subtype P → G, f u₀ ∂(trajSetHaar G Nc r P)) ≤
      trajCondPartition G s aSeq β₀ Nc r P V ω :=
    integral_mono (integrable_const _)
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u))
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le hu₀_pos hmono

/-- **`LLS1` (`continuous_trajCondExpect`).** The partition integral and the conditional mean
    over the links of `P` are continuous in the trajectory. -/
theorem continuous_trajCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (V : Link4D Nc → G) {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) :
    Continuous (trajCondPartition G s aSeq β₀ Nc r P V) ∧
    Continuous (trajCondExpect G s aSeq β₀ Nc r P Ψ V) := by
  have : IsProbabilityMeasure (trajSetHaar G Nc r P) := by
    unfold trajSetHaar; infer_instance
  have hpatch := continuous_patchTraj_pair G P (Nc := Nc) (r := r)
  have hB : Continuous (fun q : (TrajLink4D Nc r → G) × (Subtype P → G) ↦
      iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P q.2 q.1)) :=
    (continuous_iterTrajBoltzmann G hs aSeq β₀ Nc r V).comp hpatch
  have hΨq : Continuous (fun q : (TrajLink4D Nc r → G) × (Subtype P → G) ↦
      Ψ (patchTraj P q.2 q.1)) := hΨ.comp hpatch
  have hBΨ : Continuous (fun q : (TrajLink4D Nc r → G) × (Subtype P → G) ↦
      iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P q.2 q.1) *
        Ψ (patchTraj P q.2 q.1)) := hB.mul hΨq
  have hden := continuous_parametric_integral_of_continuous
    (μ := trajSetHaar G Nc r P)
    (f := fun (ω : TrajLink4D Nc r → G) (u_in : Subtype P → G) ↦
      iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in ω))
    hB isCompact_univ
  simp only [Measure.restrict_univ] at hden
  have hnum := continuous_parametric_integral_of_continuous
    (μ := trajSetHaar G Nc r P)
    (f := fun (ω : TrajLink4D Nc r → G) (u_in : Subtype P → G) ↦
      iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in ω) * Ψ (patchTraj P u_in ω))
    hBΨ isCompact_univ
  simp only [Measure.restrict_univ] at hnum
  exact ⟨hden, hnum.div hden fun ω ↦ (trajCondPartition_pos G hs aSeq β₀ Nc r P V ω).ne'⟩

/-- **`LLS1` (`trajCondExpect_congr_off`).** The conditional mean over the links of `P` reads
    the trajectory off `P` only. -/
theorem trajCondExpect_congr_off
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (Ψ : (TrajLink4D Nc r → G) → ℝ) (V : Link4D Nc → G)
    {ω₁ ω₂ : TrajLink4D Nc r → G} (h : ∀ q : TrajLink4D Nc r, ¬ P q → ω₁ q = ω₂ q) :
    trajCondExpect G s aSeq β₀ Nc r P Ψ V ω₁ = trajCondExpect G s aSeq β₀ Nc r P Ψ V ω₂ := by
  have hp : ∀ u_in : Subtype P → G, patchTraj P u_in ω₁ = patchTraj P u_in ω₂ :=
    fun u_in ↦ patchTraj_congr_off P u_in h
  unfold trajCondExpect trajCondPartition
  simp_rw [hp]

/-- **`LLS1` (`trajCondExpect_const`).** The conditional mean of a constant is the constant. -/
theorem trajCondExpect_const
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) (c : ℝ) :
    trajCondExpect G s aSeq β₀ Nc r P (fun _ ↦ c) V ω = c := by
  have hZ := trajCondPartition_pos G hs aSeq β₀ Nc r P V ω
  unfold trajCondExpect
  rw [integral_mul_const]
  exact mul_div_cancel_left₀ c hZ.ne'

/-! ## Section 2 (`LLS2`). The law -/

/-- **`LLS2` (`iterTrajExpect_mul_trajCondExpect_eq`).** THE LAW OF THE CONDITIONAL MEAN OVER A
    SET OF THE LADDER'S LINKS: against a continuous factor that reads the trajectory off the
    set only, a continuous function of the trajectory and its conditional mean over the set
    have the same mean, at every coarsest field. -/
theorem iterTrajExpect_mul_trajCondExpect_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (V : Link4D Nc → G)
    {G_ext Ψ : (TrajLink4D Nc r → G) → ℝ}
    (hG_cont : Continuous G_ext) (hΨ_cont : Continuous Ψ)
    (hG_ext : ∀ ω₁ ω₂ : TrajLink4D Nc r → G,
      (∀ q : TrajLink4D Nc r, ¬ P q → ω₁ q = ω₂ q) → G_ext ω₁ = G_ext ω₂) :
    iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ G_ext ω * Ψ ω) =
      iterTrajExpect G s aSeq β₀ Nc r V
        (fun ω ↦ G_ext ω * trajCondExpect G s aSeq β₀ Nc r P Ψ V ω) := by
  unfold iterTrajExpect
  congr 1
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : TrajLink4D Nc r ↦ G) P
  let μ_in := trajSetHaar G Nc r P
  let μ_out : Measure ({q : TrajLink4D Nc r // ¬ P q} → G) :=
    Measure.pi (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure μ_in := by unfold μ_in trajSetHaar; infer_instance
  have : IsProbabilityMeasure μ_out := by unfold μ_out; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (trajHaar4D G Nc r) := by
    unfold trajHaar4D μ_in trajSetHaar μ_out
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : TrajLink4D Nc r ↦ probHaar G) P).symm
  let liftOut : ({q : TrajLink4D Nc r // ¬ P q} → G) → (TrajLink4D Nc r → G) :=
    fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
  have hme_patch : ∀ (u_in : Subtype P → G)
      (w_out : {q : TrajLink4D Nc r // ¬ P q} → G),
      me.symm (u_in, w_out) = patchTraj P u_in (liftOut w_out) := by
    intro u_in w_out; funext q
    by_cases hq : P q <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchTraj, liftOut, hq]
  have hsymm_cont : Continuous me.symm := by
    refine continuous_pi fun q ↦ ?_
    by_cases hq : P q
    · have h1 : (fun p : (Subtype P → G) × ({q' // ¬ P q'} → G) ↦ me.symm p q) =
          fun p ↦ p.1 ⟨q, hq⟩ := by
        funext p
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hq]
      rw [h1]
      exact (continuous_apply (⟨q, hq⟩ : Subtype P)).comp continuous_fst
    · have h2 : (fun p : (Subtype P → G) × ({q' // ¬ P q'} → G) ↦ me.symm p q) =
          fun p ↦ p.2 ⟨q, hq⟩ := by
        funext p
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hq]
      rw [h2]
      exact (continuous_apply (⟨q, hq⟩ : {q' // ¬ P q'})).comp continuous_snd
  have hB_cont := continuous_iterTrajBoltzmann G hs aSeq β₀ Nc r V
  have hcond_cont := (continuous_trajCondExpect G hs aSeq β₀ Nc r P V hΨ_cont).2
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map]
  have hint_L : Integrable (fun p ↦ iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm p) *
      (G_ext (me.symm p) * Ψ (me.symm p))) (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hΨ_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun p ↦ iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm p) *
      (G_ext (me.symm p) * trajCondExpect G s aSeq β₀ Nc r P Ψ V (me.symm p)))
      (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hcond_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
  dsimp only
  have hoff : ∀ (u_in : Subtype P → G) (q : TrajLink4D Nc r), ¬ P q →
      me.symm (u_in, w_out) q = liftOut w_out q := by
    intro u_in q hq
    rw [hme_patch]
    exact patchTraj_of_neg P u_in (liftOut w_out) hq
  have hG_indep : ∀ u_in : Subtype P → G,
      G_ext (me.symm (u_in, w_out)) = G_ext (liftOut w_out) :=
    fun u_in ↦ hG_ext _ _ (hoff u_in)
  have hC_indep : ∀ u_in : Subtype P → G,
      trajCondExpect G s aSeq β₀ Nc r P Ψ V (me.symm (u_in, w_out)) =
        trajCondExpect G s aSeq β₀ Nc r P Ψ V (liftOut w_out) :=
    fun u_in ↦ trajCondExpect_congr_off G s aSeq β₀ Nc r P Ψ V (hoff u_in)
  have hlhs_pull : (∫ u_in, iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm (u_in, w_out)) *
        (G_ext (me.symm (u_in, w_out)) * Ψ (me.symm (u_in, w_out))) ∂μ_in) =
      G_ext (liftOut w_out) *
        ∫ u_in, iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in (liftOut w_out)) *
          Ψ (patchTraj P u_in (liftOut w_out)) ∂μ_in := by
    have hpt : ∀ u_in, iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm (u_in, w_out)) *
          (G_ext (me.symm (u_in, w_out)) * Ψ (me.symm (u_in, w_out))) =
        G_ext (liftOut w_out) *
          (iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in (liftOut w_out)) *
            Ψ (patchTraj P u_in (liftOut w_out))) := fun u_in ↦ by
      rw [hG_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]
  have hrhs_pull : (∫ u_in, iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm (u_in, w_out)) *
        (G_ext (me.symm (u_in, w_out)) *
          trajCondExpect G s aSeq β₀ Nc r P Ψ V (me.symm (u_in, w_out))) ∂μ_in) =
      (G_ext (liftOut w_out) * trajCondExpect G s aSeq β₀ Nc r P Ψ V (liftOut w_out)) *
        trajCondPartition G s aSeq β₀ Nc r P V (liftOut w_out) := by
    have hpt : ∀ u_in, iterTrajBoltzmann G s aSeq β₀ Nc r V (me.symm (u_in, w_out)) *
          (G_ext (me.symm (u_in, w_out)) *
            trajCondExpect G s aSeq β₀ Nc r P Ψ V (me.symm (u_in, w_out))) =
        (G_ext (liftOut w_out) * trajCondExpect G s aSeq β₀ Nc r P Ψ V (liftOut w_out)) *
          iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in (liftOut w_out)) :=
      fun u_in ↦ by
        rw [hG_indep u_in, hC_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]; rfl
  rw [hlhs_pull, hrhs_pull]
  have hZ_ne := (trajCondPartition_pos G hs aSeq β₀ Nc r P V (liftOut w_out)).ne'
  unfold trajCondExpect
  rw [mul_assoc, div_mul_cancel₀ _ hZ_ne]

/-! ## Section 3 (`LLS3`). The tower rule -/

/-- **`LLS3` (`eq_zero_of_iterTrajExpect_sq_eq_zero`).** A continuous function of the
    trajectory whose square has the ladder's mean zero, at one coarsest field, vanishes at
    every trajectory. -/
theorem eq_zero_of_iterTrajExpect_sq_eq_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G)
    {D : (TrajLink4D Nc r → G) → ℝ} (hD : Continuous D)
    (h0 : iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ D ω * D ω) = 0)
    (ω : TrajLink4D Nc r → G) : D ω = 0 := by
  have hopen : (trajHaar4D G Nc r).IsOpenPosMeasure := by
    unfold trajHaar4D
    infer_instance
  have hprob : IsProbabilityMeasure (trajHaar4D G Nc r) := by
    unfold trajHaar4D
    infer_instance
  have hB := continuous_iterTrajBoltzmann G hs aSeq β₀ Nc r V
  have hZ := iterTrajExpect_pos_den G hs aSeq β₀ Nc r V
  have hf_cont : Continuous
      (fun ω' : TrajLink4D Nc r → G ↦
        iterTrajBoltzmann G s aSeq β₀ Nc r V ω' * (D ω' * D ω')) :=
    hB.mul (hD.mul hD)
  have hf_nn : 0 ≤ fun ω' : TrajLink4D Nc r → G ↦
      iterTrajBoltzmann G s aSeq β₀ Nc r V ω' * (D ω' * D ω') :=
    fun ω' ↦ mul_nonneg (iterTrajBoltzmann_pos G hs aSeq β₀ Nc r V ω').le
      (mul_self_nonneg (D ω'))
  have hf_int : Integrable
      (fun ω' : TrajLink4D Nc r → G ↦
        iterTrajBoltzmann G s aSeq β₀ Nc r V ω' * (D ω' * D ω')) (trajHaar4D G Nc r) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnum : ∫ ω', iterTrajBoltzmann G s aSeq β₀ Nc r V ω' * (D ω' * D ω')
      ∂(trajHaar4D G Nc r) = 0 := by
    unfold iterTrajExpect at h0
    rcases div_eq_zero_iff.mp h0 with h | h
    · exact h
    · exact absurd h hZ.ne'
  have hae := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hnum
  have hzero := (hf_cont.ae_eq_iff_eq (trajHaar4D G Nc r) continuous_zero).mp hae
  have hω : iterTrajBoltzmann G s aSeq β₀ Nc r V ω * (D ω * D ω) = 0 := congrFun hzero ω
  have hpos := iterTrajBoltzmann_pos G hs aSeq β₀ Nc r V ω
  have hDD : D ω * D ω = 0 := by
    rcases mul_eq_zero.mp hω with h | h
    · exact absurd h hpos.ne'
    · exact h
  exact mul_self_eq_zero.mp hDD

/-- **`LLS3` (`trajCondExpect_tower`).** THE TOWER RULE: FOR `P₁ ⊆ P₂`, THE CONDITIONAL MEAN
    OVER `P₂` OF THE CONDITIONAL MEAN OVER `P₁` IS THE CONDITIONAL MEAN OVER `P₂`. -/
theorem trajCondExpect_tower
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P₁ P₂ : TrajLink4D Nc r → Prop) [DecidablePred P₁] [DecidablePred P₂]
    (hsub : ∀ q : TrajLink4D Nc r, P₁ q → P₂ q)
    (V : Link4D Nc → G) {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ)
    (ω : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β₀ Nc r P₂ (trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V) V ω =
      trajCondExpect G s aSeq β₀ Nc r P₂ Ψ V ω := by
  have hc₁ : Continuous (trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V) :=
    (continuous_trajCondExpect G hs aSeq β₀ Nc r P₁ V hΨ).2
  have hL : Continuous
      (trajCondExpect G s aSeq β₀ Nc r P₂ (trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V) V) :=
    (continuous_trajCondExpect G hs aSeq β₀ Nc r P₂ V hc₁).2
  have hR : Continuous (trajCondExpect G s aSeq β₀ Nc r P₂ Ψ V) :=
    (continuous_trajCondExpect G hs aSeq β₀ Nc r P₂ V hΨ).2
  let D : (TrajLink4D Nc r → G) → ℝ := fun ω' ↦
    trajCondExpect G s aSeq β₀ Nc r P₂ (trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V) V ω' -
      trajCondExpect G s aSeq β₀ Nc r P₂ Ψ V ω'
  have hD : Continuous D := hL.sub hR
  have hD_off : ∀ ω₁ ω₂ : TrajLink4D Nc r → G,
      (∀ q : TrajLink4D Nc r, ¬ P₂ q → ω₁ q = ω₂ q) → D ω₁ = D ω₂ := by
    intro ω₁ ω₂ h
    have e1 := trajCondExpect_congr_off G s aSeq β₀ Nc r P₂
      (trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V) V h
    have e2 := trajCondExpect_congr_off G s aSeq β₀ Nc r P₂ Ψ V h
    change trajCondExpect G s aSeq β₀ Nc r P₂ (trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V) V ω₁ -
        trajCondExpect G s aSeq β₀ Nc r P₂ Ψ V ω₁ =
      trajCondExpect G s aSeq β₀ Nc r P₂ (trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V) V ω₂ -
        trajCondExpect G s aSeq β₀ Nc r P₂ Ψ V ω₂
    rw [e1, e2]
  have hD_off₁ : ∀ ω₁ ω₂ : TrajLink4D Nc r → G,
      (∀ q : TrajLink4D Nc r, ¬ P₁ q → ω₁ q = ω₂ q) → D ω₁ = D ω₂ :=
    fun ω₁ ω₂ h ↦ hD_off ω₁ ω₂ fun q hq ↦ h q fun h1 ↦ hq (hsub q h1)
  -- the law, three times, with the test function `D`
  have h1 : iterTrajExpect G s aSeq β₀ Nc r V
        (fun ω' ↦ D ω' * trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V ω') =
      iterTrajExpect G s aSeq β₀ Nc r V
        (fun ω' ↦ D ω' * trajCondExpect G s aSeq β₀ Nc r P₂
          (trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V) V ω') :=
    iterTrajExpect_mul_trajCondExpect_eq G hs aSeq β₀ Nc r P₂ V hD hc₁ hD_off
  have h2 : iterTrajExpect G s aSeq β₀ Nc r V (fun ω' ↦ D ω' * Ψ ω') =
      iterTrajExpect G s aSeq β₀ Nc r V
        (fun ω' ↦ D ω' * trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V ω') :=
    iterTrajExpect_mul_trajCondExpect_eq G hs aSeq β₀ Nc r P₁ V hD hΨ hD_off₁
  have h3 : iterTrajExpect G s aSeq β₀ Nc r V (fun ω' ↦ D ω' * Ψ ω') =
      iterTrajExpect G s aSeq β₀ Nc r V
        (fun ω' ↦ D ω' * trajCondExpect G s aSeq β₀ Nc r P₂ Ψ V ω') :=
    iterTrajExpect_mul_trajCondExpect_eq G hs aSeq β₀ Nc r P₂ V hD hΨ hD_off
  have hEq : iterTrajExpect G s aSeq β₀ Nc r V
        (fun ω' ↦ D ω' * trajCondExpect G s aSeq β₀ Nc r P₂
          (trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V) V ω') =
      iterTrajExpect G s aSeq β₀ Nc r V
        (fun ω' ↦ D ω' * trajCondExpect G s aSeq β₀ Nc r P₂ Ψ V ω') :=
    h1.symm.trans (h2.symm.trans h3)
  have hsubE : iterTrajExpect G s aSeq β₀ Nc r V
        (fun ω' ↦ D ω' * trajCondExpect G s aSeq β₀ Nc r P₂
            (trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V) V ω' -
          D ω' * trajCondExpect G s aSeq β₀ Nc r P₂ Ψ V ω') =
      iterTrajExpect G s aSeq β₀ Nc r V
          (fun ω' ↦ D ω' * trajCondExpect G s aSeq β₀ Nc r P₂
            (trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V) V ω') -
        iterTrajExpect G s aSeq β₀ Nc r V
          (fun ω' ↦ D ω' * trajCondExpect G s aSeq β₀ Nc r P₂ Ψ V ω') :=
    iterTrajExpect_sub_cont G hs aSeq β₀ Nc r V (hD.mul hL) (hD.mul hR)
  have hsq : (fun ω' : TrajLink4D Nc r → G ↦ D ω' * D ω') =
      fun ω' ↦ D ω' * trajCondExpect G s aSeq β₀ Nc r P₂
          (trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V) V ω' -
        D ω' * trajCondExpect G s aSeq β₀ Nc r P₂ Ψ V ω' := by
    funext ω'
    change D ω' * (trajCondExpect G s aSeq β₀ Nc r P₂
        (trajCondExpect G s aSeq β₀ Nc r P₁ Ψ V) V ω' -
      trajCondExpect G s aSeq β₀ Nc r P₂ Ψ V ω') = _
    ring
  have hDD : iterTrajExpect G s aSeq β₀ Nc r V (fun ω' ↦ D ω' * D ω') = 0 := by
    rw [hsq, hsubE, hEq, sub_self]
  have hzero := eq_zero_of_iterTrajExpect_sq_eq_zero G hs aSeq β₀ Nc r V hD hDD ω
  exact sub_eq_zero.mp hzero

/-! ## Section 4 (`LLS4`). The pyramid, and its finest slice -/

/-- **`LLS4` (`pyrCondExpect_eq_trajCondExpect`).** The pyramid's conditional mean of a function
    of the finest configuration is the conditional mean over the pyramid's links of that
    function of the trajectory. -/
theorem pyrCondExpect_eq_trajCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ)
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) :
    pyrCondExpect G s aSeq β₀ M r R z F V ω =
      trajCondExpect G s aSeq β₀ (cube4 M) r (pyrLinkPred M r R z)
        (fun ω' ↦ F (trajTopConfig V ω')) V ω :=
  rfl

/-- The links of the pyramid at the finest level. -/
def pyrSlicePred (M r R : ℕ) (z : Site4D (cube4 M)) (p : TrajLink4D (cube4 M) r) : Prop :=
  pyrLinkPred M r R z p ∧ p.1.1 + 1 = r

instance instDecidablePredPyrSlicePred (M r R : ℕ) (z : Site4D (cube4 M)) :
    DecidablePred (pyrSlicePred M r R z) :=
  fun p ↦ inferInstanceAs (Decidable (pyrLinkPred M r R z p ∧ p.1.1 + 1 = r))

/-- **`LLS4` (`pyrCondExpect_eq_trajCondExpect_slice`).** THE PYRAMID'S MEAN IS THE PYRAMID'S
    MEAN OF THE CONDITIONAL MEAN OVER ITS FINEST SLICE. -/
theorem pyrCondExpect_eq_trajCondExpect_slice
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F)
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) :
    pyrCondExpect G s aSeq β₀ M r R z F V ω =
      trajCondExpect G s aSeq β₀ (cube4 M) r (pyrLinkPred M r R z)
        (trajCondExpect G s aSeq β₀ (cube4 M) r (pyrSlicePred M r R z)
          (fun ω' ↦ F (trajTopConfig V ω')) V) V ω := by
  rw [pyrCondExpect_eq_trajCondExpect]
  exact (trajCondExpect_tower G hs aSeq β₀ (cube4 M) r (pyrSlicePred M r R z)
    (pyrLinkPred M r R z) (fun q hq ↦ hq.1) V
    (hF.comp (continuous_trajTopConfig G V)) ω).symm

end

end Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
