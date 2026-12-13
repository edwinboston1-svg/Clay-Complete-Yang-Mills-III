import Aperanton.LatticeGaugeModel4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false

/-!
# The conditional expectation of the Wilson measure given the links outside a set of links
  (`Aperanton.RegionConditionalExpectation4D`, `RC1`–`RC7`)

Staked before the first line of this file in
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`, section 9T
(commit `471a0b6e74`), module 2 of six. 2026-11-29.

`Aperanton.UVCompositeOperatorLocalization4D` has this object for a ball of a cubic torus
(`ballCondExpect`). Here the set of links is ANY decidable set `P` of links of any torus
`Link4D N`. `RC1` to `RC5` are that module's proofs with the ball replaced by `P`; `RC6` and
`RC7` are new.

## What this file proves

For a continuous single-plaquette function `s`, a coupling `β`, a decidable set `P` of links:

- `RC1` (`regionCondPartition_pos`): the conditional partition function is positive.
- `RC2` (`continuous_regionCondExpect`): the conditional partition function and the conditional
  expectation of a continuous function are continuous in the configuration.
- `RC3` (`abs_regionCondExpect_le`): `|Φ| ≤ B` gives `|regionCondExpect Φ| ≤ B`.
- `RC4` (`regionCondExpect_congr_exterior`): the conditional expectation reads only the links
  outside `P`.
- `RC5` (`ymExpect4D_mul_regionCondExpect_eq`), THE PULL-OUT: for continuous `H` that does not
  read `P` and continuous `Φ`, `E[H · Φ] = E[H · regionCondExpect Φ]`.
- `RC6` (`regionCondExpect_congr_closure`), THE MARKOV PROPERTY: if every plaquette that reads a
  link of `P` reads only links of `Q`, and `Φ` reads only `Q`, then `regionCondExpect Φ` reads
  only the links of `Q` outside `P`.
- `RC7` (`regionCondExpect_gaugeTransform4D`): for a class function `s`, the conditional
  expectation at a gauge-transformed configuration is the conditional expectation of the
  gauge-transformed function.

## What this file does not prove

It holds no cluster inequality, no statement about a coupling, and no statement about a time
slab; the slab is `SlabTwoSliceReduction4D`.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory

namespace Aperanton.RegionConditionalExpectation4D

open Aperanton Aperanton.LatticeGaugeModel4D

noncomputable section

/-! ## Section 1. Patching a configuration on a set of links -/

section Patch

variable {G : Type*} {N : Fin 4 → ℕ} (P : Link4D N → Prop) [DecidablePred P]

/-- A configuration patched: the links of `P` from `u_in`, the other links from `W`. -/
def patchLinks (u_in : Subtype P → G) (W : Link4D N → G) : Link4D N → G :=
  fun e ↦ if he : P e then u_in ⟨e, he⟩ else W e

lemma patchLinks_of_mem (u_in : Subtype P → G) (W : Link4D N → G) {e : Link4D N}
    (he : P e) : patchLinks P u_in W e = u_in ⟨e, he⟩ := by
  simp only [patchLinks, he, ↓reduceDIte]

lemma patchLinks_of_not_mem (u_in : Subtype P → G) (W : Link4D N → G) {e : Link4D N}
    (he : ¬ P e) : patchLinks P u_in W e = W e := by
  simp only [patchLinks, he, ↓reduceDIte]

/-- Two configurations that agree outside `P` have the same patches. -/
lemma patchLinks_congr_exterior (u_in : Subtype P → G) {W₁ W₂ : Link4D N → G}
    (hW : ∀ e : Link4D N, ¬ P e → W₁ e = W₂ e) :
    patchLinks P u_in W₁ = patchLinks P u_in W₂ := by
  funext e
  by_cases he : P e
  · rw [patchLinks_of_mem P u_in W₁ he, patchLinks_of_mem P u_in W₂ he]
  · rw [patchLinks_of_not_mem P u_in W₁ he, patchLinks_of_not_mem P u_in W₂ he, hW e he]

lemma continuous_patchLinks_pair [TopologicalSpace G] :
    Continuous (fun p : (Link4D N → G) × (Subtype P → G) ↦ patchLinks P p.2 p.1) := by
  refine continuous_pi fun e ↦ ?_
  by_cases he : P e
  · have h1 : (fun p : (Link4D N → G) × (Subtype P → G) ↦ patchLinks P p.2 p.1 e) =
        fun p ↦ p.2 ⟨e, he⟩ := funext fun p ↦ patchLinks_of_mem P p.2 p.1 he
    rw [h1]
    exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_snd
  · have h2 : (fun p : (Link4D N → G) × (Subtype P → G) ↦ patchLinks P p.2 p.1 e) =
        fun p ↦ p.1 e := funext fun p ↦ patchLinks_of_not_mem P p.2 p.1 he
    rw [h2]
    exact (continuous_apply e).comp continuous_fst

lemma continuous_patchLinks_left [TopologicalSpace G] (W : Link4D N → G) :
    Continuous (fun u_in : Subtype P → G ↦ patchLinks P u_in W) :=
  (continuous_patchLinks_pair P).comp (continuous_const.prodMk continuous_id)

/-- A plaquette reads a link of `P`. -/
def plaqReads (p : Plaquette4D N) : Prop :=
  P (p.1, p.2.1.1) ∨ P (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∨
    P (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∨ P (p.1, p.2.1.2)

instance instDecidablePredPlaqReads : DecidablePred (plaqReads P) := fun p ↦ by
  unfold plaqReads
  infer_instance

/-- All four links of a plaquette are in `Q`. -/
def plaqInside (Q : Link4D N → Prop) (p : Plaquette4D N) : Prop :=
  Q (p.1, p.2.1.1) ∧ Q (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∧
    Q (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∧ Q (p.1, p.2.1.2)

/-- The holonomy of a plaquette that reads no link of `P` does not see the patch. -/
lemma plaquetteHolonomy4D_patchLinks_of_not_reads [Group G] (u_in : Subtype P → G)
    (W : Link4D N → G) {p : Plaquette4D N} (hp : ¬ plaqReads P p) :
    plaquetteHolonomy4D (patchLinks P u_in W) p = plaquetteHolonomy4D W p := by
  unfold plaqReads at hp
  push Not at hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  unfold plaquetteHolonomy4D
  dsimp only
  rw [patchLinks_of_not_mem P u_in W h1, patchLinks_of_not_mem P u_in W h2,
    patchLinks_of_not_mem P u_in W h3, patchLinks_of_not_mem P u_in W h4]

/-- The holonomy of a plaquette inside `Q` is the same for two configurations that agree on
    `Q`. -/
lemma plaquetteHolonomy4D_congr_inside [Group G] {Q : Link4D N → Prop} {U₁ U₂ : Link4D N → G}
    (hU : ∀ e : Link4D N, Q e → U₁ e = U₂ e) {p : Plaquette4D N} (hp : plaqInside Q p) :
    plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  unfold plaquetteHolonomy4D
  dsimp only
  rw [hU _ h1, hU _ h2, hU _ h3, hU _ h4]

/-- The gauge action on the links of `P`. -/
def regionGauge [Group G] (γ : Site4D N → G) (u : Subtype P → G) : Subtype P → G :=
  fun e ↦ γ e.1.1 * u e * (γ (shiftSite4D e.1.1 e.1.2))⁻¹

/-- A gauge transformation of a patched configuration is the patch of the transformed data. -/
lemma gaugeTransform4D_patchLinks [Group G] (γ : Site4D N → G) (u_in : Subtype P → G)
    (W : Link4D N → G) :
    gaugeTransform4D γ (patchLinks P u_in W) =
      patchLinks P (regionGauge P γ u_in) (gaugeTransform4D γ W) := by
  funext e
  by_cases he : P e
  · rw [patchLinks_of_mem P _ _ he]
    unfold gaugeTransform4D regionGauge
    rw [patchLinks_of_mem P u_in W he]
  · rw [patchLinks_of_not_mem P _ _ he]
    unfold gaugeTransform4D
    rw [patchLinks_of_not_mem P u_in W he]

end Patch

/-! ## Section 2. The conditional expectation -/

section CondExpect

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The product Haar probability measure on the links of `P`. -/
def regionHaar (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (P : Link4D N → Prop) [DecidablePred P] :
    Measure (Subtype P → G) :=
  Measure.pi (fun _ : Subtype P ↦ probHaar G)

instance instIsProbabilityMeasureRegionHaar (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (P : Link4D N → Prop) [DecidablePred P] : IsProbabilityMeasure (regionHaar G N P) := by
  unfold regionHaar
  infer_instance

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The conditional partition function: the integral of the Wilson weight over the links of
    `P`, the other links held at `W`. -/
def regionCondPartition (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (W : Link4D N → G) : ℝ :=
  ∫ u_in : Subtype P → G, wilsonBoltzmann4D s β (patchLinks P u_in W) ∂(regionHaar G N P)

/-- The conditional Wilson expectation of `Φ` given the links outside `P`. -/
def regionCondExpect (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (Φ : (Link4D N → G) → ℝ) (W : Link4D N → G) : ℝ :=
  (∫ u_in : Subtype P → G,
      wilsonBoltzmann4D s β (patchLinks P u_in W) * Φ (patchLinks P u_in W)
        ∂(regionHaar G N P)) /
    regionCondPartition G s β P W

/-- **`RC1`.** The conditional partition function is positive. -/
theorem regionCondPartition_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] (W : Link4D N → G) :
    0 < regionCondPartition G s β P W := by
  let f : (Subtype P → G) → ℝ := fun u_in ↦ wilsonBoltzmann4D s β (patchLinks P u_in W)
  have hf_cont : Continuous f :=
    (continuous_wilsonBoltzmann4D G hs β).comp (continuous_patchLinks_left P W)
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hu₀_pos : 0 < f u₀ := Real.exp_pos _
  have hmono : (∫ _u : Subtype P → G, f u₀ ∂(regionHaar G N P)) ≤
      regionCondPartition G s β P W :=
    integral_mono (integrable_const _)
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u))
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le hu₀_pos hmono

/-- **`RC2`.** The conditional partition function and the conditional expectation of a
    continuous function are continuous. -/
theorem continuous_regionCondExpect {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {Φ : (Link4D N → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (regionCondPartition G s β P) ∧ Continuous (regionCondExpect G s β P Φ) := by
  have hpatch := continuous_patchLinks_pair (G := G) P
  have hB : Continuous (fun p : (Link4D N → G) × (Subtype P → G) ↦
      wilsonBoltzmann4D s β (patchLinks P p.2 p.1)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hpart_s := continuous_parametric_integral_of_continuous
    (μ := regionHaar G N P)
    (f := fun (W : Link4D N → G) (u_in : Subtype P → G) ↦
      wilsonBoltzmann4D s β (patchLinks P u_in W)) hB isCompact_univ
  simp only [Measure.restrict_univ] at hpart_s
  have hpart : Continuous (regionCondPartition G s β P) := hpart_s
  have hnum_s := continuous_parametric_integral_of_continuous
    (μ := regionHaar G N P)
    (f := fun (W : Link4D N → G) (u_in : Subtype P → G) ↦
      wilsonBoltzmann4D s β (patchLinks P u_in W) * Φ (patchLinks P u_in W))
    (hB.mul (hΦ.comp hpatch)) isCompact_univ
  simp only [Measure.restrict_univ] at hnum_s
  exact ⟨hpart, hnum_s.div hpart fun W ↦ (regionCondPartition_pos G hs β P W).ne'⟩

/-- **`RC3`.** A bound of `Φ` is a bound of its conditional expectation. -/
theorem abs_regionCondExpect_le {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {Φ : (Link4D N → G) → ℝ} (hΦ : Continuous Φ)
    {B : ℝ} (hB : ∀ U, |Φ U| ≤ B) (W : Link4D N → G) :
    |regionCondExpect G s β P Φ W| ≤ B := by
  have hZ := regionCondPartition_pos G hs β P W
  unfold regionCondExpect
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have hpatch : Continuous (fun u_in : Subtype P → G ↦ patchLinks P u_in W) :=
    continuous_patchLinks_left P W
  have hw_cont : Continuous (fun u_in : Subtype P → G ↦
      wilsonBoltzmann4D s β (patchLinks P u_in W)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hprod_cont := hw_cont.mul (hΦ.comp hpatch)
  calc |∫ u_in, wilsonBoltzmann4D s β (patchLinks P u_in W) *
          Φ (patchLinks P u_in W) ∂(regionHaar G N P)|
      ≤ ∫ u_in, ‖wilsonBoltzmann4D s β (patchLinks P u_in W) *
          Φ (patchLinks P u_in W)‖ ∂(regionHaar G N P) :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ u_in, wilsonBoltzmann4D s β (patchLinks P u_in W) * B ∂(regionHaar G N P) := by
        refine integral_mono
          (hprod_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((hw_cont.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          fun u_in ↦ ?_
        have hw_pos : 0 < wilsonBoltzmann4D s β (patchLinks P u_in W) := Real.exp_pos _
        change ‖wilsonBoltzmann4D s β (patchLinks P u_in W) * Φ (patchLinks P u_in W)‖ ≤
          wilsonBoltzmann4D s β (patchLinks P u_in W) * B
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
        exact mul_le_mul_of_nonneg_left (hB _) hw_pos.le
    _ = B * regionCondPartition G s β P W := by
        rw [integral_mul_const, mul_comm]
        rfl

/-- **`RC4`.** The conditional expectation reads only the links outside `P`. -/
theorem regionCondExpect_congr_exterior (s : G → ℝ) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] (Φ : (Link4D N → G) → ℝ)
    {W₁ W₂ : Link4D N → G} (hW : ∀ e : Link4D N, ¬ P e → W₁ e = W₂ e) :
    regionCondExpect G s β P Φ W₁ = regionCondExpect G s β P Φ W₂ := by
  have hpatch : ∀ u_in : Subtype P → G, patchLinks P u_in W₁ = patchLinks P u_in W₂ :=
    fun u_in ↦ patchLinks_congr_exterior P u_in hW
  unfold regionCondExpect regionCondPartition
  simp_rw [hpatch]

/-- **`RC5`, THE PULL-OUT.** For continuous `H` that does not read the links of `P` and
    continuous `Φ`: the Wilson expectation of `H · Φ` is that of `H · regionCondExpect Φ`. -/
theorem ymExpect4D_mul_regionCondExpect_eq {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H Φ : (Link4D N → G) → ℝ}
    (hH_cont : Continuous H) (hΦ_cont : Continuous Φ)
    (hH_ext : ∀ U₁ U₂ : Link4D N → G, (∀ e : Link4D N, ¬ P e → U₁ e = U₂ e) → H U₁ = H U₂) :
    ymExpect4D G s β N (fun U ↦ H U * Φ U) =
      ymExpect4D G s β N (fun U ↦ H U * regionCondExpect G s β P Φ U) := by
  unfold ymExpect4D
  congr 1
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D N ↦ G) P
  let μ_in := regionHaar G N P
  let μ_out : Measure ({e : Link4D N // ¬ P e} → G) := Measure.pi (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure μ_out := by unfold μ_out; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G N) := by
    unfold linkHaar4D μ_in regionHaar μ_out
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D N ↦ probHaar G) P).symm
  let liftOut : ({e : Link4D N // ¬ P e} → G) → (Link4D N → G) :=
    fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
  have hme_patch : ∀ (u_in : Subtype P → G) (w_out : {e : Link4D N // ¬ P e} → G),
      me.symm (u_in, w_out) = patchLinks P u_in (liftOut w_out) := by
    intro u_in w_out
    funext e
    by_cases he : P e <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchLinks, liftOut, he]
  have hsymm_cont : Continuous me.symm := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : P e
    · have h1 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.1 ⟨e, he⟩ := by
        funext p
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h1]
      exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
    · have h2 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.2 ⟨e, he⟩ := by
        funext p
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h2]
      exact (continuous_apply (⟨e, he⟩ : {e' // ¬ P e'})).comp continuous_snd
  have hcond_cont := (continuous_regionCondExpect G hs β P hΦ_cont).2
  have hB_cont := continuous_wilsonBoltzmann4D G (N := N) hs β
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map]
  have hint_L : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (H (me.symm p) * Φ (me.symm p))) (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hH_cont.comp hsymm_cont).mul
      (hΦ_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (H (me.symm p) * regionCondExpect G s β P Φ (me.symm p))) (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hH_cont.comp hsymm_cont).mul
      (hcond_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
  dsimp only
  have hH_indep : ∀ u_in : Subtype P → G, H (me.symm (u_in, w_out)) = H (liftOut w_out) :=
    fun u_in ↦ hH_ext _ _ fun e he ↦ by
      rw [hme_patch]
      exact patchLinks_of_not_mem P u_in (liftOut w_out) he
  have hC_indep : ∀ u_in : Subtype P → G,
      regionCondExpect G s β P Φ (me.symm (u_in, w_out)) =
        regionCondExpect G s β P Φ (liftOut w_out) := fun u_in ↦
    regionCondExpect_congr_exterior G s β P Φ fun e he ↦ by
      rw [hme_patch]
      exact patchLinks_of_not_mem P u_in (liftOut w_out) he
  have hlhs_pull : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
        (H (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) ∂μ_in) =
      H (liftOut w_out) *
        ∫ u_in, wilsonBoltzmann4D s β (patchLinks P u_in (liftOut w_out)) *
          Φ (patchLinks P u_in (liftOut w_out)) ∂μ_in := by
    have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (H (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) =
        H (liftOut w_out) *
          (wilsonBoltzmann4D s β (patchLinks P u_in (liftOut w_out)) *
            Φ (patchLinks P u_in (liftOut w_out))) := fun u_in ↦ by
      rw [hH_indep u_in, hme_patch u_in w_out]
      ring
    simp_rw [hpt, integral_const_mul]
  have hrhs_pull : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
        (H (me.symm (u_in, w_out)) *
          regionCondExpect G s β P Φ (me.symm (u_in, w_out))) ∂μ_in) =
      (H (liftOut w_out) * regionCondExpect G s β P Φ (liftOut w_out)) *
        regionCondPartition G s β P (liftOut w_out) := by
    have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (H (me.symm (u_in, w_out)) *
            regionCondExpect G s β P Φ (me.symm (u_in, w_out))) =
        (H (liftOut w_out) * regionCondExpect G s β P Φ (liftOut w_out)) *
          wilsonBoltzmann4D s β (patchLinks P u_in (liftOut w_out)) := fun u_in ↦ by
      rw [hH_indep u_in, hC_indep u_in, hme_patch u_in w_out]
      ring
    simp_rw [hpt, integral_const_mul]
    rfl
  rw [hlhs_pull, hrhs_pull]
  have hZ_ne := (regionCondPartition_pos G hs β P (liftOut w_out)).ne'
  unfold regionCondExpect
  rw [mul_assoc, div_mul_cancel₀ _ hZ_ne]

/-! ## Section 3 (`RC6`). The Markov property -/

/-- The Wilson weight of the plaquettes that read a link of `P`. -/
def regionInnerWeight (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (U : Link4D N → G) : ℝ :=
  Real.exp (β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ plaqReads P p),
    s (plaquetteHolonomy4D U p))

/-- The Wilson weight of the plaquettes that read no link of `P`. -/
def regionOuterWeight (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (U : Link4D N → G) : ℝ :=
  Real.exp (β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ ¬ plaqReads P p),
    s (plaquetteHolonomy4D U p))

lemma wilsonBoltzmann4D_eq_inner_mul_outer (s : G → ℝ) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] (U : Link4D N → G) :
    wilsonBoltzmann4D s β U =
      regionInnerWeight G s β P U * regionOuterWeight G s β P U := by
  unfold wilsonBoltzmann4D wilsonAction4D regionInnerWeight regionOuterWeight
  rw [← Real.exp_add, ← mul_add, Finset.sum_filter_add_sum_filter_not]

lemma regionOuterWeight_patchLinks (s : G → ℝ) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] (u_in : Subtype P → G) (W : Link4D N → G) :
    regionOuterWeight G s β P (patchLinks P u_in W) = regionOuterWeight G s β P W := by
  unfold regionOuterWeight
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [plaquetteHolonomy4D_patchLinks_of_not_reads P u_in W (Finset.mem_filter.mp hp).2]

lemma regionInnerWeight_patchLinks_congr (s : G → ℝ) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {Q : Link4D N → Prop}
    (hPQ : ∀ p : Plaquette4D N, plaqReads P p → plaqInside Q p)
    (u_in : Subtype P → G) {W₁ W₂ : Link4D N → G}
    (hW : ∀ e : Link4D N, Q e → ¬ P e → W₁ e = W₂ e) :
    regionInnerWeight G s β P (patchLinks P u_in W₁) =
      regionInnerWeight G s β P (patchLinks P u_in W₂) := by
  have hpatch : ∀ e : Link4D N, Q e → patchLinks P u_in W₁ e = patchLinks P u_in W₂ e := by
    intro e hQ
    by_cases he : P e
    · rw [patchLinks_of_mem P u_in W₁ he, patchLinks_of_mem P u_in W₂ he]
    · rw [patchLinks_of_not_mem P u_in W₁ he, patchLinks_of_not_mem P u_in W₂ he, hW e hQ he]
  unfold regionInnerWeight
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [plaquetteHolonomy4D_congr_inside hpatch (hPQ p (Finset.mem_filter.mp hp).2)]

/-- The conditional expectation as a ratio of integrals of the inner weight. -/
lemma regionCondExpect_eq_inner (s : G → ℝ) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] (Φ : (Link4D N → G) → ℝ) (W : Link4D N → G) :
    regionCondExpect G s β P Φ W =
      (∫ u_in, regionInnerWeight G s β P (patchLinks P u_in W) * Φ (patchLinks P u_in W)
          ∂(regionHaar G N P)) /
        (∫ u_in, regionInnerWeight G s β P (patchLinks P u_in W) ∂(regionHaar G N P)) := by
  unfold regionCondExpect regionCondPartition
  have hnum_pt : ∀ u_in : Subtype P → G,
      wilsonBoltzmann4D s β (patchLinks P u_in W) * Φ (patchLinks P u_in W) =
        regionOuterWeight G s β P W *
          (regionInnerWeight G s β P (patchLinks P u_in W) * Φ (patchLinks P u_in W)) :=
    fun u_in ↦ by
      rw [wilsonBoltzmann4D_eq_inner_mul_outer G s β P, regionOuterWeight_patchLinks G s β P u_in W]
      ring
  have hden_pt : ∀ u_in : Subtype P → G,
      wilsonBoltzmann4D s β (patchLinks P u_in W) =
        regionOuterWeight G s β P W * regionInnerWeight G s β P (patchLinks P u_in W) :=
    fun u_in ↦ by
      rw [wilsonBoltzmann4D_eq_inner_mul_outer G s β P, regionOuterWeight_patchLinks G s β P u_in W]
      ring
  simp_rw [hnum_pt, hden_pt, integral_const_mul]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- **`RC6`, THE MARKOV PROPERTY.** If every plaquette that reads a link of `P` has its four
    links in `Q`, and `Φ` reads only the links of `Q`, then the conditional expectation of `Φ`
    given the links outside `P` reads only the links of `Q` outside `P`. -/
theorem regionCondExpect_congr_closure (s : G → ℝ) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {Q : Link4D N → Prop}
    (hPQ : ∀ p : Plaquette4D N, plaqReads P p → plaqInside Q p)
    {Φ : (Link4D N → G) → ℝ}
    (hΦ_loc : ∀ U₁ U₂ : Link4D N → G, (∀ e : Link4D N, Q e → U₁ e = U₂ e) → Φ U₁ = Φ U₂)
    {W₁ W₂ : Link4D N → G} (hW : ∀ e : Link4D N, Q e → ¬ P e → W₁ e = W₂ e) :
    regionCondExpect G s β P Φ W₁ = regionCondExpect G s β P Φ W₂ := by
  rw [regionCondExpect_eq_inner G s β P Φ W₁, regionCondExpect_eq_inner G s β P Φ W₂]
  have hΦ_pt : ∀ u_in : Subtype P → G,
      Φ (patchLinks P u_in W₁) = Φ (patchLinks P u_in W₂) := fun u_in ↦
    hΦ_loc _ _ fun e hQ ↦ by
      by_cases he : P e
      · rw [patchLinks_of_mem P u_in W₁ he, patchLinks_of_mem P u_in W₂ he]
      · rw [patchLinks_of_not_mem P u_in W₁ he, patchLinks_of_not_mem P u_in W₂ he, hW e hQ he]
  have hB_pt : ∀ u_in : Subtype P → G,
      regionInnerWeight G s β P (patchLinks P u_in W₁) =
        regionInnerWeight G s β P (patchLinks P u_in W₂) := fun u_in ↦
    regionInnerWeight_patchLinks_congr G s β P hPQ u_in hW
  simp_rw [hB_pt, hΦ_pt]

/-! ## Section 4 (`RC7`). Gauge covariance -/

/-- The gauge action on the links of `P` preserves the product Haar measure. -/
theorem measurePreserving_regionGauge (P : Link4D N → Prop) [DecidablePred P]
    (γ : Site4D N → G) :
    MeasurePreserving (regionGauge P γ) (regionHaar G N P) (regionHaar G N P) := by
  have hcont : Continuous (regionGauge P γ : (Subtype P → G) → (Subtype P → G)) :=
    continuous_pi fun e ↦ (continuous_const.mul (continuous_apply e)).mul continuous_const
  have hmeas : Measurable (regionGauge P γ : (Subtype P → G) → (Subtype P → G)) :=
    hcont.measurable
  refine ⟨hmeas, ?_⟩
  unfold regionHaar
  symm
  refine Measure.pi_eq fun t ht ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht)]
  have hpre : (regionGauge P γ) ⁻¹' (Set.univ.pi t) =
      Set.univ.pi (fun e : Subtype P ↦
        (fun u : G ↦ γ e.1.1 * u * (γ (shiftSite4D e.1.1 e.1.2))⁻¹) ⁻¹' (t e)) := by
    ext u
    simp [regionGauge]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hmp_e := measurePreserving_bilateral_mul G (γ e.1.1) (γ (shiftSite4D e.1.1 e.1.2))⁻¹
  exact hmp_e.measure_preimage (ht e).nullMeasurableSet

/-- **`RC7`.** For a class function `s`: the conditional expectation at a gauge-transformed
    configuration is the conditional expectation of the gauge-transformed function. -/
theorem regionCondExpect_gaugeTransform4D {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {Φ : (Link4D N → G) → ℝ} (hΦ : Continuous Φ)
    (γ : Site4D N → G) (W : Link4D N → G) :
    regionCondExpect G s β P Φ (gaugeTransform4D γ W) =
      regionCondExpect G s β P (fun U ↦ Φ (gaugeTransform4D γ U)) W := by
  have hmp := measurePreserving_regionGauge G P γ
  have hpatchc : Continuous (fun u_in : Subtype P → G ↦
      patchLinks P u_in (gaugeTransform4D γ W)) := continuous_patchLinks_left P _
  have hwc : Continuous (fun u_in : Subtype P → G ↦
      wilsonBoltzmann4D s β (patchLinks P u_in (gaugeTransform4D γ W))) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatchc
  have hkey : ∀ u_in : Subtype P → G,
      patchLinks P (regionGauge P γ u_in) (gaugeTransform4D γ W) =
        gaugeTransform4D γ (patchLinks P u_in W) := fun u_in ↦
    (gaugeTransform4D_patchLinks P γ u_in W).symm
  have hcov : ∀ F : (Subtype P → G) → ℝ, Continuous F →
      ∫ u_in, F u_in ∂(regionHaar G N P) =
        ∫ u_in, F (regionGauge P γ u_in) ∂(regionHaar G N P) := by
    intro F hF
    have h := integral_map (μ := regionHaar G N P) (φ := regionGauge P γ)
      hmp.measurable.aemeasurable (f := F)
      (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable)
    rw [hmp.map_eq] at h
    exact h
  have hden : regionCondPartition G s β P (gaugeTransform4D γ W) =
      regionCondPartition G s β P W := by
    unfold regionCondPartition
    rw [hcov _ hwc]
    refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
    change wilsonBoltzmann4D s β
        (patchLinks P (regionGauge P γ u_in) (gaugeTransform4D γ W)) =
      wilsonBoltzmann4D s β (patchLinks P u_in W)
    rw [hkey u_in, wilsonBoltzmann4D_gauge_invariant s hs_conj β γ]
  have hnum : (∫ u_in : Subtype P → G,
        wilsonBoltzmann4D s β (patchLinks P u_in (gaugeTransform4D γ W)) *
          Φ (patchLinks P u_in (gaugeTransform4D γ W)) ∂(regionHaar G N P)) =
      ∫ u_in : Subtype P → G, wilsonBoltzmann4D s β (patchLinks P u_in W) *
        Φ (gaugeTransform4D γ (patchLinks P u_in W)) ∂(regionHaar G N P) := by
    rw [hcov (fun u_in ↦ wilsonBoltzmann4D s β (patchLinks P u_in (gaugeTransform4D γ W)) *
      Φ (patchLinks P u_in (gaugeTransform4D γ W))) (hwc.mul (hΦ.comp hpatchc))]
    refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
    change wilsonBoltzmann4D s β
          (patchLinks P (regionGauge P γ u_in) (gaugeTransform4D γ W)) *
        Φ (patchLinks P (regionGauge P γ u_in) (gaugeTransform4D γ W)) =
      wilsonBoltzmann4D s β (patchLinks P u_in W) *
        Φ (gaugeTransform4D γ (patchLinks P u_in W))
    rw [hkey u_in, wilsonBoltzmann4D_gauge_invariant s hs_conj β γ]
  unfold regionCondExpect
  rw [hnum, hden]

end CondExpect

end

#print axioms regionCondPartition_pos
#print axioms continuous_regionCondExpect
#print axioms abs_regionCondExpect_le
#print axioms regionCondExpect_congr_exterior
#print axioms ymExpect4D_mul_regionCondExpect_eq
#print axioms regionCondExpect_congr_closure
#print axioms regionCondExpect_gaugeTransform4D

end Aperanton.RegionConditionalExpectation4D
