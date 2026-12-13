/-
  Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
  The co-moving move of the exit links in a general group: the turn of a coarse link is
  carried to the end of its wire along one fixed order of the far cell (the tree order)
  before it multiplies the exit link. The move preserves the Haar measure of the fine links,
  no transport reads it, the wire of the tree order co-moves exactly, and every other wire
  reads the commutator of the turn with a closed loop of the far cell. With it the second
  difference of the integrated slice along ANY coarse field is at most the fibre mean of the
  second difference of Wilson's action under the move plus the kernel's own bracket, and the
  bracket is bounded FROM a bound of the plaquette function at a commutator.
-/
import Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D
import Batteries.Tactic.OpenPrivate

set_option linter.style.header false

/-!
# The stapled kernel under the transported co-moving move

## What it binds

The co-moving move `exitMove` of the fine field by a coarse field and the stapled kernel under
it where the far transports commute with the turn (root 1004); the transports `fwdTransPath`,
the wires `stapledPathHolonomy`, the stapled link action `stapledLinkAct`, its normaliser
`stapledLinkNorm`, the kernels `stapledLinkKer` and `stapledBlockKer`; the second difference
of a free energy along two moves that preserve the Haar measure (root 998); Wilson's action
`wilsonAction4D`, Wilson's expectation `ymExpect4D` and the fibre mean `softFibreMean`.

## What it proves

* `TCM0` (`measurePreserving_skewRightMul_linkHaar4D`). A move that multiplies every link on
  the right by a field READ FROM THE CONFIGURATION preserves the Haar measure of the links,
  FROM the field being the unit on a set of links and reading the links of that set only.
* `TCM1` (`farTrans`, `transField`, `transMove`, `transMove_intra`, `transMove_exitLink`,
  `continuous_transMove`, `measurePreserving_transMove_linkHaar4D`). THE TRANSPORTED CO-MOVING
  MOVE by a coarse field `W` along an order `σ₀`: the exit link of the wire `η` of the coarse
  link `ℓ` is multiplied on the right by `F⁻¹ (W ℓ) F`, `F` the transport of the far cell to
  the offset `η` along `σ₀`; every fine link inside a block is kept. The move is continuous
  and preserves the Haar measure of the fine links, in every group.
* `TCM2` (`fwdTransPath_congr_intra`, `fwdTransPath_transMove`, `farLoop`, `farLoop_self`,
  `stapledPathHolonomy_transMove`, `stapledPathHolonomy_transMove_treeOrder`). No transport
  reads the move. The wire of the order `σ` is multiplied on the right by `g (W ℓ) g⁻¹`, `g`
  the closed loop of the far cell out along `σ` and back along `σ₀`; the wire of the order
  `σ₀` is multiplied by `W ℓ`.
* `TCM3` (`stapledLinkAct_transMove`, `stapledLinkAct_transMove_sub_abs_le`). For a class
  function `s`, the action of the moved field at the coarse link `v (W ℓ)` is the sum over the
  wires of `s` at the inverse wire times `v` times the commutator `(W ℓ) g (W ℓ)⁻¹ g⁻¹`. FROM
  `|s (h c) − s h| ≤ d c` for all `h`, `c`: it differs from the action of the field at `v` by
  at most `(a / 192)` times the sum over the wires of `d` at that commutator.
* `TCM4` (`log_stapledLinkNorm_transMove_sub_abs_le`,
  `log_stapledLinkKer_transMove_sub_abs_le`, `log_stapledBlockKer_transMove_sub_abs_le`). FROM
  a bound `ε ℓ` of the difference of the two actions at every `v`: the logarithms of the
  normalisers differ by at most `ε ℓ`, of the link kernels by at most `2 ε ℓ`, and of the
  block kernels at `(transMove U, V W)` and at `(U, V)` by at most `2 Σ ε ℓ`.
* `TCM5` (`stapled_integratedSlice_secondDifference_le_wilson_add_kernel`,
  `stapled_integratedSlice_secondDifference_le_wilson_add_commutators`). IN EVERY GROUP, for
  every coarse field `W`: `F(V W) + F(V W⁻¹) − 2 F(V)` is at most the fibre mean at `V` of the
  second difference of Wilson's action under the move plus the kernel's bracket
  `2 log ker(U, V) − log ker(T_W U, V W) − log ker(T_W⁻¹ U, V W⁻¹)`. FROM a continuous `d`
  with `|s (h c) − s h| ≤ d c`, for a class function `s` and `0 ≤ a`: the bracket is at most
  `(a / 96)` times the sum over the coarse links and the wires of `d` at the commutators of
  `W ℓ` and of `(W ℓ)⁻¹` with the loop, inside the same fibre mean.

## How it meets the other roots

Root 1004 holds the co-moving move where the far transports commute with the turn (central
values; every turn in a commutative group) and root 1007 computes Wilson's action under it.
Here the turn is any: this is act (2) of the list under root 1004's entry in the plan of the
seven statements (Task B1, the upper side of part (d1) on the lattice's own measure). The
kernel's bracket is bounded here to the FIRST order in the turn (a bound of `d` at one
commutator for each sign); the cancellation of the two signs at the first order is not used.
The count read from root 961 stays seven.

## Its strength

`TCM0` to `TCM2` are identities and a Fubini argument: no hypothesis on the group beyond the
standing ones. `TCM3` asks `s` a class function. `TCM4` takes the bound `ε` as a hypothesis;
`TCM5`'s second statement takes the function `d`. No statement bounds a loop of the far
cell: the right sides read the loops as they are.

## The domain of the theorems

Every group for `TCM1` (the values), `TCM2`, `TCM3`; every compact second countable
Hausdorff group with its Haar probability for `TCM0`, the Haar statement of `TCM1`, `TCM4`
and `TCM5`; every doubled four-dimensional torus, every order `σ₀`, every coarse field `W`,
every coupling and every sharpness (`0 ≤ a` where it is written).
-/

set_option autoImplicit false

namespace Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D
open Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D

open private condStepSite_blockSite4D_false_lbrc
  from Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

noncomputable section

/-! ## Section 0 (`TCM0`). A right move by a field read from the configuration -/

/-- **`TCM0` (`measurePreserving_skewRightMul_linkHaar4D`).** A MOVE THAT MULTIPLIES EVERY LINK
    ON THE RIGHT BY A FIELD READ FROM THE CONFIGURATION PRESERVES THE HAAR MEASURE, FROM the
    field being the unit on the links of a set `p` and reading the links of `p` only: for fixed
    links of `p` it is a right translation of the other links. -/
theorem measurePreserving_skewRightMul_linkHaar4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Link4D N → Prop)
    {Φ : (Link4D N → G) → (Link4D N → G)} (hΦc : Continuous Φ)
    (hΦ1 : ∀ (U : Link4D N → G) (e : Link4D N), p e → Φ U e = 1)
    (hΦloc : ∀ U U' : Link4D N → G, (∀ e, p e → U e = U' e) → Φ U = Φ U') :
    MeasurePreserving (fun U : Link4D N → G ↦ configRightMul (Φ U) U)
      (linkHaar4D G N) (linkHaar4D G N) := by
  classical
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D N ↦ G) p
  have hE : MeasurePreserving E (Measure.pi fun _ : Link4D N ↦ probHaar G)
      ((Measure.pi fun _ : {e // p e} ↦ probHaar G).prod
        (Measure.pi fun _ : {e // ¬p e} ↦ probHaar G)) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D N ↦ probHaar G) p
  have hEsymm : ∀ (x : {e // p e} → G) (c : {e // ¬p e} → G) (e : Link4D N) (h : p e),
      E.symm (x, c) e = x ⟨e, h⟩ := by
    intro x c e h
    change (if h' : p e then x ⟨e, h'⟩ else c ⟨e, h'⟩) = x ⟨e, h⟩
    rw [dite_eq_left h]
  -- the field read from the links of `p`, the other links set to the unit
  let g : ({e // p e} → G) → ({e // ¬p e} → G) → ({e // ¬p e} → G) :=
    fun x c i ↦ c i * Φ (E.symm (x, fun _ ↦ (1 : G))) i.1
  have hin : Measurable fun x : {e // p e} → G ↦ E.symm (x, fun _ ↦ (1 : G)) :=
    E.symm.measurable.comp (measurable_id.prodMk measurable_const)
  have hgm : Measurable (Function.uncurry g) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have h1 : Measurable fun q : ({e // p e} → G) × ({e // ¬p e} → G) ↦ q.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    have h2 : Measurable fun q : ({e // p e} → G) × ({e // ¬p e} → G) ↦
        Φ (E.symm (q.1, fun _ ↦ (1 : G))) i.1 :=
      ((measurable_pi_apply i.1).comp (hΦc.measurable.comp hin)).comp measurable_fst
    exact h1.mul h2
  have hS : MeasurePreserving
      (fun q : ({e // p e} → G) × ({e // ¬p e} → G) ↦ (id q.1, g q.1 q.2))
      ((Measure.pi fun _ : {e // p e} ↦ probHaar G).prod
        (Measure.pi fun _ : {e // ¬p e} ↦ probHaar G))
      ((Measure.pi fun _ : {e // p e} ↦ probHaar G).prod
        (Measure.pi fun _ : {e // ¬p e} ↦ probHaar G)) := by
    refine MeasurePreserving.skew_product (MeasurePreserving.id _) hgm
      (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (MeasureTheory.measurePreserving_pi (fun _ : {e // ¬p e} ↦ probHaar G)
      (fun _ : {e // ¬p e} ↦ probHaar G)
      (fun i ↦ ⟨measurable_mul_const (Φ (E.symm (x, fun _ ↦ (1 : G))) i.1),
        probHaar_mul_right G (Φ (E.symm (x, fun _ ↦ (1 : G))) i.1)⟩)).map_eq
  have hT : (fun U : Link4D N → G ↦ configRightMul (Φ U) U) =
      E.symm ∘ (fun q : ({e // p e} → G) × ({e // ¬p e} → G) ↦ (id q.1, g q.1 q.2)) ∘ E := by
    funext U
    have hloc : Φ (E.symm ((E U).1, fun _ ↦ (1 : G))) = Φ U :=
      hΦloc _ _ fun e he ↦ hEsymm _ _ e he
    have hSE : (id (E U).1, g (E U).1 (E U).2) = E (configRightMul (Φ U) U) := by
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · change U i.1 = U i.1 * Φ U i.1
        rw [hΦ1 U i.1 i.2, mul_one]
      · change U i.1 * Φ (E.symm ((E U).1, fun _ ↦ (1 : G))) i.1 = U i.1 * Φ U i.1
        rw [hloc]
    change configRightMul (Φ U) U = E.symm (id (E U).1, g (E U).1 (E U).2)
    rw [hSE]
    exact (E.symm_apply_apply _).symm
  rw [hT]
  unfold linkHaar4D
  exact hE.symm.comp (hS.comp hE)

/-! ## Section 1 (`TCM1`). The transported turn field and the move -/

/-- **`TCM1` (`farTrans`).** The far transport of the wire `η` of the coarse link `ℓ` along the
    order `σ₀`: the transport of the cell at the end of `ℓ` from its doubled site to the
    offset `η`. -/
def farTrans {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (σ₀ : Equiv.Perm (Fin 4))
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) : G :=
  fwdTransPath U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ₀

/-- **`TCM1` (`transField`).** THE TRANSPORTED TURN FIELD of a coarse field `W` at a fine field
    `U`: on the exit link of the wire `η` of the coarse link `ℓ` it is `F⁻¹ (W ℓ) F`, `F` the
    far transport of the wire along `σ₀`; on every fine link inside a block it is the unit. -/
def transField {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G)
    (U : Link4D Nf → G) : Link4D Nf → G := fun e ↦
  bif ((blockSiteEquiv hNf).symm e.1).2 e.2 then
    (farTrans σ₀ U (((blockSiteEquiv hNf).symm e.1).1, e.2)
        (Function.update ((blockSiteEquiv hNf).symm e.1).2 e.2 false))⁻¹ *
      W (((blockSiteEquiv hNf).symm e.1).1, e.2) *
      farTrans σ₀ U (((blockSiteEquiv hNf).symm e.1).1, e.2)
        (Function.update ((blockSiteEquiv hNf).symm e.1).2 e.2 false)
  else 1

/-- **`TCM1` (`transField_blockSite`).** The transported turn field at the link that leaves
    the block site `(X, ξ)` in the direction `μ`. -/
theorem transField_blockSite {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) :
    transField hNf σ₀ W U (blockSite4D (Nf := Nf) X ξ, μ) =
      bif ξ μ then
        (farTrans σ₀ U (X, μ) (Function.update ξ μ false))⁻¹ * W (X, μ) *
          farTrans σ₀ U (X, μ) (Function.update ξ μ false)
      else 1 := by
  have hsymm : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) X ξ) = (X, ξ) :=
    (blockSiteEquiv hNf).symm_apply_apply (X, ξ)
  simp only [transField, hsymm]

/-- **`TCM1` (`transMove`).** THE TRANSPORTED CO-MOVING MOVE by a coarse field `W` along the
    order `σ₀`: the right move of the fine configuration by its own transported turn field. -/
def transMove {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G)
    (U : Link4D Nf → G) : Link4D Nf → G :=
  configRightMul (transField hNf σ₀ W U) U

/-- **`TCM1` (`transMove_apply`).** The move at one fine link. -/
theorem transMove_apply {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (e : Link4D Nf) :
    transMove hNf σ₀ W U e = U e * transField hNf σ₀ W U e := rfl

/-- **`TCM1` (`transMove_intra`).** A fine link inside a block is kept. -/
theorem transMove_intra {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (z : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4} (hζ : ζ ν = false) :
    transMove hNf σ₀ W U (blockSite4D (Nf := Nf) z ζ, ν) =
      U (blockSite4D (Nf := Nf) z ζ, ν) := by
  have h := transField_blockSite hNf σ₀ W U z ζ ν
  rw [hζ] at h
  rw [transMove_apply, h]
  exact mul_one _

/-- **`TCM1` (`transMove_exitLink`).** The exit link of the wire `η` of the coarse link `ℓ` is
    multiplied on the right by the turn carried to the end of the wire. -/
theorem transMove_exitLink {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) :
    transMove hNf σ₀ W U (exitLink (Nf := Nf) ℓ η) =
      U (exitLink (Nf := Nf) ℓ η) *
        ((farTrans σ₀ U ℓ η)⁻¹ * W ℓ * farTrans σ₀ U ℓ η) := by
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hupd : Function.update (Function.update η ℓ.2 true) ℓ.2 false = η := by
    rw [Function.update_idem]
    funext ρ
    by_cases h : ρ = ℓ.2
    · rw [h, Function.update_self, hημ]
    · rw [Function.update_of_ne h]
  have hval : transField hNf σ₀ W U
      (blockSite4D (Nf := Nf) ℓ.1 (Function.update η ℓ.2 true), ℓ.2) =
      (farTrans σ₀ U ℓ η)⁻¹ * W ℓ * farTrans σ₀ U ℓ η := by
    have h := transField_blockSite hNf σ₀ W U ℓ.1 (Function.update η ℓ.2 true) ℓ.2
    rw [Function.update_self, hupd] at h
    exact h
  rw [transMove_apply, exitLink_eq_blockSite ℓ hη, hval]

/-- One conditional step of a transport is continuous in the configuration. -/
theorem continuous_condStepHol' {G : Type*} [Group G] [TopologicalSpace G]
    {Nf : Fin 4 → ℕ} (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    Continuous fun U : Link4D Nf → G ↦ condStepHol U y ν b := by
  cases b
  · exact continuous_const
  · exact continuous_apply (y, ν)

/-- A transport is continuous in the configuration. -/
theorem continuous_fwdTransPath' {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf : Fin 4 → ℕ} (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → G ↦ fwdTransPath U z η σ := by
  unfold fwdTransPath
  exact (((continuous_condStepHol' _ _ _).mul (continuous_condStepHol' _ _ _)).mul
    (continuous_condStepHol' _ _ _)).mul (continuous_condStepHol' _ _ _)

/-- A far transport is continuous in the configuration. -/
theorem continuous_farTrans {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} (σ₀ : Equiv.Perm (Fin 4)) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) :
    Continuous fun U : Link4D Nf → G ↦ farTrans σ₀ U ℓ η := by
  unfold farTrans
  exact continuous_fwdTransPath' _ _ _

/-- **`TCM1` (`continuous_transField`).** The transported turn field is continuous in the
    configuration. -/
theorem continuous_transField {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) :
    Continuous (transField hNf σ₀ W : (Link4D Nf → G) → (Link4D Nf → G)) := by
  refine continuous_pi fun e ↦ ?_
  have hval : ∀ U : Link4D Nf → G, transField hNf σ₀ W U e =
      bif ((blockSiteEquiv hNf).symm e.1).2 e.2 then
        (farTrans σ₀ U (((blockSiteEquiv hNf).symm e.1).1, e.2)
            (Function.update ((blockSiteEquiv hNf).symm e.1).2 e.2 false))⁻¹ *
          W (((blockSiteEquiv hNf).symm e.1).1, e.2) *
          farTrans σ₀ U (((blockSiteEquiv hNf).symm e.1).1, e.2)
            (Function.update ((blockSiteEquiv hNf).symm e.1).2 e.2 false)
      else 1 := fun _ ↦ rfl
  simp only [hval]
  cases ((blockSiteEquiv hNf).symm e.1).2 e.2
  · simp only [Bool.cond_false]
    exact continuous_const
  · simp only [Bool.cond_true]
    exact ((continuous_farTrans σ₀ _ _).inv.mul continuous_const).mul
      (continuous_farTrans σ₀ _ _)

/-- **`TCM1` (`continuous_transMove`).** The move is continuous in the configuration. -/
theorem continuous_transMove {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) :
    Continuous (transMove hNf σ₀ W : (Link4D Nf → G) → (Link4D Nf → G)) :=
  continuous_pi fun e ↦ (continuous_apply e).mul
    ((continuous_apply e).comp (continuous_transField hNf σ₀ W))

/-! ## Section 2 (`TCM2`). The transports and the wires under the move -/

/-- One step of a transport that starts at an offset `false` in its direction reads the links
    inside the block only. -/
theorem condStepHol_congr_intra {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    {U U' : Link4D Nf → G} (z : Site4D Nc)
    (h : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4), ζ ν = false →
      U' (blockSite4D (Nf := Nf) z ζ, ν) = U (blockSite4D (Nf := Nf) z ζ, ν))
    (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool) (hb : b = true → ζ ν = false) :
    condStepHol U' (blockSite4D (Nf := Nf) z ζ) ν b =
      condStepHol U (blockSite4D (Nf := Nf) z ζ) ν b := by
  cases b
  · rfl
  · change U' (blockSite4D (Nf := Nf) z ζ, ν) = U (blockSite4D (Nf := Nf) z ζ, ν)
    exact h ζ ν (hb rfl)

/-- **`TCM2` (`fwdTransPath_congr_intra`).** A TRANSPORT OF A CELL READS THE LINKS INSIDE THE
    CELL ONLY: two configurations that agree on the links inside the block `z` have the same
    transport from its doubled site to every offset, along every order. -/
theorem fwdTransPath_congr_intra {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {U U' : Link4D Nf → G} (z : Site4D Nc)
    (h : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4), ζ ν = false →
      U' (blockSite4D (Nf := Nf) z ζ, ν) = U (blockSite4D (Nf := Nf) z ζ, ν))
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    fwdTransPath U' (dblSite4D (Nf := Nf) z) η σ =
      fwdTransPath U (dblSite4D (Nf := Nf) z) η σ := by
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
  let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
  let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
  have hne10 : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
  have hz1 : ζ1 (σ 1) = false := Function.update_of_ne hne10 _ _
  have hz2 : ζ2 (σ 2) = false := by
    dsimp only [ζ2, ζ1, ζ0]
    rw [Function.update_of_ne hne21, Function.update_of_ne hne20]
  have hz3 : ζ3 (σ 3) = false := by
    dsimp only [ζ3, ζ2, ζ1, ζ0]
    rw [Function.update_of_ne hne32, Function.update_of_ne hne31,
      Function.update_of_ne hne30]
  have hy0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z ζ0 :=
    (blockSite4D_zeroParity z).symm
  have hs0 : condStepSite (blockSite4D (Nf := Nf) z ζ0) (σ 0) (η (σ 0)) =
      blockSite4D (Nf := Nf) z ζ1 :=
    condStepSite_blockSite4D_false_lbrc z (η (σ 0)) (fun _ ↦ rfl)
  have hs1 : condStepSite (blockSite4D (Nf := Nf) z ζ1) (σ 1) (η (σ 1)) =
      blockSite4D (Nf := Nf) z ζ2 :=
    condStepSite_blockSite4D_false_lbrc z (η (σ 1)) (fun _ ↦ hz1)
  have hs2 : condStepSite (blockSite4D (Nf := Nf) z ζ2) (σ 2) (η (σ 2)) =
      blockSite4D (Nf := Nf) z ζ3 :=
    condStepSite_blockSite4D_false_lbrc z (η (σ 2)) (fun _ ↦ hz2)
  have e0 := condStepHol_congr_intra z h ζ0 (σ 0) (η (σ 0)) (fun _ ↦ rfl)
  have e1 := condStepHol_congr_intra z h ζ1 (σ 1) (η (σ 1)) (fun _ ↦ hz1)
  have e2 := condStepHol_congr_intra z h ζ2 (σ 2) (η (σ 2)) (fun _ ↦ hz2)
  have e3 := condStepHol_congr_intra z h ζ3 (σ 3) (η (σ 3)) (fun _ ↦ hz3)
  simp only [fwdTransPath]
  rw [hy0, hs0, hs1, hs2, e0, e1, e2, e3]

/-- **`TCM2` (`transField_congr_intra`).** The transported turn field reads the links inside
    the blocks only. -/
theorem transField_congr_intra {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) {U U' : Link4D Nf → G}
    (h : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (ν : Fin 4), ζ ν = false →
      U' (blockSite4D (Nf := Nf) z ζ, ν) = U (blockSite4D (Nf := Nf) z ζ, ν)) :
    transField hNf σ₀ W U' = transField hNf σ₀ W U := by
  have hF : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool), farTrans σ₀ U' ℓ η = farTrans σ₀ U ℓ η :=
    fun ℓ η ↦ fwdTransPath_congr_intra (shiftSite4D ℓ.1 ℓ.2) (h _) η σ₀
  funext e
  simp only [transField, hF]

/-- **`TCM2` (`fwdTransPath_transMove`).** NO TRANSPORT READS THE MOVE. -/
theorem fwdTransPath_transMove {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) (z : Site4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    fwdTransPath (transMove hNf σ₀ W U) (dblSite4D (Nf := Nf) z) η σ =
      fwdTransPath U (dblSite4D (Nf := Nf) z) η σ :=
  fwdTransPath_congr_intra z (fun _ _ hζ ↦ transMove_intra hNf σ₀ W U z hζ) η σ

/-- **`TCM1` (`measurePreserving_transMove_linkHaar4D`).** THE TRANSPORTED MOVE PRESERVES THE
    HAAR MEASURE OF THE FINE LINKS, in every group and for every coarse field. -/
theorem measurePreserving_transMove_linkHaar4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) :
    MeasurePreserving (transMove hNf σ₀ W) (linkHaar4D G Nf) (linkHaar4D G Nf) := by
  have hblock : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool),
      (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ζ) = (z, ζ) :=
    fun z ζ ↦ (blockSiteEquiv hNf).symm_apply_apply (z, ζ)
  refine measurePreserving_skewRightMul_linkHaar4D
    (p := fun e : Link4D Nf ↦ ((blockSiteEquiv hNf).symm e.1).2 e.2 = false)
    (Φ := transField hNf σ₀ W) (continuous_transField hNf σ₀ W) ?_ ?_
  · intro U e he
    have he' : ((blockSiteEquiv hNf).symm e.1).2 e.2 = false := he
    simp only [transField, he', Bool.cond_false]
  · intro U U' hag
    refine transField_congr_intra hNf σ₀ W (U := U') (U' := U) fun z ζ ν hζ ↦ ?_
    refine hag (blockSite4D (Nf := Nf) z ζ, ν) ?_
    change ((blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ζ)).2 ν = false
    rw [hblock z ζ]
    exact hζ

/-- **`TCM2` (`farLoop`).** THE LOOP OF THE FAR CELL of the wire `η` of the coarse link `ℓ`: out
    from the doubled site of the far cell to the offset `η` along the order `σ`, back along the
    order `σ₀`. -/
def farLoop {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (σ₀ : Equiv.Perm (Fin 4))
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : G :=
  fwdTransPath U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ * (farTrans σ₀ U ℓ η)⁻¹

/-- **`TCM2` (`farLoop_self`).** The loop of the tree order is the unit. -/
theorem farLoop_self {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (σ₀ : Equiv.Perm (Fin 4))
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) :
    farLoop σ₀ U ℓ η σ₀ = 1 := by
  unfold farLoop farTrans
  group

/-- **`TCM2` (`longTwoStep_transMove`).** The two links of a wire of the coarse link `ℓ` gain
    the transported turn on the right. -/
theorem longTwoStep_transMove {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) (ℓ : Link4D Nc)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) :
    longTwoStep (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 =
      longTwoStep U (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 *
        ((farTrans σ₀ U ℓ η)⁻¹ * W ℓ * farTrans σ₀ U ℓ η) := by
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have h1 : transMove hNf σ₀ W U (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2) =
      U (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2) := transMove_intra hNf σ₀ W U ℓ.1 hημ
  have h2 : transMove hNf σ₀ W U (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2) =
      U (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2) *
        ((farTrans σ₀ U ℓ η)⁻¹ * W ℓ * farTrans σ₀ U ℓ η) :=
    transMove_exitLink hNf σ₀ W U ℓ hη
  unfold longTwoStep
  rw [h1, h2]
  exact (mul_assoc _ _ _).symm

/-- **`TCM2` (`stapledPathHolonomy_transMove`).** THE WIRE UNDER THE MOVE: the wire of the
    coarse link `ℓ` along the order `σ` is multiplied on the right by `g (W ℓ) g⁻¹`, `g` the
    loop of the far cell out along `σ` and back along `σ₀`. -/
theorem stapledPathHolonomy_transMove {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) (ℓ : Link4D Nc)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (transMove hNf σ₀ W U) ℓ η σ =
      stapledPathHolonomy U ℓ η σ *
        (farLoop σ₀ U ℓ η σ * W ℓ * (farLoop σ₀ U ℓ η σ)⁻¹) := by
  unfold stapledPathHolonomy farLoop
  rw [fwdTransPath_transMove hNf σ₀ W U ℓ.1 η σ,
    fwdTransPath_transMove hNf σ₀ W U (shiftSite4D ℓ.1 ℓ.2) η σ,
    longTwoStep_transMove hNf σ₀ W U ℓ hη]
  group

/-- **`TCM2` (`stapledPathHolonomy_transMove_treeOrder`).** THE WIRE OF THE TREE ORDER CO-MOVES
    EXACTLY: it is multiplied on the right by `W ℓ`, in every group. -/
theorem stapledPathHolonomy_transMove_treeOrder {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) (ℓ : Link4D Nc)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) :
    stapledPathHolonomy (transMove hNf σ₀ W U) ℓ η σ₀ =
      stapledPathHolonomy U ℓ η σ₀ * W ℓ := by
  rw [stapledPathHolonomy_transMove hNf σ₀ W U ℓ hη σ₀, farLoop_self]
  group

/-! ## Section 3 (`TCM3`). The stapled link action at the moved field -/

/-- **`TCM3` (`stapledLinkAct_transMove`).** THE ACTION AT THE MOVED FIELD AND THE MOVED COARSE
    LINK: for a class function `s` it is the sum over the wires of `s` at the inverse wire
    times the coarse link times the commutator of the turn with the loop of the far cell. -/
theorem stapledLinkAct_transMove {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : ∀ x y : G, s (x * y) = s (y * x)) (a : ℝ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) =
      (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v *
          (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ * (farLoop σ₀ U ℓ η σ)⁻¹)) := by
  have key : ∀ H g w : G,
      s ((H * (g * w * g⁻¹))⁻¹ * (v * w)) = s (H⁻¹ * v * (w * g * w⁻¹ * g⁻¹)) := by
    intro H g w
    have e1 : (H * (g * w * g⁻¹))⁻¹ * (v * w) = (g * w⁻¹ * g⁻¹) * (H⁻¹ * (v * w)) := by
      group
    have e2 : (H⁻¹ * (v * w)) * (g * w⁻¹ * g⁻¹) = H⁻¹ * v * (w * g * w⁻¹ * g⁻¹) := by
      group
    rw [e1, hs (g * w⁻¹ * g⁻¹) (H⁻¹ * (v * w)), e2]
  rw [stapledLinkAct_def]
  refine congrArg ((a / 192) * ·) ?_
  refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [stapledPathHolonomy_transMove hNf σ₀ W U ℓ hη σ]
  exact key _ _ _

/-- **`TCM3` (`stapledLinkAct_transMove_sub_abs_le`).** THE TWO ACTIONS DIFFER BY THE
    COMMUTATORS: FROM `|s (h c) − s h| ≤ d c` for all `h`, `c`, the action of the moved field
    at `v (W ℓ)` differs from the action of the field at `v` by at most `(a / 192)` times the
    sum over the wires of `d` at the commutator of the turn with the loop of the far cell. -/
theorem stapledLinkAct_transMove_sub_abs_le {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : ∀ x y : G, s (x * y) = s (y * x)) {a : ℝ} (ha : 0 ≤ a)
    {d : G → ℝ} (hd : ∀ h c : G, |s (h * c) - s h| ≤ d c)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) (ℓ : Link4D Nc)
    (v : G) :
    |stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) - stapledLinkAct s a U ℓ v| ≤
      (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        d (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ * (farLoop σ₀ U ℓ η σ)⁻¹) := by
  have ha' : (0 : ℝ) ≤ a / 192 := div_nonneg ha (by norm_num)
  rw [stapledLinkAct_transMove hNf hs a σ₀ W U ℓ v, stapledLinkAct_def, ← mul_sub,
    abs_mul, abs_of_nonneg ha', ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ ha'
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦ ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  exact hd _ _

/-! ## Section 4 (`TCM4`). The normaliser and the kernels FROM a bound of the two actions -/

/-- The stapled link action is continuous in the coarse link, also after a right
    translation. -/
theorem continuous_stapledLinkAct_mul_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (w : G) :
    Continuous fun v : G ↦ stapledLinkAct s a U ℓ (v * w) := by
  simp_rw [stapledLinkAct_def]
  exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦
      hs.comp (continuous_const.mul (continuous_id.mul continuous_const)))

/-- **`TCM4` (`log_stapledLinkNorm_transMove_sub_abs_le`).** THE NORMALISER UNDER THE MOVE: FROM
    a bound `ε` of the difference of the two actions at every `v`, the logarithms of the
    normalisers of the coarse link at the moved field and at the field differ by at most
    `ε`. -/
theorem log_stapledLinkNorm_transMove_sub_abs_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) {ε : ℝ}
    (hε : ∀ v : G, |stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) -
      stapledLinkAct s a U ℓ v| ≤ ε) :
    |Real.log (stapledLinkNorm G s a (transMove hNf σ₀ W U) ℓ) -
      Real.log (stapledLinkNorm G s a U ℓ)| ≤ ε := by
  have hN := stapledLinkNorm_pos G hs a U ℓ
  have hN' := stapledLinkNorm_pos G hs a (transMove hNf σ₀ W U) ℓ
  have hc0 : Continuous fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v) := by
    have h := continuous_stapledLinkAct_mul_right hs a U ℓ (1 : G)
    simp only [mul_one] at h
    exact Real.continuous_exp.comp h
  have hc1 : Continuous fun v : G ↦
      Real.exp (stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ)) :=
    Real.continuous_exp.comp
      (continuous_stapledLinkAct_mul_right hs a (transMove hNf σ₀ W U) ℓ (W ℓ))
  have hi0 := hc0.integrable_of_hasCompactSupport (μ := probHaar G)
    (HasCompactSupport.of_compactSpace _)
  have hi1 := hc1.integrable_of_hasCompactSupport (μ := probHaar G)
    (HasCompactSupport.of_compactSpace _)
  have hshift : stapledLinkNorm G s a (transMove hNf σ₀ W U) ℓ =
      ∫ v : G, Real.exp (stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ))
        ∂(probHaar G) :=
    (integral_mul_right_eq_self (μ := probHaar G)
      (fun v : G ↦ Real.exp (stapledLinkAct s a (transMove hNf σ₀ W U) ℓ v)) (W ℓ)).symm
  have hup : stapledLinkNorm G s a (transMove hNf σ₀ W U) ℓ ≤
      Real.exp ε * stapledLinkNorm G s a U ℓ := by
    rw [hshift]
    unfold stapledLinkNorm
    rw [← integral_const_mul]
    refine integral_mono hi1 (hi0.const_mul _) fun v ↦ ?_
    change Real.exp (stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ)) ≤
      Real.exp ε * Real.exp (stapledLinkAct s a U ℓ v)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hε v)).2])
  have hlo : Real.exp (-ε) * stapledLinkNorm G s a U ℓ ≤
      stapledLinkNorm G s a (transMove hNf σ₀ W U) ℓ := by
    rw [hshift]
    unfold stapledLinkNorm
    rw [← integral_const_mul]
    refine integral_mono (hi0.const_mul _) hi1 fun v ↦ ?_
    change Real.exp (-ε) * Real.exp (stapledLinkAct s a U ℓ v) ≤
      Real.exp (stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ))
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hε v)).1])
  have h1 := Real.log_le_log hN' hup
  rw [Real.log_mul (Real.exp_pos ε).ne' hN.ne', Real.log_exp] at h1
  have h2 := Real.log_le_log (mul_pos (Real.exp_pos (-ε)) hN) hlo
  rw [Real.log_mul (Real.exp_pos (-ε)).ne' hN.ne', Real.log_exp] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **`TCM4` (`log_stapledLinkKer_transMove_sub_abs_le`).** THE LINK KERNEL UNDER THE MOVE:
    FROM the same bound `ε`, the logarithms of the link kernel at the moved field and the
    coarse link `v (W ℓ)` and of the link kernel at the field and `v` differ by at most
    `2 ε`. -/
theorem log_stapledLinkKer_transMove_sub_abs_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) {ε : ℝ}
    (hε : ∀ v : G, |stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) -
      stapledLinkAct s a U ℓ v| ≤ ε) (v : G) :
    |Real.log (stapledLinkKer G s a (transMove hNf σ₀ W U) ℓ (v * W ℓ)) -
      Real.log (stapledLinkKer G s a U ℓ v)| ≤ 2 * ε := by
  have hN := stapledLinkNorm_pos G hs a U ℓ
  have hN' := stapledLinkNorm_pos G hs a (transMove hNf σ₀ W U) ℓ
  have hn := abs_le.mp (log_stapledLinkNorm_transMove_sub_abs_le G hNf hs a σ₀ W U ℓ hε)
  have hv := abs_le.mp (hε v)
  unfold stapledLinkKer
  rw [Real.log_div (Real.exp_pos _).ne' hN'.ne', Real.log_div (Real.exp_pos _).ne' hN.ne',
    Real.log_exp, Real.log_exp]
  exact abs_le.mpr ⟨by linarith [hn.2, hv.1], by linarith [hn.1, hv.2]⟩

/-- The logarithm of the block kernel is the sum of the logarithms of the link kernels. -/
theorem log_stapledBlockKer_eq_sum (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    Real.log (stapledBlockKer G s a U V) =
      ∑ ℓ : Link4D Nc, Real.log (stapledLinkKer G s a U ℓ (V ℓ)) := by
  unfold stapledBlockKer
  exact Real.log_prod fun ℓ _ ↦ (stapledLinkKer_pos G hs a U ℓ (V ℓ)).ne'

/-- **`TCM4` (`log_stapledBlockKer_transMove_sub_abs_le`).** THE BLOCK KERNEL UNDER THE MOVE:
    FROM a bound `ε ℓ` of the difference of the two actions at every coarse link and every `v`,
    the logarithms of the block kernel at `(transMove U, V W)` and at `(U, V)` differ by at
    most `2 Σ ε ℓ`. -/
theorem log_stapledBlockKer_transMove_sub_abs_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (V : Link4D Nc → G) {ε : Link4D Nc → ℝ}
    (hε : ∀ (ℓ : Link4D Nc) (v : G),
      |stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) -
        stapledLinkAct s a U ℓ v| ≤ ε ℓ) :
    |Real.log (stapledBlockKer G s a (transMove hNf σ₀ W U) (V * W)) -
      Real.log (stapledBlockKer G s a U V)| ≤ 2 * ∑ ℓ : Link4D Nc, ε ℓ := by
  rw [log_stapledBlockKer_eq_sum G hs a (transMove hNf σ₀ W U) (V * W),
    log_stapledBlockKer_eq_sum G hs a U V, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  exact log_stapledLinkKer_transMove_sub_abs_le G hNf hs a σ₀ W U ℓ (hε ℓ) (V ℓ)

/-! ## Section 5 (`TCM5`). The second difference of the integrated slice in every group -/

/-- **`TCM5` (`stapled_integratedSlice_secondDifference_le_wilson_add_kernel`).** THE SECOND
    DIFFERENCE OF THE INTEGRATED SLICE ALONG ANY COARSE FIELD, IN EVERY GROUP: it is at most
    the fibre mean at `V` of the second difference of Wilson's action under the transported
    move plus the kernel's own bracket along the move. -/
theorem stapled_integratedSlice_secondDifference_le_wilson_add_kernel (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (σ₀ : Equiv.Perm (Fin 4))
    (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W))) +
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) ≤
      softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
        (fun U ↦
          (2 * wilsonAction4D s β U - wilsonAction4D s β (transMove hNf σ₀ W U) -
            wilsonAction4D s β (transMove hNf σ₀ W⁻¹ U)) +
          (2 * Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) -
            Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (transMove hNf σ₀ W U) (V * W)) -
            Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (transMove hNf σ₀ W⁻¹ U) (V * W⁻¹)))) := by
  have hc : ∀ Y : Link4D Nc → G,
      Continuous fun U : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Y :=
    fun Y ↦ continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Y
  have hp : ∀ (Y : Link4D Nc → G) (U : Link4D Nf → G),
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Y :=
    fun Y U ↦ stapledBlockKer_pos G hs a U Y
  have hw : ∀ Y : Link4D Nf → G, wilsonBoltzmann4D s β Y ≠ 0 :=
    fun Y ↦ (wilsonBoltzmann4D_pos s β Y).ne'
  have hlog : ∀ Y : Link4D Nf → G,
      Real.log (wilsonBoltzmann4D s β Y) = wilsonAction4D s β Y := fun Y ↦ by
    unfold wilsonBoltzmann4D
    exact Real.log_exp _
  have h := neg_log_ymExpect4D_secondDifference_le_of_lift hs β
    (hc (V * W)) (hc (V * W⁻¹)) (hc V) (hp (V * W)) (hp (V * W⁻¹)) (hp V)
    (Tp := transMove hNf σ₀ W) (Tm := transMove hNf σ₀ W⁻¹)
    (continuous_transMove hNf σ₀ W) (continuous_transMove hNf σ₀ W⁻¹)
    (measurePreserving_transMove_linkHaar4D G hNf σ₀ W)
    (measurePreserving_transMove_linkHaar4D G hNf σ₀ W⁻¹)
  have hpt : ∀ U : Link4D Nf → G,
      -Real.log (wilsonBoltzmann4D s β (transMove hNf σ₀ W U) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (transMove hNf σ₀ W U) (V * W)) +
        -Real.log (wilsonBoltzmann4D s β (transMove hNf σ₀ W⁻¹ U) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (transMove hNf σ₀ W⁻¹ U) (V * W⁻¹)) -
          2 * -Real.log (wilsonBoltzmann4D s β U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) =
        (2 * wilsonAction4D s β U - wilsonAction4D s β (transMove hNf σ₀ W U) -
            wilsonAction4D s β (transMove hNf σ₀ W⁻¹ U)) +
          (2 * Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) -
            Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (transMove hNf σ₀ W U) (V * W)) -
            Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (transMove hNf σ₀ W⁻¹ U) (V * W⁻¹))) := by
    intro U
    rw [Real.log_mul (hw (transMove hNf σ₀ W U)) (hp (V * W) (transMove hNf σ₀ W U)).ne',
      Real.log_mul (hw (transMove hNf σ₀ W⁻¹ U))
        (hp (V * W⁻¹) (transMove hNf σ₀ W⁻¹ U)).ne',
      Real.log_mul (hw U) (hp V U).ne',
      hlog (transMove hNf σ₀ W U), hlog (transMove hNf σ₀ W⁻¹ U), hlog U]
    ring
  exact h.trans_eq (congrArg
    (softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V))
    (funext hpt))

/-- The fibre mean is monotone in its observable. -/
theorem softFibreMean_mono' (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ F F' : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (hF : Continuous F) (hF' : Continuous F')
    (hle : ∀ U, F U ≤ F' U) :
    softFibreMean G s β κ F ≤ softFibreMean G s β κ F' := by
  unfold softFibreMean
  have hZ : 0 < ymExpect4D G s β N κ := ymExpect4D_pos_of_pos hs β hκ hκpos
  refine div_le_div_of_nonneg_right ?_ hZ.le
  exact ymExpect4D_mono G hs β N (hκ.mul hF) (hκ.mul hF')
    (fun U ↦ mul_le_mul_of_nonneg_left (hle U) (hκpos U).le)

/-- **`TCM5` (`stapled_integratedSlice_secondDifference_le_wilson_add_commutators`).** THE
    SECOND DIFFERENCE WITH THE KERNEL'S BRACKET BOUNDED BY THE COMMUTATORS: for a continuous
    class function `s`, `0 ≤ a`, and a continuous `d` with `|s (h c) − s h| ≤ d c`, the second
    difference of the integrated slice along any coarse field `W` is at most the fibre mean at
    `V` of the second difference of Wilson's action under the transported move plus
    `(a / 96)` times the sum over the coarse links and the wires of `d` at the commutators of
    `W ℓ` and of `(W ℓ)⁻¹` with the loop of the far cell. -/
theorem stapled_integratedSlice_secondDifference_le_wilson_add_commutators (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hcl : ∀ x y : G, s (x * y) = s (y * x)) {a : ℝ}
    (ha : 0 ≤ a) (β : ℝ) {d : G → ℝ} (hdc : Continuous d)
    (hd : ∀ h c : G, |s (h * c) - s h| ≤ d c) (σ₀ : Equiv.Perm (Fin 4))
    (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W))) +
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) ≤
      softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
        (fun U ↦
          (2 * wilsonAction4D s β U - wilsonAction4D s β (transMove hNf σ₀ W U) -
            wilsonAction4D s β (transMove hNf σ₀ W⁻¹ U)) +
          2 * ∑ ℓ : Link4D Nc,
            ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                d (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ * (farLoop σ₀ U ℓ η σ)⁻¹) +
              (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                d ((W ℓ)⁻¹ * farLoop σ₀ U ℓ η σ * W ℓ * (farLoop σ₀ U ℓ η σ)⁻¹))) := by
  have hcK : ∀ Y : Link4D Nc → G,
      Continuous fun U : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Y :=
    fun Y ↦ continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Y
  have hp : ∀ (Y : Link4D Nc → G) (U : Link4D Nf → G),
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Y :=
    fun Y U ↦ stapledBlockKer_pos G hs a U Y
  have hcA : Continuous fun U : Link4D Nf → G ↦ wilsonAction4D s β U := by
    have h := (continuous_wilsonBoltzmann4D G (N := Nf) hs β).log
      (fun U ↦ (wilsonBoltzmann4D_pos s β U).ne')
    have he : (fun U : Link4D Nf → G ↦ Real.log (wilsonBoltzmann4D s β U)) =
        fun U ↦ wilsonAction4D s β U := funext fun U ↦ by
      unfold wilsonBoltzmann4D
      exact Real.log_exp _
    rw [he] at h
    exact h
  have hcT : ∀ Y : Link4D Nc → G, Continuous (transMove hNf σ₀ Y :
      (Link4D Nf → G) → (Link4D Nf → G)) := fun Y ↦ continuous_transMove hNf σ₀ Y
  have hcLoop : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → G ↦ farLoop σ₀ U ℓ η σ := fun ℓ η σ ↦ by
    unfold farLoop farTrans
    exact (continuous_fwdTransPath' _ _ _).mul (continuous_fwdTransPath' _ _ _).inv
  have hcWil : Continuous fun U : Link4D Nf → G ↦
      2 * wilsonAction4D s β U - wilsonAction4D s β (transMove hNf σ₀ W U) -
        wilsonAction4D s β (transMove hNf σ₀ W⁻¹ U) :=
    ((continuous_const.mul hcA).sub (hcA.comp (hcT W))).sub (hcA.comp (hcT W⁻¹))
  have hcKer : Continuous fun U : Link4D Nf → G ↦
      2 * Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) -
        Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (transMove hNf σ₀ W U) (V * W)) -
        Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (transMove hNf σ₀ W⁻¹ U) (V * W⁻¹)) :=
    ((continuous_const.mul ((hcK V).log fun U ↦ (hp V U).ne')).sub
      (((hcK (V * W)).comp (hcT W)).log fun U ↦ (hp (V * W) _).ne')).sub
      (((hcK (V * W⁻¹)).comp (hcT W⁻¹)).log fun U ↦ (hp (V * W⁻¹) _).ne')
  have hcComm : Continuous fun U : Link4D Nf → G ↦
      2 * ∑ ℓ : Link4D Nc,
        ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            d (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ * (farLoop σ₀ U ℓ η σ)⁻¹) +
          (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            d ((W ℓ)⁻¹ * farLoop σ₀ U ℓ η σ * W ℓ * (farLoop σ₀ U ℓ η σ)⁻¹)) := by
    refine continuous_const.mul (continuous_finsetSum _ fun ℓ _ ↦ ?_)
    refine (continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦ ?_)).add (continuous_const.mul
        (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦ ?_))
    · exact hdc.comp (((continuous_const.mul (hcLoop ℓ η σ)).mul continuous_const).mul
        (hcLoop ℓ η σ).inv)
    · exact hdc.comp (((continuous_const.mul (hcLoop ℓ η σ)).mul continuous_const).mul
        (hcLoop ℓ η σ).inv)
  refine (stapled_integratedSlice_secondDifference_le_wilson_add_kernel G hNf hs a β σ₀
    W V).trans ?_
  refine softFibreMean_mono' G hs β (hcK V) (hp V) (hcWil.add hcKer) (hcWil.add hcComm)
    fun U ↦ ?_
  have hW := abs_le.mp (log_stapledBlockKer_transMove_sub_abs_le G hNf hs a σ₀ W U V
    (ε := fun ℓ ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      d (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ * (farLoop σ₀ U ℓ η σ)⁻¹))
    (fun ℓ v ↦ stapledLinkAct_transMove_sub_abs_le hNf hcl ha hd σ₀ W U ℓ v))
  have hWi := abs_le.mp (log_stapledBlockKer_transMove_sub_abs_le G hNf hs a σ₀ W⁻¹ U V
    (ε := fun ℓ ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      d ((W ℓ)⁻¹ * farLoop σ₀ U ℓ η σ * W ℓ * (farLoop σ₀ U ℓ η σ)⁻¹))
    (fun ℓ v ↦ by
      have h := stapledLinkAct_transMove_sub_abs_le hNf hcl ha hd σ₀ W⁻¹ U ℓ v
      simp only [Pi.inv_apply, inv_inv] at h
      exact h))
  have hsum : (2 * ∑ ℓ : Link4D Nc,
      ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          d (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ * (farLoop σ₀ U ℓ η σ)⁻¹) +
        (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          d ((W ℓ)⁻¹ * farLoop σ₀ U ℓ η σ * W ℓ * (farLoop σ₀ U ℓ η σ)⁻¹))) =
      2 * (∑ ℓ : Link4D Nc, (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2,
          ∑ σ : Equiv.Perm (Fin 4),
            d (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ * (farLoop σ₀ U ℓ η σ)⁻¹)) +
        2 * (∑ ℓ : Link4D Nc, (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2,
          ∑ σ : Equiv.Perm (Fin 4),
            d ((W ℓ)⁻¹ * farLoop σ₀ U ℓ η σ * W ℓ * (farLoop σ₀ U ℓ η σ)⁻¹)) := by
    rw [Finset.sum_add_distrib, mul_add]
  rw [hsum]
  linarith [hW.1, hWi.1]

end

end Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
