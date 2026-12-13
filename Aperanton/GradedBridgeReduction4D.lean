/-
  Aperanton/GradedBridgeReduction4D.lean -- THE GRADED BRIDGE REDUCTION: FROM A CHAIN OF CERTIFIED
  BLOCK-SPIN DOUBLINGS OF THE STAPLED KERNEL TO (UNB) AND TO THE CROWN'S BUNDLE.

  Serves: the operator's plan of 2026-11-20 21:1x, step 2 (staked before this file on
  `DOCS/III-EXOTHEN-II-THE-ALPOGE-CLAIMS-OF-2026-11-20-READ-AGAINST-THE-FOUR-ROADS.md`, section 23,
  commit `c5189a5594`).  The plan's record `SplitBridgeInputs` is built here on the objects the kernel
  holds, with no field `True` and no abstract relation:

    * its CERTIFIED STEP is `StapledStepBound` (GB1): for every `t` in `[0, 1]`,
        `2 E^{(b, t R_half)}[R_half] - E^{(b, t R_full)}[R_full] ≤ ε`,
      where `R` is the polymer remainder `polymerRem` of the 192-path stapled kernel between the fine
      coupling `β` on the side `2 L` and the reference coupling `b` on the side `L`.  It is, word for
      word, the hypothesis `hbnd` of `CovariantStapledBlockGauge4D.swapDefect4D_le_of_stapled_tilted_shift`.
    * its FINE-TO-COARSE TRANSFER is that theorem of the library.  It is a PROOF STEP here, not an input.
    * its CROSSOVER CHAIN and its UV ENTRANCE are the steps `k < J` and `k ≥ J` of ONE sequence of
      couplings `β k` on the sides `2 ^ k * L₀`.

  What is proved.
    GB2 `swapDefect4D_le_of_stapledChain`: the defect at the step `k` is at most the defect of the base
        plus the sum of the step errors `ε j`, `j < k`.
    GB3 `unboundedCold_of_stapledChain`: a base with defect at most `1/80 - E`, partial sums of `ε` at
        most `E`, and couplings that go to infinity give `UnboundedCold (swapDefect4D G s)`.
    GB4 `unboundedCold_of_stapledChain_arith`: the same along the ladder `β₀ + k δ`, `δ > 0`: one step
        of the coupling for each doubling of the side.
    GB5 `bridge_nonempty_of_stapledChain`: for a compact connected simple Lie group, a term of
        `NonAbelian4DCrossoverAndBlockedBridge G L.carrier`.

  THE EXACT FORM (Part II; staked in section 23.1 of the same page, commit `307d149c48`).
    GB6 `integral_blockWeight`, `continuous_blockWeight`: the blocked weight of ANY continuous weight
        under a continuous kernel of integral one is continuous and keeps the integral.
    GB7 `pairDefect_blockPair`: THE DEFECT IS EXACTLY INVARIANT under the stapled blocking of any
        pair of continuous weights (`BoxPair`).  The plan's `step_gap_transfer`, with no loss.
    GB8 `theoryDefect_blockAlong`, `theoryDefect_wilsonTheory`: after `n` blockings the defect of a
        theory at the side `L` is its defect at the side `2 ^ n * L`; for Wilson's theory it is
        `swapDefect4D`.
    GB9 `coldAt_of_blockMaps`, `coldAt_of_classChain`: a class of theories carried by blocking into
        a cold class is cold at the doubled side; along `J` classes, at the side `2 ^ J * L`.
        The plan's `crossover`: its hypothesis speaks of the blocking map alone.
    GB10 `unboundedCold_of_uvEntrance`, `unboundedCold_of_classChain_and_uvEntrance`: (UNB) from a
        cold class and a UV entrance.  GB11 `bridge_nonempty_of_classChain_and_uvEntrance`.

  WHAT THIS IS NOT (LAW 51).  It proves no `StapledStepBound` for any coupling: that is the plan's
  step 3 and the whole of the open content.  The bundle of GB5 is equivalent to (UNB)
  (`UnboundedColdRetype.bridge_nonempty_iff_unboundedCold`); its continuum slot is filled there by the
  group-blind `SpinTelegraphWitness.spinWitness`, so GB5 is the lattice half and no continuum statement.
  No `sorry`, no added axiom, no `native_decide`.
-/
import Aperanton.CovariantStapledBlockGauge4D
import Aperanton.UnboundedColdRetype4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option autoImplicit false

namespace Aperanton.GradedBridgeReduction4D

open Filter Topology MeasureTheory
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UnboundedCold Aperanton.UnboundedColdRetype

noncomputable section

/-- `2 * L` is not zero when `L` is not. -/
local instance instNeZeroTwoMul (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- `2 ^ k * L` is not zero when `L` is not. -/
local instance instNeZeroTwoPowMul (k L : ℕ) [NeZero L] : NeZero (2 ^ k * L) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L)⟩

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **GB1, THE CERTIFIED STEP.**  At the coarse side `L`, the reference coupling `b`, the fine coupling
    `β` and the kernel sharpness `a`: along the whole tilt `t ∈ [0, 1]`, twice the tilted expectation of
    the polymer remainder on the half box minus the tilted expectation on the full box is at most `ε`.
    This is the hypothesis `hbnd` of `swapDefect4D_le_of_stapled_tilted_shift`, named. -/
def StapledStepBound (s : G → ℝ) (a b β ε : ℝ) (L : ℕ) [NeZero L] : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    2 * tiltedExpect4D G s b
          (polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a) s β b) t
          (polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a) s β b) -
      tiltedExpect4D G s b
          (polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) s a) s β b) t
          (polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) s a) s β b) ≤ ε

/-- **GB2, THE CHAIN.**  Along the sides `2 ^ k * L₀` and the couplings `β k`, with one certified step
    between the consecutive pairs, the defect at the step `k` is at most the defect of the base plus
    the sum of the step errors. -/
theorem swapDefect4D_le_of_stapledChain {s : G → ℝ} (hs : Continuous s)
    (L₀ : ℕ) [NeZero L₀] (a β ε : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (hstep : ∀ k, StapledStepBound G s (a k) (β k) (β (k + 1)) (ε k) (2 ^ k * L₀)) :
    ∀ k, swapDefect4D G s (β k) (2 ^ k * L₀) ≤
      swapDefect4D G s (β 0) L₀ + ∑ j ∈ Finset.range k, ε j := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : swapDefect4D G s (β (k + 1)) (2 * (2 ^ k * L₀)) ≤
        swapDefect4D G s (β k) (2 ^ k * L₀) + ε k :=
      swapDefect4D_le_of_stapled_tilted_shift G (L_c := 2 ^ k * L₀) hs (a k)
        (hβ (k + 1)) (hβ k) (hstep k)
    have hpow : 2 ^ (k + 1) * L₀ = 2 * (2 ^ k * L₀) := by ring
    rw [hpow, Finset.sum_range_succ]
    linarith

/-- **GB3, (UNB) FROM A CHAIN.**  A base box with defect at most `1/80 - E`, step errors whose partial
    sums stay at most `E`, and couplings that go to infinity: cold boxes at couplings as large as
    asked. -/
theorem unboundedCold_of_stapledChain {s : G → ℝ} (hs : Continuous s)
    (L₀ : ℕ) [NeZero L₀] (a β ε : ℕ → ℝ) (E : ℝ) (hβ : ∀ k, 0 ≤ β k)
    (hβ_top : Tendsto β atTop atTop)
    (hbase : swapDefect4D G s (β 0) L₀ ≤ 1 / 80 - E)
    (hsum : ∀ k, ∑ j ∈ Finset.range k, ε j ≤ E)
    (hstep : ∀ k, StapledStepBound G s (a k) (β k) (β (k + 1)) (ε k) (2 ^ k * L₀)) :
    UnboundedCold (swapDefect4D G s) := by
  intro B
  obtain ⟨k, hk⟩ := (hβ_top.eventually_ge_atTop B).exists
  refine ⟨β k, hk, 2 ^ k * L₀, ?_, ?_⟩
  · exact Nat.mul_pos (pow_pos (by norm_num) k) (Nat.pos_of_ne_zero (NeZero.ne L₀))
  · have h := swapDefect4D_le_of_stapledChain G hs L₀ a β ε hβ hstep k
    have h2 := hsum k
    linarith

/-- **GB4, THE LADDER.**  The chain along the couplings `β₀ + k δ` with `δ > 0`: one step `δ` of the
    coupling for each doubling of the side. -/
theorem unboundedCold_of_stapledChain_arith {s : G → ℝ} (hs : Continuous s)
    (L₀ : ℕ) [NeZero L₀] (a ε : ℕ → ℝ) (β₀ δ E : ℝ) (hβ₀ : 0 ≤ β₀) (hδ : 0 < δ)
    (hbase : swapDefect4D G s β₀ L₀ ≤ 1 / 80 - E)
    (hsum : ∀ k, ∑ j ∈ Finset.range k, ε j ≤ E)
    (hstep : ∀ k : ℕ, StapledStepBound G s (a k) (β₀ + (k : ℝ) * δ)
      (β₀ + ((k + 1 : ℕ) : ℝ) * δ) (ε k) (2 ^ k * L₀)) :
    UnboundedCold (swapDefect4D G s) := by
  have hnat : Tendsto (fun m : ℕ ↦ (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun m : ℕ ↦ (m : ℝ) * δ) atTop atTop := hnat.atTop_mul_const hδ
  have hlin : Tendsto (fun m : ℕ ↦ β₀ + (m : ℝ) * δ) atTop atTop :=
    tendsto_atTop_add_const_left atTop β₀ hmul
  refine unboundedCold_of_stapledChain G hs L₀ a (fun m : ℕ ↦ β₀ + (m : ℝ) * δ) ε E
    (fun k ↦ add_nonneg hβ₀ (mul_nonneg (Nat.cast_nonneg k) hδ.le)) hlin ?_ hsum
    (fun k ↦ hstep k)
  simpa using hbase

/-- **GB5, THE CROWN'S BUNDLE FROM A CHAIN.**  For a compact connected simple Lie group with its
    carrier: a cold base and a chain of certified doublings whose couplings go to infinity give a term
    of `NonAbelian4DCrossoverAndBlockedBridge G L.carrier`.  (Law 51: the bundle is equivalent to (UNB);
    its continuum slot is the group-blind witness of `bridge_nonempty_iff_unboundedCold`.) -/
theorem bridge_nonempty_of_stapledChain (L : IsCompactConnectedSimpleLieGroup G)
    (L₀ : ℕ) [NeZero L₀] (a β ε : ℕ → ℝ) (E : ℝ) (hβ : ∀ k, 0 ≤ β k)
    (hβ_top : Tendsto β atTop atTop)
    (hbase : swapDefect4D G L.carrier.wilsonPlaq (β 0) L₀ ≤ 1 / 80 - E)
    (hsum : ∀ k, ∑ j ∈ Finset.range k, ε j ≤ E)
    (hstep : ∀ k, StapledStepBound G L.carrier.wilsonPlaq (a k) (β k) (β (k + 1)) (ε k)
      (2 ^ k * L₀)) :
    Nonempty (NonAbelian4DCrossoverAndBlockedBridge G L.carrier) :=
  (bridge_nonempty_iff_unboundedCold G L).mpr
    (unboundedCold_of_stapledChain G L.carrier.continuous_wilsonPlaq L₀ a β ε E hβ hβ_top
      hbase hsum hstep)

/-! ## Part II.  The exact form: the blocking of ANY weight keeps the defect

The kernel holds the invariance of the defect for Wilson's weight and one blocking
(`HotOrbitAndSoftBlock4D.swapDefect4D_soft_block_eq`).  A chain needs it for the weight that a
blocking produces, which is not Wilson's.  So: weights, pairs of weights, theories, classes. -/

/-- **GB6a.**  The blocked weight `V ↦ ∫ K U V * w U dU` of a continuous weight under a continuous
    kernel is continuous. -/
theorem continuous_blockWeight {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hK : Continuous (Function.uncurry K))
    {w : (Link4D Nf → G) → ℝ} (hw : Continuous w) :
    Continuous fun V : Link4D Nc → G ↦
      ∫ U : Link4D Nf → G, K U V * w U ∂(linkHaar4D G Nf) := by
  let F : (Link4D Nc → G) → (Link4D Nf → G) → ℝ := fun V U ↦ K U V * w U
  have hF_uncurry : Continuous (Function.uncurry F) := by
    have hswap : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦ (p.2, p.1) :=
      continuous_snd.prodMk continuous_fst
    exact (hK.comp hswap).mul (hw.comp continuous_snd)
  obtain ⟨M, hM⟩ := (isCompact_univ :
    IsCompact (Set.univ : Set ((Link4D Nc → G) × (Link4D Nf → G)))).exists_bound_of_continuousOn
    hF_uncurry.continuousOn
  exact continuous_of_dominated
    (fun V ↦ (hF_uncurry.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun V ↦ Filter.Eventually.of_forall fun U ↦ hM (V, U) (Set.mem_univ _))
    (integrable_const M)
    (Filter.Eventually.of_forall fun U ↦
      hF_uncurry.comp (continuous_id.prodMk continuous_const))

/-- **GB6b, THE BLOCKED WEIGHT KEEPS THE INTEGRAL.**  For a continuous kernel whose integral over the
    coarse field is one at every fine field, and ANY continuous weight `w` on the fine field. -/
theorem integral_blockWeight {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hK_cont : Continuous (Function.uncurry K))
    (hK_norm : ∀ U : Link4D Nf → G, ∫ V : Link4D Nc → G, K U V ∂(linkHaar4D G Nc) = 1)
    {w : (Link4D Nf → G) → ℝ} (hw : Continuous w) :
    (∫ V : Link4D Nc → G, (∫ U : Link4D Nf → G, K U V * w U ∂(linkHaar4D G Nf))
        ∂(linkHaar4D G Nc)) =
      ∫ U : Link4D Nf → G, w U ∂(linkHaar4D G Nf) := by
  have hjoint : Continuous (Function.uncurry fun (U : Link4D Nf → G) (V : Link4D Nc → G) ↦
      K U V * w U) :=
    hK_cont.mul (hw.comp continuous_fst)
  have hInt : Integrable (Function.uncurry fun (U : Link4D Nf → G) (V : Link4D Nc → G) ↦
      K U V * w U) ((linkHaar4D G Nf).prod (linkHaar4D G Nc)) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← MeasureTheory.integral_integral_swap hInt]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change (∫ V, K U V * w U ∂(linkHaar4D G Nc)) = w U
  rw [MeasureTheory.integral_mul_const, hK_norm U, one_mul]

/-- **GB7.**  One theory at the side `L`: a continuous weight on the half box `L × (2L)³` and a
    continuous weight on the full box `(2L)⁴`. -/
structure BoxPair (L : ℕ) where
  /-- The weight on the half box. -/
  half : (Link4D (boxHalf4D L) → G) → ℝ
  /-- The weight on the full box. -/
  full : (Link4D (boxFull4D L) → G) → ℝ
  half_cont : Continuous half
  full_cont : Continuous full

/-- The defect of a pair: `2 log ∫ half - log ∫ full`. -/
def pairDefect {L : ℕ} [NeZero L] (P : BoxPair G L) : ℝ :=
  2 * Real.log (∫ U, P.half U ∂(linkHaar4D G (boxHalf4D L))) -
    Real.log (∫ U, P.full U ∂(linkHaar4D G (boxFull4D L)))

/-- Wilson's weight at the coupling `β`, as a pair at the side `L`. -/
def wilsonPair {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) [NeZero L] : BoxPair G L where
  half := wilsonBoltzmann4D s β
  full := wilsonBoltzmann4D s β
  half_cont := continuous_wilsonBoltzmann4D G hs β
  full_cont := continuous_wilsonBoltzmann4D G hs β

/-- The defect of Wilson's pair is the swap defect of the library. -/
theorem pairDefect_wilsonPair {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] :
    pairDefect G (wilsonPair G hs β L) = swapDefect4D G s β L := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h1 : pairDefect G (wilsonPair G hs β L) =
      2 * Real.log (wilsonPartition4D G s β (boxHalf4D L)) -
        Real.log (wilsonPartition4D G s β (boxFull4D L)) := rfl
  rw [h1]
  unfold swapDefect4D
  simp only [hL, ↓reduceDIte, max_eq_left hβ]

/-- The blocked pair: each weight of a pair at the side `2 L`, integrated against the stapled kernel
    of sharpness `a`, is a weight at the side `L`. -/
def blockPair {s : G → ℝ} (hs : Continuous s) (a : ℝ) {L : ℕ} [NeZero L]
    (P : BoxPair G (2 * L)) : BoxPair G L where
  half := fun V ↦ ∫ U, stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a U V *
    P.half U ∂(linkHaar4D G (boxHalf4D (2 * L)))
  full := fun V ↦ ∫ U, stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) s a U V *
    P.full U ∂(linkHaar4D G (boxFull4D (2 * L)))
  half_cont := continuous_blockWeight G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
    (continuous_stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a) P.half_cont
  full_cont := continuous_blockWeight G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
    (continuous_stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a) P.full_cont

/-- **GB7, THE DEFECT IS EXACTLY INVARIANT UNDER THE STAPLED BLOCKING.**  For any pair of continuous
    weights at the side `2 L`.  No error term. -/
theorem pairDefect_blockPair {s : G → ℝ} (hs : Continuous s) (a : ℝ) {L : ℕ} [NeZero L]
    (P : BoxPair G (2 * L)) :
    pairDefect G (blockPair G hs a P) = pairDefect G P := by
  have hh := integral_blockWeight G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
    (continuous_stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a)
    (integral_stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a) P.half_cont
  have hf := integral_blockWeight G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
    (continuous_stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a)
    (integral_stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a) P.full_cont
  unfold pairDefect
  change 2 * Real.log (∫ V, (∫ U, stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
        s a U V * P.half U ∂(linkHaar4D G (boxHalf4D (2 * L)))) ∂(linkHaar4D G (boxHalf4D L))) -
      Real.log (∫ V, (∫ U, stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
        s a U V * P.full U ∂(linkHaar4D G (boxFull4D (2 * L)))) ∂(linkHaar4D G (boxFull4D L))) = _
  rw [hh, hf]

/-- **GB8.**  A theory: a pair at every side. -/
abbrev SideTheory : Type _ := ∀ (L : ℕ) [NeZero L], BoxPair G L

/-- The defect of a theory at the side `L`. -/
def theoryDefect (T : SideTheory G) (L : ℕ) [NeZero L] : ℝ := pairDefect G (T L)

/-- The defect of a theory depends on the side alone. -/
theorem theoryDefect_congr (T : SideTheory G) {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) :
    theoryDefect G T m = theoryDefect G T n := by
  subst h
  rfl

/-- One blocking of a theory: its pair at the side `L` is the blocked pair of the pair at `2 L`. -/
def blockTheory {s : G → ℝ} (hs : Continuous s) (a : ℝ) (T : SideTheory G) : SideTheory G :=
  fun L [NeZero L] ↦ blockPair G hs a (T (2 * L))

/-- The defect of the blocked theory at the side `L` is the defect of the theory at `2 L`. -/
theorem theoryDefect_blockTheory {s : G → ℝ} (hs : Continuous s) (a : ℝ) (T : SideTheory G)
    (L : ℕ) [NeZero L] :
    theoryDefect G (blockTheory G hs a T) L = theoryDefect G T (2 * L) :=
  pairDefect_blockPair G hs a (T (2 * L))

/-- The blockings of a list of sharpnesses, the head first. -/
def blockAlong {s : G → ℝ} (hs : Continuous s) : List ℝ → SideTheory G → SideTheory G
  | [], T => T
  | a :: as, T => blockAlong hs as (blockTheory G hs a T)

/-- **GB8, `n` BLOCKINGS.**  After the blockings of a list of `n` sharpnesses, the defect at the side
    `L` is the defect of the theory at the side `2 ^ n * L`. -/
theorem theoryDefect_blockAlong {s : G → ℝ} (hs : Continuous s) (as : List ℝ) (T : SideTheory G)
    (L : ℕ) [NeZero L] :
    theoryDefect G (blockAlong G hs as T) L = theoryDefect G T (2 ^ as.length * L) := by
  induction as generalizing T with
  | nil =>
    change theoryDefect G T L = _
    exact theoryDefect_congr G T (by simp)
  | cons a as ih =>
    have h1 : theoryDefect G (blockAlong G hs (a :: as) T) L =
        theoryDefect G (blockTheory G hs a T) (2 ^ as.length * L) := ih (blockTheory G hs a T)
    rw [h1, theoryDefect_blockTheory G hs a T (2 ^ as.length * L)]
    exact theoryDefect_congr G T (by rw [List.length_cons, pow_succ]; ring)

/-- Wilson's theory at the coupling `β`: Wilson's weight on every box. -/
def wilsonTheory {s : G → ℝ} (hs : Continuous s) (β : ℝ) : SideTheory G :=
  fun L [NeZero L] ↦ wilsonPair G hs β L

/-- The defect of Wilson's theory is the swap defect of the library. -/
theorem theoryDefect_wilsonTheory {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] :
    theoryDefect G (wilsonTheory G hs β) L = swapDefect4D G s β L :=
  pairDefect_wilsonPair G hs hβ L

/-- **GB9.**  A class of theories, every member cold at the side `L`. -/
def ColdAt (𝒜 : Set (SideTheory G)) (L : ℕ) [NeZero L] : Prop :=
  ∀ T ∈ 𝒜, theoryDefect G T L ≤ 1 / 80

/-- **GB9, ONE CERTIFIED STEP BETWEEN CLASSES.**  If the blocking of sharpness `a` carries the class
    `𝒜'` into the class `𝒜`, and `𝒜` is cold at the side `L`, then `𝒜'` is cold at the side `2 L`.
    The hypothesis is about the blocking map alone: no volume and no error term are in it. -/
theorem coldAt_of_blockMaps {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {𝒜' 𝒜 : Set (SideTheory G)} (hmap : ∀ T ∈ 𝒜', blockTheory G hs a T ∈ 𝒜)
    {L : ℕ} [NeZero L] (hcold : ColdAt G 𝒜 L) : ColdAt G 𝒜' (2 * L) := by
  intro T hT
  rw [← theoryDefect_blockTheory G hs a T L]
  exact hcold _ (hmap T hT)

/-- **GB9, THE CROSSOVER CHAIN.**  Classes `𝒜 0, …, 𝒜 J`, the blocking of sharpness `a m` carrying
    `𝒜 (m + 1)` into `𝒜 m` for `m < J`, and `𝒜 0` cold at the side `L`: then `𝒜 J` is cold at the
    side `2 ^ J * L`. -/
theorem coldAt_of_classChain {s : G → ℝ} (hs : Continuous s) (a : ℕ → ℝ)
    (𝒜 : ℕ → Set (SideTheory G)) {L : ℕ} [NeZero L] (hcold : ColdAt G (𝒜 0) L) :
    ∀ J : ℕ, (∀ m < J, ∀ T ∈ 𝒜 (m + 1), blockTheory G hs (a m) T ∈ 𝒜 m) →
      ColdAt G (𝒜 J) (2 ^ J * L) := by
  intro J
  induction J with
  | zero =>
    intro _ T hT
    exact (theoryDefect_congr G T (by simp)).trans_le (hcold T hT)
  | succ J ih =>
    intro hmap T hT
    have hJ := ih (fun m hm ↦ hmap m (Nat.lt_succ_of_lt hm))
    exact (theoryDefect_congr G T (by ring)).trans_le
      (coldAt_of_blockMaps G hs (a J) (hmap J (Nat.lt_succ_self J)) hJ T hT)

/-- **GB10, (UNB) FROM A COLD CLASS AND A UV ENTRANCE.**  A class cold at one side; and for every
    bound a coupling above it whose Wilson theory is carried into the class by finitely many
    blockings.  Then cold boxes exist at couplings as large as asked. -/
theorem unboundedCold_of_uvEntrance {s : G → ℝ} (hs : Continuous s) (𝒜 : Set (SideTheory G))
    {L : ℕ} [NeZero L] (hcold : ColdAt G 𝒜 L)
    (hUV : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
      ∃ as : List ℝ, blockAlong G hs as (wilsonTheory G hs β) ∈ 𝒜) :
    UnboundedCold (swapDefect4D G s) := by
  intro B
  obtain ⟨β, hB, hβ, as, hmem⟩ := hUV B
  refine ⟨β, hB, 2 ^ as.length * L, ?_, ?_⟩
  · exact Nat.mul_pos (pow_pos (by norm_num) _) (Nat.pos_of_ne_zero (NeZero.ne L))
  · have h1 := theoryDefect_wilsonTheory G hs hβ (2 ^ as.length * L)
    have h2 := theoryDefect_blockAlong G hs as (wilsonTheory G hs β) L
    have h3 := hcold _ hmem
    rw [← h1, ← h2]
    exact h3

/-- **GB10, THE PLAN'S SPLIT.**  A crossover chain of `J` classes ending in a class cold at one side,
    and a UV entrance into the first class `𝒜 J`: (UNB). -/
theorem unboundedCold_of_classChain_and_uvEntrance {s : G → ℝ} (hs : Continuous s) (a : ℕ → ℝ)
    (𝒜 : ℕ → Set (SideTheory G)) (J : ℕ) {L : ℕ} [NeZero L] (hcold : ColdAt G (𝒜 0) L)
    (hmap : ∀ m < J, ∀ T ∈ 𝒜 (m + 1), blockTheory G hs (a m) T ∈ 𝒜 m)
    (hUV : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
      ∃ as : List ℝ, blockAlong G hs as (wilsonTheory G hs β) ∈ 𝒜 J) :
    UnboundedCold (swapDefect4D G s) :=
  unboundedCold_of_uvEntrance G hs (𝒜 J) (coldAt_of_classChain G hs a 𝒜 hcold J hmap) hUV

/-- **GB11, THE CROWN'S BUNDLE FROM THE PLAN'S SPLIT.**  For a compact connected simple Lie group with
    its carrier.  (Law 51: the bundle is equivalent to (UNB); its continuum slot is the group-blind
    witness of `bridge_nonempty_iff_unboundedCold`.) -/
theorem bridge_nonempty_of_classChain_and_uvEntrance (L₀ : IsCompactConnectedSimpleLieGroup G)
    (a : ℕ → ℝ) (𝒜 : ℕ → Set (SideTheory G)) (J : ℕ) {L : ℕ} [NeZero L]
    (hcold : ColdAt G (𝒜 0) L)
    (hmap : ∀ m < J, ∀ T ∈ 𝒜 (m + 1),
      blockTheory G L₀.carrier.continuous_wilsonPlaq (a m) T ∈ 𝒜 m)
    (hUV : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
      ∃ as : List ℝ,
        blockAlong G L₀.carrier.continuous_wilsonPlaq as
          (wilsonTheory G L₀.carrier.continuous_wilsonPlaq β) ∈ 𝒜 J) :
    Nonempty (NonAbelian4DCrossoverAndBlockedBridge G L₀.carrier) :=
  (bridge_nonempty_iff_unboundedCold G L₀).mpr
    (unboundedCold_of_classChain_and_uvEntrance G L₀.carrier.continuous_wilsonPlaq a 𝒜 J
      hcold hmap hUV)

#print axioms swapDefect4D_le_of_stapledChain
#print axioms pairDefect_blockPair
#print axioms theoryDefect_blockAlong
#print axioms coldAt_of_classChain
#print axioms unboundedCold_of_uvEntrance
#print axioms unboundedCold_of_classChain_and_uvEntrance
#print axioms bridge_nonempty_of_classChain_and_uvEntrance
#print axioms unboundedCold_of_stapledChain
#print axioms unboundedCold_of_stapledChain_arith
#print axioms bridge_nonempty_of_stapledChain

end

end Aperanton.GradedBridgeReduction4D
