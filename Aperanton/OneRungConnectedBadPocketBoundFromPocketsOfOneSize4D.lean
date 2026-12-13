/-
  Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
  A connected pocket of at least k bad cells that meets the seed holds a connected pocket of
  EXACTLY k bad cells through the same seed cell; so the one-rung conditional weight of the
  connected bad pockets of at least k cells follows FROM a bound on the pockets of exactly k
  cells, and the bound of one such pocket FROM a reference field and one bound on the mean pair
  deficit of each link read by that pocket.
-/
import Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D

/-!
# The connected bad pockets from the pockets of one size

## What it binds

The one-rung conditional mean `stepSetCondExpect` of the density of one block step over a
decidable set `S` of fine links at a fixed coarse field and outside, the library's `K`-step
connected pockets (`IsStepWalk4D`, `IsStepConnected4D`, `stepConnectedPocketsOfSize`) with their
count, root 948's connected pocket event `existsConnectedBadPocketSection`, the bad cell event
`cellBadStepEvent` at the coarse field, root 949's pocket weight with a good remainder, root
950's Markov step, and root 956's reference filling with one bound for each link.

## What the module proves

* `LPS1` (`exists_exit_step_of_stepWalk`, `exists_stepConnected_subset_card_eq`). THE POCKET OF
  EXACTLY `k` CELLS INSIDE A LARGER ONE: a `K`-step walk that starts in a set and ends outside
  it has a step from a cell of the set to a cell outside; so a `K`-connected pocket `P` with a
  cell `z` and `1 ≤ k ≤ |P|` holds a `K`-connected pocket of exactly `k` cells that contains
  `z`.
* `LPS2` (`allBadEvent`, `measurableSet_allBadEvent`, `exists_allBad_of_connectedBadPocket`).
  The event that every cell of a pocket is bad is measurable; a configuration at which some
  `K`-connected pocket of at least `k ≥ 1` cells that meets the seed has every cell bad is in
  that event for a `K`-connected pocket of EXACTLY `k` cells that meets the seed.
* `LPS3` (`stepSetCondExpect_exists_connectedBadPocket_le_of_sizeEq`). THE SUM OVER THE POCKETS
  OF ONE SIZE: FROM a bound `q ^ k` on the one-rung conditional weight of the event that every
  cell of `P` is bad, for every `K`-connected pocket `P` of exactly `k` cells that meets the
  seed: the conditional weight that some `K`-connected pocket of at least `k ≥ 1` bad cells
  meets the seed is at most `|seed| ((2 K + 1)^8 q)^k`.
* `LPS4` (`allBad_stepSetCondExpect_le_of_perLinkMeanDistance`). THE WEIGHT OF ONE POCKET: for
  a nonempty pocket `P`, FROM a reference field `W` with `touchCost W ≤ t₀ |P|` and
  `∫ restDensity * pairDeficit (W e) (the patched field at e) ≤ η ∫ restDensity` at every link
  `e` read by `P`, with `η ≥ 0`, `γ > 0` and
  `2 ((1 + θ) t₀ + (1 + τ) (24576 β + 114688 a) η + γ) ≤ C₁`: the one-rung conditional weight
  that every cell of `P` is bad is at most `(2 q₀)^|P|`.
* `LPS5` (`PocketPerLinkMeanDistanceAtSizeHyp`, `pocketPerLinkMeanDistanceAtSizeHyp_of_allSizes`,
  `stepSetCondExpect_exists_connectedBadPocket_le_of_perLinkMeanDistance_atSize`). THE NAMED
  STATEMENT AT ONE SIZE asks the reference and the bound for each link only of the
  `K`-connected pockets of exactly `k` cells that meet the seed; root 956's statement for all
  sizes gives it at every `k`; and FROM it: the one-rung conditional weight that some
  `K`-connected pocket of at least `k ≥ 1` bad cells meets the seed is at most
  `|seed| ((2 K + 1)^8 (2 q₀))^k`.

## How it meets the other roots

Roots 948 to 951 and 956 sum over the CLOSED pockets of every size and ask their named
statement of every `K`-connected pocket that meets the seed, wherever it lies. A pocket may run
to a place where the given coarse field is rough, and there no reference field of small cost
exists. Here the sum is over the pockets of exactly `k` cells: a walk of `2 (k - 1)` steps of
length at most `K` from the seed cell covers such a pocket (root 878), so the named statement
at one size is about the fine field within `2 (k - 1) K` cells of the seed only, and it asks
the coarse field to be smooth only there. The geometric series of the sizes, its factor `2`
and the condition `(2 K + 1)^8 q ≤ 1 / 2` do not enter.

## Its strength

`LPS3` takes the bound `q ^ k` of every pocket of `k` cells as a hypothesis; `LPS4` takes the
reference, its cost and the bound for each link as hypotheses; `LPS5`'s last theorem takes
`PocketPerLinkMeanDistanceAtSizeHyp`: no statement of the module derives them. `LPS1`, `LPS2`
and the passage from all sizes to one size have no hypothesis beyond the ones they name.

## The domain of the theorems

`LPS1`: every 4D box of blocks, every `K`, `1 ≤ k ≤ |P|`. `LPS2`, `LPS3`: every compact group
with its Haar measure and a continuous plaquette function, every pair of 4D lattices, every
decidable set `S` of fine links, every family of measurable events indexed by the cells,
`q ≥ 0`, `k ≥ 1`. `LPS4`, `LPS5`: every compact connected simple Lie group with its matrix
carrier, every doubled 4D torus, `a, β ≥ 0`, `0 ≤ δ_f`, `256 δ_f ≤ δ_w`, `θ > 0`, `θ τ = 1`,
`M ≥ 1`, `4 d² < ε M²`, `η ≥ 0`, `γ > 0`, every `K`, every seed set, `k ≥ 1`.
-/

set_option autoImplicit false

namespace Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D

noncomputable section

/-! ## Section 1 (`LPS1`). The pocket of exactly `k` cells inside a larger one -/

/-- **`LPS1` (`exists_exit_step_of_stepWalk`).** A `K`-step walk that starts in a set `A` and
    ends outside it has a step from a cell of `A` to a cell outside `A`. -/
theorem exists_exit_step_of_stepWalk {Nc : Fin 4 → ℕ} {K : ℕ} (A : Finset (Site4D Nc)) :
    ∀ (γ : List (Site4D Nc)) (hne : γ ≠ []), IsStepWalk4D K γ → γ.head hne ∈ A →
      γ.getLast hne ∉ A →
      ∃ a b : Site4D Nc, a ∈ A ∧ b ∉ A ∧ b ∈ γ ∧ siteInfDist a b ≤ K
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, hhead, hlast => absurd hhead hlast
  | a :: b :: xs, _, ⟨hab, htail⟩, hhead, hlast => by
      by_cases hb : b ∈ A
      · have hlast' : (b :: xs).getLast (List.cons_ne_nil b xs) ∉ A := hlast
        obtain ⟨a', b', ha', hb', hmem, hd⟩ :=
          exists_exit_step_of_stepWalk A (b :: xs) (List.cons_ne_nil b xs) htail hb hlast'
        exact ⟨a', b', ha', hb', List.mem_cons.mpr (Or.inr hmem), hd⟩
      · exact ⟨a, b, hhead, hb,
          List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))), hab⟩

/-- **`LPS1` (`exists_stepConnected_subset_card_eq`).** THE POCKET OF EXACTLY `k` CELLS: a
    `K`-connected pocket `P` with a cell `z` and `1 ≤ k ≤ |P|` holds a `K`-connected pocket of
    exactly `k` cells that contains `z`. -/
theorem exists_stepConnected_subset_card_eq {Nc : Fin 4 → ℕ} {K : ℕ}
    {P : Finset (Site4D Nc)} (hP : IsStepConnected4D K P) {z : Site4D Nc} (hz : z ∈ P) :
    ∀ k : ℕ, 1 ≤ k → k ≤ P.card →
      ∃ P' : Finset (Site4D Nc), P' ⊆ P ∧ z ∈ P' ∧ IsStepConnected4D K P' ∧ P'.card = k := by
  classical
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
    intro _
    refine ⟨{z}, Finset.singleton_subset_iff.mpr hz, Finset.mem_singleton_self z, ?_,
      Finset.card_singleton z⟩
    intro x hx y hy
    rw [Finset.mem_singleton] at hx hy
    refine ⟨[z], List.cons_ne_nil z [], trivial, fun u hu ↦ ?_, ?_, ?_⟩
    · rw [List.mem_singleton.mp hu]
      exact Finset.mem_singleton_self z
    · rw [hx]
      rfl
    · rw [hy]
      rfl
  | succ j _ ih =>
    intro hjP
    obtain ⟨P', hsub, hzP', hconn, hcard⟩ := ih (by omega)
    -- a cell of `P` outside `P'`
    have hex : ∃ u ∈ P, u ∉ P' := by
      by_contra hcon
      have hsubP : P ⊆ P' := fun u hu ↦ by
        by_contra hu'
        exact hcon ⟨u, hu, hu'⟩
      have hle := Finset.card_le_card hsubP
      omega
    obtain ⟨u, huP, huP'⟩ := hex
    -- a walk inside `P` from `z` to that cell, and its first step out of `P'`
    obtain ⟨γ, hne, hw, hin, hhead, hlast⟩ := hP z hz u huP
    obtain ⟨a, b, ha, hb, hbγ, hab⟩ := exists_exit_step_of_stepWalk P' γ hne hw
      (by rw [hhead]; exact hzP') (by rw [hlast]; exact huP')
    refine ⟨insert b P', Finset.insert_subset (hin b hbγ) hsub,
      Finset.mem_insert_of_mem hzP', isStepConnected4D_insert hconn ha hab, ?_⟩
    rw [Finset.card_insert_of_notMem hb, hcard]

/-! ## Section 2 (`LPS2`). The event that every cell of a pocket is bad -/

/-- The event that every cell of the pocket `P` is bad. -/
def allBadEvent {Ω : Type*} {Nc : Fin 4 → ℕ} (bad : Site4D Nc → Set Ω)
    (P : Finset (Site4D Nc)) : Set Ω :=
  {ω | ∀ z ∈ P, ω ∈ bad z}

/-- **`LPS2` (`measurableSet_allBadEvent`).** The event that every cell of a pocket is bad is
    measurable. -/
theorem measurableSet_allBadEvent {Ω : Type*} [MeasurableSpace Ω] {Nc : Fin 4 → ℕ}
    (bad : Site4D Nc → Set Ω) (hbad_m : ∀ z, MeasurableSet (bad z)) (P : Finset (Site4D Nc)) :
    MeasurableSet (allBadEvent bad P) := by
  have heq : allBadEvent bad P = ⋂ z ∈ P, bad z := by
    ext ω
    simp only [allBadEvent, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  exact Finset.measurableSet_biInter P fun z _ ↦ hbad_m z

/-- **`LPS2` (`exists_allBad_of_connectedBadPocket`).** A configuration at which some
    `K`-connected pocket of at least `k ≥ 1` cells that meets the seed has every cell bad is in
    the event of a `K`-connected pocket of EXACTLY `k` cells that meets the seed. -/
theorem exists_allBad_of_connectedBadPocket {Ω : Type*} {Nc : Fin 4 → ℕ}
    (bad : Site4D Nc → Set Ω) (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {k : ℕ} (hk : 1 ≤ k)
    {ω : Ω} (hω : ω ∈ existsConnectedBadPocketSection bad K Ω_seed k) :
    ∃ P : Finset (Site4D Nc), IsStepConnected4D K P ∧ P.card = k ∧
      (P ∩ Ω_seed).Nonempty ∧ ω ∈ allBadEvent bad P := by
  classical
  obtain ⟨P₀, hconn, hcard, hmeet, hall⟩ := hω
  obtain ⟨z, hz⟩ := hmeet
  obtain ⟨hzP, hzΩ⟩ := Finset.mem_inter.mp hz
  obtain ⟨P, hsub, hzP', hPc, hPcard⟩ :=
    exists_stepConnected_subset_card_eq hconn hzP k hk hcard
  exact ⟨P, hPc, hPcard, ⟨z, Finset.mem_inter.mpr ⟨hzP', hzΩ⟩⟩,
    fun w hw ↦ hall w (hsub hw)⟩

/-! ## Section 3 (`LPS3`). The sum over the pockets of one size -/

/-- **`LPS3` (`stepSetCondExpect_exists_connectedBadPocket_le_of_sizeEq`).** THE SUM OVER THE
    POCKETS OF ONE SIZE: from a bound `q ^ k` on the one-rung conditional weight of the event
    that every cell of `P` is bad, for every `K`-connected pocket `P` of exactly `k` cells that
    meets the seed, the conditional weight that some `K`-connected pocket of at least `k ≥ 1`
    bad cells meets the seed is at most `|seed| ((2 K + 1)^8 q)^k`. -/
theorem stepSetCondExpect_exists_connectedBadPocket_le_of_sizeEq (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (bad : Site4D Nc → Set (Link4D Nf → G)) (hbad_m : ∀ z, MeasurableSet (bad z))
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {q : ℝ} (hq0 : 0 ≤ q) {k : ℕ} (hk : 1 ≤ k)
    (hpocket : ∀ P : Finset (Site4D Nc), IsStepConnected4D K P → P.card = k →
      (P ∩ Ω_seed).Nonempty →
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        ((allBadEvent bad P).indicator fun _ ↦ (1 : ℝ)) Vc U ≤ q ^ k) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        ((existsConnectedBadPocketSection bad K Ω_seed k).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (Ω_seed.card : ℝ) * ((((2 * K + 1) ^ 8 : ℕ) : ℝ) * q) ^ k := by
  classical
  -- every configuration of the event is in the event of a pocket of exactly `k` cells
  have hcover : ∀ U' ∈ existsConnectedBadPocketSection bad K Ω_seed k,
      ∃ P ∈ stepConnectedPocketsOfSize Ω_seed K k, U' ∈ allBadEvent bad P := by
    intro U' hU'
    obtain ⟨P, hPc, hPcard, hPm, hall⟩ :=
      exists_allBad_of_connectedBadPocket bad K Ω_seed hk hU'
    exact ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P, hPcard, hPc, hPm⟩, hall⟩
  have hunion := stepSetCondExpect_indicator_le_sum G hs a β S
    (stepConnectedPocketsOfSize Ω_seed K k) (fun P ↦ allBadEvent bad P)
    (fun P ↦ measurableSet_allBadEvent bad hbad_m P)
    (measurableSet_existsConnectedBadPocketSection bad hbad_m K Ω_seed k) hcover Vc U
  have hterm : ∀ P ∈ stepConnectedPocketsOfSize Ω_seed K k,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        ((allBadEvent bad P).indicator fun _ ↦ (1 : ℝ)) Vc U ≤ q ^ k := by
    intro P hP
    obtain ⟨_, hcard, hPc, hPm⟩ := Finset.mem_filter.mp hP
    exact hpocket P hPc hcard hPm
  have hcard_le : ((stepConnectedPocketsOfSize Ω_seed K k).card : ℝ) ≤
      (Ω_seed.card : ℝ) * (((2 * K + 1) ^ 8 : ℕ) : ℝ) ^ k := by
    have hnat := (card_stepConnectedPocketsOfSize_le Ω_seed K hk).2
    exact_mod_cast hnat
  calc stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        ((existsConnectedBadPocketSection bad K Ω_seed k).indicator fun _ ↦ (1 : ℝ)) Vc U
      ≤ ∑ P ∈ stepConnectedPocketsOfSize Ω_seed K k,
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
            ((allBadEvent bad P).indicator fun _ ↦ (1 : ℝ)) Vc U := hunion
    _ ≤ ∑ _P ∈ stepConnectedPocketsOfSize Ω_seed K k, q ^ k := Finset.sum_le_sum hterm
    _ = ((stepConnectedPocketsOfSize Ω_seed K k).card : ℝ) * q ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Ω_seed.card : ℝ) * (((2 * K + 1) ^ 8 : ℕ) : ℝ) ^ k * q ^ k :=
        mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hq0 k)
    _ = (Ω_seed.card : ℝ) * ((((2 * K + 1) ^ 8 : ℕ) : ℝ) * q) ^ k := by
        rw [mul_assoc, ← mul_pow]

/-! ## Section 4 (`LPS4`). The weight of one pocket from one bound for each link -/

/-- **`LPS4` (`allBad_stepSetCondExpect_le_of_perLinkMeanDistance`).** THE WEIGHT OF ONE POCKET:
    for a nonempty pocket `P`, from a reference field `W` with `touchCost W ≤ t₀ |P|` and
    `∫ restDensity * pairDeficit (W e) (the patched field at e) ≤ η ∫ restDensity` at every
    link `e` read by `P`, with `2 ((1 + θ) t₀ + (1 + τ) (24576 β + 114688 a) η + γ) ≤ C₁`, the
    one-rung conditional weight that every cell of `P` is bad is at most `(2 q₀)^|P|`. -/
theorem allBad_stepSetCondExpect_le_of_perLinkMeanDistance {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (P : Finset (Site4D Nc)) (hPne : P.Nonempty)
    {t₀ η γ C₁ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ)
    (hC : 2 * ((1 + θ) * t₀ + (1 + τ) * ((24576 * β + 114688 * a) * η) + γ) ≤ C₁)
    (W : Link4D Nf → G)
    (htc : touchCost L.carrier.rep hNf a β P Vc W ≤ t₀ * (P.card : ℝ))
    (hlink : ∀ e : Link4D Nf, readByRegion hNf P e →
      ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y *
          pairDeficit L.carrier.rep (W e)
            (touchPatch hNf P S U (holeRestriction hNf P S W, y) e)
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G) ≤
      η * ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G)) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S
        ((allBadEvent
          (fun z ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
          P).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (2 *
        ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
          Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
            min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
          ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128)) ^ P.card := by
  have hd : 1 ≤ L.repDim := le_trans (by norm_num) L.hrepDim
  have hε : 0 ≤ ε := by
    by_contra hneg
    have hε0 : ε ≤ 0 := (not_le.mp hneg).le
    have h1 : ε * (M : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε0 (sq_nonneg _)
    have h2 : (0 : ℝ) ≤ 4 * (L.repDim : ℝ) ^ 2 := by positivity
    linarith
  have hτ : 0 < τ := tau_pos_of_mul_eq_one hθ hθτ
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℝ, q₀ =
      (Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
        Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
          min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128 := ⟨_, rfl⟩
  rw [← hq₀]
  have hq0 : 0 ≤ q₀ := by
    rw [hq₀]
    positivity
  -- the bound of the least gluing cost and its mean (root 956)
  obtain ⟨w₀, Bw₀, hw₀_m, hw₀_nn, hw₀_b, hfill, hint⟩ :=
    meanLeastGluingCost_of_perLinkMeanDistance G L.carrier.rep hNf ha hβ hθ hθτ P S Vc U W hη
      hlink
  have htc0 : 0 ≤ touchCost L.carrier.rep hNf a β P Vc W :=
    touchCost_nonneg G L.carrier.rep hNf ha hβ P Vc W
  have hn : 1 ≤ P.card := Finset.card_pos.mpr hPne
  have hn1 : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hn
  have hT : ((plaqTouchesRegion hNf P).card : ℝ) ≤ 384 * (P.card : ℝ) := by
    exact_mod_cast card_plaqTouchesRegion_le hNf P
  have hA : ((regActiveCoarseLinks Nc P).card : ℝ) ≤ 8 * (P.card : ℝ) := by
    exact_mod_cast card_regActiveCoarseLinks_le Nc P
  have hκ0 : (0 : ℝ) ≤ 64 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
      14336 * a * ((regActiveCoarseLinks Nc P).card : ℝ) := by positivity
  have hκ : (64 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
      14336 * a * ((regActiveCoarseLinks Nc P).card : ℝ)) * η ≤
      ((24576 * β + 114688 * a) * η) * (P.card : ℝ) := by
    have h1 : 64 * β * ((plaqTouchesRegion hNf P).card : ℝ) ≤
        64 * β * (384 * (P.card : ℝ)) := mul_le_mul_of_nonneg_left hT (by positivity)
    have h2 : 14336 * a * ((regActiveCoarseLinks Nc P).card : ℝ) ≤
        14336 * a * (8 * (P.card : ℝ)) := mul_le_mul_of_nonneg_left hA (by positivity)
    have h3 := mul_le_mul_of_nonneg_right (add_le_add h1 h2) hη
    linarith
  have hI0 : 0 ≤ ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y
      ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G) :=
    integral_nonneg fun y ↦ (restDensity_pos G L.carrier.rep hNf a β P S Vc U y).le
  -- the mean bound with its margin
  obtain ⟨cbar, hcbar⟩ : ∃ cbar : ℝ, cbar = (1 + θ) * touchCost L.carrier.rep hNf a β P Vc W +
      (1 + τ) * ((64 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
        14336 * a * ((regActiveCoarseLinks Nc P).card : ℝ)) * η) + γ := ⟨_, rfl⟩
  have h0 : 0 ≤ (1 + θ) * touchCost L.carrier.rep hNf a β P Vc W :=
    mul_nonneg (by linarith) htc0
  have h00 : 0 ≤ (1 + τ) * ((64 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
      14336 * a * ((regActiveCoarseLinks Nc P).card : ℝ)) * η) :=
    mul_nonneg (by linarith) (mul_nonneg hκ0 hη)
  have hcbar_pos : 0 < cbar := by
    rw [hcbar]
    linarith
  have hmean : ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y * w₀ y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G) ≤
      cbar * ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G) := by
    refine hint.trans ?_
    rw [hcbar]
    exact mul_le_mul_of_nonneg_right (by linarith) hI0
  have h2cbar : 2 * cbar ≤ C₁ * (P.card : ℝ) := by
    have h4 := mul_le_mul_of_nonneg_left htc (by linarith : (0 : ℝ) ≤ 1 + θ)
    have h5 : γ ≤ γ * (P.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hn1 hγ.le
      linarith
    have h6 := mul_le_mul_of_nonneg_right hC (by linarith : (0 : ℝ) ≤ (P.card : ℝ))
    have h7 := mul_le_mul_of_nonneg_left hκ (by linarith : (0 : ℝ) ≤ 1 + τ)
    rw [hcbar]
    linarith
  -- the good set of the rest by Markov's inequality (root 950)
  obtain ⟨hshare, hcost⟩ := goodRemainder_of_meanBound G L.carrier.rep hNf a β P S Vc U
    hw₀_m hw₀_nn hw₀_b hcbar_pos hmean
  have hw₀_abs : ∀ y, |w₀ y| ≤ Bw₀ := fun y ↦ by
    rw [abs_of_nonneg (hw₀_nn y)]
    exact hw₀_b y
  have hA_m := measurableSet_allBadEvent
    (fun z ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
    (fun z ↦ measurableSet_badCellSection L hNf δ_f δ_w Vc z) P
  -- the weight of the pocket with that good remainder (root 949)
  have hpocket := touchSplit_goodRemainder_stepSetCondExpect_le G L.carrier.rep hd hNf
    ha hβ P P (Finset.Subset.refl P) hδf hgap hM hMε hθ hθτ S hA_m Vc U
    (fun U' hU' z hz ↦ hU' z hz) (measurableSet_le hw₀_m measurable_const)
    (by norm_num : (0 : ℝ) < 1 / 2) hshare hw₀_m hw₀_abs (fun y _ ↦ hfill y) hcost
  refine hpocket.trans ?_
  have hconst := pocketConstant_le_pow hd ha hβ hε hθ.le hτ.le hM
    (card_regActiveCoarseLinks_le Nc P) (card_plaqTouchesRegion_le hNf P)
    (card_touchHole_le hNf P S) h2cbar
    (mgain := min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) (ε := ε)
  rw [← hq₀] at hconst
  have h2pow : (2 : ℝ) ≤ 2 ^ P.card := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    rwa [pow_one] at h
  calc (1 / 2 : ℝ)⁻¹ *
        ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^
            (regActiveCoarseLinks Nc P).card *
          Real.exp ((1 + τ) * ((16 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
                112 * a * ((regActiveCoarseLinks Nc P).card : ℝ)) * ε) +
              (1 + θ) * (2 * cbar) -
              (P.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
          ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^
            Fintype.card {e : Subtype S // touchHole hNf P S e})
      ≤ (1 / 2 : ℝ)⁻¹ * q₀ ^ P.card :=
        mul_le_mul_of_nonneg_left hconst (by norm_num)
    _ = 2 * q₀ ^ P.card := by norm_num
    _ ≤ 2 ^ P.card * q₀ ^ P.card :=
        mul_le_mul_of_nonneg_right h2pow (pow_nonneg hq0 _)
    _ = (2 * q₀) ^ P.card := (mul_pow _ _ _).symm

/-! ## Section 5 (`LPS5`). The named statement at one size, and part (c) from it -/

/-- THE NAMED STATEMENT AT ONE SIZE: for every `K`-connected pocket `P` of exactly `k` cells
    that meets the seed there is a reference field `W` whose own cost of `P` is at most
    `t₀ |P|` and such that, at every fine link `e` read by `P`, the integral of the weight of
    the rest times the pair deficit at `e` between `W` and the field made of `W` on the hole,
    the values of the rest of `S`, and `U` outside `S`, is at most `η` times the integral of
    the weight of the rest. -/
def PocketPerLinkMeanDistanceAtSizeHyp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) (k : ℕ) (t₀ η : ℝ) : Prop :=
  ∀ P : Finset (Site4D Nc), IsStepConnected4D K P → P.card = k → (P ∩ Ω_seed).Nonempty →
    ∃ W : Link4D Nf → G,
      touchCost L.carrier.rep hNf a β P Vc W ≤ t₀ * (P.card : ℝ) ∧
      ∀ e : Link4D Nf, readByRegion hNf P e →
        ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y *
            pairDeficit L.carrier.rep (W e)
              (touchPatch hNf P S U (holeRestriction hNf P S W, y) e)
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G) ≤
        η * ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G)

/-- **`LPS5` (`pocketPerLinkMeanDistanceAtSizeHyp_of_allSizes`).** Root 956's named statement
    for the pockets of every size gives the statement at each size. -/
theorem pocketPerLinkMeanDistanceAtSizeHyp_of_allSizes {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) (k : ℕ) {t₀ η : ℝ}
    (h : PocketPerLinkMeanDistanceHyp L hNf a β S Vc U K Ω_seed t₀ η) :
    PocketPerLinkMeanDistanceAtSizeHyp L hNf a β S Vc U K Ω_seed k t₀ η :=
  fun P hPc _ hPm ↦ h P hPc hPm

/-- **`LPS5` (`stepSetCondExpect_exists_connectedBadPocket_le_of_perLinkMeanDistance_atSize`).**
    PART (c) OF THE RUNG THEOREM FROM THE POCKETS OF ONE SIZE: from
    `PocketPerLinkMeanDistanceAtSizeHyp` at the size `k ≥ 1` with the constants `t₀`, `η` and a
    margin `γ > 0` with `2 ((1 + θ) t₀ + (1 + τ) (24576 β + 114688 a) η + γ) ≤ C₁`, the
    one-rung conditional weight that some `K`-connected pocket of at least `k` bad cells meets
    the seed is at most `|seed| ((2 K + 1)^8 (2 q₀))^k`. -/
theorem stepSetCondExpect_exists_connectedBadPocket_le_of_perLinkMeanDistance_atSize
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {t₀ η γ C₁ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ)
    (hC : 2 * ((1 + θ) * t₀ + (1 + τ) * ((24576 * β + 114688 * a) * η) + γ) ≤ C₁)
    {k : ℕ} (hk : 1 ≤ k)
    (hPL : PocketPerLinkMeanDistanceAtSizeHyp L hNf a β S Vc U K Ω_seed k t₀ η) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S
        ((existsConnectedBadPocketSection
          (fun z ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
          K Ω_seed k).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (Ω_seed.card : ℝ) * ((((2 * K + 1) ^ 8 : ℕ) : ℝ) * (2 *
        ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
          Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
            min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
          ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128))) ^ k := by
  have hq0 : (0 : ℝ) ≤ 2 *
      ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
        Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
          min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128) := by positivity
  refine stepSetCondExpect_exists_connectedBadPocket_le_of_sizeEq G
    (continuous_charPlaq G L.carrier.rep) a β S Vc U
    (fun z ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
    (fun z ↦ measurableSet_badCellSection L hNf δ_f δ_w Vc z) K Ω_seed hq0 hk
    (fun P hPc hPcard hPm ↦ ?_)
  obtain ⟨W, htc, hlink⟩ := hPL P hPc hPcard hPm
  have hPne : P.Nonempty := hPm.mono Finset.inter_subset_left
  have h := allBad_stepSetCondExpect_le_of_perLinkMeanDistance L hNf ha hβ hδf hgap hM hMε
    hθ hθτ S Vc U P hPne hη hγ hC W htc hlink
  rw [hPcard] at h
  exact h

end

end Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
