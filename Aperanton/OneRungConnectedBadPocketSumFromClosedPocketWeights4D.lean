/-
  Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
  The one-rung conditional weight that some connected pocket of bad cells of size at least k
  meets a seed set is at most 2 |seed| ((2 K + 1)^8 q)^k, FROM a bound q^|P| on the weight of
  every CLOSED pocket P (every cell of P bad, no bad cell within K of P outside P); and the
  pocket weight at the touch split with a factor of the rest that is 1 on the event.
-/
import Aperanton.TouchSplitPocketWeightByRemovalInequality4D
import Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
import Aperanton.JointBadCellsConditionalWeightAtFlatRing4D

/-!
# The sum over the pockets for the one-rung conditional weight

## What it binds

The one-rung conditional mean `stepSetCondExpect` of the density `stapledBlockKer *
wilsonBoltzmann4D` over a decidable set `S` of fine links at a fixed coarse field and outside
(roots 894, 898), root 926's union bound for it, root 878's `K`-step connected pockets
(`IsStepWalk4D`, `IsStepConnected4D`, `stepConnectedPocketsOfSize`) and their count, and root
944's pocket weight at the touch split.

## What the module proves

* `CPS1` (`isStepConnected4D_insert`, `exists_closed_stepConnected_superset`). THE CLOSURE OF A
  POCKET: a `K`-connected pocket stays `K`-connected when a cell within `K` of one of its cells
  is added; every `K`-connected pocket `P₀` inside a finite set `Bad` lies in a `K`-connected
  `P ⊆ Bad` that is closed: every cell of `Bad` within `K` of a cell of `P` is in `P`.
* `CPS2` (`closedBadPocketEvent`, `existsConnectedBadPocketSection`,
  `measurableSet_closedBadPocketEvent`, `measurableSet_existsConnectedBadPocketSection`,
  `exists_closedBadPocket_of_connectedBadPocket`). For a family `bad z` of measurable events of
  fine configurations: the event that every cell of `P` is bad and no cell within `K` of `P`
  outside `P` is bad, and the event that some `K`-connected pocket of at least `k` cells that
  meets a seed set has every cell bad, are measurable; a configuration of the second event is
  in the first for a `K`-connected pocket `P` of at least `k` cells that meets the seed.
* `CPS3` (`stepSetCondExpect_exists_connectedBadPocket_le`). THE SUM OVER THE POCKETS: FROM a
  bound `q ^ |P|` on the one-rung conditional weight of the closed pocket event of every
  `K`-connected pocket `P` that meets the seed, with `(2 K + 1)^8 q ≤ 1 / 2`: the conditional
  weight that some `K`-connected bad pocket of at least `k ≥ 1` cells meets the seed is at most
  `2 |seed| ((2 K + 1)^8 q)^k`, at every coarse field and every configuration outside `S`.
* `CPS4` (`touchSplit_pocket_stepSetCondExpect_le_of_restFactor`). THE POCKET WEIGHT WITH A
  FACTOR OF THE REST: root 944's bound of the conditional weight of an event `A` on which every
  cell of `B` is bad, with a measurable `g` in `[0, 1]` that does not read the links that touch
  the region and equals `1` on `A`, FROM `∫ restWeight * gluingCost ≤ c̄ ∫ restWeight` at that
  `g` (root 944 states it for `g = 1`).

## How it meets the other roots

`CPS3` is the step (c-v) of the proof line's 16.42: root 878 sums the weights of the connected
bad pockets for the ladder's own weight from a bound on EVERY set of bad cells; here the sum
runs over the CLOSED pockets of the one-rung conditional weight at a fixed coarse field, `CPS1`
supplies the closed pocket of a configuration, and the bound of one pocket may come from any
theorem. `CPS4` is one such form: root 944 with a factor `g` of the rest. Its clause `g = 1` on
the event asks the factor to be `1` at EVERY configuration of the event; a closed pocket event
does not change under a gauge change at a site next to the pocket, so a factor that is `1` on it
cannot single out one gauge of the collar. The form with a good event of the rest that carries
a fixed share of the rest's weight (and is not asked to contain the event) is the next root.

## Its strength

`CPS3` takes the bound `q ^ |P|` of every closed pocket event as a hypothesis; `CPS4` takes the
mean gluing cost as a hypothesis (the statement (EQ) of the proof line, at the factor `g`).
`CPS1` and `CPS2` have no hypothesis beyond their domains.

## The domain of the theorems

`CPS1`: every 4D box of blocks, every `K`. `CPS2`, `CPS3`: every compact group with its Haar
measure and continuous plaquette function, every pair of 4D lattices, every decidable set `S`
of fine links, every family of measurable events indexed by the cells, `q ≥ 0`, `k ≥ 1`.
`CPS4`: the domain of root 944's theorem.
-/

set_option autoImplicit false

namespace Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D

noncomputable section

/-! ## Section 1 (`CPS1`). The closure of a connected pocket inside a set -/

private lemma isStepWalk4D_append_one_cps {Nc : Fin 4 → ℕ} {K : ℕ} :
    ∀ (γ : List (Site4D Nc)) (hne : γ ≠ []) {w : Site4D Nc},
      IsStepWalk4D K γ → siteInfDist (γ.getLast hne) w ≤ K →
      IsStepWalk4D K (γ ++ [w])
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, _, hstep => ⟨hstep, trivial⟩
  | _ :: b :: xs, _, _, ⟨hab, htail⟩, hstep =>
      ⟨hab, isStepWalk4D_append_one_cps (b :: xs) (List.cons_ne_nil b xs) htail hstep⟩

private lemma head_append_left_cps {α : Type*} :
    ∀ (q : List α) (hq : q ≠ []) (r : List α) (h : q ++ r ≠ []),
      (q ++ r).head h = q.head hq
  | [], hq, _, _ => absurd rfl hq
  | _ :: _, _, _, _ => rfl

private lemma getLast_append_right_cps {α : Type*} {r : List α} (hr : r ≠ []) :
    ∀ (q : List α) (hqr : q ++ r ≠ []), (q ++ r).getLast hqr = r.getLast hr
  | [], _ => rfl
  | c :: cs, _ => by
      have hcs_r : cs ++ r ≠ [] := List.append_ne_nil_of_right_ne_nil cs hr
      simp only [List.cons_append, List.getLast_cons hcs_r]
      exact getLast_append_right_cps hr cs hcs_r

private lemma geom_Icc_le_two_mul_cps {q : ℝ} (hq0 : 0 ≤ q) (hq_half : q ≤ 1 / 2)
    (k_min N_max : ℕ) :
    (∑ k ∈ Finset.Icc k_min N_max, q ^ k) ≤ 2 * q ^ k_min := by
  have hrange : ∀ m : ℕ,
      (∑ j ∈ Finset.range m, q ^ (k_min + j)) + 2 * q ^ (k_min + m) ≤ 2 * q ^ k_min := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        have hstep : q ^ (k_min + m + 1) ≤ q ^ (k_min + m) * (1 / 2) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left hq_half (pow_nonneg hq0 _)
        have hadd : k_min + (m + 1) = k_min + m + 1 := by omega
        rw [hadd]
        linarith
  have hsub : Finset.Icc k_min N_max ⊆
      (Finset.range (N_max + 1)).image (fun j ↦ k_min + j) := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_image.mpr ⟨k - k_min, Finset.mem_range.mpr (by omega), by omega⟩
  have hle1 : (∑ k ∈ Finset.Icc k_min N_max, q ^ k) ≤
      ∑ k ∈ (Finset.range (N_max + 1)).image (fun j ↦ k_min + j), q ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hq0 _
  rw [Finset.sum_image (fun a _ b _ h ↦ Nat.add_left_cancel h)] at hle1
  have h2 := hrange (N_max + 1)
  have htail_nn : 0 ≤ 2 * q ^ (k_min + (N_max + 1)) := by positivity
  linarith

/-- **`CPS1` (`isStepConnected4D_insert`).** A `K`-connected pocket stays `K`-connected when a
    cell within `K` of one of its cells is added. -/
theorem isStepConnected4D_insert {Nc : Fin 4 → ℕ} {K : ℕ} {P : Finset (Site4D Nc)}
    (hP : IsStepConnected4D K P) {p z : Site4D Nc} (hp : p ∈ P)
    (hz : siteInfDist p z ≤ K) : IsStepConnected4D K (insert z P) := by
  classical
  have hsub : ∀ u ∈ P, u ∈ insert z P := fun u hu ↦ Finset.mem_insert_of_mem hu
  have hzin : z ∈ insert z P := Finset.mem_insert_self z P
  -- a walk inside the enlarged pocket from a cell of `P` to `z`
  have hto : ∀ x ∈ P, ∃ (γ : List (Site4D Nc)) (hne : γ ≠ []),
      IsStepWalk4D K γ ∧ (∀ u ∈ γ, u ∈ insert z P) ∧ γ.head hne = x ∧
        γ.getLast hne = z := by
    intro x hx
    obtain ⟨γ, hne, hw, hin, hhead, hlast⟩ := hP x hx p hp
    have hne' : γ ++ [z] ≠ [] := List.append_ne_nil_of_left_ne_nil hne _
    refine ⟨γ ++ [z], hne', ?_, ?_, ?_, ?_⟩
    · exact isStepWalk4D_append_one_cps γ hne hw (by rw [hlast]; exact hz)
    · intro u hu
      rcases List.mem_append.mp hu with hu' | hu'
      · exact hsub u (hin u hu')
      · rw [List.mem_singleton.mp hu']
        exact hzin
    · rw [head_append_left_cps γ hne [z] hne']
      exact hhead
    · rw [getLast_append_right_cps (List.cons_ne_nil z []) γ hne']
      rfl
  -- a walk inside the enlarged pocket from `z` to a cell of `P`
  have hfrom : ∀ y ∈ P, ∃ (γ : List (Site4D Nc)) (hne : γ ≠ []),
      IsStepWalk4D K γ ∧ (∀ u ∈ γ, u ∈ insert z P) ∧ γ.head hne = z ∧
        γ.getLast hne = y := by
    intro y hy
    obtain ⟨γ, hne, hw, hin, hhead, hlast⟩ := hP p hp y hy
    refine ⟨z :: γ, List.cons_ne_nil z γ, ?_, ?_, rfl, ?_⟩
    · cases γ with
      | nil => exact absurd rfl hne
      | cons b xs =>
        have hb : b = p := hhead
        change siteInfDist z b ≤ K ∧ IsStepWalk4D K (b :: xs)
        refine ⟨?_, hw⟩
        rw [hb, siteInfDist_symm z p]
        exact hz
    · intro u hu
      rcases List.mem_cons.mp hu with hu' | hu'
      · rw [hu']
        exact hzin
      · exact hsub u (hin u hu')
    · rw [List.getLast_cons hne]
      exact hlast
  intro x hx y hy
  rcases Finset.mem_insert.mp hx with hxz | hxP
  · rcases Finset.mem_insert.mp hy with hyz | hyP
    · refine ⟨[z], List.cons_ne_nil z [], trivial, fun u hu ↦ ?_, ?_, ?_⟩
      · rw [List.mem_singleton.mp hu]
        exact hzin
      · rw [hxz]
        rfl
      · rw [hyz]
        rfl
    · obtain ⟨γ, hne, hw, hin, hhead, hlast⟩ := hfrom y hyP
      exact ⟨γ, hne, hw, hin, by rw [hxz]; exact hhead, hlast⟩
  · rcases Finset.mem_insert.mp hy with hyz | hyP
    · obtain ⟨γ, hne, hw, hin, hhead, hlast⟩ := hto x hxP
      exact ⟨γ, hne, hw, hin, hhead, by rw [hyz]; exact hlast⟩
    · obtain ⟨γ, hne, hw, hin, hhead, hlast⟩ := hP x hxP y hyP
      exact ⟨γ, hne, hw, fun u hu ↦ hsub u (hin u hu), hhead, hlast⟩

/-- **`CPS1` (`exists_closed_stepConnected_superset`).** THE CLOSURE OF A POCKET: every
    `K`-connected pocket `P₀` inside a finite set `Bad` lies in a `K`-connected `P ⊆ Bad` such
    that every cell of `Bad` within `K` of a cell of `P` is in `P`. -/
theorem exists_closed_stepConnected_superset {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (K : ℕ)
    (Bad P₀ : Finset (Site4D Nc)) (hP₀ : P₀ ⊆ Bad) (hconn : IsStepConnected4D K P₀) :
    ∃ P : Finset (Site4D Nc), P₀ ⊆ P ∧ P ⊆ Bad ∧ IsStepConnected4D K P ∧
      ∀ z ∈ Bad, (∃ p ∈ P, siteInfDist p z ≤ K) → z ∈ P := by
  classical
  have hne : (Finset.univ.filter fun Q : Finset (Site4D Nc) ↦
      P₀ ⊆ Q ∧ Q ⊆ Bad ∧ IsStepConnected4D K Q).Nonempty :=
    ⟨P₀, Finset.mem_filter.mpr ⟨Finset.mem_univ P₀, subset_rfl, hP₀, hconn⟩⟩
  obtain ⟨P, hPmem, hPmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨_, hP0, hPB, hPc⟩ := Finset.mem_filter.mp hPmem
  refine ⟨P, hP0, hPB, hPc, fun z hzB hnear ↦ ?_⟩
  obtain ⟨p, hp, hpz⟩ := hnear
  by_contra hzP
  have hins : insert z P ∈ Finset.univ.filter fun Q : Finset (Site4D Nc) ↦
      P₀ ⊆ Q ∧ Q ⊆ Bad ∧ IsStepConnected4D K Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0.trans (Finset.subset_insert z P),
      Finset.insert_subset hzB hPB, isStepConnected4D_insert hPc hp hpz⟩
  have hcard := hPmax (insert z P) hins
  rw [Finset.card_insert_of_notMem hzP] at hcard
  omega

/-! ## Section 2 (`CPS2`). The closed pocket event and the connected pocket event -/

/-- The closed pocket event of `P`: every cell of `P` is bad and no cell within `K` of `P`
    outside `P` is bad. -/
def closedBadPocketEvent {Ω : Type*} {Nc : Fin 4 → ℕ} (bad : Site4D Nc → Set Ω) (K : ℕ)
    (P : Finset (Site4D Nc)) : Set Ω :=
  {ω | (∀ z ∈ P, ω ∈ bad z) ∧
    ∀ w : Site4D Nc, w ∉ P → (∃ p ∈ P, siteInfDist p w ≤ K) → ω ∉ bad w}

/-- The connected pocket event: some `K`-connected pocket of at least `k` cells that meets the
    seed set has every cell bad. -/
def existsConnectedBadPocketSection {Ω : Type*} {Nc : Fin 4 → ℕ} (bad : Site4D Nc → Set Ω)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) (k : ℕ) : Set Ω :=
  {ω | ∃ P : Finset (Site4D Nc), IsStepConnected4D K P ∧ k ≤ P.card ∧
    (P ∩ Ω_seed).Nonempty ∧ ∀ z ∈ P, ω ∈ bad z}

/-- The closed pocket event is measurable. -/
theorem measurableSet_closedBadPocketEvent {Ω : Type*} [MeasurableSpace Ω]
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (bad : Site4D Nc → Set Ω)
    (hbad_m : ∀ z, MeasurableSet (bad z)) (K : ℕ) (P : Finset (Site4D Nc)) :
    MeasurableSet (closedBadPocketEvent bad K P) := by
  classical
  have h1 : MeasurableSet {ω : Ω | ∀ z ∈ P, ω ∈ bad z} := by
    have heq : {ω : Ω | ∀ z ∈ P, ω ∈ bad z} = ⋂ z ∈ P, bad z := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    exact Finset.measurableSet_biInter P fun z _ ↦ hbad_m z
  have h2 : MeasurableSet {ω : Ω | ∀ w : Site4D Nc, w ∉ P →
      (∃ p ∈ P, siteInfDist p w ≤ K) → ω ∉ bad w} := by
    have heq : {ω : Ω | ∀ w : Site4D Nc, w ∉ P →
        (∃ p ∈ P, siteInfDist p w ≤ K) → ω ∉ bad w} =
        ⋂ w : Site4D Nc, {ω : Ω | w ∉ P → (∃ p ∈ P, siteInfDist p w ≤ K) → ω ∉ bad w} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    refine MeasurableSet.iInter fun w ↦ ?_
    by_cases hw : w ∉ P ∧ ∃ p ∈ P, siteInfDist p w ≤ K
    · have heq2 : {ω : Ω | w ∉ P → (∃ p ∈ P, siteInfDist p w ≤ K) → ω ∉ bad w} =
          (bad w)ᶜ := by
        ext ω
        exact ⟨fun h ↦ h hw.1 hw.2, fun h _ _ ↦ h⟩
      rw [heq2]
      exact (hbad_m w).compl
    · have heq2 : {ω : Ω | w ∉ P → (∃ p ∈ P, siteInfDist p w ≤ K) → ω ∉ bad w} =
          Set.univ := by
        ext ω
        exact ⟨fun _ ↦ Set.mem_univ ω, fun _ h1 h2 ↦ absurd ⟨h1, h2⟩ hw⟩
      rw [heq2]
      exact MeasurableSet.univ
  exact h1.inter h2

/-- The connected pocket event is measurable. -/
theorem measurableSet_existsConnectedBadPocketSection {Ω : Type*} [MeasurableSpace Ω]
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (bad : Site4D Nc → Set Ω)
    (hbad_m : ∀ z, MeasurableSet (bad z)) (K : ℕ) (Ω_seed : Finset (Site4D Nc)) (k : ℕ) :
    MeasurableSet (existsConnectedBadPocketSection bad K Ω_seed k) := by
  classical
  have heq : existsConnectedBadPocketSection bad K Ω_seed k =
      ⋃ P : Finset (Site4D Nc), {ω : Ω | IsStepConnected4D K P ∧ k ≤ P.card ∧
        (P ∩ Ω_seed).Nonempty ∧ ∀ z ∈ P, ω ∈ bad z} := by
    ext ω
    simp only [existsConnectedBadPocketSection, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [heq]
  refine MeasurableSet.iUnion fun P ↦ ?_
  by_cases hP : IsStepConnected4D K P ∧ k ≤ P.card ∧ (P ∩ Ω_seed).Nonempty
  · have heq2 : {ω : Ω | IsStepConnected4D K P ∧ k ≤ P.card ∧
        (P ∩ Ω_seed).Nonempty ∧ ∀ z ∈ P, ω ∈ bad z} = ⋂ z ∈ P, bad z := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hP.1, hP.2.1, hP.2.2, h⟩⟩
    rw [heq2]
    exact Finset.measurableSet_biInter P fun z _ ↦ hbad_m z
  · have heq2 : {ω : Ω | IsStepConnected4D K P ∧ k ≤ P.card ∧
        (P ∩ Ω_seed).Nonempty ∧ ∀ z ∈ P, ω ∈ bad z} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hP ⟨h.1, h.2.1, h.2.2.1⟩
    rw [heq2]
    exact MeasurableSet.empty

/-- **`CPS2` (`exists_closedBadPocket_of_connectedBadPocket`).** A configuration at which some
    `K`-connected pocket of at least `k` cells that meets the seed has every cell bad is in the
    closed pocket event of a `K`-connected pocket of at least `k` cells that meets the seed. -/
theorem exists_closedBadPocket_of_connectedBadPocket {Ω : Type*}
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (bad : Site4D Nc → Set Ω) (K : ℕ)
    (Ω_seed : Finset (Site4D Nc)) (k : ℕ) {ω : Ω}
    (hω : ω ∈ existsConnectedBadPocketSection bad K Ω_seed k) :
    ∃ P : Finset (Site4D Nc), IsStepConnected4D K P ∧ k ≤ P.card ∧
      (P ∩ Ω_seed).Nonempty ∧ ω ∈ closedBadPocketEvent bad K P := by
  classical
  obtain ⟨P₀, hconn, hcard, hmeet, hall⟩ := hω
  have hP₀B : P₀ ⊆ Finset.univ.filter (fun z : Site4D Nc ↦ ω ∈ bad z) := fun z hz ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, hall z hz⟩
  obtain ⟨P, hP0, hPB, hPc, hclosed⟩ := exists_closed_stepConnected_superset K
    (Finset.univ.filter fun z : Site4D Nc ↦ ω ∈ bad z) P₀ hP₀B hconn
  have hPmeet : (P ∩ Ω_seed).Nonempty := by
    obtain ⟨w, hw⟩ := hmeet
    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
    exact ⟨w, Finset.mem_inter.mpr ⟨hP0 hw1, hw2⟩⟩
  refine ⟨P, hPc, hcard.trans (Finset.card_le_card hP0), hPmeet, ?_⟩
  change (∀ z ∈ P, ω ∈ bad z) ∧
    ∀ w : Site4D Nc, w ∉ P → (∃ p ∈ P, siteInfDist p w ≤ K) → ω ∉ bad w
  refine ⟨fun z hz ↦ (Finset.mem_filter.mp (hPB hz)).2, fun w hwP hnear hwbad ↦ ?_⟩
  exact hwP (hclosed w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwbad⟩) hnear)

/-! ## Section 3 (`CPS3`). The sum over the pockets -/

/-- **`CPS3` (`stepSetCondExpect_exists_connectedBadPocket_le`).** THE SUM OVER THE POCKETS FOR
    THE ONE-RUNG CONDITIONAL WEIGHT: from a bound `q ^ |P|` on the conditional weight of the
    closed pocket event of every `K`-connected pocket that meets the seed, with
    `(2 K + 1)^8 q ≤ 1 / 2`, the conditional weight that some `K`-connected bad pocket of at
    least `k ≥ 1` cells meets the seed is at most `2 |seed| ((2 K + 1)^8 q)^k`. -/
theorem stepSetCondExpect_exists_connectedBadPocket_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (bad : Site4D Nc → Set (Link4D Nf → G)) (hbad_m : ∀ z, MeasurableSet (bad z))
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {q : ℝ} (hq0 : 0 ≤ q)
    (hq_half : (((2 * K + 1) ^ 8 : ℕ) : ℝ) * q ≤ 1 / 2)
    (hpocket : ∀ P : Finset (Site4D Nc), IsStepConnected4D K P → (P ∩ Ω_seed).Nonempty →
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        ((closedBadPocketEvent bad K P).indicator fun _ ↦ (1 : ℝ)) Vc U ≤ q ^ P.card)
    {k : ℕ} (hk : 1 ≤ k) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        ((existsConnectedBadPocketSection bad K Ω_seed k).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      2 * (Ω_seed.card : ℝ) * ((((2 * K + 1) ^ 8 : ℕ) : ℝ) * q) ^ k := by
  classical
  obtain ⟨N_max, hN_max⟩ : ∃ N_max : ℕ, N_max = Fintype.card (Site4D Nc) := ⟨_, rfl⟩
  -- every configuration of the event is in the closed pocket event of a pocket of the family
  have hcover : ∀ U' ∈ existsConnectedBadPocketSection bad K Ω_seed k,
      ∃ P ∈ (Finset.Icc k N_max).biUnion (fun n ↦ stepConnectedPocketsOfSize Ω_seed K n),
        U' ∈ closedBadPocketEvent bad K P := by
    intro U' hU'
    obtain ⟨P, hPc, hPcard, hPmeet, hPclosed⟩ :=
      exists_closedBadPocket_of_connectedBadPocket bad K Ω_seed k hU'
    refine ⟨P, Finset.mem_biUnion.mpr ⟨P.card, Finset.mem_Icc.mpr ⟨hPcard, ?_⟩, ?_⟩,
      hPclosed⟩
    · rw [hN_max]
      exact Finset.card_le_univ P
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ P, rfl, hPc, hPmeet⟩
  have hunion := stepSetCondExpect_indicator_le_sum G hs a β S
    ((Finset.Icc k N_max).biUnion fun n ↦ stepConnectedPocketsOfSize Ω_seed K n)
    (fun P ↦ closedBadPocketEvent bad K P)
    (fun P ↦ measurableSet_closedBadPocketEvent bad hbad_m K P)
    (measurableSet_existsConnectedBadPocketSection bad hbad_m K Ω_seed k) hcover Vc U
  -- the weight of each pocket of the family
  have hterm : ∀ P ∈ (Finset.Icc k N_max).biUnion
        (fun n ↦ stepConnectedPocketsOfSize Ω_seed K n),
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        ((closedBadPocketEvent bad K P).indicator fun _ ↦ (1 : ℝ)) Vc U ≤ q ^ P.card := by
    intro P hP
    obtain ⟨n, _, hPn⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨_, _, hPc, hPm⟩ := Finset.mem_filter.mp hPn
    exact hpocket P hPc hPm
  -- the family split by the size
  have hdisj : ((Finset.Icc k N_max : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun n ↦ stepConnectedPocketsOfSize Ω_seed K n) := by
    intro n _ m _ hnm
    refine Finset.disjoint_left.mpr fun P hPn hPm ↦ hnm ?_
    exact (Finset.mem_filter.mp hPn).2.1.symm.trans (Finset.mem_filter.mp hPm).2.1
  have hsplit : ∑ P ∈ (Finset.Icc k N_max).biUnion
        (fun n ↦ stepConnectedPocketsOfSize Ω_seed K n), q ^ P.card =
      ∑ n ∈ Finset.Icc k N_max, ∑ P ∈ stepConnectedPocketsOfSize Ω_seed K n, q ^ P.card :=
    Finset.sum_biUnion hdisj
  obtain ⟨D8, hD8⟩ : ∃ D8 : ℝ, D8 = (((2 * K + 1) ^ 8 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hD8_nn : 0 ≤ D8 := by
    rw [hD8]
    exact Nat.cast_nonneg _
  have hsize : ∀ n ∈ Finset.Icc k N_max,
      ∑ P ∈ stepConnectedPocketsOfSize Ω_seed K n, q ^ P.card ≤
        (Ω_seed.card : ℝ) * (D8 * q) ^ n := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans hk (Finset.mem_Icc.mp hn).1
    have hconst : ∑ P ∈ stepConnectedPocketsOfSize Ω_seed K n, q ^ P.card =
        ∑ _P ∈ stepConnectedPocketsOfSize Ω_seed K n, q ^ n :=
      Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2.1]
    have hcard_le : ((stepConnectedPocketsOfSize Ω_seed K n).card : ℝ) ≤
        (Ω_seed.card : ℝ) * D8 ^ n := by
      have hnat := (card_stepConnectedPocketsOfSize_le Ω_seed K hn1).2
      rw [hD8]
      exact_mod_cast hnat
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    calc ((stepConnectedPocketsOfSize Ω_seed K n).card : ℝ) * q ^ n
        ≤ (Ω_seed.card : ℝ) * D8 ^ n * q ^ n :=
          mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hq0 n)
      _ = (Ω_seed.card : ℝ) * (D8 * q) ^ n := by rw [mul_assoc, ← mul_pow]
  have hgeom := geom_Icc_le_two_mul_cps (mul_nonneg hD8_nn hq0)
    (by rw [hD8]; exact hq_half) k N_max
  calc stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        ((existsConnectedBadPocketSection bad K Ω_seed k).indicator fun _ ↦ (1 : ℝ)) Vc U
      ≤ ∑ P ∈ (Finset.Icc k N_max).biUnion (fun n ↦ stepConnectedPocketsOfSize Ω_seed K n),
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
          ((closedBadPocketEvent bad K P).indicator fun _ ↦ (1 : ℝ)) Vc U := hunion
    _ ≤ ∑ P ∈ (Finset.Icc k N_max).biUnion (fun n ↦ stepConnectedPocketsOfSize Ω_seed K n),
        q ^ P.card := Finset.sum_le_sum hterm
    _ = ∑ n ∈ Finset.Icc k N_max, ∑ P ∈ stepConnectedPocketsOfSize Ω_seed K n, q ^ P.card :=
        hsplit
    _ ≤ ∑ n ∈ Finset.Icc k N_max, (Ω_seed.card : ℝ) * (D8 * q) ^ n :=
        Finset.sum_le_sum hsize
    _ = (Ω_seed.card : ℝ) * ∑ n ∈ Finset.Icc k N_max, (D8 * q) ^ n := by
        rw [Finset.mul_sum]
    _ ≤ (Ω_seed.card : ℝ) * (2 * (D8 * q) ^ k) :=
        mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg _)
    _ = 2 * (Ω_seed.card : ℝ) * ((((2 * K + 1) ^ 8 : ℕ) : ℝ) * q) ^ k := by
        rw [hD8]
        ring

/-! ## Section 4 (`CPS4`). The pocket weight with a factor of the rest -/

/-- **`CPS4` (`touchSplit_pocket_stepSetCondExpect_le_of_restFactor`).** THE POCKET WEIGHT AT THE
    TOUCH SPLIT WITH A FACTOR OF THE REST: for a measurable `g` with values in `[0, 1]` that
    does not read the links that touch `Λ` and equals `1` on the event `A`, from
    `∫ restWeight * gluingCost ≤ c̄ ∫ restWeight` at that `g`, the one-rung conditional weight of
    `A` is at most
    `C_K^|active| exp ((1 + τ) (16 β |touch| + 112 a |active|) ε + (1 + θ) c̄ - |B| m)
      (M^(2 d²))^|hole|`. -/
theorem touchSplit_pocket_stepSetCondExpect_le_of_restFactor (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ B : Finset (Site4D Nc)) (hB : B ⊆ Λ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {A : Set (Link4D Nf → G)} (hA : MeasurableSet A)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hAbad : ∀ U' ∈ A, ∀ z ∈ B,
      (∃ q ∈ cellPlaqFinset (Nf := Nf) z,
        δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U' q)) ∨
      (∃ μ : Fin 4, δ_w ≤ (d : ℝ) - charPlaq G R
        ((longTwoStep U' (dblSite4D z) μ)⁻¹ * Vc (z, μ))))
    (c : {e : Subtype S // touchHole hNf Λ S e} → G)
    {g : (Link4D Nf → G) → ℝ} (hg_m : Measurable g) (hg_nn : ∀ U', 0 ≤ g U')
    (hg_b : ∀ U', g U' ≤ 1)
    (hg_loc : ∀ U₁ U₂ : Link4D Nf → G,
      (∀ e : Link4D Nf, ¬ linkTouchesRegion hNf Λ e → U₁ e = U₂ e) → g U₁ = g U₂)
    (hgA : ∀ U' ∈ A, g U' = 1)
    {cbar : ℝ}
    (hcost :
      ∫ y, restWeight G R hNf a β Λ S Vc U c g y * gluingCost R hNf a β Λ S Vc U c y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      cbar * ∫ y, restWeight G R hNf a β Λ S Vc U c g y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G)) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S
        (A.indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp ((1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) +
            (1 + θ) * cbar -
            (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (d * (d * 2))) ^
          Fintype.card {e : Subtype S // touchHole hNf Λ S e} := by
  have hε : 0 ≤ ε := by
    by_contra hneg
    have hε0 : ε ≤ 0 := (not_le.mp hneg).le
    have h1 : ε * (M : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε0 (sq_nonneg _)
    have h2 : (0 : ℝ) ≤ 4 * (d : ℝ) ^ 2 := by positivity
    linarith
  have hsc : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hmain := touchSplit_removal_stepSetIntegral_le G R hd hNf ha hβ Λ B hB hδf hgap hθ hθτ
    hε S hA Vc U hAbad c hg_m hg_nn hg_b hg_loc hcost
  have hind : A.indicator g = A.indicator fun _ ↦ (1 : ℝ) := by
    funext U'
    by_cases h : U' ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hgA U' h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  rw [hind] at hmain
  have hgle : stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S g Vc U ≤
      stepSetPartition G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S Vc U := by
    rw [stepSetPartition_eq_stepSetIntegral]
    exact stepSetIntegral_mono G hsc a β S hg_m measurable_const (B₁ := 1)
      (fun U' ↦ by rw [abs_of_nonneg (hg_nn U')]; exact hg_b U') (B₂ := 1)
      (fun _ ↦ le_of_eq abs_one) hg_b Vc U
  have hZ := stepSetPartition_pos G (Nf := Nf) (Nc := Nc) hsc a β S Vc U
  have hmass := pi_ball_mass_ge G R hM hMε c
  obtain ⟨Kx, hKx⟩ : ∃ Kx : ℝ, Kx =
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp ((1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) +
            (1 + θ) * cbar -
            (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) := ⟨_, rfl⟩
  have hKx0 : 0 ≤ Kx := by
    rw [hKx]
    positivity
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z =
      stepSetPartition G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S Vc U := ⟨_, rfl⟩
  obtain ⟨I₁, hI₁⟩ : ∃ I₁ : ℝ, I₁ = stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R)
      a β S (A.indicator fun _ ↦ (1 : ℝ)) Vc U := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂ : ℝ, I₂ = stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R)
      a β S g Vc U := ⟨_, rfl⟩
  obtain ⟨μN, hμN⟩ : ∃ μN : ℝ, μN =
      ((Measure.pi fun _ : {e : Subtype S // touchHole hNf Λ S e} ↦ probHaar G)
        {x | ∀ i, (d : ℝ) - charPlaq G R ((c i)⁻¹ * x i) < ε}).toReal := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((M : ℝ) ^ (d * (d * 2))) ^
      Fintype.card {e : Subtype S // touchHole hNf Λ S e} := ⟨_, rfl⟩
  have hQpos : 0 < Q := by
    rw [hQ]
    exact pow_pos (pow_pos (Nat.cast_pos.mpr hM) _) _
  have hmass' : Q⁻¹ ≤ μN := by
    rw [hQ, hμN, ← inv_pow]
    exact hmass
  have hmain' : μN * I₁ ≤ Kx * I₂ := by
    rw [hμN, hI₁, hKx, hI₂]
    exact hmain
  have hI₂Z : I₂ ≤ Z := by
    rw [hI₂, hZdef]
    exact hgle
  have hI₁0 : 0 ≤ I₁ := by
    rw [hI₁]
    unfold stepSetIntegral
    refine integral_nonneg fun u ↦ mul_nonneg (mul_nonneg
      (stapledBlockKer_pos G hsc a _ Vc).le
      (wilsonBoltzmann4D_pos _ β _).le) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  rw [stepSetCondExpect_eq_div, ← hKx, ← hQ, ← hI₁, ← hZdef]
  rw [← hZdef] at hZ
  rw [div_le_iff₀ hZ]
  have h1 : Q⁻¹ * I₁ ≤ Kx * Z :=
    ((mul_le_mul_of_nonneg_right hmass' hI₁0).trans hmain').trans
      (mul_le_mul_of_nonneg_left hI₂Z hKx0)
  have h2 : I₁ = Q * (Q⁻¹ * I₁) := by
    rw [← mul_assoc, mul_inv_cancel₀ hQpos.ne', one_mul]
  rw [h2]
  calc Q * (Q⁻¹ * I₁) ≤ Q * (Kx * Z) := mul_le_mul_of_nonneg_left h1 hQpos.le
    _ = Kx * Q * Z := by ring

end

end Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
