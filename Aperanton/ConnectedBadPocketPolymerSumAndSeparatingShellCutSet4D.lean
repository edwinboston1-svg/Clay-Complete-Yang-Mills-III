/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D
import Aperanton.NestedBallConditionalTowerLaw4D

/-!
# Connected Bad-Pocket Walk Animal Bound, Volume-Free Bad-Pocket Polymer Sum,
# Separating Clean Buffer-Shell Cut-Set Duality, and Ball-Conditional Centering in 4D
# (`ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D`)

## What this file proves

This module formalizes the volume-free connected bad-pocket polymer summation, the `3`-block
buffer separating clean shell cut-set duality across `[R, 2 * R]`, and the tower-law centering
bridge for `ballCondExpect`:

1. **`CBPS1` (`IsStepWalk4D`, `IsStepConnected4D`, `siteInfBall`, `stepConnectedPocketsOfSize`,
   `card_siteInfBall_le`, `exists_stepWalk_of_isStepConnected4D`,
   `card_stepConnectedPocketsOfSize_le`):**
   - Proves `(siteInfBall Nc r z₀).card ≤ (2 * r + 1) ^ 4` on every `4D` box `Nc`;
   - Proves constructively by single-vertex boundary growth and walk splicing that every finite
     `siteInfDist ≤ K_step`-connected pocket `P : Finset (Site4D Nc)` (`1 ≤ P.card`) containing
     `z₀ ∈ P` is the exact `.toFinset` of a `2 * (P.card - 1)`-step `IsStepWalk4D K_step` walk
     starting at `z₀`;
   - Deduces the torus-volume-free lattice-animal upper bound
     `(stepConnectedPocketsOfSize Ω_seed K_step k).card ≤
       Ω_seed.card * ((2 * K_step + 1) ^ 4) ^ (2 * (k - 1))`
     and `≤ Ω_seed.card * ((2 * K_step + 1) ^ 8) ^ k` (`1 ≤ k`).

2. **`CBPS2` (`existsConnectedBadPocketEvent`,
   `iterTowerExpect4D_exists_connectedBadPocket_ge_le`):**
   - Welds `CBPS1` with Root 869 (`iterTowerExpect4D_badCellSet_joint_weight_allClasses_le`): for
     every compact connected simple Lie group `(G, L)`, `0 < a_ker`, `0 < δ_f, δ_w` with
     `512 * δ_f ≤ δ_w`, on every even-side coarse box `Nc μ = 2 * n' μ`, whenever
     `1 ≤ β₀` and
     `((2 * K_step + 1) ^ 8 : ℝ) * (C_bad * Real.exp (-c_bad * β₀)) ≤ 1 / 2`, the
     `iterTowerExpect4D` weight of `existsConnectedBadPocketEvent` (existence of a
     `siteInfDist ≤ K_step`-connected bad-cell pocket of size `≥ k_min ≥ 1`
     meeting `Ω_seed`) is
     at most `2 * (Ω_seed.card : ℝ) * (((2 * K_step + 1) ^ 8 : ℝ) * (C_bad *
       Real.exp (-c_bad * β₀))) ^ k_min`, strictly free of `|Nc|`.

3. **`CBPS3` (`HasSpanningBadPocket4D`, `bufferReachable4D`, `separatingCleanBufferShell4D`,
   `separatingCleanBufferShell_collar_and_cutset_of_no_spanningPocket`,
   `iterTowerExpect4D_hasSpanningBadPocket_le`):**
   - Proves on any `4D` box `Nc`, center `z₀`, radius `7 ≤ R`, and bad-cell set `B_0` satisfying
     `¬ HasSpanningBadPocket4D z₀ R B_0` (no single `siteInfDist ≤ 7`-connected pocket in `B_0`
     meeting both `{ b | siteInfDist z₀ b ≤ R + 4 }` and
     `{ b | 2 * R - 3 ≤ siteInfDist z₀ b }`)
     that `separatingCleanBufferShell4D z₀ R B_0` lies entirely inside
     `(Finset.univ \ regCollarBlocks Nc 3 B_0)` intersected with
     `{ w | R < siteInfDist z₀ w ∧ siteInfDist z₀ w ≤ 2 * R }`, avoids `B_0` throughout its
     `3`-block collar, and intersects every `IsStepWalk4D 1` path from `siteInfDist z₀ ≤ R` to
     `2 * R ≤ siteInfDist z₀`;
   - Bounds the `iterTowerExpect4D` weight of the spanning bad-pocket failure event across all
     even-side boxes `Nc μ = 2 * n' μ` (`7 ≤ R`,
     `15 ^ 8 * C_bad * exp(-c_bad * β₀) ≤ 1 / 2`) by
     `2 * ((2 * (R + 4) + 1) ^ 4 : ℝ) * (15 ^ 8 * (C_bad * Real.exp (-c_bad * β₀))) ^
       ((R - 7) / 7 + 1)`, decaying exponentially in `R` and independent of `|Nc|`.

4. **`CBPS4` (`ballCondExpect_abs_le_of_abs_le`,
   `ballCondExpect_centered_diff_le_of_cleanEvent`):**
   - Uses `ymExpect4D_ballCondExpect_eq` to center `ballCondExpect G s β M ρ z Φ W` directly at
     `ymExpect4D G s β (cube4 M) Φ` on `cube4 M`: whenever `∀ U, |Φ U| ≤ B_Φ` and
     `∀ W ∈ G_clean, |ballCondExpect G s β M ρ z Φ W - c_ρ| ≤ ε_clean` on a
     measurable clean
     event `G_clean`, every `W ∈ G_clean` satisfies
     `|ballCondExpect G s β M ρ z Φ W - ymExpect4D G s β (cube4 M) Φ| ≤
       2 * ε_clean + 2 * B_Φ * ymExpect4D G s β (cube4 M) ((G_clean)ᶜ.indicator fun _ ↦ 1)`.

## Domain of the theorems

`CBPS1` and the deterministic separating-shell duality of `CBPS3` hold on arbitrary `4D` boxes
`Nc : Fin 4 → ℕ` (`[∀ μ, NeZero (Nc μ)]`); `CBPS2` and the `iterTowerExpect4D`
bound of `CBPS3`
hold for compact connected simple Lie groups `(G, L)` on even-side `4D` boxes `Nc μ = 2 * n' μ`
at `1 ≤ β₀` and `512 * δ_f ≤ δ_w`; `CBPS4` holds on `cube4 M` for any compact
topological group
`G` and continuous `s`, `Φ`.
GRADE AT ENTRY (2026-12-08, the desk; root 878).

WHAT IT PROVES, WITH NO ANALYTIC PREMISE. It binds iterTowerExpect4D (one block step) in
CBPS2 and CBPS3, and ballCondExpect and ymExpect4D in CBPS4.
(1) CBPS1 (IsStepWalk4D, IsStepConnected4D, siteInfBall, stepConnectedPocketsOfSize,
    card_siteInfBall_le, exists_stepWalk_of_isStepConnected4D,
    card_stepConnectedPocketsOfSize_le): a ball of radius r of the box has at most
    (2 r + 1)^4 cells; every pocket of k cells connected in steps of supremum distance at
    most K_step and containing a cell z0 is the set of the cells of a walk of 2 (k - 1)
    steps from z0; so the number of such pockets of size k that meet a seed set is at most
    card(seed) ((2 K_step + 1)^8)^k, with no factor of the volume of the box.
(2) CBPS2 (existsConnectedBadPocketEvent, iterTowerExpect4D_exists_connectedBadPocket_ge_le):
    with root 869, on every coarse box with even sides, for beta_0 >= 1 with
    (2 K_step + 1)^8 C_bad exp(-c_bad beta_0) <= 1/2, the tower weight of "there is a
    connected pocket of at least k_min bad cells that meets the seed set" is at most
    2 card(seed) ((2 K_step + 1)^8 C_bad exp(-c_bad beta_0))^k_min.
(3) CBPS3 (HasSpanningBadPocket4D, bufferReachable4D, separatingCleanBufferShell4D,
    separatingCleanBufferShell_collar_and_cutset_of_no_spanningPocket,
    iterTowerExpect4D_hasSpanningBadPocket_le): for R >= 7 and a set B_0 of bad cells with
    no pocket, connected in steps of distance at most 7, that meets both the ball of radius
    R + 4 and the outside of radius 2 R - 3: a shell of cells in R < dist <= 2 R whose
    3-collar holds no bad cell and which every nearest-neighbour path from the ball of radius
    R to the outside of radius 2 R crosses. The tower weight of the event that such a
    spanning pocket exists is at most
    2 (2 (R + 4) + 1)^4 (15^8 C_bad exp(-c_bad beta_0))^((R - 7) / 7 + 1).
(4) CBPS4 (ballCondExpect_abs_le_of_abs_le, ballCondExpect_centered_diff_le_of_cleanEvent):
    for a bounded continuous observable, if on a measurable event G_clean the conditional
    mean given the outside of a ball is within eps_clean of ONE number, then on G_clean it is
    within 2 eps_clean + 2 B ymExpect4D(complement of G_clean) of the mean over the whole box
    (ymExpect4D_ballCondExpect_eq of the library).

THE DOMAIN OF ITS THEOREMS. CBPS1 and CBPS3's geometry: every 4D box. CBPS2 and the weight in
CBPS3: one block step of the tower at the coupling beta_0 and the kernel sharpness
a_ker beta_0, 512 delta_f <= delta_w, coarse boxes with even sides, beta_0 above the
threshold stated. CBPS4: the wave box cube4 M, any continuous bounded observable; its
hypothesis is the closeness of the conditional mean to one number on the clean event.

THE CONTROL WORKS: the forged file claims 1 <= |conditional mean - mean| for the zero
observable; the module's theorem gives a bound 0 for it in the context, and the claim is
rejected, LEAN_RC=1.

Every one of the sixteen names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D

noncomputable section

/-!
## Section 1 (`CBPS1`): `siteInfDist ≤ K_step` Connected Pockets and `2 * (k - 1)`-Step Walk
   Lattice-Animal Bound
-/

/-- A `siteInfDist ≤ K_step` walk on `Site4D Nc`. -/
def IsStepWalk4D {Nc : Fin 4 → ℕ} (K_step : ℕ) : List (Site4D Nc) → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => siteInfDist a b ≤ K_step ∧ IsStepWalk4D K_step (b :: xs)

/-- A finite pocket `P : Finset (Site4D Nc)` is `siteInfDist ≤ K_step`-connected when every pair
    `x, y ∈ P` is joined by an `IsStepWalk4D K_step` walk lying inside `P`. -/
def IsStepConnected4D {Nc : Fin 4 → ℕ} (K_step : ℕ) (P : Finset (Site4D Nc)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∃ (γ : List (Site4D Nc)) (hne : γ ≠ []),
    IsStepWalk4D K_step γ ∧ (∀ u ∈ γ, u ∈ P) ∧ γ.head hne = x ∧ γ.getLast hne = y

/-- Closed `siteInfDist` ball of radius `r` centered at `z₀ : Site4D Nc`. -/
def siteInfBall (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (z₀ : Site4D Nc) : Finset (Site4D Nc) :=
  Finset.univ.filter fun w ↦ siteInfDist z₀ w ≤ r

open Classical in
/-- Finite family of all `siteInfDist ≤ K_step`-connected pockets of cardinality `k` intersecting
    a seed finset `Ω_seed : Finset (Site4D Nc)`. -/
def stepConnectedPocketsOfSize {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (Ω_seed : Finset (Site4D Nc)) (K_step k : ℕ) : Finset (Finset (Site4D Nc)) :=
  Finset.univ.filter fun P ↦
    P.card = k ∧ IsStepConnected4D K_step P ∧ (P ∩ Ω_seed).Nonempty

section StepWalkHelpers

private def coordStepOffset {M : ℕ} (K : ℕ) (x : ZMod M) (s : Fin (2 * K + 1)) : ZMod M :=
  x + ((s.val : ZMod M) - (K : ZMod M))

private def stepOffset4D {Nc : Fin 4 → ℕ} (K : ℕ) (z : Site4D Nc)
    (δ : Fin 4 → Fin (2 * K + 1)) : Site4D Nc :=
  fun μ ↦ coordStepOffset K (z μ) (δ μ)

private lemma exists_coordStepOffset_of_le {M : ℕ} [NeZero M] {K : ℕ} {x y : ZMod M}
    (h : torusCoordDist M x y ≤ K) :
    ∃ s : Fin (2 * K + 1), coordStepOffset K x s = y := by
  unfold torusCoordDist at h
  rcases le_total (y - x).val (x - y).val with hle | hle
  · have hd : (y - x).val ≤ K := by
      have hm : min (x - y).val (y - x).val = (y - x).val := min_eq_right hle
      omega
    refine ⟨⟨K + (y - x).val, by omega⟩, ?_⟩
    unfold coordStepOffset
    dsimp only
    rw [Nat.cast_add, add_sub_cancel_left, ZMod.natCast_zmod_val, add_sub_cancel]
  · have hd : (x - y).val ≤ K := by
      have hm : min (x - y).val (y - x).val = (x - y).val := min_eq_left hle
      omega
    refine ⟨⟨K - (x - y).val, by omega⟩, ?_⟩
    unfold coordStepOffset
    dsimp only
    rw [Nat.cast_sub hd, ZMod.natCast_zmod_val]
    ring

private lemma exists_stepOffset4D_of_siteInfDist_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {K : ℕ} {z w : Site4D Nc} (h : siteInfDist z w ≤ K) :
    ∃ δ : Fin 4 → Fin (2 * K + 1), stepOffset4D K z δ = w := by
  have hcoord : ∀ μ : Fin 4, ∃ s : Fin (2 * K + 1), coordStepOffset K (z μ) s = w μ := by
    intro μ
    have hμ : torusCoordDist (Nc μ) (z μ) (w μ) ≤ siteInfDist z w :=
      Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist (Nc ν) (z ν) (w ν))
        (Finset.mem_univ μ)
    exact exists_coordStepOffset_of_le (hμ.trans h)
  refine ⟨fun μ ↦ Classical.choose (hcoord μ), funext fun μ ↦ ?_⟩
  exact Classical.choose_spec (hcoord μ)

private lemma exists_boundary_step_on_walk {Nc : Fin 4 → ℕ} {K : ℕ}
    {P S : Finset (Site4D Nc)} :
    ∀ (η : List (Site4D Nc)) (hne : η ≠ []),
      IsStepWalk4D K η → (∀ x ∈ η, x ∈ P) →
      η.head hne ∈ S → η.getLast hne ∉ S →
      ∃ v ∈ S, ∃ u ∈ P, u ∉ S ∧ siteInfDist v u ≤ K
  | [], hne, _, _, _, _ => absurd rfl hne
  | [a], _, _, _, haS, haNS => absurd haS haNS
  | a :: b :: xs, _, hwalk, hmemP, haS, hlastNS => by
      obtain ⟨hab, htail⟩ := hwalk
      have hbP : b ∈ P := hmemP b (List.mem_cons_of_mem a List.mem_cons_self)
      by_cases hbS : b ∈ S
      · exact exists_boundary_step_on_walk (b :: xs) (List.cons_ne_nil b xs)
          htail (fun x hx ↦ hmemP x (List.mem_cons_of_mem a hx)) hbS hlastNS
      · exact ⟨a, haS, b, hbP, hbS, hab⟩

private def spliceAtFirst {Nc : Fin 4 → ℕ} (v u : Site4D Nc) :
    List (Site4D Nc) → List (Site4D Nc)
  | [] => []
  | x :: xs => if x = v then v :: u :: v :: xs else x :: spliceAtFirst v u xs

private lemma spliceAtFirst_ne_nil_and_head {Nc : Fin 4 → ℕ} (v u : Site4D Nc) :
    ∀ (γ : List (Site4D Nc)) (hne : γ ≠ []),
      ∃ hne' : spliceAtFirst v u γ ≠ [],
        (spliceAtFirst v u γ).head hne' = γ.head hne
  | [], hne => absurd rfl hne
  | x :: xs, _ => by
      unfold spliceAtFirst
      split_ifs with hx
      · subst hx
        exact ⟨List.cons_ne_nil _ _, rfl⟩
      · exact ⟨List.cons_ne_nil _ _, rfl⟩

private lemma spliceAtFirst_props {Nc : Fin 4 → ℕ} {K : ℕ} {v u : Site4D Nc}
    (hvu : siteInfDist v u ≤ K) :
    ∀ (γ : List (Site4D Nc)), v ∈ γ → IsStepWalk4D K γ →
      (spliceAtFirst v u γ).length = γ.length + 2 ∧
      (spliceAtFirst v u γ).toFinset = insert u γ.toFinset ∧
      IsStepWalk4D K (spliceAtFirst v u γ)
  | [], hv, _ => nomatch hv
  | x :: xs, hv, hwalk => by
      have huv : siteInfDist u v ≤ K := by rwa [siteInfDist_symm]
      unfold spliceAtFirst
      split_ifs with hx
      · subst hx
        have hfin : (x :: u :: x :: xs).toFinset = insert u (x :: xs).toFinset := by
          simp only [List.toFinset_cons]
          ext w; simp only [Finset.mem_insert]; tauto
        exact ⟨rfl, hfin, ⟨hvu, huv, hwalk⟩⟩
      · have hv_xs : v ∈ xs := by
          rcases List.mem_cons.mp hv with rfl | hmem
          · exact absurd rfl hx
          · exact hmem
        cases xs with
        | nil => nomatch hv_xs
        | cons y ys =>
            obtain ⟨hxy, htail⟩ := hwalk
            obtain ⟨hlen, hset, hw_rec⟩ := spliceAtFirst_props hvu (y :: ys) hv_xs htail
            obtain ⟨hne_s, hhead_s⟩ :=
              spliceAtFirst_ne_nil_and_head v u (y :: ys) (List.cons_ne_nil y ys)
            have hlen_out : (x :: spliceAtFirst v u (y :: ys)).length =
                (x :: y :: ys).length + 2 := by
              simp only [List.length_cons] at hlen ⊢; omega
            have hfin : (x :: spliceAtFirst v u (y :: ys)).toFinset =
                insert u (x :: y :: ys).toFinset := by
              simp only [List.toFinset_cons] at hset ⊢
              rw [hset]
              ext w; simp only [Finset.mem_insert]; tauto
            have hw_cons : IsStepWalk4D K (x :: spliceAtFirst v u (y :: ys)) := by
              cases hs : spliceAtFirst v u (y :: ys) with
              | nil => exact absurd hs hne_s
              | cons z zs =>
                  have hz : z = y := by
                    have hh : (spliceAtFirst v u (y :: ys)).head hne_s = z := by simp [hs]
                    exact hh.symm.trans hhead_s
                  rw [hs] at hw_rec
                  subst hz
                  exact ⟨hxy, hw_rec⟩
            exact ⟨hlen_out, hfin, hw_cons⟩

private def decodeStepWalk {Nc : Fin 4 → ℕ} (K : ℕ) :
    ∀ (L : ℕ), Site4D Nc → (Fin L → Fin 4 → Fin (2 * K + 1)) → List (Site4D Nc)
  | 0, z₀, _ => [z₀]
  | L + 1, z₀, code =>
      z₀ :: decodeStepWalk K L (stepOffset4D K z₀ (code 0)) (fun i ↦ code i.succ)

private lemma exists_decodeStepWalk_eq {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (K : ℕ) :
    ∀ (L : ℕ) (γ : List (Site4D Nc)) (hne : γ ≠ []),
      γ.length = L + 1 → IsStepWalk4D K γ →
      ∃ code : Fin L → Fin 4 → Fin (2 * K + 1),
        decodeStepWalk K L (γ.head hne) code = γ
  | 0, γ, hne, hlen, _ => by
      cases γ with
      | nil => exact absurd rfl hne
      | cons z₀ xs =>
          have hxs : xs = [] := by simpa using hlen
          subst hxs
          exact ⟨Fin.elim0, rfl⟩
  | L + 1, γ, hne, hlen, hwalk => by
      cases γ with
      | nil => exact absurd rfl hne
      | cons z₀ xs =>
          cases xs with
          | nil => simp at hlen
          | cons z₁ ys =>
              obtain ⟨hz01, htail⟩ := hwalk
              obtain ⟨δ₀, hδ₀⟩ := exists_stepOffset4D_of_siteInfDist_le hz01
              have hlen_tail : (z₁ :: ys).length = L + 1 := by simp at hlen ⊢; omega
              obtain ⟨code_tail, htail_eq⟩ :=
                exists_decodeStepWalk_eq K L (z₁ :: ys) (List.cons_ne_nil z₁ ys)
                  hlen_tail htail
              refine ⟨Fin.cases δ₀ code_tail, ?_⟩
              change z₀ :: decodeStepWalk K L (stepOffset4D K z₀ δ₀) code_tail =
                z₀ :: z₁ :: ys
              rw [hδ₀]
              exact congrArg (List.cons z₀) htail_eq

end StepWalkHelpers

/-- **`CBPS1a` (`card_siteInfBall_le`).**
    Every `siteInfDist` ball of radius `r` in `Site4D Nc` contains at most `(2 * r + 1) ^ 4`
    sites, uniformly in `Nc`. -/
theorem card_siteInfBall_le (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (z₀ : Site4D Nc) :
    (siteInfBall Nc r z₀).card ≤ (2 * r + 1) ^ 4 := by
  have hsub : siteInfBall Nc r z₀ ⊆
      (Finset.univ : Finset (Fin 4 → Fin (2 * r + 1))).image (stepOffset4D r z₀) := by
    intro w hw
    have hd : siteInfDist z₀ w ≤ r := (Finset.mem_filter.mp hw).2
    obtain ⟨δ, hδ⟩ := exists_stepOffset4D_of_siteInfDist_le hd
    exact Finset.mem_image.mpr ⟨δ, Finset.mem_univ δ, hδ⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  exact le_rfl

/-- **`CBPS1b` (`exists_stepWalk_of_isStepConnected4D`).**
    Every finite `IsStepConnected4D K_step` pocket `P : Finset (Site4D Nc)` containing `z₀ ∈ P`
    is the exact `.toFinset` of a `2 * (P.card - 1)`-step `IsStepWalk4D K_step` walk starting at
    `z₀` (`γ.length = 2 * (P.card - 1) + 1`). -/
theorem exists_stepWalk_of_isStepConnected4D
    {Nc : Fin 4 → ℕ} {K_step : ℕ} {P : Finset (Site4D Nc)} {z₀ : Site4D Nc}
    (hconn : IsStepConnected4D K_step P) (hz₀ : z₀ ∈ P) :
    ∃ (γ : List (Site4D Nc)) (hne : γ ≠ []),
      γ.length = 2 * (P.card - 1) + 1 ∧
      IsStepWalk4D K_step γ ∧
      γ.head hne = z₀ ∧
      γ.toFinset = P := by
  classical
  have hpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨z₀, hz₀⟩
  have hgrow : ∀ d : ℕ, d + 1 ≤ P.card →
      ∃ (S : Finset (Site4D Nc)) (γ : List (Site4D Nc)) (hne : γ ≠ []),
        S ⊆ P ∧ z₀ ∈ S ∧ S.card = d + 1 ∧
        γ.length = 2 * d + 1 ∧ IsStepWalk4D K_step γ ∧
        γ.head hne = z₀ ∧ γ.toFinset = S := by
    intro d
    induction d with
    | zero =>
        intro _
        refine ⟨{z₀}, [z₀], List.cons_ne_nil z₀ [],
          Finset.singleton_subset_iff.mpr hz₀, Finset.mem_singleton_self z₀,
          Finset.card_singleton z₀, rfl, trivial, rfl, ?_⟩
        simp
    | succ d ih =>
        intro hd
        obtain ⟨S, γ, hne, hSP, hzS, hcardS, hlen, hwalk, hhead, hset⟩ :=
          ih (by omega)
        have hex_out : ∃ w ∈ P, w ∉ S := by
          by_contra hall
          push Not at hall
          have hle := Finset.card_le_card hall
          omega
        obtain ⟨w, hwP, hwNS⟩ := hex_out
        obtain ⟨η, hne_η, hw_η, hηP, hη_head, hη_last⟩ := hconn z₀ hz₀ w hwP
        have hhead_S : η.head hne_η ∈ S := by rwa [hη_head]
        have hlastNS : η.getLast hne_η ∉ S := by rwa [hη_last]
        obtain ⟨v, hvS, u, huP, huNS, hvu⟩ :=
          exists_boundary_step_on_walk η hne_η hw_η hηP hhead_S hlastNS
        have hv_γ : v ∈ γ := List.mem_toFinset.mp (by rwa [hset])
        obtain ⟨hne', hhead'⟩ := spliceAtFirst_ne_nil_and_head v u γ hne
        obtain ⟨hlen', hset', hwalk'⟩ := spliceAtFirst_props hvu γ hv_γ hwalk
        refine ⟨insert u S, spliceAtFirst v u γ, hne',
          Finset.insert_subset_iff.mpr ⟨huP, hSP⟩,
          Finset.mem_insert_of_mem hzS,
          by rw [Finset.card_insert_of_notMem huNS, hcardS],
          by omega, hwalk', hhead'.trans hhead, by rw [hset', hset]⟩
  obtain ⟨S, γ, hne, hSP, _, hcardS, hlen, hwalk, hhead, hset⟩ :=
    hgrow (P.card - 1) (by omega)
  have hSP_eq : S = P := Finset.eq_of_subset_of_card_le hSP (by omega)
  subst hSP_eq
  exact ⟨γ, hne, hlen, hwalk, hhead, hset⟩

/-- **`CBPS1c` (`card_stepConnectedPocketsOfSize_le`).**
    Torus-volume-free 4D lattice-animal bound: for every seed finset `Ω_seed`, step bound
    `K_step`, and pocket size `1 ≤ k`,
    `(stepConnectedPocketsOfSize Ω_seed K_step k).card ≤
      Ω_seed.card * ((2 * K_step + 1) ^ 4) ^ (2 * (k - 1))`
    and `≤ Ω_seed.card * ((2 * K_step + 1) ^ 8) ^ k`. -/
theorem card_stepConnectedPocketsOfSize_le
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (Ω_seed : Finset (Site4D Nc)) (K_step : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (stepConnectedPocketsOfSize Ω_seed K_step k).card ≤
      Ω_seed.card * ((2 * K_step + 1) ^ 4) ^ (2 * (k - 1)) ∧
    (stepConnectedPocketsOfSize Ω_seed K_step k).card ≤
      Ω_seed.card * ((2 * K_step + 1) ^ 8) ^ k := by
  classical
  let Code := Fin (2 * (k - 1)) → Fin 4 → Fin (2 * K_step + 1)
  let Φ : Ω_seed × Code → Finset (Site4D Nc) :=
    fun p ↦ (decodeStepWalk K_step (2 * (k - 1)) p.1.1 p.2).toFinset
  have hsub : stepConnectedPocketsOfSize Ω_seed K_step k ⊆
      (Finset.univ : Finset (Ω_seed × Code)).image Φ := by
    intro P hP
    obtain ⟨_, hcard, hconn, z₀, hz_inter⟩ := Finset.mem_filter.mp hP
    obtain ⟨hzP, hzΩ⟩ := Finset.mem_inter.mp hz_inter
    obtain ⟨γ, hne, hlen, hwalk, hhead, hset⟩ :=
      exists_stepWalk_of_isStepConnected4D hconn hzP
    rw [hcard] at hlen
    obtain ⟨code, hcode⟩ :=
      exists_decodeStepWalk_eq K_step (2 * (k - 1)) γ hne hlen hwalk
    rw [hhead] at hcode
    refine Finset.mem_image.mpr ⟨(⟨z₀, hzΩ⟩, code), Finset.mem_univ _, ?_⟩
    dsimp only [Φ]
    rw [hcode, hset]
  have hbd1 : (stepConnectedPocketsOfSize Ω_seed K_step k).card ≤
      Ω_seed.card * ((2 * K_step + 1) ^ 4) ^ (2 * (k - 1)) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Code,
      Fintype.card_fun, Fintype.card_fin]
    exact le_rfl
  refine ⟨hbd1, hbd1.trans ?_⟩
  have hpow_eq : ((2 * K_step + 1) ^ 4) ^ (2 * (k - 1)) =
      ((2 * K_step + 1) ^ 8) ^ (k - 1) := by
    rw [← pow_mul, ← pow_mul]
    congr 1; omega
  rw [hpow_eq]
  have hbase_pos : 1 ≤ (2 * K_step + 1) ^ 8 :=
    Nat.one_le_pow 8 (2 * K_step + 1) (by omega)
  exact Nat.mul_le_mul_left Ω_seed.card (Nat.pow_le_pow_right hbase_pos (by omega))

/-!
## Section 2 (`CBPS2`): Volume-Free Connected Bad-Pocket Polymer Sum Under `iterTowerExpect4D`
-/

/-- Event in `ScaleTower4D G Nc 1` that `cellBadStepEvent` holds simultaneously on every cell of
    at least one `IsStepConnected4D K_step` pocket `P` of size `k_min ≤ P.card` meeting
    `Ω_seed`. -/
def existsConnectedBadPocketEvent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (δ_f δ_w : ℝ) (Ω_seed : Finset (Site4D Nc)) (K_step k_min : ℕ) :
    Set (ScaleTower4D G Nc 1) :=
  ⋃ k ∈ Finset.Icc k_min (Fintype.card (Site4D Nc)),
    ⋃ P ∈ stepConnectedPocketsOfSize Ω_seed K_step k,
      ⋂ z ∈ P, cellBadStepEvent L (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) δ_f δ_w z

private lemma geom_finset_Icc_le_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hq_half : q ≤ 1 / 2)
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

/-- **`CBPS2` (`iterTowerExpect4D_exists_connectedBadPocket_ge_le`).**
    Volume-free connected bad-pocket polymer bound: welding `CBPS1c` with Root 869
    (`iterTowerExpect4D_badCellSet_joint_weight_allClasses_le`), on every even-side coarse box
    `Nc μ = 2 * n' μ`, for every `1 ≤ β₀`, every `K_step : ℕ` with
    `((2 * K_step + 1) ^ 8 : ℝ) * (C_bad * Real.exp (-c_bad * β₀)) ≤ 1 / 2`,
    every seed finset `Ω_seed`, and every `1 ≤ k_min`, the `iterTowerExpect4D` weight of
    `existsConnectedBadPocketEvent` is bounded by
    `2 * (Ω_seed.card : ℝ) * (((2 * K_step + 1) ^ 8 : ℝ) *
      (C_bad * Real.exp (-c_bad * β₀))) ^ k_min`
    with constants `C_bad, c_bad > 0` completely independent of `Nc`, `Ω_seed`, `K_step`,
    `k_min`, and `β₀`. -/
theorem iterTowerExpect4D_exists_connectedBadPocket_ge_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_bad c_bad : ℝ, 0 < C_bad ∧ 0 < c_bad ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n' : Fin 4 → ℕ),
        (∀ μ, Nc μ = 2 * n' μ) →
        ∀ {β₀ : ℝ}, 1 ≤ β₀ →
        ∀ (K_step : ℕ),
          (((2 * K_step + 1) ^ 8 : ℕ) : ℝ) * (C_bad * Real.exp (-c_bad * β₀)) ≤ 1 / 2 →
        ∀ (Ω_seed : Finset (Site4D Nc)) {k_min : ℕ}, 1 ≤ k_min →
          iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
              ((existsConnectedBadPocketEvent L δ_f δ_w Ω_seed K_step k_min).indicator
                fun _ ↦ (1 : ℝ)) ≤
            2 * (Ω_seed.card : ℝ) *
              ((((2 * K_step + 1) ^ 8 : ℕ) : ℝ) *
                (C_bad * Real.exp (-c_bad * β₀))) ^ k_min := by
  classical
  obtain ⟨C_bad, c_bad, hCb_pos, hcb_pos, h869⟩ :=
    iterTowerExpect4D_badCellSet_joint_weight_allClasses_le L ha hδf hδw h512
  refine ⟨C_bad, c_bad, hCb_pos, hcb_pos,
    fun Nc _ n' hn' {β₀} hβ1 K_step hq_half Ω_seed {k_min} hk_min ↦ ?_⟩
  let Nf := scaleBox4D 1 Nc
  have hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ := fun _ ↦ rfl
  let s := L.carrier.wilsonPlaq
  let aSeq : ℕ → ℝ := fun _ ↦ a_ker * β₀
  have hs_cont : Continuous s := L.carrier.continuous_wilsonPlaq
  let N_max := Fintype.card (Site4D Nc)
  let E_P : Finset (Site4D Nc) → Set (ScaleTower4D G Nc 1) :=
    fun P ↦ ⋂ z ∈ P, cellBadStepEvent L hNf δ_f δ_w z
  let E_tot := existsConnectedBadPocketEvent L δ_f δ_w Ω_seed K_step k_min
  have hEP_m : ∀ P : Finset (Site4D Nc), MeasurableSet (E_P P) := fun P ↦
    Finset.measurableSet_biInter P fun z _ ↦ measurableSet_cellBadStepEvent L hNf δ_f δ_w z
  have hEtot_m : MeasurableSet E_tot :=
    Finset.measurableSet_biUnion _ fun k _ ↦
      Finset.measurableSet_biUnion _ fun P _ ↦ hEP_m P
  have hpt : ∀ tr : ScaleTower4D G Nc 1,
      E_tot.indicator (fun _ ↦ (1 : ℝ)) tr ≤
        ∑ k ∈ Finset.Icc k_min N_max,
          ∑ P ∈ stepConnectedPocketsOfSize Ω_seed K_step k,
            (E_P P).indicator (fun _ ↦ (1 : ℝ)) tr := fun tr ↦ by
    have hind_nn : ∀ P : Finset (Site4D Nc),
        0 ≤ (E_P P).indicator (fun _ ↦ (1 : ℝ)) tr := fun P ↦ by
      by_cases h : tr ∈ E_P P
      · rw [Set.indicator_of_mem h]; exact zero_le_one
      · rw [Set.indicator_of_notMem h]
    by_cases htr : tr ∈ E_tot
    · rw [Set.indicator_of_mem htr]
      obtain ⟨k₀, hk_rest⟩ := Set.mem_iUnion.mp htr
      obtain ⟨hk₀, hP_union⟩ := Set.mem_iUnion.mp hk_rest
      obtain ⟨P₀, hP_rest⟩ := Set.mem_iUnion.mp hP_union
      obtain ⟨hP₀, htrP₀⟩ := Set.mem_iUnion.mp hP_rest
      have h1 : (1 : ℝ) ≤ (E_P P₀).indicator (fun _ ↦ (1 : ℝ)) tr := by
        rw [Set.indicator_of_mem htrP₀]
      have h2 : (E_P P₀).indicator (fun _ ↦ (1 : ℝ)) tr ≤
          ∑ P ∈ stepConnectedPocketsOfSize Ω_seed K_step k₀,
            (E_P P).indicator (fun _ ↦ (1 : ℝ)) tr :=
        Finset.single_le_sum (fun P _ ↦ hind_nn P) hP₀
      have h3 : (∑ P ∈ stepConnectedPocketsOfSize Ω_seed K_step k₀,
            (E_P P).indicator (fun _ ↦ (1 : ℝ)) tr) ≤
          ∑ k ∈ Finset.Icc k_min N_max,
            ∑ P ∈ stepConnectedPocketsOfSize Ω_seed K_step k,
              (E_P P).indicator (fun _ ↦ (1 : ℝ)) tr :=
        Finset.single_le_sum
          (fun k _ ↦ Finset.sum_nonneg fun P _ ↦ hind_nn P) hk₀
      exact h1.trans (h2.trans h3)
    · rw [Set.indicator_of_notMem htr]
      exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun P _ ↦ hind_nn P
  have hB_c : Continuous (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) :=
    (continuous_iterTowerKerProd G hs_cont aSeq Nc 1).mul
      ((continuous_wilsonBoltzmann4D G hs_cont β₀).comp (continuous_towerTopConfig 1))
  have : IsProbabilityMeasure (towerHaar4D G Nc 1) := instIsProbTowerHaar4D G Nc 1
  have hint_ind : ∀ {A : Set (ScaleTower4D G Nc 1)}, MeasurableSet A →
      Integrable (fun tr : ScaleTower4D G Nc 1 ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr * A.indicator (fun _ ↦ (1 : ℝ)) tr)
        (towerHaar4D G Nc 1) := fun {A} hA ↦ by
    have heq : (fun tr : ScaleTower4D G Nc 1 ↦
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr * A.indicator (fun _ ↦ (1 : ℝ)) tr) =
        A.indicator (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) := by
      funext tr
      by_cases h : tr ∈ A
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact (hB_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hA
  have hZ_pos : 0 < ∫ tr : ScaleTower4D G Nc 1,
      iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr ∂(towerHaar4D G Nc 1) := by
    rw [iterTowerBoltzmann4D_partition_eq G hs_cont aSeq β₀ Nc 1]
    exact wilsonPartition4D_pos G hs_cont β₀ Nf
  have hle_sum : iterTowerExpect4D G s aSeq β₀ Nc 1
        (E_tot.indicator fun _ ↦ (1 : ℝ)) ≤
      ∑ k ∈ Finset.Icc k_min N_max,
        ∑ P ∈ stepConnectedPocketsOfSize Ω_seed K_step k,
          iterTowerExpect4D G s aSeq β₀ Nc 1 ((E_P P).indicator fun _ ↦ (1 : ℝ)) := by
    unfold iterTowerExpect4D
    simp_rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    have hint_k : ∀ k ∈ Finset.Icc k_min N_max,
        Integrable (fun tr : ScaleTower4D G Nc 1 ↦
          ∑ P ∈ stepConnectedPocketsOfSize Ω_seed K_step k,
            iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr *
              (E_P P).indicator (fun _ ↦ (1 : ℝ)) tr)
          (towerHaar4D G Nc 1) := fun k _ ↦
      MeasureTheory.integrable_finsetSum _ fun P _ ↦ hint_ind (hEP_m P)
    have hmono := MeasureTheory.integral_mono (hint_ind hEtot_m)
      (MeasureTheory.integrable_finsetSum _ hint_k) fun tr ↦ by
        have hB_nn : 0 ≤ iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr :=
          (mul_pos (iterTowerKerProd_pos G hs_cont aSeq Nc 1 tr) (Real.exp_pos _)).le
        have hm := mul_le_mul_of_nonneg_left (hpt tr) hB_nn
        simpa only [Finset.mul_sum] using hm
    refine hmono.trans_eq ?_
    rw [MeasureTheory.integral_finsetSum _ hint_k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact MeasureTheory.integral_finsetSum _ fun P _ ↦ hint_ind (hEP_m P)
  let p_bad : ℝ := C_bad * Real.exp (-c_bad * β₀)
  let D8 : ℝ := (((2 * K_step + 1) ^ 8 : ℕ) : ℝ)
  let q : ℝ := D8 * p_bad
  have hp_nn : 0 ≤ p_bad := by dsimp [p_bad]; positivity
  have hq_nn : 0 ≤ q := by dsimp [q, D8]; positivity
  have hterm_le : ∀ k ∈ Finset.Icc k_min N_max,
      (∑ P ∈ stepConnectedPocketsOfSize Ω_seed K_step k,
        iterTowerExpect4D G s aSeq β₀ Nc 1 ((E_P P).indicator fun _ ↦ (1 : ℝ))) ≤
      (Ω_seed.card : ℝ) * q ^ k := fun k hk ↦ by
    have hk1 : 1 ≤ k := le_trans hk_min (Finset.mem_Icc.mp hk).1
    have hP_le : ∀ P ∈ stepConnectedPocketsOfSize Ω_seed K_step k,
        iterTowerExpect4D G s aSeq β₀ Nc 1 ((E_P P).indicator fun _ ↦ (1 : ℝ)) ≤
          p_bad ^ k := fun P hP ↦ by
      have hcardP : P.card = k := (Finset.mem_filter.mp hP).2.1
      have hbd := h869 Nc n' hn' hβ1 P
      rwa [hcardP] at hbd
    have hsum1 : (∑ P ∈ stepConnectedPocketsOfSize Ω_seed K_step k,
          iterTowerExpect4D G s aSeq β₀ Nc 1 ((E_P P).indicator fun _ ↦ (1 : ℝ))) ≤
        ((stepConnectedPocketsOfSize Ω_seed K_step k).card : ℝ) * p_bad ^ k := by
      refine (Finset.sum_le_sum hP_le).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((stepConnectedPocketsOfSize Ω_seed K_step k).card : ℝ) ≤
        (Ω_seed.card : ℝ) * D8 ^ k := by
      have hnat := (card_stepConnectedPocketsOfSize_le Ω_seed K_step hk1).2
      dsimp only [D8]
      exact_mod_cast hnat
    refine hsum1.trans ?_
    have hm := mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hp_nn k)
    refine hm.trans_eq ?_
    dsimp only [q]
    rw [mul_assoc, ← mul_pow]
  refine hle_sum.trans ((Finset.sum_le_sum hterm_le).trans ?_)
  rw [← Finset.mul_sum]
  have hgeom := geom_finset_Icc_le_two_mul hq_nn hq_half k_min N_max
  have hm := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg Ω_seed.card)
  dsimp only [q, D8, p_bad] at hm
  linarith

/-!
## Section 3 (`CBPS3`): `siteInfDist ≤ 7` Spanning Bad-Pocket vs `3`-Block-Buffer Clean Separating
   Shell Cut-Set Duality Across `[R, 2 * R]`
-/

/-- Existence of a single `IsStepConnected4D 7` bad-cell pocket `P ⊆ B_0` meeting both the inner
    collar `{ b | siteInfDist z₀ b ≤ R + 4 }` and the outer collar
    `{ b | 2 * R - 3 ≤ siteInfDist z₀ b }`. -/
def HasSpanningBadPocket4D {Nc : Fin 4 → ℕ}
    (z₀ : Site4D Nc) (R : ℕ) (B_0 : Finset (Site4D Nc)) : Prop :=
  ∃ P : Finset (Site4D Nc),
    P ⊆ B_0 ∧ IsStepConnected4D 7 P ∧
    (∃ b₁ ∈ P, siteInfDist z₀ b₁ ≤ R + 4) ∧
    (∃ b₂ ∈ P, 2 * R - 3 ≤ siteInfDist z₀ b₂)

open Classical in
/-- Hull of sites reachable from `{ z | siteInfDist z₀ z ≤ R }` by `IsStepWalk4D 1` walks whose
    post-start vertices lie inside the `3`-block buffer `regCollarBlocks Nc 3 B_0`. -/
def bufferReachable4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (R : ℕ) (B_0 : Finset (Site4D Nc)) : Finset (Site4D Nc) :=
  Finset.univ.filter fun w ↦
    ∃ (γ : List (Site4D Nc)) (hne : γ ≠ []),
      IsStepWalk4D 1 γ ∧
      siteInfDist z₀ (γ.head hne) ≤ R ∧
      γ.getLast hne = w ∧
      ∀ u ∈ γ.tail, u ∈ regCollarBlocks Nc 3 B_0

open Classical in
/-- Outer `siteInfDist ≤ 1` boundary shell of `bufferReachable4D z₀ R B_0`. -/
def separatingCleanBufferShell4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (R : ℕ) (B_0 : Finset (Site4D Nc)) : Finset (Site4D Nc) :=
  Finset.univ.filter fun w ↦
    w ∉ bufferReachable4D z₀ R B_0 ∧
    ∃ u ∈ bufferReachable4D z₀ R B_0, siteInfDist u w ≤ 1

section BufferDualityHelpers

private lemma isStepWalk4D_append_one {Nc : Fin 4 → ℕ} {K : ℕ} :
    ∀ (γ : List (Site4D Nc)) (hne : γ ≠ []) {w : Site4D Nc},
      IsStepWalk4D K γ → siteInfDist (γ.getLast hne) w ≤ K →
      IsStepWalk4D K (γ ++ [w])
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, _, hstep => ⟨hstep, trivial⟩
  | _ :: b :: xs, _, _, ⟨hab, htail⟩, hstep =>
      ⟨hab, isStepWalk4D_append_one (b :: xs) (List.cons_ne_nil b xs) htail hstep⟩

private lemma isStepWalk4D_sublist_connect {Nc : Fin 4 → ℕ} {K : ℕ} :
    ∀ (γ : List (Site4D Nc)), IsStepWalk4D K γ →
      ∀ x ∈ γ, ∀ y ∈ γ, ∃ (η : List (Site4D Nc)) (hne : η ≠ []),
        IsStepWalk4D K η ∧ (∀ u ∈ η, u ∈ γ) ∧ η.head hne = x ∧ η.getLast hne = y
  | [], _, _, hx, _, _ => nomatch hx
  | [a], _, x, hx, y, hy => by
      have hx_eq : x = a := List.mem_singleton.mp hx
      have hy_eq : y = a := List.mem_singleton.mp hy
      rw [hx_eq, hy_eq]
      exact ⟨[a], List.cons_ne_nil a [], trivial, fun _ hu ↦ hu, rfl, rfl⟩
  | a :: b :: xs, ⟨hab, htail⟩, x, hx, y, hy => by
      have hba : siteInfDist b a ≤ K := by rwa [siteInfDist_symm]
      have hrec := isStepWalk4D_sublist_connect (b :: xs) htail
      rcases List.mem_cons.mp hx with hxa | hx_t
      · rw [hxa]
        rcases List.mem_cons.mp hy with hya | hy_t
        · rw [hya]
          exact ⟨[a], List.cons_ne_nil a [], trivial,
            fun _ hu ↦ List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hu)), rfl, rfl⟩
        · obtain ⟨η, hne, hw, hsub, hhd, hlst⟩ :=
            hrec b List.mem_cons_self y hy_t
          refine ⟨a :: η, List.cons_ne_nil a η, ?_, ?_, rfl, ?_⟩
          · cases hη : η with
            | nil => exact absurd hη hne
            | cons c cs =>
                have hc : c = b := by
                  have hh : η.head hne = c := by simp [hη]
                  exact hh.symm.trans hhd
                rw [hη] at hw; subst hc; exact ⟨hab, hw⟩
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsub u hu')
          · simp [List.getLast_cons hne, hlst]
      · rcases List.mem_cons.mp hy with rfl | hy_t
        · obtain ⟨η, hne, hw, hsub, hhd, hlst⟩ :=
            hrec x hx_t b List.mem_cons_self
          have hne_app : η ++ [y] ≠ [] := List.append_ne_nil_of_left_ne_nil hne [y]
          refine ⟨η ++ [y], hne_app,
            isStepWalk4D_append_one η hne hw (by rw [hlst]; exact hba), ?_, ?_, ?_⟩
          · intro u hu
            rcases List.mem_append.mp hu with hu1 | hu2
            · exact List.mem_cons_of_mem y (hsub u hu1)
            · rcases List.mem_singleton.mp hu2 with rfl
              exact List.mem_cons_self
          · cases η with
            | nil => exact absurd rfl hne
            | cons c cs => exact hhd
          · simp
        · obtain ⟨η, hne, hw, hsub, hhd, hlst⟩ := hrec x hx_t y hy_t
          exact ⟨η, hne, hw, fun u hu ↦ List.mem_cons_of_mem a (hsub u hu), hhd, hlst⟩

private lemma isStepConnected4D_toFinset_of_walk {Nc : Fin 4 → ℕ} {K : ℕ}
    {γ : List (Site4D Nc)} (hw : IsStepWalk4D K γ) :
    IsStepConnected4D K γ.toFinset := by
  classical
  intro x hx y hy
  obtain ⟨η, hne, hw_η, hsub, hhd, hlst⟩ :=
    isStepWalk4D_sublist_connect γ hw x (List.mem_toFinset.mp hx)
      y (List.mem_toFinset.mp hy)
  exact ⟨η, hne, hw_η, fun u hu ↦ List.mem_toFinset.mpr (hsub u hu), hhd, hlst⟩

private lemma map_witness_isStepWalk7 {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {B_0 : Finset (Site4D Nc)}
    (wit : Site4D Nc → Site4D Nc)
    (hwit : ∀ z ∈ regCollarBlocks Nc 3 B_0, siteInfDist z (wit z) ≤ 3) :
    ∀ (δ : List (Site4D Nc)),
      IsStepWalk4D 1 δ → (∀ z ∈ δ, z ∈ regCollarBlocks Nc 3 B_0) →
      IsStepWalk4D 7 (δ.map wit)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: xs, ⟨hab, htail⟩, hmem => by
      have ha : siteInfDist a (wit a) ≤ 3 :=
        hwit a (hmem a List.mem_cons_self)
      have hb : siteInfDist b (wit b) ≤ 3 :=
        hwit b (hmem b (List.mem_cons_of_mem a List.mem_cons_self))
      have hd : siteInfDist (wit a) (wit b) ≤ 7 := by
        have h1 := siteInfDist_triangle (wit a) a (wit b)
        have h2 := siteInfDist_triangle a b (wit b)
        rw [siteInfDist_symm (wit a) a] at h1
        omega
      exact ⟨hd, map_witness_isStepWalk7 wit hwit (b :: xs) htail
        (fun z hz ↦ hmem z (List.mem_cons_of_mem a hz))⟩

private lemma isStepWalk4D_of_append_right {Nc : Fin 4 → ℕ} {K : ℕ}
    {r : List (Site4D Nc)} (hr : r ≠ []) :
    ∀ (q : List (Site4D Nc)), IsStepWalk4D K (q ++ r) → IsStepWalk4D K r
  | [], h => h
  | [c], h => by
      cases r with
      | nil => exact absurd rfl hr
      | cons d ds => exact h.2
  | c :: d :: cs, h => isStepWalk4D_of_append_right hr (d :: cs) h.2

private lemma getLast_append_right_of_ne_nil {α : Type*}
    {r : List α} (hr : r ≠ []) :
    ∀ (q : List α) (hqr : q ++ r ≠ []), (q ++ r).getLast hqr = r.getLast hr
  | [], _ => rfl
  | c :: cs, _ => by
      have hcs_r : cs ++ r ≠ [] := List.append_ne_nil_of_right_ne_nil cs hr
      simp only [List.cons_append, List.getLast_cons hcs_r]
      exact getLast_append_right_of_ne_nil hr cs hcs_r

private lemma exists_nodup_stepWalk {Nc : Fin 4 → ℕ} {K : ℕ} :
    ∀ (n : ℕ) (γ : List (Site4D Nc)) (hne : γ ≠ []),
      γ.length ≤ n → IsStepWalk4D K γ →
      ∃ (η : List (Site4D Nc)) (hne' : η ≠ []),
        η.Nodup ∧ IsStepWalk4D K η ∧ (∀ u ∈ η, u ∈ γ) ∧
        η.head hne' = γ.head hne ∧ η.getLast hne' = γ.getLast hne
  | 0, γ, hne, hlen, _ =>
      absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)) hne
  | n + 1, γ, hne, hlen, hwalk => by
      cases γ with
      | nil => exact absurd rfl hne
      | cons a xs =>
          by_cases ha : a ∈ xs
          · obtain ⟨pre, suf, hxs_eq⟩ := List.append_of_mem ha
            let γ' := a :: suf
            have hne' : γ' ≠ [] := List.cons_ne_nil a suf
            have hlen' : γ'.length ≤ n := by
              have h1 : (a :: xs).length = pre.length + 1 + suf.length + 1 := by
                rw [hxs_eq]; simp [List.length_append]; omega
              simp only [γ', List.length_cons]; omega
            have hw' : IsStepWalk4D K γ' := by
              have happ : (a :: pre) ++ (a :: suf) = a :: xs := by
                simp [hxs_eq]
              exact isStepWalk4D_of_append_right hne' (a :: pre) (by rwa [happ])
            have hsub' : ∀ u ∈ γ', u ∈ a :: xs := fun u hu ↦ by
              rcases List.mem_cons.mp hu with rfl | hus
              · exact List.mem_cons_self
              · refine List.mem_cons_of_mem a ?_
                rw [hxs_eq]
                exact List.mem_append_right _ (List.mem_cons_of_mem a hus)
            obtain ⟨η, hne_η, hnd, hw_η, hm_η, hhd_η, hlst_η⟩ :=
              exists_nodup_stepWalk n γ' hne' hlen' hw'
            have hlast_eq : γ'.getLast hne' = (a :: xs).getLast hne := by
              have hne_xs : xs ≠ [] := by
                intro h; rw [h] at ha; nomatch ha
              rw [List.getLast_cons hne_xs]
              subst hxs_eq
              exact (getLast_append_right_of_ne_nil hne' pre hne_xs).symm
            exact ⟨η, hne_η, hnd, hw_η, fun u hu ↦ hsub' u (hm_η u hu),
              hhd_η, hlst_η.trans hlast_eq⟩
          · cases xs with
            | nil =>
                exact ⟨[a], List.cons_ne_nil a [], List.nodup_singleton a,
                  trivial, fun _ hu ↦ hu, rfl, rfl⟩
            | cons b ys =>
                obtain ⟨hab, htail⟩ := hwalk
                have hlen_t : (b :: ys).length ≤ n := by simp at hlen ⊢; omega
                obtain ⟨η, hne_η, hnd, hw_η, hm_η, hhd_η, hlst_η⟩ :=
                  exists_nodup_stepWalk n (b :: ys) (List.cons_ne_nil b ys) hlen_t htail
                have ha_not_η : a ∉ η := fun h ↦ ha (hm_η a h)
                have hw_cons : IsStepWalk4D K (a :: η) := by
                  cases hη : η with
                  | nil => exact absurd hη hne_η
                  | cons c cs =>
                      have hc : c = b := by
                        have hh : η.head hne_η = c := by simp [hη]
                        exact hh.symm.trans hhd_η
                      rw [hη] at hw_η; subst hc; exact ⟨hab, hw_η⟩
                refine ⟨a :: η, List.cons_ne_nil a η,
                  List.nodup_cons.mpr ⟨ha_not_η, hnd⟩, hw_cons, ?_, rfl, ?_⟩
                · intro u hu
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem a (hm_η u hu')
                · simp [List.getLast_cons hne_η, hlst_η]

private lemma isStepWalk4D_dist_le_mul_pred {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {K : ℕ} :
    ∀ (γ : List (Site4D Nc)) (hne : γ ≠ []),
      IsStepWalk4D K γ →
      siteInfDist (γ.head hne) (γ.getLast hne) ≤ K * (γ.length - 1)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by simp [siteInfDist_self]
  | a :: b :: xs, _, ⟨hab, htail⟩ => by
      have hne_t : b :: xs ≠ [] := List.cons_ne_nil b xs
      have hrec := isStepWalk4D_dist_le_mul_pred (b :: xs) hne_t htail
      have htri := siteInfDist_triangle a b ((b :: xs).getLast hne_t)
      simp only [List.head_cons, List.getLast_cons hne_t, List.length_cons,
        Nat.add_sub_cancel] at hrec ⊢
      rw [Nat.mul_add, Nat.mul_one]
      omega

private lemma spanning_pocket_card_ge {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {z₀ : Site4D Nc} {R : ℕ} (hR : 7 ≤ R) {P : Finset (Site4D Nc)}
    (hconn : IsStepConnected4D 7 P)
    {b₁ b₂ : Site4D Nc} (hb₁ : b₁ ∈ P) (hd₁ : siteInfDist z₀ b₁ ≤ R + 4)
    (hb₂ : b₂ ∈ P) (hd₂ : 2 * R - 3 ≤ siteInfDist z₀ b₂) :
    (R - 7) / 7 + 1 ≤ P.card := by
  classical
  obtain ⟨γ, hne, hw, hsubP, hhd, hlst⟩ := hconn b₁ hb₁ b₂ hb₂
  obtain ⟨η, hne', hnd, hw', hsubγ, hhd', hlst'⟩ :=
    exists_nodup_stepWalk γ.length γ hne le_rfl hw
  have hlen_pos : 1 ≤ η.length := List.length_pos_iff.mpr hne'
  have hlen_le_card : η.length ≤ P.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card fun u hu ↦ hsubP u (hsubγ u (List.mem_toFinset.mp hu))
  have hdist12 : siteInfDist b₁ b₂ ≤ 7 * (η.length - 1) := by
    have hd := isStepWalk4D_dist_le_mul_pred η hne' hw'
    rwa [hhd'.trans hhd, hlst'.trans hlst] at hd
  have htri := siteInfDist_triangle z₀ b₁ b₂
  omega

end BufferDualityHelpers

/-- **`CBPS3a` (`separatingCleanBufferShell_collar_and_cutset_of_no_spanningPocket`).**
    Deterministic `3`-block-buffer separating clean shell cut-set duality across `[R, 2 * R]`:
    for any `4D` box `Nc`, center `z₀`, radius `7 ≤ R`, and bad-cell set `B_0` with
    `¬ HasSpanningBadPocket4D z₀ R B_0`:
    1. Every cell `w ∈ separatingCleanBufferShell4D z₀ R B_0` lies in
       `Finset.univ \ regCollarBlocks Nc 3 B_0` (so `regCollarBlocks Nc 3 {w} ∩ B_0 = ∅` and
       Root 852's `polymerBufferComplement_satisfies_collar_hyp` applies on
       `Finset.univ \ regCollarBlocks Nc 3 B_0` containing `separatingCleanBufferShell4D`) and
       satisfies `R < siteInfDist z₀ w ∧ siteInfDist z₀ w ≤ 2 * R`;
    2. Every `IsStepWalk4D 1` path `γ` from `siteInfDist z₀ (γ.head hne) ≤ R` to
       `2 * R ≤ siteInfDist z₀ (γ.getLast hne)` hits `separatingCleanBufferShell4D z₀ R B_0`.
-/
theorem separatingCleanBufferShell_collar_and_cutset_of_no_spanningPocket
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) {R : ℕ} (hR : 7 ≤ R) (B_0 : Finset (Site4D Nc))
    (hno_span : ¬ HasSpanningBadPocket4D z₀ R B_0) :
    (∀ w ∈ separatingCleanBufferShell4D z₀ R B_0,
      w ∈ Finset.univ \ regCollarBlocks Nc 3 B_0 ∧
      (∀ b ∈ regCollarBlocks Nc 3 {w}, b ∉ B_0) ∧
      R < siteInfDist z₀ w ∧ siteInfDist z₀ w ≤ 2 * R) ∧
    (∀ (γ : List (Site4D Nc)) (hne : γ ≠ []),
      IsStepWalk4D 1 γ →
      siteInfDist z₀ (γ.head hne) ≤ R →
      2 * R ≤ siteInfDist z₀ (γ.getLast hne) →
      ∃ w ∈ γ, w ∈ separatingCleanBufferShell4D z₀ R B_0) := by
  classical
  let Buf := regCollarBlocks Nc 3 B_0
  let Reach := bufferReachable4D z₀ R B_0
  have hball_sub : ∀ z : Site4D Nc, siteInfDist z₀ z ≤ R → z ∈ Reach := fun z hz ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, [z], List.cons_ne_nil z [],
      trivial, hz, rfl, fun _ hu ↦ by simp at hu⟩
  have hreach_step : ∀ {u w : Site4D Nc},
      u ∈ Reach → w ∈ Buf → siteInfDist u w ≤ 1 → w ∈ Reach := by
    intro u w hu hw hstep
    obtain ⟨_, γ, hne, hwalk, hhd, hlst, htail⟩ := Finset.mem_filter.mp hu
    have hne' : γ ++ [w] ≠ [] := List.append_ne_nil_of_left_ne_nil hne [w]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, γ ++ [w], hne',
      isStepWalk4D_append_one γ hne hwalk (by rwa [hlst]), ?_, by simp, ?_⟩
    · cases γ with
      | nil => exact absurd rfl hne
      | cons a xs => simpa using hhd
    · cases γ with
      | nil => exact absurd rfl hne
      | cons a xs =>
          intro v hv
          simp only [List.cons_append, List.tail_cons, List.mem_append,
            List.mem_singleton] at hv
          rcases hv with hv1 | rfl
          · exact htail v hv1
          · exact hw
  have hreach_lt_2R : ∀ u ∈ Reach, siteInfDist z₀ u < 2 * R := by
    intro u hu
    by_contra hge
    have h2R : 2 * R ≤ siteInfDist z₀ u := by omega
    obtain ⟨_, γ, hne, hwalk, hhd, hlst, htail⟩ := Finset.mem_filter.mp hu
    cases γ with
    | nil => exact absurd rfl hne
    | cons a xs =>
        cases xs with
        | nil =>
            simp only [List.head_cons, List.getLast_singleton] at hhd hlst
            subst hlst; omega
        | cons z₁ ys =>
            obtain ⟨haz₁, hwalk_t⟩ := hwalk
            have hmem_t : ∀ z ∈ (z₁ :: ys), z ∈ Buf := fun z hz ↦ htail z hz
            have hwit_ex : ∀ z : Site4D Nc, z ∈ Buf →
                ∃ b ∈ B_0, siteInfDist z b ≤ 3 := fun z hz ↦ by
              obtain ⟨_, b, hb, hdb⟩ := Finset.mem_filter.mp hz
              exact ⟨b, hb, hdb⟩
            let wit : Site4D Nc → Site4D Nc := fun z ↦
              if hz : z ∈ Buf then Classical.choose (hwit_ex z hz) else z
            have hwit_B0 : ∀ z ∈ Buf, wit z ∈ B_0 := fun z hz ↦ by
              dsimp only [wit]; simp only [hz, ↓reduceDIte]
              exact (Classical.choose_spec (hwit_ex z hz)).1
            have hwit_d : ∀ z ∈ Buf, siteInfDist z (wit z) ≤ 3 := fun z hz ↦ by
              dsimp only [wit]; simp only [hz, ↓reduceDIte]
              exact (Classical.choose_spec (hwit_ex z hz)).2
            let δ_b := (z₁ :: ys).map wit
            have hwalk7 : IsStepWalk4D 7 δ_b :=
              map_witness_isStepWalk7 wit hwit_d (z₁ :: ys) hwalk_t hmem_t
            let P := δ_b.toFinset
            have hP_sub : P ⊆ B_0 := fun b hb ↦ by
              obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
              exact hwit_B0 z (hmem_t z hz)
            have hP_conn : IsStepConnected4D 7 P := isStepConnected4D_toFinset_of_walk hwalk7
            have hz₁_buf : z₁ ∈ Buf := hmem_t z₁ List.mem_cons_self
            have hb₁_P : wit z₁ ∈ P :=
              List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)
            have hd_z₁ : siteInfDist z₀ z₁ ≤ R + 1 := by
              have ht := siteInfDist_triangle z₀ a z₁
              simp only [List.head_cons] at hhd
              omega
            have hd_b₁ : siteInfDist z₀ (wit z₁) ≤ R + 4 := by
              have ht := siteInfDist_triangle z₀ z₁ (wit z₁)
              have hw1 := hwit_d z₁ hz₁_buf
              omega
            let z_last := (z₁ :: ys).getLast (List.cons_ne_nil z₁ ys)
            have hzl_eq : z_last = u := by
              have hl : (a :: z₁ :: ys).getLast hne = z_last :=
                List.getLast_cons (List.cons_ne_nil z₁ ys)
              exact hl.symm.trans hlst
            have hzl_mem : z_last ∈ z₁ :: ys := List.getLast_mem (List.cons_ne_nil z₁ ys)
            have hzl_buf : z_last ∈ Buf := hmem_t z_last hzl_mem
            have hb₂_P : wit z_last ∈ P :=
              List.mem_toFinset.mpr (List.mem_map_of_mem hzl_mem)
            have hd_b₂ : 2 * R - 3 ≤ siteInfDist z₀ (wit z_last) := by
              have ht := siteInfDist_triangle z₀ (wit z_last) z_last
              rw [siteInfDist_symm (wit z_last) z_last] at ht
              have hw2 := hwit_d z_last hzl_buf
              have hzl_2R : 2 * R ≤ siteInfDist z₀ z_last := by rwa [hzl_eq]
              omega
            exact hno_span ⟨P, hP_sub, hP_conn,
              ⟨wit z₁, hb₁_P, hd_b₁⟩, ⟨wit z_last, hb₂_P, hd_b₂⟩⟩
  refine ⟨fun w hw ↦ ?_, fun γ hne hwalk hhd hlst ↦ ?_⟩
  · obtain ⟨_, hw_not_reach, u, hu_reach, huw⟩ := Finset.mem_filter.mp hw
    have hw_not_buf : w ∉ Buf := fun hw_buf ↦ hw_not_reach (hreach_step hu_reach hw_buf huw)
    have hw_sdiff : w ∈ Finset.univ \ Buf :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_not_buf⟩
    have hcol_clean : ∀ b ∈ regCollarBlocks Nc 3 {w}, b ∉ B_0 := by
      intro b hb hb0
      obtain ⟨_, w', hw', hbw'⟩ := Finset.mem_filter.mp hb
      have hw_eq : w' = w := Finset.mem_singleton.mp hw'
      rw [hw_eq] at hbw'
      refine hw_not_buf (Finset.mem_filter.mpr ⟨Finset.mem_univ w, b, hb0, ?_⟩)
      rwa [siteInfDist_symm]
    have hgt_R : R < siteInfDist z₀ w := by
      by_contra hle
      exact hw_not_reach (hball_sub w (by omega))
    have hle_2R : siteInfDist z₀ w ≤ 2 * R := by
      have ht := siteInfDist_triangle z₀ u w
      have hu_lt := hreach_lt_2R u hu_reach
      omega
    exact ⟨hw_sdiff, hcol_clean, hgt_R, hle_2R⟩
  · have hhd_in : γ.head hne ∈ Reach := hball_sub _ hhd
    have hlst_out : γ.getLast hne ∉ Reach := fun h_in ↦ by
      have hlt := hreach_lt_2R _ h_in
      omega
    obtain ⟨v, hv_in, w, hw_γ, hw_out, hvw⟩ :=
      exists_boundary_step_on_walk (P := γ.toFinset) (S := Reach) γ hne hwalk
        (fun x hx ↦ List.mem_toFinset.mpr hx) hhd_in hlst_out
    exact ⟨w, List.mem_toFinset.mp hw_γ,
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_out, v, hv_in, hvw⟩⟩

open Classical in
/-- **`CBPS3b` (`iterTowerExpect4D_hasSpanningBadPocket_le`).**
    Torus-volume-free exponential `iterTowerExpect4D` bound on spanning bad-cell pockets across
    `[R + 4, 2 * R - 3]`: for every compact connected simple Lie group `(G, L)`, `0 < a_ker`,
    `0 < δ_f, δ_w` with `512 * δ_f ≤ δ_w`, there exist `C_bad, c_bad > 0`
    (free of `Nc`, `z₀`, `R`, and `β₀`) such that on every even-side coarse box
    `Nc μ = 2 * n' μ`, for every `1 ≤ β₀` with
    `((15 ^ 8 : ℕ) : ℝ) * (C_bad * Real.exp (-c_bad * β₀)) ≤ 1 / 2`,
    every `z₀ : Site4D Nc`, and every `7 ≤ R`:
    `iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
      ({ tr | HasSpanningBadPocket4D z₀ R
        (Finset.univ.filter fun z ↦ tr ∈ cellBadStepEvent L (fun _ ↦ rfl) δ_f δ_w z)
       }.indicator 1) ≤
      2 * ((2 * (R + 4) + 1) ^ 4 : ℝ) *
        (((15 ^ 8 : ℕ) : ℝ) * (C_bad * Real.exp (-c_bad * β₀))) ^ ((R - 7) / 7 + 1)`. -/
theorem iterTowerExpect4D_hasSpanningBadPocket_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_bad c_bad : ℝ, 0 < C_bad ∧ 0 < c_bad ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n' : Fin 4 → ℕ),
        (∀ μ, Nc μ = 2 * n' μ) →
        ∀ {β₀ : ℝ}, 1 ≤ β₀ →
          (((15 ^ 8 : ℕ) : ℝ) * (C_bad * Real.exp (-c_bad * β₀))) ≤ 1 / 2 →
        ∀ (z₀ : Site4D Nc) {R : ℕ}, 7 ≤ R →
          let E_span : Set (ScaleTower4D G Nc 1) :=
            { tr | HasSpanningBadPocket4D z₀ R
              (Finset.univ.filter fun z ↦
                tr ∈ cellBadStepEvent L (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) δ_f δ_w z) }
          MeasurableSet E_span ∧
          iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
              (E_span.indicator fun _ ↦ (1 : ℝ)) ≤
            2 * (((2 * (R + 4) + 1) ^ 4 : ℕ) : ℝ) *
              (((15 ^ 8 : ℕ) : ℝ) *
                (C_bad * Real.exp (-c_bad * β₀))) ^ ((R - 7) / 7 + 1) := by
  obtain ⟨C_bad, c_bad, hCb_pos, hcb_pos, hCBPS2⟩ :=
    iterTowerExpect4D_exists_connectedBadPocket_ge_le L ha hδf hδw h512
  refine ⟨C_bad, c_bad, hCb_pos, hcb_pos,
    fun Nc _ n' hn' {β₀} hβ1 hq15 z₀ {R} hR ↦ ?_⟩
  let Nf := scaleBox4D 1 Nc
  have hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ := fun _ ↦ rfl
  let s := L.carrier.wilsonPlaq
  let aSeq : ℕ → ℝ := fun _ ↦ a_ker * β₀
  have hs_cont : Continuous s := L.carrier.continuous_wilsonPlaq
  intro E_span
  let Ω_in := siteInfBall Nc (R + 4) z₀
  let k_min : ℕ := (R - 7) / 7 + 1
  have hk_min : 1 ≤ k_min := by dsimp [k_min]; omega
  let SpanPockets : Finset (Finset (Site4D Nc)) :=
    Finset.univ.filter fun P ↦
      IsStepConnected4D 7 P ∧
      (∃ b₁ ∈ P, siteInfDist z₀ b₁ ≤ R + 4) ∧
      (∃ b₂ ∈ P, 2 * R - 3 ≤ siteInfDist z₀ b₂)
  have hEspan_eq : E_span =
      ⋃ P ∈ SpanPockets, ⋂ z ∈ P, cellBadStepEvent L hNf δ_f δ_w z := by
    ext tr
    simp only [E_span, Set.mem_ofPred, HasSpanningBadPocket4D, Set.mem_iUnion,
      Set.mem_iInter]
    constructor
    · rintro ⟨P, hP_sub, hconn, hb₁, hb₂⟩
      refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P, hconn, hb₁, hb₂⟩,
        fun z hz ↦ ?_⟩
      exact (Finset.mem_filter.mp (hP_sub hz)).2
    · rintro ⟨P, hP_mem, hall⟩
      obtain ⟨_, hconn, hb₁, hb₂⟩ := Finset.mem_filter.mp hP_mem
      refine ⟨P, fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hall z hz⟩,
        hconn, hb₁, hb₂⟩
  have hEspan_m : MeasurableSet E_span := by
    rw [hEspan_eq]
    exact Finset.measurableSet_biUnion _ fun P _ ↦
      Finset.measurableSet_biInter _ fun z _ ↦ measurableSet_cellBadStepEvent L hNf δ_f δ_w z
  let E_poly := existsConnectedBadPocketEvent L δ_f δ_w Ω_in 7 k_min
  have hEpoly_m : MeasurableSet E_poly :=
    Finset.measurableSet_biUnion _ fun k _ ↦
      Finset.measurableSet_biUnion _ fun P _ ↦
        Finset.measurableSet_biInter _ fun z _ ↦ measurableSet_cellBadStepEvent L hNf δ_f δ_w z
  have hEspan_sub : E_span ⊆ E_poly := by
    intro tr htr
    rw [hEspan_eq] at htr
    obtain ⟨P, hP_rest⟩ := Set.mem_iUnion.mp htr
    obtain ⟨hP_mem, htr_P⟩ := Set.mem_iUnion.mp hP_rest
    obtain ⟨_, hconn, ⟨b₁, hb₁P, hd₁⟩, ⟨b₂, hb₂P, hd₂⟩⟩ :=
      Finset.mem_filter.mp hP_mem
    have hk_le : k_min ≤ P.card := spanning_pocket_card_ge hR hconn hb₁P hd₁ hb₂P hd₂
    have hk_max : P.card ≤ Fintype.card (Site4D Nc) := P.card_le_univ
    have hb₁_in : b₁ ∈ P ∩ Ω_in :=
      Finset.mem_inter.mpr ⟨hb₁P, Finset.mem_filter.mpr ⟨Finset.mem_univ b₁, hd₁⟩⟩
    have hP_pocket : P ∈ stepConnectedPocketsOfSize Ω_in 7 P.card :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ P, rfl, hconn, ⟨b₁, hb₁_in⟩⟩
    exact Set.mem_iUnion.mpr ⟨P.card, Set.mem_iUnion.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk_le, hk_max⟩,
        Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨hP_pocket, htr_P⟩⟩⟩⟩
  refine ⟨hEspan_m, ?_⟩
  have hB_c : Continuous (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) :=
    (continuous_iterTowerKerProd G hs_cont aSeq Nc 1).mul
      ((continuous_wilsonBoltzmann4D G hs_cont β₀).comp (continuous_towerTopConfig 1))
  have : IsProbabilityMeasure (towerHaar4D G Nc 1) := instIsProbTowerHaar4D G Nc 1
  have hint_ind : ∀ {A : Set (ScaleTower4D G Nc 1)}, MeasurableSet A →
      Integrable (fun tr : ScaleTower4D G Nc 1 ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr * A.indicator (fun _ ↦ (1 : ℝ)) tr)
        (towerHaar4D G Nc 1) := fun {A} hA ↦ by
    have heq : (fun tr : ScaleTower4D G Nc 1 ↦
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr * A.indicator (fun _ ↦ (1 : ℝ)) tr) =
        A.indicator (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) := by
      funext tr
      by_cases h : tr ∈ A
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact (hB_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hA
  have hZ_pos : 0 < ∫ tr : ScaleTower4D G Nc 1,
      iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr ∂(towerHaar4D G Nc 1) := by
    rw [iterTowerBoltzmann4D_partition_eq G hs_cont aSeq β₀ Nc 1]
    exact wilsonPartition4D_pos G hs_cont β₀ Nf
  have hmono_exp : iterTowerExpect4D G s aSeq β₀ Nc 1 (E_span.indicator fun _ ↦ (1 : ℝ)) ≤
      iterTowerExpect4D G s aSeq β₀ Nc 1 (E_poly.indicator fun _ ↦ (1 : ℝ)) := by
    unfold iterTowerExpect4D
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    refine MeasureTheory.integral_mono (hint_ind hEspan_m) (hint_ind hEpoly_m) fun tr ↦ ?_
    have hB_nn : 0 ≤ iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr :=
      (mul_pos (iterTowerKerProd_pos G hs_cont aSeq Nc 1 tr) (Real.exp_pos _)).le
    refine mul_le_mul_of_nonneg_left ?_ hB_nn
    by_cases h : tr ∈ E_span
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hEspan_sub h)]
    · rw [Set.indicator_of_notMem h]
      by_cases h2 : tr ∈ E_poly
      · rw [Set.indicator_of_mem h2]; exact zero_le_one
      · rw [Set.indicator_of_notMem h2]
  have h15_eq : (((2 * 7 + 1) ^ 8 : ℕ) : ℝ) = ((15 ^ 8 : ℕ) : ℝ) := by norm_num
  have hpoly_bd := hCBPS2 Nc n' hn' hβ1 7 (by rwa [h15_eq]) Ω_in hk_min
  rw [h15_eq] at hpoly_bd
  have hcard_Ω : (Ω_in.card : ℝ) ≤ (((2 * (R + 4) + 1) ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast card_siteInfBall_le Nc (R + 4) z₀
  refine hmono_exp.trans (hpoly_bd.trans ?_)
  have hq_pow_nn :
      0 ≤ (((15 ^ 8 : ℕ) : ℝ) * (C_bad * Real.exp (-c_bad * β₀))) ^ k_min := by
    positivity
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcard_Ω zero_le_two) hq_pow_nn
  exact hm

/-!
## Section 4 (`CBPS4`): Tower-Law Ball-Conditional Centering Bridge
-/

/-- **`CBPS4a` (`ballCondExpect_abs_le_of_abs_le`).**
    Uniform sup-norm contraction of `ballCondExpect`: if `∀ U, |Φ U| ≤ B_Φ`, then
    `|ballCondExpect G s β M ρ z Φ W| ≤ B_Φ` at every exterior configuration `W`. -/
theorem ballCondExpect_abs_le_of_abs_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M ρ : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hB : ∀ U : Link4D (cube4 M) → G, |Φ U| ≤ B_Φ)
    (W : Link4D (cube4 M) → G) :
    |ballCondExpect G s β M ρ z Φ W| ≤ B_Φ := by
  have hB_nn : 0 ≤ B_Φ := (abs_nonneg _).trans (hB (fun _ ↦ 1))
  have hprob : IsProbabilityMeasure (ballLinkHaar G M ρ z) := by
    unfold ballLinkHaar; infer_instance
  have hpatch : Continuous
      (fun u_in : Subtype (ballLinkPred M ρ z) → G ↦ patchBallLinks M ρ z u_in W) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchBallLinks
    by_cases he : ballLinkPred M ρ z e
    · simp only [he, ↓reduceDIte]
      exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M ρ z))
    · simp only [he, ↓reduceDIte]
      exact continuous_const
  have hw : Continuous (fun u_in : Subtype (ballLinkPred M ρ z) → G ↦
      wilsonBoltzmann4D s β (patchBallLinks M ρ z u_in W)) :=
    (continuous_wilsonBoltzmann4D G (N := cube4 M) hs β).comp hpatch
  have hint_w : Integrable (fun u_in : Subtype (ballLinkPred M ρ z) → G ↦
      wilsonBoltzmann4D s β (patchBallLinks M ρ z u_in W)) (ballLinkHaar G M ρ z) :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_f : Integrable (fun u_in : Subtype (ballLinkPred M ρ z) → G ↦
      wilsonBoltzmann4D s β (patchBallLinks M ρ z u_in W) *
        Φ (patchBallLinks M ρ z u_in W)) (ballLinkHaar G M ρ z) :=
    (hw.mul (hΦ.comp hpatch)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hZ_pos : 0 < ballCondPartition G s β M ρ z W :=
    ballCondPartition_pos G hs β M ρ z W
  unfold ballCondExpect
  rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
  have hnorm := MeasureTheory.norm_integral_le_integral_norm
    (f := fun u_in : Subtype (ballLinkPred M ρ z) → G ↦
      wilsonBoltzmann4D s β (patchBallLinks M ρ z u_in W) *
        Φ (patchBallLinks M ρ z u_in W))
    (μ := ballLinkHaar G M ρ z)
  rw [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  have hmono : (∫ u_in,
        ‖wilsonBoltzmann4D s β (patchBallLinks M ρ z u_in W) *
          Φ (patchBallLinks M ρ z u_in W)‖ ∂(ballLinkHaar G M ρ z)) ≤
      ∫ u_in, B_Φ * wilsonBoltzmann4D s β (patchBallLinks M ρ z u_in W)
        ∂(ballLinkHaar G M ρ z) := by
    refine MeasureTheory.integral_mono hint_f.norm (hint_w.const_mul B_Φ) fun u_in ↦ ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (wilsonBoltzmann4D_pos s β (patchBallLinks M ρ z u_in W)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _)
      (wilsonBoltzmann4D_pos s β (patchBallLinks M ρ z u_in W)).le
  refine hmono.trans_eq ?_
  rw [MeasureTheory.integral_const_mul]
  rfl

/-- **`CBPS4b` (`ballCondExpect_centered_diff_le_of_cleanEvent`).**
    Tower-law centering bridge for `ballCondExpect` on `cube4 M`: whenever `|Φ U| ≤ B_Φ`
    everywhere and `|ballCondExpect G s β M ρ z Φ W - c_ρ| ≤ ε_clean` on a measurable clean
    event `G_clean`, every `W ∈ G_clean` satisfies
    `|ballCondExpect G s β M ρ z Φ W - ymExpect4D G s β (cube4 M) Φ| ≤
      2 * ε_clean +
        2 * B_Φ * ymExpect4D G s β (cube4 M) ((G_clean)ᶜ.indicator fun _ ↦ 1)`. -/
theorem ballCondExpect_centered_diff_le_of_cleanEvent
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M ρ : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hB : ∀ U : Link4D (cube4 M) → G, |Φ U| ≤ B_Φ)
    {G_clean : Set (Link4D (cube4 M) → G)} (hG : MeasurableSet G_clean)
    {c_ρ ε_clean : ℝ}
    (hclean : ∀ W ∈ G_clean, |ballCondExpect G s β M ρ z Φ W - c_ρ| ≤ ε_clean)
    {W : Link4D (cube4 M) → G} (hW : W ∈ G_clean) :
    |ballCondExpect G s β M ρ z Φ W - ymExpect4D G s β (cube4 M) Φ| ≤
      2 * ε_clean +
        2 * B_Φ * ymExpect4D G s β (cube4 M) ((G_clean)ᶜ.indicator fun _ ↦ (1 : ℝ)) := by
  let f : (Link4D (cube4 M) → G) → ℝ := ballCondExpect G s β M ρ z Φ
  have hf_cont : Continuous f := (continuous_ballCondExpect G hs β M ρ z hΦ).2
  have hε_nn : 0 ≤ ε_clean := (abs_nonneg _).trans (hclean W hW)
  have hf_abs : ∀ W' : Link4D (cube4 M) → G, |f W'| ≤ B_Φ :=
    fun W' ↦ ballCondExpect_abs_le_of_abs_le G hs β z hΦ hB W'
  have hmean_eq : ymExpect4D G s β (cube4 M) f = ymExpect4D G s β (cube4 M) Φ :=
    ymExpect4D_ballCondExpect_eq G hs β z hΦ
  have hdiff_id : f W - ymExpect4D G s β (cube4 M) Φ =
      ymExpect4D G s β (cube4 M) (fun W' ↦ f W - f W') := by
    rw [← hmean_eq,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 M)
        continuous_const hf_cont,
      Aperanton.Peristrophe.ymExpect4D_const (G := G) (N := cube4 M) hs β (f W)]
  change |f W - ymExpect4D G s β (cube4 M) Φ| ≤ _
  rw [hdiff_id]
  have hprob : IsProbabilityMeasure (linkHaar4D G (cube4 M)) := by
    unfold linkHaar4D; infer_instance
  have hwB : Continuous (wilsonBoltzmann4D s β : (Link4D (cube4 M) → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hint_w : Integrable (wilsonBoltzmann4D s β : (Link4D (cube4 M) → G) → ℝ)
      (linkHaar4D G (cube4 M)) :=
    hwB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_diff : Integrable (fun W' : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β W' * (f W - f W')) (linkHaar4D G (cube4 M)) :=
    (hwB.mul (continuous_const.sub hf_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_bad : Integrable (fun W' : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β W' * (G_clean)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W')
      (linkHaar4D G (cube4 M)) := by
    have heq : (fun W' : Link4D (cube4 M) → G ↦
          wilsonBoltzmann4D s β W' * (G_clean)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W') =
        (G_clean)ᶜ.indicator (wilsonBoltzmann4D s β) := by
      funext W'
      by_cases h : W' ∈ (G_clean)ᶜ
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact hint_w.indicator hG.compl
  have hZ_pos : 0 < wilsonPartition4D G s β (cube4 M) :=
    wilsonPartition4D_pos G hs β (cube4 M)
  have hpt : ∀ W' : Link4D (cube4 M) → G,
      |f W - f W'| ≤
        2 * ε_clean + 2 * B_Φ * (G_clean)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W' := fun W' ↦ by
    by_cases hW' : W' ∈ G_clean
    · have hnot : W' ∉ (G_clean)ᶜ := fun hc ↦ hc hW'
      rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
      have h1 := hclean W hW
      have h2 := hclean W' hW'
      have htri : |f W - f W'| ≤ |f W - c_ρ| + |f W' - c_ρ| := by
        have heq : f W - f W' = (f W - c_ρ) - (f W' - c_ρ) := by ring
        rw [heq]; exact abs_sub _ _
      linarith
    · have hmem : W' ∈ (G_clean)ᶜ := hW'
      rw [Set.indicator_of_mem hmem, mul_one]
      have h1 := hf_abs W
      have h2 := hf_abs W'
      have htri : |f W - f W'| ≤ |f W| + |f W'| := abs_sub _ _
      linarith
  unfold ymExpect4D
  rw [abs_div, abs_of_pos hZ_pos]
  have hrhs_eq : 2 * ε_clean +
        2 * B_Φ *
          ((∫ W', wilsonBoltzmann4D s β W' *
              (G_clean)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W' ∂(linkHaar4D G (cube4 M))) /
            wilsonPartition4D G s β (cube4 M)) =
      ((2 * ε_clean) * wilsonPartition4D G s β (cube4 M) +
        (2 * B_Φ) * ∫ W', wilsonBoltzmann4D s β W' *
          (G_clean)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W' ∂(linkHaar4D G (cube4 M))) /
        wilsonPartition4D G s β (cube4 M) := by
    field_simp [hZ_pos.ne']
  rw [hrhs_eq]
  refine div_le_div_of_nonneg_right ?_ hZ_pos.le
  have hnorm := MeasureTheory.norm_integral_le_integral_norm
    (f := fun W' : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β W' * (f W - f W'))
    (μ := linkHaar4D G (cube4 M))
  rw [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  have hint_rhs : Integrable (fun W' : Link4D (cube4 M) → G ↦
      (2 * ε_clean) * wilsonBoltzmann4D s β W' +
        (2 * B_Φ) * (wilsonBoltzmann4D s β W' *
          (G_clean)ᶜ.indicator (fun _ ↦ (1 : ℝ)) W'))
      (linkHaar4D G (cube4 M)) :=
    (hint_w.const_mul (2 * ε_clean)).add (hint_bad.const_mul (2 * B_Φ))
  have hmono := MeasureTheory.integral_mono hint_diff.norm hint_rhs fun W' ↦ by
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β W')]
    have hm := mul_le_mul_of_nonneg_left (hpt W') (wilsonBoltzmann4D_pos s β W').le
    linarith
  refine hmono.trans_eq ?_
  rw [MeasureTheory.integral_add (hint_w.const_mul (2 * ε_clean))
      (hint_bad.const_mul (2 * B_Φ)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rfl

end

end Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D

