/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BondMoveDecimation4D
import Aperanton.FifteenDoublesOfABoxAndTheBarOneTenth4D
import Aperanton.SwapDefectEverySide

/-!
# Each zoom of the box stands alone
(`Aperanton.EachZoomOfTheBoxStandsAlone4D`)

One zoom of the hierarchy takes the energy `s` of a square to `log ((e ^ (4 s)) ⋆ ⋆ ⋆ ⋆)`: four
squares are laid on one, and four of the thick squares are joined to one coarse square. The library
bounds what the box of twice the side keeps before a zoom by what the box keeps after it, with a
factor or with a loss for each zoom. Taken over all zooms the product of the factors, or the sum of
the losses, has to stay small. This module shows that no product and no sum is needed. The doubling
law of the box holds for the weight of every level, so between two zooms the box can be doubled
until the factor and the loss are forgotten.

## What it proves

1. **The doubling law for every weight of positive type** (`Ways`, `totOf_eq_trace_pow`,
   `levels_of_box`, `totOf_law`, `Reached.law`, `defect_double_le`). Let the weight of a square be a
   limit, under one bound, of weights that split `f (g h⁻¹)` into finitely many products
   `f_γ (g) f_γ (h)`. If the box keeps `A < 21/200`, the box of twice the sides keeps at most
   `19/2 · A ^ 2`; and large boxes of every side keep as little as we like (`boxLaws_of_reached`,
   `Cold.dies`).
2. **A zoom keeps the weight of positive type** (`Ways.mul`, `Ways.conv`, `Reached.zoom`,
   `reached_wilson`).
3. **Each step stands alone** (`LosesLessThanATenth`, `cold_back_through_a_step`, `cold_back_iff`,
   `cold_of_each_step`, `cold_iff_each_step`). If there is a cold box after a step, there is one
   before it if and only if the step loses less than a tenth: in boxes as large as we like, the box
   of twice the side keeps at most a fixed multiple, however large, of what the box keeps after the
   step, and a number under `21/200` besides. So a row of any length carries the cold back when each
   of its steps does this alone, with numbers and sizes of its own.
4. **The same with every box named** (`cold_of_each_step_at_one_box`,
   `cold_of_each_factor_at_one_box`). If the box is doubled once more at each step, every step may
   lose `1/38`, with no sum of the losses; or it may multiply by eight, with no product of the
   factors, and the first box is at the bar `1/80` when the last one is.
5. **What the end of the row does by itself, and what it cannot do** (`late_steps_lose_little`,
   `one_step_undoes_the_cold`). In a row that is cold from some place on, the late steps lose less
   than a tenth by themselves. If its beginning is not cold, one single step undoes the cold, and no
   factor makes up for that step.
6. **The step along the dial has the same freedom** (`cold_beyond_every_bound_of_long_steps`).
7. **A group and its image have the same boxes** (`hconv_pull`, `defect_pull`).

## What it does not prove

* That a zoom loses less than a tenth. That is the open step, now for one zoom at a time.
* So no box is shown to be cold at a large setting, and `UnboundedCold` stays open.

`TheOpenStepOneZoomAtATime4D` puts the levels of the library's hierarchy into the row.

The module was entered before its probe and its forged claim were run; the list of the roots that
owe them is `hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.EachZoom4D

open Aperanton.LatticeGaugeModel4D Aperanton.FifteenDoubles4D
open Aperanton.BondMoveDecimation4D (hconv continuous_hconv hconv_conj)
open Aperanton.SwapDefectEverySide (BoxLaws boxLog boxLog_pos boxLog_of_not boxLog_swap01
  boxLog_swap12 boxLog_swap23 neZero_vec3 neZero_vec4 swapDefect4D_eq_dfc side_comparison_abstract
  log_powerSum_structure exists_dyadic_bracket)

noncomputable section

/-! ## A weight with finitely many ways -/

section Slice

/-- **A WEIGHT WITH FINITELY MANY WAYS.** `wt` is the weight of a square. For a turn that is made of
a way out `g` and a way back `h⁻¹` it is a finite sum of products `fn γ g * fn γ h`. This is all
that the transfer matrix asks of Wilson's weight, and all that is asked here. -/
structure Ways (G : Type*) [Group G] [TopologicalSpace G] where
  way : Type
  [fin : Fintype way]
  fn : way → G → ℝ
  wt : G → ℝ
  cont : ∀ γ, Continuous (fn γ)
  split : ∀ g h, wt (g * h⁻¹) = ∑ γ, fn γ g * fn γ h
  conj : ∀ h u, wt (h * u * h⁻¹) = wt u
  pos : ∀ u, 0 < wt u

attribute [instance] Ways.fin

variable {G : Type*} [Group G] [TopologicalSpace G]

lemma Ways.back (W : Ways G) (u : G) : W.wt u⁻¹ = W.wt u := by
  have h1 := W.split 1 u
  have h2 := W.split u 1
  rw [one_mul] at h1
  rw [inv_one, mul_one] at h2
  rw [h1, h2]
  exact Finset.sum_congr rfl fun γ _ ↦ mul_comm _ _

lemma Ways.cont_wt (W : Ways G) : Continuous W.wt := by
  have h : W.wt = fun u ↦ ∑ γ, W.fn γ u * W.fn γ 1 := by
    funext u
    have := W.split u 1
    rwa [inv_one, mul_one] at this
  rw [h]
  exact continuous_finsetSum _ fun γ _ ↦ (W.cont γ).mul continuous_const

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- the weight of the squares inside a slice -/
def faces {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (W : Ways G) (V : Link3D M → G) : ℝ :=
  ∏ p : Plaquette3D M, W.wt (plaquetteHolonomy3D V p)

/-- its root: one half for the step that comes in, one half for the step that goes out -/
def rootFaces {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (W : Ways G) (V : Link3D M → G) : ℝ :=
  Real.sqrt (faces W V)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_rootFaces {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (W : Ways G) :
    Continuous (rootFaces W : (Link3D M → G) → ℝ) := by
  unfold rootFaces faces
  refine Real.continuous_sqrt.comp (continuous_finsetProd _ fun p _ ↦ W.cont_wt.comp ?_)
  exact (((continuous_apply (p.1, p.2.1.1)).mul
    (continuous_apply (shiftSite3D p.1 p.2.1.1, p.2.1.2))).mul
    (continuous_apply (shiftSite3D p.1 p.2.1.2, p.2.1.1)).inv).mul
    (continuous_apply (p.1, p.2.1.2)).inv

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma rootFaces_sq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (W : Ways G) (V : Link3D M → G) :
    rootFaces W V * rootFaces W V = faces W V :=
  Real.mul_self_sqrt (Finset.prod_nonneg fun _p _ ↦ (W.pos _).le)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma rootFaces_gauge {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (W : Ways G) (g : Site3D M → G)
    (V : Link3D M → G) : rootFaces W (gauge3D g V) = rootFaces W V := by
  unfold rootFaces faces
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [plaquetteHolonomy3D_gauge3D, W.conj]

/-- a state of the slice: one way for each of its links -/
abbrev SliceWay (M : Fin 3 → ℕ) (W : Ways G) : Type := Link3D M → W.way

/-- the wave of a state -/
def feat {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (W : Ways G) (Γ : SliceWay M W)
    (V : Link3D M → G) : ℝ :=
  rootFaces W V * ∏ e : Link3D M, W.fn (Γ e) (V e)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_feat {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (W : Ways G) (Γ : SliceWay M W) :
    Continuous (feat W Γ : (Link3D M → G) → ℝ) :=
  (continuous_rootFaces W).mul
    (continuous_finsetProd _ fun e _ ↦ (W.cont (Γ e)).comp (continuous_apply e))

/-- the wave of a state, with the frames at the places turned in every way -/
def freeFeat {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (W : Ways G) (Γ : SliceWay M W)
    (V : Link3D M → G) : ℝ :=
  ∫ g : Site3D M → G, feat W Γ (gauge3D g V) ∂(siteHaar3D G M)

omit [T2Space G] in
lemma continuous_freeFeat {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (W : Ways G) (Γ : SliceWay M W) :
    Continuous (freeFeat W Γ : (Link3D M → G) → ℝ) :=
  continuous_integral_compact (siteHaar3D G M)
    (fun V g ↦ feat W Γ (gauge3D g V))
    ((continuous_feat W Γ).comp
      ((continuous_gauge3D_pair G).comp (continuous_snd.prodMk continuous_fst)))

omit [T2Space G] in
lemma freeFeat_gauge {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (W : Ways G) (Γ : SliceWay M W)
    (h : Site3D M → G) (V : Link3D M → G) :
    freeFeat W Γ (gauge3D h V) = freeFeat W Γ V := by
  unfold freeFeat
  simp_rw [← gauge3D_mul]
  let me : (Site3D M → G) ≃ᵐ (Site3D M → G) :=
    (Homeomorph.mulRight h).toMeasurableEquiv
  have hmp : MeasurePreserving me (siteHaar3D G M) (siteHaar3D G M) :=
    measurePreserving_siteHaar3D_mul_right G h
  conv_rhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  rfl

/-- **ONE STEP OF TIME**, as a matrix on the states of the slice. -/
def step (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (W : Ways G) :
    Matrix (SliceWay M W) (SliceWay M W) ℝ :=
  fun Γ Δ ↦ ∫ V : Link3D M → G, freeFeat W Γ V * freeFeat W Δ V ∂(sliceHaar3D G M)

lemma integral_feat_mul_freeFeat (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (W : Ways G)
    (Γ Δ : SliceWay M W) :
    ∫ V : Link3D M → G, feat W Γ V * freeFeat W Δ V ∂(sliceHaar3D G M) = step M W Γ Δ := by
  have hinv : ∀ h : Site3D M → G,
      (∫ V : Link3D M → G, feat W Γ V * freeFeat W Δ V ∂(sliceHaar3D G M)) =
      ∫ V : Link3D M → G, feat W Γ (gauge3D h V) * freeFeat W Δ V ∂(sliceHaar3D G M) := by
    intro h
    let me := (gaugeHomeomorph3D G (M := M) h).toMeasurableEquiv
    have hmp : MeasurePreserving me (sliceHaar3D G M) (sliceHaar3D G M) :=
      measurePreserving_gauge3D G (M := M) h
    conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change feat W Γ (gauge3D h V) * freeFeat W Δ (gauge3D h V) = _
    rw [freeFeat_gauge W Δ h V]
  have hconst_int :
      (∫ V : Link3D M → G, feat W Γ V * freeFeat W Δ V ∂(sliceHaar3D G M)) =
      ∫ h : Site3D M → G,
        (∫ V : Link3D M → G, feat W Γ (gauge3D h V) * freeFeat W Δ V ∂(sliceHaar3D G M))
        ∂(siteHaar3D G M) := by
    simp_rw [← hinv]
    simp
  rw [hconst_int]
  have hint_prod : Integrable (fun p : (Site3D M → G) × (Link3D M → G) ↦
      feat W Γ (gauge3D p.1 p.2) * freeFeat W Δ p.2)
      ((siteHaar3D G M).prod (sliceHaar3D G M)) :=
    (((continuous_feat W Γ).comp (continuous_gauge3D_pair G)).mul
      ((continuous_freeFeat W Δ).comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_integral_swap hint_prod]
  unfold step freeFeat
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only
  rw [MeasureTheory.integral_mul_const]

/-- **NO LEVEL IS NEGATIVE.** -/
lemma step_posSemidef (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (W : Ways G) :
    (step M W).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext Γ Δ
    simp only [Matrix.conjTranspose_apply, star_trivial, step]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ mul_comm _ _)
  · have hint : ∀ Γ Δ : SliceWay M W, Integrable (fun V : Link3D M → G ↦
        x Γ * (freeFeat W Γ V * freeFeat W Δ V * x Δ)) (sliceHaar3D G M) := fun Γ Δ ↦
      (continuous_const.mul (((continuous_freeFeat W Γ).mul
        (continuous_freeFeat W Δ)).mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h : star x ⬝ᵥ (step M W).mulVec x
        = ∫ V : Link3D M → G, (∑ Γ, x Γ * freeFeat W Γ V) ^ 2 ∂(sliceHaar3D G M) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, step, Finset.mul_sum]
      have e : ∀ V : Link3D M → G, (∑ Γ, x Γ * freeFeat W Γ V) ^ 2
          = ∑ Γ, ∑ Δ, x Γ * (freeFeat W Γ V * freeFeat W Δ V * x Δ) := fun V ↦ by
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun Γ _ ↦ Finset.sum_congr rfl fun Δ _ ↦ by ring
      simp_rw [e]
      rw [integral_finsetSum _ fun Γ _ ↦ integrable_finsetSum _ fun Δ _ ↦ hint Γ Δ]
      refine Finset.sum_congr rfl fun Γ _ ↦ ?_
      rw [integral_finsetSum _ fun Δ _ ↦ hint Γ Δ]
      refine Finset.sum_congr rfl fun Δ _ ↦ ?_
      rw [← integral_mul_const, ← integral_const_mul]
    rw [h]
    exact integral_nonneg fun V ↦ sq_nonneg _

end Slice

/-! ## The total of a box, for any weight of a square -/

section Totals

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- the weight of a field on places with four moves, when `f` is the weight of one square -/
def boxOf {V : Type*} [Fintype V] (f : G → ℝ) (mv : Fin 4 → V → V) (U : V × Fin 4 → G) : ℝ :=
  ∏ p : V × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, f (FifteenDoubles4D.hol mv U p.1 p.2.1.1 p.2.1.2)

/-- the total of a box, given as places with four moves, when `f` is the weight of one square -/
def totalOf {V : Type*} [Fintype V] (f : G → ℝ) (mv : Fin 4 → V → V) : ℝ :=
  ∫ U : V × Fin 4 → G, boxOf f mv U ∂(Measure.pi fun _ ↦ probHaar G)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_boxOf {V : Type*} [Fintype V] {f : G → ℝ} (hf : Continuous f)
    (mv : Fin 4 → V → V) : Continuous (boxOf f mv) := by
  unfold boxOf
  refine continuous_finsetProd Finset.univ fun p _ ↦ hf.comp ?_
  exact (((continuous_apply (p.1, p.2.1.1)).mul (continuous_apply (mv p.2.1.1 p.1, p.2.1.2))).mul
    (continuous_apply (mv p.2.1.2 p.1, p.2.1.1)).inv).mul (continuous_apply (p.1, p.2.1.2)).inv

omit [T2Space G] [SecondCountableTopology G] in
/-- The total does not know the names of the places, nor which move is called time. -/
theorem totalOf_relabel {V V' : Type*} [Fintype V] [Fintype V'] {F : G → ℝ}
    (hF : ∀ u, F u⁻¹ = F u) (mv : Fin 4 → V → V) (mv' : Fin 4 → V' → V') (f : V ≃ V')
    (σ : Equiv.Perm (Fin 4)) (h : ∀ μ x, f (mv μ x) = mv' (σ μ) (f x)) :
    totalOf F mv = totalOf F mv' := by
  let e : V × Fin 4 ≃ V' × Fin 4 := f.prodCongr σ
  let me : (V × Fin 4 → G) ≃ᵐ (V' × Fin 4 → G) := MeasurableEquiv.piCongrLeft (fun _ ↦ G) e
  have hmp : MeasurePreserving me (Measure.pi fun _ : V × Fin 4 ↦ probHaar G)
      (Measure.pi fun _ : V' × Fin 4 ↦ probHaar G) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ probHaar G) e
  have hev : ∀ (U : V × Fin 4 → G) x μ, me U (f x, σ μ) = U (x, μ) := fun U x μ ↦
    Equiv.piCongrLeft_apply_apply (fun _ ↦ G) e U (x, μ)
  have hh : ∀ (U : V × Fin 4 → G) x μ ν, FifteenDoubles4D.hol mv' (me U) (f x) (σ μ) (σ ν)
      = FifteenDoubles4D.hol mv U x μ ν := by
    intro U x μ ν
    simp only [FifteenDoubles4D.hol, ← h, hev]
  have hw : ∀ U : V × Fin 4 → G, boxOf F mv' (me U) = boxOf F mv U := by
    intro U
    unfold boxOf
    rw [← Equiv.prod_comp (f.prodCongr (permPlane4D σ))]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
    by_cases hlt : σ a < σ b
    · have he : (f.prodCongr (permPlane4D σ)) (x, ⟨(a, b), hab⟩) = (f x, ⟨(σ a, σ b), hlt⟩) := by
        simp [permPlane4D, hlt]
      rw [he]; dsimp only; rw [hh]
    · have hgt : σ b < σ a := lt_of_le_of_ne (not_lt.mp hlt)
        (fun heq ↦ (ne_of_lt hab) (σ.injective heq.symm))
      have he : (f.prodCongr (permPlane4D σ)) (x, ⟨(a, b), hab⟩) = (f x, ⟨(σ b, σ a), hgt⟩) := by
        simp [permPlane4D, hlt]
      rw [he]; dsimp only; rw [hh, FifteenDoubles4D.hol_inv mv U x a b, hF]
  unfold totalOf
  rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (hw U).symm)

omit [T2Space G] [SecondCountableTopology G] in
/-- The same ways home, the same box. -/
theorem totalOf_eq_of_reach {V V' : Type*} [Fintype V] [Fintype V'] {F : G → ℝ}
    (hF : ∀ u, F u⁻¹ = F u) (mv : Fin 4 → V → V) (mv' : Fin 4 → V' → V') (c : (Fin 4 → ℤ) → V)
    (c' : (Fin 4 → ℤ) → V') (hc : Function.Surjective c) (hc' : Function.Surjective c')
    (hs : ∀ μ w, c (w + Pi.single μ 1) = mv μ (c w))
    (hs' : ∀ μ w, c' (w + Pi.single μ 1) = mv' μ (c' w)) (σ : Equiv.Perm (Fin 4))
    (hker : ∀ w w', c w = c w' ↔ c' (w ∘ σ.symm) = c' (w' ∘ σ.symm)) :
    totalOf F mv = totalOf F mv' := by
  let f0 : V → V' := fun x ↦ c' ((Function.surjInv hc x) ∘ σ.symm)
  have hf0 : ∀ w, f0 (c w) = c' (w ∘ σ.symm) := fun w ↦
    (hker _ _).mp (Function.surjInv_eq hc _)
  have hinj : Function.Injective f0 := by
    intro x y hxy
    obtain ⟨w, rfl⟩ := hc x
    obtain ⟨w', rfl⟩ := hc y
    rw [hf0, hf0] at hxy
    exact (hker _ _).mpr hxy
  have hsur : Function.Surjective f0 := by
    intro y
    obtain ⟨w, rfl⟩ := hc' y
    refine ⟨c (w ∘ σ), ?_⟩
    rw [hf0]
    congr 1
    funext a; simp
  refine totalOf_relabel hF _ _ (Equiv.ofBijective f0 ⟨hinj, hsur⟩) σ fun μ x ↦ ?_
  obtain ⟨w, rfl⟩ := hc x
  change f0 (mv μ (c w)) = mv' (σ μ) (f0 (c w))
  rw [← hs, hf0, hf0, ← hs']
  congr 1
  funext a
  simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply]
  congr 2
  rw [Equiv.symm_apply_eq]

/-- the total of a turned box, when `f` is the weight of one square -/
def totOf (f : G → ℝ) (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (s : Fin 3 → ℤ) : ℝ :=
  totalOf f (turned L M (turn M s))

omit [T2Space G] [SecondCountableTopology G] in
theorem totOf_eq_of_ways {F : G → ℝ} (hF : ∀ u, F u⁻¹ = F u) {L L' : ℕ} [NeZero L]
    [NeZero L'] {M M' : Fin 3 → ℕ} [∀ a, NeZero (M a)] [∀ a, NeZero (M' a)] (s s' : Fin 3 → ℤ)
    (σ : Equiv.Perm (Fin 4))
    (h : ∀ w : Fin 4 → ℤ, (∃ q : ℤ, w 0 = L * q ∧ ∀ a : Fin 3, (M a : ℤ) ∣ w a.succ + s a * q) ↔
      ∃ q : ℤ, w (σ.symm 0) = L' * q ∧ ∀ a : Fin 3, (M' a : ℤ) ∣ w (σ.symm a.succ) + s' a * q) :
    totOf F L M s = totOf F L' M' s' := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL' : 0 < L' := Nat.pos_of_ne_zero (NeZero.ne L')
  refine totalOf_eq_of_reach hF _ _ (reachSite L M s) (reachSite L' M' s')
    (reachSite_surjective L M s) (reachSite_surjective L' M' s') (reachSite_step hL M s)
    (reachSite_step hL' M' s') σ fun w w' ↦ ?_
  rw [reachSite_eq_iff hL, reachSite_eq_iff hL']
  exact h (w - w')

end Totals

/-! ## The turned box is the trace of a power with the turn put in -/

section TraceTurned

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma rootFaces_move {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (W : Ways G) (s : Site3D M)
    (V : Link3D M → G) :
    rootFaces W (V ∘ moveLink s) = rootFaces W V := by
  unfold rootFaces faces
  congr 1
  rw [← Equiv.prod_comp ((Equiv.addRight s).prodCongr (Equiv.refl _))
    (fun p : Plaquette3D M ↦ W.wt (plaquetteHolonomy3D V p))]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  simp only [plaquetteHolonomy3D, Function.comp_apply, moveLink_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.coe_addRight, Equiv.refl_apply, shiftSite3D_add]

/-- the state of the slice, moved -/
def moveWay {M : Fin 3 → ℕ} {W : Ways G} (s : Site3D M) (Γ : SliceWay M W) : SliceWay M W :=
  Γ ∘ (moveLink s).symm

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma feat_move {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (W : Ways G) (s : Site3D M)
    (Γ : SliceWay M W) (V : Link3D M → G) :
    feat W Γ (V ∘ moveLink s) = feat W (moveWay s Γ) V := by
  unfold feat
  rw [rootFaces_move, ← Equiv.prod_comp (moveLink s)
    (fun e ↦ W.fn (moveWay s Γ e) (V e))]
  simp only [moveWay, Function.comp_apply, Equiv.symm_apply_apply]

omit [T2Space G] [SecondCountableTopology G] in
lemma freeFeat_move {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (W : Ways G) (s : Site3D M)
    (Γ : SliceWay M W) (V : Link3D M → G) :
    freeFeat W Γ (V ∘ moveLink s) = freeFeat W (moveWay s Γ) V := by
  unfold freeFeat siteHaar3D
  rw [← integral_move G (Equiv.addRight s)
    (fun g ↦ feat W Γ (gauge3D g (V ∘ moveLink s)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [← feat_move]
  congr 1
  funext e
  simp only [gauge3D, Function.comp_apply, moveLink_apply, Equiv.coe_addRight, shiftSite3D_add]

omit [T2Space G] [SecondCountableTopology G] in
/-- The slice looks the same from every place: moving both states changes no entry. -/
lemma step_move (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (W : Ways G) (s : Site3D M)
    (Γ Δ : SliceWay M W) :
    step M W (moveWay s Γ) (moveWay s Δ) = step M W Γ Δ := by
  unfold step sliceHaar3D
  rw [← integral_move G (moveLink s)
    (fun V ↦ freeFeat W Γ V * freeFeat W Δ V)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only
  rw [freeFeat_move, freeFeat_move]

/-- the transfer matrix of the slice, with the turn put in at its end -/
def stepTurned (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (W : Ways G)
    (s : Site3D M) : Matrix (SliceWay M W) (SliceWay M W) ℝ :=
  fun Γ Δ ↦ step M W (moveWay s Γ) Δ

/-- **THE TURNED BOX IS A TRACE.** The states go round and meet themselves moved by `s`. -/
theorem totOf_eq_trace (W : Ways G) (m : ℕ)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] [DecidableEq (SliceWay M W)] (s : Site3D M) :
    totalOf W.wt (turned (m + 1) M s) =
      ((step M W) ^ m * stepTurned M W s).trace := by
  classical
  set L := m + 1
  have : NeZero L := ⟨Nat.succ_ne_zero m⟩
  let eT : (ZMod L → Site3D M → G) ≃ᵐ (ZMod L × Site3D M → G) :=
    prodCurryEquiv (ZMod L) (Site3D M) G
  let eS : (ZMod L → Link3D M → G) ≃ᵐ (ZMod L × Link3D M → G) :=
    prodCurryEquiv (ZMod L) (Link3D M) G
  let eSum : (ZMod L × Site3D M → G) × (ZMod L × Link3D M → G) ≃ᵐ
      ((ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) → G) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ G)).symm
  let eLink : ((ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) → G) ≃ᵐ
      (Link4D (cons4 L M) → G) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ G) (linkSplitEquiv L M)
  let eAll : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ≃ᵐ
      (Link4D (cons4 L M) → G) :=
    (eT.prodCongr eS).trans (eSum.trans eLink)
  have hmp_T : MeasurePreserving eT
      (Measure.pi fun _ : ZMod L ↦ siteHaar3D G M)
      (Measure.pi fun _ : ZMod L × Site3D M ↦ probHaar G) :=
    measurePreserving_prodCurryEquiv (probHaar G)
  have hmp_S : MeasurePreserving eS
      (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M)
      (Measure.pi fun _ : ZMod L × Link3D M ↦ probHaar G) :=
    measurePreserving_prodCurryEquiv (probHaar G)
  have hmp_Sum : MeasurePreserving eSum
      ((Measure.pi fun _ : ZMod L × Site3D M ↦ probHaar G).prod
        (Measure.pi fun _ : ZMod L × Link3D M ↦ probHaar G))
      (Measure.pi fun _ : (ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) ↦ probHaar G) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi_symm (fun _ ↦ probHaar G)
  have hmp_Link : MeasurePreserving eLink
      (Measure.pi fun _ : (ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) ↦ probHaar G)
      (linkHaar4D G (cons4 L M)) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ probHaar G) (linkSplitEquiv L M)
  have hmp_All : MeasurePreserving eAll
      ((Measure.pi fun _ : ZMod L ↦ siteHaar3D G M).prod
        (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M))
      (linkHaar4D G (cons4 L M)) :=
    (hmp_Link.comp hmp_Sum).comp (hmp_T.prod hmp_S)
  have eval_zero : ∀ (T : ZMod L → Site3D M → G) (S : ZMod L → Link3D M → G)
      (t : ZMod L) (x : Site3D M),
      eAll (T, S) (consSite4D t x, 0) = T t x := by
    intro T S t x
    have hl : (consSite4D t x, (0 : Fin 4)) = linkSplitEquiv L M (Sum.inl (t, x)) := rfl
    rw [hl]
    change Equiv.piCongrLeft (fun _ ↦ G) (linkSplitEquiv L M)
      (eSum (eT T, eS S)) (linkSplitEquiv L M (Sum.inl (t, x))) = T t x
    rw [Equiv.piCongrLeft_apply_apply]
    simp [eSum, eT, prodCurryEquiv, MeasurableEquiv.sumPiEquivProdPi]
  have eval_succ : ∀ (T : ZMod L → Site3D M → G) (S : ZMod L → Link3D M → G)
      (t : ZMod L) (x : Site3D M) (a : Fin 3),
      eAll (T, S) (consSite4D t x, Fin.succ a) = S t (x, a) := by
    intro T S t x a
    have hl : (consSite4D t x, Fin.succ a) = linkSplitEquiv L M (Sum.inr (t, (x, a))) := rfl
    rw [hl]
    change Equiv.piCongrLeft (fun _ ↦ G) (linkSplitEquiv L M)
      (eSum (eT T, eS S)) (linkSplitEquiv L M (Sum.inr (t, (x, a)))) = S t (x, a)
    rw [Equiv.piCongrLeft_apply_apply]
    simp [eSum, eS, prodCurryEquiv, MeasurableEquiv.sumPiEquivProdPi]
  -- what a slice meets after one step
  let Sp : (ZMod L → Link3D M → G) → ZMod L → Link3D M → G := fun S t ↦
    if t + 1 = 0 then S (t + 1) ∘ moveLink s else S (t + 1)
  have hSp : ∀ S t x a, S (t + 1) (if t + 1 = 0 then x + s else x, a) = Sp S t (x, a) := by
    intro S t x a
    by_cases h0 : t + 1 = 0
    · simp only [Sp, h0, ite_true, Function.comp_apply, moveLink_apply]
    · simp only [Sp, h0, ite_false]
  have hSph : ∀ S t, rootFaces W (Sp S t) = rootFaces W (S (t + 1)) := by
    intro S t
    by_cases h0 : t + 1 = 0
    · simp only [Sp, h0, ite_true, rootFaces_move]
    · simp only [Sp, h0, ite_false]
  have hboltz : ∀ (T : ZMod L → Site3D M → G) (S : ZMod L → Link3D M → G),
      boxOf W.wt (turned L M s) (eAll (T, S)) =
        ∏ t : ZMod L,
          (∑ Γ : SliceWay M W,
            feat W Γ (Sp S t) *
              feat W Γ (gauge3D (T t)⁻¹ (S t))) := by
    intro T S
    unfold boxOf
    rw [← (plaqSplitEquiv L M).prod_comp]
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
    have htemp : ∀ t : ZMod L,
        (∏ e : Link3D M,
          W.wt (FifteenDoubles4D.hol (turned L M s) (eAll (T, S))
            (plaqSplitEquiv L M (Sum.inl (t, e))).1
            (plaqSplitEquiv L M (Sum.inl (t, e))).2.1.1
            (plaqSplitEquiv L M (Sum.inl (t, e))).2.1.2)) =
        ∏ e : Link3D M, W.wt (Sp S t e * (gauge3D (T t)⁻¹ (S t) e)⁻¹) := by
      intro t
      refine Finset.prod_congr rfl fun ⟨x, a⟩ _ ↦ ?_
      rw [plaqSplitEquiv_inl]
      dsimp only [FifteenDoubles4D.hol]
      rw [turned_zero_cons, turned_succ_cons, eval_zero, eval_succ, eval_zero, eval_succ,
        hSp S t x a]
      have hgrp : T t x * Sp S t (x, a) * (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹ =
          (T t x) * (Sp S t (x, a) * (gauge3D (T t)⁻¹ (S t) (x, a))⁻¹) * (T t x)⁻¹ := by
        dsimp [gauge3D]
        group
      rw [hgrp, W.conj]
    have hspat : ∀ t : ZMod L,
        (∏ p3 : Plaquette3D M,
          W.wt (FifteenDoubles4D.hol (turned L M s) (eAll (T, S))
            (plaqSplitEquiv L M (Sum.inr (t, p3))).1
            (plaqSplitEquiv L M (Sum.inr (t, p3))).2.1.1
            (plaqSplitEquiv L M (Sum.inr (t, p3))).2.1.2)) =
        rootFaces W (S t) * rootFaces W (S t) := by
      intro t
      rw [rootFaces_sq W (S t)]
      unfold faces
      refine Finset.prod_congr rfl fun ⟨x, ⟨⟨a, b⟩, hab⟩⟩ _ ↦ ?_
      rw [plaqSplitEquiv_inr]
      dsimp only [FifteenDoubles4D.hol, plaquetteHolonomy3D]
      rw [turned_succ_cons, turned_succ_cons, eval_succ, eval_succ, eval_succ, eval_succ]
    simp_rw [htemp, hspat, Finset.prod_mul_distrib]
    have hshift_half : (∏ t : ZMod L, rootFaces W (S t)) =
        ∏ t : ZMod L, rootFaces W (Sp S t) := by
      rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod L))]
      exact Finset.prod_congr rfl fun t _ ↦ (hSph S t).symm
    conv_lhs =>
      arg 2
      arg 1
      rw [hshift_half]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp_rw [W.split]
    have hinv_half : rootFaces W (S t) =
        rootFaces W (gauge3D (T t)⁻¹ (S t)) :=
      (rootFaces_gauge W (T t)⁻¹ (S t)).symm
    conv_lhs =>
      arg 2
      arg 2
      rw [hinv_half]
    calc (∏ e : Link3D M, ∑ γ : W.way,
            W.fn γ (Sp S t e) * W.fn γ (gauge3D (T t)⁻¹ (S t) e)) *
          (rootFaces W (Sp S t) * rootFaces W (gauge3D (T t)⁻¹ (S t)))
        = (∑ Γ : SliceWay M W, ∏ e : Link3D M,
            (W.fn (Γ e) (Sp S t e) *
              W.fn (Γ e) (gauge3D (T t)⁻¹ (S t) e))) *
          (rootFaces W (Sp S t) * rootFaces W (gauge3D (T t)⁻¹ (S t))) := by
            rw [Fintype.prod_sum]
      _ = ∑ Γ : SliceWay M W,
            feat W Γ (Sp S t) *
              feat W Γ (gauge3D (T t)⁻¹ (S t)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun Γ _ ↦ ?_
            unfold feat
            rw [Finset.prod_mul_distrib]
            ring
  unfold totalOf
  rw [show (Measure.pi fun _ : Site4D (cons4 L M) × Fin 4 ↦ probHaar G)
    = linkHaar4D G (cons4 L M) from rfl, ← hmp_All.map_eq, eAll.measurableEmbedding.integral_map]
  have hcont_ts : Continuous (fun p : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ↦
      boxOf W.wt (turned L M s) (eAll p)) := by
    have heAll_cont : Continuous eAll := by
      have hcT : Continuous eT := by
        change Continuous (fun (T : ZMod L → Site3D M → G) (tx : ZMod L × Site3D M) ↦ T tx.1 tx.2)
        exact continuous_pi fun tx ↦ (continuous_apply tx.2).comp (continuous_apply tx.1)
      have hcS : Continuous eS := by
        change Continuous (fun (S : ZMod L → Link3D M → G) (txa : ZMod L × Link3D M) ↦
          S txa.1 txa.2)
        exact continuous_pi fun txa ↦ (continuous_apply txa.2).comp (continuous_apply txa.1)
      have hcSum : Continuous eSum := continuous_pi fun s ↦ by
        rcases s with a | b
        · exact (continuous_apply a).comp continuous_fst
        · exact (continuous_apply b).comp continuous_snd
      have hcLink : Continuous eLink := by
        refine continuous_pi fun e ↦ ?_
        obtain ⟨s, rfl⟩ := (linkSplitEquiv L M).surjective e
        have hev : (fun f : (ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) → G ↦
            eLink f (linkSplitEquiv L M s)) = fun f ↦ f s := by
          ext f
          exact Equiv.piCongrLeft_apply_apply (fun _ ↦ G) (linkSplitEquiv L M) f s
        rw [hev]
        exact continuous_apply s
      exact hcLink.comp (hcSum.comp (hcT.prodMap hcS))
    exact (continuous_boxOf W.cont_wt (turned L M s)).comp heAll_cont
  have hint_ts : Integrable (fun p : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ↦
      boxOf W.wt (turned L M s) (eAll p))
      ((Measure.pi fun _ : ZMod L ↦ siteHaar3D G M).prod
        (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M)) :=
    hcont_ts.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint_ts]
  -- the state that a slice hands on
  let up : ZMod L → SliceWay M W → SliceWay M W := fun t Γ ↦
    if t + 1 = 0 then moveWay s Γ else Γ
  have hup : ∀ S t Γ, feat W Γ (Sp S t) = feat W (up t Γ) (S (t + 1)) := by
    intro S t Γ
    by_cases h0 : t + 1 = 0
    · simp only [Sp, up, h0, ite_true, feat_move]
    · simp only [Sp, up, h0, ite_false]
  have hinterior : ∀ S : ZMod L → Link3D M → G,
      (∫ T : ZMod L → Site3D M → G, boxOf W.wt (turned L M s) (eAll (T, S))
        ∂(Measure.pi fun _ : ZMod L ↦ siteHaar3D G M)) =
      ∑ Γ : ZMod L → SliceWay M W,
        ∏ t : ZMod L, (feat W (up (t - 1) (Γ (t - 1))) (S t) *
          freeFeat W (Γ t) (S t)) := by
    intro S
    simp_rw [hboltz _ S]
    have hcont_fac : ∀ t : ZMod L, Continuous (fun g : Site3D M → G ↦
        ∑ Γ : SliceWay M W,
          feat W Γ (Sp S t) * feat W Γ (gauge3D g⁻¹ (S t))) :=
      fun t ↦ continuous_finsetSum _ fun Γ _ ↦
        continuous_const.mul ((continuous_feat W Γ).comp
          ((continuous_gauge3D_pair G).comp (continuous_inv.prodMk continuous_const)))
    rw [integral_fintype_pi_prod (siteHaar3D G M) _ hcont_fac]
    have hslice_int : ∀ t : ZMod L,
        (∫ g : Site3D M → G,
          (∑ Γ : SliceWay M W,
            feat W Γ (Sp S t) * feat W Γ (gauge3D g⁻¹ (S t)))
          ∂(siteHaar3D G M)) =
        ∑ Γ : SliceWay M W,
          feat W Γ (Sp S t) * freeFeat W Γ (S t) := by
      intro t
      have hint_g : ∀ Γ : SliceWay M W,
          Integrable (fun g : Site3D M → G ↦
            feat W Γ (Sp S t) * feat W Γ (gauge3D g⁻¹ (S t)))
            (siteHaar3D G M) := fun Γ ↦
        (continuous_const.mul ((continuous_feat W Γ).comp
          ((continuous_gauge3D_pair G).comp
            (continuous_inv.prodMk continuous_const)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_g Γ)]
      refine Finset.sum_congr rfl fun Γ _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      let meInv : (Site3D M → G) ≃ᵐ (Site3D M → G) :=
        (Homeomorph.inv (Site3D M → G)).toMeasurableEquiv
      have hmpInv := measurePreserving_siteHaar3D_inv G (M := M)
      have hmap_eq : Measure.map meInv (siteHaar3D G M) = siteHaar3D G M := hmpInv.map_eq
      unfold freeFeat
      conv_rhs => rw [← hmap_eq, meInv.measurableEmbedding.integral_map]
      rfl
    simp_rw [hslice_int, hup]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    have hreidx : (∏ t : ZMod L, feat W (up t (Γ t)) (S (t + 1))) =
        ∏ t : ZMod L, feat W (up (t - 1) (Γ (t - 1))) (S t) := by
      rw [← Equiv.prod_comp (Equiv.subRight (1 : ZMod L))]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      simp only [Equiv.subRight_apply, sub_add_cancel]
    rw [hreidx, ← Finset.prod_mul_distrib]
  simp_rw [hinterior]
  have hint_S_term : ∀ Γ : ZMod L → SliceWay M W,
      Integrable (fun S : ZMod L → Link3D M → G ↦
        ∏ t : ZMod L, (feat W (up (t - 1) (Γ (t - 1))) (S t) *
          freeFeat W (Γ t) (S t)))
        (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M) := fun Γ ↦
    (continuous_finsetProd _ fun t _ ↦
      (((continuous_feat W (up (t - 1) (Γ (t - 1)))).comp (continuous_apply t)).mul
        ((continuous_freeFeat W (Γ t)).comp
          (continuous_apply t)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_S_term Γ)]
  have hS_eval : ∀ Γ : ZMod L → SliceWay M W,
      (∫ S : ZMod L → Link3D M → G,
        (∏ t : ZMod L, (feat W (up (t - 1) (Γ (t - 1))) (S t) *
          freeFeat W (Γ t) (S t)))
        ∂(Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M)) =
      ∏ t : ZMod L, step M W (up t (Γ t)) (Γ (t + 1)) := by
    intro Γ
    rw [integral_fintype_pi_prod (sliceHaar3D G M)
      (fun t V ↦ feat W (up (t - 1) (Γ (t - 1))) V * freeFeat W (Γ t) V)
      (fun t ↦ (continuous_feat W (up (t - 1) (Γ (t - 1)))).mul
        (continuous_freeFeat W (Γ t)))]
    simp_rw [integral_feat_mul_freeFeat M W]
    rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod L))]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    dsimp
    rw [add_sub_cancel_right]
  simp_rw [hS_eval]
  rw [cycles_last]
  refine Finset.sum_congr rfl fun Γ _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
  by_cases h0 : t + 1 = 0
  · simp only [up, h0, ite_true, stepTurned]
  · simp only [up, h0, ite_false]


omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma moveWay_zero {M : Fin 3 → ℕ} {W : Ways G} (Γ : SliceWay M W) :
    moveWay (0 : Site3D M) Γ = Γ := by
  funext e
  simp only [moveWay, Function.comp_apply]
  congr 1
  rw [Equiv.symm_apply_eq, moveLink_apply, add_zero]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma moveWay_add {M : Fin 3 → ℕ} {W : Ways G} (s s' : Site3D M) (Γ : SliceWay M W) :
    moveWay (s + s') Γ = moveWay s' (moveWay s Γ) := by
  funext e
  simp only [moveWay, Function.comp_apply]
  congr 1
  rw [Equiv.symm_apply_eq, moveLink_apply]
  have h1 : moveLink s ((moveLink s).symm ((moveLink s').symm e)) = (moveLink s').symm e :=
    Equiv.apply_symm_apply _ _
  have h2 : moveLink s' ((moveLink s').symm e) = e := Equiv.apply_symm_apply _ _
  rw [moveLink_apply] at h1 h2
  rw [← h1] at h2
  rw [← add_assoc]
  exact h2.symm

/-- The turn of the slice as a matrix on its states. -/
def turnOf {M : Fin 3 → ℕ} (W : Ways G) [DecidableEq (SliceWay M W)] (s : Site3D M) :
    Matrix (SliceWay M W) (SliceWay M W) ℝ :=
  fun Γ Δ ↦ if Δ = moveWay s Γ then 1 else 0

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma turnOf_mul {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {W : Ways G} [DecidableEq (SliceWay M W)]
    (s : Site3D M) (A : Matrix (SliceWay M W) (SliceWay M W) ℝ) (Γ Δ : SliceWay M W) :
    (turnOf W s * A) Γ Δ = A (moveWay s Γ) Δ := by
  rw [Matrix.mul_apply]
  simp only [turnOf, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (moveWay s Γ)]
  simp

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma turnOf_zero {M : Fin 3 → ℕ} {W : Ways G} [DecidableEq (SliceWay M W)] :
    turnOf (M := M) W 0 = 1 := by
  ext Γ Δ
  rw [Matrix.one_apply, turnOf, moveWay_zero]
  simp only [eq_comm]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma turnOf_add {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {W : Ways G} [DecidableEq (SliceWay M W)]
    (s s' : Site3D M) : turnOf W (s + s') = turnOf W s * turnOf W s' := by
  ext Γ Δ
  rw [turnOf_mul]
  simp only [turnOf, moveWay_add]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma turnOf_transpose {M : Fin 3 → ℕ} {W : Ways G} [DecidableEq (SliceWay M W)] (s : Site3D M)
    (hs : s + s = 0) : (turnOf W s).transpose = turnOf W s := by
  ext Γ Δ
  simp only [Matrix.transpose_apply, turnOf]
  have h : ∀ A B : SliceWay M W, A = moveWay s B → B = moveWay s A := by
    rintro A B rfl
    rw [← moveWay_add, hs, moveWay_zero]
  by_cases h1 : Γ = moveWay s Δ
  · rw [ite_eq_left h1, ite_eq_left (h _ _ h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (h _ _ h2))]

omit [T2Space G] [SecondCountableTopology G] in
lemma turnOf_comm (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (W : Ways G) [DecidableEq (SliceWay M W)]
    (s : Site3D M) :
    turnOf W s * step M W = step M W * turnOf W s := by
  ext Γ Δ
  rw [turnOf_mul, Matrix.mul_apply]
  have h : ∀ Ξ : SliceWay M W, step M W Γ Ξ * turnOf W s Ξ Δ
      = if Ξ = moveWay (-s) Δ then step M W Γ Ξ else 0 := by
    intro Ξ
    have hiff : Δ = moveWay s Ξ ↔ Ξ = moveWay (-s) Δ := by
      constructor
      · rintro rfl; rw [← moveWay_add, add_neg_cancel, moveWay_zero]
      · rintro rfl; rw [← moveWay_add, neg_add_cancel, moveWay_zero]
    simp only [turnOf, hiff, mul_ite, mul_one, mul_zero]
  simp_rw [h]
  rw [Finset.sum_ite_eq' Finset.univ (moveWay (-s) Δ)]
  simp only [Finset.mem_univ, ite_true]
  rw [← step_move M W s Γ, ← moveWay_add, neg_add_cancel, moveWay_zero]

/-- **THE TURNED BOX IS THE TRACE OF A POWER TIMES THE TURN.** -/
theorem totOf_eq_trace_pow (W : Ways G) (L : ℕ) [NeZero L]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] [DecidableEq (SliceWay M W)] (s : Fin 3 → ℤ) :
    totOf W.wt L M s = ((step M W) ^ L * turnOf W (turn M s)).trace := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.ne L; omega⟩
  have h1 : stepTurned M W (turn M s)
      = step M W * turnOf W (turn M s) := by
    rw [← turnOf_comm]
    ext Γ Δ
    rw [turnOf_mul]; rfl
  unfold totOf
  rw [totOf_eq_trace W m M (turn M s), h1, pow_succ, Matrix.mul_assoc]

end TraceTurned

/-! ## The levels, the exchange of the sides, and the doubling law -/

section LawOfWays

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE LEVELS OF A SLICE WITH EVEN SIDES.** One list of levels, none negative, each with its
pattern of signs, gives the total of every box over the slice with every half turn. -/
theorem levels_of_box (W : Ways G) (m : Fin 3 → ℕ) [∀ a, NeZero (2 * m a)] :
    ∃ lam : (Fin 3 → ZMod 2) × SliceWay (fun a ↦ 2 * m a) W → ℝ, (∀ j, 0 ≤ lam j) ∧
      ∀ (L : ℕ) [NeZero L] (h : Fin 3 → ZMod 2),
        totOf W.wt L (fun a ↦ 2 * m a) (half m h) = ∑ j, ch j.1 h * lam j ^ L := by
  classical
  obtain ⟨lam, h1, h2⟩ := levels_with_signs (step (fun a ↦ 2 * m a) W) (step_posSemidef _ W)
    (fun h : Fin 3 → ZMod 2 ↦ turnOf W (turn (fun a ↦ 2 * m a) (half m h)))
    (fun h k ↦ by rw [turn_half_add, turnOf_add])
    (fun h ↦ turnOf_transpose _ (by
      rw [← turn_half_add]
      have : h + h = 0 := by funext a; exact CharTwo.add_self_eq_zero _
      rw [this, turn_half_zero]))
    (fun h ↦ turnOf_comm _ W _)
  exact ⟨lam, h1, fun L _ h ↦ by
    rw [totOf_eq_trace_pow W L]; exact h2 L (Nat.pos_of_ne_zero (NeZero.ne L)) h⟩

lemma totOf_double_le_sq (W : Ways G) (L L2 : ℕ) [NeZero L] [NeZero L2] (h2 : L2 = 2 * L)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    totOf W.wt L2 M 0 ≤ totOf W.wt L M 0 ^ 2 := by
  classical
  have ht : turn M 0 = 0 := by funext a; simp [turn]
  have hP := step_posSemidef M W
  have h1 := fun i ↦ hP.eigenvalues_nonneg i
  rw [totOf_eq_trace_pow W, totOf_eq_trace_pow W, ht, turnOf_zero, Matrix.mul_one,
    Matrix.mul_one, Aperanton.trace_pow_eq_sum_eigenvalues_pow _ hP.isHermitian,
    Aperanton.trace_pow_eq_sum_eigenvalues_pow _ hP.isHermitian, h2]
  refine le_trans (le_of_eq ?_) (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ pow_nonneg (h1 i) L)
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]

omit [T2Space G] in
/-- the total of a box is not zero -/
lemma totalOf_pos {V : Type*} [Fintype V] {F : G → ℝ} (hF : Continuous F) (h0 : ∀ u, 0 < F u)
    (mv : Fin 4 → V → V) : 0 < totalOf F mv := by
  have hc := continuous_boxOf hF mv
  have hp : ∀ U : V × Fin 4 → G, 0 < boxOf F mv U := fun U ↦ Finset.prod_pos fun p _ ↦ h0 _
  obtain ⟨U0, -, hU0⟩ := (isCompact_univ : IsCompact (Set.univ : Set
      (V × Fin 4 → G))).exists_isMinOn
    Set.univ_nonempty hc.continuousOn
  have hint : Integrable (boxOf F mv) (Measure.pi fun _ : V × Fin 4 ↦ probHaar G) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono (integrable_const (boxOf F mv U0)) hint
    (fun U ↦ isMinOn_iff.mp hU0 U (Set.mem_univ U))
  have h1 : boxOf F mv U0 ≤ totalOf F mv := by
    simpa [integral_const, totalOf] using hmono
  exact lt_of_lt_of_le (hp U0) h1

omit [T2Space G] in
lemma totOf_pos {F : G → ℝ} (hF : Continuous F) (h0 : ∀ u, 0 < F u) (L : ℕ) [NeZero L]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (s : Fin 3 → ℤ) : 0 < totOf F L M s :=
  totalOf_pos hF h0 _

omit [T2Space G] [SecondCountableTopology G] in
/-- A straight box, with the time and one side of the slice exchanged. -/
lemma totOf_straight_swap {F : G → ℝ} (hF : ∀ u, F u⁻¹ = F u) {L L' : ℕ} [NeZero L]
    [NeZero L'] {M M' : Fin 3 → ℕ} [∀ a, NeZero (M a)] [∀ a, NeZero (M' a)] (k : Fin 3)
    (h1 : M' k = L) (h2 : L' = M k) (h3 : ∀ a, a ≠ k → M' a = M a) :
    totOf F L M 0 = totOf F L' M' 0 := by
  refine totOf_eq_of_ways hF 0 0 (Equiv.swap 0 k.succ) fun w ↦ ?_
  rw [swap_symm_zero]
  simp only [Pi.zero_apply, zero_mul, add_zero]
  constructor
  · rintro ⟨q, hq, ha⟩
    obtain ⟨c, hc⟩ := ha k
    refine ⟨c, by rw [h2]; exact hc, fun a ↦ ?_⟩
    by_cases hak : a = k
    · subst hak
      rw [swap_symm_self, h1]; exact ⟨q, hq⟩
    · rw [swap_symm_ne k a hak, h3 a hak]; exact ha a
  · rintro ⟨q, hq, ha⟩
    have hk := ha k
    rw [swap_symm_self, h1] at hk
    obtain ⟨c, hc⟩ := hk
    refine ⟨c, hc, fun a ↦ ?_⟩
    by_cases hak : a = k
    · subst hak
      exact ⟨q, by rw [← h2]; exact hq⟩
    · have := ha a
      rw [swap_symm_ne k a hak, h3 a hak] at this; exact this

omit [T2Space G] [SecondCountableTopology G] in
/-- **A TURNED BOX, READ ALONG ANOTHER AXIS.** The box of the length `N`, turned by half a side `4N`
as it closes, is the box of the length `2N` along that side, turned by `N` along the old time. -/
lemma totOf_turned_swap {F : G → ℝ} (hF : ∀ u, F u⁻¹ = F u) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    {M M' : Fin 3 → ℕ} [∀ a, NeZero (M a)] [∀ a, NeZero (M' a)] (s s' : Fin 3 → ℤ) (k : Fin 3)
    (h1 : M k = 4 * N) (h2 : M' k = 2 * N) (h3 : ∀ a, a ≠ k → M' a = M a)
    (h4 : s k = 2 * N) (h5 : s' k = N) (h6 : ∀ a, a ≠ k → s' a = s a)
    (h7 : ∀ a, (M a : ℤ) ∣ 2 * s a) :
    totOf F N M s = totOf F (2 * N) M' s' := by
  refine totOf_eq_of_ways hF s s' (Equiv.swap 0 k.succ) fun w ↦ ?_
  rw [swap_symm_zero]
  constructor
  · rintro ⟨q, hq, ha⟩
    obtain ⟨r, hr⟩ := ha k
    rw [h1, h4] at hr
    push_cast at hr
    refine ⟨2 * r - q, by push_cast; linear_combination hr, fun a ↦ ?_⟩
    by_cases hak : a = k
    · subst hak
      rw [swap_symm_self, h2, h5, hq]
      exact ⟨r, by push_cast; ring⟩
    · rw [swap_symm_ne k a hak, h3 a hak, h6 a hak]
      obtain ⟨c, hc⟩ := ha a
      obtain ⟨c', hc'⟩ := h7 a
      exact ⟨c + c' * (r - q), by linear_combination hc + (r - q) * hc'⟩
  · rintro ⟨q, hq, ha⟩
    have hk := ha k
    rw [swap_symm_self, h2, h5] at hk
    obtain ⟨r, hr⟩ := hk
    push_cast at hr hq
    refine ⟨2 * r - q, by linear_combination hr, fun a ↦ ?_⟩
    by_cases hak : a = k
    · subst hak
      rw [h1, h4, hq]
      exact ⟨r, by push_cast; ring⟩
    · have hb := ha a
      rw [swap_symm_ne k a hak, h3 a hak, h6 a hak] at hb
      obtain ⟨c, hc⟩ := hb
      obtain ⟨c', hc'⟩ := h7 a
      exact ⟨c + c' * (r - q), by linear_combination hc + (r - q) * hc'⟩

omit [T2Space G] [SecondCountableTopology G] in
/-- Two equal sides of the slice may be exchanged. -/
lemma totOf_slice_swap {F : G → ℝ} (hF : ∀ u, F u⁻¹ = F u) (L : ℕ) [NeZero L]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (s : Fin 3 → ℤ) (i k : Fin 3)
    (h : ∀ a, M (Equiv.swap i k a) = M a) :
    totOf F L M s = totOf F L M (s ∘ Equiv.swap i k) := by
  have hz : (Equiv.swap i.succ k.succ).symm (0 : Fin 4) = 0 := by
    rw [Equiv.symm_swap]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero k).symm
  have hs : ∀ a : Fin 3, (Equiv.swap i.succ k.succ).symm a.succ = (Equiv.swap i k a).succ := by
    intro a
    rw [Equiv.symm_swap]
    by_cases h1 : a = i
    · subst h1; simp
    by_cases h2 : a = k
    · subst h2; simp
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
      (fun h3 ↦ h1 (Fin.succ_inj.mp h3)) (fun h3 ↦ h2 (Fin.succ_inj.mp h3))]
  refine totOf_eq_of_ways hF s _ (Equiv.swap i.succ k.succ) fun w ↦ ?_
  rw [hz]
  refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro ha a
    rw [hs, ← h a]; exact ha _
  · intro ha a
    have := ha (Equiv.swap i k a)
    rw [hs, Function.comp_apply, Equiv.swap_apply_self, h] at this
    exact this

omit [T2Space G] [SecondCountableTopology G] in
/-- **EVERY HALF TURN LEADS BACK TO THE SMALLER SLICE.** -/
lemma totOf_turned_down {F : G → ℝ} (hF : ∀ u, F u⁻¹ = F u) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    (k : ℕ) (hk : k < 3) (h : Fin (k + 1) → ZMod 2) (hh : h ≠ 0) :
    ∃ g : Fin 3 → ZMod 2, totOf F N (fun a ↦ 2 * hs (k + 1) N a) (half (hs (k + 1) N) (ext h))
      = totOf F (2 * N) (fun a ↦ 2 * hs k N a) (half (hs k N) g) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hh
  have hi3 : i.val < 3 := lt_of_lt_of_le i.isLt hk
  set i' : Fin 3 := ⟨i.val, hi3⟩ with hi'
  set k' : Fin 3 := ⟨k, hk⟩ with hk'
  have e1 : ext h i' = 1 := by
    have h1 : ext h i' = h i := by simp [ext, hi', i.isLt]
    rw [h1]
    rcases zmod2_cases (h i) with h2 | h2
    · exact absurd h2 hi
    · exact h2
  have hsw : ∀ a, hs (k + 1) N (Equiv.swap i' k' a) = hs (k + 1) N a := by
    intro a
    have hi1 : hs (k + 1) N i' = 2 * N := by simp [hs, hi', i.isLt]
    have hk1 : hs (k + 1) N k' = 2 * N := hs_succ_self k N hk
    by_cases h1 : a = i'
    · rw [h1, Equiv.swap_apply_left, hi1, hk1]
    by_cases h2 : a = k'
    · rw [h2, Equiv.swap_apply_right, hi1, hk1]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨ext h ∘ Equiv.swap i' k', ?_⟩
  rw [totOf_slice_swap hF N (M := fun a ↦ 2 * hs (k + 1) N a) _ i' k' (fun a ↦ by rw [hsw])]
  have gk : (ext h ∘ Equiv.swap i' k') k' = 1 := by
    rw [Function.comp_apply, Equiv.swap_apply_right, e1]
  have hhalf : half (hs (k + 1) N) (ext h) ∘ Equiv.swap i' k'
      = half (hs (k + 1) N) (ext h ∘ Equiv.swap i' k') := by
    funext a
    simp only [half, Function.comp_apply, hsw]
  rw [hhalf]
  set g := ext h ∘ Equiv.swap i' k' with hg
  refine totOf_turned_swap hF N _ _ k' ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hs_succ_self k N hk]; ring
  · rw [hs_self k N hk]
  · intro a ha; rw [hs_succ_ne k N hk a ha]
  · simp only [half, gk, one_ne_zero, ite_false]
    rw [hs_succ_self k N hk]; push_cast; ring
  · simp only [half, gk, one_ne_zero, ite_false]
    rw [hs_self k N hk]
  · intro a ha
    simp only [half]
    rw [hs_succ_ne k N hk a ha]
  · intro a
    simp only [half]
    split_ifs
    · simp
    · push_cast; exact dvd_refl _

omit [T2Space G] [SecondCountableTopology G] in
/-- A side of the slice and the time, exchanged: the box with one more long side. -/
lemma totOf_slice_sq {F : G → ℝ} (hF : ∀ u, F u⁻¹ = F u) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] (k : ℕ) (hk : k < 3) :
    totOf F (2 * N) (fun a ↦ 2 * hs (k + 1) N a) 0
      = totOf F (2 * (2 * N)) (fun a ↦ 2 * hs k N a) 0 :=
  totOf_straight_swap hF ⟨k, hk⟩ (by rw [hs_self k N hk]) (by rw [hs_succ_self k N hk])
    (fun a ha ↦ by rw [hs_succ_ne k N hk a ha])

/-- Doubling a side of the slice at most squares the total. -/
lemma totOf_slice_lin (W : Ways G) (N : ℕ) [NeZero N]
    [NeZero (2 * N)] [NeZero (2 * (2 * N))] (k : ℕ) (hk : k < 3) :
    totOf W.wt N (fun a ↦ 2 * hs (k + 1) N a) 0 ≤ totOf W.wt N (fun a ↦ 2 * hs k N a) 0 ^ 2 := by
  have h1 : totOf W.wt N (fun a ↦ 2 * hs (k + 1) N a) 0 = totOf W.wt (2 * (2 * N))
      (fun a ↦ if a = ⟨k, hk⟩ then N else 2 * hs k N a) 0 :=
    totOf_straight_swap W.back ⟨k, hk⟩ (by simp) (by rw [hs_succ_self k N hk])
      (fun a ha ↦ by rw [ite_eq_right ha, hs_succ_ne k N hk a ha])
  have h2 : totOf W.wt N (fun a ↦ 2 * hs k N a) 0 = totOf W.wt (2 * N)
      (fun a ↦ if a = ⟨k, hk⟩ then N else 2 * hs k N a) 0 :=
    totOf_straight_swap W.back ⟨k, hk⟩ (by simp) (by rw [hs_self k N hk])
      (fun a ha ↦ by rw [ite_eq_right ha])
  rw [h1, h2]
  exact totOf_double_le_sq W (2 * N) (2 * (2 * N)) rfl _

/-- **THE DOUBLING LAW, FOR EVERY WEIGHT WITH FINITELY MANY WAYS.** -/
theorem totOf_law (W : Ways G) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    (hA : 2 * Real.log (totOf W.wt N (fun a ↦ 2 * hs 0 N a) 0)
      - Real.log (totOf W.wt (2 * N) (fun a ↦ 2 * hs 0 N a) 0) ≤ 21 / 200) :
    2 * Real.log (totOf W.wt (2 * N) (fun a ↦ 2 * hs 3 N a) 0)
      - Real.log (totOf W.wt (2 * (2 * N)) (fun a ↦ 2 * hs 3 N a) 0)
      ≤ 19 / 2 * (2 * Real.log (totOf W.wt N (fun a ↦ 2 * hs 0 N a) 0)
        - Real.log (totOf W.wt (2 * N) (fun a ↦ 2 * hs 0 N a) 0)) ^ 2 := by
  classical
  have key : ∀ k : ℕ, ∃ lam : (Fin 3 → ZMod 2) × SliceWay (fun a ↦ 2 * hs k N a) W → ℝ,
      (∀ j, 0 ≤ lam j) ∧ ∀ (L : ℕ) [NeZero L] (h : Fin 3 → ZMod 2),
        totOf W.wt L (fun a ↦ 2 * hs k N a) (half (hs k N) h) = ∑ j, ch j.1 h * lam j ^ L :=
    fun k ↦ levels_of_box W (hs k N)
  choose lam h0 hlam using key
  have s1 : ∀ k, ∑ j, lam k j ^ N = totOf W.wt N (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k N 0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_zero_right, one_mul]
  have s2 : ∀ k, ∑ j, (lam k j ^ N) ^ 2 = totOf W.wt (2 * N) (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k (2 * N) 0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_zero_right, one_mul, ← pow_mul, mul_comm N 2]
  have s4 : ∀ k, ∑ j, (lam k j ^ N) ^ 4 = totOf W.wt (2 * (2 * N)) (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k (2 * (2 * N)) 0]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [ch_zero_right, one_mul, ← pow_mul]; congr 1; ring
  have sk : ∀ (k : ℕ) (hk : k < 3) (hk1 : k + 1 ≤ 3) (h : Fin (k + 1) → ZMod 2), h ≠ 0 →
      ∃ s : (Fin 3 → ZMod 2) × SliceWay (fun a ↦ 2 * hs k N a) W → ℝ,
        (∀ i, s i = 1 ∨ s i = -1) ∧ 0 < ∑ i, s i * (lam k i ^ N) ^ 2 ∧
        ∑ j, ch (first hk1 j.1) h * lam (k + 1) j ^ N = ∑ i, s i * (lam k i ^ N) ^ 2 := by
    intro k hk hk1 h hh
    obtain ⟨g, hg⟩ := totOf_turned_down W.back N k hk h hh
    have e1 : ∑ i, ch i.1 g * (lam k i ^ N) ^ 2
        = totOf W.wt (2 * N) (fun a ↦ 2 * hs k N a) (half (hs k N) g) := by
      rw [hlam k (2 * N) g]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm N 2]
    refine ⟨fun i ↦ ch i.1 g, fun i ↦ ch_eq _ _, ?_, ?_⟩
    · rw [e1]; exact totOf_pos W.cont_wt W.pos _ _ _
    · rw [e1, ← hg, hlam (k + 1) N (ext h)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_ext]
  have p : ∀ k j, 0 ≤ lam k j ^ N := fun k j ↦ pow_nonneg (h0 k j) N
  have main := law_of_levels (fun j ↦ lam 0 j ^ N) (fun j ↦ lam 1 j ^ N) (fun j ↦ lam 2 j ^ N)
    (fun j ↦ lam 3 j ^ N) (p 0) (p 1) (p 2) (p 3)
    (fun j ↦ first (by norm_num : 0 + 1 ≤ 3) j.1) (fun j ↦ first (by norm_num : 1 + 1 ≤ 3) j.1)
    (fun j ↦ first (by norm_num : 2 + 1 ≤ 3) j.1)
    (by rw [s1]; exact totOf_pos W.cont_wt W.pos _ _ _)
    (by rw [s2, s4]; exact totOf_slice_sq W.back N 0 (by norm_num))
    (by rw [s2, s4]; exact totOf_slice_sq W.back N 1 (by norm_num))
    (by rw [s2, s4]; exact totOf_slice_sq W.back N 2 (by norm_num))
    (by rw [s1, s1]; exact totOf_slice_lin W N 0 (by norm_num))
    (by rw [s1, s1]; exact totOf_slice_lin W N 1 (by norm_num))
    (by rw [s1, s1]; exact totOf_slice_lin W N 2 (by norm_num))
    (sk 0 (by norm_num) (by norm_num)) (sk 1 (by norm_num) (by norm_num))
    (sk 2 (by norm_num) (by norm_num))
    (by rw [s1, s2]; exact hA)
  rw [s1, s2, s2, s4] at main
  exact main

end LawOfWays

/-! ## Weights that are reached by weights with finitely many ways -/

section Reached

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- the product of two weights: a way of it is a pair of ways -/
def Ways.mul (W W' : Ways G) : Ways G where
  way := W.way × W'.way
  fn γ g := W.fn γ.1 g * W'.fn γ.2 g
  wt u := W.wt u * W'.wt u
  cont γ := (W.cont γ.1).mul (W'.cont γ.2)
  split g h := by
    rw [W.split, W'.split, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
  conj h u := by rw [W.conj, W'.conj]
  pos u := mul_pos (W.pos u) (W'.pos u)

/-- a weight times a number -/
def Ways.scale (W : Ways G) {c : ℝ} (hc : 0 < c) : Ways G where
  way := W.way
  fn γ g := Real.sqrt c * W.fn γ g
  wt u := c * W.wt u
  cont γ := continuous_const.mul (W.cont γ)
  split g h := by
    rw [W.split, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have h1 : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
    linear_combination (-(W.fn γ g * W.fn γ h)) * h1
  conj h u := by rw [W.conj]
  pos u := mul_pos hc (W.pos u)

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- how much two ways have in common -/
def Ways.meet (W : Ways G) : Matrix W.way W.way ℝ :=
  fun γ δ ↦ ∫ u, W.fn γ u * W.fn δ u ∂(probHaar G)

omit [T2Space G] [SecondCountableTopology G] in
lemma Ways.meet_posSemidef (W : Ways G) : W.meet.PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext γ δ
    simp only [Matrix.conjTranspose_apply, star_trivial, Ways.meet]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ mul_comm _ _)
  · have hint : ∀ γ δ : W.way, Integrable (fun u : G ↦
        x γ * (W.fn γ u * W.fn δ u * x δ)) (probHaar G) := fun γ δ ↦
      continuous_integrable_probHaar (continuous_const.mul
        (((W.cont γ).mul (W.cont δ)).mul continuous_const))
    have h : star x ⬝ᵥ W.meet.mulVec x = ∫ u, (∑ γ, x γ * W.fn γ u) ^ 2 ∂(probHaar G) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Ways.meet, Finset.mul_sum]
      have e : ∀ u : G, (∑ γ, x γ * W.fn γ u) ^ 2
          = ∑ γ, ∑ δ, x γ * (W.fn γ u * W.fn δ u * x δ) := fun u ↦ by
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
      simp_rw [e]
      rw [integral_finsetSum _ fun γ _ ↦ integrable_finsetSum _ fun δ _ ↦ hint γ δ]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [integral_finsetSum _ fun δ _ ↦ hint γ δ]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [← integral_mul_const, ← integral_const_mul]
    rw [h]
    exact integral_nonneg fun u ↦ sq_nonneg _

omit [T2Space G] [SecondCountableTopology G] in
/-- the convolution of a weight with itself, way by way -/
lemma Ways.hconv_split (W : Ways G) (g h : G) :
    hconv G W.wt W.wt (g * h⁻¹) = ∑ γ, ∑ δ, W.meet γ δ * (W.fn γ g * W.fn δ h) := by
  have h1 : hconv G W.wt W.wt (g * h⁻¹)
      = ∫ y, W.wt (g * y⁻¹) * W.wt (y * h⁻¹) ∂(probHaar G) := by
    unfold hconv
    rw [← integral_mul_right_eq_self (μ := probHaar G)
      (fun y ↦ W.wt (g * h⁻¹ * y⁻¹) * W.wt y) h⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have : g * h⁻¹ * (y * h⁻¹)⁻¹ = g * y⁻¹ := by group
    rw [this]
  have e : ∀ y : G, W.wt (g * y⁻¹) * W.wt (y * h⁻¹)
      = ∑ γ, ∑ δ, W.fn γ y * W.fn δ y * (W.fn γ g * W.fn δ h) := fun y ↦ by
    rw [W.split, W.split, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
  have hint : ∀ γ δ : W.way, Integrable (fun y : G ↦
      W.fn γ y * W.fn δ y * (W.fn γ g * W.fn δ h)) (probHaar G) := fun γ δ ↦
    continuous_integrable_probHaar (((W.cont γ).mul (W.cont δ)).mul continuous_const)
  rw [h1]
  simp_rw [e]
  rw [integral_finsetSum _ fun γ _ ↦ integrable_finsetSum _ fun δ _ ↦ hint γ δ]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [integral_finsetSum _ fun δ _ ↦ hint γ δ]
  exact Finset.sum_congr rfl fun δ _ ↦ by rw [integral_mul_const]; rfl

omit [T2Space G] [SecondCountableTopology G] in
/-- the convolution of two weights that are nowhere zero is nowhere zero -/
lemma hconv_pos_of {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ u, 0 < f u)
    (hg0 : ∀ u, 0 < g u) (x : G) : 0 < hconv G f g x := by
  have hc : Continuous fun y : G ↦ f (x * y⁻¹) * g y :=
    (hf.comp (continuous_const.mul continuous_inv)).mul hg
  obtain ⟨y0, -, hy0⟩ := (isCompact_univ : IsCompact (Set.univ : Set G)).exists_isMinOn
    Set.univ_nonempty hc.continuousOn
  have hmono := integral_mono (integrable_const (f (x * y0⁻¹) * g y0))
    (continuous_integrable_probHaar hc) (fun y ↦ isMinOn_iff.mp hy0 y (Set.mem_univ y))
  have h1 : f (x * y0⁻¹) * g y0 ≤ hconv G f g x := by
    simpa [integral_const, hconv] using hmono
  exact lt_of_lt_of_le (mul_pos (hf0 _) (hg0 _)) h1

omit [T2Space G] [SecondCountableTopology G] in
lemma Ways.exists_root (W : Ways G) : ∃ B : Matrix W.way W.way ℝ, W.meet = B.conjTranspose * B := by
  classical
  have h := W.meet_posSemidef
  open scoped MatrixOrder in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨B, hB⟩

/-- **THE CONVOLUTION OF A WEIGHT WITH ITSELF HAS FINITELY MANY WAYS AGAIN.** -/
def Ways.conv (W : Ways G) : Ways G where
  way := W.way
  fn e g := ∑ γ, W.exists_root.choose e γ * W.fn γ g
  wt := hconv G W.wt W.wt
  cont e := continuous_finsetSum _ fun γ _ ↦ continuous_const.mul (W.cont γ)
  split g h := by
    rw [W.hconv_split]
    have hB := W.exists_root.choose_spec
    set B := W.exists_root.choose with hBdef
    have hM : ∀ γ δ, W.meet γ δ = ∑ e, B e γ * B e δ := fun γ δ ↦ by
      rw [hB, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [Matrix.conjTranspose_apply]
    calc ∑ γ, ∑ δ, W.meet γ δ * (W.fn γ g * W.fn δ h)
        = ∑ γ, ∑ δ, ∑ e, B e γ * W.fn γ g * (B e δ * W.fn δ h) := by
          refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [hM, Finset.sum_mul]
          exact Finset.sum_congr rfl fun e _ ↦ by ring
      _ = ∑ γ, ∑ e, ∑ δ, B e γ * W.fn γ g * (B e δ * W.fn δ h) :=
          Finset.sum_congr rfl fun γ _ ↦ Finset.sum_comm
      _ = ∑ e, ∑ γ, ∑ δ, B e γ * W.fn γ g * (B e δ * W.fn δ h) := Finset.sum_comm
      _ = ∑ e, (∑ γ, B e γ * W.fn γ g) * ∑ δ, B e δ * W.fn δ h :=
          Finset.sum_congr rfl fun e _ ↦ (Finset.sum_mul_sum _ _ _ _).symm
  conj h u := hconv_conj G W.conj W.conj h u
  pos u := hconv_pos_of W.cont_wt W.cont_wt W.pos W.pos u

omit [T2Space G] [SecondCountableTopology G] in
lemma hconv_le {f g : G → ℝ} {A B : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ u, 0 ≤ f u) (hg0 : ∀ u, 0 ≤ g u) (hA : ∀ u, f u ≤ A) (hB : ∀ u, g u ≤ B) (x : G) :
    hconv G f g x ≤ A * B := by
  have hc : Continuous fun y : G ↦ f (x * y⁻¹) * g y :=
    (hf.comp (continuous_const.mul continuous_inv)).mul hg
  have hmono := integral_mono (continuous_integrable_probHaar hc)
    (integrable_const (A * B)) (fun y ↦ mul_le_mul (hA _) (hB y) (hg0 y) ((hf0 1).trans (hA 1)))
  simpa [integral_const, hconv] using hmono

/-- **A WEIGHT THAT IS REACHED** by weights with finitely many ways: it is their limit at every
turn, and one number bounds them all. Wilson's weight is one of these (`reached_wilson`). -/
structure Reached (f : G → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ u, 0 < f u
  near : ∃ (W : ℕ → Ways G) (B : ℝ), (∀ K u, (W K).wt u ≤ B) ∧
    ∀ u, Tendsto (fun K ↦ (W K).wt u) atTop (𝓝 (f u))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma Reached.back {f : G → ℝ} (hf : Reached f) (u : G) : f u⁻¹ = f u := by
  obtain ⟨W, B, -, h⟩ := hf.near
  exact tendsto_nhds_unique (h u⁻¹) (by simpa only [Ways.back] using h u)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma Reached.conj {f : G → ℝ} (hf : Reached f) (h u : G) : f (h * u * h⁻¹) = f u := by
  obtain ⟨W, B, -, hW⟩ := hf.near
  exact tendsto_nhds_unique (hW (h * u * h⁻¹)) (by simpa only [Ways.conj] using hW u)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- the product of two reached weights is reached -/
lemma Reached.mul {f g : G → ℝ} (hf : Reached f) (hg : Reached g) :
    Reached fun u ↦ f u * g u := by
  obtain ⟨W, B, hB, hW⟩ := hf.near
  obtain ⟨W', B', hB', hW'⟩ := hg.near
  refine ⟨hf.cont.mul hg.cont, fun u ↦ mul_pos (hf.pos u) (hg.pos u),
    fun K ↦ (W K).mul (W' K), B * B', fun K u ↦ ?_, fun u ↦ (hW u).mul (hW' u)⟩
  exact mul_le_mul (hB K u) (hB' K u) ((W' K).pos u).le (((W K).pos u).le.trans (hB K u))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma Reached.scale {f : G → ℝ} (hf : Reached f) {c : ℝ} (hc : 0 < c) :
    Reached fun u ↦ c * f u := by
  obtain ⟨W, B, hB, hW⟩ := hf.near
  exact ⟨continuous_const.mul hf.cont, fun u ↦ mul_pos hc (hf.pos u), fun K ↦ (W K).scale hc,
    c * B, fun K u ↦ mul_le_mul_of_nonneg_left (hB K u) hc.le, fun u ↦ (hW u).const_mul c⟩

omit [T2Space G] in
/-- the convolution of a reached weight with itself is reached -/
lemma Reached.conv {f : G → ℝ} (hf : Reached f) : Reached (hconv G f f) := by
  obtain ⟨W, B, hB, hW⟩ := hf.near
  refine ⟨continuous_hconv G hf.cont hf.cont, hconv_pos_of hf.cont hf.cont hf.pos hf.pos,
    fun K ↦ (W K).conv, B * B, fun K u ↦ ?_, fun u ↦ ?_⟩
  · exact hconv_le (W K).cont_wt (W K).cont_wt (fun v ↦ ((W K).pos v).le)
      (fun v ↦ ((W K).pos v).le) (hB K) (hB K) u
  · change Tendsto (fun K ↦ ∫ y, (W K).wt (u * y⁻¹) * (W K).wt y ∂(probHaar G)) atTop
      (𝓝 (∫ y, f (u * y⁻¹) * f y ∂(probHaar G)))
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B * B) (fun K ↦ ?_)
      (integrable_const _) (fun K ↦ Filter.Eventually.of_forall fun y ↦ ?_)
      (Filter.Eventually.of_forall fun y ↦ (hW _).mul (hW y))
    · exact (((W K).cont_wt.comp (continuous_const.mul continuous_inv)).mul
        (W K).cont_wt).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_pos ((W K).pos _) ((W K).pos _)).le]
      exact mul_le_mul (hB K _) (hB K y) ((W K).pos y).le (((W K).pos y).le.trans (hB K y))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- **WILSON'S WEIGHT IS REACHED**, for every setting that is not negative. -/
theorem reached_wilson {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) :
    Reached fun u ↦ Real.exp (β * charPlaq G R u) := by
  have h1 : Reached fun u ↦ Real.exp (β * shiftedChar G R u) := by
    refine ⟨Real.continuous_exp.comp (continuous_const.mul (continuous_const.add
      (continuous_charPlaq G R))), fun u ↦ Real.exp_pos _, fun K ↦
      { way := PolyMode d K
        fn := polyModeFn G R β
        wt := wPoly G R β K
        cont := continuous_polyModeFn G R β
        split := wPoly_mul_inv_eq_sum G R hβ
        conj := wPoly_conj G R β K
        pos := fun u ↦ lt_of_lt_of_le one_pos (wPoly_bounds G R hβ K u).1 },
      Real.exp (β * (2 * (d : ℝ) + 1)), fun K u ↦ (wPoly_bounds G R hβ K u).2,
      fun u ↦ tendsto_wPoly G R β u⟩
  have h2 := h1.scale (Real.exp_pos (-(β * (d + 1))))
  refine (funext fun u ↦ ?_ : (fun u ↦ Real.exp (-(β * (d + 1))) * Real.exp (β * shiftedChar G R u))
    = fun u ↦ Real.exp (β * charPlaq G R u)) ▸ h2
  rw [← Real.exp_add]
  unfold shiftedChar
  congr 1; ring

end Reached

/-! ## The law for every reached weight, in the number of the library -/

section LawOfReached

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- the totals of the weights that come near go to the total -/
lemma tendsto_totalOf {V : Type*} [Fintype V] {f : G → ℝ} {W : ℕ → Ways G} {B : ℝ}
    (hB : ∀ K u, (W K).wt u ≤ B) (hW : ∀ u, Tendsto (fun K ↦ (W K).wt u) atTop (𝓝 (f u)))
    (mv : Fin 4 → V → V) :
    Tendsto (fun K ↦ totalOf (W K).wt mv) atTop (𝓝 (totalOf f mv)) := by
  unfold totalOf
  refine tendsto_integral_of_dominated_convergence
    (fun _ ↦ B ^ Fintype.card (V × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }))
    (fun K ↦ (continuous_boxOf (W K).cont_wt mv).aestronglyMeasurable) (integrable_const _)
    (fun K ↦ Filter.Eventually.of_forall fun U ↦ ?_)
    (Filter.Eventually.of_forall fun U ↦ tendsto_finsetProd _ fun p _ ↦ hW _)
  unfold boxOf
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun p _ ↦ ((W K).pos _).le)]
  exact (Finset.prod_le_prod₀ (fun p _ ↦ ((W K).pos _).le) fun p _ ↦ hB K _).trans_eq
    (by rw [Finset.prod_const, Finset.card_univ])

/-- What a box keeps when `f` is the weight of a square: twice the half box less the whole. -/
def keptOf (f : G → ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)] : ℝ :=
  2 * Real.log (totOf f N (fun _ ↦ 2 * N) 0) - Real.log (totOf f (2 * N) (fun _ ↦ 2 * N) 0)

omit [T2Space G] in
lemma tendsto_keptOf {f : G → ℝ} (hc : Continuous f) (h0 : ∀ u, 0 < f u) {W : ℕ → Ways G} {B : ℝ}
    (hB : ∀ K u, (W K).wt u ≤ B) (hW : ∀ u, Tendsto (fun K ↦ (W K).wt u) atTop (𝓝 (f u)))
    (N : ℕ) [NeZero N] [NeZero (2 * N)] :
    Tendsto (fun K ↦ keptOf (W K).wt N) atTop (𝓝 (keptOf f N)) := by
  have h : ∀ (L : ℕ) [NeZero L], Tendsto (fun K ↦ Real.log (totOf (W K).wt L (fun _ ↦ 2 * N) 0))
      atTop (𝓝 (Real.log (totOf f L (fun _ ↦ 2 * N) 0))) := fun L _ ↦
    (Real.continuousAt_log (totOf_pos hc h0 _ _ _).ne').tendsto.comp (tendsto_totalOf hB hW _)
  exact ((h N).const_mul 2).sub (h (2 * N))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma sides_none (N : ℕ) : (fun a ↦ 2 * hs 0 N a) = fun _ : Fin 3 ↦ 2 * N := by
  funext a; simp [hs]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma sides_all (N : ℕ) : (fun a ↦ 2 * hs 3 N a) = fun _ : Fin 3 ↦ 2 * (2 * N) := by
  funext a; simp [hs]

omit [T2Space G] [SecondCountableTopology G] in
lemma totOf_congr (f : G → ℝ) (L : ℕ) [NeZero L] {M₁ M₂ : Fin 3 → ℕ}
    [h1 : ∀ a, NeZero (M₁ a)] [h2 : ∀ a, NeZero (M₂ a)] (h : M₁ = M₂) :
    totOf f L M₁ 0 = totOf f L M₂ 0 := by
  subst h
  have hh : h1 = h2 := Subsingleton.elim _ _
  subst hh
  rfl

/-- the law for a weight with finitely many ways, in terms of what the boxes keep -/
theorem keptOf_law (W : Ways G) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    (hA : keptOf W.wt N ≤ 21 / 200) : keptOf W.wt (2 * N) ≤ 19 / 2 * keptOf W.wt N ^ 2 := by
  have h := totOf_law W N
  rw [totOf_congr W.wt N (sides_none N), totOf_congr W.wt (2 * N) (sides_none N),
    totOf_congr W.wt (2 * N) (sides_all N), totOf_congr W.wt (2 * (2 * N)) (sides_all N)] at h
  exact h hA

lemma keptOf_nonneg (W : Ways G) (N : ℕ) [NeZero N] [NeZero (2 * N)] : 0 ≤ keptOf W.wt N := by
  have h := totOf_double_le_sq W N (2 * N) rfl (fun _ ↦ 2 * N)
  have h1 := Real.log_le_log (totOf_pos W.cont_wt W.pos (2 * N) (fun _ ↦ 2 * N) 0) h
  rw [Real.log_pow] at h1
  push_cast at h1
  unfold keptOf
  linarith

lemma Reached.kept_nonneg {f : G → ℝ} (hf : Reached f) (N : ℕ) [NeZero N] [NeZero (2 * N)] :
    0 ≤ keptOf f N := by
  obtain ⟨W, B, hB, hW⟩ := hf.near
  exact ge_of_tendsto' (tendsto_keptOf hf.cont hf.pos hB hW N) fun K ↦ keptOf_nonneg (W K) N

/-- **THE DOUBLING LAW, FOR EVERY REACHED WEIGHT.** -/
theorem Reached.law {f : G → ℝ} (hf : Reached f) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] (hA : keptOf f N < 21 / 200) :
    keptOf f (2 * N) ≤ 19 / 2 * keptOf f N ^ 2 := by
  obtain ⟨W, B, hB, hW⟩ := hf.near
  have h1 := tendsto_keptOf hf.cont hf.pos hB hW N
  have h2 := tendsto_keptOf hf.cont hf.pos hB hW (2 * N)
  refine le_of_tendsto_of_tendsto h2 ((h1.pow 2).const_mul (19 / 2)) ?_
  exact (h1.eventually_lt_const hA).mono fun K hK ↦ keptOf_law (W K) N hK.le

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- without a turn the moves are the steps of the library -/
lemma turned_rest {L : ℕ} {M : Fin 3 → ℕ} (μ : Fin 4) (z : Site4D (cons4 L M)) :
    turned L M (turn M 0) μ z = shiftSite4D z μ := by
  have h0 : turn M 0 = 0 := by funext a; simp [turn]
  rw [h0]
  refine Fin.cases ?_ (fun a ↦ rfl) μ
  have h1 : ∀ (t : ZMod L) (x : Site3D M),
      turned L M 0 0 (consSite4D t x) = shiftSite4D (consSite4D t x) 0 := fun t x ↦ by
    rw [shiftSite4D_cons_zero, turned_zero_cons, add_zero, ite_self]
  have h3 : consSite4D (L := L) (M := M) (z 0) (Fin.tail z) = z := consSite4D_self_tail z
  exact (congrArg (turned L M 0 0) h3).symm.trans
    ((h1 _ _).trans (congrArg (fun w ↦ shiftSite4D w 0) h3))

omit [T2Space G] [SecondCountableTopology G] in
/-- the straight box is the box of the library -/
lemma totOf_exp (s : G → ℝ) (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    totOf (fun u ↦ Real.exp (s u)) L M 0 = wilsonPartition4D G s 1 (cons4 L M) := by
  unfold totOf totalOf wilsonPartition4D
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  unfold boxOf wilsonBoltzmann4D wilsonAction4D
  dsimp only
  rw [one_mul, Real.exp_sum]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  unfold FifteenDoubles4D.hol plaquetteHolonomy4D
  simp only [turned_rest]

omit [T2Space G] [SecondCountableTopology G] in
/-- What the box keeps is the number of the library, at the dial `1`. -/
lemma keptOf_exp (s : G → ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)] :
    keptOf (fun u ↦ Real.exp (s u)) N = swapDefect4D G s 1 N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : boxHalf4D N = cons4 N (fun _ ↦ 2 * N) := by
    funext μ; fin_cases μ <;> rfl
  have h2 : boxFull4D N = cons4 (2 * N) (fun _ ↦ 2 * N) := by
    funext μ; fin_cases μ <;> rfl
  unfold keptOf swapDefect4D
  simp only [hN, ↓reduceDIte, zero_le_one, sup_of_le_left]
  rw [wilsonPartition4D_congr_sides G h1, wilsonPartition4D_congr_sides G h2, totOf_exp, totOf_exp]

/-- **THE DOUBLING LAW FOR EVERY ENERGY WHOSE WEIGHT IS REACHED.** -/
theorem defect_double_le {s : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u)) (N : ℕ)
    (hA : swapDefect4D G s 1 N < 21 / 200) :
    swapDefect4D G s 1 (2 * N) ≤ 19 / 2 * swapDefect4D G s 1 N ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [swapDefect4D]
  have i1 : NeZero N := ⟨hN.ne'⟩
  have i2 : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero hN.ne'⟩
  have i3 : NeZero (2 * (2 * N)) := ⟨mul_ne_zero two_ne_zero i2.ne⟩
  rw [← keptOf_exp, ← keptOf_exp]
  rw [← keptOf_exp] at hA
  exact hs.law N hA

lemma defect_nonneg {s : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u)) (N : ℕ) :
    0 ≤ swapDefect4D G s 1 N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [swapDefect4D]
  have i1 : NeZero N := ⟨hN.ne'⟩
  have i2 : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero hN.ne'⟩
  rw [← keptOf_exp]
  exact hs.kept_nonneg N

end LawOfReached

/-! ## One cold box, and every larger box is cold -/

section EverySide

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The logarithm of the total of a straight box, as its length grows: a line, and a rest that is
never negative, never grows, and obeys the exchange of two lengths. -/
lemma Ways.log_structure (W : Ways G) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    ∃ (ℓ : ℝ) (ω : ℕ → ℝ),
      (∀ (n : ℕ) [NeZero n], Real.log (totOf W.wt n M 0) = n * ℓ + ω n) ∧
      (∀ n, 0 ≤ ω n) ∧ (∀ n n', n ≤ n' → ω n' ≤ ω n) ∧
      ∀ n p r, ω (n + p) + ω (n + r) ≤ ω n + ω (n + p + r) := by
  classical
  have hT := step_posSemidef M W
  set lam := hT.isHermitian.eigenvalues with hlam
  have ht : turn M 0 = 0 := by funext a; simp [turn]
  have htr : ∀ (n : ℕ) [NeZero n], totOf W.wt n M 0 = ∑ i, lam i ^ n := fun n _ ↦ by
    rw [totOf_eq_trace_pow W, ht, turnOf_zero, Matrix.mul_one,
      Aperanton.trace_pow_eq_sum_eigenvalues_pow _ hT.isHermitian]
  have h1 : 0 < ∑ i, lam i := by
    have h2 := totOf_pos W.cont_wt W.pos 1 M 0
    rw [htr 1] at h2
    simpa using h2
  have hne : (Finset.univ : Finset (SliceWay M W)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at h1
    simp at h1
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ lam hne
  have h0 : 0 < lam i₀ := by
    by_contra hle
    have : ∑ i, lam i ≤ 0 := Finset.sum_nonpos fun i hi ↦ (hi₀ i hi).trans (not_lt.mp hle)
    linarith
  obtain ⟨hge, hanti, hexch⟩ := log_powerSum_structure (fun i ↦ lam i / lam i₀)
    (fun i ↦ div_nonneg (hT.eigenvalues_nonneg i) h0.le)
    (fun i ↦ (div_le_one h0).mpr (hi₀ i (Finset.mem_univ i))) i₀ (div_self h0.ne')
  refine ⟨Real.log (lam i₀), fun n ↦ Real.log (∑ i, (lam i / lam i₀) ^ n), fun n _ ↦ ?_,
    fun n ↦ Real.log_nonneg (hge n), hanti, hexch⟩
  have e : totOf W.wt n M 0 = lam i₀ ^ n * ∑ i, (lam i / lam i₀) ^ n := by
    rw [htr n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow]
    field_simp
  rw [e, Real.log_mul (pow_ne_zero _ h0.ne') (lt_of_lt_of_le one_pos (hge n)).ne', Real.log_pow]

/-- the three laws of one side, for every reached weight -/
lemma Reached.axis_laws {f : G → ℝ} (hf : Reached f) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    {F : ℕ → ℝ} (hF : ∀ (n : ℕ) [NeZero n], F n = Real.log (totOf f n M 0)) :
    (∀ b b' : ℕ, 0 < b → b ≤ b' → (b : ℝ) * F b' ≤ b' * F b) ∧
    (∀ n p r : ℕ, 0 < n → F (n + p) + F (n + r) ≤ F n + F (n + p + r)) ∧
    (∀ a k : ℕ, 0 < a → 0 < k → (k : ℝ) * F (2 * a) ≤ F (k * a) + k * F a) := by
  obtain ⟨W, B, hB, hW⟩ := hf.near
  choose ℓ ω hlog h0 hanti hex using fun K : ℕ ↦ (W K).log_structure M
  have hlim : ∀ n : ℕ, 0 < n → Tendsto (fun K : ℕ ↦ (n : ℝ) * ℓ K + ω K n) atTop (𝓝 (F n)) := by
    intro n hn
    have : NeZero n := ⟨hn.ne'⟩
    rw [hF n]
    have h1 := (Real.continuousAt_log (totOf_pos hf.cont hf.pos n M 0).ne').tendsto.comp
      (tendsto_totalOf hB hW (turned n M (turn M 0)))
    exact h1.congr fun K ↦ hlog K n
  refine ⟨fun b b' hb hbb' ↦ ?_, fun n p r hn ↦ ?_, fun a k ha hk ↦ ?_⟩
  · refine le_of_tendsto_of_tendsto' ((hlim b' (by omega)).const_mul (b : ℝ))
      ((hlim b hb).const_mul (b' : ℝ)) fun K ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hanti K b b' hbb') (Nat.cast_nonneg (α := ℝ) b)
    have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hbb') (h0 K b)
    nlinarith
  · refine le_of_tendsto_of_tendsto' ((hlim (n + p) (by omega)).add (hlim (n + r) (by omega)))
      ((hlim n hn).add (hlim (n + p + r) (by omega))) fun K ↦ ?_
    have h1 := hex K n p r
    push_cast
    linarith
  · refine le_of_tendsto_of_tendsto' ((hlim (2 * a) (by omega)).const_mul (k : ℝ))
      ((hlim (k * a) (Nat.mul_pos hk ha)).add ((hlim a ha).const_mul (k : ℝ))) fun K ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hanti K a (2 * a) (by omega)) (Nat.cast_nonneg (α := ℝ) k)
    have h2 := h0 K (k * a)
    push_cast
    nlinarith

/-- The laws of the box in all its four sides, for every energy whose weight is reached. -/
theorem boxLaws_of_reached {s : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u)) :
    BoxLaws (boxLog G s 1) := by
  have hinv : ∀ u, s u⁻¹ = s u := fun u ↦ Real.exp_injective (hs.back u)
  have key : ∀ {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) [NeZero n],
      haveI := neZero_vec3 hb hc hd
      boxLog G s 1 n b c d = Real.log (totOf (fun u ↦ Real.exp (s u)) n ![b, c, d] 0) := by
    intro b c d hb hc hd n _
    have := neZero_vec3 hb hc hd
    have hn := Nat.pos_of_ne_zero (NeZero.ne n)
    have := neZero_vec4 hn hb hc hd
    rw [boxLog_pos G s 1 hn hb hc hd, totOf_exp]
    congr 1
  have none : ∀ {b c d : ℕ}, ¬ (0 < b ∧ 0 < c ∧ 0 < d) → ∀ n, boxLog G s 1 n b c d = 0 :=
    fun h n ↦ boxLog_of_not G s 1 fun h' ↦ h h'.2
  refine ⟨boxLog_swap01 G hinv 1, boxLog_swap12 G hinv 1, boxLog_swap23 G hinv 1, ?_, ?_, ?_⟩
  · intro a a' b c d ha haa'
    by_cases h : 0 < b ∧ 0 < c ∧ 0 < d
    · have := neZero_vec3 h.1 h.2.1 h.2.2
      exact (hs.axis_laws ![b, c, d] (F := fun n ↦ boxLog G s 1 n b c d)
        fun n _ ↦ key h.1 h.2.1 h.2.2 n).1 a a' ha haa'
    · simp [none h]
  · intro n p r b c d hn
    by_cases h : 0 < b ∧ 0 < c ∧ 0 < d
    · have := neZero_vec3 h.1 h.2.1 h.2.2
      exact (hs.axis_laws ![b, c, d] (F := fun n ↦ boxLog G s 1 n b c d)
        fun n _ ↦ key h.1 h.2.1 h.2.2 n).2.1 n p r hn
    · simp [none h]
  · intro a k b c d ha hk
    by_cases h : 0 < b ∧ 0 < c ∧ 0 < d
    · have := neZero_vec3 h.1 h.2.1 h.2.2
      exact (hs.axis_laws ![b, c, d] (F := fun n ↦ boxLog G s 1 n b c d)
        fun n _ ↦ key h.1 h.2.1 h.2.2 n).2.2 a k ha hk
    · simp [none h]

/-- from a side to its double what is kept grows by at most the factor `176` -/
lemma defect_le_176 {s : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u)) {m N : ℕ} (hm : 0 < m)
    (hmN : m ≤ N) (hN2 : N ≤ 2 * m) : swapDefect4D G s 1 N ≤ 176 * swapDefect4D G s 1 m := by
  have h : (m : ℝ) ^ 3 * swapDefect4D G s 1 N ≤ 22 * (N : ℝ) ^ 3 * swapDefect4D G s 1 m := by
    rw [swapDefect4D_eq_dfc G _ zero_le_one (lt_of_lt_of_le hm hmN),
      swapDefect4D_eq_dfc G _ zero_le_one hm]
    exact side_comparison_abstract (boxLaws_of_reached hs) hm hmN
  have h0 := defect_nonneg hs m
  have hNr : (N : ℝ) ≤ 2 * m := by exact_mod_cast hN2
  have hN3 : (N : ℝ) ^ 3 ≤ 8 * (m : ℝ) ^ 3 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg N) hNr 3).trans_eq (by ring)
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  refine le_of_mul_le_mul_left ?_ hm3
  nlinarith [mul_le_mul_of_nonneg_right hN3 h0]

/-- a comparison that is once under the bar dies out along the doublings -/
lemma dies_out {a : ℕ → ℝ} (h0 : ∀ i, 0 ≤ a i)
    (h1 : ∀ i, a i < 21 / 200 → a (i + 1) ≤ 19 / 2 * a i ^ 2) (h : a 0 < 21 / 200) :
    Tendsto a atTop (𝓝 0) := by
  have key : ∀ j, a j ≤ (399 / 400) ^ j * a 0 ∧ a j < 21 / 200 := by
    intro j
    induction j with
    | zero => simpa using h
    | succ j ih =>
      obtain ⟨h2, h3⟩ := ih
      have h4 := h1 _ h3
      have h5 : a (j + 1) ≤ 399 / 400 * a j := by
        refine h4.trans ?_
        have := h0 j
        nlinarith
      constructor
      · calc a (j + 1) ≤ 399 / 400 * a j := h5
          _ ≤ 399 / 400 * ((399 / 400) ^ j * a 0) := by gcongr
          _ = (399 / 400) ^ (j + 1) * a 0 := by rw [pow_succ]; ring
      · have := h0 j
        linarith
  have hlim : Tendsto (fun j : ℕ ↦ (399 / 400 : ℝ) ^ j * a 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (399 / 400 : ℝ) < 1)).mul_const (a 0)
  exact squeeze_zero h0 (fun j ↦ (key j).1) hlim

/-- and then it dies out over all sides -/
lemma dies_out_every_side {A : ℕ → ℝ} (h0 : ∀ M, 0 ≤ A M)
    (h1 : ∀ M, A M < 21 / 200 → A (2 * M) ≤ 19 / 2 * A M ^ 2)
    (h2 : ∀ m M, 0 < m → m ≤ M → M ≤ 2 * m → A M ≤ 176 * A m) {N : ℕ} (hN : 0 < N)
    (h : A N < 21 / 200) : Tendsto A atTop (𝓝 0) := by
  have t : Tendsto (fun i : ℕ ↦ A (2 ^ i * N)) atTop (𝓝 0) :=
    dies_out (fun i ↦ h0 _) (fun i hA ↦ by
      have := h1 _ hA
      rwa [← mul_assoc, ← pow_succ'] at this) (by simpa using h)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨i₀, hi⟩ := eventually_atTop.mp
    (t.eventually_lt_const (show (0 : ℝ) < ε / 176 by positivity))
  refine ⟨2 ^ i₀ * N, fun M hM ↦ ?_⟩
  obtain ⟨k, hk1, hk2⟩ := exists_dyadic_bracket hN
    ((Nat.le_mul_of_pos_left N (by positivity)).trans hM)
  have hk : i₀ ≤ k := by
    by_contra hlt
    have h3 : 2 ^ (k + 1) * N ≤ 2 ^ i₀ * N :=
      Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have h4 := h2 (2 ^ k * N) M (by positivity) hk1 (by
    have e : 2 ^ (k + 1) * N = 2 * (2 ^ k * N) := by ring
    omega)
  have h5 := hi k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 M)]
  linarith

/-- **A COLD BOX** at the energy `s` of a square: it keeps less than `21/200`, a little more than a
tenth. -/
def Cold (s : G → ℝ) : Prop := ∃ N : ℕ, 0 < N ∧ swapDefect4D G s 1 N < 21 / 200

/-- **ONE COLD BOX, AND LARGE BOXES OF EVERY SIDE KEEP AS LITTLE AS WE LIKE.** -/
theorem Cold.dies {s : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u)) (h : Cold s) :
    Tendsto (fun N : ℕ ↦ swapDefect4D G s 1 N) atTop (𝓝 0) := by
  obtain ⟨N, hN, hA⟩ := h
  exact dies_out_every_side (defect_nonneg hs) (fun M ↦ defect_double_le hs M)
    (fun m M hm h1 h2 ↦ defect_le_176 hs hm h1 h2) hN hA

end EverySide

/-! ## A zoom keeps a weight reached -/

section Zoom

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- the energy of a weight that is reached is continuous -/
lemma Reached.cont_energy {s : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u)) : Continuous s := by
  have h := hs.cont.log fun u ↦ (Real.exp_pos (s u)).ne'
  simpa only [Real.log_exp] using h

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- and it does not see a change of the frame -/
lemma Reached.conj_energy {s : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u)) (h u : G) :
    s (h * u * h⁻¹) = s u :=
  Real.exp_injective (hs.conj h u)

omit [T2Space G] [SecondCountableTopology G] in
/-- the setting can be written into the energy -/
lemma defect_setting (s : G → ℝ) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    swapDefect4D G (fun u ↦ β * s u) 1 N = swapDefect4D G s β N := by
  have h : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)],
      wilsonPartition4D G (fun u ↦ β * s u) 1 M = wilsonPartition4D G s β M := fun M _ ↦ by
    unfold wilsonPartition4D wilsonBoltzmann4D wilsonAction4D
    simp only [one_mul, Finset.mul_sum]
  unfold swapDefect4D
  simp only [zero_le_one, sup_of_le_left, max_eq_left hβ, h]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- four squares on one: the weight to the fourth power is reached -/
lemma Reached.four {s : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u)) :
    Reached fun u ↦ Real.exp (4 * s u) := by
  have h := (hs.mul hs).mul (hs.mul hs)
  refine (funext fun u ↦ ?_ : (fun u ↦ Real.exp (s u) * Real.exp (s u) *
    (Real.exp (s u) * Real.exp (s u))) = fun u ↦ Real.exp (4 * s u)) ▸ h
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

omit [T2Space G] in
/-- **A ZOOM KEEPS A WEIGHT REACHED.** One zoom lays four squares on one (four times the energy) and
joins four of the thick squares to one coarse square (the convolution, taken four times). -/
theorem Reached.zoom {s : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u)) :
    Reached fun u ↦ Real.exp (Real.log
      (hconv G (hconv G (fun x ↦ Real.exp (4 * s x)) fun x ↦ Real.exp (4 * s x))
        (hconv G (fun x ↦ Real.exp (4 * s x)) fun x ↦ Real.exp (4 * s x)) u)) := by
  have h := hs.four.conv.conv
  exact (funext fun u ↦ (Real.exp_log (h.pos u)).symm) ▸ h

end Zoom

/-! ## Cold passes back through a step, and each step stands alone -/

section Back

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **WHAT ONE STEP MAY LOSE.** The step goes from the energy `s` to the energy `s'` and halves the
box. In boxes as large as we like, the box of twice the side keeps before the step at most a fixed
multiple of what the box keeps after it, and a number under `21/200` besides. The multiple `c` may
be as large as one likes; it may not grow with the box. -/
def LosesLessThanATenth (s s' : G → ℝ) : Prop :=
  ∃ c ℓ : ℝ, ℓ < 21 / 200 ∧ ∃ᶠ N : ℕ in atTop,
    swapDefect4D G s 1 (2 * N) ≤ c * swapDefect4D G s' 1 N + ℓ

/-- **ONE STEP ALONE.** Let there be a cold box after the step. If the step loses less than a tenth,
and be it only in boxes as large as we like, there is a cold box before it. The reason: after the
step large boxes keep as little as we like, so a fixed multiple of it is soon under every bar.
Nothing is asked of any other step. -/
theorem cold_back_through_a_step {s s' : G → ℝ} (hs' : Reached fun u ↦ Real.exp (s' u))
    (h : Cold s') (loss : LosesLessThanATenth s s') : Cold s := by
  obtain ⟨c, ℓ, hℓ, loss⟩ := loss
  have h1 := (((h.dies hs').const_mul c).add_const ℓ).eventually_lt_const
    (show c * 0 + ℓ < 21 / 200 by linarith)
  obtain ⟨N, hN, hN', hN0⟩ := (loss.and_eventually (h1.and (eventually_gt_atTop 0))).exists
  exact ⟨2 * N, by omega, lt_of_le_of_lt hN hN'⟩

/-- **AND IT IS EXACT.** When there is a cold box after the step, there is one before it if and only
if the step loses less than a tenth in boxes as large as we like. -/
theorem cold_back_iff {s s' : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u))
    (hs' : Reached fun u ↦ Real.exp (s' u)) (h : Cold s') :
    Cold s ↔ LosesLessThanATenth s s' := by
  refine ⟨fun hc ↦ ⟨1, 1 / 20, by norm_num, ?_⟩, cold_back_through_a_step hs' h⟩
  have h1 := ((hc.dies hs).comp (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num))).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / 20 by norm_num))
  refine (h1.mono fun N hN ↦ ?_).frequently
  have h2 := defect_nonneg hs' N
  simp only [Function.comp_apply, id_eq] at hN
  linarith

/-- **EACH STEP STANDS ALONE.** Take any row of energies `s 0, …, s n` whose weights are reached.
Let the last have a cold box, and let each step lose less than a tenth, with numbers and sizes of
its own. Then every one of them has a cold box. No sum of the losses and no product of the factors
is taken, no number is shared by two steps, and their count does not matter. -/
theorem cold_of_each_step {s : ℕ → G → ℝ} (hs : ∀ k, Reached fun u ↦ Real.exp (s k u)) {n : ℕ}
    (hn : Cold (s n)) (loss : ∀ k < n, LosesLessThanATenth (s k) (s (k + 1))) :
    ∀ k ≤ n, Cold (s k) := by
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => exact hn
  | of_succ k hk ih => exact cold_back_through_a_step (hs (k + 1)) ih (loss k hk)

/-- **ALL OF THEM ARE COLD EXACTLY IF EACH STEP LOSES LESS THAN A TENTH**, for a row that is cold
from some place on. -/
theorem cold_iff_each_step {s : ℕ → G → ℝ} (hs : ∀ k, Reached fun u ↦ Real.exp (s k u))
    (hend : ∃ n, ∀ k ≥ n, Cold (s k)) :
    (∀ k, Cold (s k)) ↔ ∀ k, LosesLessThanATenth (s k) (s (k + 1)) := by
  refine ⟨fun h k ↦ (cold_back_iff (hs k) (hs (k + 1)) (h (k + 1))).mp (h k), fun h k ↦ ?_⟩
  obtain ⟨n, hn⟩ := hend
  exact cold_of_each_step hs (n := max n k) (hn _ (le_max_left n k)) (fun j _ ↦ h j) k
    (le_max_right n k)

/-- Past the place where the row is cold for good, a step loses less than a tenth by itself. -/
theorem late_steps_lose_little {s : ℕ → G → ℝ} (hs : ∀ k, Reached fun u ↦ Real.exp (s k u))
    (hend : ∃ n, ∀ k ≥ n, Cold (s k)) :
    ∃ n, ∀ k ≥ n, LosesLessThanATenth (s k) (s (k + 1)) := by
  obtain ⟨n, hn⟩ := hend
  exact ⟨n, fun k hk ↦ (cold_back_iff (hs k) (hs (k + 1)) (hn (k + 1) (by omega))).mp (hn k hk)⟩

/-- **THE CONTROL: ONE STEP UNDOES THE COLD.** Let the row be cold from some place on, but not at
its beginning. Then there is one step with every box keeping at least `21/200` before it, and large
boxes keeping as little as we like after it. That step loses a tenth or more, and no factor makes up
for it. A proof that uses nothing but the cold end would prove too much. -/
theorem one_step_undoes_the_cold {s : ℕ → G → ℝ} (hs : ∀ k, Reached fun u ↦ Real.exp (s k u))
    (hend : ∃ n, ∀ k ≥ n, Cold (s k)) (h0 : ¬ Cold (s 0)) :
    ∃ k, (∀ M : ℕ, 0 < M → 21 / 200 ≤ swapDefect4D G (s k) 1 M) ∧
      Tendsto (fun M : ℕ ↦ swapDefect4D G (s (k + 1)) 1 M) atTop (𝓝 0) ∧
      ¬ LosesLessThanATenth (s k) (s (k + 1)) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hend = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h1 ↦
    h0 (Nat.find_spec hend 0 (by omega))
  have h2 : ∀ j ≥ k + 1, Cold (s j) := by
    have := Nat.find_spec hend
    rwa [hk] at this
  have h3 : ¬ Cold (s k) := fun hc ↦
    Nat.find_min hend (show k < Nat.find hend by omega) fun j hj ↦ by
      rcases eq_or_lt_of_le hj with rfl | hj
      · exact hc
      · exact h2 j hj
  refine ⟨k, fun M hM ↦ ?_, (h2 (k + 1) le_rfl).dies (hs (k + 1)), fun hl ↦
    h3 (cold_back_through_a_step (hs (k + 1)) (h2 (k + 1) le_rfl) hl)⟩
  by_contra hlt
  exact h3 ⟨M, hM, not_le.mp hlt⟩

/-- **THE SAME WITH EVERY BOX NAMED.** Let the last box keep at most `1/38`. Let each step lose so
little that, in the one box of side `4 ^ m * N` with `k + m + 1 = n`, at most `1/38` after the step
means at most `1/19` before it. A factor of at most two does it, and so does a loss of at most
`1/38`. Then the box of side `4 ^ n * N` keeps at most `1/38` at the first energy. -/
theorem cold_of_each_step_at_one_box {s : ℕ → G → ℝ}
    (hs : ∀ k, Reached fun u ↦ Real.exp (s k u)) {N n : ℕ}
    (hn : swapDefect4D G (s n) 1 N ≤ 1 / 38)
    (loss : ∀ k m, k + m + 1 = n → swapDefect4D G (s (k + 1)) 1 (4 ^ m * N) ≤ 1 / 38 →
      swapDefect4D G (s k) 1 (2 * (4 ^ m * N)) ≤ 1 / 19) :
    swapDefect4D G (s 0) 1 (4 ^ n * N) ≤ 1 / 38 := by
  have key : ∀ m k, k + m = n → swapDefect4D G (s k) 1 (4 ^ m * N) ≤ 1 / 38 := by
    intro m
    induction m with
    | zero => rintro k rfl; simpa using hn
    | succ m ih =>
      intro k hk
      have h3 := defect_nonneg (hs k) (2 * (4 ^ m * N))
      have h4 := loss k m (by omega) (ih (k + 1) (by omega))
      have h5 := defect_double_le (hs k) (2 * (4 ^ m * N)) (lt_of_le_of_lt h4 (by norm_num))
      have h6 : 4 ^ (m + 1) * N = 2 * (2 * (4 ^ m * N)) := by rw [pow_succ]; ring
      rw [h6]
      refine h5.trans ?_
      nlinarith
  simpa using key n 0 (by omega)

/-- **AND FOR FACTORS, EVERY BOX NAMED.** Let the last box be at the bar `1/80` of the library. Let
each step multiply by at most eight what the one box of side `2 * (4 ^ m * N)`, with
`k + m + 1 = n`, keeps after it. Then the box of side `4 ^ n * N` is at the bar `1/80` at the first
energy. The factors are not multiplied with each other: under the bar one doubling takes off more
than a factor of eight. -/
theorem cold_of_each_factor_at_one_box {s : ℕ → G → ℝ}
    (hs : ∀ k, Reached fun u ↦ Real.exp (s k u)) {N n : ℕ}
    (hn : swapDefect4D G (s n) 1 N ≤ 1 / 80)
    (h : ∀ k m, k + m + 1 = n → swapDefect4D G (s k) 1 (2 * (2 * (4 ^ m * N)))
      ≤ 8 * swapDefect4D G (s (k + 1)) 1 (2 * (4 ^ m * N))) :
    swapDefect4D G (s 0) 1 (4 ^ n * N) ≤ 1 / 80 := by
  have key : ∀ m k, k + m = n → swapDefect4D G (s k) 1 (4 ^ m * N) ≤ 1 / 80 := by
    intro m
    induction m with
    | zero => rintro k rfl; simpa using hn
    | succ m ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      have h2 := defect_nonneg (hs (k + 1)) (4 ^ m * N)
      have h3 := defect_double_le (hs (k + 1)) (4 ^ m * N) (lt_of_le_of_lt h1 (by norm_num))
      have h4 := h k m (by omega)
      have h5 : 4 ^ (m + 1) * N = 2 * (2 * (4 ^ m * N)) := by rw [pow_succ]; ring
      rw [h5]
      nlinarith
  simpa using key n 0 (by omega)

end Back

/-! ## The step along the dial, with the same freedom -/

section LongSteps

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **A STEP TO THE RIGHT MAY LOSE ANYTHING UNDER A TENTH, IN LARGE BOXES.** Let one box be cold at
`y₀`. Let there be one length `h > 0`, so that from every setting `y ≥ y₀` with a cold box one can
go at least `h` further along the dial, with a fixed factor and a loss under a tenth, in boxes that
are as large as we like. The numbers and the size may change from step to step. Then there are cold
boxes beyond every bound. -/
theorem cold_beyond_every_bound_of_long_steps {d : ℕ} (R : ContUnitaryRep G d) {y₀ h : ℝ}
    (hh : 0 < h) (h0 : ∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) y₀ N < 21 / 200)
    (step : ∀ y, y₀ ≤ y → (∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) y N < 21 / 200) →
      ∃ y', y + h ≤ y' ∧ ∃ c ℓ : ℝ, ℓ < 21 / 200 ∧ ∃ᶠ N : ℕ in atTop,
        swapDefect4D G (charPlaq G R) y' (2 * N) ≤ c * swapDefect4D G (charPlaq G R) y N + ℓ)
    (B : ℝ) :
    ∃ y, B ≤ y ∧ ∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) y N ≤ 1 / 80 := by
  have dies : ∀ y, (∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) y N < 21 / 200) →
      Tendsto (fun N : ℕ ↦ swapDefect4D G (charPlaq G R) y N) atTop (𝓝 0) := by
    rintro y ⟨N, hN, hA⟩
    exact dies_out_every_side (kept_nonneg G R y) (fun M ↦ swapDefect4D_double_le G R y M)
      (fun m M hm h1 h2 ↦ Aperanton.SwapDefectEverySide.swapDefect4D_le_176 G R y hm h1 h2) hN hA
  have chain : ∀ k : ℕ, ∃ y, y₀ + k * h ≤ y ∧
      ∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) y N < 21 / 200 := by
    intro k
    induction k with
    | zero => exact ⟨y₀, by simp, h0⟩
    | succ k ih =>
      obtain ⟨y, h1, h2⟩ := ih
      have hy : y₀ ≤ y := by
        have : (0 : ℝ) ≤ k * h := by positivity
        linarith
      obtain ⟨y', h3, c, ℓ, hℓ, hf⟩ := step y hy h2
      have h4 := (((dies y h2).const_mul c).add_const ℓ).eventually_lt_const
        (show c * 0 + ℓ < 21 / 200 by linarith)
      obtain ⟨N, hN, hN', hN0⟩ := (hf.and_eventually (h4.and (eventually_gt_atTop 0))).exists
      exact ⟨y', by push_cast; linarith, 2 * N, by omega, lt_of_le_of_lt hN hN'⟩
  obtain ⟨k, hk⟩ := exists_nat_ge ((B - y₀) / h)
  obtain ⟨y, h1, h2⟩ := chain k
  obtain ⟨N, hN, hN0⟩ := (((dies y h2).eventually_le_const
    (show (0 : ℝ) < 1 / 80 by norm_num)).and (eventually_gt_atTop 0)).exists
  refine ⟨y, ?_, N, hN0, hN⟩
  rw [div_le_iff₀ hh] at hk
  linarith

end LongSteps

/-! ## A group and its image have the same boxes -/

section Pull

variable {G G' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [CompactSpace G'] [T2Space G'] [SecondCountableTopology G'] [MeasurableSpace G'] [BorelSpace G']
  (π : G →* G') (hπ : Continuous π) (hμ : Measure.map π (probHaar G) = probHaar G')

include hπ hμ

omit [T2Space G] [SecondCountableTopology G] [T2Space G'] [SecondCountableTopology G'] in
/-- a convolution on the image, read on the group -/
lemma hconv_pull {f g : G' → ℝ} (hf : Continuous f) (hg : Continuous g) (x : G) :
    hconv G (fun u ↦ f (π u)) (fun u ↦ g (π u)) x = hconv G' f g (π x) := by
  have hc : Continuous fun y : G' ↦ f (π x * y⁻¹) * g y :=
    (hf.comp (continuous_const.mul continuous_inv)).mul hg
  unfold hconv
  rw [← hμ, integral_map hπ.aemeasurable (by rw [hμ]; exact hc.aestronglyMeasurable)]
  simp only [map_mul, map_inv]

omit [T2Space G] [SecondCountableTopology G] [T2Space G'] in
/-- what a box keeps on the image, read on the group -/
lemma defect_pull {s : G' → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ) :
    swapDefect4D G (fun u ↦ s (π u)) β N = swapDefect4D G' s β N := by
  have key : ∀ (y : ℝ) (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)],
      wilsonPartition4D G (fun u ↦ s (π u)) y M = wilsonPartition4D G' s y M := by
    intro y M _
    have hmp : MeasurePreserving (fun (U : Link4D M → G) (e : Link4D M) ↦ π (U e))
        (linkHaar4D G M) (linkHaar4D G' M) :=
      measurePreserving_pi (fun _ : Link4D M ↦ probHaar G) (fun _ : Link4D M ↦ probHaar G')
        fun _ ↦ ⟨hπ.measurable, hμ⟩
    unfold wilsonPartition4D
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact (continuous_wilsonBoltzmann4D G' hs y).aestronglyMeasurable)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    unfold wilsonBoltzmann4D wilsonAction4D
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold plaquetteHolonomy4D
    simp only [map_mul, map_inv]
  unfold swapDefect4D
  simp only [key]

end Pull

end

end Aperanton.EachZoom4D
