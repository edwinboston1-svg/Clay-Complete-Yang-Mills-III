/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.EvenChainsOfKernelsUnderAFiniteGroupOfTurns4D
import Aperanton.CentreFluxSU2Sectors4D

/-!
# A side of the torus is doubled, with the central turns of the planes that contain it

Namespace `Aperanton.DoublingOfASideOfTheTorusWithTheTurnsOfItsPlanes4D`.

## What it binds

A compact group `G`, the product Haar measure of the links of the torus of sides `N 0, ..., N 3`,
and SIX PLANE WEIGHTS `w p : G → ℝ`, one for each coordinate plane `p`, continuous class functions
with `w p u⁻¹ = w p u` and `w p ≥ 0` (`IsPlaneWeight`). A CENTRAL TWIST `τ p` in every plane:
`cornerPartition G N w τ` is the partition function in which the plaquettes `(x, (a, b))` with
`x a = 0` and `x b = 0` see `w p (τ p * u)` in the place of `w p u`. The weight of Wilson
`exp (β * s u)` is the case of six equal weights; there `cornerPartition` is the twisted partition
function `twPartition` of the library.

## What it proves

1. `plaqPartition_perm_axes`, `cornerPartition_perm`: a permutation of the four axes, for one weight
   on every plaquette and for the plane weights with their twists. A plane whose orientation is
   reversed carries the inverse twist.
2. `cornerPartition_double`: ONE SIDE. The side `N d` is even and `N₂` is `N` with this side
   doubled; `ρ` is a central twist of the planes that do not contain the axis `d`; `τ a`, for `a` in
   a finite abelian group `A`, are central twists of the planes that contain `d`, multiplicative in
   `a`. Then `card A * Z (N₂, ρ) ≤ ∑ a, Z (N, ρ * τ a) ^ 2`.
3. `cornerPartition_halfBox_le`: THREE SIDES. For an even `N`, a finite abelian group `B` and a
   homomorphism `ζ` of `B` to the centre of `G`, the partition function of the box
   `(N, 2 N, 2 N, 2 N)` is at most
   `(∑ a, ((∑ b c, ((∑ d e g, Z a b c d e g ^ 2) / B ^ 3) ^ 2) / B ^ 2) ^ 2) / B`, where
   `Z a b c d e g` is the partition function of the torus `N ^ 4` with the twists `ζ a` in the plane
   `(0, 3)`, `ζ b` in `(0, 2)`, `ζ c` in `(2, 3)`, `ζ d` in `(0, 1)`, `ζ e` in `(1, 2)` and `ζ g`
   in `(1, 3)`, and `B` stands for its order.
4. `wilsonPartition4D_halfBox_le`, `su2_halfBox_le`, `su2_swapDefect4D_le_torus`: the same for the
   weight of Wilson at every real coupling, for the character of the fundamental representation of
   SU(2) with the twists `-1`, and as a bound for the reading `swapDefect4D` of the box, for every
   `β ≥ 0` and every even `N`.

## The proof

Item 2 for the axis `0` is `plaqPartition_double_le`: the twists of the planes `(0, b)` are the
turns of the links of the slice, and `ρ` is a part of the weight of the slice, the same at every
time. The other axes follow by the exchange of the axes `0` and `d`. In item 3 the axis `3` is
halved first with the turn of the plane `(0, 3)` alone, then the axis `2` with the turns of `(0, 2)`
and `(2, 3)`, then the axis `1` with the turns of its three planes: at every step the planes that
contain the axis carry no twist yet.

## The use

For the box of side `N = 2` the right side holds the 64 partition functions of the torus `2 ^ 4`
alone, at the same coupling. The parts of the six windings are kept apart, so no part of the size of
one winding is counted in the square of the whole.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.CentreFluxSwapSplit4D Aperanton.ClayYangMillsDefs
open Aperanton.EvenChainsOfKernelsUnderAFiniteGroupOfTurns4D
open Aperanton.CentreFluxSU2Sectors4D

namespace Aperanton.DoublingOfASideOfTheTorusWithTheTurnsOfItsPlanes4D

noncomputable section

/-! ## Part 1. Planes, plane weights and twists at the corners of the planes -/

/-- The six coordinate planes. -/
abbrev Pl : Type := { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

/-- The plane of the axis `0` and the space axis `b`. -/
def timePl (b : Fin 3) : Pl := ⟨(0, Fin.succ b), Fin.succ_pos b⟩

/-- The plane of two space axes. -/
def spacePl (ab : { ab : Fin 3 × Fin 3 // ab.1 < ab.2 }) : Pl :=
  ⟨(Fin.succ ab.1.1, Fin.succ ab.1.2), Fin.succ_lt_succ_iff.mpr ab.2⟩

/-- The central factor that a plaquette sees: the twist of its plane where the plaquette leaves the
origin of the plane, and `1` elsewhere. -/
def corner {C : Type*} [One C] {N : Fin 4 → ℕ} (τ : Pl → C) (p : Plaquette4D N) : C :=
  if p.1 p.2.1.1 = 0 ∧ p.1 p.2.1.2 = 0 then τ p.2 else 1

section Weights

variable (G : Type*) [Group G] [TopologicalSpace G]

variable {G} in
/-- Six continuous class functions, equal at `u` and `u⁻¹`, that are nowhere negative. -/
structure IsPlaneWeight (w : Pl → G → ℝ) : Prop where
  cont : ∀ p, Continuous (w p)
  cls : ∀ p (a u : G), w p (a * u * a⁻¹) = w p u
  inv : ∀ p (u : G), w p u⁻¹ = w p u
  nonneg : ∀ p u, 0 ≤ w p u

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The partition function of six plane weights with a central twist in every plane. -/
def cornerPartition (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (w : Pl → G → ℝ) (τ : Pl → G) : ℝ :=
  plaqPartition G N (fun p u ↦ w p.2 (corner τ p * u))

lemma cornerPartition_nonneg (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {w : Pl → G → ℝ}
    (hw : IsPlaneWeight w) (τ : Pl → G) : 0 ≤ cornerPartition G N w τ :=
  integral_nonneg fun _ ↦ Finset.prod_nonneg fun p _ ↦ hw.nonneg p.2 _

/-! ## Part 2. The permutations of the axes -/

variable {G} in
/-- **One weight for each plaquette under a permutation of the axes.** -/
theorem plaqPartition_perm_axes (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (σ : Equiv.Perm (Fin 4))
    [∀ μ, NeZero ((N ∘ σ) μ)] {W : Plaquette4D N → G → ℝ} {W' : Plaquette4D (N ∘ σ) → G → ℝ}
    (hpres : ∀ (y : Site4D N) (a c : Fin 4) (hac : a < c) (hlt : σ a < σ c) (u : G),
      W (y, ⟨(σ a, σ c), hlt⟩) u = W' (permSitePull σ y, ⟨(a, c), hac⟩) u)
    (hrev : ∀ (y : Site4D N) (a c : Fin 4) (hac : a < c) (hgt : σ c < σ a) (u : G),
      W (y, ⟨(σ c, σ a), hgt⟩) u⁻¹ = W' (permSitePull σ y, ⟨(a, c), hac⟩) u) :
    plaqPartition G (N ∘ σ) W' = plaqPartition G N W := by
  have hmp : MeasurePreserving (permLinkConfig G (N := N) σ)
      (linkHaar4D G (N ∘ σ)) (linkHaar4D G N) := by
    unfold linkHaar4D permLinkConfig
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Link4D N ↦ probHaar G)
      ((permSitePull (N := N) σ).symm.prodCongr σ)
  unfold plaqPartition
  rw [← hmp.integral_comp' (fun U ↦ ∏ p, W p (plaquetteHolonomy4D U p))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change ∏ p, W' p (plaquetteHolonomy4D U p) =
    ∏ p, W p (plaquetteHolonomy4D (permLinkConfig G σ U) p)
  set ePlaq : Plaquette4D (N ∘ σ) ≃ Plaquette4D N :=
    (permSitePull (N := N) σ).symm.prodCongr (permPlane4D σ)
  rw [← Equiv.prod_comp ePlaq (fun p : Plaquette4D N ↦
    W p (plaquetteHolonomy4D (permLinkConfig G σ U) p))]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rcases p with ⟨x, ⟨⟨a, c⟩, hac⟩⟩
  obtain ⟨y, rfl⟩ := (permSitePull (N := N) σ).surjective x
  by_cases hlt : σ a < σ c
  · have he : ePlaq (permSitePull σ y, ⟨(a, c), hac⟩) = (y, ⟨(σ a, σ c), hlt⟩) := by
      simp [ePlaq, permPlane4D, hlt]
    have hhol : plaquetteHolonomy4D (permLinkConfig G σ U)
          ((y, ⟨(σ a, σ c), hlt⟩) : Plaquette4D N) =
        plaquetteHolonomy4D U
          ((permSitePull σ y, ⟨(a, c), hac⟩) : Plaquette4D (N ∘ σ)) := by
      simp only [plaquetteHolonomy4D]
      rw [permLinkConfig_apply G σ U y a,
        permLinkConfig_apply G σ U (shiftSite4D y (σ a)) c,
        permLinkConfig_apply G σ U (shiftSite4D y (σ c)) a,
        permLinkConfig_apply G σ U y c,
        permSitePull_shift σ y a, permSitePull_shift σ y c]
    rw [he, hhol, hpres y a c hac hlt]
  · have hgt : σ c < σ a := lt_of_le_of_ne (not_lt.mp hlt)
      (fun heq ↦ (ne_of_lt hac) (σ.injective heq.symm))
    have he : ePlaq (permSitePull σ y, ⟨(a, c), hac⟩) = (y, ⟨(σ c, σ a), hgt⟩) := by
      simp [ePlaq, permPlane4D, hlt]
    have hhol : plaquetteHolonomy4D (permLinkConfig G σ U)
          ((y, ⟨(σ c, σ a), hgt⟩) : Plaquette4D N) =
        (plaquetteHolonomy4D U
          ((permSitePull σ y, ⟨(a, c), hac⟩) : Plaquette4D (N ∘ σ)))⁻¹ := by
      simp only [plaquetteHolonomy4D]
      rw [permLinkConfig_apply G σ U y c,
        permLinkConfig_apply G σ U (shiftSite4D y (σ c)) a,
        permLinkConfig_apply G σ U (shiftSite4D y (σ a)) c,
        permLinkConfig_apply G σ U y a,
        permSitePull_shift σ y c, permSitePull_shift σ y a]
      group
    rw [he, hhol, hrev y a c hac hgt]

variable {G}

/-- The twists of the planes after a permutation of the axes; a plane whose orientation is reversed
gets the inverse. -/
def permTwist (σ : Equiv.Perm (Fin 4)) (τ : Pl → G) (p : Pl) : G :=
  if σ p.1.1 < σ p.1.2 then τ (permPlane4D σ p) else (τ (permPlane4D σ p))⁻¹

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma permTwist_mem_center (σ : Equiv.Perm (Fin 4)) {τ : Pl → G}
    (hτ : ∀ p, τ p ∈ Subgroup.center G) (p : Pl) : permTwist σ τ p ∈ Subgroup.center G := by
  unfold permTwist
  split_ifs
  · exact hτ _
  · exact Subgroup.inv_mem _ (hτ _)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma permTwist_mul (σ : Equiv.Perm (Fin 4)) {ρ : Pl → G} (hρ : ∀ p, ρ p ∈ Subgroup.center G)
    (τ : Pl → G) (p : Pl) :
    permTwist σ (fun q ↦ ρ q * τ q) p = permTwist σ ρ p * permTwist σ τ p := by
  unfold permTwist
  by_cases h : σ p.1.1 < σ p.1.2
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, _root_.mul_inv_rev]
    exact Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (hρ _)) _

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma permTwist_eq_one (σ : Equiv.Perm (Fin 4)) {τ : Pl → G} {p : Pl}
    (h : τ (permPlane4D σ p) = 1) : permTwist σ τ p = 1 := by
  unfold permTwist
  rw [h, inv_one, ite_self]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma corner_mem_center {N : Fin 4 → ℕ} {τ : Pl → G} (hτ : ∀ p, τ p ∈ Subgroup.center G)
    (p : Plaquette4D N) : corner τ p ∈ Subgroup.center G := by
  unfold corner
  split_ifs
  · exact hτ _
  · exact Subgroup.one_mem _

lemma permPlane4D_of_lt {σ : Equiv.Perm (Fin 4)} {a c : Fin 4} (hac : a < c) (h : σ a < σ c) :
    permPlane4D σ ⟨(a, c), hac⟩ = ⟨(σ a, σ c), h⟩ := by
  simp [permPlane4D, h]

lemma permPlane4D_of_gt {σ : Equiv.Perm (Fin 4)} {a c : Fin 4} (hac : a < c) (h : σ c < σ a) :
    permPlane4D σ ⟨(a, c), hac⟩ = ⟨(σ c, σ a), h⟩ := by
  simp [permPlane4D, not_lt.mpr h.le]

/-- **The plane weights with their twists under a permutation of the axes.** -/
theorem cornerPartition_perm (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (σ : Equiv.Perm (Fin 4))
    [∀ μ, NeZero ((N ∘ σ) μ)] {w : Pl → G → ℝ} (hw : IsPlaneWeight w) {τ : Pl → G}
    (hτ : ∀ p, τ p ∈ Subgroup.center G) :
    cornerPartition G (N ∘ σ) (fun p ↦ w (permPlane4D σ p)) (permTwist σ τ) =
      cornerPartition G N w τ := by
  unfold cornerPartition
  refine plaqPartition_perm_axes N σ (fun y a c hac hlt u ↦ ?_) (fun y a c hac hgt u ↦ ?_)
  · have hc : corner (permTwist σ τ) ((permSitePull σ y, ⟨(a, c), hac⟩) : Plaquette4D (N ∘ σ)) =
        corner τ ((y, ⟨(σ a, σ c), hlt⟩) : Plaquette4D N) := by
      have ht : permTwist σ τ ⟨(a, c), hac⟩ = τ ⟨(σ a, σ c), hlt⟩ := by
        unfold permTwist
        rw [ite_eq_left hlt, permPlane4D_of_lt hac hlt]
      unfold corner
      change (if y (σ a) = 0 ∧ y (σ c) = 0 then permTwist σ τ ⟨(a, c), hac⟩ else 1) =
        if y (σ a) = 0 ∧ y (σ c) = 0 then τ ⟨(σ a, σ c), hlt⟩ else 1
      rw [ht]
    change w ⟨(σ a, σ c), hlt⟩ (corner τ ((y, ⟨(σ a, σ c), hlt⟩) : Plaquette4D N) * u) =
      w (permPlane4D σ ⟨(a, c), hac⟩)
        (corner (permTwist σ τ) ((permSitePull σ y, ⟨(a, c), hac⟩) : Plaquette4D (N ∘ σ)) * u)
    rw [hc, permPlane4D_of_lt hac hlt]
  · set ε : G := corner τ ((y, ⟨(σ c, σ a), hgt⟩) : Plaquette4D N) with hε
    have hεc : ε ∈ Subgroup.center G := corner_mem_center hτ _
    have hc : corner (permTwist σ τ) ((permSitePull σ y, ⟨(a, c), hac⟩) : Plaquette4D (N ∘ σ)) =
        ε⁻¹ := by
      have ht : permTwist σ τ ⟨(a, c), hac⟩ = (τ ⟨(σ c, σ a), hgt⟩)⁻¹ := by
        unfold permTwist
        rw [ite_eq_right (not_lt.mpr hgt.le), permPlane4D_of_gt hac hgt]
      rw [hε]
      unfold corner
      change (if y (σ a) = 0 ∧ y (σ c) = 0 then permTwist σ τ ⟨(a, c), hac⟩ else 1) =
        (if y (σ c) = 0 ∧ y (σ a) = 0 then τ ⟨(σ c, σ a), hgt⟩ else 1)⁻¹
      rw [ht]
      by_cases h : y (σ a) = 0 ∧ y (σ c) = 0
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.symm), inv_one]
    change w ⟨(σ c, σ a), hgt⟩ (ε * u⁻¹) =
      w (permPlane4D σ ⟨(a, c), hac⟩)
        (corner (permTwist σ τ) ((permSitePull σ y, ⟨(a, c), hac⟩) : Plaquette4D (N ∘ σ)) * u)
    rw [hc, permPlane4D_of_gt hac hgt, ← hw.inv _ (ε * u⁻¹), _root_.mul_inv_rev, inv_inv,
      Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hεc) u]

/-! ## Part 3. One side is doubled -/

/-- The field on the links of a slice of a twist of the planes that contain the axis `0`. -/
def planeLinks {M : Fin 3 → ℕ} (τ : Pl → G) (e : Link3D M) : G :=
  if e.1 e.2 = 0 then τ (timePl e.2) else 1

lemma eq_cons4 (N : Fin 4 → ℕ) : N = cons4 (N 0) (fun a ↦ N (Fin.succ a)) := by
  funext μ
  exact Fin.cases rfl (fun _ ↦ rfl) μ

/-- **The side `0` is doubled.** -/
theorem cornerPartition_double_zero {N N₂ : Fin 4 → ℕ} [iN : ∀ μ, NeZero (N μ)]
    [iN₂ : ∀ μ, NeZero (N₂ μ)] (h0 : N₂ 0 = 2 * N 0)
    (hs : ∀ a : Fin 3, N₂ (Fin.succ a) = N (Fin.succ a)) {m : ℕ} (hm : N 0 = 2 * (m + 1))
    {w : Pl → G → ℝ} (hw : IsPlaneWeight w) {A : Type*} [AddCommGroup A] [Fintype A]
    {ρ : Pl → G} {τ : A → Pl → G}
    (hτ : ∀ a p, τ a p ∈ Subgroup.center G) (hadd : ∀ a b p, τ (a + b) p = τ a p * τ b p)
    (hτ1 : ∀ a p, p.1.1 ≠ 0 → τ a p = 1) (hρ1 : ∀ p, p.1.1 = 0 → ρ p = 1) :
    (Fintype.card A : ℝ) * cornerPartition G N₂ w ρ ≤
      ∑ a, cornerPartition G N w (fun p ↦ ρ p * τ a p) ^ 2 := by
  obtain ⟨L, M, rfl⟩ : ∃ (L : ℕ) (M : Fin 3 → ℕ), N = cons4 L M := ⟨_, _, eq_cons4 N⟩
  obtain ⟨L₂, rfl⟩ : ∃ L₂ : ℕ, N₂ = cons4 L₂ M :=
    ⟨N₂ 0, funext fun μ ↦ Fin.cases rfl (fun a ↦ hs a) μ⟩
  have hL : L = 2 * (m + 1) := hm
  have hL₂ : L₂ = 2 * L := h0
  have i1 : NeZero L := iN 0
  have i2 : NeZero L₂ := iN₂ 0
  have i3 : ∀ a, NeZero (M a) := fun a ↦ iN (Fin.succ a)
  unfold cornerPartition
  refine plaqPartition_double_le G hL hL₂ (A := A)
    (wt := fun e u ↦ w (timePl e.2) u)
    (ws := fun q u ↦ w (spacePl q.2)
      ((if q.1 q.2.1.1 = 0 ∧ q.1 q.2.1.2 = 0 then ρ (spacePl q.2) else 1) * u))
    (c := fun a ↦ planeLinks (τ a))
    (fun e ↦ hw.cont _) (fun q ↦ (hw.cont _).comp (continuous_const.mul continuous_id))
    (fun q u ↦ hw.nonneg _ _) (fun e a u ↦ hw.cls _ a u) (fun e u ↦ hw.inv _ u)
    (fun a e ↦ ?_) (fun a b e ↦ ?_) (fun a x i j hij ↦ ?_) (fun t e u ↦ ?_) (fun t q u ↦ ?_)
    (fun a t e u ↦ ?_) (fun a t q u ↦ ?_)
  · -- the turns are central
    unfold planeLinks
    split_ifs
    · exact hτ a _
    · exact Subgroup.one_mem _
  · -- the turns are multiplicative
    unfold planeLinks
    by_cases h : e.1 e.2 = 0
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, hadd]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, mul_one]
  · -- the value at the link `(x, i)` depends on `x i`
    have hx : shiftSite3D x j i = x i := Function.update_of_ne hij _ _
    unfold planeLinks
    change (if shiftSite3D x j i = 0 then τ a (timePl i) else 1) =
      if x i = 0 then τ a (timePl i) else 1
    rw [hx]
  · -- the long torus has no twist in the planes of the axis `0`
    rcases e with ⟨x, b⟩
    have hc : corner ρ (plaqSplitEquiv L₂ M (Sum.inl (t, (x, b)))) = 1 := by
      change (if t = 0 ∧ x b = 0 then ρ (timePl b) else 1) = 1
      rw [hρ1 (timePl b) rfl, ite_self]
    change w (timePl b) (corner ρ (plaqSplitEquiv L₂ M (Sum.inl (t, (x, b)))) * u) =
      w (timePl b) u
    rw [hc, one_mul]
  · -- the long torus: the planes of the slice
    rcases q with ⟨x, ab⟩
    rfl
  · -- the short torus: the planes of the axis `0`
    rcases e with ⟨x, b⟩
    have hc : corner (fun p ↦ ρ p * τ a p) (plaqSplitEquiv L M (Sum.inl (t, (x, b)))) =
        if t = 0 then planeLinks (τ a) (x, b) else 1 := by
      change (if t = 0 ∧ x b = 0 then ρ (timePl b) * τ a (timePl b) else 1) =
        if t = 0 then (if x b = 0 then τ a (timePl b) else 1) else 1
      rw [hρ1 (timePl b) rfl, one_mul]
      by_cases ht : t = 0
      · by_cases hx : x b = 0
        · rw [ite_eq_left ⟨ht, hx⟩, ite_eq_left ht, ite_eq_left hx]
        · rw [ite_eq_right (fun h ↦ hx h.2), ite_eq_left ht, ite_eq_right hx]
      · rw [ite_eq_right (fun h ↦ ht h.1), ite_eq_right ht]
    change w (timePl b) (corner (fun p ↦ ρ p * τ a p)
        (plaqSplitEquiv L M (Sum.inl (t, (x, b)))) * u) =
      w (timePl b) ((if t = 0 then planeLinks (τ a) (x, b) else 1) * u)
    rw [hc]
  · -- the short torus: the planes of the slice
    rcases q with ⟨x, ab⟩
    have hτs : τ a (spacePl ab) = 1 := hτ1 a (spacePl ab) (Fin.succ_ne_zero ab.1.1)
    change w (spacePl ab) ((if x ab.1.1 = 0 ∧ x ab.1.2 = 0 then
        ρ (spacePl ab) * τ a (spacePl ab) else 1) * u) =
      w (spacePl ab) ((if x ab.1.1 = 0 ∧ x ab.1.2 = 0 then ρ (spacePl ab) else 1) * u)
    rw [hτs, mul_one]

/-- **One side of the torus is doubled.** The side `N d` is even and `N₂` is `N` with this side
doubled. `ρ` is a central twist of the planes that do not contain the axis `d`. The central twists
`τ a` of the planes that contain `d` are multiplicative in `a`. -/
theorem cornerPartition_double {N N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N₂ μ)]
    (d : Fin 4) (h0 : N₂ d = 2 * N d) (hs : ∀ ν, ν ≠ d → N₂ ν = N ν) {m : ℕ}
    (hm : N d = 2 * (m + 1)) {w : Pl → G → ℝ} (hw : IsPlaneWeight w) {A : Type*}
    [AddCommGroup A] [Fintype A] {ρ : Pl → G} {τ : A → Pl → G}
    (hρ : ∀ p, ρ p ∈ Subgroup.center G) (hτ : ∀ a p, τ a p ∈ Subgroup.center G)
    (hadd : ∀ a b p, τ (a + b) p = τ a p * τ b p)
    (hτ1 : ∀ a p, p.1.1 ≠ d → p.1.2 ≠ d → τ a p = 1)
    (hρ1 : ∀ p, p.1.1 = d ∨ p.1.2 = d → ρ p = 1) :
    (Fintype.card A : ℝ) * cornerPartition G N₂ w ρ ≤
      ∑ a, cornerPartition G N w (fun p ↦ ρ p * τ a p) ^ 2 := by
  set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 d with hσ
  have hσ0 : σ 0 = d := Equiv.swap_apply_left 0 d
  have hσne : ∀ ν : Fin 4, ν ≠ 0 → σ ν ≠ d := fun ν hν h ↦
    hν (σ.injective (h.trans hσ0.symm))
  have j1 : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
  have j2 : ∀ μ, NeZero ((N₂ ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N₂ (σ μ)))
  -- the axes of a plane after the exchange
  have hplane : ∀ p : Pl, ((permPlane4D σ p).1.1 = σ p.1.1 ∧ (permPlane4D σ p).1.2 = σ p.1.2) ∨
      ((permPlane4D σ p).1.1 = σ p.1.2 ∧ (permPlane4D σ p).1.2 = σ p.1.1) := by
    rintro ⟨⟨a, c⟩, hac⟩
    by_cases h : σ a < σ c
    · rw [permPlane4D_of_lt hac h]
      exact Or.inl ⟨rfl, rfl⟩
    · have hgt : σ c < σ a := lt_of_le_of_ne (not_lt.mp h)
        (fun heq ↦ (ne_of_lt hac) (σ.injective heq.symm))
      rw [permPlane4D_of_gt hac hgt]
      exact Or.inr ⟨rfl, rfl⟩
  have hw' : IsPlaneWeight fun p ↦ w (permPlane4D σ p) :=
    ⟨fun p ↦ hw.cont _, fun p ↦ hw.cls _, fun p ↦ hw.inv _, fun p ↦ hw.nonneg _⟩
  have hstep := cornerPartition_double_zero (N := N ∘ σ) (N₂ := N₂ ∘ σ)
    (by change N₂ (σ 0) = 2 * N (σ 0); rw [hσ0, h0])
    (fun a ↦ hs _ (hσne _ (Fin.succ_ne_zero a)))
    (by change N (σ 0) = 2 * (m + 1); rw [hσ0, hm]) hw' (A := A)
    (ρ := permTwist σ ρ) (τ := fun a ↦ permTwist σ (τ a))
    (fun a ↦ permTwist_mem_center σ (hτ a))
    (fun a b p ↦ by
      rw [show τ (a + b) = fun q ↦ τ a q * τ b q from funext (hadd a b)]
      exact permTwist_mul σ (hτ a) (τ b) p)
    (fun a p hp ↦ by
      have hp2 : p.1.2 ≠ 0 := fun h ↦ Fin.not_lt_zero _ (lt_of_lt_of_eq p.2 h)
      refine permTwist_eq_one σ ?_
      rcases hplane p with h | h
      · exact hτ1 a _ (by rw [h.1]; exact hσne _ hp) (by rw [h.2]; exact hσne _ hp2)
      · exact hτ1 a _ (by rw [h.1]; exact hσne _ hp2) (by rw [h.2]; exact hσne _ hp))
    (fun p hp ↦ by
      refine permTwist_eq_one σ (hρ1 _ ?_)
      rcases hplane p with h | h
      · exact Or.inl (by rw [h.1, hp, hσ0])
      · exact Or.inr (by rw [h.2, hp, hσ0]))
  rw [cornerPartition_perm N₂ σ hw hρ] at hstep
  refine hstep.trans (le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_))
  have hc : ∀ p, ρ p * τ a p ∈ Subgroup.center G := fun p ↦
    Subgroup.mul_mem _ (hρ p) (hτ a p)
  have e1 : cornerPartition G (N ∘ σ) (fun p ↦ w (permPlane4D σ p))
      (fun p ↦ permTwist σ ρ p * permTwist σ (τ a) p) =
      cornerPartition G N w (fun p ↦ ρ p * τ a p) := by
    rw [← cornerPartition_perm N σ hw hc]
    exact congrArg (cornerPartition G (N ∘ σ) fun p ↦ w (permPlane4D σ p))
      (funext fun p ↦ (permTwist_mul σ hρ (τ a) p).symm)
  exact congrArg (fun r : ℝ ↦ r ^ 2) e1

end Weights

/-! ## Part 4. Three sides are doubled -/

section ThreeSides

/-- The planes `(0, 1)`, `(0, 2)`, `(0, 3)`, `(1, 2)`, `(1, 3)`, `(2, 3)`. -/
def p01 : Pl := ⟨(0, 1), by decide⟩
/-- The plane `(0, 2)`. -/
def p02 : Pl := ⟨(0, 2), by decide⟩
/-- The plane `(0, 3)`. -/
def p03 : Pl := ⟨(0, 3), by decide⟩
/-- The plane `(1, 2)`. -/
def p12 : Pl := ⟨(1, 2), by decide⟩
/-- The plane `(1, 3)`. -/
def p13 : Pl := ⟨(1, 3), by decide⟩
/-- The plane `(2, 3)`. -/
def p23 : Pl := ⟨(2, 3), by decide⟩

/-- A statement on every plane is six statements. -/
lemma forall_pl {P : Pl → Prop} (h1 : P p01) (h2 : P p02) (h3 : P p03) (h4 : P p12)
    (h5 : P p13) (h6 : P p23) (p : Pl) : P p := by
  have key : p = p01 ∨ p = p02 ∨ p = p03 ∨ p = p12 ∨ p = p13 ∨ p = p23 := by
    revert p
    decide
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- Six elements, one for each plane: `a` at `(0, 3)`, `b` at `(0, 2)`, `c` at `(2, 3)`, `d` at
`(0, 1)`, `e` at `(1, 2)`, `g` at `(1, 3)`. -/
def six {B : Type*} (a b c d e g : B) (p : Pl) : B :=
  if p = p03 then a else if p = p02 then b else if p = p23 then c else
    if p = p01 then d else if p = p12 then e else g

section Six

variable {B : Type*} (a b c d e g : B)

lemma six_p03 : six a b c d e g p03 = a := by unfold six; rw [ite_eq_left rfl]
lemma six_p02 : six a b c d e g p02 = b := by
  unfold six; rw [ite_eq_right (by decide), ite_eq_left rfl]
lemma six_p23 : six a b c d e g p23 = c := by
  unfold six; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
lemma six_p01 : six a b c d e g p01 = d := by
  unfold six
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left rfl]
lemma six_p12 : six a b c d e g p12 = e := by
  unfold six
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]
lemma six_p13 : six a b c d e g p13 = g := by
  unfold six
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide)]

end Six

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {B : Type*} [AddCommGroup B] [Fintype B]

omit [Fintype B] in
/-- The six twists `ζ (six ...)` multiply plane by plane. -/
lemma six_mul {ζ : B → G} (hζ : ∀ a b, ζ (a + b) = ζ a * ζ b) (a b c d e g a' b' c' d' e' g' : B)
    (p : Pl) : ζ (six a b c d e g p) * ζ (six a' b' c' d' e' g' p) =
      ζ (six (a + a') (b + b') (c + c') (d + d') (e + e') (g + g') p) := by
  rw [← hζ]
  congr 1
  unfold six
  split_ifs <;> rfl

/-- The box `(N, 2 N, N, N)`. -/
def box1 (N : ℕ) : Fin 4 → ℕ := ![N, 2 * N, N, N]
/-- The box `(N, 2 N, 2 N, N)`. -/
def box2 (N : ℕ) : Fin 4 → ℕ := ![N, 2 * N, 2 * N, N]

instance instNeZeroBox1 (N : ℕ) [NeZero N] : ∀ μ : Fin 4, NeZero (box1 N μ) := by
  intro μ
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  fin_cases μ <;> refine ⟨?_⟩ <;> simp [box1] <;> omega

instance instNeZeroBox2 (N : ℕ) [NeZero N] : ∀ μ : Fin 4, NeZero (box2 N μ) := by
  intro μ
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  fin_cases μ <;> refine ⟨?_⟩ <;> simp [box2] <;> omega

variable (G) in
/-- The partition function of the torus `N ^ 4` with the six twists `ζ (six a b c d e g)`. -/
def torusZ (N : ℕ) [NeZero N] (w : Pl → G → ℝ) (ζ : B → G) (a b c d e g : B) : ℝ :=
  cornerPartition G (fun _ ↦ N) w (fun p ↦ ζ (six a b c d e g p))

/-- The three means of squares over the six twists of the torus `N ^ 4`. -/
def threeMeans (Z : B → B → B → B → B → B → ℝ) : ℝ :=
  (∑ a : B, ((∑ x : B × B, ((∑ y : B × B × B, Z a x.1 x.2 y.1 y.2.1 y.2.2 ^ 2) /
    (Fintype.card B : ℝ) ^ 3) ^ 2) / (Fintype.card B : ℝ) ^ 2) ^ 2) / (Fintype.card B : ℝ)

/-- **Three sides are doubled.** For an even `N` the partition function of the box
`(N, 2 N, 2 N, 2 N)` is at most the three means of squares over the six central twists of the
torus `N ^ 4`. -/
theorem cornerPartition_halfBox_le {w : Pl → G → ℝ} (hw : IsPlaneWeight w) {ζ : B → G}
    (hζc : ∀ b, ζ b ∈ Subgroup.center G) (hζ : ∀ a b, ζ (a + b) = ζ a * ζ b) {N m : ℕ}
    [NeZero N] (hm : N = 2 * (m + 1)) :
    cornerPartition G (boxHalf4D N) w (fun _ ↦ 1) ≤ threeMeans (torusZ G N w ζ) := by
  have hζ0 : ζ 0 = 1 := by
    have h := hζ 0 0
    rw [add_zero] at h
    exact mul_eq_left.mp h.symm
  have hβ : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have add3 : ∀ (a b : B) (p : Pl), ζ (six (a + b) 0 0 0 0 0 p) =
      ζ (six a 0 0 0 0 0 p) * ζ (six b 0 0 0 0 0 p) := fun a b p ↦ by
    rw [six_mul hζ]
    simp only [add_zero]
  have add2 : ∀ (x y : B × B) (p : Pl), ζ (six 0 (x + y).1 (x + y).2 0 0 0 p) =
      ζ (six 0 x.1 x.2 0 0 0 p) * ζ (six 0 y.1 y.2 0 0 0 p) := fun x y p ↦ by
    rw [six_mul hζ]
    simp only [add_zero, Prod.fst_add, Prod.snd_add]
  have add1 : ∀ (x y : B × B × B) (p : Pl),
      ζ (six 0 0 0 (x + y).1 (x + y).2.1 (x + y).2.2 p) =
      ζ (six 0 0 0 x.1 x.2.1 x.2.2 p) * ζ (six 0 0 0 y.1 y.2.1 y.2.2 p) := fun x y p ↦ by
    rw [six_mul hζ]
    simp only [add_zero, Prod.fst_add, Prod.snd_add]
  have join2 : ∀ (a : B) (x : B × B) (p : Pl), ζ (six a 0 0 0 0 0 p) *
      ζ (six 0 x.1 x.2 0 0 0 p) = ζ (six a x.1 x.2 0 0 0 p) := fun a x p ↦ by
    rw [six_mul hζ]
    simp only [add_zero, zero_add]
  have join1 : ∀ (a b c : B) (y : B × B × B) (p : Pl), ζ (six a b c 0 0 0 p) *
      ζ (six 0 0 0 y.1 y.2.1 y.2.2 p) = ζ (six a b c y.1 y.2.1 y.2.2 p) := fun a b c y p ↦ by
    rw [six_mul hζ]
    simp only [add_zero, zero_add]
  -- the axis `3`, with the turn of the plane `(0, 3)`
  have step3 : (Fintype.card B : ℝ) * cornerPartition G (boxHalf4D N) w (fun _ ↦ 1) ≤
      ∑ a : B, cornerPartition G (box2 N) w (fun p ↦ ζ (six a 0 0 0 0 0 p)) ^ 2 := by
    have h := cornerPartition_double (G := G) (N := box2 N) (N₂ := boxHalf4D N) 3 rfl
      (fun ν hν ↦ by
        fin_cases ν
        · rfl
        · rfl
        · rfl
        · exact absurd rfl hν) hm hw (A := B) (ρ := fun _ ↦ (1 : G))
      (τ := fun a p ↦ ζ (six a 0 0 0 0 0 p)) (fun _ ↦ Subgroup.one_mem _)
      (fun a p ↦ hζc _) add3
      (fun a ↦ forall_pl (P := fun p ↦ p.1.1 ≠ 3 → p.1.2 ≠ 3 → ζ (six a 0 0 0 0 0 p) = 1)
        (fun _ _ ↦ by rw [six_p01, hζ0]) (fun _ _ ↦ by rw [six_p02, hζ0])
        (fun _ h ↦ (h rfl).elim) (fun _ _ ↦ by rw [six_p12, hζ0])
        (fun _ h ↦ (h rfl).elim) (fun _ h ↦ (h rfl).elim)) (fun _ _ ↦ rfl)
    simpa only [one_mul] using h
  -- the axis `2`, with the turns of the planes `(0, 2)` and `(2, 3)`
  have step2 : ∀ a : B, (Fintype.card (B × B) : ℝ) *
      cornerPartition G (box2 N) w (fun p ↦ ζ (six a 0 0 0 0 0 p)) ≤
      ∑ x : B × B, cornerPartition G (box1 N) w (fun p ↦ ζ (six a x.1 x.2 0 0 0 p)) ^ 2 := by
    intro a
    have h := cornerPartition_double (G := G) (N := box1 N) (N₂ := box2 N) 2 rfl
      (fun ν hν ↦ by
        fin_cases ν
        · rfl
        · rfl
        · exact absurd rfl hν
        · rfl) hm hw (A := B × B) (ρ := fun p ↦ ζ (six a 0 0 0 0 0 p))
      (τ := fun x p ↦ ζ (six 0 x.1 x.2 0 0 0 p)) (fun p ↦ hζc _)
      (fun x p ↦ hζc _) add2
      (fun x ↦ forall_pl (P := fun p ↦ p.1.1 ≠ 2 → p.1.2 ≠ 2 → ζ (six 0 x.1 x.2 0 0 0 p) = 1)
        (fun _ _ ↦ by rw [six_p01, hζ0]) (fun _ h ↦ (h rfl).elim)
        (fun _ _ ↦ by rw [six_p03, hζ0]) (fun _ h ↦ (h rfl).elim)
        (fun _ _ ↦ by rw [six_p13, hζ0]) (fun h _ ↦ (h rfl).elim))
      (forall_pl (P := fun p ↦ p.1.1 = 2 ∨ p.1.2 = 2 → ζ (six a 0 0 0 0 0 p) = 1)
        (fun _ ↦ by rw [six_p01, hζ0]) (fun _ ↦ by rw [six_p02, hζ0])
        (fun h ↦ absurd h (by decide)) (fun _ ↦ by rw [six_p12, hζ0])
        (fun _ ↦ by rw [six_p13, hζ0]) (fun _ ↦ by rw [six_p23, hζ0]))
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_))
    exact congrArg (fun τ : Pl → G ↦ cornerPartition G (box1 N) w τ ^ 2) (funext (join2 a x))
  -- the axis `1`, with the turns of its three planes
  have step1 : ∀ a b c : B, (Fintype.card (B × B × B) : ℝ) *
      cornerPartition G (box1 N) w (fun p ↦ ζ (six a b c 0 0 0 p)) ≤
      ∑ y : B × B × B, torusZ G N w ζ a b c y.1 y.2.1 y.2.2 ^ 2 := by
    intro a b c
    have h := cornerPartition_double (G := G) (N := fun _ ↦ N) (N₂ := box1 N) 1 rfl
      (fun ν hν ↦ by
        fin_cases ν
        · rfl
        · exact absurd rfl hν
        · rfl
        · rfl) hm hw (A := B × B × B) (ρ := fun p ↦ ζ (six a b c 0 0 0 p))
      (τ := fun y p ↦ ζ (six 0 0 0 y.1 y.2.1 y.2.2 p)) (fun p ↦ hζc _)
      (fun y p ↦ hζc _) add1
      (fun y ↦ forall_pl
        (P := fun p ↦ p.1.1 ≠ 1 → p.1.2 ≠ 1 → ζ (six 0 0 0 y.1 y.2.1 y.2.2 p) = 1)
        (fun _ h ↦ (h rfl).elim) (fun _ _ ↦ by rw [six_p02, hζ0])
        (fun _ _ ↦ by rw [six_p03, hζ0]) (fun h _ ↦ (h rfl).elim)
        (fun h _ ↦ (h rfl).elim) (fun _ _ ↦ by rw [six_p23, hζ0]))
      (forall_pl (P := fun p ↦ p.1.1 = 1 ∨ p.1.2 = 1 → ζ (six a b c 0 0 0 p) = 1)
        (fun _ ↦ by rw [six_p01, hζ0]) (fun h ↦ absurd h (by decide))
        (fun h ↦ absurd h (by decide)) (fun _ ↦ by rw [six_p12, hζ0])
        (fun _ ↦ by rw [six_p13, hζ0]) (fun h ↦ absurd h (by decide)))
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun y _ ↦ ?_))
    exact congrArg (fun τ : Pl → G ↦ cornerPartition G (fun _ ↦ N) w τ ^ 2)
      (funext (join1 a b c y))
  -- the three bounds are put together
  have b1 : ∀ a b c : B, cornerPartition G (box1 N) w (fun p ↦ ζ (six a b c 0 0 0 p)) ≤
      (∑ y : B × B × B, torusZ G N w ζ a b c y.1 y.2.1 y.2.2 ^ 2) /
        (Fintype.card B : ℝ) ^ 3 := by
    intro a b c
    rw [le_div_iff₀ (pow_pos hβ 3)]
    have h := step1 a b c
    rw [Fintype.card_prod, Fintype.card_prod] at h
    push_cast at h
    linarith
  have b2 : ∀ a : B, cornerPartition G (box2 N) w (fun p ↦ ζ (six a 0 0 0 0 0 p)) ≤
      (∑ x : B × B, ((∑ y : B × B × B, torusZ G N w ζ a x.1 x.2 y.1 y.2.1 y.2.2 ^ 2) /
        (Fintype.card B : ℝ) ^ 3) ^ 2) / (Fintype.card B : ℝ) ^ 2 := by
    intro a
    rw [le_div_iff₀ (pow_pos hβ 2)]
    have h := step2 a
    rw [Fintype.card_prod] at h
    push_cast at h
    have h2 : ∑ x : B × B, cornerPartition G (box1 N) w (fun p ↦ ζ (six a x.1 x.2 0 0 0 p)) ^ 2 ≤
        ∑ x : B × B, ((∑ y : B × B × B, torusZ G N w ζ a x.1 x.2 y.1 y.2.1 y.2.2 ^ 2) /
          (Fintype.card B : ℝ) ^ 3) ^ 2 :=
      Finset.sum_le_sum fun x _ ↦
        pow_le_pow_left₀ (cornerPartition_nonneg G _ hw _) (b1 a x.1 x.2) 2
    linarith
  unfold threeMeans
  rw [le_div_iff₀ hβ]
  have h3 : ∑ a : B, cornerPartition G (box2 N) w (fun p ↦ ζ (six a 0 0 0 0 0 p)) ^ 2 ≤
      ∑ a : B, ((∑ x : B × B, ((∑ y : B × B × B, torusZ G N w ζ a x.1 x.2 y.1 y.2.1 y.2.2 ^ 2) /
        (Fintype.card B : ℝ) ^ 3) ^ 2) / (Fintype.card B : ℝ) ^ 2) ^ 2 :=
    Finset.sum_le_sum fun a _ ↦
      pow_le_pow_left₀ (cornerPartition_nonneg G _ hw _) (b2 a) 2
  linarith

/-! ## Part 5. The weight of Wilson -/

/-- The weight of Wilson of a class function `s` with `s u⁻¹ = s u`, in every plane. -/
lemma isPlaneWeight_wilson {s : G → ℝ} (hs : Continuous s) (hcl : ∀ a u : G, s (a * u * a⁻¹) = s u)
    (hinv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) :
    IsPlaneWeight (fun (_ : Pl) (u : G) ↦ Real.exp (β * s u)) where
  cont _ := Real.continuous_exp.comp (continuous_const.mul hs)
  cls _ a u := by rw [hcl]
  inv _ u := by rw [hinv]
  nonneg _ _ := (Real.exp_pos _).le

/-- For the weight of Wilson the partition function with twists at the corners is the twisted
partition function of the library. -/
theorem cornerPartition_wilson (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (τ : Pl → G) :
    cornerPartition G N (fun _ u ↦ Real.exp (β * s u)) τ = twPartition G s β N (corner τ) := by
  unfold cornerPartition plaqPartition twPartition twBoltzmann
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change ∏ p, Real.exp (β * s (corner τ p * plaquetteHolonomy4D U p)) =
    Real.exp (β * ∑ p, s (corner τ p * plaquetteHolonomy4D U p))
  rw [Finset.mul_sum, Real.exp_sum]

/-- **The box `(N, 2 N, 2 N, 2 N)` with the weight of Wilson** is at most the three means of squares
over the central twists of the torus `N ^ 4`, at every real coupling and every even `N`. -/
theorem wilsonPartition4D_halfBox_le {s : G → ℝ} (hs : Continuous s)
    (hcl : ∀ a u : G, s (a * u * a⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {ζ : B → G}
    (hζc : ∀ b, ζ b ∈ Subgroup.center G) (hζ : ∀ a b, ζ (a + b) = ζ a * ζ b) {N m : ℕ}
    [NeZero N] (hm : N = 2 * (m + 1)) :
    wilsonPartition4D G s β (boxHalf4D N) ≤
      threeMeans (fun a b c d e g : B ↦
        twPartition G s β (fun _ ↦ N) (corner fun p ↦ ζ (six a b c d e g p))) := by
  have h := cornerPartition_halfBox_le (G := G) (isPlaneWeight_wilson hs hcl hinv β) hζc hζ hm
  have h1 : cornerPartition G (boxHalf4D N) (fun _ u ↦ Real.exp (β * s u)) (fun _ ↦ 1) =
      wilsonPartition4D G s β (boxHalf4D N) := by
    rw [cornerPartition_wilson, ← twPartition_one]
    congr 1
    funext p
    unfold corner
    exact ite_self _
  have h2 : (torusZ G N (fun _ u ↦ Real.exp (β * s u)) ζ : B → B → B → B → B → B → ℝ) =
      fun a b c d e g ↦
        twPartition G s β (fun _ ↦ N) (corner fun p ↦ ζ (six a b c d e g p)) := by
    funext a b c d e g
    exact cornerPartition_wilson _ s β _
  rw [h1, h2] at h
  exact h

end ThreeSides

/-! ## Part 6. SU(2) -/

section SU2

/-- The sign `-1` of SU(2) as a homomorphism of `ZMod 2` to the centre. -/
def su2Sign (b : ZMod 2) : SU2Group := if b = 1 then su2NegOne else 1

lemma su2Sign_mem_center (b : ZMod 2) : su2Sign b ∈ Subgroup.center SU2Group := by
  unfold su2Sign
  split_ifs
  · exact su2NegOne_mem_center
  · exact Subgroup.one_mem _

lemma su2Sign_add (a b : ZMod 2) : su2Sign (a + b) = su2Sign a * su2Sign b := by
  unfold su2Sign
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp +decide [su2NegOne_mul_self]

/-- The partition function of SU(2) with the weight `exp (β tr)` on the torus `N ^ 4`, with the
sign `-1` at the corners of the planes where the entry of `six a b c d e g` is `1`. -/
def su2TorusZ (β : ℝ) (N : ℕ) [NeZero N] (a b c d e g : ZMod 2) : ℝ :=
  twPartition SU2Group (charPlaq SU2Group su2FundRep) β (fun _ ↦ N)
    (corner fun p ↦ su2Sign (six a b c d e g p))

/-- **SU(2): the box `(N, 2 N, 2 N, 2 N)` from the 64 partition functions of the torus `N ^ 4`**, at
every real coupling and every even `N`. -/
theorem su2_halfBox_le (β : ℝ) {N m : ℕ} [NeZero N] (hm : N = 2 * (m + 1)) :
    wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D N) ≤
      threeMeans (su2TorusZ β N) :=
  wilsonPartition4D_halfBox_le (continuous_charPlaq SU2Group su2FundRep)
    (charPlaq_conj SU2Group su2FundRep) (charPlaq_inv SU2Group su2FundRep) β
    su2Sign_mem_center su2Sign_add hm

/-- The three means of squares for signs: divisors `8`, `4` and `2`. -/
theorem threeMeans_zmod2 (Z : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ℝ) :
    threeMeans Z = (∑ a, ((∑ x : ZMod 2 × ZMod 2,
      ((∑ y : ZMod 2 × ZMod 2 × ZMod 2, Z a x.1 x.2 y.1 y.2.1 y.2.2 ^ 2) / 8) ^ 2) / 4) ^ 2) /
        2 := by
  unfold threeMeans
  rw [ZMod.card]
  norm_num

/-- **SU(2): the reading of a box of even side from the 64 partition functions of the torus.** -/
theorem su2_swapDefect4D_le_torus {β : ℝ} (hβ : 0 ≤ β) {N m : ℕ} [NeZero N]
    (hm : N = 2 * (m + 1)) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤
      2 * Real.log (threeMeans (su2TorusZ β N)) -
        Real.log (wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxFull4D N)) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hpos := wilsonPartition4D_pos SU2Group (continuous_charPlaq SU2Group su2FundRep) β
    (boxHalf4D N)
  have hlog := Real.log_le_log hpos (su2_halfBox_le β hm)
  have h : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N =
      2 * Real.log (wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D N)) -
        Real.log (wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxFull4D N)) := by
    unfold swapDefect4D
    rw [dite_eq_left hN, max_eq_left hβ]
  rw [h]
  linarith

end SU2

end

end Aperanton.DoublingOfASideOfTheTorusWithTheTurnsOfItsPlanes4D
