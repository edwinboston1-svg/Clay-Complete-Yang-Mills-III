/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D

/-!
# A centre-flux sector under its fourth power when both sides of its plane are doubled

Namespace `Aperanton.CentreFluxSectorUnderItsFourthPowerWhenBothSidesOfItsPlaneAreDoubled4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The Wilson weight `charPlaq G R` of a continuous unitary representation, the product Haar measure
of the links through `twPartition`, the twist `timeTwist` of the plaquettes `(x, (0, ν))` with
`x 0 = 0` and `x ν = 0`, the twisted partition function `Zt` and the sectors `sector` of a family
of central twists (root 221), on the boxes `cons4 L Ms` of time side `L` and space sides `Ms`.

## What it proves

A family `τ : A → Fin 4 → G` of central twists over a finite abelian group `A`, additive in `A`,
whose twists sit in ONE plane, the plane of the time axis and the space axis `b`
(`τ a (Fin.succ c) = 1` for `c ≠ b`). The other two sides of the box are held fixed.

* `twBoltzmann_perm_axes`, `twPartition_perm_axes`: THE TWISTED PARTITION FUNCTION UNDER A
  PERMUTATION OF THE AXES. For a permutation `σ` of the four axes, a plaquette field `ζ'` on the
  box `N ∘ σ` with central values and a field `ζ` on the box `N` that takes the value of `ζ'` on
  the plaquettes whose orientation `σ` keeps and its inverse on those whose orientation `σ`
  reverses: `twPartition (N ∘ σ) ζ' = twPartition N ζ`, for every plaquette function with
  `s u⁻¹ = s u`.
* `timeTwist_planeExchange_pres`, `timeTwist_planeExchange_rev`, `Zt_planeExchange`: THE TWIST
  OF A PLANE IS SYMMETRIC IN THE TWO AXES OF THE PLANE. For the exchange `σ` of the time axis
  with a space axis `e` and a twist `z` with central entries that is `1` off `e`:
  `Zt (N ∘ σ) z = Zt N z'` for every `z'` that is `1` off `e` with `z' e = (z e)⁻¹`.
* `sector_planeExchange`, `sector_exchange_sides`: a sector does not change when the two sides
  of its plane are exchanged:
  `sector (cons4 (Ms b) (update Ms b L)) τ ψ = sector (cons4 L Ms) τ ψ`.
* `sector_double_second_le_sq`: THE SECOND SIDE. At every `β ≥ 0`:
  `sector (cons4 L (update Ms b (2 * Ms b))) τ ψ ≤ (sector (cons4 L Ms) τ ψ) ^ 2`.
* `sector_double_plane_le_pow_four`: THE FOURTH POWER. With both sides of the plane doubled:
  `sector (cons4 (2 * L) (update Ms b (2 * Ms b))) τ ψ ≤ (sector (cons4 L Ms) τ ψ) ^ 4`.
* `sector_plane_iterate_le_pow`: after `k` doublings of both sides of the plane the sector is at
  most its power `4 ^ k`, the ratio of the two areas.
* `fluxRatio_double_plane_le`, `log_fluxRatio_double_plane_le`: THE RATIO TO THE SECTOR OF THE
  TRIVIAL CHARACTER. With `r = sector ψ / sector 0` at the box and `r₂` at the box with both
  sides of the plane doubled: `r₂ ≤ r ^ 4 * (sector 0 ^ 4 / sector₂ 0)`, and where the sector
  of the doubled box is positive, `log r₂ ≤ 4 log r + (4 log (sector 0) - log (sector₂ 0))`:
  with `F = - log r`, `F₂ ≥ 4 F - Δ₀`, where `Δ₀` is the last bracket.
* `neutral_plane_defect_nonneg`: `Δ₀ ≥ 0`. `sector_zero_le_partition`,
  `neutral_defect_le_partition`: for a family with `τ 0 = 1` and any two boxes, the bracket
  `4 log (sector 0) - log (sector' 0)` is at most `4 log Z - log Z' + log (1 + fluxSum')`: the
  partition functions of the two boxes and the flux sum of the second.

The exponent `4` is the ratio of the areas of the plane; no statement holds a constant that
depends on the group, on the coupling `β ≥ 0` or on the sides.

## The proofs

The plaquettes `(x, (0, e))` with `x 0 = 0` and `x e = 0` are carried to themselves by the
exchange of the axes `0` and `e`, with the orientation reversed; every other plaquette that the
exchange carries to or from a plane `(0, ν)` meets the twist `1`. The holonomy of a reversed
plaquette is the inverse, a central twist commutes with it, and `s u⁻¹ = s u`. In the sector the
sum over the group is taken in the order `a ↦ -a`, where `τ (-a) e = (τ a e)⁻¹` and the real
part of the character is the same. The second side: exchange, the doubling of the time side
(`sector_double_le_sq_of_centralTwists`, root 1135), exchange back.
-/

set_option autoImplicit false

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D
open Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D

namespace Aperanton.CentreFluxSectorUnderItsFourthPowerWhenBothSidesOfItsPlaneAreDoubled4D

noncomputable section

/-! ## Part 1. Sites, sides and two identities of real numbers -/

/-- A coordinate of a site is zero at an axis exactly when it is zero at an equal axis. -/
lemma site_eq_zero_congr {N : Fin 4 → ℕ} (y : Site4D N) {a c : Fin 4} (h : a = c) :
    y a = 0 ↔ y c = 0 := by
  subst h
  exact Iff.rfl

/-- The second axis of a plane is not the time axis. -/
lemma snd_ne_zero_of_lt {a c : Fin 4} (hac : a < c) : c ≠ 0 :=
  fun h0 ↦ Fin.not_lt_zero a (lt_of_lt_of_eq hac h0)

/-- A statement on the three space axes is a statement on every axis that is not the time
axis. -/
lemma forall_ne_zero_of_forall_succ {P : Fin 4 → Prop} (h : ∀ c : Fin 3, P (Fin.succ c))
    (ν : Fin 4) (hν : ν ≠ 0) : P ν := by
  obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.mpr hν
  exact h c

/-- The sides of a box after the exchange of the time axis with the space axis `b`. -/
lemma cons4_comp_swap (L : ℕ) (Ms : Fin 3 → ℕ) (b : Fin 3) :
    cons4 L Ms ∘ ⇑(Equiv.swap (0 : Fin 4) (Fin.succ b)) =
      cons4 (Ms b) (Function.update Ms b L) := by
  funext ν
  rw [Function.comp_apply]
  by_cases hν0 : ν = 0
  · rw [hν0, Equiv.swap_apply_left, cons4_succ, cons4_zero]
  · obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.mpr hν0
    rw [cons4_succ]
    by_cases hcb : c = b
    · rw [hcb, Equiv.swap_apply_right, cons4_zero, Function.update_self]
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero c)
        (fun h ↦ hcb (Fin.succ_injective _ h)), cons4_succ, Function.update_of_ne hcb]

/-- `(a / b) ^ 4 * (b ^ 4 / c) = a ^ 4 / c`. -/
lemma ratio_fourth_identity (a c : ℝ) {b : ℝ} (hb : b ≠ 0) :
    (a / b) ^ 4 * (b ^ 4 / c) = a ^ 4 / c := by
  rw [div_pow, div_mul_div_comm, mul_comm (a ^ 4) (b ^ 4),
    mul_div_mul_left _ _ (pow_ne_zero 4 hb)]

/-- The logarithm of a ratio under a fourth power: from `w₂ ≤ w ^ 4`. -/
lemma log_ratio_fourth_le {w w0 w2 w02 : ℝ} (hw : 0 ≤ w) (h0 : 0 < w0) (hw2 : 0 < w2)
    (h02 : 0 < w02) (h4 : w2 ≤ w ^ 4) :
    Real.log (w2 / w02) ≤
      4 * Real.log (w / w0) + (4 * Real.log w0 - Real.log w02) := by
  have hwpos : 0 < w := by
    rcases hw.eq_or_lt with h | h
    · subst h
      norm_num at h4
      linarith
    · exact h
  have hlog := Real.log_le_log hw2 h4
  rw [Real.log_pow] at hlog
  push_cast at hlog
  rw [Real.log_div hw2.ne' h02.ne', Real.log_div hwpos.ne' h0.ne']
  linarith

/-! ## Part 2. The twisted weight under a permutation of the axes -/

section TwistedWeightUnderAPermutation

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- **The twisted weight under a permutation of the axes.** For a plaquette field `ζ'` on the box
`N ∘ σ` with central values and a field `ζ` on the box `N` that takes the value of `ζ'` on the
plaquettes whose orientation `σ` keeps and its inverse on those whose orientation `σ` reverses,
the twisted weight of the permuted link field is the twisted weight of the link field. -/
theorem twBoltzmann_perm_axes {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (σ : Equiv.Perm (Fin 4)) [∀ μ, NeZero ((N ∘ σ) μ)]
    (ζ : Plaquette4D N → G) (ζ' : Plaquette4D (N ∘ σ) → G)
    (hcen : ∀ p, ζ' p ∈ Subgroup.center G)
    (hpres : ∀ (y : Site4D N) (a c : Fin 4) (hac : a < c) (hlt : σ a < σ c),
      ζ (y, ⟨(σ a, σ c), hlt⟩) = ζ' (permSitePull σ y, ⟨(a, c), hac⟩))
    (hrev : ∀ (y : Site4D N) (a c : Fin 4) (hac : a < c) (hgt : σ c < σ a),
      ζ (y, ⟨(σ c, σ a), hgt⟩) = (ζ' (permSitePull σ y, ⟨(a, c), hac⟩))⁻¹)
    (U : Link4D (N ∘ σ) → G) :
    twBoltzmann s β ζ (permLinkConfig G σ U) = twBoltzmann s β ζ' U := by
  unfold twBoltzmann
  congr 2
  set ePlaq : Plaquette4D (N ∘ σ) ≃ Plaquette4D N :=
    (permSitePull (N := N) σ).symm.prodCongr (permPlane4D σ)
  rw [← Equiv.sum_comp ePlaq (fun p : Plaquette4D N ↦
    s (ζ p * plaquetteHolonomy4D (permLinkConfig G σ U) p))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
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
    rw [he, hpres y a c hac hlt, hhol]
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
    rw [he, hrev y a c hac hgt, hhol, ← _root_.mul_inv_rev, hs_inv,
      Subgroup.mem_center_iff.mp (hcen (permSitePull σ y, ⟨(a, c), hac⟩))]

end TwistedWeightUnderAPermutation

/-! ## Part 3. The twist of a plane under the exchange of the two axes of the plane -/

section TimeTwistUnderTheExchange

variable {G : Type*} [Group G] {N : Fin 4 → ℕ}

/-- The twist of the time step takes central values when the entries of the twist off the time
axis are central. -/
lemma timeTwist_mem_center_of_ne_zero {z : Fin 4 → G}
    (hz : ∀ ν : Fin 4, ν ≠ 0 → z ν ∈ Subgroup.center G) (p : Plaquette4D N) :
    timeTwist 0 z p ∈ Subgroup.center G := by
  rcases p with ⟨x, ⟨⟨a, c⟩, hac⟩⟩
  rw [timeTwist_apply]
  split_ifs
  · exact hz c (snd_ne_zero_of_lt hac)
  · exact Subgroup.one_mem _

/-- **The plaquettes whose orientation the exchange keeps meet the twist `1` on both boxes.** -/
lemma timeTwist_planeExchange_pres {σ : Equiv.Perm (Fin 4)} {e : Fin 4}
    (hσe : σ e = 0) (hσne : ∀ ν : Fin 4, ν ≠ 0 → ν ≠ e → σ ν = ν)
    {z z' : Fin 4 → G} (hz1 : ∀ ν : Fin 4, ν ≠ 0 → ν ≠ e → z ν = 1)
    (hz'1 : ∀ ν : Fin 4, ν ≠ 0 → ν ≠ e → z' ν = 1)
    (y : Site4D N) (a c : Fin 4) (hac : a < c) (hlt : σ a < σ c) :
    timeTwist (N := N) 0 z' ((y, ⟨(σ a, σ c), hlt⟩) : Plaquette4D N) =
      timeTwist (N := N ∘ σ) 0 z
        ((permSitePull σ y, ⟨(a, c), hac⟩) : Plaquette4D (N ∘ σ)) := by
  have hc0 : c ≠ 0 := snd_ne_zero_of_lt hac
  have hL : timeTwist (N := N) 0 z' ((y, ⟨(σ a, σ c), hlt⟩) : Plaquette4D N) = 1 := by
    rw [timeTwist_apply]
    split_ifs
    · rename_i h
      have hae : a = e := σ.injective (h.1.trans hσe.symm)
      have hce : c ≠ e := fun hce ↦ (ne_of_lt hac) (hae.trans hce.symm)
      rw [hσne c hc0 hce]
      exact hz'1 c hc0 hce
    · rfl
  have hR : timeTwist (N := N ∘ σ) 0 z
      ((permSitePull σ y, ⟨(a, c), hac⟩) : Plaquette4D (N ∘ σ)) = 1 := by
    rw [timeTwist_apply]
    split_ifs
    · have hce : c ≠ e := fun hce ↦ by
        have h3 : σ a < σ c := hlt
        rw [hce, hσe] at h3
        exact Fin.not_lt_zero _ h3
      exact hz1 c hc0 hce
    · rfl
  rw [hL, hR]

/-- **The plaquettes whose orientation the exchange reverses**: the twisted plaquettes of the
plane are carried to themselves and the twist to its inverse; the others meet the twist `1`. -/
lemma timeTwist_planeExchange_rev {σ : Equiv.Perm (Fin 4)} {e : Fin 4}
    (hσ0 : σ 0 = e) (hσe : σ e = 0) (hσne : ∀ ν : Fin 4, ν ≠ 0 → ν ≠ e → σ ν = ν)
    {z z' : Fin 4 → G} (hz1 : ∀ ν : Fin 4, ν ≠ 0 → ν ≠ e → z ν = 1)
    (hz'1 : ∀ ν : Fin 4, ν ≠ 0 → ν ≠ e → z' ν = 1) (hz'e : z' e = (z e)⁻¹)
    (y : Site4D N) (a c : Fin 4) (hac : a < c) (hgt : σ c < σ a) :
    timeTwist (N := N) 0 z' ((y, ⟨(σ c, σ a), hgt⟩) : Plaquette4D N) =
      (timeTwist (N := N ∘ σ) 0 z
        ((permSitePull σ y, ⟨(a, c), hac⟩) : Plaquette4D (N ∘ σ)))⁻¹ := by
  have hc0 : c ≠ 0 := snd_ne_zero_of_lt hac
  rw [timeTwist_apply, timeTwist_apply]
  split_ifs
  · rename_i h1 h2
    have hce : c = e := σ.injective (h1.1.trans hσe.symm)
    rw [h2.1, hσ0, hce]
    exact hz'e
  · rename_i h1 h2
    have hce : c = e := σ.injective (h1.1.trans hσe.symm)
    by_cases ha0 : a = 0
    · exact (h2 ⟨ha0, (site_eq_zero_congr y (congrArg σ ha0)).mp h1.2.2,
        (site_eq_zero_congr y h1.1).mpr h1.2.1⟩).elim
    · have hae : a ≠ e := fun hae ↦ (ne_of_lt hac) (hae.trans hce.symm)
      rw [hσne a ha0 hae, hz'1 a ha0 hae, inv_one]
  · rename_i h1 h2
    by_cases hce : c = e
    · have hσc : σ c = 0 := (congrArg σ hce).trans hσe
      exact (h1 ⟨hσc, (site_eq_zero_congr y hσc).mp h2.2.2,
        (site_eq_zero_congr y (congrArg σ h2.1)).mpr h2.2.1⟩).elim
    · rw [hz1 c hc0 hce, inv_one]
  · exact inv_one.symm

end TimeTwistUnderTheExchange

/-! ## Part 4. The twisted partition function and the sectors under the exchange -/

section PartitionAndSectors

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- **The twisted partition function under a permutation of the axes.** -/
theorem twPartition_perm_axes {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (σ : Equiv.Perm (Fin 4)) [∀ μ, NeZero ((N ∘ σ) μ)]
    (ζ : Plaquette4D N → G) (ζ' : Plaquette4D (N ∘ σ) → G)
    (hcen : ∀ p, ζ' p ∈ Subgroup.center G)
    (hpres : ∀ (y : Site4D N) (a c : Fin 4) (hac : a < c) (hlt : σ a < σ c),
      ζ (y, ⟨(σ a, σ c), hlt⟩) = ζ' (permSitePull σ y, ⟨(a, c), hac⟩))
    (hrev : ∀ (y : Site4D N) (a c : Fin 4) (hac : a < c) (hgt : σ c < σ a),
      ζ (y, ⟨(σ c, σ a), hgt⟩) = (ζ' (permSitePull σ y, ⟨(a, c), hac⟩))⁻¹) :
    twPartition G s β (N ∘ σ) ζ' = twPartition G s β N ζ := by
  have hmp : MeasurePreserving (permLinkConfig G (N := N) σ)
      (linkHaar4D G (N ∘ σ)) (linkHaar4D G N) := by
    unfold linkHaar4D permLinkConfig
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Link4D N ↦ probHaar G)
      ((permSitePull (N := N) σ).symm.prodCongr σ)
  unfold twPartition
  rw [← hmp.map_eq, (permLinkConfig G (N := N) σ).measurableEmbedding.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦
    (twBoltzmann_perm_axes hs_inv β σ ζ ζ' hcen hpres hrev U).symm)

omit [T2Space G] [SecondCountableTopology G] in
/-- **The twist of a plane is symmetric in the two axes of the plane.** For the exchange `σ` of
the time axis with a space axis `e` and a twist `z` with central entries that is `1` off `e`,
the twisted partition function of the exchanged box is the twisted partition function of the box
at the inverse twist. -/
theorem Zt_planeExchange {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {σ : Equiv.Perm (Fin 4)} [∀ μ, NeZero ((N ∘ σ) μ)]
    {e : Fin 4} (hσ0 : σ 0 = e) (hσe : σ e = 0)
    (hσne : ∀ ν : Fin 4, ν ≠ 0 → ν ≠ e → σ ν = ν)
    {z z' : Fin 4 → G} (hzc : ∀ ν : Fin 4, ν ≠ 0 → z ν ∈ Subgroup.center G)
    (hz1 : ∀ ν : Fin 4, ν ≠ 0 → ν ≠ e → z ν = 1)
    (hz'1 : ∀ ν : Fin 4, ν ≠ 0 → ν ≠ e → z' ν = 1) (hz'e : z' e = (z e)⁻¹) :
    Zt G s β (N ∘ σ) z = Zt G s β N z' := by
  unfold Zt
  exact twPartition_perm_axes G hs_inv β N σ (timeTwist (N := N) 0 z')
    (timeTwist (N := N ∘ σ) 0 z) (timeTwist_mem_center_of_ne_zero hzc)
    (fun y a c hac hlt ↦ timeTwist_planeExchange_pres hσe hσne hz1 hz'1 y a c hac hlt)
    (fun y a c hac hgt ↦
      timeTwist_planeExchange_rev hσ0 hσe hσne hz1 hz'1 hz'e y a c hac hgt)

variable {A : Type*} [AddCommGroup A] [Fintype A]

omit [T2Space G] [SecondCountableTopology G] in
/-- **A sector under the exchange of the two axes of its plane.** For a family of central twists
that sit on the one space axis `e` and turn into their inverses under `a ↦ -a`, the sector of
the exchanged box is the sector of the box. -/
theorem sector_planeExchange {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {σ : Equiv.Perm (Fin 4)} [∀ μ, NeZero ((N ∘ σ) μ)]
    {e : Fin 4} (hσ0 : σ 0 = e) (hσe : σ e = 0)
    (hσne : ∀ ν : Fin 4, ν ≠ 0 → ν ≠ e → σ ν = ν)
    {τ : A → Fin 4 → G} (hτc : ∀ a (ν : Fin 4), ν ≠ 0 → τ a ν ∈ Subgroup.center G)
    (hτ1 : ∀ a (ν : Fin 4), ν ≠ 0 → ν ≠ e → τ a ν = 1)
    (hneg : ∀ a, τ (-a) e = (τ a e)⁻¹) (ψ : AddChar A ℂ) :
    sector G s β (N ∘ σ) τ ψ = sector G s β N τ ψ := by
  unfold sector
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg A) (fun a : A ↦ (ψ a).re * Zt G s β N (τ a))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Equiv.neg_apply,
    Zt_planeExchange G hs_inv β N hσ0 hσe hσne (hτc a) (hτ1 a) (hτ1 (-a)) (hneg a),
    AddChar.map_neg_eq_conj, Complex.conj_re]

omit [T2Space G] [SecondCountableTopology G] in
/-- **A sector does not change when the two sides of its plane are exchanged.** -/
theorem sector_exchange_sides {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (b : Fin 3)
    {Mx : Fin 3 → ℕ} [∀ a, NeZero (Mx a)] (hMx : Mx = Function.update Ms b L)
    {τ : A → Fin 4 → G} (hτc : ∀ a (c : Fin 3), τ a (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ a a' (c : Fin 3),
      τ (a + a') (Fin.succ c) = τ a (Fin.succ c) * τ a' (Fin.succ c))
    (hsupp : ∀ a (c : Fin 3), c ≠ b → τ a (Fin.succ c) = 1) (ψ : AddChar A ℂ) :
    sector G (charPlaq G R) β (cons4 (Ms b) Mx) τ ψ =
      sector G (charPlaq G R) β (cons4 L Ms) τ ψ := by
  subst hMx
  have : ∀ μ, NeZero ((cons4 L Ms ∘ ⇑(Equiv.swap (0 : Fin 4) (Fin.succ b))) μ) :=
    fun μ ↦ inferInstanceAs (NeZero (cons4 L Ms (Equiv.swap (0 : Fin 4) (Fin.succ b) μ)))
  rw [sector_congr_sides G (cons4_comp_swap L Ms b).symm (charPlaq G R) β τ ψ]
  exact sector_planeExchange G (charPlaq_inv G R) β (cons4 L Ms)
    (σ := Equiv.swap (0 : Fin 4) (Fin.succ b)) (e := Fin.succ b)
    (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _)
    (fun ν h0 he ↦ Equiv.swap_apply_of_ne_of_ne h0 he)
    (fun a ν hν ↦ forall_ne_zero_of_forall_succ
      (P := fun ν ↦ τ a ν ∈ Subgroup.center G) (hτc a) ν hν)
    (fun a ν hν hνe ↦ by
      obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.mpr hν
      exact hsupp a c (fun hcb ↦ hνe (congrArg Fin.succ hcb)))
    (fun a ↦ twist_neg_of_add G hadd a b) ψ

/-! ## Part 5. The second side, the fourth power and its iterates -/

/-- **The second side.** The sector at the box whose space side `b` is doubled is at most the
square of the sector, at every coupling `β ≥ 0`: the side `b` of the plane of the twists obeys
the same law as the time side. -/
theorem sector_double_second_le_sq {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (b : Fin 3)
    {Ms2 : Fin 3 → ℕ} [∀ a, NeZero (Ms2 a)] (hMs2 : Ms2 = Function.update Ms b (2 * Ms b))
    {τ : A → Fin 4 → G} (hτc : ∀ a (c : Fin 3), τ a (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ a a' (c : Fin 3),
      τ (a + a') (Fin.succ c) = τ a (Fin.succ c) * τ a' (Fin.succ c))
    (hsupp : ∀ a (c : Fin 3), c ≠ b → τ a (Fin.succ c) = 1) (ψ : AddChar A ℂ) :
    sector G (charPlaq G R) β (cons4 L Ms2) τ ψ ≤
      (sector G (charPlaq G R) β (cons4 L Ms) τ ψ) ^ 2 := by
  subst hMs2
  have hMx : ∀ a, NeZero (Function.update Ms b L a) := fun a ↦ by
    by_cases h : a = b
    · rw [h, Function.update_self]
      infer_instance
    · rw [Function.update_of_ne h]
      infer_instance
  have e1 := sector_exchange_sides G R β L (Function.update Ms b (2 * Ms b)) b
    (Mx := Function.update Ms b L) (Function.update_idem _ _ _).symm hτc hadd hsupp ψ
  have e2 := sector_exchange_sides G R β L Ms b (Mx := Function.update Ms b L) rfl
    hτc hadd hsupp ψ
  have hdbl := sector_double_le_sq_of_centralTwists G R hβ (Ms b)
    (L2 := Function.update Ms b (2 * Ms b) b) (Function.update_self _ _ _)
    (Function.update Ms b L) hτc hadd ψ
  rw [← e1, ← e2]
  exact hdbl

/-- **THE FOURTH POWER.** The sector at the box with both sides of the plane of the twists
doubled is at most the fourth power of the sector, at every coupling `β ≥ 0`; the other two
sides are the same in the two boxes. -/
theorem sector_double_plane_le_pow_four {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {L2 : ℕ} [NeZero L2] (h2 : L2 = 2 * L)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (b : Fin 3)
    {Ms2 : Fin 3 → ℕ} [∀ a, NeZero (Ms2 a)] (hMs2 : Ms2 = Function.update Ms b (2 * Ms b))
    {τ : A → Fin 4 → G} (hτc : ∀ a (c : Fin 3), τ a (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ a a' (c : Fin 3),
      τ (a + a') (Fin.succ c) = τ a (Fin.succ c) * τ a' (Fin.succ c))
    (hsupp : ∀ a (c : Fin 3), c ≠ b → τ a (Fin.succ c) = 1) (ψ : AddChar A ℂ) :
    sector G (charPlaq G R) β (cons4 L2 Ms2) τ ψ ≤
      (sector G (charPlaq G R) β (cons4 L Ms) τ ψ) ^ 4 := by
  have h1 := sector_double_le_sq_of_centralTwists G R hβ L h2 Ms2 hτc hadd ψ
  have h2' := sector_double_second_le_sq G R hβ L Ms b hMs2 hτc hadd hsupp ψ
  have h0 := sector_nonneg_of_centralTwists G R hβ L Ms2 hτc hadd ψ
  calc sector G (charPlaq G R) β (cons4 L2 Ms2) τ ψ
      ≤ (sector G (charPlaq G R) β (cons4 L Ms2) τ ψ) ^ 2 := h1
    _ ≤ ((sector G (charPlaq G R) β (cons4 L Ms) τ ψ) ^ 2) ^ 2 := pow_le_pow_left₀ h0 h2' 2
    _ = (sector G (charPlaq G R) β (cons4 L Ms) τ ψ) ^ 4 := by ring

/-- **The iterates.** After `k` doublings of both sides of the plane of the twists the sector is
at most its power `4 ^ k`, the ratio of the areas of the plane in the two boxes. -/
theorem sector_plane_iterate_le_pow {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (b : Fin 3) {τ : A → Fin 4 → G}
    (hτc : ∀ a (c : Fin 3), τ a (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ a a' (c : Fin 3),
      τ (a + a') (Fin.succ c) = τ a (Fin.succ c) * τ a' (Fin.succ c))
    (hsupp : ∀ a (c : Fin 3), c ≠ b → τ a (Fin.succ c) = 1) (ψ : AddChar A ℂ) (k : ℕ) :
    ∀ (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
      (Lk : ℕ) [NeZero Lk] (Mk : Fin 3 → ℕ) [∀ a, NeZero (Mk a)],
      Lk = 2 ^ k * L → Mk = Function.update Ms b (2 ^ k * Ms b) →
      sector G (charPlaq G R) β (cons4 Lk Mk) τ ψ ≤
        (sector G (charPlaq G R) β (cons4 L Ms) τ ψ) ^ (4 ^ k) := by
  induction k with
  | zero =>
    intro L _ Ms _ Lk _ Mk _ hL hM
    have hL' : Lk = L := by rw [hL, pow_zero, one_mul]
    have hM' : Mk = Ms := by rw [hM, pow_zero, one_mul, Function.update_eq_self]
    have hcong := sector_congr_sides G (show cons4 Lk Mk = cons4 L Ms by rw [hL', hM'])
      (charPlaq G R) β τ ψ
    exact le_of_eq (by rw [hcong, pow_zero, pow_one])
  | succ k ih =>
    intro L _ Ms _ Lk _ Mk _ hL hM
    have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    have : ∀ a, NeZero (Function.update Ms b (2 * Ms b) a) := fun a ↦ by
      by_cases h : a = b
      · rw [h, Function.update_self]
        exact ⟨mul_ne_zero two_ne_zero (NeZero.ne (Ms b))⟩
      · rw [Function.update_of_ne h]
        infer_instance
    have hstep := sector_double_plane_le_pow_four G R hβ L (L2 := 2 * L) rfl Ms b
      (Ms2 := Function.update Ms b (2 * Ms b)) rfl hτc hadd hsupp ψ
    have hnat : 2 ^ k * (2 * Ms b) = 2 ^ (k + 1) * Ms b := by ring
    have hL2 : Lk = 2 ^ k * (2 * L) := by
      rw [hL]
      ring
    have hM2 : Mk = Function.update (Function.update Ms b (2 * Ms b)) b
        (2 ^ k * Function.update Ms b (2 * Ms b) b) := by
      rw [hM, Function.update_idem, Function.update_self, hnat]
    have hrest := ih (2 * L) (Function.update Ms b (2 * Ms b)) Lk Mk hL2 hM2
    have h0 := sector_nonneg_of_centralTwists G R hβ (2 * L)
      (Function.update Ms b (2 * Ms b)) hτc hadd ψ
    calc sector G (charPlaq G R) β (cons4 Lk Mk) τ ψ
        ≤ (sector G (charPlaq G R) β (cons4 (2 * L) (Function.update Ms b (2 * Ms b))) τ ψ) ^
            (4 ^ k) := hrest
      _ ≤ ((sector G (charPlaq G R) β (cons4 L Ms) τ ψ) ^ 4) ^ (4 ^ k) :=
          pow_le_pow_left₀ h0 hstep _
      _ = (sector G (charPlaq G R) β (cons4 L Ms) τ ψ) ^ (4 ^ (k + 1)) := by
          rw [← pow_mul, ← pow_succ']

/-! ## Part 6. The ratio to the sector of the trivial character -/

/-- **The ratio under the fourth power.** The ratio of a sector to the sector of the trivial
character at the box with both sides of the plane doubled is at most the fourth power of the
ratio at the box, times the fourth power of the sector of the trivial character over that sector
at the doubled box. -/
theorem fluxRatio_double_plane_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {L2 : ℕ} [NeZero L2] (h2 : L2 = 2 * L)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (b : Fin 3)
    {Ms2 : Fin 3 → ℕ} [∀ a, NeZero (Ms2 a)] (hMs2 : Ms2 = Function.update Ms b (2 * Ms b))
    {τ : A → Fin 4 → G} (hτc : ∀ a (c : Fin 3), τ a (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ a a' (c : Fin 3),
      τ (a + a') (Fin.succ c) = τ a (Fin.succ c) * τ a' (Fin.succ c))
    (hsupp : ∀ a (c : Fin 3), c ≠ b → τ a (Fin.succ c) = 1) (ψ : AddChar A ℂ) :
    sector G (charPlaq G R) β (cons4 L2 Ms2) τ ψ /
        sector G (charPlaq G R) β (cons4 L2 Ms2) τ 0 ≤
      (sector G (charPlaq G R) β (cons4 L Ms) τ ψ /
          sector G (charPlaq G R) β (cons4 L Ms) τ 0) ^ 4 *
        ((sector G (charPlaq G R) β (cons4 L Ms) τ 0) ^ 4 /
          sector G (charPlaq G R) β (cons4 L2 Ms2) τ 0) := by
  have h0 := sector_zero_pos G (continuous_charPlaq G R) β (cons4 L Ms) τ
  have h02 := sector_zero_pos G (continuous_charPlaq G R) β (cons4 L2 Ms2) τ
  have h4 := sector_double_plane_le_pow_four G R hβ L h2 Ms b hMs2 hτc hadd hsupp ψ
  rw [ratio_fourth_identity _ _ h0.ne']
  exact div_le_div_of_nonneg_right h4 h02.le

/-- **The logarithm of the ratio.** Where the sector of the doubled box is positive: with
`F = - log (sector ψ / sector 0)`, the value at the doubled box is at least four times the value
at the box less `4 log (sector 0) - log (sector 0 of the doubled box)`. -/
theorem log_fluxRatio_double_plane_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {L2 : ℕ} [NeZero L2] (h2 : L2 = 2 * L)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (b : Fin 3)
    {Ms2 : Fin 3 → ℕ} [∀ a, NeZero (Ms2 a)] (hMs2 : Ms2 = Function.update Ms b (2 * Ms b))
    {τ : A → Fin 4 → G} (hτc : ∀ a (c : Fin 3), τ a (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ a a' (c : Fin 3),
      τ (a + a') (Fin.succ c) = τ a (Fin.succ c) * τ a' (Fin.succ c))
    (hsupp : ∀ a (c : Fin 3), c ≠ b → τ a (Fin.succ c) = 1) (ψ : AddChar A ℂ)
    (hpos : 0 < sector G (charPlaq G R) β (cons4 L2 Ms2) τ ψ) :
    Real.log (sector G (charPlaq G R) β (cons4 L2 Ms2) τ ψ /
        sector G (charPlaq G R) β (cons4 L2 Ms2) τ 0) ≤
      4 * Real.log (sector G (charPlaq G R) β (cons4 L Ms) τ ψ /
          sector G (charPlaq G R) β (cons4 L Ms) τ 0) +
        (4 * Real.log (sector G (charPlaq G R) β (cons4 L Ms) τ 0) -
          Real.log (sector G (charPlaq G R) β (cons4 L2 Ms2) τ 0)) :=
  log_ratio_fourth_le (sector_nonneg_of_centralTwists G R hβ L Ms hτc hadd ψ)
    (sector_zero_pos G (continuous_charPlaq G R) β (cons4 L Ms) τ) hpos
    (sector_zero_pos G (continuous_charPlaq G R) β (cons4 L2 Ms2) τ)
    (sector_double_plane_le_pow_four G R hβ L h2 Ms b hMs2 hτc hadd hsupp ψ)

/-- **The bracket of the sector of the trivial character is not negative.** -/
theorem neutral_plane_defect_nonneg {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {L2 : ℕ} [NeZero L2] (h2 : L2 = 2 * L)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (b : Fin 3)
    {Ms2 : Fin 3 → ℕ} [∀ a, NeZero (Ms2 a)] (hMs2 : Ms2 = Function.update Ms b (2 * Ms b))
    {τ : A → Fin 4 → G} (hτc : ∀ a (c : Fin 3), τ a (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ a a' (c : Fin 3),
      τ (a + a') (Fin.succ c) = τ a (Fin.succ c) * τ a' (Fin.succ c))
    (hsupp : ∀ a (c : Fin 3), c ≠ b → τ a (Fin.succ c) = 1) :
    0 ≤ 4 * Real.log (sector G (charPlaq G R) β (cons4 L Ms) τ 0) -
      Real.log (sector G (charPlaq G R) β (cons4 L2 Ms2) τ 0) := by
  have h4 := sector_double_plane_le_pow_four G R hβ L h2 Ms b hMs2 hτc hadd hsupp
    (0 : AddChar A ℂ)
  have hpos := sector_zero_pos G (continuous_charPlaq G R) β (cons4 L2 Ms2) τ
  have hlog := Real.log_le_log hpos h4
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- The sector of the trivial character is at most the partition function. -/
theorem sector_zero_le_partition {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} (hτc : ∀ a (c : Fin 3), τ a (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ a a' (c : Fin 3),
      τ (a + a') (Fin.succ c) = τ a (Fin.succ c) * τ a' (Fin.succ c))
    (hτ0 : τ 0 = 1) :
    sector G (charPlaq G R) β (cons4 L Ms) τ 0 ≤
      wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) := by
  rw [← sum_sector G (charPlaq G R) β (cons4 L Ms) τ hτ0]
  exact Finset.single_le_sum
    (f := fun ψ : AddChar A ℂ ↦ sector G (charPlaq G R) β (cons4 L Ms) τ ψ)
    (fun ψ _ ↦ sector_nonneg_of_centralTwists G R hβ L Ms hτc hadd ψ) (Finset.mem_univ 0)

/-- **The bracket of the sector of the trivial character through the partition functions.** For
any two boxes: `4 log (sector 0) - log (sector' 0)` is at most
`4 log Z - log Z' + log (1 + fluxSum')`. -/
theorem neutral_defect_le_partition {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (L' : ℕ) [NeZero L'] (Ms' : Fin 3 → ℕ) [∀ a, NeZero (Ms' a)]
    {τ : A → Fin 4 → G} (hτc : ∀ a (c : Fin 3), τ a (Fin.succ c) ∈ Subgroup.center G)
    (hadd : ∀ a a' (c : Fin 3),
      τ (a + a') (Fin.succ c) = τ a (Fin.succ c) * τ a' (Fin.succ c))
    (hτ0 : τ 0 = 1) :
    4 * Real.log (sector G (charPlaq G R) β (cons4 L Ms) τ 0) -
        Real.log (sector G (charPlaq G R) β (cons4 L' Ms') τ 0) ≤
      4 * Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms)) -
        Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 L' Ms')) +
        Real.log (1 + fluxSum G (charPlaq G R) β (cons4 L' Ms') τ) := by
  have hs := continuous_charPlaq G R
  have h0 := sector_zero_pos G hs β (cons4 L Ms) τ
  have h0' := sector_zero_pos G hs β (cons4 L' Ms') τ
  have hlog := Real.log_le_log h0 (sector_zero_le_partition G R hβ L Ms hτc hadd hτ0)
  have hf' := one_add_fluxSum_pos G hs β (cons4 L' Ms') τ hτ0
  rw [wilsonPartition4D_eq_sector_mul G hs β (cons4 L' Ms') τ hτ0,
    Real.log_mul h0'.ne' hf'.ne']
  linarith

end PartitionAndSectors

end

end Aperanton.CentreFluxSectorUnderItsFourthPowerWhenBothSidesOfItsPlaneAreDoubled4D
