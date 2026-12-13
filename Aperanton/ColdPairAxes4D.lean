/-
  Aperanton/ColdPairAxes4D.lean -- UNDER ONE COLD BOX, ON THE CUBIC TORUS `cube4 (2M)`: THE BOUND
  OF `ColdPairTimeAxis4D` ALONG EVERY AXIS.  THE COVARIANCE OF THE CUBE FIELD AT A CELL WITH THE
  CHARACTER OF A PLAQUETTE WHOSE BASE SITE IS `n ≥ 3` STEPS FROM THE CELL ALONG AN AXIS `μ`, EITHER
  WAY, IS AT MOST `C₂ (r^((n − 3)/N₀) + 4 r^(2^(k−1)))`.

  The page: DOCS/III-THE-YANG-MILLS-RECORD-OF-2026-11-18-WHAT-THE-KERNEL-HOLDS-AND-WHAT-IS-LEFT-TO-PROVE.md,
  section 18.2 (staked before this module, commit 4515c3f696), rows AX1 to AX3; Step 4 of that
  page's 13.3.

  AX1 `cubePlaqCov_ofPerm`: the covariance of the cube field with a plaquette under a permutation
        of the axes of the cubic torus.
  AX2 `actSite_swap_zero`: the time coordinate of the image of a site under the transposition of
        `0` and `μ` is its coordinate `μ`.
  AX3 `cube_plaq_axis_up_abs_le`, `cube_plaq_axis_down_abs_le`: the bound along the axis `μ`.

  It composes the kernel's laws of the cubic torus (`ymExpect4D_actConfIso`,
  `plaqCubeCellField_ofPerm`, `s_plaquetteHolonomy4D_actConfIso_ofPerm`, `permPlane_inv_left`) with
  `ColdPairTimeAxis4D` through `CubeMeshContraction4D.cube4_eq_cons4`.

  THE HYPOTHESIS.  AX3 takes ONE COLD BOX, `swapDefect4D G (charPlaq G R) β N₀ ≤ 1/80`.  AX1 and AX2
  take none.  No statement proves a cold box at any coupling.  No gap and no limit is a hypothesis.

  What is NOT in this module.  The sums over the plaquettes (the page's 18.3).  The floor of the
  lattice variance.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ColdPairTimeAxis4D
import Aperanton.CubeMeshContraction4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.ColdPairAxes4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGroup4D
open Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.ColdPairTimeAxis4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. A permutation of the axes -/

/-- **AX1. THE COVARIANCE OF THE CUBE FIELD WITH A PLAQUETTE UNDER A PERMUTATION OF THE AXES** of
the cubic torus: the cell and the base site go to their images, the plane to its image. -/
theorem cubePlaqCov_ofPerm {L : ℕ} [NeZero L] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (π : Equiv.Perm (Fin 4)) (x w : Site4D (cube4 L))
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    cubePlaqCov (N := cube4 L) s β (actSite (ofPerm π) (isoCompat L (ofPerm π)) x)
        (actSite (ofPerm π) (isoCompat L (ofPerm π)) w, pq) =
      cubePlaqCov (N := cube4 L) s β x (w, permPlane π pq) := by
  have hpt1 : (fun U : Link4D (cube4 L) → G ↦
      plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) x)
          (actConfIso G (ofPerm π) U) *
        s (plaquetteHolonomy4D (actConfIso G (ofPerm π) U)
          (actSite (ofPerm π) (isoCompat L (ofPerm π)) w, pq))) =
      fun U ↦ plaqCubeCellField s x U * s (plaquetteHolonomy4D U (w, permPlane π pq)) := by
    funext U
    exact congrArg₂ (fun a b : ℝ ↦ a * b) (plaqCubeCellField_ofPerm π s hs_inv x U)
      (s_plaquetteHolonomy4D_actConfIso_ofPerm π s hs_inv w pq U)
  have hpt2 : (fun U : Link4D (cube4 L) → G ↦
      plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) x)
        (actConfIso G (ofPerm π) U)) =
      fun U ↦ plaqCubeCellField s x U := by
    funext U
    exact plaqCubeCellField_ofPerm π s hs_inv x U
  have hpt3 : (fun U : Link4D (cube4 L) → G ↦
      s (plaquetteHolonomy4D (actConfIso G (ofPerm π) U)
        (actSite (ofPerm π) (isoCompat L (ofPerm π)) w, pq))) =
      fun U ↦ s (plaquetteHolonomy4D U (w, permPlane π pq)) := by
    funext U
    exact s_plaquetteHolonomy4D_actConfIso_ofPerm π s hs_inv w pq U
  have hinv1 := ymExpect4D_actConfIso G (L := L) (ofPerm π) hs_conj hs_inv β
    (fun U : Link4D (fun _ : Fin 4 ↦ L) → G ↦
      plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) x) U *
        s (plaquetteHolonomy4D U (actSite (ofPerm π) (isoCompat L (ofPerm π)) w, pq)))
  have hinv2 := ymExpect4D_actConfIso G (L := L) (ofPerm π) hs_conj hs_inv β
    (fun U : Link4D (fun _ : Fin 4 ↦ L) → G ↦
      plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) x) U)
  have hinv3 := ymExpect4D_actConfIso G (L := L) (ofPerm π) hs_conj hs_inv β
    (fun U : Link4D (fun _ : Fin 4 ↦ L) → G ↦
      s (plaquetteHolonomy4D U (actSite (ofPerm π) (isoCompat L (ofPerm π)) w, pq)))
  have h1 : ymExpect4D G s β (cube4 L) (fun U ↦
        plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) x) U *
          s (plaquetteHolonomy4D U (actSite (ofPerm π) (isoCompat L (ofPerm π)) w, pq))) =
      ymExpect4D G s β (cube4 L)
        (fun U ↦ plaqCubeCellField s x U * s (plaquetteHolonomy4D U (w, permPlane π pq))) :=
    hinv1.symm.trans
      (congrArg (fun F : (Link4D (cube4 L) → G) → ℝ ↦ ymExpect4D G s β (cube4 L) F) hpt1)
  have h2 : ymExpect4D G s β (cube4 L) (fun U ↦
        plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) x) U) =
      ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U) :=
    hinv2.symm.trans
      (congrArg (fun F : (Link4D (cube4 L) → G) → ℝ ↦ ymExpect4D G s β (cube4 L) F) hpt2)
  have h3 : ymExpect4D G s β (cube4 L) (fun U ↦
        s (plaquetteHolonomy4D U (actSite (ofPerm π) (isoCompat L (ofPerm π)) w, pq))) =
      ymExpect4D G s β (cube4 L) (fun U ↦ s (plaquetteHolonomy4D U (w, permPlane π pq))) :=
    hinv3.symm.trans
      (congrArg (fun F : (Link4D (cube4 L) → G) → ℝ ↦ ymExpect4D G s β (cube4 L) F) hpt3)
  exact congrArg₂ (fun u v : ℝ ↦ u - v) h1 (congrArg₂ (fun u v : ℝ ↦ u * v) h2 h3)

/-- **AX2.** The time coordinate of the image of a site under the transposition of the axes `0`
and `μ` is its coordinate `μ`. -/
theorem actSite_swap_zero (L : ℕ) (μ : Fin 4) (y : Site4D (fun _ : Fin 4 ↦ L)) :
    actSite (N := fun _ : Fin 4 ↦ L) (N' := fun _ : Fin 4 ↦ L) (ofPerm (Equiv.swap 0 μ))
        (isoCompat L (ofPerm (Equiv.swap 0 μ))) y 0 = y μ := by
  rw [actSite_apply]
  simp only [ofPerm_neg_apply, Bool.false_eq_true, ↓reduceIte, ofPerm_perm]
  have hcast : ∀ (ν : Fin 4) (hν : ν = μ)
      (h : (fun _ : Fin 4 ↦ L) ν = (fun _ : Fin 4 ↦ L) 0),
      zmodCast h (y ν) = y μ := by
    intro ν hν h
    subst hν
    exact zmodCast_proof_irrel h rfl (y ν)
  exact hcast _ (Equiv.swap_apply_left 0 μ) _

/-- The plane of a plaquette after the transposition of `0` and `μ`, twice. -/
private lemma permPlane_swap_swap (μ : Fin 4) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    permPlane (Equiv.swap 0 μ) (permPlane (Equiv.swap 0 μ) pq) = pq := by
  have h := permPlane_inv_left (Equiv.swap 0 μ) pq
  rwa [Equiv.symm_swap] at h

/-! ## Part 2. The time axis on the cubic torus -/

/-- The bound of `ColdPairTimeAxis4D` on `cube4 (2M)`, the plaquette above the cell in time. -/
private lemma cube4_time_up {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    (σ : Site4D (cube4 (2 * M))) (p : Plaquette4D (cube4 (2 * M)))
    (n : ℕ) (hn3 : 3 ≤ n) (hnM : n ≤ M + 1)
    (hrel : p.1 0 = σ 0 + ((n : ℕ) : ZMod (cube4 (2 * M) 0))) :
    |cubePlaqCov (charPlaq G R) β σ p| ≤
      (3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) *
        ((17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) :=
  cube_plaq_time_up_abs_le_of_box R hβ hN₀ hcold k hk M hM hM4
    (Aperanton.CubeMeshContraction4D.cube4_eq_cons4 (2 * M)) σ p n hn3 hnM hrel

/-- The same, the plaquette below the cell in time. -/
private lemma cube4_time_down {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    (σ : Site4D (cube4 (2 * M))) (p : Plaquette4D (cube4 (2 * M)))
    (n : ℕ) (hn3 : 3 ≤ n) (hnM : n ≤ M)
    (hrel : σ 0 = p.1 0 + ((n : ℕ) : ZMod (cube4 (2 * M) 0))) :
    |cubePlaqCov (charPlaq G R) β σ p| ≤
      (3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) *
        ((17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) :=
  cube_plaq_time_down_abs_le_of_box R hβ hN₀ hcold k hk M hM hM4
    (Aperanton.CubeMeshContraction4D.cube4_eq_cons4 (2 * M)) σ p n hn3 hnM hrel

/-! ## Part 3. Every axis -/

/-- **AX3a. THE PLAQUETTE `n` STEPS ABOVE THE CELL ALONG THE AXIS `μ`**, `3 ≤ n ≤ M + 1`, on the
cubic torus of side `2M`, `M = 2^k N₀`, under one cold box at `N₀`. -/
theorem cube_plaq_axis_up_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M) (μ : Fin 4)
    (x w : Site4D (cube4 (2 * M))) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (n : ℕ) (hn3 : 3 ≤ n) (hnM : n ≤ M + 1)
    (hrel : w μ = x μ + ((n : ℕ) : ZMod (cube4 (2 * M) μ))) :
    |cubePlaqCov (N := cube4 (2 * M)) (charPlaq G R) β x (w, pq)| ≤
      (3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) *
        ((17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  have hrot := cubePlaqCov_ofPerm (L := 2 * M) (charPlaq_conj G R) (charPlaq_inv G R) β
    (Equiv.swap 0 μ) x w (permPlane (Equiv.swap 0 μ) pq)
  rw [permPlane_swap_swap] at hrot
  have h0w := actSite_swap_zero (2 * M) μ w
  have h0x := actSite_swap_zero (2 * M) μ x
  have h := cube4_time_up R hβ hN₀ hcold k hk M hM hM4
    (actSite (ofPerm (Equiv.swap 0 μ)) (isoCompat (2 * M) (ofPerm (Equiv.swap 0 μ))) x)
    (actSite (ofPerm (Equiv.swap 0 μ)) (isoCompat (2 * M) (ofPerm (Equiv.swap 0 μ))) w,
      permPlane (Equiv.swap 0 μ) pq) n hn3 hnM
    (h0w.trans (hrel.trans
      (congrArg (fun t ↦ t + ((n : ℕ) : ZMod (cube4 (2 * M) μ))) h0x).symm))
  rw [hrot] at h
  exact h

/-- **AX3b. THE PLAQUETTE `n` STEPS BELOW THE CELL ALONG THE AXIS `μ`**, `3 ≤ n ≤ M`. -/
theorem cube_plaq_axis_down_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M) (μ : Fin 4)
    (x w : Site4D (cube4 (2 * M))) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (n : ℕ) (hn3 : 3 ≤ n) (hnM : n ≤ M)
    (hrel : x μ = w μ + ((n : ℕ) : ZMod (cube4 (2 * M) μ))) :
    |cubePlaqCov (N := cube4 (2 * M)) (charPlaq G R) β x (w, pq)| ≤
      (3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) *
        ((17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  have hrot := cubePlaqCov_ofPerm (L := 2 * M) (charPlaq_conj G R) (charPlaq_inv G R) β
    (Equiv.swap 0 μ) x w (permPlane (Equiv.swap 0 μ) pq)
  rw [permPlane_swap_swap] at hrot
  have h0w := actSite_swap_zero (2 * M) μ w
  have h0x := actSite_swap_zero (2 * M) μ x
  have h := cube4_time_down R hβ hN₀ hcold k hk M hM hM4
    (actSite (ofPerm (Equiv.swap 0 μ)) (isoCompat (2 * M) (ofPerm (Equiv.swap 0 μ))) x)
    (actSite (ofPerm (Equiv.swap 0 μ)) (isoCompat (2 * M) (ofPerm (Equiv.swap 0 μ))) w,
      permPlane (Equiv.swap 0 μ) pq) n hn3 hnM
    (h0x.trans (hrel.trans
      (congrArg (fun t ↦ t + ((n : ℕ) : ZMod (cube4 (2 * M) μ))) h0w).symm))
  rw [hrot] at h
  exact h

end

end Aperanton.ColdPairAxes4D

#print axioms Aperanton.ColdPairAxes4D.cubePlaqCov_ofPerm
#print axioms Aperanton.ColdPairAxes4D.actSite_swap_zero
#print axioms Aperanton.ColdPairAxes4D.cube_plaq_axis_up_abs_le
#print axioms Aperanton.ColdPairAxes4D.cube_plaq_axis_down_abs_le
