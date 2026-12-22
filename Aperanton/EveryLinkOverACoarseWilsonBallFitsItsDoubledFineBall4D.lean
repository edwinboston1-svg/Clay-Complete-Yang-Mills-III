/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D

/-!
# The fine footprint of a coarse block ball

Use the exact torus metrics in the Wilson projection and the
block shield. Both branches of the wrapped distance enter the
estimate.
-/
namespace Aperanton.EveryLinkOverACoarseWilsonBallFitsItsDoubledFineBall4D

open Finset Aperanton
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D

set_option autoImplicit false
noncomputable section

theorem distance_from_origin {n : ℕ} [NeZero n] (u : ZMod n) :
    torusCoordDist n 0 u = min (n - u.val) u.val := by
  unfold torusCoordDist
  rw [zero_sub, sub_zero, ZMod.neg_val]
  split
  · subst u
    simp
  · rfl

variable {M : ℕ} [NeZero M]

theorem coordinate_lift (u : ZMod (2 * M)) :
    torusCoordDist (2 * M) 0 u ≤ 2 * torusCoordDist M 0 ((u.val / 2 : ℕ) : ZMod M) + 1 := by
  have h := ZMod.val_lt u
  rw [distance_from_origin, distance_from_origin, ZMod.val_natCast,
    Nat.mod_eq_of_lt (show u.val / 2 < M by omega)]
  omega

theorem doubled (M : ℕ) : ∀ i, cube4 (2 * M) i = 2 * cube4 M i := fun _ ↦ rfl

theorem fine_footprint (x : Site4D (cube4 (2 * M))) :
    torusInfDist (2 * M) 0 x ≤ 2 * siteInfDist 0 (fineBlock4D (doubled M) x) + 1 := by
  unfold torusInfDist
  apply Finset.sup_le
  intro i _
  have hi : torusCoordDist M 0 (fineBlock4D (doubled M) x i) ≤
      siteInfDist 0 (fineBlock4D (doubled M) x) :=
    Finset.le_sup (f := fun j ↦ torusCoordDist M 0 (fineBlock4D (doubled M) x j)) (mem_univ i)
  exact (coordinate_lift (M := M) (x i)).trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hi) le_rfl)

theorem slice_inside {r R : ℕ} (hr : 2 * r + 1 ≤ R) (e : Link4D (cube4 (2 * M)))
    (he : fineBlock4D (doubled M) e.1 ∈ concentricBlockBall4D 0 r) :
    ballLinkPred (2 * M) R 0 e := by
  have h := (Finset.mem_filter.mp he).2
  unfold ballLinkPred
  exact (fine_footprint e.1).trans (by omega)

omit [NeZero M] in
theorem doubled_origin :
    dblSite4D (Nf := cube4 (2 * M)) (0 : Site4D (cube4 M)) = 0 := by
  funext i
  simp [dblSite4D]

end
end Aperanton.EveryLinkOverACoarseWilsonBallFitsItsDoubledFineBall4D
