/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ColdCubeAllAxisCellCovAndTail4D
import Aperanton.ReflectedDecayReading4D
import Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D

/-!
# From a displaced cube covariance to an axial sequence

Site reflection and translation put the connected covariance of any
two cells below the larger of two axial readings. Choose the plane
halfway between the cells in the direction of a largest displacement.
The resulting axial separation differs from that displacement by at
most one.

On an arithmetic progression of heights the same reflection estimate
gives logarithmic convexity. A lower estimate at one height and an
upper estimate one stride earlier therefore give lower estimates at
all subsequent heights up to the opposite reflection plane.
-/

namespace Aperanton.AxialPropagationOfACubeCovarianceByWilsonReflection4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecCellReflection4D
open Aperanton.SiteReflectionSchwarz4D
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.ColdPairAxes4D (actSite_swap_zero)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.DecayReading4D (le_pow_mul_of_first)

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {M m a b n : ℕ} [NeZero M] {s : G → ℝ} {β : ℝ}

def tick (M n : ℕ) : Site4D (cube4 M) := fun i ↦ if i = 0 then n else 0

def height (M : ℕ) [NeZero M] (s : G → ℝ) (β : ℝ) (k : ℕ) :=
  cubeCubeCov G s β (0 : Site4D (cube4 M)) (tick M (k + k + 1))

variable (he : M = 2 * m) (hs : Continuous s)
  (hc : ∀ g u : G, s (g * u * g⁻¹) = s u) (hi : ∀ u : G, s u⁻¹ = s u)

theorem translation (s : G → ℝ) (β : ℝ) (x y z : Site4D (cube4 M)) :
    cubeCubeCov G s β (x + z) (y + z) = cubeCubeCov G s β x y := by
  unfold cubeCubeCov
  rw [← ymExpect4D_shiftConfig s β z
      (fun U ↦ plaqCubeCellField s (x + z) U * plaqCubeCellField s (y + z) U),
    ← ymExpect4D_shiftConfig s β z (plaqCubeCellField s (x + z)),
    ← ymExpect4D_shiftConfig s β z (plaqCubeCellField s (y + z))]
  simp only [plaqCubeCellField_shift]

theorem displacement (s : G → ℝ) (β : ℝ) (x y : Site4D (cube4 M)) :
    cubeCubeCov G s β x y = cubeCubeCov G s β (0 : Site4D (cube4 M)) (y - x) := by
  simpa only [zero_add,sub_add_cancel] using translation s β 0 (y - x) x

include hc hi in
theorem reflected (β : ℝ) (x y : Site4D (cube4 M)) :
    cubeCubeCov G s β (cellRefl0 x) y =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ plaqCubeCellField s x (reflLinkConfig0 U) * plaqCubeCellField s y U) -
      ymExpect4D G s β (cube4 M) (plaqCubeCellField s x) *
        ymExpect4D G s β (cube4 M) (plaqCubeCellField s y) := by
  have h : plaqCubeCellField s (cellRefl0 x) =
      fun U ↦ plaqCubeCellField s x (reflLinkConfig0 U) :=
    funext (plaqCubeCellField_cellRefl0 s hc hi x)
  unfold cubeCubeCov
  rw [h,ymExpect4D_reflLinkConfig0 G hc hi β _ (plaqCubeCellField s x)]

theorem diagonal (s : G → ℝ) (β : ℝ) (x : Site4D (cube4 M)) (hx : x 0 = a) :
    cubeCubeCov G s β (cellRefl0 x) x = height M s β a := by
  rw [displacement,height]
  have h : x - cellRefl0 x = tick M (a + a + 1) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [cellRefl0,tick,hx]
      ring
    simp [cellRefl0,tick,hi]
  rw [h]

theorem tick_zero (M n : ℕ) : tick M n 0 = n := by simp [tick]

theorem on_axis (s : G → ℝ) (β : ℝ) (M a b : ℕ) [NeZero M] :
    cubeCubeCov G s β (cellRefl0 (tick M a)) (tick M b) =
      cubeCubeCov G s β (0 : Site4D (cube4 M)) (tick M (a + b + 1)) := by
  rw [displacement]
  have h : tick M b - cellRefl0 (tick M a) = tick M (a + b + 1) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [cellRefl0,tick]
      ring
    simp [cellRefl0,tick,hi]
  rw [h]

include he hs hc hi in
theorem height_nn (β : ℝ) (ha : a < m) : 0 ≤ height M s β a := by
  have h := site_refl_var_nonneg (N := cube4 M) he (by omega) hs hc hi β
    (continuous_plaqCubeCellField hs (tick M a))
    (plaqCubeCellField_posHalf s he (by omega) (k := a) (by omega) (by omega)
      (by simpa using tick_zero M a))
  rw [← diagonal s β _ (tick_zero M a),reflected hc hi,← sq]
  exact h

include he hs hc hi in
theorem reflection_cs (β : ℝ) (x y : Site4D (cube4 M))
    (ha : a < m) (hb : b < m) (hx : x 0 = a) (hy : y 0 = b) :
    cubeCubeCov G s β (cellRefl0 x) y ^ 2 ≤ height M s β a * height M s β b := by
  have h := site_refl_cov_sq_le (N := cube4 M) he (by omega) hs hc hi β
    (continuous_plaqCubeCellField hs x) (continuous_plaqCubeCellField hs y)
    (plaqCubeCellField_posHalf s he (by omega) (k := a) (by omega) (by omega)
      (by simpa using hx))
    (plaqCubeCellField_posHalf s he (by omega) (k := b) (by omega) (by omega)
      (by simpa using hy))
  rw [← diagonal s β x hx,← diagonal s β y hy,reflected hc hi,reflected hc hi,
    reflected hc hi]
  simpa only [sq] using h

include he hs hc hi in
theorem mid_height (β : ℝ) {k : ℕ} (ha : a < m) (hb : b < m) (hk : a + b = k + k) :
    height M s β k ^ 2 ≤ height M s β a * height M s β b := by
  have h := reflection_cs he hs hc hi β _ _ ha hb (tick_zero M a) (tick_zero M b)
  rw [on_axis,hk] at h
  exact h

include he hs hc hi in
theorem axial_test (β : ℝ) (x y : Site4D (cube4 M)) (ha : a < m) (hb : b < m)
    (h : y 0 = x 0 + ((a + b + 1 : ℕ) : ZMod (cube4 M 0))) :
    |cubeCubeCov G s β x y| ≤ max (height M s β a) (height M s β b) := by
  let v := tick M a
  let w := y - x + cellRefl0 v
  have hw : w 0 = b := by
    simp only [w,v,Pi.add_apply,Pi.sub_apply,h,cellRefl0,Function.update_self,tick_zero]
    push_cast
    ring
  have hg : cubeCubeCov G s β (cellRefl0 v) w = cubeCubeCov G s β x y := by
    rw [displacement,displacement s β x y]
    unfold w
    rw [add_sub_cancel_right]
  have hcs := reflection_cs he hs hc hi β v w ha hb (tick_zero M a) hw
  rw [hg] at hcs
  have ha' := height_nn he hs hc hi β ha
  have hb' := height_nn he hs hc hi β hb
  apply le_of_sq_le_sq _ (ha'.trans (le_max_left _ _))
  rw [sq_abs,sq (max _ _)]
  exact hcs.trans (mul_le_mul (le_max_left _ _) (le_max_right _ _) hb'
    (ha'.trans (le_max_left _ _)))

include he hs hc hi in
theorem axis_test (β : ℝ) (x y : Site4D (cube4 M)) (ha : a < m) (hb : b < m)
    (i : Fin 4) (h : y i = x i + ((a + b + 1 : ℕ) : ZMod (cube4 M i))) :
    |cubeCubeCov G s β x y| ≤ max (height M s β a) (height M s β b) := by
  rw [← cubeCubeCov_ofPerm G (L := M) hc hi β (Equiv.swap 0 i) x y]
  apply axial_test he hs hc hi β _ _ ha hb
  exact (actSite_swap_zero M i y).trans
    (h.trans (congrArg (fun u : ZMod M ↦ u + ((a + b + 1 : ℕ) : ZMod M))
      (actSite_swap_zero M i x).symm))

include he hs hc hi in
theorem from_displacement (β : ℝ) (z : Site4D (cube4 M)) (x : SiteZ4)
    (hn : infNormZ4 x = a + b + 1) (ha : a < m) (hb : b < m) :
    |cubeCubeCov G s β z (atSite z x)| ≤ max (height M s β a) (height M s β b) := by
  obtain ⟨i,_,hi'⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
    (fun i ↦ (x i).natAbs)
  have hv : (x i).natAbs = a + b + 1 := hi'.symm.trans hn
  rcases le_total 0 (x i) with hp|hp
  · apply axis_test he hs hc hi β _ _ ha hb i
    have h : x i = ((a + b + 1 : ℕ) : ℤ) := by omega
    rw [atSite,h,Int.cast_natCast]
  rw [cubeCubeCov_symm]
  apply axis_test he hs hc hi β _ _ ha hb i
  have h : x i = -((a + b + 1 : ℕ) : ℤ) := by omega
  rw [atSite,h,Int.cast_neg,Int.cast_natCast]
  ring

include he hs hc hi in
theorem axial_height (β : ℝ) (z : Site4D (cube4 M)) (x : SiteZ4)
    (h₁ : 1 ≤ infNormZ4 x) (h₂ : infNormZ4 x < 2 * m) :
    ∃ k : ℕ, k < m ∧ 2 * k ≤ infNormZ4 x ∧ infNormZ4 x ≤ 2 * k + 2 ∧
      |cubeCubeCov G s β z (atSite z x)| ≤ height M s β k := by
  let a := infNormZ4 x / 2
  let b := (infNormZ4 x - 1) / 2
  have h := from_displacement he hs hc hi β z x (a := a) (b := b)
    (by unfold a b; omega) (by unfold a; omega) (by unfold b; omega)
  rcases le_max_iff.mp h with h|h
  · exact ⟨a,by unfold a; omega,by unfold a; omega,by unfold a; omega,h⟩
  exact ⟨b,by unfold b; omega,by unfold b; omega,by unfold b; omega,h⟩

include he hs hc hi in
theorem propagate (β : ℝ) {k q n : ℕ} (hn : k + (n + 1) * q < m)
    {D : ℝ} (hd : 0 ≤ D) (h : height M s β k ≤ D * height M s β (k + q)) :
    height M s β (k + q) ≤ D ^ n * height M s β (k + (n + 1) * q) := by
  let u (a : ℕ) := height M s β (k + a * q)
  have hh (a : ℕ) (ha : a ≤ n + 1) : k + a * q < m :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right q ha) k) hn
  have hu (a) (ha : a ≤ n + 1) : 0 ≤ u a := height_nn he hs hc hi β (hh a ha)
  have hv (a) (ha : a + 1 + 1 ≤ n + 1) : u (a + 1) ^ 2 ≤ u a * u (a + 1 + 1) :=
    mid_height he hs hc hi β (hh a (by omega)) (hh _ ha) (by ring)
  have h₀ : u 0 ≤ D * u 1 := by simpa only [u,zero_mul,add_zero,one_mul] using h
  have hp := le_pow_mul_of_first u hu hv hd h₀ n 1 (by omega)
  simpa only [u,one_mul,add_comm 1 n] using hp

end
end Aperanton.AxialPropagationOfACubeCovarianceByWilsonReflection4D
