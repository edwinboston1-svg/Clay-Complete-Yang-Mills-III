/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdWindowMacroscopicTailElimination4D

/-!
# Forged control 3: `CWMT2` with `swapDefect4D ≤ 1 / 2` instead of `≤ 1 / 80`

`coldWindow_regionCondExpect_reflPair_cluster` asks `swapDefect4D G (charPlaq G R_rep) β N₀ ≤
1 / 80` so that the single-step block contraction of `ColdCubeWindowCluster4D` closes at rate
`17 / 20`. Countermodel: above the `1 / 80` threshold (e.g. arbitrary `N₀` outside the cold regime
where `swapDefect4D` can reach `1 / 2`), `(17 / 20) ^ (j / N₀)` decay at scale `N₀` does not hold.
-/
set_option autoImplicit false

namespace Aperanton.ColdWindowMacroscopicTailElimination4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.RegionConditionalExpectation4D
open Aperanton.SlabTwoSliceReduction4D
open Aperanton.ColdCubeWindowCluster4D
open Aperanton.ColdWindowMacroscopicTailElimination4D

noncomputable section

theorem forged3_window_cluster_without_one_eightieth_coldness
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R_rep : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold_bad : swapDefect4D G (charPlaq G R_rep) β N₀ ≤ 1 / 2)
    (k M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) {k₀' w : ℕ} (hw : 1 ≤ w) {C : ℝ}
    (P : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → Prop) [DecidablePred P]
    (hPQ : ∀ p : Plaquette4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)),
      plaqReads P p → plaqInside (slabClosed ((k₀' + 1 : ℕ) : ZMod (2 * M)) w) p)
    {Φ : (Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) → ℝ}
    (hΦ : Continuous Φ)
    (hΦ_gauge : ∀ (γ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G)
      (U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G),
      Φ (gaugeTransform4D γ U) = Φ U)
    (hΦ_slab : ∀ U₁ U₂ : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G,
      (∀ e : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)),
        slabClosed ((k₀' + 1 : ℕ) : ZMod (2 * M)) w e → U₁ e = U₂ e) → Φ U₁ = Φ U₂)
    (hC : ∀ U, |Φ U| ≤ C) (j g' : ℕ)
    (hL : 2 * (w + 1) + (2 * k₀' + 1) + j + g' = 2 * M) (hg' : M ≤ g' + 1) :
    let F_cond := regionCondExpect G (charPlaq G R_rep) β P Φ
    |ymExpect4D G (charPlaq G R_rep) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (fun U ↦ F_cond (reflLinkConfig0 U) * F_cond (shift0Conf (j : ℤ) U)) -
        ymExpect4D G (charPlaq G R_rep) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) F_cond ^ 2| ≤
      (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) *
          max (ymExpect4D G (charPlaq G R_rep) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
              (fun U ↦ F_cond (reflLinkConfig0 U) * F_cond U) -
            ymExpect4D G (charPlaq G R_rep) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
              F_cond ^ 2) 0 +
        12 * C ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) := by
  have h := coldWindow_regionCondExpect_reflPair_cluster G R_rep hβ hN₀
  exact h hcold_bad k M hM (k₀' := k₀') (w := w) hw (C := C) P hPQ (Φ := Φ) hΦ hΦ_gauge hΦ_slab
    hC j g' hL hg'

end

end Aperanton.ColdWindowMacroscopicTailElimination4DForged3
