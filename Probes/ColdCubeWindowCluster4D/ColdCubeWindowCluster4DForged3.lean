import Aperanton.ColdCubeWindowCluster4D

/-!
# Control 3 of the window cluster: a slab one slice longer than the arithmetic counts

The closing theorem asks that `F` reads only the closed slab of the width `w` that its
arithmetic hypothesis counts. Here `F` is allowed to read the closed slab of the width `w + 1`,
one slice and one layer more, with the arithmetic hypothesis unchanged.

The Clay-synthesis page, section 9T.5. It must stop with exactly one error. 2026-11-29.
Written by the script s3/repair/c1/gen_probes.mjs.
-/

set_option autoImplicit false

namespace Aperanton.ColdCubeWindowCluster4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SlabTwoSliceReduction4D
open Aperanton.ColdCubeWindowCluster4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem forged_locality {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) {k₀' w : ℕ} (hw : 1 ≤ w) {C : ℝ}
    {F : (Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) → ℝ}
    (hF : Continuous F)
    (hF_gauge : ∀ (γ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G)
      (U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G),
      F (gaugeTransform4D γ U) = F U)
    (hF_loc_bad : ∀ U₁ U₂ : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G,
      (∀ e : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)),
        slabClosed ((k₀' + 1 : ℕ) : ZMod (2 * M)) (w + 1) e → U₁ e = U₂ e) → F U₁ = F U₂)
    (hC : ∀ U, |F U| ≤ C) (j g' : ℕ)
    (hL : 2 * (w + 1) + (2 * k₀' + 1) + j + g' = 2 * M) (hg' : M ≤ g' + 1) :
    |ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (fun U ↦
          F (reflLinkConfig0 U) * F (shift0Conf (j : ℤ) U)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) F ^ 2| ≤
      (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) *
          max (ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (fun U ↦
              F (reflLinkConfig0 U) * F U) -
            ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) F ^ 2) 0 +
        12 * C ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) :=
  coldCube_window_variance_cluster G R hβ hN₀ hcold k M hM hw hF hF_gauge hF_loc_bad hC j g' hL hg'

end

end Aperanton.ColdCubeWindowCluster4DForged3
