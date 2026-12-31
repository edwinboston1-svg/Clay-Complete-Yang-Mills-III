import Aperanton.ColdCubeAllAxisCellCovAndTail4D

set_option autoImplicit false

namespace Aperanton.ColdCubeAllAxisCellCovAndTail4DProbe2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ColdPairTail4D
open Aperanton.ColdCubeAllAxisCellCovAndTail4D

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of each control of this
-- folder: the same binder list and the same call, with the bent place as the module's row has
-- it. If one of these did not compile, the refusal of its control would decide nothing.

-- The unbent copy of `Forged1` (the control asks the bar `1` for `1 / 80`) and of `Forged2`
-- (the control asks `0 ≤ torusInfDist` for `3 ≤ torusInfDist`): `CCAC2d` kept whole.
theorem unbent_forged1_2
    (R : ContUnitaryRep SU2Group 2) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D SU2Group (charPlaq SU2Group R) β N₀ ≤ 1 / 80)
    (k : ℕ) (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    (x w : Site4D (cube4 (2 * M))) (hd3 : 3 ≤ torusInfDist (2 * M) x w) :
    |cubeCubeCov SU2Group (N := cube4 (2 * M)) (charPlaq SU2Group R) β x w| ≤
      ((3 * (2 : ℝ) + 2) / 2) ^ 2 *
        ((17 / 20 : ℝ) ^ (((torusInfDist (2 * M) x w - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) :=
  @cold_cube_cube_torusInfDist_abs_le SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β hβ N₀ hN₀ hcold k hk M inferInstance hM hM4 x w hd3

-- The unbent copy of `Forged3` (the control asks `ε ≤ 0` for `0 < ε`).
theorem unbent_forged3
    (R : ContUnitaryRep SU2Group 2) {N₀ : ℕ} (hN₀ : 0 < N₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ j₀ : ℕ, 3 ≤ ρ ∧ 2 ≤ j₀ ∧ ∀ (β : ℝ), 0 < β →
      swapDefect4D SU2Group (charPlaq SU2Group R) β N₀ ≤ 1 / 80 → ∀ (k : ℕ), j₀ ≤ k →
        ∀ (M : ℕ) [NeZero M], M = 2 ^ k * N₀ →
          ∀ (x : Site4D (cube4 (2 * M))),
            ∑ w : Site4D (cube4 (2 * M)),
              (if ρ < torusInfDist (2 * M) x w then
                |cubeCubeCov SU2Group (N := cube4 (2 * M))
                  (charPlaq SU2Group R) β x w| else 0) ≤ ε :=
  @exists_cold_cube_far_susceptibility_le SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R N₀ hN₀ ε hε

-- The unbent copy of `Forged4` (the control has no window binder and hands `hβ0 : 0 < β` in
-- the window's place) and of `Forged6` (the control asks `β ≤ 1 / (43 * d)` for
-- `β ≤ 1 / (430 * d)`): `CCAC4b` kept whole, with the window as the row asks it.
theorem unbent_forged4_6
    (C : CompactNonAbelianGaugeCarrier SU2Group 2) {β : ℝ} (hβ0 : 0 < β)
    (hβle : β ≤ 1 / (430 * ((2 : ℕ) : ℝ)))
    (k : ℕ) (hk : 1 ≤ k)
    (x w : Site4D (cube4 (2 * (2 ^ k * 16))))
    (hd3 : 3 ≤ torusInfDist (2 * (2 ^ k * 16)) x w) :
    |cubeCubeCov SU2Group (N := cube4 (2 * (2 ^ k * 16))) C.wilsonPlaq β x w| ≤
      ((3 * (2 : ℝ) + 2) / 2) ^ 2 *
        ((17 / 20 : ℝ) ^ (((torusInfDist (2 * (2 ^ k * 16)) x w - 3 : ℕ) : ℝ) / 16) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) :=
  @unconditional_dyadic_allAxis_cubeCubeCov_decay SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 C β hβ0 hβle k hk x w hd3

-- The unbent copy of `Forged5` (the control asks the bar `1 / 75` for `1 / 80`): `CCAC3a`,
-- the row that `BoxAveragedCubeVarianceAndColdTopHoffB4D` uses, kept whole.
theorem unbent_forged5
    (R : ContUnitaryRep SU2Group 2) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D SU2Group (charPlaq SU2Group R) β N₀ ≤ 1 / 80)
    (k : ℕ) (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    (x : Site4D (cube4 (2 * M))) (ρ : ℕ) (hρ : 3 ≤ ρ) :
    ∑ w : Site4D (cube4 (2 * M)),
        (if ρ < torusInfDist (2 * M) x w then
          |cubeCubeCov SU2Group (N := cube4 (2 * M)) (charPlaq SU2Group R) β x w| else 0) ≤
      ((3 * (2 : ℝ) + 2) / 2) ^ 2 *
        (64 * tailRate N₀ ^ (ρ + 1) / (tailRate N₀ ^ 12 * (1 - tailRate N₀) ^ 4) +
          4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) :=
  @cold_cube_far_susceptibility_le SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β hβ N₀ hN₀ hcold k hk M inferInstance hM hM4 x ρ hρ

#print axioms unbent_forged1_2
#print axioms unbent_forged3
#print axioms unbent_forged4_6
#print axioms unbent_forged5

end Aperanton.ColdCubeAllAxisCellCovAndTail4DProbe2
