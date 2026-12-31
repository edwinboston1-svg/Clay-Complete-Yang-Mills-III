/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D

/-!
# Forged Control 4: Identity-Twist Anchor `τ 0 = 1` Dropped in `PCTC4a`

Countermodel: for `A = Unit` (`|A| = 1`) and `τ () = z` a nontrivial `SU2Group` center twist with
`Zt z / Z < 1`, `|sectorMean ... 0 F - E[F]| = |Cov(twRatio, F)| / (Zt z / Z) > |Cov(twRatio, F)|`
whenever `Cov(twRatio, F) ≠ 0`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxSectorMeans4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D

example {A : Type} [AddCommGroup A] [Fintype A]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ)
    {τ : A → Fin 4 → SU2Group} (hτ0_bad : τ 0 = τ 0)
    {F : (Link4D N → SU2Group) → ℝ} (hF : Continuous F) :
    |sectorMean SU2Group s β N τ (0 : AddChar A ℂ) F - ymExpect4D SU2Group s β N F| ≤
      ∑ a : A, |ymCov4D SU2Group s β N (twRatio s β (timeTwist 0 (τ a))) F| :=
  @abs_sectorMean_zero_sub_ymExpect4D_le_sum_cov SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    A inferInstance inferInstance N inferInstance s hs β τ hτ0_bad F hF
