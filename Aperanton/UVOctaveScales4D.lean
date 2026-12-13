/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoLoopRescaledSchedule4D
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.SimpleLieKillingCasimir4D

/-!
# Three Scalars of the Ultraviolet Modules: Their One Home
(`Aperanton.UVOctaveScales4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, section 5,
row `UD1` as corrected in its 5.3.

## What this file holds

Three definitions:

* `killingCouplingRatio F_sc L`: the ratio `F_sc.c_R / killingRatio L` of the quadratic constant of
  a faithful carrier to the Killing ratio of a group datum.
* `uvOctaveScale ℓ_conf s₀`: the length `2⁻ˢ⁰ * ℓ_conf`.
* `uvCoarseSide M₀ K s₁ m`: the side `twoLoopTorusSide M₀ (fun _ ↦ K m) s₁`, which is
  `2 * (2 ^ K m * (2 ^ s₁ * M₀))`.

Until this file `killingCouplingRatio` was defined in three modules, and the other two in two
modules each, the second copies under other names (`deepUVOctaveScale`, `twoLoopCoarseUVSide`).
Each pair was one term (equalities closed by `rfl`, taken before the change). Those modules now
read the three from here.

## What this file does not prove

It holds no theorem. `(UNB)` and the four-dimensional continuum gap are not proved, and nothing
here shortens them.
-/

set_option autoImplicit false

namespace Aperanton.UVOctaveScales4D

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D

noncomputable section

/-- The ratio `F_sc.c_R / killingRatio L` that matches the bare inverse couplings of a faithful
    carrier `F_sc : FaithfulGaugeCarrier G_sc d_sc` and of `L : IsCompactConnectedSimpleLieGroup G`,
    so that their quadratic Lie-algebra traces coincide. -/
def killingCouplingRatio
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  F_sc.c_R / killingRatio L

/-- The physical length `2⁻ˢ⁰ * ℓ_conf` of the dyadic octave `s₀`. -/
def uvOctaveScale (ℓ_conf : ℝ) (s₀ : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ s₀ * ℓ_conf

/-- The coarse torus side `2 * (2 ^ K m * (2 ^ s₁ * M₀))` reached after `m - s₁` dyadic coarsening
    steps from `twoLoopTorusSide M₀ K m`. -/
abbrev uvCoarseSide (M₀ : ℕ) (K : ℕ → ℕ) (s₁ m : ℕ) : ℕ :=
  twoLoopTorusSide M₀ (fun _ ↦ K m) s₁

end

end Aperanton.UVOctaveScales4D
