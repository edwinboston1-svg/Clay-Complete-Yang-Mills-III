/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVShortDistanceAFAndAnnulus4D

/-!
# Forged Probe 3: Coarse Mesh `a ≤ r_uv / 10` Where `a ≤ r_uv / 400` Is Required (`LEAN_RC=1`)

Hands `ha_bad : a ≤ r_uv / 10` to `afAlignedRefBump4D_shift_alignment` where `a ≤ r_uv / 400` is
required (rounding error `≤ a = r_uv / 10 > δ = (3 / 100) * r_uv`; must fail at `ha_bad`).
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.UVShortDistanceAFAndAnnulus4D

theorem forged3_coarse_spacing_shift_alignment
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {r_uv a : ℝ} (hr_uv : 0 < r_uv) (ha_pos : 0 < a) (ha_bad : a ≤ r_uv / 10)
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (hφ : ∀ (z v : Site4D N) (U : Link4D N → G), φ (z + v) (shiftConfig v U) = φ z U) :
    4 * ((3 / 100 : ℝ) * r_uv) ≤ (3 / 20 : ℝ) * r_uv :=
  (afAlignedRefBump4D_shift_alignment s β N hr_uv ha_pos ha_bad φ hφ).2.2.2.2.1
