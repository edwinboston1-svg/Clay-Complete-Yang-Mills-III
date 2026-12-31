/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

/-!
# Control `Forged3` for `Aperanton.MultiChannelCurvedUVAndOPEDischarge4D`

Bends the isotropic `2^{++}` renormalization condition `P.Z_2pp_diag m = P.Z_2pp_off m` in
`hypercube18_latticeMixedSchwinger_signedPerm384_equivariant` to `hZ_bad : 0 < P.Z_2pp_diag m`
(anisotropic `Z_2pp_diag ≠ Z_2pp_off` breaks `O(4)` / rank-2 tensor equivariance when combined
with diagonal vs off-diagonal projections). Lean must refuse `hZ_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelCurvedUVAndOPEDischarge4DForged3

open Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.LatticeGroup4D
open Aperanton.LatticeGroup4D.SignedPerm4 (toOrthogonal)
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

theorem forged3_signedPerm384_equivariant_without_isotropic_Z2pp
    {G : Type*} [iG : Group G] [iT : TopologicalSpace G] [iTG : IsTopologicalGroup G]
    [iC : CompactSpace G] [iT2 : T2Space G] [iSC : SecondCountableTopology G]
    [iM : MeasurableSpace G] [iB : BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [iN : ∀ m : ℕ, NeZero (N_lat m)]
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (m : ℕ)
    (hφ_b4 : ∀ (g : SignedPerm4) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_0pp m (actCellIso g x) (actConfIso G g U) = φ_0pp m x U)
    (P : CurvatureRenormTower4D)
    (hZ_bad : 0 < P.Z_2pp_diag m)
    (a : ℝ) (ha : 0 < a) (β : ℝ)
    (n : ℕ) (hs : Fin n → HypercubeCurv18Tag4D) (g : SignedPerm4)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat m)) a n
        (fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
          (embedTag4D (hs i).toCurvatureTag) m)
        (schwartzO4N n (toOrthogonal g⁻¹) F) =
      ((∏ i : Fin n, mcHypercubeSignedPermSign g (hs i) : ℝ) : ℂ) *
        latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat m)) a n
          (fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
            (embedTag4D (mcHypercubeSignedPermTag g (hs i)).toCurvatureTag) m) F :=
  ((@hypercube18_latticeMixedSchwinger_signedPerm384_equivariant G
    iG iT iTG iC iT2 iSC iM iB d d_aux C R_aux N_lat iN φ_0pp m hφ_b4 P hZ_bad
    a ha β).2.2.2 n hs g F).1

end Aperanton.MultiChannelCurvedUVAndOPEDischarge4DForged3
