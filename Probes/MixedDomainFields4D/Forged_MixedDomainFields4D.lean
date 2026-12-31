import Aperanton.MixedDomainFields4D

/-!
# A forged claim on MixedDomainFields4D

THE CLAIM: the fields of two channels commute on the common domain for EVERY pair of tests.
The module proves the commutation for tests whose supports are at spacelike separation; with
no condition on the supports the claim would make every pair of fields commute.

STAKED BEFORE THE RUN: one error, a type mismatch at the term trivial (a proof of True where
the spacelike separation of the two supports is asked).
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MixedDomainFields4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {L : IsCompactConnectedSimpleLieGroup G} {core : GroundedYangMills4DCore G L}
  (Q : MultiChannelCurvatureFieldSystem4D G L core)

example (a b : Q.ChannelIdx) (f g : SchwartzMap Spacetime4 ℂ) (v : D_borchers Q) :
    field Q a f (field Q b g v) = field Q b g (field Q a f v) :=
  spacelike_commute Q a b f g (fun _ _ _ _ ↦ trivial) v

end
