import Aperanton.MixedDomainFields4D

/-!
# Known answers for MixedDomainFields4D

K1. The matrix element of a field between the vacuum and a vector of the domain is the inner
    product of the channel state of the conjugate test with that vector.
K2. Two fields applied to the vacuum word give the word of the two channels.
K3. The distribution of a channel at a vector, applied to a test, is the field of that test
    applied to the vector.
K4. A translation carries the word of a test to the word of the shifted test.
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

-- K1
example (γ : Q.ChannelIdx) (f : SchwartzMap Spacetime4 ℂ) (v : D_borchers Q) :
    ⟪Q.Ω_full, (field Q γ f v).val⟫_ℂ = ⟪Q.channelState γ (schwartzConj4 f), v.val⟫_ℂ := by
  have h := field_adjoint Q γ f ⟨Q.Ω_full, vacuum_mem_D_borchers Q⟩ v
  rw [field_vacuum] at h
  exact h

-- K2
example (a b : Q.ChannelIdx) (f g : SchwartzMap Spacetime4 ℂ) :
    field Q a f (field Q b g (word Q 0 Fin.elim0 vacTest0)) =
      word Q (0 + 1 + 1) (Fin.cons a (Fin.cons b Fin.elim0))
        (schwartzCons f (schwartzCons g vacTest0)) := by
  rw [field_word, field_word]

-- K3
example (γ : Q.ChannelIdx) (f : SchwartzMap Spacetime4 ℂ) (v : D_borchers Q) :
    fieldDistribution Q γ v f = (field Q γ f v).val := rfl

-- K4
example (a : Spacetime4) (s : ℕ) (β : Fin s → Q.ChannelIdx)
    (T : SchwartzMap (SpacetimeN s) ℂ) :
    translate Q a (word Q s β T) = word Q s β (schwartzShiftN s a T) :=
  translate_word Q a s β T

end
