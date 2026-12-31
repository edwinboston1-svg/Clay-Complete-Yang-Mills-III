import Aperanton.MultiChannelOffDiagExtraction4D

/-
  Negative control G4 for `Aperanton.MultiChannelOffDiagExtraction4D`:
  `plaqWordRadius_mono_sublist` handed a superlist hypothesis `h_bad : w.Sublist v` where
  `v.Sublist w` is required (must fail with exact 1 `Application type mismatch`).
-/

section Forged4Control

open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D

theorem forged_mc_os_g4 (v w : DisplacedPlaqMonomial4D) (h_bad : w.Sublist v) :
    plaqWordRadius v ≤ plaqWordRadius w :=
  plaqWordRadius_mono_sublist v w h_bad

end Forged4Control
