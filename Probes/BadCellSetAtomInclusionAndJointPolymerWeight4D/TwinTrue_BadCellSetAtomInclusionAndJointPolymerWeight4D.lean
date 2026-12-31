import Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D

open Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D

/- THE TWIN OF THE FORGED CONTROL: the same script, with the bound the module proves (100) in
   the place of the forged bound (50). If this text is accepted, the forged control fails on
   its claim and not on a limit of the tactic. -/
example : Fintype.card CellBadAtom4D ≤ 100 := by
  have h100 := card_cellPlaqSlot4D_and_atom4D.2
  omega
