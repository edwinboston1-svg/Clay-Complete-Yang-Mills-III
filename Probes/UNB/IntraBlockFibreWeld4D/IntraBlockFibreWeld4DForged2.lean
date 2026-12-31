/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockFibreWeld4D

/-!
# Control `Forged2` for `Aperanton.IntraBlockFibreWeld4D`

The probe's `K2` with one bent piece: the number of non-tree bonds of a cell is claimed to be
`50` where `card_cellNonTreeIdx` gives `49`. Lean must refuse the term with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.IntraBlockFibreWeld4DForged2

open Aperanton Aperanton.DressedBlockedTheory4D

theorem forged2_fifty_non_tree_bonds : Fintype.card CellNonTreeIdx = 50 :=
  card_cellNonTreeIdx.1

end Aperanton.IntraBlockFibreWeld4DForged2
