import Aperanton.WilsonProjectedHeadTuple4D
open Aperanton.WilsonProjectedHeadTuple4D
example : (1 / 2 : ℝ) ^ 1 ≤ cutPoly 1 1 1 :=
  cutPoly_lower (w := 1) (c := 1) (k := 1) (by norm_num) (by norm_num)
