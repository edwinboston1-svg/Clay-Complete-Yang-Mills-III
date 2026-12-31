import Aperanton.IndependentMarksAndConditionalComparison
open Aperanton.IndependentMarksAndConditionalComparison

example : reach 128 1 1 + 258 ≤ free 128 258 1 := by decide
-- This second example must fail. The width-257 collar misses by one.
example : reach 128 1 1 + 257 ≤ free 128 257 1 := by decide
