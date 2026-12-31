import Aperanton.ArbitraryAttachmentsToTheSixCoreVerticesPreservePencilEquality
import Aperanton.EveryCommonIntertwinerOfTheThirteenVertexTwinsVanishes

/-!
# The thirteen-vertex twins agree on linear pencils and separate at seven letters

These are the two exported triangulations 35538 and 35630. A varying
intertwiner preserves the determinant of each linear pencil. A fixed common
intertwiner must vanish. The order of five adjacency factors and two degree
factors explains the first disagreement. Collecting the words by their
numbers of factors loses the discrepancy.
-/

set_option autoImplicit false

namespace ThirteenVertexTwins

open Letter

/-- Any weighting that knows only the two counts cancels the signed discrepancy
of all exceptional terms in the expansion of a seventh power. -/
theorem exceptionalTermsCancel {R : Type*} [CommRing R] (weight : ℕ → ℕ → R) :
    ((rotations forward ++ rotations backward).map fun w =>
      weight (w.count step) (w.count degree) *
      ((orderedTrace firstFaces w : R) - (orderedTrace secondFaces w : R))).sum = 0 := by
  let contribution (v : ℕ × ℕ × ℕ × ℕ) :=
    weight v.1 v.2.1 * ((v.2.2.1 : R) - (v.2.2.2 : R))
  change (((rotations forward ++ rotations backward).map
    (contribution ∘ traceRecord))).sum = 0
  rw [← List.map_map, exceptionalRecords, List.map_append, List.sum_append,
    List.map_replicate, List.map_replicate, List.sum_replicate, List.sum_replicate]
  dsimp only [contribution]
  push_cast
  ring

/-- The length counts every letter in one trace. -/
theorem firstDifferenceAtSeven :
    IsLeast {n | ∃ w : List Letter, w.length = n ∧
      orderedTrace firstFaces w ≠ orderedTrace secondFaces w} 7 := by
  constructor
  · exact ⟨forward, rfl, by rw [forwardValues.1, forwardValues.2]; decide⟩
  · rintro n ⟨w, rfl, hne⟩
    exact Nat.le_of_not_lt fun h => hne (shortWordsAgree w (by omega))

/-- The polynomial test and the simultaneous intertwining test on the same matrices. -/
theorem pencilAgreementAndZeroCommonIntertwiner (R : Type*) [CommRing R]
    [IsDomain R] [CharZero R] :
    (∀ a b c : R, (pencil firstFaces a b c).det = (pencil secondFaces a b c).det) ∧
    (∀ S : Square R,
      liftEntries R (adjacency firstFaces) * S = S * liftEntries R (adjacency secondFaces) →
      liftEntries R (degreeMatrix firstFaces) * S = S * liftEntries R (degreeMatrix secondFaces) →
      S = 0) :=
  ⟨allLinearPencilsAgree, everyCommonIntertwinerVanishes⟩

end ThirteenVertexTwins
