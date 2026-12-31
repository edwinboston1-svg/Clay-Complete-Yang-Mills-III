import Aperanton.JoiningTheFacesOfAWilsonStripInOrder4D
import Aperanton.OrientedFacesAndTwoDisjointFourteenLinkLoops4D

/-!
# Matching both strips to their plaquette products

The certificates choose the orientation and starting point of each square.
Checks of finite words use kernel reduction. Group cancellation then identifies
the projected loops and the middle square after all fourteen joins.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace WilsonStrip.Box
open MeasureTheory Link WilsonLoopFillings4D

def back (w : Word) : Word := w.reverse.map (fun a => (a.1, !a.2))

theorem walk_back (v : Nat → Link) (w : Word) : walk v (back w) = (walk v w)⁻¹ := by
  induction w with
  | nil => simp [walk, back]
  | cons a w ih =>
    have h : back (a :: w) = back w ++ [(a.1, !a.2)] := by simp [back]
    rw [h, walk_append, ih, walk_cons v a, mul_inv_rev]
    cases a with
    | mk n b => cases b <;> simp [walk, readLink]

def align (w : Word) (a : Nat × Bool) : Word :=
  let p := if a.2 then back w else w
  p.drop a.1 ++ p.take a.1

theorem trace_align (v : Nat → Link) (w : Word) (a : Nat × Bool) :
    traceWord v (align w a) = traceWord v w := by
  unfold traceWord align
  dsimp only
  rw [walk_append, tr_swap, ← walk_append, List.take_append_drop]
  cases a.2 <;> simp [walk_back]

def alignAll : List Word → List (Nat × Bool) → List Word
  | w :: ws, a :: as => align w a :: alignAll ws as
  | ws, _ => ws

theorem traces_align (v : Nat → Link) (ws : List Word) (cs : List (Nat × Bool)) :
    traces v (alignAll ws cs) = traces v ws := by
  induction ws generalizing cs with
  | nil => cases cs <;> rfl
  | cons w ws ih =>
    cases cs with
    | nil => rfl
    | cons a cs =>
      simp only [alignAll, traces, List.map_cons, List.prod_cons, trace_align]
      rw [show ((alignAll ws cs).map (traceWord v)).prod = (ws.map (traceWord v)).prod from ih cs]

def faceOfPiece (p : Piece) := p.1 :: back p.2

theorem traces_strip (v : Nat → Link) (ps : List Piece) (middle : Word) :
    traces v (ps.map faceOfPiece ++ [middle]) = squares v ps * traceWord v middle := by
  have h : traceWord v ∘ faceOfPiece = square v := by
    funext p
    simp [traceWord, faceOfPiece, walk_cons, walk_back, square]
  simp [traces, List.map_map, h, squares]

theorem strip_start (v : Nat → Link) (l other middle : Word) (fs : List Face)
    (ps : List Piece) (cs : List (Nat × Bool)) (h : ps.map Prod.fst = l)
    (he : alignAll (fs.map faceWord) cs = ps.map faceOfPiece ++ [middle]) :
    traceWord v l * traceWord v other * traces v (fs.map faceWord) =
      withStrip v ps [] [other, middle] := by
  rw [← traces_align v _ cs, he, traces_strip]
  simp only [withStrip, h, List.append_nil, traces, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  ring

def piecesX : List Piece :=
  [((68, true), [(24, false), (69, true), (12, true)]),
   ((60, true), [(12, false), (61, true), (0, true)]),
   ((2, false), [(0, false), (4, false), (8, true)]),
   ((9, false), [(8, false), (10, false), (11, true)]),
   ((66, false), [(11, false), (67, false), (23, true)]),
   ((74, false), [(23, false), (75, false), (35, true)]),
   ((30, true), [(35, false), (31, true), (29, true)]),
   ((78, false), [(29, false), (79, false), (41, true)]),
   ((86, false), [(41, false), (87, false), (53, true)]),
   ((49, true), [(53, false), (51, true), (48, true)]),
   ((50, false), [(48, false), (52, false), (56, true)]),
   ((88, true), [(56, false), (89, true), (44, true)]),
   ((80, true), [(44, false), (81, true), (32, true)]),
   ((26, true), [(32, false), (28, true), (24, true)])]

def choicesX : List (Nat × Bool) :=
  [(3, false), (3, false), (0, true), (0, true), (0, true), (0, true), (3, false),
        (0, true), (0, true), (3, false), (0, true), (3, false), (3, false), (3, false),
        (2, true)]

def middleX : Word := [(31, true), (27, true), (28, false), (34, false)]
def armAX : Word := [(69, true), (61, true), (4, false), (10, false), (67, false), (75, false)]
def armBX : Word := [(79, false), (87, false), (51, true), (52, false), (89, true), (81, true)]
def connectorPX : Word := [(31, true)]
def connectorQX : Word := [(28, true)]
def connectorRX : Word := [(34, true)]
def connectorSX : Word := [(27, true)]

set_option maxHeartbeats 2000000 in
-- The kernel checks all fourteen successive link substitutions.
theorem matchesX (v : Nat → Link) :
    traceWord v loopWordX * traceWord v loopWordY * traces v (facesX.map faceWord) =
      withStrip v piecesX [] [loopWordY, middleX] :=
  strip_start v _ _ _ _ _ choicesX (by decide +kernel) (by decide +kernel)

def piecesY : List Piece :=
  [((69, true), [(24, true), (68, true), (12, false)]),
   ((61, true), [(12, true), (60, true), (0, false)]),
   ((4, false), [(0, true), (2, false), (8, false)]),
   ((10, false), [(8, true), (9, false), (11, false)]),
   ((67, false), [(11, true), (66, false), (23, false)]),
   ((75, false), [(23, true), (74, false), (35, false)]),
   ((34, true), [(35, true), (33, true), (32, false)]),
   ((81, false), [(32, true), (80, false), (44, false)]),
   ((89, false), [(44, true), (88, false), (56, false)]),
   ((52, true), [(56, true), (50, true), (48, false)]),
   ((51, false), [(48, true), (49, false), (53, false)]),
   ((87, true), [(53, true), (86, true), (41, false)]),
   ((79, true), [(41, true), (78, true), (29, false)]),
   ((27, true), [(29, true), (25, true), (24, false)])]

def choicesY : List (Nat × Bool) :=
  [(2, true), (2, true), (1, false), (1, false), (1, false), (1, false), (2, true),
        (1, false), (1, false), (2, true), (1, false), (2, true), (2, true), (2, true),
        (2, true)]

def middleY : Word := [(30, true), (25, true), (26, false), (33, false)]
def armAY : Word := [(68, true), (60, true), (2, false), (9, false), (66, false), (74, false)]
def armBY : Word := [(78, false), (86, false), (49, true), (50, false), (88, true), (80, true)]
def connectorPY : Word := [(30, true)]
def connectorQY : Word := [(26, true)]
def connectorRY : Word := [(33, true)]
def connectorSY : Word := [(25, true)]

set_option maxHeartbeats 2000000 in
-- The kernel checks all fourteen successive link substitutions.
theorem matchesY (v : Nat → Link) :
    traceWord v loopWordY * traceWord v loopWordX * traces v (facesY.map faceWord) =
      withStrip v piecesY [] [loopWordX, middleY] :=
  strip_start v _ _ _ _ _ choicesY (by decide +kernel) (by decide +kernel)

theorem projectionX (v : Nat → Link) :
    traceWord v (piecesX.flatMap Prod.snd) = traceWord v [(69, true), (61, true),
        (4, false), (10, false), (67, false), (75, false), (31, true), (79, false),
        (87, false), (51, true), (52, false), (89, true), (81, true), (28, true)] := by
  have h : walk v (piecesX.flatMap Prod.snd) =
      readLink v (24, false) * walk v [(69, true), (61, true), (4, false), (10, false),
        (67, false), (75, false), (31, true), (79, false), (87, false), (51, true),
        (52, false), (89, true), (81, true), (28, true)] * (readLink v (24, false))⁻¹ := by
    simp only [piecesX, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      walk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, readLink,
      Bool.false_eq_true, ite_false, ite_true, mul_one, mul_assoc, inv_mul_cancel_left]
  unfold traceWord
  rw [h, tr_conjugate]

theorem finishX (v : Nat → Link) :
    traceWord v ([] ++ piecesX.flatMap Prod.snd) * traces v [loopWordY, middleX] =
      firstLoop (walk v armAX) (walk v armBX) (walk v connectorPX) (walk v connectorQX) *
      secondLoop (walk v armAX) (walk v armBX) (walk v connectorRX) (walk v connectorSX) *
      middleSquare (walk v connectorPX) (walk v connectorQX)
        (walk v connectorRX) (walk v connectorSX) := by
  rw [List.nil_append, projectionX]
  simp only [traces, traceWord, firstLoop, secondLoop, middleSquare, loopWordY, middleX,
    armAX, armBX, connectorPX, connectorQX, connectorRX, connectorSX,
    walk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, readLink, Bool.false_eq_true,
    ite_false, ite_true, mul_inv_rev, inv_inv, mul_one, mul_assoc]

theorem projectionY (v : Nat → Link) :
    traceWord v (piecesY.flatMap Prod.snd) = traceWord v [(68, true), (60, true),
        (2, false), (9, false), (66, false), (74, false), (33, true), (80, false),
        (88, false), (50, true), (49, false), (86, true), (78, true), (25, true)] := by
  have h : walk v (piecesY.flatMap Prod.snd) =
      readLink v (24, true) * walk v [(68, true), (60, true), (2, false), (9, false),
        (66, false), (74, false), (33, true), (80, false), (88, false), (50, true),
        (49, false), (86, true), (78, true), (25, true)] * (readLink v (24, true))⁻¹ := by
    simp only [piecesY, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      walk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, readLink,
      Bool.false_eq_true, ite_false, ite_true, inv_inv, mul_one, mul_assoc,
      mul_inv_cancel_left]
  unfold traceWord
  rw [h, tr_conjugate]

theorem finishY (v : Nat → Link) :
    traceWord v ([] ++ piecesY.flatMap Prod.snd) * traces v [loopWordX, middleY] =
      firstLoop (walk v armAY) (walk v armBY) (walk v connectorPY) (walk v connectorQY) *
      secondLoop (walk v armAY) (walk v armBY) (walk v connectorRY) (walk v connectorSY) *
      middleSquare (walk v connectorPY) (walk v connectorQY)
        (walk v connectorRY) (walk v connectorSY) := by
  rw [List.nil_append, projectionY]
  simp only [traces, traceWord, firstLoop, secondLoop, middleSquare, loopWordX, middleY,
    armAY, armBY, connectorPY, connectorQY, connectorRY, connectorSY,
    walk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, readLink, Bool.false_eq_true,
    ite_false, ite_true, mul_inv_rev, inv_inv, mul_one, mul_assoc]
  ring

variable {Space : Type*} [MeasurableSpace Space] {law : Measure Space}
  {U : Space → Nat → Link}

set_option maxHeartbeats 2000000 in
-- The kernel checks all fourteen successive link substitutions.
theorem presentationX (indep : IndependentTranslations law U) :
    JointFilling law (fun u => traceWord (U u) loopWordX * traceWord (U u) loopWordY *
      traces (U u) (facesX.map faceWord)) 14 := by
  refine ⟨fun u => walk (U u) armAX,
    fun u => walk (U u) armBX,
    fun u => walk (U u) connectorPX,
    fun u => walk (U u) connectorQX,
    fun u => walk (U u) connectorRX,
    fun u => walk (U u) connectorSX, ?_, ?_, ?_, ?_⟩
  · unfold armAX
    refine fresh_word indep _ _ _ (by decide) (by decide) ?_
    intro v u h
    dsimp only
    rw [unchanged h (w := armBX) (by decide),
        unchanged h (w := connectorPX) (by decide),
        unchanged h (w := connectorQX) (by decide),
        unchanged h (w := connectorRX) (by decide),
        unchanged h (w := connectorSX) (by decide)]
  · unfold armBX
    refine fresh_word indep _ _ _ (by decide) (by decide) ?_
    intro v u h
    dsimp only
    rw [unchanged h (w := connectorPX) (by decide),
        unchanged h (w := connectorQX) (by decide),
        unchanged h (w := connectorRX) (by decide),
        unchanged h (w := connectorSX) (by decide)]
  · unfold connectorPX
    refine fresh_word indep _ _ _ (by decide) (by decide) ?_
    intro v u h
    dsimp only
    rw [unchanged h (w := connectorQX) (by decide),
        unchanged h (w := connectorRX) (by decide),
        unchanged h (w := connectorSX) (by decide)]
  · refine join_in_order indep piecesX [] [loopWordY, middleX] (by decide +kernel)
      (fun u => ?_) (fun u => finishX (U u))
    exact matchesX (U u)

set_option maxHeartbeats 2000000 in
-- The kernel checks all fourteen successive link substitutions.
theorem presentationY (indep : IndependentTranslations law U) :
    JointFilling law (fun u => traceWord (U u) loopWordX * traceWord (U u) loopWordY *
      traces (U u) (facesY.map faceWord)) 14 := by
  refine ⟨fun u => walk (U u) armAY,
    fun u => walk (U u) armBY,
    fun u => walk (U u) connectorPY,
    fun u => walk (U u) connectorQY,
    fun u => walk (U u) connectorRY,
    fun u => walk (U u) connectorSY, ?_, ?_, ?_, ?_⟩
  · unfold armAY
    refine fresh_word indep _ _ _ (by decide) (by decide) ?_
    intro v u h
    dsimp only
    rw [unchanged h (w := armBY) (by decide),
        unchanged h (w := connectorPY) (by decide),
        unchanged h (w := connectorQY) (by decide),
        unchanged h (w := connectorRY) (by decide),
        unchanged h (w := connectorSY) (by decide)]
  · unfold armBY
    refine fresh_word indep _ _ _ (by decide) (by decide) ?_
    intro v u h
    dsimp only
    rw [unchanged h (w := connectorPY) (by decide),
        unchanged h (w := connectorQY) (by decide),
        unchanged h (w := connectorRY) (by decide),
        unchanged h (w := connectorSY) (by decide)]
  · unfold connectorPY
    refine fresh_word indep _ _ _ (by decide) (by decide) ?_
    intro v u h
    dsimp only
    rw [unchanged h (w := connectorQY) (by decide),
        unchanged h (w := connectorRY) (by decide),
        unchanged h (w := connectorSY) (by decide)]
  · refine join_in_order indep piecesY [] [loopWordX, middleY] (by decide +kernel)
      (fun u => ?_) (fun u => finishY (U u))
    rw [mul_comm (traceWord _ loopWordX)]
    exact matchesY (U u)

end WilsonStrip.Box
