import Aperanton.JointHaarWeightOfTwistedWilsonStrips4D

/-!
# Joining the faces of a Wilson strip in order

A piece records the link to integrate and a three-link detour around its
square. The Boolean test checks that this link occurs nowhere else in the
remaining factors. All equalities below hold for a joint law on configurations.
-/

set_option autoImplicit false

namespace WilsonStrip.Box

open MeasureTheory Link
noncomputable section

abbrev Letter := Nat × Bool
abbrev Word := List Letter
abbrev Piece := Letter × Word

variable {Space : Type*} [MeasurableSpace Space] {law : Measure Space}
  {U : Space → Nat → Link}

def IndependentTranslations (law : Measure Space) (U : Space → Nat → Link) : Prop :=
  ∀ n : Nat, n < 92 → ∀ (b : Bool) (z : Link), ∃ T : Space → Space,
    MeasurePreserving T law law ∧ ∀ u,
    (if b then (U (T u) n)⁻¹ else U (T u) n) = z * (if b then (U u n)⁻¹ else U u n) ∧
    ∀ m, m ≠ n → U (T u) m = U u m

def readLink (v : Nat → Link) (e : Letter) :=
  if e.2 then (v e.1)⁻¹ else v e.1

def walk (v : Nat → Link) (w : Word) := (w.map (readLink v)).prod

def traceWord (v : Nat → Link) (w : Word) := tr (walk v w)

theorem walk_append (v : Nat → Link) (p q : Word) :
    walk v (p ++ q) = walk v p * walk v q := by simp [walk]

theorem walk_cons (v : Nat → Link) (e : Letter) (p : Word) :
    walk v (e :: p) = readLink v e * walk v p := by simp [walk]

def avoids (n : Nat) (w : Word) := w.all (fun e => e.1 != n)

theorem unchanged {n : Nat} {v v' : Nat → Link} (h : ∀ m, m ≠ n → v' m = v m)
    {w : Word} (hw : avoids n w) : walk v' w = walk v w := by
  unfold walk
  apply congrArg List.prod
  apply List.map_congr_left
  intro a ha
  have hn : a.1 ≠ n := by simpa using List.all_eq_true.mp hw a ha
  simp [readLink, h _ hn]

def traces (v : Nat → Link) (ws : List Word) := (ws.map (traceWord v)).prod

def square (v : Nat → Link) (p : Piece) := tr (readLink v p.1 * (walk v p.2)⁻¹)

def squares (v : Nat → Link) (ps : List Piece) := (ps.map (square v)).prod

def withStrip (v : Nat → Link) (ps : List Piece) (done : Word) (rest : List Word) :=
  traceWord v (ps.map Prod.fst ++ done) * (squares v ps * traces v rest)

def check : List Piece → Word → List Word → Bool
  | [], _, _ => true
  | (e,w) :: ps, done, rest =>
    decide (e.1 < 92) && avoids e.1 w && avoids e.1 (ps.map Prod.fst ++ done) &&
      ps.all (fun a => avoids e.1 a.2) && rest.all (avoids e.1) &&
      check ps (done ++ w) rest

theorem square_factors_unchanged {n : Nat} {v v' : Nat → Link}
    (h : ∀ m, m ≠ n → v' m = v m) {ps : List Piece} {done : Word}
    (hp : avoids n (ps.map Prod.fst ++ done)) (hw : ps.all (fun a => avoids n a.2)) :
    squares v' ps = squares v ps := by
  unfold squares
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hmem
  have hn : p.1.1 ≠ n := by
    simpa using List.all_eq_true.mp hp p.1 (List.mem_append_left _ (List.mem_map_of_mem hmem))
  have h2 : avoids n p.2 := List.all_eq_true.mp hw p hmem
  simp only [square, unchanged h h2, readLink, h _ hn]

theorem traces_unchanged {n : Nat} {v v' : Nat → Link}
    (h : ∀ m, m ≠ n → v' m = v m) {rest : List Word} (hr : rest.all (avoids n)) :
    traces v' rest = traces v rest := by
  unfold traces
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  exact congrArg tr (unchanged h (List.all_eq_true.mp hr p hp))

theorem join_in_order (indep : IndependentTranslations law U)
    (ps : List Piece) (done : Word) (rest : List Word) (ok : check ps done rest)
    {f g : Space → ℝ}
    (start : ∀ u, f u = withStrip (U u) ps done rest)
    (finish : ∀ u, traceWord (U u) (done ++ ps.flatMap Prod.snd) * traces (U u) rest = g u) :
    Joins law ps.length f g := by
  induction ps generalizing done f with
  | nil =>
    refine Joins.done fun u => ?_
    rw [start]
    simpa [withStrip, squares] using finish u
  | cons piece ps ih =>
    rcases piece with ⟨e,w⟩
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨hn,hw⟩,hp⟩,hq⟩,hr⟩,hok⟩ := ok
    refine Joins.step (fun u => readLink (U u) e) (fun u => walk (U u) w)
      (fun u => walk (U u) (ps.map Prod.fst ++ done))
      (fun u => squares (U u) ps * traces (U u) rest) ?_ ?_ ?_
    · intro u
      rw [start]
      simp only [withStrip, traceWord, List.map_cons, List.cons_append, walk_cons,
        squares, List.prod_cons, square, mul_assoc]
    · intro z
      obtain ⟨T,hT,h⟩ := indep e.1 hn e.2 z
      refine ⟨T,hT,fun u => ⟨(h u).1, ?_⟩⟩
      simp only [unchanged (h u).2 hw, unchanged (h u).2 hp,
        traces_unchanged (h u).2 hr, square_factors_unchanged (h u).2 hp hq]
    · refine ih (done ++ w) hok ?_ ?_
      · intro u
        unfold withStrip traceWord
        rw [tr_swap, ← List.append_assoc, walk_append _ _ w]
      · intro u
        simpa only [List.flatMap_cons, List.append_assoc] using finish u

theorem fresh_word (indep : IndependentTranslations law U) (a : Letter) (p : Word)
    {Y : Type*} (c : Space → Y) (hn : a.1 < 92) (hp : avoids a.1 p)
    (hc : ∀ v u, (∀ m, m ≠ a.1 → U v m = U u m) → c v = c u) :
    Fresh law (fun u => walk (U u) (a :: p)) c := by
  intro z
  obtain ⟨T,hT,h⟩ := indep a.1 hn a.2 z
  refine ⟨T,hT,fun u => ⟨?_,hc _ _ (h u).2⟩⟩
  have e : readLink (U (T u)) a = z * readLink (U u) a := (h u).1
  dsimp only
  rw [walk_cons, walk_cons, unchanged (h u).2 hp, e, mul_assoc]

end
end WilsonStrip.Box
