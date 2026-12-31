import Aperanton.IncidenceSignsForTwoDisjointFourteenLinkWilsonLoops4D

/-!
# Oriented link words in the five-slice Wilson box

Vertices have label 8x + 4y + 2z + t. The twelve transverse edges in
each cube use lexicographic endpoint order. The last 32 edges run from
slice x to x+1. A true orientation bit selects the inverse of the
matrix for the edge with increasing endpoints.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace WilsonLoopFillings4D

abbrev Letter := Nat × Bool

def edgeId (e : Edge) : Nat := 12 * e.1.val + e.2.val

def parity (k : Nat) (w : List (Nat × Bool)) : Bool :=
  (w.countP (fun a => a.1 == k)) % 2 == 1

def loopWordX : List Letter :=
  [(68, true), (60, true), (2, false), (9, false), (66, false), (74, false), (30, true),
        (78, false), (86, false), (49, true), (50, false), (88, true), (80, true), (26, true)]

def loopWordY : List Letter :=
  [(69, true), (61, true), (4, false), (10, false), (67, false), (75, false), (34, true),
        (81, false), (89, false), (52, true), (51, false), (87, true), (79, true), (27, true)]

private def transverseWords : Fin 5 → Fin 6 → List Letter :=
  ![![[(0, false), (3, false), (5, true), (1, true)],
      [(8, false), (10, false), (11, true), (9, true)],
      [(0, false), (4, false), (8, true), (2, true)],
      [(5, false), (7, false), (11, true), (6, true)],
      [(1, false), (6, false), (9, true), (2, true)],
      [(3, false), (7, false), (10, true), (4, true)]],
    ![[(12, false), (15, false), (17, true), (13, true)],
      [(20, false), (22, false), (23, true), (21, true)],
      [(12, false), (16, false), (20, true), (14, true)],
      [(17, false), (19, false), (23, true), (18, true)],
      [(13, false), (18, false), (21, true), (14, true)],
      [(15, false), (19, false), (22, true), (16, true)]],
    ![[(24, false), (27, false), (29, true), (25, true)],
      [(32, false), (34, false), (35, true), (33, true)],
      [(24, false), (28, false), (32, true), (26, true)],
      [(29, false), (31, false), (35, true), (30, true)],
      [(25, false), (30, false), (33, true), (26, true)],
      [(27, false), (31, false), (34, true), (28, true)]],
    ![[(36, false), (39, false), (41, true), (37, true)],
      [(44, false), (46, false), (47, true), (45, true)],
      [(36, false), (40, false), (44, true), (38, true)],
      [(41, false), (43, false), (47, true), (42, true)],
      [(37, false), (42, false), (45, true), (38, true)],
      [(39, false), (43, false), (46, true), (40, true)]],
    ![[(48, false), (51, false), (53, true), (49, true)],
      [(56, false), (58, false), (59, true), (57, true)],
      [(48, false), (52, false), (56, true), (50, true)],
      [(53, false), (55, false), (59, true), (54, true)],
      [(49, false), (54, false), (57, true), (50, true)],
      [(51, false), (55, false), (58, true), (52, true)]]]

private def longitudinalWords : Fin 4 → Fin 12 → List Letter :=
  ![![[(0, false), (61, false), (12, true), (60, true)],
      [(1, false), (62, false), (13, true), (60, true)],
      [(2, false), (64, false), (14, true), (60, true)],
      [(3, false), (63, false), (15, true), (61, true)],
      [(4, false), (65, false), (16, true), (61, true)],
      [(5, false), (63, false), (17, true), (62, true)],
      [(6, false), (66, false), (18, true), (62, true)],
      [(7, false), (67, false), (19, true), (63, true)],
      [(8, false), (65, false), (20, true), (64, true)],
      [(9, false), (66, false), (21, true), (64, true)],
      [(10, false), (67, false), (22, true), (65, true)],
      [(11, false), (67, false), (23, true), (66, true)]],
    ![[(12, false), (69, false), (24, true), (68, true)],
      [(13, false), (70, false), (25, true), (68, true)],
      [(14, false), (72, false), (26, true), (68, true)],
      [(15, false), (71, false), (27, true), (69, true)],
      [(16, false), (73, false), (28, true), (69, true)],
      [(17, false), (71, false), (29, true), (70, true)],
      [(18, false), (74, false), (30, true), (70, true)],
      [(19, false), (75, false), (31, true), (71, true)],
      [(20, false), (73, false), (32, true), (72, true)],
      [(21, false), (74, false), (33, true), (72, true)],
      [(22, false), (75, false), (34, true), (73, true)],
      [(23, false), (75, false), (35, true), (74, true)]],
    ![[(24, false), (77, false), (36, true), (76, true)],
      [(25, false), (78, false), (37, true), (76, true)],
      [(26, false), (80, false), (38, true), (76, true)],
      [(27, false), (79, false), (39, true), (77, true)],
      [(28, false), (81, false), (40, true), (77, true)],
      [(29, false), (79, false), (41, true), (78, true)],
      [(30, false), (82, false), (42, true), (78, true)],
      [(31, false), (83, false), (43, true), (79, true)],
      [(32, false), (81, false), (44, true), (80, true)],
      [(33, false), (82, false), (45, true), (80, true)],
      [(34, false), (83, false), (46, true), (81, true)],
      [(35, false), (83, false), (47, true), (82, true)]],
    ![[(36, false), (85, false), (48, true), (84, true)],
      [(37, false), (86, false), (49, true), (84, true)],
      [(38, false), (88, false), (50, true), (84, true)],
      [(39, false), (87, false), (51, true), (85, true)],
      [(40, false), (89, false), (52, true), (85, true)],
      [(41, false), (87, false), (53, true), (86, true)],
      [(42, false), (90, false), (54, true), (86, true)],
      [(43, false), (91, false), (55, true), (87, true)],
      [(44, false), (89, false), (56, true), (88, true)],
      [(45, false), (90, false), (57, true), (88, true)],
      [(46, false), (91, false), (58, true), (89, true)],
      [(47, false), (91, false), (59, true), (90, true)]]]

def faceWord : Face → List Letter
  | .inl (i,j) => transverseWords i j
  | .inr (i,j) => longitudinalWords i j

def facesX : List Face :=
  [.inr (1, 0), .inr (0, 0), .inl (0, 2), .inl (0, 1), .inr (0, 11),
   .inr (1, 11), .inl (2, 3), .inr (2, 5), .inr (3, 5), .inl (4, 0),
   .inl (4, 2), .inr (3, 8), .inr (2, 8), .inl (2, 2), .inl (2, 5)]

def facesY : List Face :=
  [.inr (1, 0), .inr (0, 0), .inl (0, 2), .inl (0, 1), .inr (0, 11),
   .inr (1, 11), .inl (2, 1), .inr (2, 8), .inr (3, 8), .inl (4, 2),
   .inl (4, 0), .inr (3, 5), .inr (2, 5), .inl (2, 0), .inl (2, 4)]

private def faceBit (e : Edge) : Face → Bool
  | .inl (i,j) => if e.1 = i then (sideMask j).testBit e.2.val else false
  | .inr (i,j) => if e.2 = j then decide (incident e.1 i) else false

set_option maxHeartbeats 4000000 in
-- The kernel checks the full box incidence data here.
private theorem allFaceBits : ∀ (e : Edge) (p : Face),
    parity (edgeId e) (faceWord p) = faceBit e p := by decide +kernel

theorem faceParity (e : Edge) (p : Face) :
    (if parity (edgeId e) (faceWord p) then (-1 : ℝ) else 1) = signs e p := by
  rw [allFaceBits]
  rcases p with ⟨i,j⟩ | ⟨i,j⟩
  · by_cases h : e.1 = i <;> simp [signs, bitSign, faceBit, h]
  · by_cases h : e.2 = j <;> simp [signs, faceBit, h]

theorem loopParityX (e : Edge) :
    (if parity (edgeId e) loopWordX then (-1 : ℝ) else 1) = targetX e := by
  have h : ∀ i : Edge, parity (edgeId i) loopWordX =
      (inSlice loopX i.1).testBit i.2.val := by decide +kernel
  rw [h]
  rfl

theorem loopParityY (e : Edge) :
    (if parity (edgeId e) loopWordY then (-1 : ℝ) else 1) = targetY e := by
  have h : ∀ i : Edge, parity (edgeId i) loopWordY =
      (inSlice loopY i.1).testBit i.2.val := by decide +kernel
  rw [h]
  rfl

theorem facesX_set : facesX.toFinset = stripFacesX := by decide +kernel
theorem facesY_set : facesY.toFinset = stripFacesY := by decide +kernel
theorem facesX_nodup : facesX.Nodup := by decide +kernel
theorem facesY_nodup : facesY.Nodup := by decide +kernel
theorem facesX_length : facesX.length = 15 := by decide +kernel
theorem facesY_length : facesY.length = 15 := by decide +kernel
theorem loopWordX_length : loopWordX.length = 14 := by decide +kernel
theorem loopWordY_length : loopWordY.length = 14 := by decide +kernel
theorem faceWord_length : ∀ p : Face, (faceWord p).length = 4 := by decide +kernel

theorem loopWordX_nodup : (loopWordX.map Prod.fst).Nodup := by decide +kernel
theorem loopWordY_nodup : (loopWordY.map Prod.fst).Nodup := by decide +kernel
theorem faceWord_nodup : ∀ p : Face, ((faceWord p).map Prod.fst).Nodup := by decide +kernel

theorem loopLinksDisjoint :
    List.Disjoint (loopWordX.map Prod.fst) (loopWordY.map Prod.fst) := by
  apply List.Nodup.disjoint
  decide +kernel

theorem edgeId_injective : Function.Injective edgeId := by
  have h : ∀ e e' : Edge, edgeId e = edgeId e' → e = e' := by decide +kernel
  exact fun _ _ => h _ _

theorem edgeId_lt (e : Edge) : edgeId e < 60 := by
  have h : ∀ e : Edge, edgeId e < 60 := by decide +kernel
  exact h e

/-- The endpoints of each of the 92 numbered edges, in increasing order. -/
def linkEnds (k : Nat) : Nat × Nat :=
  if k < 60 then
    let x := k / 12
    let localEdges : Fin 12 → Nat × Nat :=
      ![(0,1),(0,2),(0,4),(1,3),(1,5),(2,3),(2,6),(3,7),(4,5),(4,6),(5,7),(6,7)]
    let ends := localEdges ⟨k % 12, Nat.mod_lt _ (by decide)⟩
    (8*x + ends.1, 8*x + ends.2)
  else (k-60, k-60+8)

/-- Increment one coordinate without carry. -/
def forwardNeighbor (u v : Nat) : Prop :=
  u < v ∧ v < 40 ∧
    ((u % 2 = 0 ∧ v = u + 1) ∨ (u / 2 % 2 = 0 ∧ v = u + 2) ∨
     (u / 4 % 2 = 0 ∧ v = u + 4) ∨ v = u + 8)

instance (u v : Nat) : Decidable (forwardNeighbor u v) := by
  unfold forwardNeighbor
  infer_instance

theorem linksIncreasing : ∀ i : Fin 92, forwardNeighbor (linkEnds i.val).1 (linkEnds i.val).2 :=
  by decide +kernel

theorem linksDistinct : ((List.range 92).map linkEnds).Nodup := by decide +kernel

def linkStart (a : Letter) : Nat := if a.2 then (linkEnds a.1).2 else (linkEnds a.1).1
def linkEnd (a : Letter) : Nat := if a.2 then (linkEnds a.1).1 else (linkEnds a.1).2

def simpleClosedWord (w : List Letter) : Prop :=
  (w.all (fun a => a.1 < 92)) = true ∧
  (w.map linkStart).Nodup ∧ w.map linkEnd = (w.map linkStart).rotate 1

instance (w : List Letter) : Decidable (simpleClosedWord w) := by
  unfold simpleClosedWord
  infer_instance

theorem loopX_simple : simpleClosedWord loopWordX := by decide +kernel
theorem loopY_simple : simpleClosedWord loopWordY := by decide +kernel

theorem loopVerticesDisjoint :
    List.Disjoint (loopWordX.map linkStart) (loopWordY.map linkStart) := by
  apply List.Nodup.disjoint
  decide +kernel

theorem loopLayers :
    (loopWordX.all (fun a => linkStart a % 2 == 0)) = true ∧
    (loopWordY.all (fun a => linkStart a % 2 == 1)) = true := by decide +kernel

theorem facesSimple : ∀ p : Face, simpleClosedWord (faceWord p) := by decide +kernel

private def positiveSquare : List Nat → Bool
  | [a,b,c,d] => a < b && b < d && d < c && b+d == a+c
  | _ => false

/-- Each oriented face starts at the lowest corner, takes the smaller
positive increment, then the larger one, then their two reversals. -/
theorem faceCorners (p : Face) :
    ∃ a b c d : Nat, (faceWord p).map linkStart = [a,b,c,d] ∧
      a < b ∧ b < d ∧ d < c ∧ b+d = a+c := by
  have all : ∀ q : Face, positiveSquare ((faceWord q).map linkStart) = true := by decide +kernel
  have h := all p
  generalize (faceWord p).map linkStart = vs at h ⊢
  unfold positiveSquare at h
  split at h
  · rename_i a b c d
    exact ⟨a,b,c,d,rfl, by simpa [and_assoc] using h⟩
  · contradiction

set_option maxHeartbeats 4000000 in
-- The kernel checks the full box incidence data here.
theorem distinctFaceCorners : Function.Injective (fun p : Face => (faceWord p).map linkStart) := by
  have all : ∀ p q : Face,
      (faceWord p).map linkStart = (faceWord q).map linkStart → p = q := by decide +kernel
  exact fun _ _ => all _ _

/-- The first fourteen faces join the successive loop links to their
copies on the opposite time layer. The remaining face is the central square. -/
def followsLoop (fs : List Face) (w : List Letter) : Prop :=
  ∀ i : Fin 14,
    let a := w.getD i.val (0,false)
    let u := linkStart a
    let v := linkEnd a
    let p := fs.getD i.val (.inl (0,0))
    ((faceWord p).map linkStart).toFinset =
      ([u,v,v ^^^ 1,u ^^^ 1] : List Nat).toFinset

theorem facesX_inOrder : followsLoop facesX loopWordX := by
  unfold followsLoop
  decide +kernel

theorem facesY_inOrder : followsLoop facesY loopWordY := by
  unfold followsLoop
  decide +kernel

theorem facesX_middle : (faceWord (facesX.getD 14 (.inl (0,0)))).map linkStart =
    [17,19,23,21] := by decide +kernel

theorem facesY_middle : (faceWord (facesY.getD 14 (.inl (0,0)))).map linkStart =
    [16,18,22,20] := by decide +kernel

/-- Both loops together with all the words of one filling. -/
def combinedLinks (fs : List Face) : List Nat :=
  (loopWordX ++ loopWordY ++ fs.flatMap faceWord).map Prod.fst

theorem pairedLinksX :
    (combinedLinks facesX).toFinset.card = 44 ∧
    (combinedLinks facesX).all (fun k => (combinedLinks facesX).count k == 2) = true := by
  decide +kernel

theorem pairedLinksY :
    (combinedLinks facesY).toFinset.card = 44 ∧
    (combinedLinks facesY).all (fun k => (combinedLinks facesY).count k == 2) = true := by
  decide +kernel

/-- Enumerate the rectangular lattice directly from its four strides. -/
def boxLinks : Finset (Nat × Nat) :=
  ((List.range 40).flatMap fun u =>
    ([1,2,4,8].filter (fun d => decide (forwardNeighbor u (u+d)))).map fun d =>
      (u,u+d)).toFinset

set_option maxHeartbeats 4000000 in
-- The kernel checks the full box incidence data here.
theorem allLinks : ((List.range 92).map linkEnds).toFinset = boxLinks := by decide +kernel

def boxSquares : Finset (List Nat) :=
  ((List.range 40).flatMap fun u =>
    let ds := [1,2,4,8].filter (fun d => decide (forwardNeighbor u (u+d)))
    ds.flatMap fun d =>
      (ds.filter (fun e => d < e)).map fun e =>
        [u, u+d, u+d+e, u+e]).toFinset

set_option maxHeartbeats 4000000 in
-- The kernel checks the full box incidence data here.
theorem allSquares :
    Finset.univ.image (fun p : Face => (faceWord p).map linkStart) = boxSquares := by
  decide +kernel

end WilsonLoopFillings4D
