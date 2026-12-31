/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FloorsOfTheWordAndLoopChannelsFromTheScalarChannelByZeroOrOneFiniteRenormalization4D

/-!
# The tower with a scalar row at every loop monomial, and free rows of the auxiliary loops

Namespace `Aperanton.ScalarLoopRows4D`.

A lattice renormalization package (a tower) gives every channel a row: the operator of the channel
with the coefficient one, and a list of operators with coefficients. The towers of the earlier end
theorems fix the rows of the loop monomials called heads, the figure eight of two plaquettes and the
electric-magnetic lollipop, as the components of the product of two curvatures, because the
reflection of the curvature channels reads them. Here the row of EVERY loop monomial is a scalar of
the hypercubic group, the auxiliary loops have free rows, which can carry the components of tensors
of every rank, and the rows the reflection reads stand in a second tower with the same raw fields.

## What it proves

1. `RowData`, `scalarRowsTower`: THE TOWER OF SCALAR LOOP ROWS from free data: subtraction lists of
   the words and of the loop monomials, a positive factor for every loop monomial, and whole rows of
   the auxiliary loops. `closedLoopPolyCombo_scalar`: the row of a loop monomial `p` is the sum of
   the 384 images of `p` under the signed permutations of the axes and of the images of the entries
   of its list; it is invariant under the reflection of the axis 0
   (`closedLoopPolyCombo_scalar_cellRefl0`).
2. `wiredRowsTower`, `wireChannel`, `idcRawField_wired`: THE WIRED TOWER. Every raw field of the
   tower of 1 is, at every rung, the raw field of one channel of the wired tower: at a loop monomial
   the channel of the monomial with the empty trace at its end (`shiftLoop`), elsewhere the same
   channel. At the heads the wired tower has the rows the reflection package asks, at its other loop
   monomials the row zero. It is a device of the proofs: its raw fields are those of the tower of 1,
   the rows of the heads, and zero.
3. `polyBounded_scalarRows`, `polyBounded_wiredRows`: both towers have polynomial bounds when the
   data have (`RowData.PolyBounded`).
4. `AuxReflectionLaw`, `package_wiredRows`: the wired tower has the reflection package of the end
   theorems, at every division of the channels above the tags into components of tensors in which
   words and loop monomials have the sign `1` and the auxiliary rows have the reflection law.
5. `tensorLoopMix`, `closedLoopPolyCombo_tensor_cellRefl0`: ROWS THAT ARE COMPONENTS OF TENSORS.
   From seeds `(c, u, ν)`, a coefficient, a loop monomial and a component, the row of the component
   `μ` is the sum of `c` times the entry `(μ, ν)` of the signed permutation `g` times the image of
   `u` under `g`. At the reflected cell and links it changes the sign once for every index 0 of
   `μ`.
6. `exists_blocks_of_every_rank`, `blockEquiv`, `tensorRowData`: the auxiliary loops can be divided
   into blocks of tensors with infinitely many blocks of every rank; every word and every loop
   monomial is a scalar of this division (`blockSign_word`, `blockSign_loop`), its auxiliary rows
   have the reflection law (`auxReflectionLaw_tensorRowData`) and polynomial bounds
   (`polyBounded_tensorRowData`).

## The rows

The rows of the words and of the loop monomials keep their operator with the coefficient one. The
row of an auxiliary loop in 5 takes its label away and puts the component of the tensor in its
place. The auxiliary loops are free labels: the target statement names the words and the loop
monomials, and for a group with a faithful carrier the channels that its faithful form asks for are
those of the loop monomials (`clayComplete_to_faithful`).

## The constants at the values the hypotheses force

The sum of the absolute coefficients of a scalar row, each weighted by `M ^ n`, `n` the number of
factors, is at most `M ^ n (386 + 384 Σ |c|)`, `Σ |c|` the sum over its list; that of a tensor row
is at most `2 M ^ n + 384 Σ |c| M ^ |u|` over its seeds. No constant depends on the spacing.

## The controls

At rank one and the index 0 the reflection of the axis 0 changes the sign of the component; the law
of 5 without the sign is false: that is the forged claim. At rank zero a tensor row with one seed
`u` is the scalar row of `u`.

## The field it works towards

The third premise of the end theorems of SU(2), the hypotheses on the tower
(`ReducedTowerBoundsAtSchedule`): on this tower the states of every loop monomial can be proved,
the heads among them, and the auxiliary channels can hold the tensors of the short-distance
expansion.
-/

set_option autoImplicit false

namespace Aperanton.ScalarLoopRows4D

noncomputable section

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TunedTowerWithLoopSubtractions4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)
open Aperanton.AlignedRows4D

/-! ## Section 1. The empty trace at the end of a loop monomial -/

section EmptyTrace

/-- The empty walk at the origin, as an item of a loop monomial: the factor is the trace of the
unit. -/
def emptyTrace : (Fin 4 → ℤ) × List (Fin 4 × Bool) × Bool := (0, [], false)

/-- The loop monomial with the empty trace at its end. -/
def shiftLoop (p : ClosedLoopPoly4D) : ClosedLoopPoly4D := p ++ [emptyTrace]

theorem dropLast_shiftLoop (p : ClosedLoopPoly4D) : (shiftLoop p).dropLast = p :=
  List.dropLast_concat

theorem shiftLoop_dropLast_shiftLoop (p : ClosedLoopPoly4D) :
    shiftLoop p = shiftLoop (shiftLoop p).dropLast := by rw [dropLast_shiftLoop]

/-- The empty trace does not change the radius of a loop monomial. -/
theorem loopPolyRadius_shiftLoop (p : ClosedLoopPoly4D) :
    loopPolyRadius (shiftLoop p) = loopPolyRadius p := by
  unfold loopPolyRadius shiftLoop
  rw [List.map_append, List.foldr_append]
  rfl

theorem length_shiftLoop (p : ClosedLoopPoly4D) : (shiftLoop p).length = p.length + 1 :=
  List.length_append

/-- A loop monomial with the empty trace at its end is no head. -/
theorem not_isLoopHead_shiftLoop (p : ClosedLoopPoly4D) : ¬ IsLoopHead (shiftLoop p) := by
  have key : ∀ steps : List (Fin 4 × Bool), steps ≠ [] →
      shiftLoop p ≠ [((0 : Fin 4 → ℤ), steps, false)] := by
    intro steps hs h
    have h1 := congrArg (fun l : ClosedLoopPoly4D ↦ l.getLast?) h
    have h2 : (shiftLoop p).getLast? = some emptyTrace := List.getLast?_concat
    have h3 : some emptyTrace = some ((0 : Fin 4 → ℤ), steps, false) := h2.symm.trans h1
    have h4 : emptyTrace = ((0 : Fin 4 → ℤ), steps, false) := Option.some.inj h3
    exact hs (congrArg (fun t : (Fin 4 → ℤ) × List (Fin 4 × Bool) × Bool ↦ t.2.1) h4).symm
  rintro (⟨a, b, c, d', h, -⟩ | ⟨j, k, l, h, -⟩)
  · exact key _ (List.cons_ne_nil _ _) h
  · exact key _ (List.cons_ne_nil _ _) h

/-- **THE COMBINATION AT THE MONOMIAL WITH THE EMPTY TRACE.** The list that takes the monomial with
the empty trace away and puts the monomial and a list `A` in its place has the combination of the
monomial with the list `A`. -/
theorem closedLoopPolyCombo_shiftLoop {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D) (A : List (ℝ × ClosedLoopPoly4D)) :
    closedLoopPolyCombo (N := N) R (shiftLoop p) ((-1, shiftLoop p) :: (1, p) :: A) =
      closedLoopPolyCombo R p A := by
  funext x U
  unfold closedLoopPolyCombo
  simp only [List.map_cons, List.sum_cons]
  ring

/-- The combination of a monomial with the list that takes it away is zero. -/
theorem closedLoopPolyCombo_cancel {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D) (x : Site4D N) (U : Link4D N → G) :
    closedLoopPolyCombo R p [(-1, p)] x U = 0 := by
  unfold closedLoopPolyCombo
  simp

end EmptyTrace

/-! ## Section 2. The rows, the tower of scalar loop rows, and the wired tower -/

section Towers

/-- **THE FREE DATA OF THE ROWS** of the words and loops: the subtraction lists of the words and of
the loop monomials, a positive factor on the multiplier of every loop monomial, and for the
auxiliary loops the whole mixing lists, their reach and their multipliers. -/
structure RowData where
  polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D)
  loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D)
  loopFactor : ClosedLoopPoly4D → ℕ → ℝ
  loopFactor_pos : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < loopFactor p m
  auxMix : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D)
  auxReach : ClosedLoopPoly4D → ℕ
  auxMix_reach : ∀ (p : ClosedLoopPoly4D) (m : ℕ) (q : ℝ × ClosedLoopPoly4D),
    q ∈ auxMix p m → loopPolyRadius q.2 ≤ auxReach p
  auxFactor : ClosedLoopPoly4D → ℕ → ℝ
  auxFactor_pos : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < auxFactor p m

/-- The mixing list of a scalar loop row: the 384 images of the monomial under the signed
permutations, and the images of the valid entries of its subtraction list. -/
def scalarLoopMix (S : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D)) (p : ClosedLoopPoly4D)
    (m : ℕ) : List (ℝ × ClosedLoopPoly4D) :=
  genericLoopMix p ++ expandSignedPermLoopList (tunedLoopSubValid p (S p m))

/-- The entries of a scalar loop row reach at most four steps beyond the monomial. -/
theorem scalarLoopMix_reach (S : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (p : ClosedLoopPoly4D) (m : ℕ) (q : ℝ × ClosedLoopPoly4D) (hq : q ∈ scalarLoopMix S p m) :
    loopPolyRadius q.2 ≤ loopPolyRadius p + 4 := by
  rcases List.mem_append.mp hq with h0 | h1
  · unfold genericLoopMix at h0
    rcases List.mem_cons.mp h0 with rfl | h0
    · exact Nat.le_add_right _ 4
    · obtain ⟨g, -, rfl⟩ := List.mem_map.mp h0
      exact (actCellClosedLoopPoly_rad_ls g p).2
  · obtain ⟨r, hr, g, rfl⟩ := mem_expandSignedPermLoopList h1
    have hval : r.2.length ≤ p.length ∧ loopPolyRadius r.2 ≤ loopPolyRadius p :=
      of_decide_eq_true (List.mem_filter.mp hr).2
    exact (actCellClosedLoopPoly_rad_ls g r.2).2.trans (Nat.add_le_add_right hval.2 4)

/-- The reach of the rows: that of the tuned tower at the tags, the words and the loop monomials,
and the reach of the data at the auxiliary loops. -/
def rowReach (R : RowData) : FullChannelIdx4D → ℕ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl w) => plaqWordRadius w + 4
  | Sum.inr (Sum.inr (Sum.inl p)) => max 12 (loopPolyRadius p + 4)
  | Sum.inr (Sum.inr (Sum.inr p)) => R.auxReach p

/-- **THE TOWER OF SCALAR LOOP ROWS.** The tuned tower with, at EVERY loop monomial `p`, the row
that sums the 384 images of `p` under the signed permutations and the images of the valid entries of
the list `R.loopSub p m`, the factor `R.loopFactor p m` on its multiplier; and the rows of the
auxiliary loops of the data. No loop monomial has a row of another kind: every loop row is
invariant under the signed permutations of the axes. -/
def scalarRowsTower (a_lat β_G z_diag z_off z_tr : ℕ → ℝ) (R : RowData)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m) (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m) : CurvatureRenormTower4D :=
  let T0 := tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr R.polySub
    ha_pos hβ_pos hzd_pos hzo_pos
  { T0 with
    r_mix := rowReach R
    hPolyMix_rad := T0.hPolyMix_rad
    Z_loopPoly := fun p m ↦ R.loopFactor p m * T0.Z_loopPoly p m
    hZ_loopPoly_pos := fun p m ↦ mul_pos (R.loopFactor_pos p m) (T0.hZ_loopPoly_pos p m)
    loopPolyMix := scalarLoopMix R.loopSub
    hLoopPolyMix_rad := fun p m q hq ↦
      (scalarLoopMix_reach R.loopSub p m q hq).trans (le_max_right 12 _)
    Z_auxLoop := R.auxFactor
    hZ_auxLoop_pos := R.auxFactor_pos
    auxLoopMix := R.auxMix
    hAuxLoopMix_rad := R.auxMix_reach }

open scoped Classical in
/-- The loop rows of the wired tower: at a monomial with the empty trace at its end the row of the
monomial before it; at a head the row of the tuned tower; at every other monomial the row zero. -/
def wiredLoopMix (S : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (T0 : CurvatureRenormTower4D) (p : ClosedLoopPoly4D) (m : ℕ) : List (ℝ × ClosedLoopPoly4D) :=
  if p = shiftLoop p.dropLast then (-1, p) :: (1, p.dropLast) :: scalarLoopMix S p.dropLast m
  else if IsLoopHead p then T0.loopPolyMix p m else [(-1, p)]

theorem wiredLoopMix_shiftLoop (S : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (T0 : CurvatureRenormTower4D) (p : ClosedLoopPoly4D) (m : ℕ) :
    wiredLoopMix S T0 (shiftLoop p) m =
      (-1, shiftLoop p) :: (1, p) :: scalarLoopMix S p m := by
  unfold wiredLoopMix
  rw [ite_eq_left (shiftLoop_dropLast_shiftLoop p), dropLast_shiftLoop]

end Towers

/-! ## Section 3. The wired tower, and its raw fields -/

section Wired

theorem dropLast_radius {p : ClosedLoopPoly4D} (h : p = shiftLoop p.dropLast) :
    loopPolyRadius p.dropLast = loopPolyRadius p :=
  (loopPolyRadius_shiftLoop p.dropLast).symm.trans (congrArg loopPolyRadius h.symm)

/-- The entries of a wired row reach no farther than those of the rows of the tuned tower. -/
theorem wiredLoopMix_reach (S : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    {T0 : CurvatureRenormTower4D}
    (hT0 : ∀ (p : ClosedLoopPoly4D) (m : ℕ) (q : ℝ × ClosedLoopPoly4D),
      q ∈ T0.loopPolyMix p m → loopPolyRadius q.2 ≤ max 12 (loopPolyRadius p + 4))
    (p : ClosedLoopPoly4D) (m : ℕ) (q : ℝ × ClosedLoopPoly4D) (hq : q ∈ wiredLoopMix S T0 p m) :
    loopPolyRadius q.2 ≤ max 12 (loopPolyRadius p + 4) := by
  have h0 : loopPolyRadius p ≤ max 12 (loopPolyRadius p + 4) :=
    (Nat.le_add_right _ 4).trans (le_max_right 12 _)
  unfold wiredLoopMix at hq
  split_ifs at hq with h1 h2
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact h0
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (dropLast_radius h1).le.trans h0
    · exact (scalarLoopMix_reach S _ m q hq).trans
        ((Nat.add_le_add_right (dropLast_radius h1).le 4).trans (le_max_right 12 _))
  · exact hT0 p m q hq
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact h0
    · cases hq

open scoped Classical in
/-- **THE WIRED TOWER**, a device of the proofs below. It has the tags, the words and the auxiliary
loops of the tower of scalar loop rows. At a loop monomial with the empty trace at its end it has
the row and the multiplier of the monomial before it; at the heads it has the rows of the tuned
tower, the components of the product of two curvatures that the reflection of the curvature
channels reads; at every other loop monomial its row is zero. -/
def wiredRowsTower (a_lat β_G z_diag z_off z_tr : ℕ → ℝ) (R : RowData)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m) (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m) : CurvatureRenormTower4D :=
  let T0 := tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr R.polySub
    ha_pos hβ_pos hzd_pos hzo_pos
  let T := scalarRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos hzd_pos hzo_pos
  { T with
    Z_loopPoly := fun p m ↦
      if p = shiftLoop p.dropLast then T.Z_loopPoly p.dropLast m else T0.Z_loopPoly p m
    hZ_loopPoly_pos := fun p m ↦ by
      split_ifs
      · exact T.hZ_loopPoly_pos _ m
      · exact T0.hZ_loopPoly_pos p m
    loopPolyMix := wiredLoopMix R.loopSub T0
    hLoopPolyMix_rad := wiredLoopMix_reach R.loopSub T0.hLoopPolyMix_rad }

/-- The channel of the wired tower that carries a channel of the tower of scalar loop rows: the
channel of the monomial with the empty trace at the loops, the same channel elsewhere. -/
def wireChannel : FullChannelIdx4D → FullChannelIdx4D
  | Sum.inl t => Sum.inl t
  | Sum.inr (Sum.inl w) => Sum.inr (Sum.inl w)
  | Sum.inr (Sum.inr (Sum.inl p)) => Sum.inr (Sum.inr (Sum.inl (shiftLoop p)))
  | Sum.inr (Sum.inr (Sum.inr p)) => Sum.inr (Sum.inr (Sum.inr p))

open scoped Classical in
/-- The exponents of the wired tower: at a monomial with the empty trace the exponent of the
monomial before it, at the other loop monomials the exponents of the tuned tower. -/
def wiredExponent (p_uv : FullChannelIdx4D → ℕ) : FullChannelIdx4D → ℕ
  | Sum.inl t => p_uv (Sum.inl t)
  | Sum.inr (Sum.inl w) => p_uv (Sum.inr (Sum.inl w))
  | Sum.inr (Sum.inr (Sum.inl p)) =>
      if p = shiftLoop p.dropLast then p_uv (embedLoopPoly4D p.dropLast)
      else canonicalReflWiredPUV (embedLoopPoly4D p)
  | Sum.inr (Sum.inr (Sum.inr p)) => p_uv (Sum.inr (Sum.inr (Sum.inr p)))

theorem wiredExponent_shiftLoop (p_uv : FullChannelIdx4D → ℕ) (p : ClosedLoopPoly4D) :
    wiredExponent p_uv (embedLoopPoly4D (shiftLoop p)) = p_uv (embedLoopPoly4D p) := by
  change (if shiftLoop p = shiftLoop (shiftLoop p).dropLast then
    p_uv (embedLoopPoly4D (shiftLoop p).dropLast) else _) = _
  rw [ite_eq_left (shiftLoop_dropLast_shiftLoop p), dropLast_shiftLoop]

/-- A head has no empty trace at its end. -/
theorem ne_shiftLoop_of_isLoopHead {p : ClosedLoopPoly4D} (hp : IsLoopHead p) :
    p ≠ shiftLoop p.dropLast := fun h ↦
  not_isLoopHead_shiftLoop p.dropLast (h ▸ hp)

theorem wiredExponent_head (p_uv : FullChannelIdx4D → ℕ) {p : ClosedLoopPoly4D}
    (hp : IsLoopHead p) :
    wiredExponent p_uv (embedLoopPoly4D p) = canonicalReflWiredPUV (embedLoopPoly4D p) :=
  ite_eq_right (ne_shiftLoop_of_isLoopHead hp)

theorem wiredLoopMix_head (S : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (T0 : CurvatureRenormTower4D) {p : ClosedLoopPoly4D} (hp : IsLoopHead p) (m : ℕ) :
    wiredLoopMix S T0 p m = T0.loopPolyMix p m := by
  unfold wiredLoopMix
  rw [ite_eq_right (ne_shiftLoop_of_isLoopHead hp), ite_eq_left hp]

section Raw

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
  (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)

/-- **THE RAW FIELD OF A LOOP CHANNEL** in the letters of its row: beyond the switch level the power
of the spacing times the multiplier times the combination of the row less its mean. -/
theorem idcRawField_loopChannel (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (p : ClosedLoopPoly4D) (m : ℕ) :
    idcRawField L F_faith ℓ_conf M₁ β_cross δβ K (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b)
        p_uv (embedLoopPoly4D p) m =
      fun x U ↦
        if max 1 (max (loopPolyRadius p) (b.r_mix (embedLoopPoly4D p))) ≤ m then
          twoLoopSpacing ℓ_conf M₁ m ^ p_uv (embedLoopPoly4D p) *
            (b.Z_loopPoly p m *
              (closedLoopPolyCombo L.carrier.rep p (b.loopPolyMix p m) x U -
                fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))
                  (closedLoopPolyCombo L.carrier.rep p (b.loopPolyMix p m))))
        else 0 := rfl

/-- Two loop channels of two towers with the same reach, exponent, multiplier and combination have
the same raw field. -/
theorem idcRawField_loop_congr {b b' : CurvatureRenormTower4D} {p_uv p_uv' : FullChannelIdx4D → ℕ}
    {p p' : ClosedLoopPoly4D} {m : ℕ} (hrad : loopPolyRadius p' = loopPolyRadius p)
    (hr : b'.r_mix (embedLoopPoly4D p') = b.r_mix (embedLoopPoly4D p))
    (hexp : p_uv' (embedLoopPoly4D p') = p_uv (embedLoopPoly4D p))
    (hZ : b'.Z_loopPoly p' m = b.Z_loopPoly p m)
    (hc : closedLoopPolyCombo (N := cube4 (twoLoopTorusSide M₁ K m)) L.carrier.rep p'
        (b'.loopPolyMix p' m) =
      closedLoopPolyCombo L.carrier.rep p (b.loopPolyMix p m)) :
    idcRawField L F_faith ℓ_conf M₁ β_cross δβ K (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b')
        p_uv' (embedLoopPoly4D p') m =
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b)
        p_uv (embedLoopPoly4D p) m := by
  rw [idcRawField_loopChannel, idcRawField_loopChannel, hrad, hr, hexp, hZ, hc]

/-- **THE WIRED TOWER CARRIES THE RAW FIELDS OF THE TOWER OF SCALAR LOOP ROWS.** With the same four
kinds of curvature rows on both: the raw field of every channel `α` of the tower of scalar loop rows
is, at every rung, the raw field of the channel `wireChannel α` of the wired tower. -/
theorem idcRawField_wired {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (β_G z_diag z_off z_tr : ℕ → ℝ)
    (R : RowData) (ha_pos : ∀ m : ℕ, 0 < twoLoopSpacing ℓ_conf M₁ m) (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m) (p_uv : FullChannelIdx4D → ℕ)
    (α : FullChannelIdx4D) (m : ℕ) :
    idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K
          (fourKindRowsOn (wiredRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
            ha_pos hβ_pos hzd_pos hzo_pos) hℓ M₁ ζs ζp ζT ζW hW))
        (wiredExponent p_uv) (wireChannel α) m =
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K
          (fourKindRowsOn (scalarRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
            ha_pos hβ_pos hzd_pos hzo_pos) hℓ M₁ ζs ζp ζT ζW hW))
        p_uv α m := by
  rcases α with t | w | p | p
  · cases t <;> rfl
  · rfl
  · refine idcRawField_loop_congr L F_faith ℓ_conf M₁ β_cross δβ K (loopPolyRadius_shiftLoop p)
      (congrArg (fun r : ℕ ↦ max 12 (r + 4)) (loopPolyRadius_shiftLoop p))
      (wiredExponent_shiftLoop p_uv p) ?_ ?_
    · change (if shiftLoop p = shiftLoop (shiftLoop p).dropLast then
        R.loopFactor (shiftLoop p).dropLast m * _ else _) = R.loopFactor p m * _
      rw [ite_eq_left (shiftLoop_dropLast_shiftLoop p), dropLast_shiftLoop]
    · change closedLoopPolyCombo L.carrier.rep (shiftLoop p)
        (wiredLoopMix R.loopSub _ (shiftLoop p) m) = _
      rw [wiredLoopMix_shiftLoop, closedLoopPolyCombo_shiftLoop]
      rfl
  · rfl

end Raw

end Wired

/-! ## Section 4. The polynomial bounds of the two towers -/

section Bounds

/-- The sum of the absolute coefficients of the generic mixing list, each weighted by the power of
`M_s` at the number of factors of its monomial. -/
theorem sum_abs_genericLoopMix (M_s : ℝ) (p : ClosedLoopPoly4D) :
    ((genericLoopMix p).map fun q ↦ |q.1| * M_s ^ q.2.length).sum = 385 * M_s ^ p.length := by
  have h : ((Finset.univ : Finset SignedPerm4).toList.map
      ((fun q : ℝ × ClosedLoopPoly4D ↦ |q.1| * M_s ^ q.2.length) ∘
        fun g ↦ ((1 : ℝ), actCellClosedLoopPoly g p))) =
      (Finset.univ : Finset SignedPerm4).toList.map fun _ ↦ M_s ^ p.length :=
    List.map_congr_left fun g _ ↦ by
      simp only [Function.comp_apply, abs_one, one_mul]
      rw [(actCellClosedLoopPoly_rad_ls g p).1]
  unfold genericLoopMix
  rw [List.map_cons, List.sum_cons, List.map_map, h, sum_map_const_eq_length_mul,
    Finset.length_toList, Finset.card_univ, card_signedPerm4_eq]
  simp only [abs_neg, abs_one, one_mul]
  push_cast
  ring

/-- **THE WEIGHTED SUM OF A SCALAR LOOP ROW**: at most `M_s ^ n (386 + 384 Σ |c|)`, `n` the number
of factors of the monomial and `Σ |c|` the sum of the absolute coefficients of its subtraction
list. -/
theorem weight_scalarLoopMix_le {M_s : ℝ} (hM : 1 ≤ M_s)
    (S : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D)) (p : ClosedLoopPoly4D) (m : ℕ) :
    M_s ^ p.length + ((scalarLoopMix S p m).map fun q ↦ |q.1| * M_s ^ q.2.length).sum ≤
      M_s ^ p.length * (386 + 384 * ((S p m).map fun r ↦ |r.1|).sum) := by
  have h1 := sum_abs_expandSignedPermLoop_le hM (tunedLoopSubValid p (S p m))
    fun r hr ↦ (of_decide_eq_true (List.mem_filter.mp hr).2).1
  have h2 := sum_filter_map_le
    (fun r : ℝ × ClosedLoopPoly4D ↦
      decide (r.2.length ≤ p.length ∧ loopPolyRadius r.2 ≤ loopPolyRadius p))
    (fun r ↦ |r.1|) (fun r ↦ abs_nonneg r.1) (S p m)
  have h3 : 0 ≤ 384 * M_s ^ p.length :=
    mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hM) _)
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  unfold scalarLoopMix
  rw [List.map_append, List.sum_append, sum_abs_genericLoopMix]
  have h5 := h1.trans h4
  linarith

/-- **THE POLYNOMIAL BOUNDS OF THE DATA**, in powers of the inverse spacing. -/
structure RowData.PolyBounded (R : RowData) (a_lat : ℕ → ℝ) (d_aux : ℕ) : Prop where
  polySub_le : ∀ w : DisplacedPlaqMonomial4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
    ((R.polySub w m).map fun r ↦ |r.1|).sum ≤ C * (a_lat m)⁻¹ ^ q
  loopSub_le : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
    ((R.loopSub p m).map fun r ↦ |r.1|).sum ≤ C * (a_lat m)⁻¹ ^ q
  loopFactor_le : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
    R.loopFactor p m ≤ C * (a_lat m)⁻¹ ^ q
  aux_le : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
    |R.auxFactor p m| * ((max 1 (d_aux : ℝ)) ^ p.length +
      ((R.auxMix p m).map fun r ↦ |r.1| * (max 1 (d_aux : ℝ)) ^ r.2.length).sum) ≤
      C * (a_lat m)⁻¹ ^ q

variable {a_lat β_G z_diag z_off z_tr : ℕ → ℝ} {R : RowData}
  {ha_pos : ∀ m : ℕ, 0 < a_lat m} {hβ_pos : ∀ m : ℕ, 0 < β_G m}
  {hzd_pos : ∀ m : ℕ, 0 < z_diag m} {hzo_pos : ∀ m : ℕ, 0 < z_off m}

/-- **THE POLYNOMIAL BOUND OF THE TOWER OF SCALAR LOOP ROWS**, from the bound of the tuned tower at
the tags and the words and the bounds of the data. The number `A` bounds the spacing. -/
theorem polyBounded_scalarRows {s1 : ℝ} {d_rep d_aux : ℕ}
    (hp0 : HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat
      (tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr R.polySub
        ha_pos hβ_pos hzd_pos hzo_pos))
    (hR : R.PolyBounded a_lat d_aux) {A : ℝ} (hA : 0 ≤ A) (hA1 : ∀ m : ℕ, 1 ≤ A * (a_lat m)⁻¹) :
    HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat
      (scalarRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos hzd_pos hzo_pos) := by
  refine ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2.1, fun p ↦ ?_, hR.aux_le⟩
  obtain ⟨C₁, q₁, hC₁, h₁⟩ := hR.loopFactor_le p
  obtain ⟨C₂, q₂, hC₂, h₂⟩ := hR.loopSub_le p
  have hM : (1 : ℝ) ≤ max 1 (d_rep : ℝ) := le_max_left 1 _
  have hMn : 0 ≤ (max 1 (d_rep : ℝ)) ^ p.length := pow_nonneg (zero_le_one.trans hM) _
  refine ⟨C₁ * ((max 1 (d_rep : ℝ)) ^ p.length * (386 * A ^ q₂ + 384 * C₂)),
    q₁ + canonicalReflWiredPUV (embedLoopPoly4D p) + q₂, by positivity, fun m ↦ ?_⟩
  have hinv : 0 < (a_lat m)⁻¹ := inv_pos.mpr (ha_pos m)
  have hZ : |(scalarRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos hzd_pos
      hzo_pos).Z_loopPoly p m| =
      R.loopFactor p m * (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedLoopPoly4D p) :=
    abs_of_pos (mul_pos (R.loopFactor_pos p m) (pow_pos hinv _))
  have hpow : 1 ≤ A ^ q₂ * (a_lat m)⁻¹ ^ q₂ := by
    rw [← mul_pow]
    exact one_le_pow₀ (hA1 m)
  have h3 := weight_scalarLoopMix_le hM R.loopSub p m
  have h4 : (max 1 (d_rep : ℝ)) ^ p.length *
        (386 + 384 * ((R.loopSub p m).map fun r ↦ |r.1|).sum) ≤
      (max 1 (d_rep : ℝ)) ^ p.length * (386 * A ^ q₂ + 384 * C₂) * (a_lat m)⁻¹ ^ q₂ := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hMn
    have h5 := h₂ m
    nlinarith [h5, hpow]
  rw [hZ]
  calc R.loopFactor p m * (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedLoopPoly4D p) *
        ((max 1 (d_rep : ℝ)) ^ p.length +
          ((scalarLoopMix R.loopSub p m).map
            fun r ↦ |r.1| * (max 1 (d_rep : ℝ)) ^ r.2.length).sum)
      ≤ (C₁ * (a_lat m)⁻¹ ^ q₁) * (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedLoopPoly4D p) *
        ((max 1 (d_rep : ℝ)) ^ p.length * (386 * A ^ q₂ + 384 * C₂) * (a_lat m)⁻¹ ^ q₂) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (h₁ m) (pow_pos hinv _).le) (h3.trans h4)
          (add_nonneg hMn (List.sum_nonneg fun y hy ↦ by
            obtain ⟨r, -, rfl⟩ := List.mem_map.mp hy
            exact mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans hM) _)))
          (mul_nonneg (mul_nonneg hC₁ (pow_pos hinv _).le) (pow_pos hinv _).le)
    _ = _ := by
        rw [pow_add, pow_add]
        ring

/-- **THE POLYNOMIAL BOUND OF THE WIRED TOWER**, from the bounds of the tuned tower and of the tower
of scalar loop rows. -/
theorem polyBounded_wiredRows {s1 : ℝ} {d_rep d_aux : ℕ}
    (hp0 : HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat
      (tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr R.polySub
        ha_pos hβ_pos hzd_pos hzo_pos))
    (hp : HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat
      (scalarRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos hzd_pos hzo_pos)) :
    HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat
      (wiredRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos hzd_pos hzo_pos) := by
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, fun p ↦ ?_, hp.2.2.2.2.2.2⟩
  have hM : (1 : ℝ) ≤ max 1 (d_rep : ℝ) := le_max_left 1 _
  have hM0 : (0 : ℝ) ≤ max 1 (d_rep : ℝ) := zero_le_one.trans hM
  set M_s : ℝ := max 1 (d_rep : ℝ)
  have hsum : ∀ A : List (ℝ × ClosedLoopPoly4D),
      0 ≤ (A.map fun r ↦ |r.1| * M_s ^ r.2.length).sum := fun A ↦
    List.sum_nonneg fun y hy ↦ by
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hy
      exact mul_nonneg (abs_nonneg _) (pow_nonneg hM0 _)
  by_cases h1 : p = shiftLoop p.dropLast
  · obtain ⟨C, q, hC, h⟩ := hp.2.2.2.2.2.1 p.dropLast
    generalize p.dropLast = r at h1 h
    subst h1
    refine ⟨(2 * M_s + 1) * C, q, mul_nonneg (by linarith) hC, fun m ↦ ?_⟩
    have hZ : (wiredRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos hzd_pos
        hzo_pos).Z_loopPoly (shiftLoop r) m =
        (scalarRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos hzd_pos
          hzo_pos).Z_loopPoly r m := by
      change (if shiftLoop r = shiftLoop (shiftLoop r).dropLast then _ else _) = _
      rw [ite_eq_left (shiftLoop_dropLast_shiftLoop r), dropLast_shiftLoop]
    have hmix : (wiredRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos hzd_pos
        hzo_pos).loopPolyMix (shiftLoop r) m =
        (-1, shiftLoop r) :: (1, r) :: scalarLoopMix R.loopSub r m :=
      wiredLoopMix_shiftLoop _ _ r m
    have h2 := h m
    have h3 : (scalarRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos hzd_pos
        hzo_pos).loopPolyMix r m = scalarLoopMix R.loopSub r m := rfl
    rw [h3] at h2
    rw [hZ, hmix, length_shiftLoop]
    simp only [List.map_cons, List.sum_cons, abs_neg, abs_one, one_mul, length_shiftLoop]
    have h4 := hsum (scalarLoopMix R.loopSub r m)
    have h5 : 0 ≤ M_s ^ r.length := pow_nonneg hM0 _
    have h6 : M_s ^ (r.length + 1) + (M_s ^ (r.length + 1) + (M_s ^ r.length +
          ((scalarLoopMix R.loopSub r m).map fun r ↦ |r.1| * M_s ^ r.2.length).sum)) ≤
        (2 * M_s + 1) * (M_s ^ r.length +
          ((scalarLoopMix R.loopSub r m).map fun r ↦ |r.1| * M_s ^ r.2.length).sum) := by
      rw [pow_succ]
      nlinarith [mul_nonneg hM0 h4]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
      _ = (2 * M_s + 1) * (|(scalarRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos hzd_pos
            hzo_pos).Z_loopPoly r m| * (M_s ^ r.length +
          ((scalarLoopMix R.loopSub r m).map fun r ↦ |r.1| * M_s ^ r.2.length).sum)) := by ring
      _ ≤ (2 * M_s + 1) * (C * (a_lat m)⁻¹ ^ q) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = _ := by ring
  · obtain ⟨C, q, hC, h⟩ := hp0.2.2.2.2.2.1 p
    refine ⟨2 * C, q, mul_nonneg zero_le_two hC, fun m ↦ ?_⟩
    have hZ : (wiredRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos hzd_pos
        hzo_pos).Z_loopPoly p m =
        (tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr R.polySub
          ha_pos hβ_pos hzd_pos hzo_pos).Z_loopPoly p m := by
      change (if p = shiftLoop p.dropLast then _ else _) = _
      rw [ite_eq_right h1]
    have h2 := h m
    have h5 : 0 ≤ M_s ^ p.length := pow_nonneg hM0 _
    have h7 := hsum ((tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr R.polySub
      ha_pos hβ_pos hzd_pos hzo_pos).loopPolyMix p m)
    have hrow : M_s ^ p.length + (((wiredRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos
        hzd_pos hzo_pos).loopPolyMix p m).map fun r ↦ |r.1| * M_s ^ r.2.length).sum ≤
        2 * (M_s ^ p.length + (((tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr
          R.polySub ha_pos hβ_pos hzd_pos hzo_pos).loopPolyMix p m).map
            fun r ↦ |r.1| * M_s ^ r.2.length).sum) := by
      by_cases h3 : IsLoopHead p
      · have h4 : (wiredRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos hzd_pos
            hzo_pos).loopPolyMix p m = (tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr
            R.polySub ha_pos hβ_pos hzd_pos hzo_pos).loopPolyMix p m := wiredLoopMix_head _ _ h3 m
        rw [h4]
        linarith
      · have h4 : (wiredRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos hzd_pos
            hzo_pos).loopPolyMix p m = [(-1, p)] := by
          change wiredLoopMix _ _ p m = _
          unfold wiredLoopMix
          rw [ite_eq_right h1, ite_eq_right h3]
        rw [h4]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_neg, abs_one,
          one_mul, add_zero]
        linarith
    rw [hZ]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left hrow (abs_nonneg _)
      _ = 2 * (|(tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr R.polySub
            ha_pos hβ_pos hzd_pos hzo_pos).Z_loopPoly p m| * (M_s ^ p.length +
          (((tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr R.polySub
            ha_pos hβ_pos hzd_pos hzo_pos).loopPolyMix p m).map
              fun r ↦ |r.1| * M_s ^ r.2.length).sum)) := by ring
      _ ≤ 2 * (C * (a_lat m)⁻¹ ^ q) := mul_le_mul_of_nonneg_left h2 zero_le_two
      _ = _ := by ring

end Bounds

/-! ## Section 5. The reflection law of the rows, and the package of the wired tower -/

section Reflection

/-- The combination of a scalar loop row is the orbit sum of its monomial and the orbit sums of the
valid entries of its subtraction list. -/
theorem closedLoopPolyCombo_scalar {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (Rep : ContUnitaryRep G d) (S : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (p : ClosedLoopPoly4D) (m : ℕ) (x : Site4D N) (U : Link4D N → G) :
    closedLoopPolyCombo Rep p (scalarLoopMix S p m) x U =
      (∑ g : SignedPerm4, closedLoopMonomial Rep (actCellClosedLoopPoly g p) x U) +
        ((tunedLoopSubValid p (S p m)).map fun r ↦ r.1 *
          ∑ g : SignedPerm4, closedLoopMonomial Rep (actCellClosedLoopPoly g r.2) x U).sum := by
  unfold closedLoopPolyCombo scalarLoopMix
  rw [List.map_append, List.sum_append, ← add_assoc, sum_expandSignedPermLoop_eq,
    closedLoopCombo_generic_eq_sum]

/-- **A SCALAR LOOP ROW IS INVARIANT UNDER THE REFLECTION OF THE AXIS 0.** -/
theorem closedLoopPolyCombo_scalar_cellRefl0 {N : Fin 4 → ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (Rep : ContUnitaryRep G d)
    (S : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D)) (p : ClosedLoopPoly4D) (m : ℕ)
    (x : Site4D N) (U : Link4D N → G) :
    closedLoopPolyCombo Rep p (scalarLoopMix S p m) (cellRefl0 x) (reflLinkConfig0 U) =
      closedLoopPolyCombo Rep p (scalarLoopMix S p m) x U := by
  rw [closedLoopPolyCombo_scalar, closedLoopPolyCombo_scalar, loopOrbitSum_cellRefl0]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
  rw [loopOrbitSum_cellRefl0]

/-- **THE REFLECTION LAW OF THE AUXILIARY ROWS** at the signs `θ`: the combination of the row of
every auxiliary loop, at the reflected cell and the reflected links, is up to the sign of the
channel the combination at a cell moved by a fixed number of steps. -/
def AuxReflectionLaw {G : Type} [Group G] [TopologicalSpace G] {d : ℕ} (Rep : ContUnitaryRep G d)
    (θ : FullChannelIdx4D → ℝ) (R : RowData) : Prop :=
  ∀ p : ClosedLoopPoly4D, ∃ v : Fin 4 → ℤ, ∀ (m : ℕ) (N : Fin 4 → ℕ) (x : Site4D N)
    (U : Link4D N → G),
    θ (embedAuxLoopPoly4D p) *
        closedLoopPolyCombo Rep p (R.auxMix p m) (cellRefl0 x) (reflLinkConfig0 U) =
      closedLoopPolyCombo Rep p (R.auxMix p m) (x + idxSite N v) U

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem idxSite_zero' (N : Fin 4 → ℕ) : idxSite N 0 = 0 := funext fun _ ↦ by simp [idxSite]

open scoped Classical in
/-- **THE PACKAGE OF THE WIRED TOWER.** For every Kronecker family of sectors whose signs are `1` at
the words and at the loop monomials, exponents with the value `4` at the curvature tags, and
auxiliary rows with the reflection law: the wired tower has the reflection-wired package at the
exponents `wiredExponent p_uv`. The figure-eight heads and the electric-magnetic heads of the
package are the rows of the tuned tower. -/
theorem package_wiredRows {a_lat β_G z_diag z_off z_tr : ℕ → ℝ} {R : RowData}
    {ha_pos : ∀ m : ℕ, 0 < a_lat m} {hβ_pos : ∀ m : ℕ, 0 < β_G m}
    {hzd_pos : ∀ m : ℕ, 0 < z_diag m} {hzo_pos : ∀ m : ℕ, 0 < z_off m}
    {d d_F : ℕ} {C : CompactNonAbelianGaugeCarrier G d} {Rep : ContUnitaryRep G d_F}
    {M₁ : ℕ} {K : ℕ → ℕ}
    (hw0 : IsReflWiredRenormPackage4D C Rep M₁ K a_lat
      (tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr R.polySub
        ha_pos hβ_pos hzd_pos hzo_pos) canonicalReflWiredPUV nonTagBijectiveEmbed)
    {Higher : Type} {higherRank : Higher → ℕ}
    (emb : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (hsw : ∀ w : DisplacedPlaqMonomial4D, kroneckerThetaSign emb (embedPoly4D w) = 1)
    (hsl : ∀ p : ClosedLoopPoly4D, kroneckerThetaSign emb (embedLoopPoly4D p) = 1)
    (haux : AuxReflectionLaw Rep (kroneckerThetaSign emb) R)
    {p_uv : FullChannelIdx4D → ℕ}
    (hp4 : ∀ a b c d' : Fin 4, p_uv (embedTag4D (.curvQuad a b c d')) = 4) :
    IsReflWiredRenormPackage4D C Rep M₁ K a_lat
      (wiredRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos hzd_pos hzo_pos)
      (wiredExponent p_uv) emb := by
  have hf8 : ∀ (a b c d' : Fin 4), a ≠ 0 → b ≠ 0 → c ≠ 0 → d' ≠ 0 →
      IsLoopHead (figEightHead a b c d') := fun a b c d' ha hb hc hd ↦
    Or.inl ⟨a, b, c, d', rfl, ha, hb, hc, hd⟩
  have hem : ∀ (j k l : Fin 4), j ≠ 0 → k ≠ 0 → l ≠ 0 → IsLoopHead (emCovDerivHead j k l) :=
    fun j k l hj hk hl ↦ Or.inr ⟨j, k, l, rfl, hj, hk, hl⟩
  have hZ : ∀ {p : ClosedLoopPoly4D}, IsLoopHead p → ∀ m : ℕ,
      (wiredRowsTower a_lat β_G z_diag z_off z_tr R ha_pos hβ_pos hzd_pos hzo_pos).Z_loopPoly p m =
        (tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr R.polySub
          ha_pos hβ_pos hzd_pos hzo_pos).Z_loopPoly p m := by
    intro p hp m
    change (if p = shiftLoop p.dropLast then _ else _) = _
    rw [ite_eq_right (ne_shiftLoop_of_isLoopHead hp)]
  have hcurv : p_uv (embedTag4D (.curvQuad 0 1 2 3)) = 4 := hp4 0 1 2 3
  exact
  { hp_curv_eq := fun a b c d' ↦ (hp4 a b c d').trans (hp4 0 1 2 3).symm
    hcurv_bare_bdd := by
      obtain ⟨B, hB, h⟩ := hw0.hcurv_bare_bdd
      refine ⟨B, hB, fun a b c d' m ↦ ?_⟩
      have h1 := h a b c d' m
      change a_lat m ^ p_uv (embedTag4D (.curvQuad 0 1 2 3)) * _ ≤ B
      rw [hcurv]
      exact h1
    hmix_parity := hw0.hmix_parity
    hfig8_mix := fun a b c d' ha hb hc hd m ↦
      (wiredLoopMix_head R.loopSub _ (hf8 a b c d' ha hb hc hd) m).trans
        (hw0.hfig8_mix a b c d' ha hb hc hd m)
    hp_fig8 := fun a b c d' ha hb hc hd ↦
      ((wiredExponent_head p_uv (hf8 a b c d' ha hb hc hd)).trans
        (hw0.hp_fig8 a b c d' ha hb hc hd)).trans hcurv.symm
    hfig8_bare_lo := by
      obtain ⟨c₀, hc₀, h⟩ := hw0.hfig8_bare_lo
      refine ⟨c₀, hc₀, fun a b c d' ha hb hc hd m ↦ ?_⟩
      rw [wiredExponent_head p_uv (hf8 a b c d' ha hb hc hd), hZ (hf8 a b c d' ha hb hc hd)]
      exact h a b c d' ha hb hc hd m
    hem_mix := fun j k l hj hk hl m ↦
      (wiredLoopMix_head R.loopSub _ (hem j k l hj hk hl) m).trans (hw0.hem_mix j k l hj hk hl m)
    hp_em := fun j k l hj hk hl ↦
      ((wiredExponent_head p_uv (hem j k l hj hk hl)).trans
        (hw0.hp_em j k l hj hk hl)).trans (congrArg (· + 1) hcurv.symm)
    hem_bare_lo := by
      obtain ⟨c₀, hc₀, h⟩ := hw0.hem_bare_lo
      refine ⟨c₀, hc₀, fun j k l hj hk hl m ↦ ?_⟩
      rw [wiredExponent_head p_uv (hem j k l hj hk hl), hZ (hem j k l hj hk hl)]
      exact h j k l hj hk hl m
    hinr_shift_refl := by
      obtain ⟨v0, hv0⟩ := hw0.hinr_shift_refl
      choose vA hvA using haux
      refine ⟨Sum.elim (fun w ↦ v0 (Sum.inl w)) (Sum.elim
        (fun p ↦ if IsLoopHead p then v0 (Sum.inr (Sum.inl p)) else 0) vA), fun s ↦ ?_⟩
      rcases s with w | p | p
      · refine (hv0 (Sum.inl w)).mono fun m hm x U ↦ ?_
        have h0 : kroneckerThetaSign nonTagBijectiveEmbed (Sum.inr (Sum.inl w)) = 1 :=
          fullThetaSign4D_inr (Sum.inl w)
        have h1 : kroneckerThetaSign emb (Sum.inr (Sum.inl w)) = 1 := hsw w
        have h2 := hm x U
        rw [h0] at h2
        rw [h1]
        exact h2
      · have h1 : kroneckerThetaSign emb (Sum.inr (Sum.inr (Sum.inl p))) = 1 := hsl p
        by_cases hhead : IsLoopHead p
        · refine (hv0 (Sum.inr (Sum.inl p))).mono fun m hm x U ↦ ?_
          have h0 : kroneckerThetaSign nonTagBijectiveEmbed (Sum.inr (Sum.inr (Sum.inl p))) = 1 :=
            fullThetaSign4D_inr (Sum.inr (Sum.inl p))
          have h2 := hm x U
          rw [h0] at h2
          have hv : (if IsLoopHead p then v0 (Sum.inr (Sum.inl p)) else 0) =
              v0 (Sum.inr (Sum.inl p)) := ite_eq_left hhead
          rw [h1]
          change 1 * closedLoopPolyCombo C.rep p (wiredLoopMix _ _ p m) (cellRefl0 x)
            (reflLinkConfig0 U) = closedLoopPolyCombo C.rep p (wiredLoopMix _ _ p m)
              (x + idxSite _ (if IsLoopHead p then v0 (Sum.inr (Sum.inl p)) else 0)) U
          rw [hv, wiredLoopMix_head R.loopSub _ hhead]
          exact h2
        · refine Eventually.of_forall fun m x U ↦ ?_
          have hv : (if IsLoopHead p then v0 (Sum.inr (Sum.inl p)) else 0) = 0 :=
            ite_eq_right hhead
          rw [h1, one_mul]
          change closedLoopPolyCombo C.rep p (wiredLoopMix _ _ p m) (cellRefl0 x)
            (reflLinkConfig0 U) = closedLoopPolyCombo C.rep p (wiredLoopMix _ _ p m)
              (x + idxSite _ (if IsLoopHead p then v0 (Sum.inr (Sum.inl p)) else 0)) U
          rw [hv, idxSite_zero', add_zero]
          by_cases hsh : p = shiftLoop p.dropLast
          · generalize p.dropLast = r at hsh
            subst hsh
            rw [wiredLoopMix_shiftLoop, closedLoopPolyCombo_shiftLoop,
              closedLoopPolyCombo_scalar_cellRefl0]
          · have hrow : wiredLoopMix R.loopSub
                (tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr R.polySub
                  ha_pos hβ_pos hzd_pos hzo_pos) p m = [(-1, p)] := by
              unfold wiredLoopMix
              rw [ite_eq_right hsh, ite_eq_right hhead]
            rw [hrow, closedLoopPolyCombo_cancel, closedLoopPolyCombo_cancel]
      · refine Eventually.of_forall fun m x U ↦ ?_
        exact hvA p m _ x U }

end Reflection

/-! ## Section 6. Auxiliary rows that are the components of tensors -/

section Tensor

/-- The entry of a signed permutation as a matrix on the components of a vector. -/
def signedPermEntry (g : SignedPerm4) (μ ν : Fin 4) : ℝ :=
  if g.perm μ = ν then (if g.neg μ then -1 else 1) else 0

/-- The entry of a signed permutation on the components of a tensor of rank `r`. -/
def tensorEntry {r : ℕ} (g : SignedPerm4) (μ ν : Fin r → Fin 4) : ℝ :=
  ∏ j : Fin r, signedPermEntry g (μ j) (ν j)

theorem abs_tensorEntry_le {r : ℕ} (g : SignedPerm4) (μ ν : Fin r → Fin 4) :
    |tensorEntry g μ ν| ≤ 1 := by
  unfold tensorEntry
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
  unfold signedPermEntry
  split_ifs <;> simp

/-- The reflection of the axis 0 changes the sign of a component once for every index 0. -/
theorem tensorEntry_reflAxis_mul {r : ℕ} (g : SignedPerm4) (μ ν : Fin r → Fin 4) :
    tensorEntry (reflAxis 0 * g) μ ν = (-1) ^ countZeroIndices μ * tensorEntry g μ ν := by
  have h1 : ∀ i k : Fin 4, signedPermEntry (reflAxis 0 * g) i k =
      (if i = 0 then -1 else 1) * signedPermEntry g i k := by
    intro i k
    unfold signedPermEntry
    simp only [mul_perm, mul_neg_apply, reflAxis_perm, reflAxis_neg_apply, mul_one,
      Equiv.Perm.one_apply]
    by_cases hi : i = 0
    · subst hi
      by_cases hg : g.neg 0 = true <;> simp [hg]
    · simp [hi]
  unfold tensorEntry countZeroIndices
  simp only [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- A seed of a tensor row of rank `r`: a coefficient, a loop monomial, and the component at which
the monomial stands. -/
abbrev TensorSeed (r : ℕ) : Type := ℝ × ClosedLoopPoly4D × (Fin r → Fin 4)

/-- **THE MIXING LIST OF A COMPONENT OF A TENSOR.** At the label `p`, for seeds `(c, u, ν)`: the
label is taken away, and every seed gives its 384 images under the signed permutations, the image
under `g` with the coefficient `c` times the entry `(μ, ν)` of `g` on the tensors of rank `r`. The
rows of the components `μ` of one list of seeds go into one another under the signed permutations
as the components of one tensor. -/
def tensorLoopMix {r : ℕ} (p : ClosedLoopPoly4D) (seeds : List (TensorSeed r))
    (μ : Fin r → Fin 4) : List (ℝ × ClosedLoopPoly4D) :=
  (-1, p) :: seeds.flatMap fun s ↦ (Finset.univ : Finset SignedPerm4).toList.map
    fun g ↦ (s.1 * tensorEntry g μ s.2.2, actCellClosedLoopPoly g s.2.1)

/-- A sum over the images of the seeds is the sum over the seeds of the sums over the signed
permutations. -/
theorem sum_tensorList {r : ℕ} (F : ℝ → ClosedLoopPoly4D → ℝ) (seeds : List (TensorSeed r))
    (μ : Fin r → Fin 4) :
    ((seeds.flatMap fun s ↦ (Finset.univ : Finset SignedPerm4).toList.map
      fun g ↦ (s.1 * tensorEntry g μ s.2.2, actCellClosedLoopPoly g s.2.1)).map
        fun q ↦ F q.1 q.2).sum =
      (seeds.map fun s ↦ ∑ g : SignedPerm4,
        F (s.1 * tensorEntry g μ s.2.2) (actCellClosedLoopPoly g s.2.1)).sum := by
  induction seeds with
  | nil => rfl
  | cons s rest ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
        List.map_map]
      congr 1
      exact Finset.sum_map_toList (Finset.univ : Finset SignedPerm4)
        fun g ↦ F (s.1 * tensorEntry g μ s.2.2) (actCellClosedLoopPoly g s.2.1)

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} {N : Fin 4 → ℕ}

/-- The combination of a tensor row: the seeds, each summed over the signed permutations with the
entries of the tensor. -/
theorem closedLoopPolyCombo_tensor {r : ℕ} (Rep : ContUnitaryRep G d) (p : ClosedLoopPoly4D)
    (seeds : List (TensorSeed r)) (μ : Fin r → Fin 4) (x : Site4D N) (U : Link4D N → G) :
    closedLoopPolyCombo Rep p (tensorLoopMix p seeds μ) x U =
      (seeds.map fun s ↦ ∑ g : SignedPerm4, s.1 * tensorEntry g μ s.2.2 *
        closedLoopMonomial Rep (actCellClosedLoopPoly g s.2.1) x U).sum := by
  unfold closedLoopPolyCombo tensorLoopMix
  rw [List.map_cons, List.sum_cons, neg_one_mul, add_neg_cancel_left]
  exact sum_tensorList (fun c u ↦ c * closedLoopMonomial Rep u x U) seeds μ

/-- **THE REFLECTION LAW OF A TENSOR ROW.** The row of the component `μ` at the reflected cell and
the reflected links is the row at the cell and the links, with the sign `-1` for every index 0 of
`μ`. -/
theorem closedLoopPolyCombo_tensor_cellRefl0 {r : ℕ} (Rep : ContUnitaryRep G d)
    (p : ClosedLoopPoly4D) (seeds : List (TensorSeed r)) (μ : Fin r → Fin 4) (x : Site4D N)
    (U : Link4D N → G) :
    (-1 : ℝ) ^ countZeroIndices μ *
        closedLoopPolyCombo Rep p (tensorLoopMix p seeds μ) (cellRefl0 x) (reflLinkConfig0 U) =
      closedLoopPolyCombo Rep p (tensorLoopMix p seeds μ) x U := by
  rw [closedLoopPolyCombo_tensor, closedLoopPolyCombo_tensor, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun s _ ↦ ?_)
  have hsq : ((-1 : ℝ) ^ countZeroIndices μ) * (-1) ^ countZeroIndices μ = 1 := by
    rw [← mul_pow]
    norm_num
  have hpt : ∀ g : SignedPerm4,
      s.1 * tensorEntry g μ s.2.2 *
        closedLoopMonomial Rep (actCellClosedLoopPoly g s.2.1) (cellRefl0 x) (reflLinkConfig0 U) =
      (-1 : ℝ) ^ countZeroIndices μ * (s.1 * tensorEntry (reflAxis 0 * g) μ s.2.2 *
        closedLoopMonomial Rep (actCellClosedLoopPoly (reflAxis 0 * g) s.2.1) x U) := by
    intro g
    rw [closedLoopMonomial_cellRefl0_ls, ← actCellClosedLoopPoly_reflAxis0_ls,
      ← actCellClosedLoopPoly_mul_ls, tensorEntry_reflAxis_mul]
    linear_combination (-(s.1 * tensorEntry g μ s.2.2 *
      closedLoopMonomial Rep (actCellClosedLoopPoly (reflAxis 0 * g) s.2.1) x U)) * hsq
  simp_rw [hpt]
  rw [← Finset.mul_sum, ← mul_assoc, hsq, one_mul]
  exact Equiv.sum_comp (Equiv.mulLeft (reflAxis 0)) fun g : SignedPerm4 ↦
    s.1 * tensorEntry g μ s.2.2 * closedLoopMonomial Rep (actCellClosedLoopPoly g s.2.1) x U

/-- The entries of a tensor row reach at most four steps beyond the farthest seed. -/
theorem tensorLoopMix_reach {r ρ : ℕ} (p : ClosedLoopPoly4D) (seeds : List (TensorSeed r))
    (hρ : ∀ s ∈ seeds, loopPolyRadius s.2.1 ≤ ρ) (μ : Fin r → Fin 4) (q : ℝ × ClosedLoopPoly4D)
    (hq : q ∈ tensorLoopMix p seeds μ) : loopPolyRadius q.2 ≤ max (loopPolyRadius p) (ρ + 4) := by
  unfold tensorLoopMix at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact le_max_left _ _
  · obtain ⟨s, hs, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hq
    exact ((actCellClosedLoopPoly_rad_ls g s.2.1).2.trans
      (Nat.add_le_add_right (hρ s hs) 4)).trans (le_max_right _ _)

/-- The weighted sum of a tensor row: that of the label and 384 times that of the seeds. -/
theorem weight_tensorLoopMix_le {r : ℕ} {M_s : ℝ} (hM : 1 ≤ M_s) (p : ClosedLoopPoly4D)
    (seeds : List (TensorSeed r)) (μ : Fin r → Fin 4) :
    M_s ^ p.length + ((tensorLoopMix p seeds μ).map fun q ↦ |q.1| * M_s ^ q.2.length).sum ≤
      2 * M_s ^ p.length + 384 * (seeds.map fun s ↦ |s.1| * M_s ^ s.2.1.length).sum := by
  have h1 : (seeds.map fun s ↦ ∑ g : SignedPerm4,
      |s.1 * tensorEntry g μ s.2.2| * M_s ^ (actCellClosedLoopPoly g s.2.1).length).sum ≤
      (seeds.map fun s ↦ 384 * (|s.1| * M_s ^ s.2.1.length)).sum := by
    refine List.sum_le_sum fun s _ ↦ ?_
    calc _ ≤ ∑ _g : SignedPerm4, |s.1| * M_s ^ s.2.1.length := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          rw [(actCellClosedLoopPoly_rad_ls g s.2.1).1, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hM) _)
          exact (mul_le_mul_of_nonneg_left (abs_tensorEntry_le g μ s.2.2) (abs_nonneg _)).trans_eq
            (mul_one _)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, card_signedPerm4_eq, nsmul_eq_mul]
          norm_num
  have h2 := sum_tensorList (fun c u ↦ |c| * M_s ^ u.length) seeds μ
  unfold tensorLoopMix
  rw [List.map_cons, List.sum_cons, h2, ← List.sum_map_mul_left]
  simp only [abs_neg, abs_one, one_mul]
  linarith

end Tensor

/-! ## Section 7. Blocks of tensors on the auxiliary loops -/

section Blocks

/-- The sectors above the tags: rank zero at every word and every loop monomial, and the ranks `r`
of the blocks of the auxiliary loops. -/
abbrev blockRank {H : Type} (r : H → ℕ) :
    (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D) ⊕ H → ℕ :=
  Sum.elim (fun _ ↦ 0) r

/-- **THE SECTORS OF A DIVISION OF THE AUXILIARY LOOPS INTO BLOCKS OF TENSORS.** From an
equivalence `e` of the components of a family of tensors of the ranks `r` with the auxiliary loops:
every word and every loop monomial is a scalar, and the auxiliary loops are the components of the
tensors. -/
def blockEquiv {H : Type} {r : H → ℕ} (e : (Σ h : H, Fin (4 ^ r h)) ≃ ClosedLoopPoly4D) :
    (Σ h : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D) ⊕ H, Fin (4 ^ blockRank r h)) ≃
      NonTagSummand4D where
  toFun
    | ⟨Sum.inl (Sum.inl w), _⟩ => Sum.inl w
    | ⟨Sum.inl (Sum.inr p), _⟩ => Sum.inr (Sum.inl p)
    | ⟨Sum.inr h, i⟩ => Sum.inr (Sum.inr (e ⟨h, i⟩))
  invFun
    | Sum.inl w => ⟨Sum.inl (Sum.inl w), ⟨0, Nat.zero_lt_one⟩⟩
    | Sum.inr (Sum.inl p) => ⟨Sum.inl (Sum.inr p), ⟨0, Nat.zero_lt_one⟩⟩
    | Sum.inr (Sum.inr q) => ⟨Sum.inr (e.symm q).1, (e.symm q).2⟩
  left_inv := by
    rintro ⟨(w | p) | h, i⟩
    · have hi : i.1 < 1 := i.2
      exact congrArg (Sigma.mk (Sum.inl (Sum.inl w))) (Fin.ext (by simp only; omega))
    · have hi : i.1 < 1 := i.2
      exact congrArg (Sigma.mk (Sum.inl (Sum.inr p))) (Fin.ext (by simp only; omega))
    · change (⟨Sum.inr (e.symm (e ⟨h, i⟩)).1, (e.symm (e ⟨h, i⟩)).2⟩ :
        Σ h : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D) ⊕ H, Fin (4 ^ blockRank r h)) = _
      rw [e.symm_apply_apply]
  right_inv := by
    rintro (w | p | q)
    · rfl
    · rfl
    · exact congrArg (fun t ↦ Sum.inr (Sum.inr t)) (e.apply_symm_apply q)

/-- The sign of the time reflection at a channel of a sector above the tags. -/
theorem kroneckerThetaSign_apply {Higher : Type} {higherRank : Higher → ℕ}
    (emb : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (u : Σ h : Higher, Fin (4 ^ higherRank h)) :
    kroneckerThetaSign emb (Sum.inr (emb u)) =
      (-1 : ℝ) ^ countZeroIndices ((finTupleEquiv4 (higherRank u.1)).symm u.2) := by
  change @dite ℝ (∃ u' : Σ h' : Higher, Fin (4 ^ higherRank h'), emb u' = emb u)
    (Classical.propDecidable _)
    (fun hex ↦ (-1 : ℝ) ^ countZeroIndices
      ((finTupleEquiv4 (higherRank hex.choose.1)).symm hex.choose.2)) (fun _ ↦ 1) = _
  split_ifs with hex
  · have heq : hex.choose = u := emb.injective hex.choose_spec
    rw [heq]
  · exact absurd ⟨u, rfl⟩ hex

variable {H : Type} {r : H → ℕ} (e : (Σ h : H, Fin (4 ^ r h)) ≃ ClosedLoopPoly4D)

/-- A word is a scalar of these sectors: its sign is `1`. -/
theorem blockSign_word (w : DisplacedPlaqMonomial4D) :
    kroneckerThetaSign (blockEquiv e).toEmbedding (embedPoly4D w) = 1 := by
  refine (kroneckerThetaSign_apply (blockEquiv e).toEmbedding
    ⟨Sum.inl (Sum.inl w), ⟨0, Nat.zero_lt_one⟩⟩).trans ?_
  have h : ∀ I : Fin 0 → Fin 4, countZeroIndices I = 0 := fun I ↦ by simp [countZeroIndices]
  exact (congrArg (fun n : ℕ ↦ (-1 : ℝ) ^ n) (h _)).trans (pow_zero _)

/-- A loop monomial is a scalar of these sectors: its sign is `1`. -/
theorem blockSign_loop (p : ClosedLoopPoly4D) :
    kroneckerThetaSign (blockEquiv e).toEmbedding (embedLoopPoly4D p) = 1 := by
  refine (kroneckerThetaSign_apply (blockEquiv e).toEmbedding
    ⟨Sum.inl (Sum.inr p), ⟨0, Nat.zero_lt_one⟩⟩).trans ?_
  have h : ∀ I : Fin 0 → Fin 4, countZeroIndices I = 0 := fun I ↦ by simp [countZeroIndices]
  exact (congrArg (fun n : ℕ ↦ (-1 : ℝ) ^ n) (h _)).trans (pow_zero _)

/-- The component of its tensor that an auxiliary loop carries. -/
def auxComponent (p : ClosedLoopPoly4D) : Fin (r (e.symm p).1) → Fin 4 :=
  (finTupleEquiv4 (r (e.symm p).1)).symm (e.symm p).2

/-- The sign of an auxiliary loop: `-1` for every index 0 of its component. -/
theorem blockSign_aux (p : ClosedLoopPoly4D) :
    kroneckerThetaSign (blockEquiv e).toEmbedding (embedAuxLoopPoly4D p) =
      (-1 : ℝ) ^ countZeroIndices (auxComponent e p) := by
  have h1 := kroneckerThetaSign_apply (blockEquiv e).toEmbedding
    ⟨Sum.inr (e.symm p).1, (e.symm p).2⟩
  have h2 : (blockEquiv e).toEmbedding ⟨Sum.inr (e.symm p).1, (e.symm p).2⟩ =
      Sum.inr (Sum.inr p) :=
    congrArg (fun t ↦ Sum.inr (Sum.inr t)) (e.apply_symm_apply p)
  rw [h2] at h1
  exact h1

/-- **BLOCKS OF EVERY RANK EXIST**: the auxiliary loops can be divided into blocks of tensors with
infinitely many blocks of every rank. -/
theorem exists_blocks_of_every_rank :
    Nonempty ((Σ h : ℕ × ℕ, Fin (4 ^ h.1)) ≃ ClosedLoopPoly4D) := by
  have : Infinite (Σ h : ℕ × ℕ, Fin (4 ^ h.1)) :=
    Infinite.of_injective (fun n : ℕ ↦ (⟨(0, n), ⟨0, Nat.zero_lt_one⟩⟩ :
      Σ h : ℕ × ℕ, Fin (4 ^ h.1))) fun a b h ↦ by
        have h1 := congrArg (fun u : Σ h : ℕ × ℕ, Fin (4 ^ h.1) ↦ u.1.2) h
        exact h1
  exact nonempty_equiv_of_countable

/-- **THE DATA WITH TENSORS ON THE AUXILIARY LOOPS.** Free lists of the words and of the loop
monomials, free factors; and for a division `e` of the auxiliary loops into blocks of tensors, for
every block a list of seeds at every rung, a bound of the radii of its seeds, and one positive
factor for all its components: the auxiliary loop `p` carries the component `auxComponent e p` of
the tensor of its block. -/
def tensorRowData (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (loopFactor : ClosedLoopPoly4D → ℕ → ℝ) (hloop : ∀ p m, 0 < loopFactor p m)
    (seeds : ∀ h : H, ℕ → List (TensorSeed (r h))) (ρ : H → ℕ)
    (hρ : ∀ (h : H) (m : ℕ), ∀ s ∈ seeds h m, loopPolyRadius s.2.1 ≤ ρ h)
    (blockFactor : H → ℕ → ℝ) (hblock : ∀ h m, 0 < blockFactor h m) : RowData where
  polySub := polySub
  loopSub := loopSub
  loopFactor := loopFactor
  loopFactor_pos := hloop
  auxMix := fun p m ↦ tensorLoopMix p (seeds (e.symm p).1 m) (auxComponent e p)
  auxReach := fun p ↦ max (loopPolyRadius p) (ρ (e.symm p).1 + 4)
  auxMix_reach := fun p m q hq ↦
    tensorLoopMix_reach p (seeds (e.symm p).1 m) (hρ (e.symm p).1 m) (auxComponent e p) q hq
  auxFactor := fun p m ↦ blockFactor (e.symm p).1 m
  auxFactor_pos := fun p m ↦ hblock (e.symm p).1 m

variable {e}
  {polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D)}
  {loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D)}
  {loopFactor : ClosedLoopPoly4D → ℕ → ℝ} {hloop : ∀ p m, 0 < loopFactor p m}
  {seeds : ∀ h : H, ℕ → List (TensorSeed (r h))} {ρ : H → ℕ}
  {hρ : ∀ (h : H) (m : ℕ), ∀ s ∈ seeds h m, loopPolyRadius s.2.1 ≤ ρ h}
  {blockFactor : H → ℕ → ℝ} {hblock : ∀ h m, 0 < blockFactor h m}

/-- **TENSOR ROWS HAVE THE REFLECTION LAW** at the signs of their sectors. -/
theorem auxReflectionLaw_tensorRowData {G : Type} [Group G] [TopologicalSpace G] {d : ℕ}
    (Rep : ContUnitaryRep G d) :
    AuxReflectionLaw Rep (kroneckerThetaSign (blockEquiv e).toEmbedding)
      (tensorRowData e polySub loopSub loopFactor hloop seeds ρ hρ blockFactor hblock) := by
  intro p
  refine ⟨0, fun m N x U ↦ ?_⟩
  rw [blockSign_aux, idxSite_zero', add_zero]
  exact closedLoopPolyCombo_tensor_cellRefl0 Rep p _ (auxComponent e p) x U

/-- **THE POLYNOMIAL BOUNDS OF THE DATA WITH TENSORS**, from those of the lists, of the factors and
of the seeds. The number `A` bounds the spacing. -/
theorem polyBounded_tensorRowData {a_lat : ℕ → ℝ} (ha : ∀ m : ℕ, 0 < a_lat m) {A : ℝ} (hA : 0 ≤ A)
    (hA1 : ∀ m : ℕ, 1 ≤ A * (a_lat m)⁻¹) (d_aux : ℕ)
    (h1 : ∀ w : DisplacedPlaqMonomial4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ((polySub w m).map fun r ↦ |r.1|).sum ≤ C * (a_lat m)⁻¹ ^ q)
    (h2 : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ((loopSub p m).map fun r ↦ |r.1|).sum ≤ C * (a_lat m)⁻¹ ^ q)
    (h3 : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      loopFactor p m ≤ C * (a_lat m)⁻¹ ^ q)
    (h4 : ∀ h : H, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ, blockFactor h m ≤ C * (a_lat m)⁻¹ ^ q)
    (h5 : ∀ h : H, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ((seeds h m).map fun s ↦ |s.1| * (max 1 (d_aux : ℝ)) ^ s.2.1.length).sum ≤
        C * (a_lat m)⁻¹ ^ q) :
    (tensorRowData e polySub loopSub loopFactor hloop seeds ρ hρ blockFactor hblock).PolyBounded
      a_lat d_aux := by
  refine ⟨h1, h2, h3, fun p ↦ ?_⟩
  obtain ⟨C₁, q₁, hC₁, h₁⟩ := h4 (e.symm p).1
  obtain ⟨C₂, q₂, hC₂, h₂⟩ := h5 (e.symm p).1
  have hM : (1 : ℝ) ≤ max 1 (d_aux : ℝ) := le_max_left 1 _
  have hMn : 0 ≤ (max 1 (d_aux : ℝ)) ^ p.length := pow_nonneg (zero_le_one.trans hM) _
  refine ⟨C₁ * (2 * (max 1 (d_aux : ℝ)) ^ p.length * A ^ q₂ + 384 * C₂), q₁ + q₂, by positivity,
    fun m ↦ ?_⟩
  have hinv : 0 < (a_lat m)⁻¹ := inv_pos.mpr (ha m)
  have hpow : 1 ≤ A ^ q₂ * (a_lat m)⁻¹ ^ q₂ := by
    rw [← mul_pow]
    exact one_le_pow₀ (hA1 m)
  have h6 := weight_tensorLoopMix_le hM p (seeds (e.symm p).1 m) (auxComponent e p)
  have h7 : 2 * (max 1 (d_aux : ℝ)) ^ p.length +
        384 * ((seeds (e.symm p).1 m).map
          fun s ↦ |s.1| * (max 1 (d_aux : ℝ)) ^ s.2.1.length).sum ≤
      (2 * (max 1 (d_aux : ℝ)) ^ p.length * A ^ q₂ + 384 * C₂) * (a_lat m)⁻¹ ^ q₂ := by
    have h8 := h₂ m
    have h9 := mul_le_mul_of_nonneg_left hpow (mul_nonneg zero_le_two hMn)
    linarith
  change |blockFactor (e.symm p).1 m| * _ ≤ _
  rw [abs_of_pos (hblock (e.symm p).1 m)]
  calc _ ≤ (C₁ * (a_lat m)⁻¹ ^ q₁) *
        ((2 * (max 1 (d_aux : ℝ)) ^ p.length * A ^ q₂ + 384 * C₂) * (a_lat m)⁻¹ ^ q₂) :=
        mul_le_mul (h₁ m) (h6.trans h7)
          (add_nonneg hMn (List.sum_nonneg fun y hy ↦ by
            obtain ⟨s, -, rfl⟩ := List.mem_map.mp hy
            exact mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans hM) _)))
          (mul_nonneg hC₁ (pow_pos hinv _).le)
    _ = _ := by
        rw [pow_add]
        ring

end Blocks

end

end Aperanton.ScalarLoopRows4D
