/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# The Fourier transform of a finite group: the exchange of a commuting pair

Page: `DOCS/III-HEXAPYLON-THE-SIX-GATES-PREREGISTRATION.md`, Gate 3 (G3-a, G3-b and the unguessed
column), staked at `9837918ba0` before this file existed.

For a finite group, the sectors are the orbits of its commuting pairs under simultaneous
conjugation. The Fourier transform of Lusztig is the composition with the exchange
`(g, x) ↦ (x⁻¹, g⁻¹)` on the functions that are constant on the sectors: no table of characters is
in the definition, and the two laws of the transform (it is its own adjoint and its own inverse)
hold for every finite group by the two lines that the exchange is an involution and commutes with
the conjugation. The sums of Lusztig are then a theorem: they are the entries of this operator
between the vectors of the pairs (element, function on its centraliser).

## What this file proves
* Part 1. `CommPair`, `Sector`, `PairInvolution` (a map of the pairs that is its own inverse and
  commutes with the conjugation), `PairInvolution.swap` (`(g, x) ↦ (x, g)`, the staked form),
  `PairInvolution.exchange` (`(g, x) ↦ (x⁻¹, g⁻¹)`, the form of Lusztig), `PairInvolution.invert`,
  `PairInvolution.onSector`.
* Part 2. `fourier`, `fourier_fourier` (an involution), `fourier_inner` (self-adjoint),
  `norm_fourier` (an isometry), `fourier_matrix` (in every orthonormal basis the matrix is
  Hermitian and its square is one), for every finite group and every involution of the pairs.
* Part 3. `invariantEquiv`, `finrank_invariantSubmodule` (the dimension of the space is the number
  of the sectors), `trace_fourier` (the trace is the number of the sectors that the involution
  fixes).
* Part 4. `card_fixedOrbits_mul_card`: for a map that commutes with the action of a finite group
  on a finite set, the number of the orbits it fixes, times the order of the group, is the number
  of the pairs `(h, x)` with `h • x = e x` (at the identity, the lemma that is not Burnside's).
  `relCount`, `card_twisted_rel`, `card_sectors_of_relCount`, `card_fixedSectors_of_relCount`,
  `fourier_exchange_eq_swap` (where the inversion fixes every sector, the transform of Lusztig is
  the plain swap). `pairCount`, `card_twisted_swap`, `card_twisted_exchange`,
  `card_fixed_swap_eq_exchange`, `trace_fourier_swap_eq_exchange`: in every finite group the swap
  and the exchange fix the same number of sectors, and the two transforms have the same trace.
  The code of a permutation (`digit`, `code`, `mulCode`, `permCodes`, `image_pcode`,
  `relCount_perm`): a count of a relation over `Equiv.Perm (Fin n)` is a count over natural
  numbers, which the kernel decides in the arithmetic of the naturals.
  The three symmetric groups: `card_sectors_S3` (`8`), `card_sectors_S4` (`21`),
  `card_sectors_S5` (`39`); `finrank_S3`, `finrank_S4`, `finrank_S5`; `fourier_exchange_S3`,
  `fourier_exchange_S4`, `fourier_exchange_S5`; and the column that was not guessed,
  `trace_fourier_S3` (`4`), `trace_fourier_S4` (`9`), `trace_fourier_S5` (`13`).
* Part 5. `induced`, `inducedVec` (the vector of an element and a function), `lusztig_pairing`,
  `inner_inducedVec_fourier` (the pairing of the vector of `(x, σ)` with the transform of the
  vector of `(y, τ)` is `|G| · Σ_u τ (u⁻¹ x⁻¹ u) · conj σ (u y⁻¹ u⁻¹)`),
  `inner_inducedVec_fourier_character` (for characters, the sum of Lusztig word for word),
  `induced_gram`, `inner_inducedVec_self` (the length: `|G| · |C(x)| · Σ_w σ w · conj σ w`).

## What it does not prove
That the vectors of the pairs (class, irreducible character of the centraliser) are an orthogonal
basis is the orthogonality of the characters of the centralisers; it is not proved here, and the
matrix of Lusztig entry by entry in that basis is therefore read through `inner_inducedVec_fourier`
and `inner_inducedVec_self`, not as a table. The groups of type `G₂`, `F₄`, `E₈` are not in this
file: `8`, `21`, `39` are the numbers of the sectors of the three symmetric groups. The tree's
`fourierS3` (`AffineNodeDeletionAndRankFourBuildingHecke`) is the matrix of the bilinear pairing,
of trace `2`; the operator here has trace `4`, and the two differ by the exchange of a character
with its conjugate.
-/

set_option autoImplicit false

namespace Aperanton.LusztigFourierUniversal

open Finset
open scoped ComplexConjugate InnerProductSpace

/-! ## Part 1. The commuting pairs of a group, their sectors, and the involutions -/

/-- The commuting pairs of a group. -/
abbrev CommPair (G : Type*) [Group G] : Type _ := {p : G × G // p.1 * p.2 = p.2 * p.1}

namespace CommPair

variable {G : Type*} [Group G]

/-- Simultaneous conjugation of a commuting pair. -/
def conjBy (h : G) (p : CommPair G) : CommPair G :=
  ⟨(h * p.1.1 * h⁻¹, h * p.1.2 * h⁻¹), by
    have hp := p.2
    calc h * p.1.1 * h⁻¹ * (h * p.1.2 * h⁻¹) = h * (p.1.1 * p.1.2) * h⁻¹ := by group
      _ = h * (p.1.2 * p.1.1) * h⁻¹ := by rw [hp]
      _ = h * p.1.2 * h⁻¹ * (h * p.1.1 * h⁻¹) := by group⟩

instance : MulAction G (CommPair G) where
  smul := conjBy
  one_smul p := by
    apply Subtype.ext
    apply Prod.ext <;> simp [HSMul.hSMul, conjBy]
  mul_smul h k p := by
    apply Subtype.ext
    apply Prod.ext <;> simp [HSMul.hSMul, conjBy, mul_assoc]

theorem smul_fst (h : G) (p : CommPair G) : (h • p).1.1 = h * p.1.1 * h⁻¹ := rfl

theorem smul_snd (h : G) (p : CommPair G) : (h • p).1.2 = h * p.1.2 * h⁻¹ := rfl

end CommPair

/-- The sectors of a group: the orbits of its commuting pairs under simultaneous conjugation. -/
abbrev Sector (G : Type*) [Group G] : Type _ := MulAction.orbitRel.Quotient G (CommPair G)

/-- A map of the commuting pairs that is its own inverse and commutes with the conjugation. -/
structure PairInvolution (G : Type*) [Group G] where
  /-- The map of the commuting pairs. -/
  toFun : CommPair G → CommPair G
  /-- The map is its own inverse. -/
  invol : ∀ p, toFun (toFun p) = p
  /-- The map commutes with the simultaneous conjugation. -/
  equivariant : ∀ (h : G) (p : CommPair G), toFun (h • p) = h • toFun p

namespace PairInvolution

variable {G : Type*} [Group G]

/-- An involution of the pairs as a permutation. -/
def toEquiv (ε : PairInvolution G) : CommPair G ≃ CommPair G :=
  ⟨ε.toFun, ε.toFun, ε.invol, ε.invol⟩

/-- **The plain swap**: `(g, x) ↦ (x, g)`. -/
def swap : PairInvolution G where
  toFun p := ⟨(p.1.2, p.1.1), p.2.symm⟩
  invol _ := rfl
  equivariant _ _ := rfl

/-- The inversion of both members: `(g, x) ↦ (g⁻¹, x⁻¹)`. -/
def invert : PairInvolution G where
  toFun p := ⟨(p.1.1⁻¹, p.1.2⁻¹), by rw [← mul_inv_rev, ← mul_inv_rev, p.2]⟩
  invol _ := Subtype.ext (Prod.ext (inv_inv _) (inv_inv _))
  equivariant h p := by
    apply Subtype.ext
    apply Prod.ext
    · change (h * p.1.1 * h⁻¹)⁻¹ = h * p.1.1⁻¹ * h⁻¹
      group
    · change (h * p.1.2 * h⁻¹)⁻¹ = h * p.1.2⁻¹ * h⁻¹
      group

/-- **The exchange of Lusztig**: `(g, x) ↦ (x⁻¹, g⁻¹)`. -/
def exchange : PairInvolution G where
  toFun p := ⟨(p.1.2⁻¹, p.1.1⁻¹), by rw [← mul_inv_rev, ← mul_inv_rev, p.2]⟩
  invol _ := Subtype.ext (Prod.ext (inv_inv _) (inv_inv _))
  equivariant h p := by
    apply Subtype.ext
    apply Prod.ext
    · change (h * p.1.2 * h⁻¹)⁻¹ = h * p.1.2⁻¹ * h⁻¹
      group
    · change (h * p.1.1 * h⁻¹)⁻¹ = h * p.1.1⁻¹ * h⁻¹
      group

/-- The exchange is the swap after the inversion. -/
theorem exchange_toFun (p : CommPair G) :
    (exchange : PairInvolution G).toFun p = swap.toFun (invert.toFun p) := rfl

/-- The map of the sectors induced by an involution of the pairs. -/
def onSector (ε : PairInvolution G) : Sector G → Sector G :=
  Quotient.map' ε.toFun (by
    intro p q hpq
    obtain ⟨h, rfl⟩ := hpq
    exact ⟨h, (ε.equivariant h q).symm⟩)

theorem onSector_mk (ε : PairInvolution G) (p : CommPair G) :
    ε.onSector (Quotient.mk'' p) = Quotient.mk'' (ε.toFun p) := rfl

theorem exchange_onSector (o : Sector G) :
    (exchange : PairInvolution G).onSector o = swap.onSector (invert.onSector o) := by
  induction o using Quotient.inductionOn' with
  | h p => rfl

/-- The identity, as an involution of the pairs. -/
def refl : PairInvolution G := ⟨id, fun _ => rfl, fun _ _ => rfl⟩

theorem refl_onSector (o : Sector G) : (refl : PairInvolution G).onSector o = o := by
  induction o using Quotient.inductionOn' with
  | h p => rfl

end PairInvolution

/-! ## Part 2. The Fourier transform on the functions constant on the sectors -/

section Fourier

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The functions on the commuting pairs, with the counting form. -/
abbrev PairSpace (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Type _ :=
  EuclideanSpace ℂ (CommPair G)

/-- Composition with an involution of the pairs, a linear isometry. -/
noncomputable def pull (ε : PairInvolution G) : PairSpace G ≃ₗᵢ[ℂ] PairSpace G :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ε.toEquiv

theorem pull_apply (ε : PairInvolution G) (f : PairSpace G) (p : CommPair G) :
    pull ε f p = f (ε.toFun p) := by
  simp [pull, LinearIsometryEquiv.piLpCongrLeft_apply, PairInvolution.toEquiv]

/-- The functions constant on the orbits of simultaneous conjugation. -/
def invariantSubmodule (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Submodule ℂ (PairSpace G) where
  carrier := {f | ∀ (h : G) (p : CommPair G), f (h • p) = f p}
  add_mem' := by
    intro f g hf hg h p
    simp [hf h p, hg h p]
  zero_mem' := by
    intro h p
    simp
  smul_mem' := by
    intro c f hf h p
    simp [hf h p]

theorem pull_mem (ε : PairInvolution G) {f : PairSpace G} (hf : f ∈ invariantSubmodule G) :
    pull ε f ∈ invariantSubmodule G := by
  intro h p
  rw [pull_apply, pull_apply, ε.equivariant, hf]

/-- **The Fourier transform of the group along an involution of the pairs**: the composition with
the involution, on the functions constant on the sectors. At `PairInvolution.exchange` it is the
transform of Lusztig. -/
noncomputable def fourier (ε : PairInvolution G) :
    invariantSubmodule G →ₗ[ℂ] invariantSubmodule G :=
  (pull ε).toLinearEquiv.toLinearMap.restrict (fun _ hf => pull_mem ε hf)

theorem fourier_coe (ε : PairInvolution G) (f : invariantSubmodule G) :
    (fourier ε f : PairSpace G) = pull ε (f : PairSpace G) :=
  rfl

/-- **The Fourier transform is an involution.** -/
theorem fourier_fourier (ε : PairInvolution G) (f : invariantSubmodule G) :
    fourier ε (fourier ε f) = f := by
  apply Subtype.ext
  rw [fourier_coe, fourier_coe]
  ext p
  rw [pull_apply, pull_apply, ε.invol]

theorem fourier_comp_fourier (ε : PairInvolution G) :
    fourier ε ∘ₗ fourier ε = LinearMap.id :=
  LinearMap.ext (fourier_fourier ε)

/-- **The Fourier transform is self-adjoint** for the counting form. -/
theorem fourier_inner (ε : PairInvolution G) (f g : invariantSubmodule G) :
    ⟪(fourier ε f : PairSpace G), (g : PairSpace G)⟫_ℂ =
      ⟪(f : PairSpace G), (fourier ε g : PairSpace G)⟫_ℂ := by
  rw [fourier_coe, fourier_coe]
  have h := (pull ε).inner_map_map (pull ε (f : PairSpace G)) (g : PairSpace G)
  rw [← h]
  congr 1
  ext p
  rw [pull_apply, pull_apply, ε.invol]

/-- **The Fourier transform is an isometry.** -/
theorem norm_fourier (ε : PairInvolution G) (f : invariantSubmodule G) :
    ‖(fourier ε f : PairSpace G)‖ = ‖(f : PairSpace G)‖ := by
  rw [fourier_coe, LinearIsometryEquiv.norm_map]

/-- The entries of the matrix of the Fourier transform in an orthonormal basis. -/
theorem fourier_matrix_apply (ε : PairInvolution G) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (invariantSubmodule G)) (i j : ι) :
    LinearMap.toMatrix b.toBasis b.toBasis (fourier ε) i j =
      ⟪((b i : invariantSubmodule G) : PairSpace G), (fourier ε (b j) : PairSpace G)⟫_ℂ := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    Submodule.coe_inner]

/-- **In every orthonormal basis the matrix of the Fourier transform is Hermitian and its square
is one.** -/
theorem fourier_matrix (ε : PairInvolution G) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (invariantSubmodule G)) :
    (LinearMap.toMatrix b.toBasis b.toBasis (fourier ε)).conjTranspose =
        LinearMap.toMatrix b.toBasis b.toBasis (fourier ε) ∧
      LinearMap.toMatrix b.toBasis b.toBasis (fourier ε) *
        LinearMap.toMatrix b.toBasis b.toBasis (fourier ε) = 1 := by
  constructor
  · ext i j
    rw [Matrix.conjTranspose_apply, fourier_matrix_apply, fourier_matrix_apply,
      ← starRingEnd_apply, inner_conj_symm, fourier_inner]
  · rw [← LinearMap.toMatrix_comp, fourier_comp_fourier, LinearMap.toMatrix_id]

/-! ## Part 3. The functions constant on the sectors are the functions on the sectors -/

/-- The functions on the pairs that are constant on the sectors, as the functions on the
sectors. -/
noncomputable def invariantEquiv : invariantSubmodule G ≃ₗ[ℂ] (Sector G → ℂ) where
  toFun f := fun o => Quotient.liftOn' o (fun p => (f : PairSpace G) p) (by
    intro p q hpq
    obtain ⟨h, rfl⟩ := hpq
    exact f.2 h q)
  map_add' f g := by
    funext o
    induction o using Quotient.inductionOn' with
    | h p => rfl
  map_smul' c f := by
    funext o
    induction o using Quotient.inductionOn' with
    | h p => rfl
  invFun φ := ⟨WithLp.toLp 2 (fun p => φ (Quotient.mk'' p)), by
    intro h p
    change φ (Quotient.mk'' (h • p)) = φ (Quotient.mk'' p)
    congr 1
    exact Quotient.sound' ⟨h, rfl⟩⟩
  left_inv f := by
    apply Subtype.ext
    ext p
    rfl
  right_inv φ := by
    funext o
    induction o using Quotient.inductionOn' with
    | h p => rfl

theorem invariantEquiv_apply_mk (f : invariantSubmodule G) (p : CommPair G) :
    invariantEquiv f (Quotient.mk'' p) = (f : PairSpace G) p := rfl

/-- **The dimension of the space of the Fourier transform is the number of the sectors.** -/
theorem finrank_invariantSubmodule :
    Module.finrank ℂ (invariantSubmodule G) = Nat.card (Sector G) := by
  classical
  have : Fintype (Sector G) := Fintype.ofFinite _
  rw [LinearEquiv.finrank_eq (invariantEquiv (G := G)), Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- The Fourier transform, read on the functions on the sectors, is the composition with the map
of the sectors. -/
theorem invariantEquiv_fourier (ε : PairInvolution G) (f : invariantSubmodule G) (o : Sector G) :
    invariantEquiv (fourier ε f) o = invariantEquiv f (ε.onSector o) := by
  induction o using Quotient.inductionOn' with
  | h p =>
    rw [invariantEquiv_apply_mk, PairInvolution.onSector_mk, invariantEquiv_apply_mk, fourier_coe,
      pull_apply]

/-- **THE TRACE OF THE FOURIER TRANSFORM IS THE NUMBER OF THE SECTORS IT FIXES.** -/
theorem trace_fourier (ε : PairInvolution G) :
    LinearMap.trace ℂ (invariantSubmodule G) (fourier ε) =
      (Nat.card {o : Sector G // ε.onSector o = o} : ℂ) := by
  classical
  have : Fintype (Sector G) := Fintype.ofFinite _
  have hconj : (invariantEquiv (G := G)).conj (fourier ε) =
      LinearMap.funLeft ℂ ℂ ε.onSector := by
    apply LinearMap.ext
    intro φ
    funext o
    rw [LinearEquiv.conj_apply_apply, invariantEquiv_fourier, LinearEquiv.apply_symm_apply]
    rfl
  rw [← LinearMap.trace_conj' (fourier ε) (invariantEquiv (G := G)), hconj,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Sector G)), Matrix.trace]
  have hd : ∀ o : Sector G,
      Matrix.diag (LinearMap.toMatrix (Pi.basisFun ℂ (Sector G)) (Pi.basisFun ℂ (Sector G))
        (LinearMap.funLeft ℂ ℂ ε.onSector)) o = if ε.onSector o = o then 1 else 0 := by
    intro o
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
      LinearMap.funLeft_apply, Pi.single_apply]
  rw [Finset.sum_congr rfl fun o _ => hd o, Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end Fourier

/-! ## Part 4. The counts: the sectors by the commuting triples, the fixed sectors by the twisted
triples -/

section Counts

variable {G : Type*} [Group G]

/-- **The twisted lemma that is not Burnside's.** For a map `e` of a finite set that commutes with
the action of a finite group, the number of the orbits fixed by `e`, times the order of the group,
is the number of the pairs `(h, x)` with `h • x = e x`. At `e = id` it is the lemma that is not
Burnside's. -/
theorem card_fixedOrbits_mul_card {X : Type*} [MulAction G X] [Finite G] [Finite X] (e : X → X)
    (he : ∀ (h : G) (x : X), e (h • x) = h • e x) :
    Nat.card {o : MulAction.orbitRel.Quotient G X //
        Quotient.map' e (fun a b (hab : (MulAction.orbitRel G X).r a b) =>
          (show (MulAction.orbitRel G X).r (e a) (e b) by
            obtain ⟨h, rfl⟩ := hab
            exact ⟨h, (he h b).symm⟩)) o = o} * Nat.card G =
      Nat.card {t : G × X // t.1 • t.2 = e t.2} := by
  classical
  have : Fintype G := Fintype.ofFinite _
  have : Fintype X := Fintype.ofFinite _
  have : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  set ebar : MulAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient G X :=
    Quotient.map' e (fun a b (hab : (MulAction.orbitRel G X).r a b) =>
      (show (MulAction.orbitRel G X).r (e a) (e b) by
        obtain ⟨h, rfl⟩ := hab
        exact ⟨h, (he h b).symm⟩)) with hebar
  -- the pairs, fibred over the points
  have hsigma : Nat.card {t : G × X // t.1 • t.2 = e t.2} =
      ∑ x : X, Nat.card {h : G // h • x = e x} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr
      { toFun := fun t => ⟨t.1.2, t.1.1, t.2⟩
        invFun := fun s => ⟨(s.2.1, s.1), s.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  -- a fibre is a coset of the stabiliser, or empty
  have hfibre : ∀ x : X, Nat.card {h : G // h • x = e x} =
      if ebar (Quotient.mk'' x) = Quotient.mk'' x then Nat.card (MulAction.stabilizer G x)
      else 0 := by
    intro x
    by_cases hx : ebar (Quotient.mk'' x) = Quotient.mk'' x
    · simp only [hx, ↓reduceIte]
      have hx' : (MulAction.orbitRel G X).r (e x) x := Quotient.exact' hx
      obtain ⟨h₀, hh₀'⟩ := hx'
      have hh₀ : h₀ • x = e x := hh₀'
      exact Nat.card_congr
        { toFun := fun h => ⟨h₀⁻¹ * h.1, by
            change (h₀⁻¹ * h.1) • x = x
            rw [mul_smul, h.2, ← hh₀, inv_smul_smul]⟩
          invFun := fun s => ⟨h₀ * s.1, by
            rw [mul_smul, s.2, hh₀]⟩
          left_inv := fun h => Subtype.ext (by simp)
          right_inv := fun s => Subtype.ext (by simp) }
    · simp only [hx, ↓reduceIte]
      have : IsEmpty {h : G // h • x = e x} := by
        constructor
        rintro ⟨h, hh⟩
        apply hx
        exact Quotient.sound' ⟨h, hh⟩
      exact Nat.card_of_isEmpty
  rw [hsigma, Finset.sum_congr rfl fun x _ => hfibre x,
    ← Equiv.sum_comp (MulAction.selfEquivSigmaOrbits G X).symm, Fintype.sum_sigma]
  -- on an orbit the summand is constant, and the orbit times the stabiliser is the group
  have horbit : ∀ ω : MulAction.orbitRel.Quotient G X,
      (∑ b : MulAction.orbit G ω.out,
        if ebar (Quotient.mk'' ((MulAction.selfEquivSigmaOrbits G X).symm ⟨ω, b⟩)) =
            Quotient.mk'' ((MulAction.selfEquivSigmaOrbits G X).symm ⟨ω, b⟩)
          then Nat.card (MulAction.stabilizer G ((MulAction.selfEquivSigmaOrbits G X).symm ⟨ω, b⟩))
          else 0) = if ebar ω = ω then Nat.card G else 0 := by
    intro ω
    have hb : ∀ b : MulAction.orbit G ω.out,
        ((MulAction.selfEquivSigmaOrbits G X).symm ⟨ω, b⟩ : X) = b.1 := fun _ => rfl
    have hmk : ∀ b : MulAction.orbit G ω.out,
        (Quotient.mk'' b.1 : MulAction.orbitRel.Quotient G X) = ω := by
      intro b
      exact (Quotient.sound' b.2).trans (Quotient.out_eq' ω)
    have hstab : ∀ b : MulAction.orbit G ω.out,
        Nat.card (MulAction.stabilizer G b.1) = Nat.card (MulAction.stabilizer G ω.out) := by
      intro b
      exact Nat.card_congr (MulAction.stabilizerEquivStabilizerOfOrbitRel
        (show MulAction.orbitRel G X b.1 ω.out from b.2)).toEquiv
    simp only [hb, hmk, hstab]
    by_cases hω : ebar ω = ω
    · simp only [hω, ↓reduceIte, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [← Nat.card_eq_fintype_card, ← Nat.card_prod]
      exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G ω.out)
    · simp only [hω, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun ω _ => horbit ω, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **The number of the sectors fixed by an involution of the pairs, times the order of the group,
is the number of the pairs carried to their image by a conjugation.** -/
theorem card_fixedSectors_mul_card [Finite G] (ε : PairInvolution G) :
    Nat.card {o : Sector G // ε.onSector o = o} * Nat.card G =
      Nat.card {t : G × CommPair G // t.1 • t.2 = ε.toFun t.2} :=
  card_fixedOrbits_mul_card ε.toFun ε.equivariant

end Counts

section Twist

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The number of the triples `(g, x, h)`: a commuting pair `(g, x)` and an `h` in the relation `R`
with the pair. -/
def relCount (G : Type*) [Group G] [Fintype G] [DecidableEq G] (R : G → G → G → Prop)
    [∀ h g x, Decidable (R h g x)] : ℕ :=
  ∑ g : G, ∑ x : G, if g * x = x * g then (Finset.univ.filter fun h : G => R h g x).card else 0

/-- The pairs carried to their image under an involution by a conjugation are counted by the
relation that says so. -/
theorem card_twisted_rel (ε : PairInvolution G) (R : G → G → G → Prop)
    [∀ h g x, Decidable (R h g x)]
    (hR : ∀ (h : G) (p : CommPair G), h • p = ε.toFun p ↔ R h p.1.1 p.1.2) :
    Nat.card {t : G × CommPair G // t.1 • t.2 = ε.toFun t.2} = relCount G R := by
  classical
  have e : {t : G × CommPair G // t.1 • t.2 = ε.toFun t.2} ≃
      {q : G × G × G // q.1 * q.2.1 = q.2.1 * q.1 ∧ R q.2.2 q.1 q.2.1} :=
    { toFun := fun t => ⟨(t.1.2.1.1, t.1.2.1.2, t.1.1), t.1.2.2, (hR t.1.1 t.1.2).mp t.2⟩
      invFun := fun q => ⟨(q.1.2.2, ⟨(q.1.1, q.1.2.1), q.2.1⟩), (hR _ _).mpr q.2.2⟩
      left_inv := fun t => rfl
      right_inv := fun q => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]
  unfold relCount
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hgx : g * x = x * g
  · simp only [hgx, true_and, ↓reduceIte, Finset.card_filter]
  · simp [hgx]

/-- The relation of a conjugation that fixes a pair. -/
abbrev RelRefl (h g x : G) : Prop := h * g = g * h ∧ h * x = x * h

/-- The relation of a conjugation that swaps a pair. -/
abbrev RelSwap (h g x : G) : Prop := h * g = x * h ∧ h * x = g * h

/-- The relation of a conjugation that inverts both members of a pair. -/
abbrev RelInvert (h g x : G) : Prop := g * (h * g) = h ∧ x * (h * x) = h

/-- The relation of a conjugation that carries a pair to its exchange. -/
abbrev RelExchange (h g x : G) : Prop := x * (h * g) = h ∧ g * (h * x) = h

omit [Fintype G] [DecidableEq G] in
theorem conj_eq_iff (h a b : G) : h * a * h⁻¹ = b ↔ h * a = b * h := mul_inv_eq_iff_eq_mul

omit [Fintype G] [DecidableEq G] in
theorem conj_eq_inv_iff (h a b : G) : h * a * h⁻¹ = b⁻¹ ↔ b * (h * a) = h := by
  rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]

omit [Fintype G] [DecidableEq G] in
theorem smul_eq_iff (h : G) (p q : CommPair G) :
    h • p = q ↔ h * p.1.1 * h⁻¹ = q.1.1 ∧ h * p.1.2 * h⁻¹ = q.1.2 := by
  constructor
  · intro e
    exact ⟨congrArg (fun r : CommPair G => r.1.1) e, congrArg (fun r : CommPair G => r.1.2) e⟩
  · rintro ⟨e1, e2⟩
    exact Subtype.ext (Prod.ext e1 e2)

omit [Fintype G] [DecidableEq G] in
theorem rel_refl (h : G) (p : CommPair G) :
    h • p = PairInvolution.refl.toFun p ↔ RelRefl h p.1.1 p.1.2 := by
  rw [smul_eq_iff, conj_eq_iff, conj_eq_iff]
  rfl

omit [Fintype G] [DecidableEq G] in
theorem rel_swap (h : G) (p : CommPair G) :
    h • p = PairInvolution.swap.toFun p ↔ RelSwap h p.1.1 p.1.2 := by
  rw [smul_eq_iff, conj_eq_iff, conj_eq_iff]
  rfl

omit [Fintype G] [DecidableEq G] in
theorem rel_invert (h : G) (p : CommPair G) :
    h • p = PairInvolution.invert.toFun p ↔ RelInvert h p.1.1 p.1.2 := by
  rw [smul_eq_iff]
  change h * p.1.1 * h⁻¹ = p.1.1⁻¹ ∧ h * p.1.2 * h⁻¹ = p.1.2⁻¹ ↔ _
  rw [conj_eq_inv_iff, conj_eq_inv_iff]

omit [Fintype G] [DecidableEq G] in
theorem rel_exchange (h : G) (p : CommPair G) :
    h • p = PairInvolution.exchange.toFun p ↔ RelExchange h p.1.1 p.1.2 := by
  rw [smul_eq_iff]
  change h * p.1.1 * h⁻¹ = p.1.2⁻¹ ∧ h * p.1.2 * h⁻¹ = p.1.1⁻¹ ↔ _
  rw [conj_eq_inv_iff, conj_eq_inv_iff]

/-- The number of the fixed sectors from the count of a relation. -/
theorem card_fixedSectors_of_relCount (ε : PairInvolution G) (R : G → G → G → Prop)
    [∀ h g x, Decidable (R h g x)]
    (hR : ∀ (h : G) (p : CommPair G), h • p = ε.toFun p ↔ R h p.1.1 p.1.2) {n k : ℕ}
    (hG : Fintype.card G = n) (hn : 0 < n) (hT : relCount G R = k * n) :
    Nat.card {o : Sector G // ε.onSector o = o} = k := by
  have h := card_fixedSectors_mul_card ε
  rw [card_twisted_rel ε R hR, hT, Nat.card_eq_fintype_card (α := G), hG] at h
  exact Nat.eq_of_mul_eq_mul_right hn h

/-- The number of the sectors from the count of the commuting triples. -/
theorem card_sectors_of_relCount {n k : ℕ} (hG : Fintype.card G = n) (hn : 0 < n)
    (hT : relCount G (RelRefl (G := G)) = k * n) : Nat.card (Sector G) = k := by
  rw [← card_fixedSectors_of_relCount PairInvolution.refl _ rel_refl hG hn hT]
  exact Nat.card_congr
    { toFun := fun o => ⟨o, PairInvolution.refl_onSector o⟩
      invFun := fun o => o.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Two involutions with the same map of the sectors have the same Fourier transform. -/
theorem fourier_congr {ε ε' : PairInvolution G} (h : ∀ o, ε.onSector o = ε'.onSector o) :
    fourier ε = fourier ε' := by
  apply LinearMap.ext
  intro f
  apply (invariantEquiv (G := G)).injective
  funext o
  rw [invariantEquiv_fourier, invariantEquiv_fourier, h]

/-- **Where the inversion fixes every sector, the transform of Lusztig is the plain swap.** -/
theorem fourier_exchange_eq_swap
    (h : Nat.card {o : Sector G // (PairInvolution.invert : PairInvolution G).onSector o = o} =
      Nat.card (Sector G)) :
    fourier (PairInvolution.exchange : PairInvolution G) = fourier PairInvolution.swap := by
  classical
  have : Fintype (Sector G) := Fintype.ofFinite _
  apply fourier_congr
  intro o
  rw [PairInvolution.exchange_onSector]
  congr 1
  by_contra hne
  have hlt := Fintype.card_subtype_lt
    (p := fun o : Sector G => (PairInvolution.invert : PairInvolution G).onSector o = o) hne
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  omega

/-- The number of the pairs `(h, g)` such that `g` commutes with its conjugate by `h`, and the
conjugate by `h` of that conjugate is `g` again. -/
def pairCount (G : Type*) [Group G] [Fintype G] [DecidableEq G] : ℕ :=
  ∑ h : G, ∑ g : G,
    if g * (h * g * h⁻¹) = h * g * h⁻¹ * g ∧ h * (h * g * h⁻¹) * h⁻¹ = g then 1 else 0

theorem card_pairSubtype :
    Nat.card {q : G × G // q.2 * (q.1 * q.2 * q.1⁻¹) = q.1 * q.2 * q.1⁻¹ * q.2 ∧
      q.1 * (q.1 * q.2 * q.1⁻¹) * q.1⁻¹ = q.2} = pairCount G := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  rfl

/-- **The pairs carried to their swap by a conjugation** are counted by `pairCount`: the second
member of the pair is the conjugate of the first. -/
theorem card_twisted_swap :
    Nat.card {t : G × CommPair G // t.1 • t.2 = PairInvolution.swap.toFun t.2} = pairCount G := by
  rw [← card_pairSubtype]
  refine Nat.card_congr
    { toFun := fun t => ⟨(t.1.1, t.1.2.1.1), ?_⟩
      invFun := fun q => ⟨(q.1.1, ⟨(q.1.2, q.1.1 * q.1.2 * q.1.1⁻¹), q.2.1⟩), ?_⟩
      left_inv := ?_
      right_inv := fun q => rfl }
  · have h1 : t.1.1 * t.1.2.1.1 * t.1.1⁻¹ = t.1.2.1.2 :=
      congrArg (fun q : CommPair G => q.1.1) t.2
    have h2 : t.1.1 * t.1.2.1.2 * t.1.1⁻¹ = t.1.2.1.1 :=
      congrArg (fun q : CommPair G => q.1.2) t.2
    exact ⟨by rw [h1]; exact t.1.2.2, by rw [h1]; exact h2⟩
  · apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact q.2.2
  · intro t
    have h1 : t.1.1 * t.1.2.1.1 * t.1.1⁻¹ = t.1.2.1.2 :=
      congrArg (fun q : CommPair G => q.1.1) t.2
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact h1

/-- **The pairs carried to their exchange by a conjugation** are counted by `pairCount` too: the
second member of the pair is the inverse of the conjugate of the first. -/
theorem card_twisted_exchange :
    Nat.card {t : G × CommPair G // t.1 • t.2 = PairInvolution.exchange.toFun t.2} =
      pairCount G := by
  rw [← card_pairSubtype]
  refine Nat.card_congr
    { toFun := fun t => ⟨(t.1.1, t.1.2.1.1), ?_⟩
      invFun := fun q => ⟨(q.1.1, ⟨(q.1.2, (q.1.1 * q.1.2 * q.1.1⁻¹)⁻¹), ?_⟩), ?_⟩
      left_inv := ?_
      right_inv := fun q => rfl }
  · have h1 : t.1.1 * t.1.2.1.1 * t.1.1⁻¹ = t.1.2.1.2⁻¹ :=
      congrArg (fun q : CommPair G => q.1.1) t.2
    have h2 : t.1.1 * t.1.2.1.2 * t.1.1⁻¹ = t.1.2.1.1⁻¹ :=
      congrArg (fun q : CommPair G => q.1.2) t.2
    have hc : Commute t.1.2.1.1 t.1.2.1.2 := t.1.2.2
    refine ⟨by rw [h1]; exact hc.inv_right, ?_⟩
    rw [h1]
    have h3 : ∀ a X : G, a * X⁻¹ * a⁻¹ = (a * X * a⁻¹)⁻¹ := fun a X => by
      simp [mul_assoc]
    rw [h3, h2, inv_inv]
  · have hc : Commute q.1.2 (q.1.1 * q.1.2 * q.1.1⁻¹) := q.2.1
    exact hc.inv_right
  · apply Subtype.ext
    apply Prod.ext
    · change q.1.1 * q.1.2 * q.1.1⁻¹ = ((q.1.1 * q.1.2 * q.1.1⁻¹)⁻¹)⁻¹
      rw [inv_inv]
    · change q.1.1 * (q.1.1 * q.1.2 * q.1.1⁻¹)⁻¹ * q.1.1⁻¹ = q.1.2⁻¹
      have h3 : ∀ a X : G, a * X⁻¹ * a⁻¹ = (a * X * a⁻¹)⁻¹ := fun a X => by
        simp [mul_assoc]
      rw [h3, q.2.2]
  · intro t
    have h1 : t.1.1 * t.1.2.1.1 * t.1.1⁻¹ = t.1.2.1.2⁻¹ :=
      congrArg (fun q : CommPair G => q.1.1) t.2
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · change (t.1.1 * t.1.2.1.1 * t.1.1⁻¹)⁻¹ = t.1.2.1.2
        rw [h1, inv_inv]

/-- **THE SWAP AND THE EXCHANGE OF LUSZTIG FIX THE SAME NUMBER OF SECTORS**, in every finite
group. -/
theorem card_fixed_swap_eq_exchange {G : Type*} [Group G] [Finite G] :
    Nat.card {o : Sector G // PairInvolution.swap.onSector o = o} =
      Nat.card {o : Sector G // PairInvolution.exchange.onSector o = o} := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have h1 := card_fixedSectors_mul_card (PairInvolution.swap : PairInvolution G)
  have h2 := card_fixedSectors_mul_card (PairInvolution.exchange : PairInvolution G)
  rw [card_twisted_swap] at h1
  rw [card_twisted_exchange, ← h1] at h2
  exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h2).symm

/-- **The two Fourier transforms have the same trace**, in every finite group. -/
theorem trace_fourier_swap_eq_exchange :
    LinearMap.trace ℂ (invariantSubmodule G) (fourier PairInvolution.swap) =
      LinearMap.trace ℂ (invariantSubmodule G) (fourier PairInvolution.exchange) := by
  rw [trace_fourier, trace_fourier, card_fixed_swap_eq_exchange]

end Twist

/-! ### The code of a permutation: the counts in the arithmetic of the naturals

The kernel decides a count over `Equiv.Perm (Fin 5)` slowly, and a count over natural numbers
fast. A permutation of `Fin n` is coded by the number whose digits in base `n` are its values; the
composition of two permutations is an operation on the codes, and a count of a relation written
with the product alone is the same count over the codes. -/

section PermCode

/-- The `i`-th digit of `m` in base `n`. -/
def digit (n m i : ℕ) : ℕ := m / n ^ i % n

theorem digit_zero (n m : ℕ) : digit n m 0 = m % n := by simp [digit]

theorem digit_succ (n m i : ℕ) : digit n m (i + 1) = digit n (m / n) i := by
  unfold digit
  rw [pow_succ', Nat.div_div_eq_div_mul]

/-- The number of the digits `a 0, …, a (k - 1)` in base `n`. -/
def ofDigits (n : ℕ) (a : ℕ → ℕ) (k : ℕ) : ℕ := ∑ j ∈ range k, a j * n ^ j

theorem ofDigits_succ' (n : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    ofDigits n a (k + 1) = a 0 + n * ofDigits n (fun j => a (j + 1)) k := by
  unfold ofDigits
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring

theorem ofDigits_congr (n : ℕ) (a b : ℕ → ℕ) (k : ℕ) (h : ∀ j, j < k → a j = b j) :
    ofDigits n a k = ofDigits n b k :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]

theorem ofDigits_lt (n : ℕ) (a : ℕ → ℕ) (k : ℕ) (ha : ∀ j, j < k → a j < n) :
    ofDigits n a k < n ^ k := by
  induction k generalizing a with
  | zero => simp [ofDigits]
  | succ k ih =>
    rw [ofDigits_succ']
    have h0 := ha 0 (Nat.succ_pos k)
    have h1 := ih (fun j => a (j + 1)) (fun j hj => ha (j + 1) (Nat.succ_lt_succ hj))
    calc a 0 + n * ofDigits n (fun j => a (j + 1)) k
        < n + n * ofDigits n (fun j => a (j + 1)) k := by omega
      _ = n * (ofDigits n (fun j => a (j + 1)) k + 1) := by ring
      _ ≤ n * n ^ k := Nat.mul_le_mul_left n h1
      _ = n ^ (k + 1) := by rw [pow_succ']

theorem digit_ofDigits (n : ℕ) (a : ℕ → ℕ) (k : ℕ) (ha : ∀ j, j < k → a j < n) (i : ℕ)
    (hi : i < k) : digit n (ofDigits n a k) i = a i := by
  induction k generalizing a i with
  | zero => omega
  | succ k ih =>
    have h0 := ha 0 (Nat.succ_pos k)
    have hn : 0 < n := by omega
    rw [ofDigits_succ']
    cases i with
    | zero => rw [digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [digit_succ]
      have hdiv : (a 0 + n * ofDigits n (fun j => a (j + 1)) k) / n =
          ofDigits n (fun j => a (j + 1)) k := by
        rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h0, zero_add]
      rw [hdiv]
      exact ih (fun j => a (j + 1)) (fun j hj => ha (j + 1) (Nat.succ_lt_succ hj)) i
        (Nat.lt_of_succ_lt_succ hi)

theorem ofDigits_digit (n k m : ℕ) (hn : 0 < n) (hm : m < n ^ k) :
    ofDigits n (digit n m) k = m := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hm
    rw [ofDigits, Finset.sum_range_zero]
    exact hm.symm
  | succ k ih =>
    rw [ofDigits_succ']
    have hdiv : m / n < n ^ k := by
      rw [Nat.div_lt_iff_lt_mul hn, ← pow_succ]
      exact hm
    have h := ih (m / n) hdiv
    have hshift : (fun j => digit n m (j + 1)) = digit n (m / n) := by
      funext j
      exact digit_succ n m j
    rw [hshift, h, digit_zero]
    exact Nat.mod_add_div m n

variable {n : ℕ}

/-- The values of a function on `Fin n`, as a function of the naturals. -/
def vals (f : Fin n → Fin n) (j : ℕ) : ℕ := if h : j < n then (f ⟨j, h⟩ : ℕ) else 0

theorem vals_of_lt (f : Fin n → Fin n) (j : ℕ) (hj : j < n) : vals f j = (f ⟨j, hj⟩ : ℕ) := by
  simp [vals, hj]

theorem vals_lt (f : Fin n → Fin n) (j : ℕ) (hj : j < n) : vals f j < n := by
  rw [vals_of_lt f j hj]
  exact (f ⟨j, hj⟩).2

/-- The code of a function on `Fin n`: its values, as the digits of a number in base `n`. -/
def code (f : Fin n → Fin n) : ℕ := ofDigits n (vals f) n

theorem digit_code (f : Fin n → Fin n) (i : Fin n) : digit n (code f) i = (f i : ℕ) := by
  rw [code, digit_ofDigits n (vals f) n (fun j hj => vals_lt f j hj) i i.2, vals_of_lt f i i.2]

theorem code_lt (f : Fin n → Fin n) : code f < n ^ n :=
  ofDigits_lt n (vals f) n (fun j hj => vals_lt f j hj)

theorem code_injective : Function.Injective (code : (Fin n → Fin n) → ℕ) := by
  intro f g h
  funext i
  apply Fin.ext
  rw [← digit_code f i, ← digit_code g i, h]

/-- The code of the composite of two functions, from their codes. -/
def mulCode (n a b : ℕ) : ℕ := ofDigits n (fun i => digit n a (digit n b i)) n

theorem code_comp (f g : Fin n → Fin n) : code (f ∘ g) = mulCode n (code f) (code g) := by
  unfold mulCode
  rw [code]
  refine ofDigits_congr n _ _ n fun j hj => ?_
  rw [vals_of_lt (f ∘ g) j hj]
  have h1 : digit n (code g) j = (g ⟨j, hj⟩ : ℕ) := digit_code g ⟨j, hj⟩
  rw [h1, digit_code f (g ⟨j, hj⟩)]
  rfl

/-- The code of a permutation. -/
def pcode (σ : Equiv.Perm (Fin n)) : ℕ := code (σ : Fin n → Fin n)

theorem pcode_mul (σ τ : Equiv.Perm (Fin n)) : pcode (σ * τ) = mulCode n (pcode σ) (pcode τ) := by
  unfold pcode
  rw [Equiv.Perm.coe_mul, code_comp]

theorem pcode_injective : Function.Injective (pcode : Equiv.Perm (Fin n) → ℕ) := by
  intro σ τ h
  exact DFunLike.coe_injective (code_injective h)

theorem pcode_inj {σ τ : Equiv.Perm (Fin n)} : pcode σ = pcode τ ↔ σ = τ :=
  pcode_injective.eq_iff

/-- The codes of the permutations: the numbers below `n ^ n` whose `n` digits are distinct. -/
def permCodes (n : ℕ) : Finset ℕ :=
  (range (n ^ n)).filter fun m => ((List.range n).map (digit n m)).Nodup

theorem image_pcode (n : ℕ) :
    (univ : Finset (Equiv.Perm (Fin n))).image pcode = permCodes n := by
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and, permCodes, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨code_lt _, (List.nodup_range).map_on ?_⟩
    intro i hi j hj h
    have hi' : i < n := List.mem_range.mp hi
    have hj' : j < n := List.mem_range.mp hj
    have h1 := digit_code (σ : Fin n → Fin n) ⟨i, hi'⟩
    have h2 := digit_code (σ : Fin n → Fin n) ⟨j, hj'⟩
    have h3 : σ ⟨i, hi'⟩ = σ ⟨j, hj'⟩ := Fin.ext (by
      rw [← h1, ← h2]
      exact h)
    exact Fin.mk.inj (σ.injective h3)
  · rintro ⟨hm, hnd⟩
    let f : Fin n → Fin n := fun i => ⟨digit n m i, Nat.mod_lt _ (Fin.pos i)⟩
    have hf : Function.Injective f := by
      intro i j h
      have h' : digit n m i = digit n m j := congrArg Fin.val h
      exact Fin.ext (List.inj_on_of_nodup_map hnd (List.mem_range.mpr i.2) (List.mem_range.mpr j.2)
        h')
    refine ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩, ?_⟩
    change code f = m
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp only [pow_zero, Nat.lt_one_iff] at hm
      rw [hm]
      rfl
    · rw [code, ofDigits_congr n (vals f) (digit n m) n fun j hj => vals_of_lt f j hj]
      exact ofDigits_digit n n m hpos hm

/-- A sum over the permutations of a function of the code is the sum over the codes. -/
theorem sum_perm (F : ℕ → ℕ) :
    ∑ σ : Equiv.Perm (Fin n), F (pcode σ) = ∑ m ∈ permCodes n, F m := by
  rw [← image_pcode, Finset.sum_image fun σ _ τ _ h => pcode_injective h]

/-- The number of the permutations whose code has a property is the number of the codes that have
it. -/
theorem card_filter_perm (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => P (pcode σ)).card =
      ((permCodes n).filter P).card := by
  rw [← image_pcode, Finset.filter_image, Finset.card_image_of_injective _ pcode_injective]

/-- The count of the model: over the commuting pairs of codes, the codes in a relation with the
pair. -/
def codeCount (n : ℕ) (R : ℕ → ℕ → ℕ → Prop) [∀ c a b, Decidable (R c a b)] : ℕ :=
  ∑ a ∈ permCodes n, ∑ b ∈ permCodes n,
    if mulCode n a b = mulCode n b a then ((permCodes n).filter fun c => R c a b).card else 0

/-- **The bridge**: a count of a relation over the permutations is the count of its image over the
codes. -/
theorem relCount_perm (R : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop)
    [∀ h g x, Decidable (R h g x)] (R' : ℕ → ℕ → ℕ → Prop) [∀ c a b, Decidable (R' c a b)]
    (hR : ∀ h g x, R h g x ↔ R' (pcode h) (pcode g) (pcode x)) :
    relCount (Equiv.Perm (Fin n)) R = codeCount n R' := by
  unfold relCount codeCount
  rw [← sum_perm (fun a => ∑ b ∈ permCodes n,
    if mulCode n a b = mulCode n b a then ((permCodes n).filter fun c => R' c a b).card else 0)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← sum_perm (fun b => if mulCode n (pcode g) b = mulCode n b (pcode g) then
    ((permCodes n).filter fun c => R' c (pcode g) b).card else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hc : (g * x = x * g) ↔
      (mulCode n (pcode g) (pcode x) = mulCode n (pcode x) (pcode g)) := by
    rw [← pcode_mul, ← pcode_mul, pcode_inj]
  have hcard : (Finset.univ.filter fun h => R h g x).card =
      ((permCodes n).filter fun c => R' c (pcode g) (pcode x)).card := by
    rw [← card_filter_perm (fun c => R' c (pcode g) (pcode x))]
    exact congrArg Finset.card (Finset.filter_congr fun h _ => hR h g x)
  by_cases h : g * x = x * g
  · have h' := hc.mp h
    simp only [h', ↓reduceIte, hcard]
    simp only [h, ↓reduceIte]
  · have h' : ¬ (mulCode n (pcode g) (pcode x) = mulCode n (pcode x) (pcode g)) :=
      fun e => h (hc.mpr e)
    simp only [h, h', ↓reduceIte]

/-- The relations, on the codes. -/
abbrev RelReflC (n c a b : ℕ) : Prop :=
  mulCode n c a = mulCode n a c ∧ mulCode n c b = mulCode n b c

/-- The relation of the exchange, on the codes. -/
abbrev RelExchangeC (n c a b : ℕ) : Prop :=
  mulCode n b (mulCode n c a) = c ∧ mulCode n a (mulCode n c b) = c

/-- The relation of the inversion, on the codes. -/
abbrev RelInvertC (n c a b : ℕ) : Prop :=
  mulCode n a (mulCode n c a) = c ∧ mulCode n b (mulCode n c b) = c

theorem relRefl_code (h g x : Equiv.Perm (Fin n)) :
    RelRefl h g x ↔ RelReflC n (pcode h) (pcode g) (pcode x) := by
  unfold RelRefl RelReflC
  rw [← pcode_mul, ← pcode_mul, ← pcode_mul, ← pcode_mul, pcode_inj, pcode_inj]

theorem relExchange_code (h g x : Equiv.Perm (Fin n)) :
    RelExchange h g x ↔ RelExchangeC n (pcode h) (pcode g) (pcode x) := by
  unfold RelExchange RelExchangeC
  rw [← pcode_mul, ← pcode_mul, ← pcode_mul, ← pcode_mul, pcode_inj, pcode_inj]

theorem relInvert_code (h g x : Equiv.Perm (Fin n)) :
    RelInvert h g x ↔ RelInvertC n (pcode h) (pcode g) (pcode x) := by
  unfold RelInvert RelInvertC
  rw [← pcode_mul, ← pcode_mul, ← pcode_mul, ← pcode_mul, pcode_inj, pcode_inj]

end PermCode

/-! ### The three symmetric groups -/

theorem reflCode_three : codeCount 3 (RelReflC 3) = 8 * 6 := by decide +kernel

theorem reflCode_four : codeCount 4 (RelReflC 4) = 21 * 24 := by decide +kernel

theorem reflCode_five : codeCount 5 (RelReflC 5) = 39 * 120 := by decide +kernel

theorem exchangeCode_three : codeCount 3 (RelExchangeC 3) = 4 * 6 := by decide +kernel

theorem exchangeCode_four : codeCount 4 (RelExchangeC 4) = 9 * 24 := by decide +kernel

theorem exchangeCode_five : codeCount 5 (RelExchangeC 5) = 13 * 120 := by decide +kernel

theorem invertCode_three : codeCount 3 (RelInvertC 3) = 8 * 6 := by decide +kernel

theorem invertCode_four : codeCount 4 (RelInvertC 4) = 21 * 24 := by decide +kernel

theorem invertCode_five : codeCount 5 (RelInvertC 5) = 39 * 120 := by decide +kernel

theorem card_perm_fin (n : ℕ) : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- **The symmetric group on three letters has `8` sectors** (the family of `G₂`). -/
theorem card_sectors_S3 : Nat.card (Sector (Equiv.Perm (Fin 3))) = 8 :=
  card_sectors_of_relCount (card_perm_fin 3) (by decide)
    ((relCount_perm _ _ relRefl_code).trans reflCode_three)

/-- **The symmetric group on four letters has `21` sectors** (the family of `F₄`). -/
theorem card_sectors_S4 : Nat.card (Sector (Equiv.Perm (Fin 4))) = 21 :=
  card_sectors_of_relCount (card_perm_fin 4) (by decide)
    ((relCount_perm _ _ relRefl_code).trans reflCode_four)

/-- **The symmetric group on five letters has `39` sectors** (the family of `E₈`). -/
theorem card_sectors_S5 : Nat.card (Sector (Equiv.Perm (Fin 5))) = 39 :=
  card_sectors_of_relCount (card_perm_fin 5) (by decide)
    ((relCount_perm _ _ relRefl_code).trans reflCode_five)

/-- The Fourier matrix of the symmetric group on three letters is `8 × 8`. -/
theorem finrank_S3 : Module.finrank ℂ (invariantSubmodule (Equiv.Perm (Fin 3))) = 8 := by
  rw [finrank_invariantSubmodule, card_sectors_S3]

/-- The Fourier matrix of the symmetric group on four letters is `21 × 21`. -/
theorem finrank_S4 : Module.finrank ℂ (invariantSubmodule (Equiv.Perm (Fin 4))) = 21 := by
  rw [finrank_invariantSubmodule, card_sectors_S4]

/-- The Fourier matrix of the symmetric group on five letters is `39 × 39`. -/
theorem finrank_S5 : Module.finrank ℂ (invariantSubmodule (Equiv.Perm (Fin 5))) = 39 := by
  rw [finrank_invariantSubmodule, card_sectors_S5]

/-- The exchange fixes `4` of the `8` sectors of the symmetric group on three letters. -/
theorem card_exchangeFixed_S3 :
    Nat.card {o : Sector (Equiv.Perm (Fin 3)) // PairInvolution.exchange.onSector o = o} = 4 :=
  card_fixedSectors_of_relCount PairInvolution.exchange _ rel_exchange (card_perm_fin 3)
    (by decide) ((relCount_perm _ _ relExchange_code).trans exchangeCode_three)

/-- The exchange fixes `9` of the `21` sectors of the symmetric group on four letters. -/
theorem card_exchangeFixed_S4 :
    Nat.card {o : Sector (Equiv.Perm (Fin 4)) // PairInvolution.exchange.onSector o = o} = 9 :=
  card_fixedSectors_of_relCount PairInvolution.exchange _ rel_exchange (card_perm_fin 4)
    (by decide) ((relCount_perm _ _ relExchange_code).trans exchangeCode_four)

/-- The exchange fixes `13` of the `39` sectors of the symmetric group on five letters. -/
theorem card_exchangeFixed_S5 :
    Nat.card {o : Sector (Equiv.Perm (Fin 5)) // PairInvolution.exchange.onSector o = o} = 13 :=
  card_fixedSectors_of_relCount PairInvolution.exchange _ rel_exchange (card_perm_fin 5)
    (by decide) ((relCount_perm _ _ relExchange_code).trans exchangeCode_five)

/-- **The trace of the Fourier matrix of the symmetric group on three letters is `4`.** -/
theorem trace_fourier_S3 :
    LinearMap.trace ℂ _ (fourier (PairInvolution.exchange : PairInvolution (Equiv.Perm (Fin 3)))) =
      4 := by
  rw [trace_fourier, card_exchangeFixed_S3]
  norm_num

/-- **The trace of the Fourier matrix of the symmetric group on four letters is `9`.** -/
theorem trace_fourier_S4 :
    LinearMap.trace ℂ _ (fourier (PairInvolution.exchange : PairInvolution (Equiv.Perm (Fin 4)))) =
      9 := by
  rw [trace_fourier, card_exchangeFixed_S4]
  norm_num

/-- **The trace of the Fourier matrix of the symmetric group on five letters is `13`.** -/
theorem trace_fourier_S5 :
    LinearMap.trace ℂ _ (fourier (PairInvolution.exchange : PairInvolution (Equiv.Perm (Fin 5)))) =
      13 := by
  rw [trace_fourier, card_exchangeFixed_S5]
  norm_num

/-- On the symmetric group on three letters the transform of Lusztig is the plain swap. -/
theorem fourier_exchange_S3 :
    fourier (PairInvolution.exchange : PairInvolution (Equiv.Perm (Fin 3))) =
      fourier PairInvolution.swap :=
  fourier_exchange_eq_swap (by
    rw [card_sectors_S3]
    exact card_fixedSectors_of_relCount PairInvolution.invert _ rel_invert (card_perm_fin 3)
      (by decide) ((relCount_perm _ _ relInvert_code).trans invertCode_three))

/-- On the symmetric group on four letters the transform of Lusztig is the plain swap. -/
theorem fourier_exchange_S4 :
    fourier (PairInvolution.exchange : PairInvolution (Equiv.Perm (Fin 4))) =
      fourier PairInvolution.swap :=
  fourier_exchange_eq_swap (by
    rw [card_sectors_S4]
    exact card_fixedSectors_of_relCount PairInvolution.invert _ rel_invert (card_perm_fin 4)
      (by decide) ((relCount_perm _ _ relInvert_code).trans invertCode_four))

/-- On the symmetric group on five letters the transform of Lusztig is the plain swap. -/
theorem fourier_exchange_S5 :
    fourier (PairInvolution.exchange : PairInvolution (Equiv.Perm (Fin 5))) =
      fourier PairInvolution.swap :=
  fourier_exchange_eq_swap (by
    rw [card_sectors_S5]
    exact card_fixedSectors_of_relCount PairInvolution.invert _ rel_invert (card_perm_fin 5)
      (by decide) ((relCount_perm _ _ relInvert_code).trans invertCode_five))

/-! ## Part 5. The sums of Lusztig are the entries of the exchange -/

/-- A sum against the indicator of a graph is the sum along the graph. -/
theorem sum_mul_sum_ite {α : Type*} [Fintype α] [DecidableEq α] (φ : α → α) (F c : α → ℂ) :
    ∑ g : α, F g * ∑ h : α, (if φ h = g then c h else 0) = ∑ h : α, F (φ h) * c h := by
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_ite_eq]
  simp

section Lusztig

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The function induced from an element `x` and a function `σ` on the group:
`(g, z) ↦ Σ_h [h x h⁻¹ = g] σ (h⁻¹ z h)`. For `σ` a character of the centraliser of `x`, extended
by zero, it is the vector of the pair `(x, σ)`. -/
noncomputable def induced (x : G) (σ : G → ℂ) (g z : G) : ℂ :=
  ∑ h : G, if h * x * h⁻¹ = g then σ (h⁻¹ * z * h) else 0

/-- The induced function is constant on the orbits of simultaneous conjugation. -/
theorem induced_conj (x : G) (σ : G → ℂ) (k g z : G) :
    induced x σ (k * g * k⁻¹) (k * z * k⁻¹) = induced x σ g z := by
  unfold induced
  rw [← Equiv.sum_comp (Equiv.mulLeft k)]
  refine Finset.sum_congr rfl fun h _ => ?_
  have h1 : (k * h * x * (k * h)⁻¹ = k * g * k⁻¹) ↔ (h * x * h⁻¹ = g) := by
    constructor
    · intro e
      have e' : k⁻¹ * (k * h * x * (k * h)⁻¹) * k = k⁻¹ * (k * g * k⁻¹) * k := by rw [e]
      have l : k⁻¹ * (k * h * x * (k * h)⁻¹) * k = h * x * h⁻¹ := by group
      have r : k⁻¹ * (k * g * k⁻¹) * k = g := by group
      rw [l, r] at e'
      exact e'
    · intro e
      rw [← e]
      group
  have h2 : (k * h)⁻¹ * (k * z * k⁻¹) * (k * h) = h⁻¹ * z * h := by group
  simp only [Equiv.coe_mulLeft, h1, h2]

/-- For `σ` carried by the centraliser of `x`, the induced function is carried by the commuting
pairs. -/
theorem induced_eq_zero (x : G) (σ : G → ℂ) (hσ : ∀ w, w * x ≠ x * w → σ w = 0) (g z : G)
    (hgz : g * z ≠ z * g) : induced x σ g z = 0 := by
  unfold induced
  refine Finset.sum_eq_zero fun h _ => ?_
  by_cases hh : h * x * h⁻¹ = g
  · simp only [hh, ↓reduceIte]
    apply hσ
    intro hc
    apply hgz
    rw [← hh]
    calc h * x * h⁻¹ * z = h * (x * (h⁻¹ * z * h)) * h⁻¹ := by group
      _ = h * ((h⁻¹ * z * h) * x) * h⁻¹ := by rw [hc]
      _ = z * (h * x * h⁻¹) := by group
  · simp only [hh, ↓reduceIte]

theorem conj_induced (x : G) (σ : G → ℂ) (g z : G) :
    conj (induced x σ g z) =
      ∑ h : G, if h * x * h⁻¹ = g then conj (σ (h⁻¹ * z * h)) else 0 := by
  unfold induced
  rw [map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [apply_ite conj, map_zero]

/-- **THE SUMS OF LUSZTIG.** The pairing of two induced functions through the exchange
`(g, z) ↦ (z⁻¹, g⁻¹)` is `|G|` times the sum over `u` of `τ (u⁻¹ x⁻¹ u) · conj σ (u y⁻¹ u⁻¹)`. -/
theorem lusztig_pairing (x y : G) (σ τ : G → ℂ) :
    ∑ g : G, ∑ z : G, induced y τ z⁻¹ g⁻¹ * conj (induced x σ g z) =
      (Fintype.card G : ℂ) * ∑ u : G, τ (u⁻¹ * x⁻¹ * u) * conj (σ (u * y⁻¹ * u⁻¹)) := by
  have hA : ∀ g z : G, induced y τ z⁻¹ g⁻¹ =
      ∑ k : G, if (k * y * k⁻¹)⁻¹ = z then τ (k⁻¹ * g⁻¹ * k) else 0 := by
    intro g z
    unfold induced
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : (k * y * k⁻¹ = z⁻¹) ↔ ((k * y * k⁻¹)⁻¹ = z) := by
      constructor
      · intro e
        rw [e, inv_inv]
      · intro e
        rw [← e, inv_inv]
    simp only [hiff]
  calc ∑ g : G, ∑ z : G, induced y τ z⁻¹ g⁻¹ * conj (induced x σ g z)
      = ∑ z : G, ∑ g : G, induced y τ z⁻¹ g⁻¹ *
          ∑ h : G, if h * x * h⁻¹ = g then conj (σ (h⁻¹ * z * h)) else 0 := by
        rw [Finset.sum_comm]
        simp_rw [conj_induced]
    _ = ∑ z : G, ∑ h : G, induced y τ z⁻¹ (h * x * h⁻¹)⁻¹ * conj (σ (h⁻¹ * z * h)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        exact sum_mul_sum_ite (fun h => h * x * h⁻¹) (fun g => induced y τ z⁻¹ g⁻¹)
          (fun h => conj (σ (h⁻¹ * z * h)))
    _ = ∑ h : G, ∑ z : G, conj (σ (h⁻¹ * z * h)) *
          ∑ k : G, if (k * y * k⁻¹)⁻¹ = z then τ (k⁻¹ * (h * x * h⁻¹)⁻¹ * k) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun z _ => ?_
        rw [hA, mul_comm]
    _ = ∑ h : G, ∑ k : G, conj (σ (h⁻¹ * (k * y * k⁻¹)⁻¹ * h)) *
          τ (k⁻¹ * (h * x * h⁻¹)⁻¹ * k) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        exact sum_mul_sum_ite (fun k => (k * y * k⁻¹)⁻¹) (fun z => conj (σ (h⁻¹ * z * h)))
          (fun k => τ (k⁻¹ * (h * x * h⁻¹)⁻¹ * k))
    _ = ∑ _h : G, ∑ u : G, τ (u⁻¹ * x⁻¹ * u) * conj (σ (u * y⁻¹ * u⁻¹)) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Equiv.sum_comp (Equiv.mulLeft h)]
        refine Finset.sum_congr rfl fun u _ => ?_
        have e1 : (h * u)⁻¹ * (h * x * h⁻¹)⁻¹ * (h * u) = u⁻¹ * x⁻¹ * u := by group
        have e2 : h⁻¹ * ((h * u) * y * (h * u)⁻¹)⁻¹ * h = u * y⁻¹ * u⁻¹ := by group
        simp only [Equiv.coe_mulLeft, e1, e2]
        ring
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **THE GRAM FORM OF THE INDUCED FUNCTIONS.** The pairing of two induced functions is `|G|` times
the sum, over the `u` that conjugate `y` to `x`, of the pairing of `σ` with the conjugate of `τ`. -/
theorem induced_gram (x y : G) (σ τ : G → ℂ) :
    ∑ g : G, ∑ z : G, induced y τ g z * conj (induced x σ g z) =
      (Fintype.card G : ℂ) * ∑ u : G, if u * y * u⁻¹ = x then
        ∑ w : G, τ (u⁻¹ * w * u) * conj (σ w) else 0 := by
  calc ∑ g : G, ∑ z : G, induced y τ g z * conj (induced x σ g z)
      = ∑ z : G, ∑ g : G, induced y τ g z *
          ∑ h : G, if h * x * h⁻¹ = g then conj (σ (h⁻¹ * z * h)) else 0 := by
        rw [Finset.sum_comm]
        simp_rw [conj_induced]
    _ = ∑ z : G, ∑ h : G, induced y τ (h * x * h⁻¹) z * conj (σ (h⁻¹ * z * h)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        exact sum_mul_sum_ite (fun h => h * x * h⁻¹) (fun g => induced y τ g z)
          (fun h => conj (σ (h⁻¹ * z * h)))
    _ = ∑ h : G, ∑ w : G, induced y τ (h * x * h⁻¹) (h * w * h⁻¹) * conj (σ w) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Equiv.sum_comp (MulAut.conj h).toEquiv]
        refine Finset.sum_congr rfl fun w _ => ?_
        have e1 : h⁻¹ * (h * w * h⁻¹) * h = w := by group
        simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, e1]
    _ = ∑ _h : G, ∑ w : G, induced y τ x w * conj (σ w) := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun w _ => ?_
        rw [induced_conj]
    _ = (Fintype.card G : ℂ) * ∑ w : G, induced y τ x w * conj (σ w) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by
        congr 1
        unfold induced
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u * y * u⁻¹ = x
        · simp only [hu, ↓reduceIte]
        · simp only [hu, ↓reduceIte, Finset.sum_const_zero]

/-- A sum over the commuting pairs is the sum over all the pairs, for a summand that vanishes off
the commuting pairs. -/
theorem sum_commPair (F : G → G → ℂ) (hF : ∀ g z, g * z ≠ z * g → F g z = 0) :
    ∑ p : CommPair G, F p.1.1 p.1.2 = ∑ g : G, ∑ z : G, F g z := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun q : G × G => q.1 * q.2 = q.2 * q.1)
      (by intro q; simp) (fun q : G × G => F q.1 q.2),
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases hgz : g * z = z * g
  · simp only [hgz, ↓reduceIte]
  · simp only [hgz, ↓reduceIte, hF g z hgz]

/-- The vector of an element and a function: the induced function, on the commuting pairs. -/
noncomputable def inducedVec (x : G) (σ : G → ℂ) : invariantSubmodule G :=
  ⟨WithLp.toLp 2 (fun p : CommPair G => induced x σ p.1.1 p.1.2), fun h p =>
    induced_conj x σ h p.1.1 p.1.2⟩

theorem inducedVec_apply (x : G) (σ : G → ℂ) (p : CommPair G) :
    (inducedVec x σ : PairSpace G) p = induced x σ p.1.1 p.1.2 := rfl

/-- **THE ENTRIES OF THE TRANSFORM OF LUSZTIG ARE THE SUMS OF LUSZTIG.** For `σ` carried by the
centraliser of `x`: the pairing of the vector of `(x, σ)` with the transform of the vector of
`(y, τ)` is `|G| · Σ_u τ (u⁻¹ x⁻¹ u) · conj σ (u y⁻¹ u⁻¹)`. -/
theorem inner_inducedVec_fourier (x y : G) (σ τ : G → ℂ) (hσ : ∀ w, w * x ≠ x * w → σ w = 0) :
    ⟪(inducedVec x σ : PairSpace G),
        (fourier PairInvolution.exchange (inducedVec y τ) : PairSpace G)⟫_ℂ =
      (Fintype.card G : ℂ) * ∑ u : G, τ (u⁻¹ * x⁻¹ * u) * conj (σ (u * y⁻¹ * u⁻¹)) := by
  rw [← lusztig_pairing, fourier_coe, PiLp.inner_apply,
    ← sum_commPair (fun g z => induced y τ z⁻¹ g⁻¹ * conj (induced x σ g z))
      (fun g z hgz => by rw [induced_eq_zero x σ hσ g z hgz, map_zero, mul_zero])]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pull_apply, inducedVec_apply, inducedVec_apply, RCLike.inner_apply]
  rfl

/-- **For characters the sum is the sum of Lusztig word for word**: where `conj σ (w⁻¹) = σ w`,
the pairing is `|G| · Σ_u τ (u⁻¹ x⁻¹ u) · σ (u y u⁻¹)`. -/
theorem inner_inducedVec_fourier_character (x y : G) (σ τ : G → ℂ)
    (hσ : ∀ w, w * x ≠ x * w → σ w = 0) (hc : ∀ w, conj (σ w⁻¹) = σ w) :
    ⟪(inducedVec x σ : PairSpace G),
        (fourier PairInvolution.exchange (inducedVec y τ) : PairSpace G)⟫_ℂ =
      (Fintype.card G : ℂ) * ∑ u : G, τ (u⁻¹ * x⁻¹ * u) * σ (u * y * u⁻¹) := by
  rw [inner_inducedVec_fourier x y σ τ hσ]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  have e : u * y⁻¹ * u⁻¹ = (u * y * u⁻¹)⁻¹ := by group
  rw [e, hc]

/-- **The length of the vector of a pair.** For `σ` carried by the centraliser of `x` and constant
on its classes, the pairing of the vector of `(x, σ)` with itself is
`|G| · |C(x)| · Σ_w σ w · conj σ w`. -/
theorem inner_inducedVec_self (x : G) (σ : G → ℂ) (hσ : ∀ w, w * x ≠ x * w → σ w = 0)
    (hcl : ∀ u w, u * x = x * u → σ (u⁻¹ * w * u) = σ w) :
    ⟪(inducedVec x σ : PairSpace G), (inducedVec x σ : PairSpace G)⟫_ℂ =
      (Fintype.card G : ℂ) * ((Finset.univ.filter fun u : G => u * x = x * u).card : ℂ) *
        ∑ w : G, σ w * conj (σ w) := by
  rw [PiLp.inner_apply]
  have h1 : ∑ p : CommPair G, ⟪(inducedVec x σ : PairSpace G) p,
      (inducedVec x σ : PairSpace G) p⟫_ℂ =
      ∑ p : CommPair G, induced x σ p.1.1 p.1.2 * conj (induced x σ p.1.1 p.1.2) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inducedVec_apply, RCLike.inner_apply]
  rw [h1, sum_commPair (fun g z => induced x σ g z * conj (induced x σ g z))
      (fun g z hgz => by rw [induced_eq_zero x σ hσ g z hgz, map_zero, mul_zero]),
    induced_gram, mul_assoc]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hiff : (u * x * u⁻¹ = x) ↔ (u * x = x * u) := mul_inv_eq_iff_eq_mul
  by_cases hu : u * x = x * u
  · have hx : u * x * u⁻¹ = x := hiff.mpr hu
    simp only [hx, ↓reduceIte]
    simp only [hu, ↓reduceIte, Nat.cast_one, one_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hcl u w hu]
  · have hu' : ¬ (u * x * u⁻¹ = x) := fun h => hu (hiff.mp h)
    simp only [hu', hu, ↓reduceIte, Nat.cast_zero, zero_mul]

end Lusztig

end Aperanton.LusztigFourierUniversal
