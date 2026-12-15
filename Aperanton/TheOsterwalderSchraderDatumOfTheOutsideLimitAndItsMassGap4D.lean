/-
  Aperanton.TheOsterwalderSchraderDatumOfTheOutsideLimitAndItsMassGap4D
  The Osterwalder–Schrader datum of a family of Schwinger functions with the Euclidean axioms of
  the outside statement, and the mass gap of that datum from the gap along the time axis.
-/
import Aperanton.TheGapOfTheOutsideLimitAlongItsOwnTimeAxis4D
import Aperanton.TheSchwingerFunctionsOfTheOutsideStatementGrowPolynomiallyAlongTimeTranslations4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# The Osterwalder–Schrader datum of the outside limit and its mass gap

## What it binds
`OSData`, `OSHilbert`, `osSemigroup`, `osVacuum` (the library's reflection-positive datum, its
completed Hilbert space, its semigroup and its vacuum); `OSHasMassGap`; the pairing of the
outside statement on carried sequences (root 1273); the polynomial bound along time translations
and the dyadic lemma (root 1274); `GapAlongTimeAxis` and the joint statement of root 1272.

## The datum
* The vectors (`Vec`): the real span, inside the sequences of tests of the outside statement, of
  the one-term sequences that hold the tensor of a separated family carried by `0 < x 3`.
* The form (`formVec`): the real part of `WilsonOS.pairing S`.
* The vacuum (`vac`): the tensor of the empty family.
* The shift (`shiftVec t`): the translation of every test by `max t 0` along the time axis.

## What it proves
* `OD1` (`cluster_eq`, `clusters_add`, `clusters_smul`): on every `OSData`: the centred shifted
  form `S x (shift t x) - (S x u0)²` is the square of the shift by `t / 2` of the vector minus its
  vacuum component; the vectors with a bound `K exp(-Δ t)` on it form a subspace.
* `OD2` (`outsideOSData`): FROM the Euclidean axioms: `Vec`, `formVec`, `vac`, `shiftVec` are an
  `OSData`.  Symmetry is `RP5`, positivity is the clause `reflectionPositive`, the symmetry of the
  shift is `RP6`, and the bound of every orbit is `gen_contraction`: the polynomial bound of root
  1274 and the dyadic lemma give `S (shift t g) (shift t g) ≤ S g g` on every generator.
* `OD3` (`formVec_gen`, `formVec_gen_vac`, `shiftVec_gen`): on generators the form is
  `Re S (n + m) (reflectedProduct (tensor f) (tensor g))`, the pairing with the vacuum is
  `Re S n (tensor f)`, and the shift of a generator is the generator of the translated family.
* `OD4` (`cluster_gen`): FROM the Euclidean axioms and `GapAlongTimeAxis S ℓ`: on every
  generator `g`, at every real `t ≥ 0`,
  `|S g (shift t g) - (S g vac)²| ≤ exp(3 Δ) S g g exp(-Δ t)` with `Δ = log 2 / (64 ℓ)`.
* `OD5` (`outsideOSData_hasMassGap`): FROM the Euclidean axioms and `GapAlongTimeAxis S ℓ` with
  `0 < ℓ`: `OSHasMassGap (outsideOSData hS) (log 2 / (64 ℓ))`: on the completed Hilbert space the
  semigroup contracts at the rate `log 2 / (64 ℓ)` on the orthogonal complement of the vacuum,
  and the vacuum is the only invariant direction.
* `OD7` (`cluster_of_massGap`, `schwinger_cluster`): on every `OSData` with a mass gap `Δ`:
  `|S x (shift t y) - S x u0 * S y u0| ≤ exp(-Δ t) √(S x x - (S x u0)²) √(S y y - (S y u0)²)`
  for all vectors and every `t ≥ 0`.  On the datum of `S`: the Schwinger function of the
  reflected product of one tensor with another tensor translated by `t` along the time axis
  differs from the product of their Schwinger functions by at most `exp(-(log 2 / (64 ℓ)) t)`
  times the square roots of their two variances.
* `OD8` (`outside_limit_with_exponential_clustering`): the joint statement in the Schwinger
  functions of the limit alone: exponential clustering between every two tensors carried by
  positive times, at every real time.
* `OD6` (`outside_limit_with_mass_gap`): THE JOINT STATEMENT.  FROM the outside statement of the
  continuum limit of SU(2) and cold boxes of bounded physical side along its couplings: for
  every admitted `L` and `g₀` a limit `S` with every clause of the outside statement, the gap
  along the time axis, and `OSHasMassGap` of its datum.

## From which hypotheses
`OD6` has the two hypotheses of root 1270's `OG12`: the outside statement, a hypothesis in this
library, and `ColdAlong`, the gap premise asked on the couplings of the outside statement.  The
module derives neither.
-/

namespace Aperanton.OutsideDatum

open Filter Topology Set
open scoped ContDiff ComplexConjugate
open YangMills YangMills.Wilson
open Aperanton.OutsideFlat Aperanton.OutsidePairing Aperanton.OutsideGrowth
open Aperanton.OutsideGap Aperanton.OutsideTimeGap Aperanton.W4Bridge

noncomputable section

/-! ## Part 1. Clustering on a spanning set, on every datum -/

section Abstract

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (D : OSData E)

/-- The vector minus its component along the vacuum. -/
def centre (x : E) : E := x - D.S x D.u0 • D.u0

theorem centre_add (x y : E) : centre D (x + y) = centre D x + centre D y := by
  unfold centre
  rw [map_add, LinearMap.add_apply, add_smul]
  abel

/-- **`OD1`, the identity.** The centred shifted form is a square. -/
theorem cluster_eq {t : ℝ} (ht : 0 ≤ t) (x : E) :
    D.S x (D.shift t x) - (D.S x D.u0) ^ 2 =
      D.S (D.shift (t / 2) (centre D x)) (D.shift (t / 2) (centre D x)) := by
  have ht2 : 0 ≤ t / 2 := by positivity
  have h2 : 2 * (t / 2) = t := by ring
  rw [os_shift_self_eq D ht2, h2]
  have h1 : D.S D.u0 (D.shift t x) = D.S x D.u0 := by
    rw [← D.shift_symm ht, D.shift_u0 ht, D.S_symm]
  unfold centre
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    D.shift_u0 ht, D.S_u0, h1]
  ring

theorem cluster_nonneg {t : ℝ} (ht : 0 ≤ t) (x : E) :
    0 ≤ D.S x (D.shift t x) - (D.S x D.u0) ^ 2 := by
  rw [cluster_eq D ht]
  exact D.S_nonneg _

/-- A vector whose centred shifted form decays at the rate `Δ`. -/
def Clusters (Δ : ℝ) (x : E) : Prop :=
  ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t →
    |D.S x (D.shift t x) - (D.S x D.u0) ^ 2| ≤ K * Real.exp (-Δ * t)

theorem clusters_zero (Δ : ℝ) : Clusters D Δ 0 := by
  refine ⟨0, fun t _ => ?_⟩
  simp

/-- **`OD1`, sums.** -/
theorem clusters_add {Δ : ℝ} {x y : E} (hx : Clusters D Δ x) (hy : Clusters D Δ y) :
    Clusters D Δ (x + y) := by
  obtain ⟨Kx, hKx⟩ := hx
  obtain ⟨Ky, hKy⟩ := hy
  refine ⟨2 * Kx + 2 * Ky, fun t ht => ?_⟩
  have hx' := hKx t ht
  have hy' := hKy t ht
  rw [abs_of_nonneg (cluster_nonneg D ht x), cluster_eq D ht] at hx'
  rw [abs_of_nonneg (cluster_nonneg D ht y), cluster_eq D ht] at hy'
  rw [abs_of_nonneg (cluster_nonneg D ht (x + y)), cluster_eq D ht, centre_add, map_add]
  have hn := D.S_nonneg (D.shift (t / 2) (centre D x) - D.shift (t / 2) (centre D y))
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at hn ⊢
  linarith

/-- **`OD1`, multiples.** -/
theorem clusters_smul {Δ : ℝ} (a : ℝ) {x : E} (hx : Clusters D Δ x) :
    Clusters D Δ (a • x) := by
  obtain ⟨K, hK⟩ := hx
  refine ⟨a ^ 2 * K, fun t ht => ?_⟩
  have h := hK t ht
  have he : D.S (a • x) (D.shift t (a • x)) - (D.S (a • x) D.u0) ^ 2 =
      a ^ 2 * (D.S x (D.shift t x) - (D.S x D.u0) ^ 2) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg a), mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg a)

theorem centre_vac (x : E) : D.S D.u0 (centre D x) = 0 := by
  unfold centre
  simp only [map_sub, map_smul, smul_eq_mul, D.S_u0]
  rw [D.S_symm D.u0 x]
  ring

theorem form_centre_shift {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    D.S (centre D x) (D.shift t (centre D y)) =
      D.S x (D.shift t y) - D.S x D.u0 * D.S y D.u0 := by
  have h1 : D.S D.u0 (D.shift t y) = D.S y D.u0 := by
    rw [← D.shift_symm ht, D.shift_u0 ht, D.S_symm]
  unfold centre
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    D.shift_u0 ht, D.S_u0, h1]
  ring

theorem form_centre_self (x : E) :
    D.S (centre D x) (centre D x) = D.S x x - (D.S x D.u0) ^ 2 := by
  have h := D.S_symm D.u0 x
  unfold centre
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    D.S_u0, h]
  ring

/-- **`OD7`, on every datum. EXPONENTIAL CLUSTERING FROM THE MASS GAP.**  The shifted form of two
vectors differs from the product of their vacuum components by at most `exp(-Δ t)` times the
square roots of their variances. -/
theorem cluster_of_massGap {Δ : ℝ} (hgap : OSHasMassGap D Δ) {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    |D.S x (D.shift t y) - D.S x D.u0 * D.S y D.u0| ≤
      Real.exp (-Δ * t) * (Real.sqrt (D.S x x - (D.S x D.u0) ^ 2) *
        Real.sqrt (D.S y y - (D.S y D.u0) ^ 2)) := by
  obtain ⟨-, hdecay, -⟩ := hgap
  rw [← form_centre_shift D ht x y]
  have h1 : D.S (centre D x) (D.shift t (centre D y)) =
      inner ℝ (osEmbed D (centre D x)) (osSemigroup D t (osEmbed D (centre D y))) := by
    rw [osSemigroup_embed D ht, osEmbed_inner]
  have hperp : inner ℝ (osVacuum D) (osEmbed D (centre D y)) = 0 := by
    unfold osVacuum
    rw [osEmbed_inner, centre_vac]
  have hd := (hdecay ht (osEmbed D (centre D y)) hperp).1
  have hnx : ‖osEmbed D (centre D x)‖ = Real.sqrt (D.S x x - (D.S x D.u0) ^ 2) := by
    rw [← form_centre_self, ← osEmbed_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hny : ‖osEmbed D (centre D y)‖ = Real.sqrt (D.S y y - (D.S y D.u0) ^ 2) := by
    rw [← form_centre_self, ← osEmbed_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [h1]
  calc |inner ℝ (osEmbed D (centre D x)) (osSemigroup D t (osEmbed D (centre D y)))|
      ≤ ‖osEmbed D (centre D x)‖ * ‖osSemigroup D t (osEmbed D (centre D y))‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖osEmbed D (centre D x)‖ * (Real.exp (-Δ * t) * ‖osEmbed D (centre D y)‖) :=
        mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = _ := by
        rw [hnx, hny]
        ring

end Abstract

/-! ## Part 2. The vectors -/

/-- The generators: the one-term sequences that hold the tensor of a separated family carried
by positive times. -/
def gens : Set WilsonOS.Sequence :=
  {Φ | ∃ (n : ℕ) (f : Fin n → Point → ℝ), Separated f ∧
    (∀ i, tsupport (f i) ⊆ {y : Point | 0 < y 3}) ∧ Φ = Pi.single n (WilsonOS.tensor f)}

/-- **The vectors of the datum**: the real span of the generators. -/
abbrev Vec : Submodule ℝ WilsonOS.Sequence := Submodule.span ℝ gens

theorem carriedSeq_of_mem {Φ : WilsonOS.Sequence} (h : Φ ∈ Vec) : CarriedSeq Φ := by
  refine Submodule.span_induction (p := fun Φ _ => CarriedSeq Φ) ?_ carriedSeq_zero
    (fun x y _ _ hx hy => carriedSeq_add hx hy) (fun a x _ hx => carriedSeq_smul a hx) h
  rintro Φ ⟨n, f, hsep, hpos, rfl⟩
  exact carriedSeq_single (carried_tensor hsep hpos)

/-- The vector of one tensor. -/
def gen {n : ℕ} (f : Fin n → Point → ℝ) (hsep : Separated f)
    (hpos : ∀ i, tsupport (f i) ⊆ {y : Point | 0 < y 3}) : Vec :=
  ⟨Pi.single n (WilsonOS.tensor f), Submodule.subset_span ⟨n, f, hsep, hpos, rfl⟩⟩

theorem separated_empty : Separated (Fin.elim0 : Fin 0 → Point → ℝ) :=
  ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- **The vacuum**: the tensor of the empty family. -/
def vac : Vec := gen (Fin.elim0 : Fin 0 → Point → ℝ) separated_empty fun i => i.elim0

/-! ## Part 3. The shift -/

/-- The translation of every term of a sequence by `max t 0` along the time axis. -/
def shiftSeq (t : ℝ) : WilsonOS.Sequence →ₗ[ℝ] WilsonOS.Sequence where
  toFun Φ := fun m => WilsonOS.translate (Pi.single 3 (max t 0)) (Φ m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shiftSeq_apply (t : ℝ) (Φ : WilsonOS.Sequence) :
    shiftSeq t Φ = fun m => WilsonOS.translate (Pi.single 3 (max t 0)) (Φ m) := rfl

theorem translate_zero_vec {n : ℕ} (F : WilsonOS.Test n) :
    WilsonOS.translate (Pi.single 3 (0 : ℝ)) F = F := by
  funext x
  simp [WilsonOS.translate]

theorem translate_add_vec {n : ℕ} (s t : ℝ) (F : WilsonOS.Test n) :
    WilsonOS.translate (Pi.single 3 (s + t)) F =
      WilsonOS.translate (Pi.single 3 s) (WilsonOS.translate (Pi.single 3 t) F) := by
  funext x
  change F (fun i => x i - Pi.single 3 (s + t)) = F (fun i => x i - Pi.single 3 s - Pi.single 3 t)
  congr 1
  funext i
  rw [Pi.single_add]
  abel

theorem translate_test_zero (w : Point) (F : WilsonOS.Test 0) : WilsonOS.translate w F = F := by
  funext x
  exact congrArg F (Subsingleton.elim _ _)

theorem shiftSeq_zero (Φ : WilsonOS.Sequence) : shiftSeq 0 Φ = Φ := by
  rw [shiftSeq_apply, max_self]
  funext m
  exact translate_zero_vec (Φ m)

theorem shiftSeq_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (Φ : WilsonOS.Sequence) :
    shiftSeq (s + t) Φ = shiftSeq s (shiftSeq t Φ) := by
  change (fun m => WilsonOS.translate (Pi.single 3 (max (s + t) 0)) (Φ m)) =
    fun m => WilsonOS.translate (Pi.single 3 (max s 0))
      (WilsonOS.translate (Pi.single 3 (max t 0)) (Φ m))
  rw [max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht)]
  funext m
  exact translate_add_vec s t (Φ m)

theorem shiftSeq_single (t : ℝ) {n : ℕ} (F : WilsonOS.Test n) :
    shiftSeq t (Pi.single n F) =
      Pi.single n (WilsonOS.translate (Pi.single 3 (max t 0)) F) := by
  rw [shiftSeq_apply]
  funext m
  by_cases hm : m = n
  · subst hm
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hm]
    rfl

/-- The family moved forward by `t` along the time axis. -/
def moved {n : ℕ} (f : Fin n → Point → ℝ) (t : ℝ) : Fin n → Point → ℝ :=
  fun i x => f i (x - Pi.single 3 t)

theorem tensor_moved {n : ℕ} (f : Fin n → Point → ℝ) (t : ℝ) :
    WilsonOS.tensor (moved f t) = WilsonOS.translate (Pi.single 3 t) (WilsonOS.tensor f) := rfl

theorem moved_separated {n : ℕ} {f : Fin n → Point → ℝ} (hsep : Separated f) (t : ℝ) :
    Separated (moved f t) :=
  separated_comp_homeo hsep (Homeomorph.subRight (Pi.single 3 t : Point))
    (contDiff_id.sub contDiff_const : ContDiff ℝ ∞ fun x : Point => x - Pi.single 3 t)

theorem moved_pos {n : ℕ} {f : Fin n → Point → ℝ}
    (hpos : ∀ i, tsupport (f i) ⊆ {y : Point | 0 < y 3}) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    tsupport (moved f t i) ⊆ {y : Point | 0 < y 3} := by
  intro y hy
  have h := tsupport_comp_eq_preimage (f i) (Homeomorph.subRight (Pi.single 3 t : Point))
  have hy' : y ∈ (Homeomorph.subRight (Pi.single 3 t : Point)) ⁻¹' tsupport (f i) := by
    rw [← h]
    exact hy
  have h3 : 0 < (y - (Pi.single 3 t : Point)) 3 := hpos i hy'
  have h4 : (y - (Pi.single 3 t : Point)) 3 = y 3 - t := by simp
  rw [h4] at h3
  change 0 < y 3
  linarith

theorem shiftSeq_mem_gens (t : ℝ) {Φ : WilsonOS.Sequence} (h : Φ ∈ gens) :
    shiftSeq t Φ ∈ gens := by
  obtain ⟨n, f, hsep, hpos, rfl⟩ := h
  refine ⟨n, moved f (max t 0), moved_separated hsep _, moved_pos hpos (le_max_right t 0), ?_⟩
  rw [shiftSeq_single, tensor_moved]

theorem shiftSeq_mem (t : ℝ) {Φ : WilsonOS.Sequence} (h : Φ ∈ Vec) : shiftSeq t Φ ∈ Vec := by
  refine Submodule.span_induction (p := fun Φ _ => shiftSeq t Φ ∈ Vec)
    (fun Φ hΦ => Submodule.subset_span (shiftSeq_mem_gens t hΦ)) ?_ ?_ ?_ h
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

/-- **The shift of the datum.** -/
def shiftVec (t : ℝ) : Vec →ₗ[ℝ] Vec := (shiftSeq t).restrict fun _ h => shiftSeq_mem t h

theorem shiftVec_coe (t : ℝ) (x : Vec) :
    ((shiftVec t x : Vec) : WilsonOS.Sequence) = shiftSeq t x.1 := rfl

theorem gen_coe {n : ℕ} (f : Fin n → Point → ℝ) (hsep : Separated f)
    (hpos : ∀ i, tsupport (f i) ⊆ {y : Point | 0 < y 3}) :
    ((gen f hsep hpos : Vec) : WilsonOS.Sequence) = Pi.single n (WilsonOS.tensor f) := rfl

theorem shiftVec_zero (x : Vec) : shiftVec 0 x = x := Subtype.ext (shiftSeq_zero x.1)

theorem shiftVec_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Vec) :
    shiftVec (s + t) x = shiftVec s (shiftVec t x) := Subtype.ext (shiftSeq_add hs ht x.1)

/-- **`OD3`, the shift.** The shift of a generator is the generator of the translated family. -/
theorem shiftVec_gen {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (f : Fin n → Point → ℝ) (hsep : Separated f)
    (hpos : ∀ i, tsupport (f i) ⊆ {y : Point | 0 < y 3}) :
    shiftVec t (gen f hsep hpos) =
      gen (moved f t) (moved_separated hsep t) (moved_pos hpos ht) := by
  apply Subtype.ext
  rw [shiftVec_coe, gen_coe, gen_coe, shiftSeq_single, max_eq_left ht, tensor_moved]

theorem shiftVec_vac (t : ℝ) : shiftVec t vac = vac := by
  apply Subtype.ext
  unfold vac
  rw [shiftVec_coe, gen_coe, shiftSeq_single, translate_test_zero]

/-! ## Part 4. The form -/

variable {S : WilsonOS.Family}

/-- **The form of the datum**: the real part of the reflected pairing. -/
def formVec (hS : WilsonOS.EuclideanAxioms S) : Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : Vec => (WilsonOS.pairing S x.1 y.1).re)
    (fun x x' y => by
      change (WilsonOS.pairing S (x.1 + x'.1) y.1).re = _
      rw [pairing_add_left hS (carriedSeq_of_mem x.2) (carriedSeq_of_mem x'.2)
        (carriedSeq_of_mem y.2), Complex.add_re])
    (fun c x y => by
      change (WilsonOS.pairing S (c • x.1) y.1).re = c • (WilsonOS.pairing S x.1 y.1).re
      rw [pairing_smul_left hS c (carriedSeq_of_mem x.2) (carriedSeq_of_mem y.2),
        Complex.re_ofReal_mul, smul_eq_mul])
    (fun x y y' => by
      change (WilsonOS.pairing S x.1 (y.1 + y'.1)).re = _
      rw [pairing_add_right hS (carriedSeq_of_mem x.2) (carriedSeq_of_mem y.2)
        (carriedSeq_of_mem y'.2), Complex.add_re])
    (fun c x y => by
      change (WilsonOS.pairing S x.1 (c • y.1)).re = c • (WilsonOS.pairing S x.1 y.1).re
      rw [pairing_smul_right hS c (carriedSeq_of_mem x.2) (carriedSeq_of_mem y.2),
        Complex.re_ofReal_mul, smul_eq_mul])

theorem formVec_apply (hS : WilsonOS.EuclideanAxioms S) (x y : Vec) :
    formVec hS x y = (WilsonOS.pairing S x.1 y.1).re := rfl

theorem formVec_symm (hS : WilsonOS.EuclideanAxioms S) (x y : Vec) :
    formVec hS x y = formVec hS y x :=
  pairing_re_symm hS (carriedSeq_of_mem x.2) (carriedSeq_of_mem y.2)

theorem formVec_nonneg (hS : WilsonOS.EuclideanAxioms S) (x : Vec) : 0 ≤ formVec hS x x :=
  pairing_self_nonneg hS (carriedSeq_of_mem x.2)

theorem formVec_shift_symm (hS : WilsonOS.EuclideanAxioms S) {t : ℝ} (ht : 0 ≤ t) (x y : Vec) :
    formVec hS (shiftVec t x) y = formVec hS x (shiftVec t y) := by
  change (WilsonOS.pairing S (shiftSeq t x.1) y.1).re =
    (WilsonOS.pairing S x.1 (shiftSeq t y.1)).re
  rw [shiftSeq_apply, shiftSeq_apply, max_eq_left ht,
    pairing_translate hS (carriedSeq_of_mem x.2) (carriedSeq_of_mem y.2) ht]

theorem formVec_shift_self (hS : WilsonOS.EuclideanAxioms S) {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    formVec hS (shiftVec t x) (shiftVec t x) = formVec hS x (shiftVec (2 * t) x) := by
  rw [formVec_shift_symm hS ht, ← shiftVec_add ht ht, two_mul]

theorem formVec_cs (hS : WilsonOS.EuclideanAxioms S) (x y : Vec) :
    formVec hS x y ^ 2 ≤ formVec hS x x * formVec hS y y :=
  LinearMap.BilinForm.apply_sq_le_of_symm (formVec hS) (formVec_nonneg hS)
    (LinearMap.isSymm_def.mpr fun x y => formVec_symm hS x y) x y

theorem formVec_shift_nonneg (hS : WilsonOS.EuclideanAxioms S) {u : ℝ} (hu : 0 ≤ u) (x : Vec) :
    0 ≤ formVec hS x (shiftVec u x) := by
  have h2 : 2 * (u / 2) = u := by ring
  have h := formVec_shift_self hS (by positivity : (0 : ℝ) ≤ u / 2) x
  rw [h2] at h
  rw [← h]
  exact formVec_nonneg hS _

theorem formVec_shift_cs (hS : WilsonOS.EuclideanAxioms S) {u : ℝ} (hu : 0 ≤ u) (x : Vec) :
    formVec hS x (shiftVec u x) ^ 2 ≤
      formVec hS x (shiftVec 0 x) * formVec hS x (shiftVec (2 * u) x) := by
  rw [shiftVec_zero, ← formVec_shift_self hS hu]
  exact formVec_cs hS _ _

/-- **`OD3`, the form.** On generators the form is one Schwinger function of the reflected
product. -/
theorem formVec_gen (hS : WilsonOS.EuclideanAxioms S) {n m : ℕ} {f : Fin n → Point → ℝ}
    {g : Fin m → Point → ℝ} (hf : Separated f)
    (hf' : ∀ i, tsupport (f i) ⊆ {y : Point | 0 < y 3}) (hg : Separated g)
    (hg' : ∀ i, tsupport (g i) ⊆ {y : Point | 0 < y 3}) :
    formVec hS (gen f hf hf') (gen g hg hg') =
      (S (n + m) (WilsonOS.reflectedProduct (WilsonOS.tensor f) (WilsonOS.tensor g))).re := by
  change (WilsonOS.pairing S (Pi.single n (WilsonOS.tensor f))
    (Pi.single m (WilsonOS.tensor g))).re = _
  rw [pairing_single hS]

theorem tensor_empty (x : WilsonOS.Config 0) :
    WilsonOS.tensor (Fin.elim0 : Fin 0 → Point → ℝ) x = 1 := by
  simp [WilsonOS.tensor]

theorem rp_vac_right {n : ℕ} (F : WilsonOS.Test n) :
    WilsonOS.reflectedProduct F (WilsonOS.tensor (Fin.elim0 : Fin 0 → Point → ℝ)) =
      WilsonOS.reflectConj F := by
  funext z
  simp only [WilsonOS.reflectedProduct, tensor_empty, mul_one]
  rfl

/-- **`OD3`, the vacuum.** The pairing of a generator with the vacuum is its Schwinger
function. -/
theorem formVec_gen_vac (hS : WilsonOS.EuclideanAxioms S) {n : ℕ} {f : Fin n → Point → ℝ}
    (hf : Separated f) (hf' : ∀ i, tsupport (f i) ⊆ {y : Point | 0 < y 3}) :
    formVec hS (gen f hf hf') vac = (S n (WilsonOS.tensor f)).re := by
  unfold vac
  rw [formVec_gen, rp_vac_right]
  change (S n (WilsonOS.reflectConj (WilsonOS.tensor f))).re = _
  rw [S_reflectConj hS n (flat_tensor_of_separated hf), Complex.conj_re]

theorem formVec_vac_vac (hS : WilsonOS.EuclideanAxioms S) : formVec hS vac vac = 1 := by
  have h : formVec hS vac vac =
      (S 0 (WilsonOS.tensor (Fin.elim0 : Fin 0 → Point → ℝ))).re :=
    formVec_gen_vac hS separated_empty fun i => i.elim0
  rw [h, hS.normalized, tensor_empty, Complex.one_re]

/-! ## Part 5. Every orbit is bounded -/

/-- The shift does not increase the form on a generator. -/
theorem gen_contraction (hS : WilsonOS.EuclideanAxioms S) {n : ℕ} {f : Fin n → Point → ℝ}
    (hf : Separated f) (hf' : ∀ i, tsupport (f i) ⊆ {y : Point | 0 < y 3}) {t : ℝ}
    (ht : 0 ≤ t) :
    formVec hS (shiftVec t (gen f hf hf')) (shiftVec t (gen f hf hf')) ≤
      formVec hS (gen f hf hf') (gen f hf hf') := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h : shiftVec t (gen f hf hf') = gen f hf hf' := by
      apply Subtype.ext
      rw [shiftVec_coe, gen_coe, shiftSeq_single, translate_test_zero]
    rw [h]
  · have hF := carried_tensor hf hf'
    obtain ⟨A, d, hA⟩ := exists_poly_bound_rp hS hF hF (by omega : n + n ≠ 0)
    have hgrow : ∀ u : ℝ, 0 ≤ u →
        formVec hS (gen f hf hf') (shiftVec u (gen f hf hf')) ≤ A * (1 + u) ^ d := by
      intro u hu
      have h1 : formVec hS (gen f hf hf') (shiftVec u (gen f hf hf')) =
          (S (n + n) (WilsonOS.reflectedProduct (WilsonOS.tensor f)
            (WilsonOS.translate (Pi.single 3 u) (WilsonOS.tensor f)))).re := by
        rw [shiftVec_gen hu, formVec_gen, tensor_moved]
      rw [h1]
      exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hA u hu))
    have key := le_zero_value_of_dyadic_of_poly
      (φ := fun u => formVec hS (gen f hf hf') (shiftVec u (gen f hf hf')))
      (fun u hu => formVec_shift_nonneg hS hu _) (fun u hu => formVec_shift_cs hS hu _) hgrow
      (2 * t) (by positivity)
    rw [formVec_shift_self hS ht]
    simpa only [shiftVec_zero] using key

/-- Every orbit of the shift is bounded in the form. -/
theorem bounded_orbit (hS : WilsonOS.EuclideanAxioms S) (x : Vec) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {t : ℝ}, 0 ≤ t → formVec hS (shiftVec t x) (shiftVec t x) ≤ M := by
  obtain ⟨Φ, hΦ⟩ := x
  refine Submodule.span_induction (p := fun Φ hΦ => ∃ M : ℝ, 0 ≤ M ∧ ∀ {t : ℝ}, 0 ≤ t →
    formVec hS (shiftVec t ⟨Φ, hΦ⟩) (shiftVec t ⟨Φ, hΦ⟩) ≤ M) ?_ ?_ ?_ ?_ hΦ
  · rintro Φ ⟨n, f, hsep, hpos, rfl⟩
    exact ⟨formVec hS (gen f hsep hpos) (gen f hsep hpos), formVec_nonneg hS _,
      fun ht => gen_contraction hS hsep hpos ht⟩
  · refine ⟨0, le_rfl, fun {t} _ => ?_⟩
    change formVec hS (shiftVec t 0) (shiftVec t 0) ≤ 0
    rw [map_zero, map_zero]
  · intro x y hx hy ⟨Mx, hMx, hbx⟩ ⟨My, hMy, hby⟩
    refine ⟨2 * Mx + 2 * My, by positivity, fun {t} ht => ?_⟩
    change formVec hS (shiftVec t (⟨x, hx⟩ + ⟨y, hy⟩)) (shiftVec t (⟨x, hx⟩ + ⟨y, hy⟩)) ≤ _
    rw [map_add]
    have h1 := hbx ht
    have h2 := hby ht
    have hn := formVec_nonneg hS (shiftVec t ⟨x, hx⟩ - shiftVec t ⟨y, hy⟩)
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at hn ⊢
    linarith
  · intro a x hx ⟨M, hM, hb⟩
    refine ⟨a ^ 2 * M, by positivity, fun {t} ht => ?_⟩
    change formVec hS (shiftVec t (a • ⟨x, hx⟩)) (shiftVec t (a • ⟨x, hx⟩)) ≤ _
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hb ht) (sq_nonneg a)
    nlinarith

/-! ## Part 6. The datum -/

/-- **`OD2`. THE OSTERWALDER–SCHRADER DATUM OF A FAMILY WITH THE EUCLIDEAN AXIOMS OF THE OUTSIDE
STATEMENT.** -/
def outsideOSData (hS : WilsonOS.EuclideanAxioms S) : OSData Vec where
  S := formVec hS
  S_symm := formVec_symm hS
  S_nonneg := formVec_nonneg hS
  u0 := vac
  S_u0 := formVec_vac_vac hS
  shift := shiftVec
  shift_zero := shiftVec_zero
  shift_add := fun hs ht x => shiftVec_add hs ht x
  shift_u0 := fun _ => shiftVec_vac _
  shift_symm := fun ht x y => formVec_shift_symm hS ht x y
  shift_bdd := bounded_orbit hS

theorem formVec_contraction (hS : WilsonOS.EuclideanAxioms S) {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    formVec hS (shiftVec t x) (shiftVec t x) ≤ formVec hS x x :=
  os_shift_contraction (outsideOSData hS) ht x

/-! ## Part 7. The gap -/

/-- **`OD4`. THE GAP ON A GENERATOR AT EVERY REAL TIME.** -/
theorem cluster_gen (hS : WilsonOS.EuclideanAxioms S) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgap : GapAlongTimeAxis S ℓ) {n : ℕ} {f : Fin n → Point → ℝ} (hf : Separated f)
    (hf' : ∀ i, tsupport (f i) ⊆ {y : Point | 0 < y 3}) {t : ℝ} (ht : 0 ≤ t) :
    |formVec hS (gen f hf hf') (shiftVec t (gen f hf hf')) -
        formVec hS (gen f hf hf') vac ^ 2| ≤
      Real.exp (3 * (Real.log 2 / (64 * ℓ))) * formVec hS (gen f hf hf') (gen f hf hf') *
        Real.exp (-(Real.log 2 / (64 * ℓ)) * t) := by
  have hΔ : 0 < Real.log 2 / (64 * ℓ) := div_pos (Real.log_pos (by norm_num)) (by positivity)
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℝ, Δ = Real.log 2 / (64 * ℓ) := ⟨_, rfl⟩
  rw [← hΔdef] at hΔ ⊢
  have hgg : 0 ≤ formVec hS (gen f hf hf') (gen f hf hf') := formVec_nonneg hS _
  have hm2 : formVec hS (gen f hf hf') vac ^ 2 ≤ formVec hS (gen f hf hf') (gen f hf hf') := by
    have h := formVec_cs hS (gen f hf hf') vac
    rw [formVec_vac_vac, mul_one] at h
    exact h
  by_cases ht2 : t < 2
  · have h2 : 2 * (t / 2) = t := by ring
    have hself := formVec_shift_self hS (by positivity : (0 : ℝ) ≤ t / 2) (gen f hf hf')
    rw [h2] at hself
    have h1 : 0 ≤ formVec hS (gen f hf hf') (shiftVec t (gen f hf hf')) :=
      formVec_shift_nonneg hS ht _
    have h3 : formVec hS (gen f hf hf') (shiftVec t (gen f hf hf')) ≤
        formVec hS (gen f hf hf') (gen f hf hf') := by
      rw [← hself]
      exact formVec_contraction hS (by positivity) _
    have habs : |formVec hS (gen f hf hf') (shiftVec t (gen f hf hf')) -
        formVec hS (gen f hf hf') vac ^ 2| ≤ formVec hS (gen f hf hf') (gen f hf hf') := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (formVec hS (gen f hf hf') vac)]
    have hexp : 1 ≤ Real.exp (3 * Δ) * Real.exp (-Δ * t) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [mul_pos hΔ (by linarith : (0 : ℝ) < 3 - t)])
    calc |formVec hS (gen f hf hf') (shiftVec t (gen f hf hf')) -
          formVec hS (gen f hf hf') vac ^ 2|
        ≤ formVec hS (gen f hf hf') (gen f hf hf') := habs
      _ = formVec hS (gen f hf hf') (gen f hf hf') * 1 := (mul_one _).symm
      _ ≤ formVec hS (gen f hf hf') (gen f hf hf') *
          (Real.exp (3 * Δ) * Real.exp (-Δ * t)) := mul_le_mul_of_nonneg_left hexp hgg
      _ = _ := by ring
  · have ht2' : 2 ≤ t := not_lt.mp ht2
    obtain ⟨τ, hτle, hτlt⟩ : ∃ τ : ℕ, (τ : ℝ) ≤ t - 2 ∧ t - 2 < τ + 1 :=
      ⟨⌊t - 2⌋₊, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 + (t - 2 - τ) / 2 := ⟨_, rfl⟩
    have hs1 : 1 ≤ s := by rw [hs]; linarith
    have hs2 : s < 2 := by rw [hs]; linarith
    have hs0 : 0 ≤ s := by linarith
    have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
    have htsplit : t = s + (τ + s) := by rw [hs]; ring
    -- the generator moved by `s`
    have hfs_sep := moved_separated hf s
    have hfs_pos := moved_pos hf' hs0
    have hh := shiftVec_gen hs0 f hf hf'
    have hstep : formVec hS (gen f hf hf') (shiftVec t (gen f hf hf')) =
        formVec hS (gen (moved f s) hfs_sep hfs_pos)
          (shiftVec τ (gen (moved f s) hfs_sep hfs_pos)) := by
      rw [htsplit, shiftVec_add hs0 (add_nonneg hτ0 hs0), shiftVec_add hτ0 hs0,
        ← formVec_shift_symm hS hs0, hh]
    have hvac : formVec hS (gen (moved f s) hfs_sep hfs_pos) vac =
        formVec hS (gen f hf hf') vac := by
      rw [← hh, formVec_shift_symm hS hs0, shiftVec_vac]
    have hnorm : formVec hS (gen (moved f s) hfs_sep hfs_pos)
        (gen (moved f s) hfs_sep hfs_pos) ≤
        formVec hS (gen f hf hf') (gen f hf hf') := by
      rw [← hh]
      exact formVec_contraction hS hs0 _
    -- the slab of the moved family
    obtain ⟨A, R, -, -, hR⟩ := exists_bound_of_separated hf
    have hslab : ∀ i x, (moved f s) i x ≠ 0 →
        ((1 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((⌈R⌉₊ + 2 : ℕ) : ℝ) := by
      intro i x hx
      have hx' : f i (x - Pi.single 3 s) ≠ 0 := hx
      have hmem : x - Pi.single 3 s ∈ tsupport (f i) :=
        subset_tsupport _ (Function.mem_support.mpr hx')
      have hpos3 : 0 < (x - (Pi.single 3 s : Point)) 3 := hf' i hmem
      have hR3 := abs_le.mp (hR i _ hx' 3)
      have h4 : (x - (Pi.single 3 s : Point)) 3 = x 3 - s := by simp
      rw [h4] at hpos3 hR3
      have hceil : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
      refine ⟨by push_cast; linarith, ?_⟩
      push_cast
      linarith [hR3.2]
    have hg := hgap n (moved f s) 1 (⌈R⌉₊ + 2) τ le_rfl (by omega)
      hfs_sep hslab
    -- the three terms of the gap inequality in the form
    have e1 : formVec hS (gen (moved f s) hfs_sep hfs_pos)
        (shiftVec τ (gen (moved f s) hfs_sep hfs_pos)) =
        (S (n + n) (WilsonOS.reflectedProduct
          (WilsonOS.tensor (moved f s))
          (WilsonOS.translate (Pi.single 3 (τ : ℝ)) (WilsonOS.tensor (moved f s))))).re := by
      have hten : WilsonOS.tensor (moved (moved f s) (τ : ℝ)) =
          WilsonOS.translate (Pi.single 3 (τ : ℝ)) (WilsonOS.tensor (moved f s)) :=
        tensor_moved _ _
      rw [shiftVec_gen hτ0, formVec_gen, hten]
    have e2 := formVec_gen_vac hS hfs_sep hfs_pos
    have e3 := formVec_gen hS hfs_sep hfs_pos hfs_sep hfs_pos
    rw [← e1, ← e2, ← e3] at hg
    rw [hstep, ← hvac]
    have hmax : max (formVec hS (gen (moved f s) hfs_sep hfs_pos)
        (gen (moved f s) hfs_sep hfs_pos) -
        formVec hS (gen (moved f s) hfs_sep hfs_pos) vac ^ 2) 0 ≤
        formVec hS (gen f hf hf') (gen f hf hf') := by
      refine max_le ?_ hgg
      nlinarith [sq_nonneg (formVec hS (gen (moved f s) hfs_sep
        hfs_pos) vac)]
    have hrho : (1 / 2 : ℝ) ^ ((τ : ℝ) / (64 * ℓ)) = Real.exp (-Δ * τ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv, hΔdef]
      congr 1
      ring
    have hexp : Real.exp (-Δ * τ) ≤ Real.exp (3 * Δ) * Real.exp (-Δ * t) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_nonneg hΔ.le (by linarith : (0 : ℝ) ≤ (τ : ℝ) - (t - 3))]
    calc |formVec hS (gen (moved f s) hfs_sep hfs_pos)
          (shiftVec τ (gen (moved f s) hfs_sep hfs_pos)) -
          formVec hS (gen (moved f s) hfs_sep hfs_pos) vac ^ 2|
        ≤ (1 / 2 : ℝ) ^ ((τ : ℝ) / (64 * ℓ)) *
          max (formVec hS (gen (moved f s) hfs_sep hfs_pos)
            (gen (moved f s) hfs_sep hfs_pos) -
            formVec hS (gen (moved f s) hfs_sep hfs_pos) vac ^ 2) 0 :=
          hg
      _ ≤ Real.exp (-Δ * τ) * formVec hS (gen f hf hf') (gen f hf hf') := by
          rw [hrho]
          exact mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le
      _ ≤ (Real.exp (3 * Δ) * Real.exp (-Δ * t)) * formVec hS (gen f hf hf') (gen f hf hf') :=
          mul_le_mul_of_nonneg_right hexp hgg
      _ = _ := by ring

/-- Every generator clusters at the rate `log 2 / (64 ℓ)`. -/
theorem clusters_gen (hS : WilsonOS.EuclideanAxioms S) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgap : GapAlongTimeAxis S ℓ) {n : ℕ} {f : Fin n → Point → ℝ} (hf : Separated f)
    (hf' : ∀ i, tsupport (f i) ⊆ {y : Point | 0 < y 3}) :
    Clusters (outsideOSData hS) (Real.log 2 / (64 * ℓ)) (gen f hf hf') := by
  refine ⟨Real.exp (3 * (Real.log 2 / (64 * ℓ))) * formVec hS (gen f hf hf') (gen f hf hf'),
    fun t ht => ?_⟩
  exact cluster_gen hS hℓ hgap hf hf' ht

/-- Every vector of the datum clusters at the rate `log 2 / (64 ℓ)`. -/
theorem clusters_all (hS : WilsonOS.EuclideanAxioms S) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgap : GapAlongTimeAxis S ℓ) (x : Vec) :
    Clusters (outsideOSData hS) (Real.log 2 / (64 * ℓ)) x := by
  obtain ⟨Φ, hΦ⟩ := x
  refine Submodule.span_induction (p := fun Φ hΦ =>
    Clusters (outsideOSData hS) (Real.log 2 / (64 * ℓ)) ⟨Φ, hΦ⟩) ?_ ?_ ?_ ?_ hΦ
  · rintro Φ ⟨n, f, hsep, hpos, rfl⟩
    exact clusters_gen hS hℓ hgap hsep hpos
  · exact clusters_zero (outsideOSData hS) _
  · intro x y hx hy h1 h2
    have hsum : (⟨x + y, Submodule.add_mem _ hx hy⟩ : Vec) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [hsum]
    exact clusters_add (outsideOSData hS) (x := (⟨x, hx⟩ : Vec)) (y := (⟨y, hy⟩ : Vec)) h1 h2
  · intro a x hx h1
    have hsm : (⟨a • x, Submodule.smul_mem _ a hx⟩ : Vec) = a • ⟨x, hx⟩ := rfl
    rw [hsm]
    exact clusters_smul (outsideOSData hS) a (x := (⟨x, hx⟩ : Vec)) h1

/-- **`OD5`. THE MASS GAP OF THE DATUM.**  FROM the Euclidean axioms of the outside statement and
the gap along the time axis with `0 < ℓ`: the datum has the mass gap `log 2 / (64 ℓ)`. -/
theorem outsideOSData_hasMassGap (hS : WilsonOS.EuclideanAxioms S) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgap : GapAlongTimeAxis S ℓ) :
    OSHasMassGap (outsideOSData hS) (Real.log 2 / (64 * ℓ)) := by
  have hΔ : 0 < Real.log 2 / (64 * ℓ) := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hall := clusters_all hS hℓ hgap
  choose K hK using hall
  exact osHasMassGap_of_cluster (outsideOSData hS) hΔ K fun x {t} ht => hK x t ht

/-- **`OD6`. THE JOINT STATEMENT WITH THE MASS GAP OF THE DATUM.**  FROM the outside statement of
the continuum limit of SU(2) and cold boxes of bounded physical side along the couplings of every
one of its sequences of cutoffs: the limit has every clause of the outside statement, the gap
along the time axis, and its Osterwalder–Schrader datum has a mass gap. -/
theorem outside_limit_with_mass_gap (hOut : ContinuumLimitFor (specialUnitary 2))
    (hCold : ∀ (L M : ℕ+) (g₀ : ℝ) (K : ℕ → ℕ+), StrictMono K →
      (∀ j, IsLeast (couplingsAt (specialUnitary 2) L M (K j) g₀)
        (bareCoupling (specialUnitary 2) L M (K j) g₀)) →
      ∃ ℓ : ℝ, 0 < ℓ ∧ ColdAlong L M g₀ K ℓ) :
    ∃ L₀ : ℕ, ∀ L : ℕ+, Odd (L:ℕ) → L₀ ≤ (L:ℕ) →
      ∃ (M : ℕ+) (δ : ℝ), 8 ≤ physicalSide L M ∧ 0 < δ ∧
        ∀ g₀ ∈ Set.Ioo (0:ℝ) δ, ∃ (K m : ℕ → ℕ+) (v : ℕ → ℕ → ℕ+) (S : WilsonOS.Family),
          OutsideLimitData (specialUnitary 2) L M g₀ K m v S ∧
            ∃ (hS : WilsonOS.EuclideanAxioms S) (ℓ : ℝ), 0 < ℓ ∧ GapAlongTimeAxis S ℓ ∧
              OSHasMassGap (outsideOSData hS) (Real.log 2 / (64 * ℓ)) := by
  obtain ⟨L₀, h⟩ := outside_limit_with_gap_along_time hOut hCold
  refine ⟨L₀, fun L ho hL => ?_⟩
  obtain ⟨M, δ, h8, hδ, hmain⟩ := h L ho hL
  refine ⟨M, δ, h8, hδ, fun g₀ hg₀ => ?_⟩
  obtain ⟨K, m, v, S, hD, ℓ, hℓ, -, hgapT⟩ := hmain g₀ hg₀
  have hD' := hD
  obtain ⟨-, -, -, -, -, -, hE, -⟩ := hD'
  exact ⟨K, m, v, S, hD, hE, ℓ, hℓ, hgapT, outsideOSData_hasMassGap hE hℓ hgapT⟩

/-- **`OD7`, on the Schwinger functions. EXPONENTIAL CLUSTERING BETWEEN ANY TWO TENSORS.**  FROM the
Euclidean axioms and the gap along the time axis: the Schwinger function of the reflected product
of one tensor with another tensor translated by `t` along the time axis differs from the product
of their Schwinger functions by at most `exp(-(log 2 / (64 ℓ)) t)` times the square roots of
their variances, at every real `t ≥ 0`. -/
theorem schwinger_cluster (hS : WilsonOS.EuclideanAxioms S) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgap : GapAlongTimeAxis S ℓ) {n k : ℕ} {f : Fin n → Point → ℝ} {g : Fin k → Point → ℝ}
    (hf : Separated f) (hf' : ∀ i, tsupport (f i) ⊆ {y : Point | 0 < y 3}) (hg : Separated g)
    (hg' : ∀ i, tsupport (g i) ⊆ {y : Point | 0 < y 3}) {t : ℝ} (ht : 0 ≤ t) :
    |(S (n + k) (WilsonOS.reflectedProduct (WilsonOS.tensor f)
          (WilsonOS.translate (Pi.single 3 t) (WilsonOS.tensor g)))).re -
        (S n (WilsonOS.tensor f)).re * (S k (WilsonOS.tensor g)).re| ≤
      Real.exp (-(Real.log 2 / (64 * ℓ)) * t) *
        (Real.sqrt ((S (n + n) (WilsonOS.reflectedProduct (WilsonOS.tensor f)
            (WilsonOS.tensor f))).re - (S n (WilsonOS.tensor f)).re ^ 2) *
          Real.sqrt ((S (k + k) (WilsonOS.reflectedProduct (WilsonOS.tensor g)
            (WilsonOS.tensor g))).re - (S k (WilsonOS.tensor g)).re ^ 2)) := by
  have h : |formVec hS (gen f hf hf') (shiftVec t (gen g hg hg')) -
        formVec hS (gen f hf hf') vac * formVec hS (gen g hg hg') vac| ≤
      Real.exp (-(Real.log 2 / (64 * ℓ)) * t) *
        (Real.sqrt (formVec hS (gen f hf hf') (gen f hf hf') -
            formVec hS (gen f hf hf') vac ^ 2) *
          Real.sqrt (formVec hS (gen g hg hg') (gen g hg hg') -
            formVec hS (gen g hg hg') vac ^ 2)) :=
    cluster_of_massGap (outsideOSData hS) (outsideOSData_hasMassGap hS hℓ hgap) ht
      (gen f hf hf') (gen g hg hg')
  rw [shiftVec_gen ht, formVec_gen_vac, formVec_gen_vac, formVec_gen, formVec_gen, formVec_gen,
    tensor_moved] at h
  exact h

/-- **`OD8`. THE JOINT STATEMENT IN THE SCHWINGER FUNCTIONS ALONE.**  FROM the outside statement of
the continuum limit of SU(2) and cold boxes of bounded physical side along the couplings of every
one of its sequences of cutoffs: the limit has every clause of the outside statement and clusters
exponentially between every two tensors carried by positive times, at every real time. -/
theorem outside_limit_with_exponential_clustering
    (hOut : ContinuumLimitFor (specialUnitary 2))
    (hCold : ∀ (L M : ℕ+) (g₀ : ℝ) (K : ℕ → ℕ+), StrictMono K →
      (∀ j, IsLeast (couplingsAt (specialUnitary 2) L M (K j) g₀)
        (bareCoupling (specialUnitary 2) L M (K j) g₀)) →
      ∃ ℓ : ℝ, 0 < ℓ ∧ ColdAlong L M g₀ K ℓ) :
    ∃ L₀ : ℕ, ∀ L : ℕ+, Odd (L:ℕ) → L₀ ≤ (L:ℕ) →
      ∃ (M : ℕ+) (δ : ℝ), 8 ≤ physicalSide L M ∧ 0 < δ ∧
        ∀ g₀ ∈ Set.Ioo (0:ℝ) δ, ∃ (K m : ℕ → ℕ+) (v : ℕ → ℕ → ℕ+) (S : WilsonOS.Family),
          OutsideLimitData (specialUnitary 2) L M g₀ K m v S ∧
            ∃ ℓ : ℝ, 0 < ℓ ∧
              ∀ (n k : ℕ) (f : Fin n → Point → ℝ) (g : Fin k → Point → ℝ), Separated f →
                (∀ i, tsupport (f i) ⊆ {y : Point | 0 < y 3}) → Separated g →
                (∀ i, tsupport (g i) ⊆ {y : Point | 0 < y 3}) → ∀ t : ℝ, 0 ≤ t →
                |(S (n + k) (WilsonOS.reflectedProduct (WilsonOS.tensor f)
                      (WilsonOS.translate (Pi.single 3 t) (WilsonOS.tensor g)))).re -
                    (S n (WilsonOS.tensor f)).re * (S k (WilsonOS.tensor g)).re| ≤
                  Real.exp (-(Real.log 2 / (64 * ℓ)) * t) *
                    (Real.sqrt ((S (n + n) (WilsonOS.reflectedProduct (WilsonOS.tensor f)
                        (WilsonOS.tensor f))).re - (S n (WilsonOS.tensor f)).re ^ 2) *
                      Real.sqrt ((S (k + k) (WilsonOS.reflectedProduct (WilsonOS.tensor g)
                        (WilsonOS.tensor g))).re - (S k (WilsonOS.tensor g)).re ^ 2)) := by
  obtain ⟨L₀, h⟩ := outside_limit_with_mass_gap hOut hCold
  refine ⟨L₀, fun L ho hL => ?_⟩
  obtain ⟨M, δ, h8, hδ, hmain⟩ := h L ho hL
  refine ⟨M, δ, h8, hδ, fun g₀ hg₀ => ?_⟩
  obtain ⟨K, m, v, S, hD, hS, ℓ, hℓ, hgapT, -⟩ := hmain g₀ hg₀
  exact ⟨K, m, v, S, hD, ℓ, hℓ, fun n k f g hf hf' hg hg' t ht =>
    schwinger_cluster hS hℓ hgapT hf hf' hg hg' ht⟩

end

end Aperanton.OutsideDatum
