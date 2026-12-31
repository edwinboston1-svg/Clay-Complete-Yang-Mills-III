/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FifteenDoublesOfABoxAndTheBarOneTenth4D

/-!
# The transfer matrix of any slice, for any weight with a finite feature kernel
(`Aperanton.TransferMatrixOfAnySliceForAWeightWithAFeatureKernel4D`)

Namespace `Aperanton.SliceTransfer4D`.

The library builds the transfer matrix `gramSlice` of a straight slice `Fin 3 → ℕ` for Wilson's
wave of a representation, cut off at a degree (`polyPartition4D_eq_trace_pow`), and the module
`FifteenDoublesOfABoxAndTheBarOneTenth4D` closes a box over such a slice with a shift
(`tot_eq_trace`). Both proofs read the slice only through its places and its three moves, and
the wave only through three facts: it is a finite sum of products of features of the two links
that meet (`wPoly_mul_inv_eq_sum`), it is a class function, and it is at least one. Here the
construction is made from these data alone.

## What it proves

1. `FeatWeight`: a weight of a square with a finite feature kernel. `wilsonFeat`: Wilson's wave
   cut off at a degree is one, and its total is the total of the library (`wtotal_wilsonFeat`).
2. `wtotal`, `wtotal_relabel`, `wtotal_eq_of_reach`, `one_le_wtotal`: the total of a box given as
   places with four moves, for such a weight. It does not know the names of the places nor which
   move is called time, and it depends only on the lattice of the walks that come home.
3. `gram`, `gram_isHermitian`, `gram_posSemidef`: the transfer matrix of a finite slice with three
   commuting moves, on the states of the slice (a feature for every link). It is symmetric and
   not negative.
4. `wtotal_boxMv_eq_trace`, `wtotal_boxMv_eq_trace_pow`: the total of the box of the length `L`
   over the slice, closed with an automorphism `σ` of the slice, is the trace of the `L`-th power
   of the transfer matrix times the matrix of `σ`.
5. `slice_levels`: for automorphisms of the slice that are their own inverses and commute, one
   for each pattern in `(ℤ/2)ⁿ`, there is one list of levels, none negative, each with a pattern
   of signs, that gives the total of every box over the slice closed with every one of them.

6. `two_sum_sq_le`, `turn_costs`, `turn_costs_exp`: WHAT A TURN THAT IS ITS OWN INVERSE COSTS. For
   an automorphism `σ` of the slice that commutes with the moves and is its own inverse, with
   `Z(L)` the total of the box of the length `L` closed straight and `Z_σ(L)` the total of the
   box closed with `σ`: `Z_σ(L) ≤ Z(L)` and `2 Z(2L) ≤ Z(L)² + Z_σ(L)²`. So with
   `D = 2 log Z(L) − log Z(2L)`, the comparison of the straight boxes over the slice:
   `(2 exp (−D) − 1) Z(L)² ≤ Z_σ(L)²`. Where the straight box is cold the turn costs nothing.

A slice that is itself crossed (two copies of a slice, with the way from one copy to the other
through some of its walls) is a finite set of places with three commuting moves, and the change
of the copy is an automorphism of it: the statements hold for it as they stand.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset

namespace Aperanton.SliceTransfer4D

open Aperanton.LatticeGaugeModel4D Aperanton.FifteenDoubles4D

noncomputable section

/-! ## A weight with a finite feature kernel -/

/-- A weight of a square, with finitely many features of a link: the weight of `w u⁻¹` is the sum
over the features of their products at `w` and at `u`. It is a class function and at least one.
Wilson's wave of a representation, cut off at a degree, is such a weight (`wilsonFeat`). -/
structure FeatWeight (G : Type*) [Group G] [TopologicalSpace G] where
  /-- the names of the features -/
  ι : Type
  /-- there are finitely many features -/
  [fin : Fintype ι]
  /-- the features of a link -/
  φ : ι → G → ℝ
  /-- the weight of a square -/
  W : G → ℝ
  /-- the features are continuous -/
  cont : ∀ γ, Continuous (φ γ)
  /-- the weight is the sum of the products of the features -/
  kernel : ∀ w u : G, W (w * u⁻¹) = ∑ γ, φ γ w * φ γ u
  /-- the weight is a class function -/
  conj : ∀ h u : G, W (h * u * h⁻¹) = W u
  /-- the weight is at least one -/
  one_le : ∀ u : G, 1 ≤ W u

attribute [instance] FeatWeight.fin

namespace FeatWeight

variable {G : Type*} [Group G] [TopologicalSpace G] (w : FeatWeight G)

lemma eq_sum (u : G) : w.W u = ∑ γ, w.φ γ u * w.φ γ 1 := by
  have h := w.kernel u 1
  rwa [inv_one, mul_one] at h

lemma continuous_W : Continuous w.W := by
  have h : w.W = fun u => ∑ γ, w.φ γ u * w.φ γ 1 := funext w.eq_sum
  rw [h]
  exact continuous_finsetSum _ fun γ _ => (w.cont γ).mul continuous_const

/-- The weight of a square does not know which way round the square is read. -/
lemma W_inv (u : G) : w.W u⁻¹ = w.W u := by
  have h1 := w.kernel 1 u
  have h2 := w.kernel u 1
  rw [one_mul] at h1
  rw [inv_one, mul_one] at h2
  rw [h1, h2]
  exact Finset.sum_congr rfl fun γ _ => mul_comm _ _

lemma W_nonneg (u : G) : 0 ≤ w.W u := le_trans zero_le_one (w.one_le u)

end FeatWeight

section Wilson

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Wilson's wave of a representation at the setting `β ≥ 0`, cut off at the degree `K`, with the
features of the library. -/
def wilsonFeat {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) : FeatWeight G where
  ι := PolyMode d K
  φ := polyModeFn G R β
  W := wPoly G R β K
  cont := continuous_polyModeFn G R β
  kernel := wPoly_mul_inv_eq_sum G R hβ
  conj := wPoly_conj G R β K
  one_le := fun u => (wPoly_bounds G R hβ K u).1

end Wilson

/-! ## Boxes as sets of places with four moves -/

section Boxes

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The weight of a field on places with four moves: the weight on every square. -/
def wboxWeight (w : FeatWeight G) {V : Type*} [Fintype V] (mv : Fin 4 → V → V)
    (U : V × Fin 4 → G) : ℝ :=
  ∏ p : V × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
    w.W (FifteenDoubles4D.hol mv U p.1 p.2.1.1 p.2.1.2)

/-- The total of a box, given as places with four moves, for a weight with a feature kernel. -/
def wtotal (w : FeatWeight G) {V : Type*} [Fintype V] (mv : Fin 4 → V → V) : ℝ :=
  ∫ U : V × Fin 4 → G, wboxWeight w mv U ∂(Measure.pi fun _ => probHaar G)

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
lemma continuous_wboxWeight (w : FeatWeight G) {V : Type*} [Fintype V] (mv : Fin 4 → V → V) :
    Continuous (wboxWeight w mv) := by
  unfold wboxWeight
  refine continuous_finsetProd Finset.univ fun p _ => w.continuous_W.comp ?_
  exact (((continuous_apply (p.1, p.2.1.1)).mul (continuous_apply (mv p.2.1.1 p.1, p.2.1.2))).mul
    (continuous_apply (mv p.2.1.2 p.1, p.2.1.1)).inv).mul (continuous_apply (p.1, p.2.1.2)).inv

omit [SecondCountableTopology G] in
/-- For Wilson's wave cut off at a degree it is the total of the library. -/
lemma wtotal_wilsonFeat {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ)
    {V : Type*} [Fintype V] (mv : Fin 4 → V → V) :
    wtotal (wilsonFeat G R hβ K) mv = total G R β K mv := rfl

/-- The total of a box is at least one. -/
lemma one_le_wtotal (w : FeatWeight G) {V : Type*} [Fintype V] (mv : Fin 4 → V → V) :
    1 ≤ wtotal w mv := by
  have hpt : ∀ U : V × Fin 4 → G, 1 ≤ wboxWeight w mv U := fun U => by
    unfold wboxWeight
    exact Finset.one_le_prod₀ fun p _ => w.one_le _
  have hint : Integrable (wboxWeight w mv) (Measure.pi fun _ : V × Fin 4 => probHaar G) :=
    (continuous_wboxWeight w mv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono (integrable_const (1 : ℝ)) hint hpt
  simpa [wtotal, integral_const] using hmono

omit [SecondCountableTopology G] in
/-- **THE TOTAL DOES NOT KNOW THE NAMES OF THE PLACES, NOR WHICH MOVE IS CALLED TIME.** -/
theorem wtotal_relabel (w : FeatWeight G) {V V' : Type*} [Fintype V] [Fintype V']
    (mv : Fin 4 → V → V) (mv' : Fin 4 → V' → V') (f : V ≃ V')
    (σ : Equiv.Perm (Fin 4)) (h : ∀ μ x, f (mv μ x) = mv' (σ μ) (f x)) :
    wtotal w mv = wtotal w mv' := by
  let e : V × Fin 4 ≃ V' × Fin 4 := f.prodCongr σ
  let me : (V × Fin 4 → G) ≃ᵐ (V' × Fin 4 → G) := MeasurableEquiv.piCongrLeft (fun _ => G) e
  have hmp : MeasurePreserving me (Measure.pi fun _ : V × Fin 4 => probHaar G)
      (Measure.pi fun _ : V' × Fin 4 => probHaar G) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => probHaar G) e
  have hev : ∀ (U : V × Fin 4 → G) x μ, me U (f x, σ μ) = U (x, μ) := fun U x μ =>
    Equiv.piCongrLeft_apply_apply (fun _ => G) e U (x, μ)
  have hh : ∀ (U : V × Fin 4 → G) x μ ν,
      FifteenDoubles4D.hol mv' (me U) (f x) (σ μ) (σ ν) = FifteenDoubles4D.hol mv U x μ ν := by
    intro U x μ ν
    simp only [FifteenDoubles4D.hol, ← h, hev]
  have hw : ∀ U : V × Fin 4 → G, wboxWeight w mv' (me U) = wboxWeight w mv U := by
    intro U
    unfold wboxWeight
    rw [← Equiv.prod_comp (f.prodCongr (permPlane4D σ))]
    refine Finset.prod_congr rfl fun p _ => ?_
    rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
    by_cases hlt : σ a < σ b
    · have he : (f.prodCongr (permPlane4D σ)) (x, ⟨(a, b), hab⟩) = (f x, ⟨(σ a, σ b), hlt⟩) := by
        simp [permPlane4D, hlt]
      rw [he]; dsimp only; rw [hh]
    · have hgt : σ b < σ a := lt_of_le_of_ne (not_lt.mp hlt)
        (fun heq => (ne_of_lt hab) (σ.injective heq.symm))
      have he : (f.prodCongr (permPlane4D σ)) (x, ⟨(a, b), hab⟩) = (f x, ⟨(σ b, σ a), hgt⟩) := by
        simp [permPlane4D, hlt]
      rw [he]; dsimp only; rw [hh, FifteenDoubles4D.hol_inv mv U x a b, w.W_inv]
  unfold wtotal
  rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => (hw U).symm)

omit [SecondCountableTopology G] in
/-- **THE SAME WAYS HOME, THE SAME BOX.** `c d` is the place that is reached by the walk `d`. Two
boxes have the same total when the walks that end at one place in the first are, with the axes
renamed by `σ`, the walks that end at one place in the second. -/
theorem wtotal_eq_of_reach (w : FeatWeight G) {V V' : Type*} [Fintype V] [Fintype V']
    (mv : Fin 4 → V → V) (mv' : Fin 4 → V' → V') (c : (Fin 4 → ℤ) → V)
    (c' : (Fin 4 → ℤ) → V') (hc : Function.Surjective c) (hc' : Function.Surjective c')
    (hs : ∀ μ d, c (d + Pi.single μ 1) = mv μ (c d))
    (hs' : ∀ μ d, c' (d + Pi.single μ 1) = mv' μ (c' d)) (σ : Equiv.Perm (Fin 4))
    (hker : ∀ d d', c d = c d' ↔ c' (d ∘ σ.symm) = c' (d' ∘ σ.symm)) :
    wtotal w mv = wtotal w mv' := by
  let f0 : V → V' := fun x => c' ((Function.surjInv hc x) ∘ σ.symm)
  have hf0 : ∀ d, f0 (c d) = c' (d ∘ σ.symm) := fun d =>
    (hker _ _).mp (Function.surjInv_eq hc _)
  have hinj : Function.Injective f0 := by
    intro x y hxy
    obtain ⟨d, rfl⟩ := hc x
    obtain ⟨d', rfl⟩ := hc y
    rw [hf0, hf0] at hxy
    exact (hker _ _).mpr hxy
  have hsur : Function.Surjective f0 := by
    intro y
    obtain ⟨d, rfl⟩ := hc' y
    refine ⟨c (d ∘ σ), ?_⟩
    rw [hf0]
    congr 1
    funext a; simp
  refine wtotal_relabel w _ _ (Equiv.ofBijective f0 ⟨hinj, hsur⟩) σ fun μ x => ?_
  obtain ⟨d, rfl⟩ := hc x
  change f0 (mv μ (c d)) = mv' (σ μ) (f0 (c d))
  rw [← hs, hf0, hf0, ← hs']
  congr 1
  funext a
  simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply]
  congr 2
  rw [Equiv.symm_apply_eq]

end Boxes

/-! ## A slice: places with three moves -/

section SliceAlgebra

variable {H : Type*} [Group H] {S : Type*}

/-- the product round one square of a slice with three moves -/
def hol3 (sm : Fin 3 → S → S) (V : S × Fin 3 → H)
    (p : S × { ab : Fin 3 × Fin 3 // ab.1 < ab.2 }) : H :=
  V (p.1, p.2.1.1) * V (sm p.2.1.1 p.1, p.2.1.2) * (V (sm p.2.1.2 p.1, p.2.1.1))⁻¹ *
    (V (p.1, p.2.1.2))⁻¹

/-- a change of gauge at the places of a slice -/
def gauge3 (sm : Fin 3 → S → S) (g : S → H) (V : S × Fin 3 → H) : S × Fin 3 → H :=
  fun e => g e.1 * V e * (g (sm e.2 e.1))⁻¹

lemma gauge3_one (sm : Fin 3 → S → S) (V : S × Fin 3 → H) :
    gauge3 sm (1 : S → H) V = V := by
  ext e; simp [gauge3]

lemma gauge3_mul (sm : Fin 3 → S → S) (g h : S → H) (V : S × Fin 3 → H) :
    gauge3 sm (g * h) V = gauge3 sm g (gauge3 sm h V) := by
  ext e; simp [gauge3, mul_assoc]

/-- Where the moves commute, a change of gauge turns the product round a square at its corner. -/
lemma hol3_gauge3 (sm : Fin 3 → S → S) (hc : ∀ a b x, sm a (sm b x) = sm b (sm a x))
    (g : S → H) (V : S × Fin 3 → H) (p : S × { ab : Fin 3 × Fin 3 // ab.1 < ab.2 }) :
    hol3 sm (gauge3 sm g V) p = g p.1 * hol3 sm V p * (g p.1)⁻¹ := by
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  simp only [hol3, gauge3]
  rw [hc b a x]
  group

/-- an automorphism of the slice, on its links -/
def mapLink (σ : S ≃ S) : S × Fin 3 ≃ S × Fin 3 := σ.prodCongr (Equiv.refl _)

lemma mapLink_apply (σ : S ≃ S) (e : S × Fin 3) : mapLink σ e = (σ e.1, e.2) := rfl

/-- a state of the slice, carried along by an automorphism -/
def mapMode {ι : Type*} (σ : S ≃ S) (Γ : S × Fin 3 → ι) : S × Fin 3 → ι :=
  Γ ∘ (mapLink σ).symm

lemma mapMode_refl {ι : Type*} (Γ : S × Fin 3 → ι) : mapMode (Equiv.refl S) Γ = Γ := by
  funext e
  rfl

lemma mapMode_trans {ι : Type*} (σ τ : S ≃ S) (Γ : S × Fin 3 → ι) :
    mapMode (σ.trans τ) Γ = mapMode τ (mapMode σ Γ) := by
  funext e
  rfl

end SliceAlgebra

section Slice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {S : Type*}

/-- a change of gauge, as a homeomorphism of the fields of the slice -/
def gaugeHomeo3 (sm : Fin 3 → S → S) (g : S → G) : (S × Fin 3 → G) ≃ₜ (S × Fin 3 → G) where
  toFun := gauge3 sm g
  invFun := gauge3 sm g⁻¹
  left_inv V := by rw [← gauge3_mul, inv_mul_cancel, gauge3_one]
  right_inv V := by rw [← gauge3_mul, mul_inv_cancel, gauge3_one]
  continuous_toFun := continuous_pi fun e =>
    ((continuous_const.mul (continuous_apply e)).mul continuous_const)
  continuous_invFun := continuous_pi fun e =>
    ((continuous_const.mul (continuous_apply e)).mul continuous_const)

lemma measurePreserving_gauge3 [Fintype S] (sm : Fin 3 → S → S) (g : S → G) :
    MeasurePreserving (gauge3 sm g) (Measure.pi fun _ : S × Fin 3 => probHaar G)
      (Measure.pi fun _ : S × Fin 3 => probHaar G) := by
  have hmeas : Measurable (gauge3 sm g : (S × Fin 3 → G) → (S × Fin 3 → G)) :=
    (gaugeHomeo3 sm g).continuous.measurable
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (gauge3 sm g) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e : S × Fin 3 =>
        (fun u : G => g e.1 * u * (g (sm e.2 e.1))⁻¹) ⁻¹' (s e)) := by
    ext V; simp [gauge3]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hm_bi : Measurable (fun u : G => g e.1 * u * (g (sm e.2 e.1))⁻¹) :=
    (measurable_const_mul (g e.1)).mul_const (g (sm e.2 e.1))⁻¹
  have hmp_e : MeasurePreserving (fun u : G => g e.1 * u * (g (sm e.2 e.1))⁻¹)
      (probHaar G) (probHaar G) := by
    refine ⟨hm_bi, ?_⟩
    have hcomp : (fun u : G => g e.1 * u * (g (sm e.2 e.1))⁻¹) =
        (fun x : G => x * (g (sm e.2 e.1))⁻¹) ∘ (fun u : G => g e.1 * u) := by
      ext u; simp
    rw [hcomp, ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      probHaar_mul_left G (g e.1), probHaar_mul_right G (g (sm e.2 e.1))⁻¹]
  exact hmp_e.measure_preimage (hs e).nullMeasurableSet

lemma measurePreserving_site_mul_right [Fintype S] (h : S → G) :
    MeasurePreserving (fun g : S → G => g * h) (Measure.pi fun _ : S => probHaar G)
      (Measure.pi fun _ : S => probHaar G) := by
  have hm : Measurable (fun g : S → G => g * h) := (continuous_id.mul continuous_const).measurable
  refine ⟨hm, ?_⟩
  exact map_mul_right_eq_self (Measure.pi fun _ : S => probHaar G) h

lemma measurePreserving_site_inv [Fintype S] :
    MeasurePreserving (Inv.inv : (S → G) → (S → G)) (Measure.pi fun _ : S => probHaar G)
      (Measure.pi fun _ : S => probHaar G) := by
  refine ⟨continuous_inv.measurable, ?_⟩
  exact Measure.inv_eq_self (Measure.pi fun _ : S => probHaar G)

/-- the weight of the squares of a slice -/
def spatW (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S) (V : S × Fin 3 → G) : ℝ :=
  ∏ p : S × { ab : Fin 3 × Fin 3 // ab.1 < ab.2 }, w.W (hol3 sm V p)

/-- its square root: one half for the step before and one half for the step after -/
def halfSpat (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S) (V : S × Fin 3 → G) : ℝ :=
  Real.sqrt (spatW w sm V)

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
lemma continuous_halfSpat (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S) :
    Continuous (halfSpat w sm : (S × Fin 3 → G) → ℝ) := by
  unfold halfSpat spatW
  refine Real.continuous_sqrt.comp (continuous_finsetProd _ fun p _ => ?_)
  have hhol : Continuous (fun V : S × Fin 3 → G => hol3 sm V p) :=
    (((continuous_apply (p.1, p.2.1.1)).mul
      (continuous_apply (sm p.2.1.1 p.1, p.2.1.2))).mul
      (continuous_apply (sm p.2.1.2 p.1, p.2.1.1)).inv).mul
      (continuous_apply (p.1, p.2.1.2)).inv
  exact w.continuous_W.comp hhol

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma halfSpat_sq (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S) (V : S × Fin 3 → G) :
    halfSpat w sm V * halfSpat w sm V = spatW w sm V := by
  apply Real.mul_self_sqrt
  exact Finset.prod_nonneg fun p _ => w.W_nonneg _

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma halfSpat_gauge3 (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S)
    (hc : ∀ a b x, sm a (sm b x) = sm b (sm a x)) (g : S → G) (V : S × Fin 3 → G) :
    halfSpat w sm (gauge3 sm g V) = halfSpat w sm V := by
  unfold halfSpat spatW
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [hol3_gauge3 sm hc, w.conj]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma halfSpat_map (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S) (σ : S ≃ S)
    (hσ : ∀ a x, σ (sm a x) = sm a (σ x)) (V : S × Fin 3 → G) :
    halfSpat w sm (V ∘ mapLink σ) = halfSpat w sm V := by
  unfold halfSpat spatW
  congr 1
  rw [← Equiv.prod_comp (σ.prodCongr (Equiv.refl _))
    (fun p : S × { ab : Fin 3 × Fin 3 // ab.1 < ab.2 } => w.W (hol3 sm V p))]
  refine Finset.prod_congr rfl fun p _ => ?_
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  simp only [hol3, Function.comp_apply, mapLink_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, hσ]

/-- the feature of a state of the slice: the half weight of its squares times the features of its
links -/
def rawFeat (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S) (Γ : S × Fin 3 → w.ι)
    (V : S × Fin 3 → G) : ℝ :=
  halfSpat w sm V * ∏ e : S × Fin 3, w.φ (Γ e) (V e)

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
lemma continuous_rawFeat (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S)
    (Γ : S × Fin 3 → w.ι) : Continuous (rawFeat w sm Γ : (S × Fin 3 → G) → ℝ) :=
  (continuous_halfSpat w sm).mul
    (continuous_finsetProd _ fun e _ => (w.cont (Γ e)).comp (continuous_apply e))

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma rawFeat_map (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S) (σ : S ≃ S)
    (hσ : ∀ a x, σ (sm a x) = sm a (σ x)) (Γ : S × Fin 3 → w.ι) (V : S × Fin 3 → G) :
    rawFeat w sm Γ (V ∘ mapLink σ) = rawFeat w sm (mapMode σ Γ) V := by
  unfold rawFeat
  rw [halfSpat_map w sm σ hσ, ← Equiv.prod_comp (mapLink σ)
    (fun e => w.φ (mapMode σ Γ e) (V e))]
  simp only [mapMode, Function.comp_apply, Equiv.symm_apply_apply]

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
lemma continuous_gauge3_pair (sm : Fin 3 → S → S) :
    Continuous (fun p : (S → G) × (S × Fin 3 → G) => gauge3 sm p.1 p.2) :=
  continuous_pi fun e =>
    (((continuous_apply e.1).comp continuous_fst).mul
      ((continuous_apply e).comp continuous_snd)).mul
      (((continuous_apply (sm e.2 e.1)).comp continuous_fst).inv)

/-- the feature of a state, averaged over the changes of gauge of the slice -/
def avgFeat (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S) (Γ : S × Fin 3 → w.ι)
    (V : S × Fin 3 → G) : ℝ :=
  ∫ g : S → G, rawFeat w sm Γ (gauge3 sm g V) ∂(Measure.pi fun _ : S => probHaar G)

lemma continuous_avgFeat (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S)
    (Γ : S × Fin 3 → w.ι) : Continuous (avgFeat w sm Γ : (S × Fin 3 → G) → ℝ) :=
  continuous_integral_compact (Measure.pi fun _ : S => probHaar G)
    (fun V g => rawFeat w sm Γ (gauge3 sm g V))
    ((continuous_rawFeat w sm Γ).comp
      ((continuous_gauge3_pair sm).comp (continuous_snd.prodMk continuous_fst)))

lemma avgFeat_gauge3 (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S)
    (Γ : S × Fin 3 → w.ι) (h : S → G) (V : S × Fin 3 → G) :
    avgFeat w sm Γ (gauge3 sm h V) = avgFeat w sm Γ V := by
  unfold avgFeat
  simp_rw [← gauge3_mul]
  let me : (S → G) ≃ᵐ (S → G) := (Homeomorph.mulRight h).toMeasurableEquiv
  have hmp : MeasurePreserving me (Measure.pi fun _ : S => probHaar G)
      (Measure.pi fun _ : S => probHaar G) := measurePreserving_site_mul_right h
  conv_rhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  rfl

omit [SecondCountableTopology G] in
lemma avgFeat_map (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S) (σ : S ≃ S)
    (hσ : ∀ a x, σ (sm a x) = sm a (σ x)) (Γ : S × Fin 3 → w.ι) (V : S × Fin 3 → G) :
    avgFeat w sm Γ (V ∘ mapLink σ) = avgFeat w sm (mapMode σ Γ) V := by
  unfold avgFeat
  rw [← integral_move G σ (fun g => rawFeat w sm Γ (gauge3 sm g (V ∘ mapLink σ)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  dsimp only
  rw [← rawFeat_map w sm σ hσ]
  congr 1
  funext e
  simp only [gauge3, Function.comp_apply, mapLink_apply, hσ]

/-- **THE TRANSFER MATRIX OF A SLICE**, on its states: a feature for every link. -/
def gram (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S) :
    Matrix (S × Fin 3 → w.ι) (S × Fin 3 → w.ι) ℝ :=
  fun Γ Δ => ∫ V : S × Fin 3 → G, avgFeat w sm Γ V * avgFeat w sm Δ V
    ∂(Measure.pi fun _ : S × Fin 3 => probHaar G)

omit [SecondCountableTopology G] in
lemma gram_isHermitian (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S) :
    (gram w sm).IsHermitian := by
  ext Γ Δ
  simp only [Matrix.conjTranspose_apply, star_trivial, gram]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => mul_comm _ _)

omit [SecondCountableTopology G] in
/-- The slice looks the same after an automorphism: carrying both states along changes no
entry. -/
lemma gram_map (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S) (σ : S ≃ S)
    (hσ : ∀ a x, σ (sm a x) = sm a (σ x)) (Γ Δ : S × Fin 3 → w.ι) :
    gram w sm (mapMode σ Γ) (mapMode σ Δ) = gram w sm Γ Δ := by
  unfold gram
  rw [← integral_move G (mapLink σ) (fun V => avgFeat w sm Γ V * avgFeat w sm Δ V)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  dsimp only
  rw [avgFeat_map w sm σ hσ, avgFeat_map w sm σ hσ]

lemma integral_raw_mul_avg_eq_gram (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S)
    (Γ Δ : S × Fin 3 → w.ι) :
    (∫ V : S × Fin 3 → G, rawFeat w sm Γ V * avgFeat w sm Δ V
      ∂(Measure.pi fun _ : S × Fin 3 => probHaar G)) = gram w sm Γ Δ := by
  have hinv : ∀ h : S → G,
      (∫ V : S × Fin 3 → G, rawFeat w sm Γ V * avgFeat w sm Δ V
        ∂(Measure.pi fun _ : S × Fin 3 => probHaar G)) =
      ∫ V : S × Fin 3 → G, rawFeat w sm Γ (gauge3 sm h V) * avgFeat w sm Δ V
        ∂(Measure.pi fun _ : S × Fin 3 => probHaar G) := by
    intro h
    let me := (gaugeHomeo3 sm h).toMeasurableEquiv
    have hmp : MeasurePreserving me (Measure.pi fun _ : S × Fin 3 => probHaar G)
        (Measure.pi fun _ : S × Fin 3 => probHaar G) := measurePreserving_gauge3 sm h
    conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    change rawFeat w sm Γ (gauge3 sm h V) * avgFeat w sm Δ (gauge3 sm h V) = _
    rw [avgFeat_gauge3 w sm Δ h V]
  have hconst_int :
      (∫ V : S × Fin 3 → G, rawFeat w sm Γ V * avgFeat w sm Δ V
        ∂(Measure.pi fun _ : S × Fin 3 => probHaar G)) =
      ∫ h : S → G,
        (∫ V : S × Fin 3 → G, rawFeat w sm Γ (gauge3 sm h V) * avgFeat w sm Δ V
          ∂(Measure.pi fun _ : S × Fin 3 => probHaar G))
        ∂(Measure.pi fun _ : S => probHaar G) := by
    simp_rw [← hinv]
    simp
  rw [hconst_int]
  have hcont_prod : Continuous (fun p : (S → G) × (S × Fin 3 → G) =>
      rawFeat w sm Γ (gauge3 sm p.1 p.2) * avgFeat w sm Δ p.2) :=
    ((continuous_rawFeat w sm Γ).comp (continuous_gauge3_pair sm)).mul
      ((continuous_avgFeat w sm Δ).comp continuous_snd)
  have hint_prod : Integrable (fun p : (S → G) × (S × Fin 3 → G) =>
      rawFeat w sm Γ (gauge3 sm p.1 p.2) * avgFeat w sm Δ p.2)
      ((Measure.pi fun _ : S => probHaar G).prod
        (Measure.pi fun _ : S × Fin 3 => probHaar G)) :=
    hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_integral_swap hint_prod]
  unfold gram avgFeat
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  dsimp only
  rw [MeasureTheory.integral_mul_const]

open Matrix in
lemma gram_eigenvalues_nonneg (w : FeatWeight G) [Fintype S] [DecidableEq S]
    (sm : Fin 3 → S → S) [DecidableEq (S × Fin 3 → w.ι)] (i : S × Fin 3 → w.ι) :
    0 ≤ (gram_isHermitian w sm).eigenvalues i := by
  set T := gram w sm
  set hT := gram_isHermitian w sm
  set U : Matrix (S × Fin 3 → w.ι) (S × Fin 3 → w.ι) ℝ := hT.eigenvectorUnitary.1
  have hspec : T = U * diagonal hT.eigenvalues * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      hT.spectral_theorem
  have hUU : Uᴴ * U = 1 := (Unitary.mem_iff.mp hT.eigenvectorUnitary.2).1
  have hdiag : Uᴴ * T * U = diagonal hT.eigenvalues := by
    calc Uᴴ * T * U = Uᴴ * (U * diagonal hT.eigenvalues * Uᴴ) * U := by rw [hspec]
      _ = (Uᴴ * U) * diagonal hT.eigenvalues * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal hT.eigenvalues := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hii : hT.eigenvalues i = (Uᴴ * T * U) i i := by
    rw [hdiag, diagonal_apply_eq]
  rw [hii]
  have hexp : (Uᴴ * T * U) i i =
      ∑ Γ : S × Fin 3 → w.ι, ∑ Δ : S × Fin 3 → w.ι, U Γ i * T Γ Δ * U Δ i := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hexp]
  have hint_fn : ∀ Γ Δ : S × Fin 3 → w.ι,
      Integrable (fun V : S × Fin 3 → G =>
        U Γ i * (avgFeat w sm Γ V * avgFeat w sm Δ V) * U Δ i)
        (Measure.pi fun _ : S × Fin 3 => probHaar G) := fun Γ Δ =>
    ((continuous_const.mul ((continuous_avgFeat w sm Γ).mul
      (continuous_avgFeat w sm Δ))).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpull : (∑ Γ : S × Fin 3 → w.ι, ∑ Δ : S × Fin 3 → w.ι, U Γ i * T Γ Δ * U Δ i) =
      ∫ V : S × Fin 3 → G,
        (∑ Γ : S × Fin 3 → w.ι, U Γ i * avgFeat w sm Γ V) ^ 2
        ∂(Measure.pi fun _ : S × Fin 3 => probHaar G) := by
    have hstep1 : ∀ Γ : S × Fin 3 → w.ι,
        (∑ Δ : S × Fin 3 → w.ι, U Γ i * T Γ Δ * U Δ i) =
        ∫ V : S × Fin 3 → G,
          (∑ Δ : S × Fin 3 → w.ι,
            U Γ i * (avgFeat w sm Γ V * avgFeat w sm Δ V) * U Δ i)
          ∂(Measure.pi fun _ : S × Fin 3 => probHaar G) := by
      intro Γ
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun Δ _ => hint_fn Γ Δ)]
      refine Finset.sum_congr rfl fun Δ _ => ?_
      dsimp only [T, gram]
      rw [← integral_const_mul, ← integral_mul_const]
    simp_rw [hstep1]
    rw [← MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ =>
      MeasureTheory.integrable_finsetSum Finset.univ (fun Δ _ => hint_fn Γ Δ))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    dsimp only
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Δ _ => by ring
  rw [hpull]
  exact integral_nonneg fun V => sq_nonneg _

/-- **THE TRANSFER MATRIX OF A SLICE IS NOT NEGATIVE.** -/
lemma gram_posSemidef (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S) :
    (gram w sm).PosSemidef := by
  classical
  exact (gram_isHermitian w sm).posSemidef_iff_eigenvalues_nonneg.mpr
    (fun i => gram_eigenvalues_nonneg w sm i)

end Slice

/-! ## The box over a slice, closed with an automorphism of the slice -/

section BoxOverSlice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {S : Type*}

/-- The moves of the box of the length `L` over a slice with the moves `sm`, when the slice is
mapped by `σ` as the time closes. -/
def boxMv (L : ℕ) (sm : Fin 3 → S → S) (σ : S → S) (μ : Fin 4) (z : ZMod L × S) : ZMod L × S :=
  Fin.cases (motive := fun _ => ZMod L × S)
    (z.1 + 1, if z.1 + 1 = 0 then σ z.2 else z.2) (fun a => (z.1, sm a z.2)) μ

lemma boxMv_zero (L : ℕ) (sm : Fin 3 → S → S) (σ : S → S) (t : ZMod L) (x : S) :
    boxMv L sm σ 0 (t, x) = (t + 1, if t + 1 = 0 then σ x else x) := rfl

lemma boxMv_succ (L : ℕ) (sm : Fin 3 → S → S) (σ : S → S) (a : Fin 3) (t : ZMod L) (x : S) :
    boxMv L sm σ a.succ (t, x) = (t, sm a x) := by
  simp [boxMv]

/-- the links of the box over a slice: those of the time, and those of the slices -/
def linkSplit (L : ℕ) (S : Type*) :
    (ZMod L × S) ⊕ (ZMod L × (S × Fin 3)) ≃ (ZMod L × S) × Fin 4 where
  toFun
    | Sum.inl tx => (tx, 0)
    | Sum.inr txa => ((txa.1, txa.2.1), Fin.succ txa.2.2)
  invFun zμ := Fin.cases (Sum.inl zμ.1) (fun a => Sum.inr (zμ.1.1, (zμ.1.2, a))) zμ.2
  left_inv x := by
    rcases x with ⟨t, x⟩ | ⟨t, ⟨x, a⟩⟩ <;> simp
  right_inv zμ := by
    rcases zμ with ⟨⟨t, x⟩, μ⟩
    refine Fin.cases ?_ (fun a => ?_) μ
    · rfl
    · simp

/-- the squares of the box over a slice: those that stand in the time, and those of the slices -/
def plaqSplit (L : ℕ) (S : Type*) :
    (ZMod L × (S × Fin 3)) ⊕ (ZMod L × (S × { ab : Fin 3 × Fin 3 // ab.1 < ab.2 })) ≃
      (ZMod L × S) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } where
  toFun
    | Sum.inl (t, (x, a)) => ((t, x), planeSplitEquiv (Sum.inl a))
    | Sum.inr (t, (x, ab)) => ((t, x), planeSplitEquiv (Sum.inr ab))
  invFun zp :=
    match planeSplitEquiv.symm zp.2 with
    | Sum.inl a => Sum.inl (zp.1.1, (zp.1.2, a))
    | Sum.inr ab => Sum.inr (zp.1.1, (zp.1.2, ab))
  left_inv x := by
    rcases x with ⟨t, ⟨x, a⟩⟩ | ⟨t, ⟨x, ab⟩⟩ <;> simp
  right_inv zp := by
    rcases zp with ⟨⟨t, x⟩, p⟩
    dsimp only
    rcases h : planeSplitEquiv.symm p with a | ab
    · have hp : p = planeSplitEquiv (Sum.inl a) := by rw [← h, Equiv.apply_symm_apply]
      exact Prod.ext rfl hp.symm
    · have hp : p = planeSplitEquiv (Sum.inr ab) := by rw [← h, Equiv.apply_symm_apply]
      exact Prod.ext rfl hp.symm

lemma plaqSplit_inl (L : ℕ) (t : ZMod L) (x : S) (a : Fin 3) :
    plaqSplit L S (Sum.inl (t, (x, a))) = ((t, x), ⟨(0, Fin.succ a), Fin.succ_pos a⟩) := rfl

lemma plaqSplit_inr (L : ℕ) (t : ZMod L) (x : S)
    (ab : { pq : Fin 3 × Fin 3 // pq.1 < pq.2 }) :
    plaqSplit L S (Sum.inr (t, (x, ab))) =
      ((t, x), ⟨(Fin.succ ab.1.1, Fin.succ ab.1.2), Fin.succ_lt_succ_iff.mpr ab.2⟩) := rfl

/-- the transfer matrix of the slice, with the automorphism put in at its end -/
def gramClosed (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S) (σ : S ≃ S) :
    Matrix (S × Fin 3 → w.ι) (S × Fin 3 → w.ι) ℝ :=
  fun Γ Δ => gram w sm (mapMode σ Γ) Δ

/-- **THE BOX OVER A SLICE, CLOSED WITH AN AUTOMORPHISM, IS A TRACE.** The states go round and
meet themselves carried along by `σ`. The slice is any finite set of places with three commuting
moves. -/
theorem wtotal_boxMv_eq_trace (w : FeatWeight G) [Fintype S] [DecidableEq S]
    (sm : Fin 3 → S → S) (hc : ∀ a b x, sm a (sm b x) = sm b (sm a x)) (σ : S ≃ S)
    (hσ : ∀ a x, σ (sm a x) = sm a (σ x)) (m : ℕ) [DecidableEq (S × Fin 3 → w.ι)] :
    wtotal w (boxMv (m + 1) sm σ) = ((gram w sm) ^ m * gramClosed w sm σ).trace := by
  classical
  set L := m + 1
  have : NeZero L := ⟨Nat.succ_ne_zero m⟩
  let eT : (ZMod L → S → G) ≃ᵐ (ZMod L × S → G) := prodCurryEquiv (ZMod L) S G
  let eS : (ZMod L → S × Fin 3 → G) ≃ᵐ (ZMod L × (S × Fin 3) → G) :=
    prodCurryEquiv (ZMod L) (S × Fin 3) G
  let eSum : (ZMod L × S → G) × (ZMod L × (S × Fin 3) → G) ≃ᵐ
      ((ZMod L × S) ⊕ (ZMod L × (S × Fin 3)) → G) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => G)).symm
  let eLink : ((ZMod L × S) ⊕ (ZMod L × (S × Fin 3)) → G) ≃ᵐ ((ZMod L × S) × Fin 4 → G) :=
    MeasurableEquiv.piCongrLeft (fun _ => G) (linkSplit L S)
  let eAll : (ZMod L → S → G) × (ZMod L → S × Fin 3 → G) ≃ᵐ ((ZMod L × S) × Fin 4 → G) :=
    (eT.prodCongr eS).trans (eSum.trans eLink)
  have hmp_T : MeasurePreserving eT
      (Measure.pi fun _ : ZMod L => Measure.pi fun _ : S => probHaar G)
      (Measure.pi fun _ : ZMod L × S => probHaar G) :=
    measurePreserving_prodCurryEquiv (probHaar G)
  have hmp_S : MeasurePreserving eS
      (Measure.pi fun _ : ZMod L => Measure.pi fun _ : S × Fin 3 => probHaar G)
      (Measure.pi fun _ : ZMod L × (S × Fin 3) => probHaar G) :=
    measurePreserving_prodCurryEquiv (probHaar G)
  have hmp_Sum : MeasurePreserving eSum
      ((Measure.pi fun _ : ZMod L × S => probHaar G).prod
        (Measure.pi fun _ : ZMod L × (S × Fin 3) => probHaar G))
      (Measure.pi fun _ : (ZMod L × S) ⊕ (ZMod L × (S × Fin 3)) => probHaar G) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi_symm (fun _ => probHaar G)
  have hmp_Link : MeasurePreserving eLink
      (Measure.pi fun _ : (ZMod L × S) ⊕ (ZMod L × (S × Fin 3)) => probHaar G)
      (Measure.pi fun _ : (ZMod L × S) × Fin 4 => probHaar G) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => probHaar G) (linkSplit L S)
  have hmp_All : MeasurePreserving eAll
      ((Measure.pi fun _ : ZMod L => Measure.pi fun _ : S => probHaar G).prod
        (Measure.pi fun _ : ZMod L => Measure.pi fun _ : S × Fin 3 => probHaar G))
      (Measure.pi fun _ : (ZMod L × S) × Fin 4 => probHaar G) :=
    (hmp_Link.comp hmp_Sum).comp (hmp_T.prod hmp_S)
  have eval_zero : ∀ (T : ZMod L → S → G) (Sg : ZMod L → S × Fin 3 → G)
      (t : ZMod L) (x : S), eAll (T, Sg) ((t, x), 0) = T t x := by
    intro T Sg t x
    have hl : (((t, x), (0 : Fin 4)) : (ZMod L × S) × Fin 4) = linkSplit L S (Sum.inl (t, x)) :=
      rfl
    rw [hl]
    change Equiv.piCongrLeft (fun _ => G) (linkSplit L S)
      (eSum (eT T, eS Sg)) (linkSplit L S (Sum.inl (t, x))) = T t x
    rw [Equiv.piCongrLeft_apply_apply]
    simp [eSum, eT, prodCurryEquiv, MeasurableEquiv.sumPiEquivProdPi]
  have eval_succ : ∀ (T : ZMod L → S → G) (Sg : ZMod L → S × Fin 3 → G)
      (t : ZMod L) (x : S) (a : Fin 3), eAll (T, Sg) ((t, x), Fin.succ a) = Sg t (x, a) := by
    intro T Sg t x a
    have hl : (((t, x), Fin.succ a) : (ZMod L × S) × Fin 4)
        = linkSplit L S (Sum.inr (t, (x, a))) := rfl
    rw [hl]
    change Equiv.piCongrLeft (fun _ => G) (linkSplit L S)
      (eSum (eT T, eS Sg)) (linkSplit L S (Sum.inr (t, (x, a)))) = Sg t (x, a)
    rw [Equiv.piCongrLeft_apply_apply]
    simp [eSum, eS, prodCurryEquiv, MeasurableEquiv.sumPiEquivProdPi]
  -- what a slice meets after one step
  let Sp : (ZMod L → S × Fin 3 → G) → ZMod L → S × Fin 3 → G := fun Sg t =>
    if t + 1 = 0 then Sg (t + 1) ∘ mapLink σ else Sg (t + 1)
  have hSp : ∀ Sg t x a, Sg (t + 1) (if t + 1 = 0 then σ x else x, a) = Sp Sg t (x, a) := by
    intro Sg t x a
    by_cases h0 : t + 1 = 0
    · simp only [Sp, h0, ite_true, Function.comp_apply, mapLink_apply]
    · simp only [Sp, h0, ite_false]
  have hSph : ∀ Sg t, halfSpat w sm (Sp Sg t) = halfSpat w sm (Sg (t + 1)) := by
    intro Sg t
    by_cases h0 : t + 1 = 0
    · simp only [Sp, h0, ite_true, halfSpat_map w sm σ hσ]
    · simp only [Sp, h0, ite_false]
  have hboltz : ∀ (T : ZMod L → S → G) (Sg : ZMod L → S × Fin 3 → G),
      wboxWeight w (boxMv L sm σ) (eAll (T, Sg)) =
        ∏ t : ZMod L,
          (∑ Γ : S × Fin 3 → w.ι,
            rawFeat w sm Γ (Sp Sg t) * rawFeat w sm Γ (gauge3 sm (T t)⁻¹ (Sg t))) := by
    intro T Sg
    unfold wboxWeight
    rw [← (plaqSplit L S).prod_comp]
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
    have htemp : ∀ t : ZMod L,
        (∏ e : S × Fin 3,
          w.W (FifteenDoubles4D.hol (boxMv L sm σ) (eAll (T, Sg))
            (plaqSplit L S (Sum.inl (t, e))).1
            (plaqSplit L S (Sum.inl (t, e))).2.1.1
            (plaqSplit L S (Sum.inl (t, e))).2.1.2)) =
        ∏ e : S × Fin 3, w.W (Sp Sg t e * (gauge3 sm (T t)⁻¹ (Sg t) e)⁻¹) := by
      intro t
      refine Finset.prod_congr rfl fun ⟨x, a⟩ _ => ?_
      rw [plaqSplit_inl]
      dsimp only [FifteenDoubles4D.hol]
      rw [boxMv_zero, boxMv_succ, eval_zero, eval_succ, eval_zero, eval_succ, hSp Sg t x a]
      have hgrp : T t x * Sp Sg t (x, a) * (T t (sm a x))⁻¹ * (Sg t (x, a))⁻¹ =
          (T t x) * (Sp Sg t (x, a) * (gauge3 sm (T t)⁻¹ (Sg t) (x, a))⁻¹) * (T t x)⁻¹ := by
        dsimp [gauge3]
        group
      rw [hgrp, w.conj]
    have hspat : ∀ t : ZMod L,
        (∏ p3 : S × { ab : Fin 3 × Fin 3 // ab.1 < ab.2 },
          w.W (FifteenDoubles4D.hol (boxMv L sm σ) (eAll (T, Sg))
            (plaqSplit L S (Sum.inr (t, p3))).1
            (plaqSplit L S (Sum.inr (t, p3))).2.1.1
            (plaqSplit L S (Sum.inr (t, p3))).2.1.2)) =
        halfSpat w sm (Sg t) * halfSpat w sm (Sg t) := by
      intro t
      rw [halfSpat_sq w sm (Sg t)]
      unfold spatW
      refine Finset.prod_congr rfl fun ⟨x, ⟨⟨a, b⟩, hab⟩⟩ _ => ?_
      rw [plaqSplit_inr]
      dsimp only [FifteenDoubles4D.hol, hol3]
      rw [boxMv_succ, boxMv_succ, eval_succ, eval_succ, eval_succ, eval_succ]
    simp_rw [htemp, hspat, Finset.prod_mul_distrib]
    have hshift_half : (∏ t : ZMod L, halfSpat w sm (Sg t)) =
        ∏ t : ZMod L, halfSpat w sm (Sp Sg t) := by
      rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod L))]
      exact Finset.prod_congr rfl fun t _ => (hSph Sg t).symm
    conv_lhs =>
      arg 2
      arg 1
      rw [hshift_half]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp_rw [w.kernel]
    have hinv_half : halfSpat w sm (Sg t) =
        halfSpat w sm (gauge3 sm (T t)⁻¹ (Sg t)) :=
      (halfSpat_gauge3 w sm hc (T t)⁻¹ (Sg t)).symm
    conv_lhs =>
      arg 2
      arg 2
      rw [hinv_half]
    calc (∏ e : S × Fin 3, ∑ γ : w.ι,
            w.φ γ (Sp Sg t e) * w.φ γ (gauge3 sm (T t)⁻¹ (Sg t) e)) *
          (halfSpat w sm (Sp Sg t) * halfSpat w sm (gauge3 sm (T t)⁻¹ (Sg t)))
        = (∑ Γ : S × Fin 3 → w.ι, ∏ e : S × Fin 3,
            (w.φ (Γ e) (Sp Sg t e) * w.φ (Γ e) (gauge3 sm (T t)⁻¹ (Sg t) e))) *
          (halfSpat w sm (Sp Sg t) * halfSpat w sm (gauge3 sm (T t)⁻¹ (Sg t))) := by
            rw [Fintype.prod_sum]
      _ = ∑ Γ : S × Fin 3 → w.ι,
            rawFeat w sm Γ (Sp Sg t) * rawFeat w sm Γ (gauge3 sm (T t)⁻¹ (Sg t)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun Γ _ => ?_
            unfold rawFeat
            rw [Finset.prod_mul_distrib]
            ring
  unfold wtotal
  rw [← hmp_All.map_eq, eAll.measurableEmbedding.integral_map]
  have hcont_ts : Continuous (fun p : (ZMod L → S → G) × (ZMod L → S × Fin 3 → G) =>
      wboxWeight w (boxMv L sm σ) (eAll p)) := by
    have heAll_cont : Continuous eAll := by
      have hcT : Continuous eT := by
        change Continuous (fun (T : ZMod L → S → G) (tx : ZMod L × S) => T tx.1 tx.2)
        exact continuous_pi fun tx => (continuous_apply tx.2).comp (continuous_apply tx.1)
      have hcS : Continuous eS := by
        change Continuous (fun (Sg : ZMod L → S × Fin 3 → G) (txa : ZMod L × (S × Fin 3)) =>
          Sg txa.1 txa.2)
        exact continuous_pi fun txa => (continuous_apply txa.2).comp (continuous_apply txa.1)
      have hcSum : Continuous eSum := continuous_pi fun s => by
        rcases s with a | b
        · exact (continuous_apply a).comp continuous_fst
        · exact (continuous_apply b).comp continuous_snd
      have hcLink : Continuous eLink := by
        refine continuous_pi fun e => ?_
        obtain ⟨s, rfl⟩ := (linkSplit L S).surjective e
        have hev : (fun f : (ZMod L × S) ⊕ (ZMod L × (S × Fin 3)) → G =>
            eLink f (linkSplit L S s)) = fun f => f s := by
          ext f
          exact Equiv.piCongrLeft_apply_apply (fun _ => G) (linkSplit L S) f s
        rw [hev]
        exact continuous_apply s
      exact hcLink.comp (hcSum.comp (hcT.prodMap hcS))
    exact (continuous_wboxWeight w (boxMv L sm σ)).comp heAll_cont
  have hint_ts : Integrable (fun p : (ZMod L → S → G) × (ZMod L → S × Fin 3 → G) =>
      wboxWeight w (boxMv L sm σ) (eAll p))
      ((Measure.pi fun _ : ZMod L => Measure.pi fun _ : S => probHaar G).prod
        (Measure.pi fun _ : ZMod L => Measure.pi fun _ : S × Fin 3 => probHaar G)) :=
    hcont_ts.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint_ts]
  -- the state that a slice hands on
  let up : ZMod L → (S × Fin 3 → w.ι) → (S × Fin 3 → w.ι) := fun t Γ =>
    if t + 1 = 0 then mapMode σ Γ else Γ
  have hup : ∀ Sg t Γ, rawFeat w sm Γ (Sp Sg t) = rawFeat w sm (up t Γ) (Sg (t + 1)) := by
    intro Sg t Γ
    by_cases h0 : t + 1 = 0
    · simp only [Sp, up, h0, ite_true, rawFeat_map w sm σ hσ]
    · simp only [Sp, up, h0, ite_false]
  have hinterior : ∀ Sg : ZMod L → S × Fin 3 → G,
      (∫ T : ZMod L → S → G, wboxWeight w (boxMv L sm σ) (eAll (T, Sg))
        ∂(Measure.pi fun _ : ZMod L => Measure.pi fun _ : S => probHaar G)) =
      ∑ Γ : ZMod L → S × Fin 3 → w.ι,
        ∏ t : ZMod L, (rawFeat w sm (up (t - 1) (Γ (t - 1))) (Sg t) *
          avgFeat w sm (Γ t) (Sg t)) := by
    intro Sg
    simp_rw [hboltz _ Sg]
    have hcont_fac : ∀ t : ZMod L, Continuous (fun g : S → G =>
        ∑ Γ : S × Fin 3 → w.ι,
          rawFeat w sm Γ (Sp Sg t) * rawFeat w sm Γ (gauge3 sm g⁻¹ (Sg t))) :=
      fun t => continuous_finsetSum _ fun Γ _ =>
        continuous_const.mul ((continuous_rawFeat w sm Γ).comp
          ((continuous_gauge3_pair sm).comp (continuous_inv.prodMk continuous_const)))
    rw [integral_fintype_pi_prod (Measure.pi fun _ : S => probHaar G) _ hcont_fac]
    have hslice_int : ∀ t : ZMod L,
        (∫ g : S → G,
          (∑ Γ : S × Fin 3 → w.ι,
            rawFeat w sm Γ (Sp Sg t) * rawFeat w sm Γ (gauge3 sm g⁻¹ (Sg t)))
          ∂(Measure.pi fun _ : S => probHaar G)) =
        ∑ Γ : S × Fin 3 → w.ι, rawFeat w sm Γ (Sp Sg t) * avgFeat w sm Γ (Sg t) := by
      intro t
      have hint_g : ∀ Γ : S × Fin 3 → w.ι,
          Integrable (fun g : S → G =>
            rawFeat w sm Γ (Sp Sg t) * rawFeat w sm Γ (gauge3 sm g⁻¹ (Sg t)))
            (Measure.pi fun _ : S => probHaar G) := fun Γ =>
        (continuous_const.mul ((continuous_rawFeat w sm Γ).comp
          ((continuous_gauge3_pair sm).comp
            (continuous_inv.prodMk continuous_const)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ => hint_g Γ)]
      refine Finset.sum_congr rfl fun Γ _ => ?_
      rw [integral_const_mul]
      congr 1
      let meInv : (S → G) ≃ᵐ (S → G) := (Homeomorph.inv (S → G)).toMeasurableEquiv
      have hmpInv : MeasurePreserving meInv (Measure.pi fun _ : S => probHaar G)
          (Measure.pi fun _ : S => probHaar G) := measurePreserving_site_inv
      have hmap_eq : Measure.map meInv (Measure.pi fun _ : S => probHaar G)
          = Measure.pi fun _ : S => probHaar G := hmpInv.map_eq
      unfold avgFeat
      conv_rhs => rw [← hmap_eq, meInv.measurableEmbedding.integral_map]
      rfl
    simp_rw [hslice_int, hup]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun Γ _ => ?_
    rw [Finset.prod_mul_distrib]
    have hreidx : (∏ t : ZMod L, rawFeat w sm (up t (Γ t)) (Sg (t + 1))) =
        ∏ t : ZMod L, rawFeat w sm (up (t - 1) (Γ (t - 1))) (Sg t) := by
      rw [← Equiv.prod_comp (Equiv.subRight (1 : ZMod L))]
      refine Finset.prod_congr rfl fun t _ => ?_
      simp only [Equiv.subRight_apply, sub_add_cancel]
    rw [hreidx, ← Finset.prod_mul_distrib]
  simp_rw [hinterior]
  have hint_S_term : ∀ Γ : ZMod L → S × Fin 3 → w.ι,
      Integrable (fun Sg : ZMod L → S × Fin 3 → G =>
        ∏ t : ZMod L, (rawFeat w sm (up (t - 1) (Γ (t - 1))) (Sg t) *
          avgFeat w sm (Γ t) (Sg t)))
        (Measure.pi fun _ : ZMod L => Measure.pi fun _ : S × Fin 3 => probHaar G) := fun Γ =>
    (continuous_finsetProd _ fun t _ =>
      (((continuous_rawFeat w sm (up (t - 1) (Γ (t - 1)))).comp (continuous_apply t)).mul
        ((continuous_avgFeat w sm (Γ t)).comp
          (continuous_apply t)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ => hint_S_term Γ)]
  have hS_eval : ∀ Γ : ZMod L → S × Fin 3 → w.ι,
      (∫ Sg : ZMod L → S × Fin 3 → G,
        (∏ t : ZMod L, (rawFeat w sm (up (t - 1) (Γ (t - 1))) (Sg t) *
          avgFeat w sm (Γ t) (Sg t)))
        ∂(Measure.pi fun _ : ZMod L => Measure.pi fun _ : S × Fin 3 => probHaar G)) =
      ∏ t : ZMod L, gram w sm (up t (Γ t)) (Γ (t + 1)) := by
    intro Γ
    rw [integral_fintype_pi_prod (Measure.pi fun _ : S × Fin 3 => probHaar G)
      (fun t V => rawFeat w sm (up (t - 1) (Γ (t - 1))) V * avgFeat w sm (Γ t) V)
      (fun t => (continuous_rawFeat w sm (up (t - 1) (Γ (t - 1)))).mul
        (continuous_avgFeat w sm (Γ t)))]
    simp_rw [integral_raw_mul_avg_eq_gram w sm]
    rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod L))]
    refine Finset.prod_congr rfl fun t _ => ?_
    dsimp
    rw [add_sub_cancel_right]
  simp_rw [hS_eval]
  rw [cycles_last]
  refine Finset.sum_congr rfl fun Γ _ => Finset.prod_congr rfl fun t _ => ?_
  by_cases h0 : t + 1 = 0
  · simp only [up, h0, ite_true, gramClosed]
  · simp only [up, h0, ite_false]

/-- an automorphism of the slice as a matrix on its states -/
def closeMat {ι : Type*} (σ : S ≃ S) [DecidableEq (S × Fin 3 → ι)] :
    Matrix (S × Fin 3 → ι) (S × Fin 3 → ι) ℝ :=
  fun Γ Δ => if Δ = mapMode σ Γ then 1 else 0

lemma closeMat_mul {ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    [DecidableEq (S × Fin 3 → ι)] (σ : S ≃ S)
    (A : Matrix (S × Fin 3 → ι) (S × Fin 3 → ι) ℝ) (Γ Δ : S × Fin 3 → ι) :
    (closeMat σ * A : Matrix (S × Fin 3 → ι) (S × Fin 3 → ι) ℝ) Γ Δ = A (mapMode σ Γ) Δ := by
  rw [Matrix.mul_apply]
  simp only [closeMat, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (mapMode σ Γ)]
  simp

lemma closeMat_refl {ι : Type*} [DecidableEq (S × Fin 3 → ι)] :
    closeMat (ι := ι) (Equiv.refl S) = 1 := by
  ext Γ Δ
  rw [Matrix.one_apply, closeMat, mapMode_refl]
  simp only [eq_comm]

lemma closeMat_trans {ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    [DecidableEq (S × Fin 3 → ι)] (σ τ : S ≃ S) :
    closeMat (ι := ι) (σ.trans τ) = closeMat σ * closeMat τ := by
  ext Γ Δ
  rw [closeMat_mul]
  simp only [closeMat, mapMode_trans]

lemma closeMat_transpose {ι : Type*} [DecidableEq (S × Fin 3 → ι)] (σ : S ≃ S)
    (hs : σ.trans σ = Equiv.refl S) : (closeMat (ι := ι) σ).transpose = closeMat σ := by
  ext Γ Δ
  simp only [Matrix.transpose_apply, closeMat]
  have h : ∀ A B : S × Fin 3 → ι, A = mapMode σ B → B = mapMode σ A := by
    rintro A B rfl
    rw [← mapMode_trans, hs, mapMode_refl]
  by_cases h1 : Γ = mapMode σ Δ
  · rw [ite_eq_left h1, ite_eq_left (h _ _ h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (h _ _ h2))]

omit [SecondCountableTopology G] in
/-- The automorphism commutes with the transfer matrix. -/
lemma closeMat_comm (w : FeatWeight G) [Fintype S] [DecidableEq S] (sm : Fin 3 → S → S)
    (σ : S ≃ S) (hσ : ∀ a x, σ (sm a x) = sm a (σ x)) [DecidableEq (S × Fin 3 → w.ι)] :
    closeMat σ * gram w sm = gram w sm * closeMat σ := by
  ext Γ Δ
  rw [closeMat_mul, Matrix.mul_apply]
  have h : ∀ Ξ : S × Fin 3 → w.ι, gram w sm Γ Ξ * closeMat σ Ξ Δ
      = if Ξ = mapMode σ.symm Δ then gram w sm Γ Ξ else 0 := by
    intro Ξ
    have hiff : Δ = mapMode σ Ξ ↔ Ξ = mapMode σ.symm Δ := by
      constructor
      · rintro rfl; rw [← mapMode_trans, Equiv.self_trans_symm, mapMode_refl]
      · rintro rfl; rw [← mapMode_trans, Equiv.symm_trans_self, mapMode_refl]
    simp only [closeMat, hiff, mul_ite, mul_one, mul_zero]
  simp_rw [h]
  rw [Finset.sum_ite_eq' Finset.univ (mapMode σ.symm Δ)]
  simp only [Finset.mem_univ, ite_true]
  rw [← gram_map w sm σ hσ Γ, ← mapMode_trans, Equiv.symm_trans_self, mapMode_refl]

/-- **THE BOX OVER A SLICE IS THE TRACE OF A POWER TIMES THE AUTOMORPHISM.** -/
theorem wtotal_boxMv_eq_trace_pow (w : FeatWeight G) [Fintype S] [DecidableEq S]
    (sm : Fin 3 → S → S) (hc : ∀ a b x, sm a (sm b x) = sm b (sm a x)) (σ : S ≃ S)
    (hσ : ∀ a x, σ (sm a x) = sm a (σ x)) (L : ℕ) [NeZero L]
    [DecidableEq (S × Fin 3 → w.ι)] :
    wtotal w (boxMv L sm σ) = ((gram w sm) ^ L * closeMat σ).trace := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.ne L; omega⟩
  have h1 : gramClosed w sm σ = gram w sm * closeMat σ := by
    rw [← closeMat_comm w sm σ hσ]
    ext Γ Δ
    rw [closeMat_mul]; rfl
  rw [wtotal_boxMv_eq_trace w sm hc σ hσ m, h1, pow_succ, Matrix.mul_assoc]

/-- **THE LEVELS OF A SLICE, EACH WITH ITS SIGNS.** Let `ρ h`, for the patterns `h` of `(ℤ/2)ⁿ`, be
automorphisms of a finite slice with three commuting moves, with `ρ 0` the identity and
`ρ (h + k)` the one after the other. Then one list of levels, none negative, each with its pattern
of signs, gives the total of every box over the slice that is closed with any of them. -/
theorem slice_levels (w : FeatWeight G) [Fintype S] [DecidableEq S] (sm : Fin 3 → S → S)
    (hc : ∀ a b x, sm a (sm b x) = sm b (sm a x)) {n : ℕ} (ρ : (Fin n → ZMod 2) → S ≃ S)
    (hρ0 : ρ 0 = Equiv.refl S) (hρadd : ∀ h k, ρ (h + k) = (ρ h).trans (ρ k))
    (hρ : ∀ h a x, ρ h (sm a x) = sm a (ρ h x)) :
    ∃ lam : (Fin n → ZMod 2) × (S × Fin 3 → w.ι) → ℝ, (∀ j, 0 ≤ lam j) ∧
      ∀ (L : ℕ) [NeZero L] (h : Fin n → ZMod 2),
        wtotal w (boxMv L sm (ρ h)) = ∑ j, ch j.1 h * lam j ^ L := by
  classical
  have h2' : ∀ k : Fin n → ZMod 2, k + k = 0 := fun k => by
    funext a; exact CharTwo.add_self_eq_zero _
  obtain ⟨lam, h1, h2⟩ := levels_with_signs (gram w sm) (gram_posSemidef w sm)
    (fun h : Fin n → ZMod 2 => closeMat (ρ h))
    (fun h k => by rw [hρadd, closeMat_trans])
    (fun h => closeMat_transpose (ρ h) (by rw [← hρadd, h2' h, hρ0]))
    (fun h => closeMat_comm w sm (ρ h) (hρ h))
  refine ⟨lam, h1, fun L _ h => ?_⟩
  rw [wtotal_boxMv_eq_trace_pow w sm hc (ρ h) (hρ h) L]
  exact h2 L (Nat.pos_of_ne_zero (NeZero.ne L)) h

end BoxOverSlice

/-! ## What a turn that is its own inverse costs -/

section Turn

/-- Numbers `a j ≥ 0` with signs `e j = ±1`: twice the sum of the squares is at most the square
of the sum plus the square of the signed sum. -/
lemma two_sum_sq_le {J : Type*} [Fintype J] (a e : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (he : ∀ j, e j = 1 ∨ e j = -1) :
    2 * ∑ j, a j ^ 2 ≤ (∑ j, a j) ^ 2 + (∑ j, e j * a j) ^ 2 := by
  have hp0 : ∀ j, 0 ≤ (1 + e j) / 2 * a j := fun j => by
    rcases he j with h | h <;> rw [h] <;> nlinarith [ha j]
  have hq0 : ∀ j, 0 ≤ (1 - e j) / 2 * a j := fun j => by
    rcases he j with h | h <;> rw [h] <;> nlinarith [ha j]
  have hS : ∑ j, a j = ∑ j, (1 + e j) / 2 * a j + ∑ j, (1 - e j) / 2 * a j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hD : ∑ j, e j * a j = ∑ j, (1 + e j) / 2 * a j - ∑ j, (1 - e j) / 2 * a j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsq : ∑ j, a j ^ 2
      = ∑ j, ((1 + e j) / 2 * a j) ^ 2 + ∑ j, ((1 - e j) / 2 * a j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases he j with h | h <;> rw [h] <;> ring
  have hP2 : ∑ j, ((1 + e j) / 2 * a j) ^ 2 ≤ (∑ j, (1 + e j) / 2 * a j) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hp0 j
  have hQ2 : ∑ j, ((1 - e j) / 2 * a j) ^ 2 ≤ (∑ j, (1 - e j) / 2 * a j) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hq0 j
  rw [hS, hD, hsq]
  nlinarith [hP2, hQ2]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {S : Type*}

/-- **WHAT A TURN THAT IS ITS OWN INVERSE COSTS.** For a finite slice with three commuting moves
and an automorphism `σ` of it that commutes with the moves and is its own inverse: the total of
the box closed with `σ` is at most the total of the box closed straight, and twice the total of
the straight box of twice the length is at most the square of the total of the straight box plus
the square of the total of the box closed with `σ`. -/
theorem turn_costs (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S)
    (hc : ∀ a b x, sm a (sm b x) = sm b (sm a x)) (σ : S ≃ S)
    (hσ : ∀ a x, σ (sm a x) = sm a (σ x)) (hσ2 : σ.trans σ = Equiv.refl S)
    (L : ℕ) [NeZero L] [NeZero (2 * L)] :
    wtotal w (boxMv L sm σ) ≤ wtotal w (boxMv L sm (Equiv.refl S)) ∧
      2 * wtotal w (boxMv (2 * L) sm (Equiv.refl S))
        ≤ wtotal w (boxMv L sm (Equiv.refl S)) ^ 2 + wtotal w (boxMv L sm σ) ^ 2 := by
  classical
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  let ρ : (Fin 1 → ZMod 2) → S ≃ S := fun h => if h 0 = 0 then Equiv.refl S else σ
  have hρ0 : ρ 0 = Equiv.refl S := by simp [ρ]
  have hone : ρ (fun _ => 1) = σ := by simp [ρ, h10]
  have hρadd : ∀ h k, ρ (h + k) = (ρ h).trans (ρ k) := by
    intro h k
    simp only [ρ, Pi.add_apply]
    rcases zmod2_cases (h 0) with h1 | h1 <;> rcases zmod2_cases (k 0) with h2 | h2 <;>
      simp [h1, h2, h10, h11, hσ2]
  have hρc : ∀ h a x, ρ h (sm a x) = sm a (ρ h x) := by
    intro h a x
    by_cases h0 : h 0 = 0
    · simp [ρ, h0]
    · simp [ρ, h0, hσ]
  obtain ⟨lam, h1, h2⟩ := slice_levels w sm hc ρ hρ0 hρadd hρc
  have e0 : ∀ (L' : ℕ) [NeZero L'],
      wtotal w (boxMv L' sm (Equiv.refl S)) = ∑ j, lam j ^ L' := by
    intro L' _
    have h3 := h2 L' 0
    rw [hρ0] at h3
    rw [h3]
    exact Finset.sum_congr rfl fun j _ => by rw [ch_zero_right, one_mul]
  have e1 : wtotal w (boxMv L sm σ)
      = ∑ j, ch j.1 (fun _ : Fin 1 => (1 : ZMod 2)) * lam j ^ L := by
    have h3 := h2 L (fun _ => 1)
    rwa [hone] at h3
  have ha : ∀ j, 0 ≤ lam j ^ L := fun j => pow_nonneg (h1 j) L
  have he : ∀ j : (Fin 1 → ZMod 2) × (S × Fin 3 → w.ι),
      ch j.1 (fun _ : Fin 1 => (1 : ZMod 2)) = 1 ∨
        ch j.1 (fun _ : Fin 1 => (1 : ZMod 2)) = -1 := fun j => ch_eq _ _
  have key := two_sum_sq_le (fun j => lam j ^ L)
    (fun j => ch j.1 (fun _ : Fin 1 => (1 : ZMod 2))) ha he
  have h2L : ∑ j, lam j ^ (2 * L) = ∑ j, (lam j ^ L) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
  rw [e0 L, e0 (2 * L), e1, h2L]
  refine ⟨Finset.sum_le_sum fun j _ => ?_, key⟩
  rcases he j with h | h <;> rw [h] <;> nlinarith [ha j]

/-- **THE SAME, WITH THE COMPARISON OF THE STRAIGHT BOXES.** With `D` twice the logarithm of the
total of the straight box of the length `L` over the slice less the logarithm of the total of
the straight box of the length `2L`: the square of the total of the box closed with `σ` is at
least `2 exp (-D) - 1` times the square of the total of the box closed straight. -/
theorem turn_costs_exp (w : FeatWeight G) [Fintype S] (sm : Fin 3 → S → S)
    (hc : ∀ a b x, sm a (sm b x) = sm b (sm a x)) (σ : S ≃ S)
    (hσ : ∀ a x, σ (sm a x) = sm a (σ x)) (hσ2 : σ.trans σ = Equiv.refl S)
    (L : ℕ) [NeZero L] [NeZero (2 * L)] :
    (2 * Real.exp (-(2 * Real.log (wtotal w (boxMv L sm (Equiv.refl S)))
        - Real.log (wtotal w (boxMv (2 * L) sm (Equiv.refl S))))) - 1)
      * wtotal w (boxMv L sm (Equiv.refl S)) ^ 2 ≤ wtotal w (boxMv L sm σ) ^ 2 := by
  obtain ⟨-, h⟩ := turn_costs w sm hc σ hσ hσ2 L
  have hZ : 0 < wtotal w (boxMv L sm (Equiv.refl S)) :=
    lt_of_lt_of_le zero_lt_one (one_le_wtotal w _)
  have hZ2 : 0 < wtotal w (boxMv (2 * L) sm (Equiv.refl S)) :=
    lt_of_lt_of_le zero_lt_one (one_le_wtotal w _)
  generalize wtotal w (boxMv L sm (Equiv.refl S)) = Z at *
  generalize wtotal w (boxMv (2 * L) sm (Equiv.refl S)) = Z2 at *
  generalize wtotal w (boxMv L sm σ) = Zs at *
  have hexp : Real.exp (-(2 * Real.log Z - Real.log Z2)) = Z2 / Z ^ 2 := by
    have h4 : -(2 * Real.log Z - Real.log Z2) = Real.log (Z2 / Z ^ 2) := by
      rw [Real.log_div hZ2.ne' (pow_pos hZ 2).ne', Real.log_pow]
      push_cast
      ring
    rw [h4, Real.exp_log (div_pos hZ2 (pow_pos hZ 2))]
  rw [hexp]
  have h7 : Z2 = Z2 / Z ^ 2 * Z ^ 2 := (div_eq_iff (pow_pos hZ 2).ne').mp rfl
  have h6 : (2 * (Z2 / Z ^ 2) - 1) * Z ^ 2 = 2 * Z2 - Z ^ 2 := by
    linear_combination (-2 : ℝ) * h7
  rw [h6]
  linarith [h]

end Turn

end

end Aperanton.SliceTransfer4D
