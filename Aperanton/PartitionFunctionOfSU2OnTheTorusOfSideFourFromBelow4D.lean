/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.MeanOfAPlaquetteOfSU2OnATorusIsAtLeastItsMeanOverOneLink4D
import Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D

/-!
# The partition function of SU(2) on the torus of side four from below

Namespace `Aperanton.TorusOfSideFourFromBelow4D`.

## What it binds

SU(2) with the weight of Wilson `exp (κ tr)` at a coupling `κ ≥ 0`, every spin kept, on tori whose
sides are `1` and `4`. `liveZ κ N A` is the partition function in which the plaquettes with both
directions in the set `A` of axes carry the weight over its mean and the others the weight `1`.
`R = spinLevel 1 κ` is half the mean of the trace of one tilted link.

## What it proves

1. `pow_four_le`: THE CLOSED CHAIN OF FOUR EQUAL STEPS. For a symmetric step `k` and a density
   `D ≥ 0`: `(∫∫ D k D) ^ 4 ≤ (∫ D) ^ 4 * ∫ D k D k D k D k`.
2. `integral_stepKernel_mul_walk`: the character of a closed walk over live links with different
   links is an eigenfunction of the step with the value `R ^ length`; the constant function has the
   value `1`.
3. `form_ge`: `(∫ D) ^ 2 + R ^ 4 * ∑_q (∫ D χ_q) ^ 2 ≤ ∫∫ D k D`, the sum over the live squares `q`
   of the slice.
4. `liveZ_step`: ONE SIDE. If `0` is in `A` and every other axis of `A` has the side `4`, then
   `(Z' (1 + 4 R ^ 6 n)) ^ 4 ≤ Z`, where `Z` is the partition function on the torus with the first
   side `4`, `Z'` that of its slice (first side `1`, the axis `0` taken out of `A`) and `n` the
   number of the live squares of the slice.
5. `liveZ_four_ge`, `wilsonPartition4D_four_ge`: THE TORUS `4 ^ 4`. The partition function of Wilson
   over the means of its plaquettes is at least `((1 + 64 R ^ 6) ^ 4 * (1 + 768 R ^ 6)) ^ 4`, for
   every coupling `κ ≥ 0`.

## The proof

Item 4: the torus is a closed chain of four steps between the slices, so item 1 bounds it by the
form of one step. In item 3 every live square of the slice counts with the square of `∫ D χ_q`, and
`∫ D χ_q` is at least `2 R ∫ D` (`plaquette_mean_ge` on the torus with the first side `1`). Item 5
uses item 4 three times, with 0, 16 and 192 live squares, and a permutation of the axes between two
uses.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.SliceInsertionTrace4D Aperanton.ClayYangMillsDefs
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.EvenChainsOfKernelsUnderAFiniteGroupOfTurns4D
open Aperanton.DoublingOfASideOfTheTorusWithTheTurnsOfItsPlanes4D
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (wint_sq_le)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
open Aperanton.PlaquetteMeanOfSU2AtLeastOneLink4D

namespace Aperanton.TorusOfSideFourFromBelow4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Part 1. The closed chain of four steps, and a kernel less the terms of a family -/

section Kernels

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The Cauchy–Schwarz inequality under a density. -/
lemma sq_integral_le {D f : X → ℝ} (hD : Continuous D) (hD0 : ∀ x, 0 ≤ D x)
    (hf : Continuous f) :
    (∫ x, D x * f x ∂μ) ^ 2 ≤ (∫ x, D x ∂μ) * ∫ x, D x * (f x * f x) ∂μ :=
  wint_sq_le μ hD hD0 hf

variable {k : X → X → ℝ} {D : X → ℝ}

/-- **The closed chain of four equal steps from below.** -/
theorem pow_four_le (hk : Continuous fun p : X × X ↦ k p.1 p.2) (hs : ∀ x y, k x y = k y x)
    (hD : Continuous D) (hD0 : ∀ x, 0 ≤ D x) :
    (∫ x, D x * ∫ y, k x y * D y ∂μ ∂μ) ^ 4 ≤
      (∫ x, D x ∂μ) ^ 4 * ∫ x, D x * pathK μ k D 3 x x ∂μ := by
  have hQ1 : 0 ≤ ∫ x, D x ∂μ := integral_nonneg hD0
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∫ x, D x ∂μ := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact hQ1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∫ x, D x * pathK μ k D 3 x x ∂μ := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : X → ℝ, ∀ y, h y = ∫ z, k y z * D z ∂μ := ⟨_, fun _ ↦ rfl⟩
  have hhc : Continuous h := by
    rw [show h = fun y ↦ ∫ z, k y z * D z ∂μ from funext hh]
    exact continuous_integral_compact μ (fun y z ↦ k y z * D z)
      (hk.mul (hD.comp continuous_snd))
  have hp1 := continuous_pathK μ hk hD 1
  have hp3 := continuous_pathK μ hk hD 3
  obtain ⟨g, hg⟩ : ∃ g : X → ℝ, ∀ x, g x = ∫ z, D z * pathK μ k D 1 x z ∂μ :=
    ⟨_, fun _ ↦ rfl⟩
  have hgc : Continuous g := by
    rw [show g = fun x ↦ ∫ z, D z * pathK μ k D 1 x z ∂μ from funext hg]
    exact continuous_integral_compact μ (fun x z ↦ D z * pathK μ k D 1 x z)
      ((hD.comp continuous_snd).mul hp1)
  have hdiag : Continuous fun x ↦ pathK μ k D 3 x x :=
    hp3.comp (continuous_id.prodMk continuous_id)
  -- two steps from one point
  have s1 : ∀ x, g x * g x ≤ Q * pathK μ k D 3 x x := by
    intro x
    have a1 : (∫ z, D z * pathK μ k D 1 x z ∂μ) ^ 2 ≤
        (∫ z, D z ∂μ) * ∫ z, D z * (pathK μ k D 1 x z * pathK μ k D 1 x z) ∂μ :=
      sq_integral_le μ hD hD0 (f := fun z ↦ pathK μ k D 1 x z)
        (hp1.comp ((continuous_const : Continuous fun _ : X ↦ x).prodMk continuous_id))
    have a2 : pathK μ k D 3 x x =
        ∫ z, D z * (pathK μ k D 1 x z * pathK μ k D 1 x z) ∂μ := by
      have a3 : pathK μ k D 3 x x = ∫ u, pathK μ k D 1 x u * D u * pathK μ k D 1 u x ∂μ :=
        pathK_comp μ hk hD 1 1 x x
      rw [a3]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      change pathK μ k D 1 x u * D u * pathK μ k D 1 u x =
        D u * (pathK μ k D 1 x u * pathK μ k D 1 x u)
      rw [pathK_symm μ hk hD hs 1 u x]
      ring
    rw [← a2, ← hQ, ← hg x, sq] at a1
    exact a1
  -- the form of two steps is the square of one step
  have b1 : ∫ x, D x * g x ∂μ = ∫ y, D y * (h y * h y) ∂μ := by
    have c1 : ∀ x, g x = ∫ y, k x y * (D y * h y) ∂μ := fun x ↦ by
      have c2 : ∫ z, pathK μ k D 1 x z * D z ∂μ =
          ∫ y, k x y * D y * ∫ z, k y z * D z ∂μ ∂μ := apply_pathK_succ μ hk hD 0 hD x
      calc g x = ∫ z, D z * pathK μ k D 1 x z ∂μ := hg x
        _ = ∫ z, pathK μ k D 1 x z * D z ∂μ :=
            integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)
        _ = ∫ y, k x y * D y * ∫ z, k y z * D z ∂μ ∂μ := c2
        _ = ∫ y, k x y * (D y * h y) ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            change k x y * D y * ∫ z, k y z * D z ∂μ = k x y * (D y * h y)
            rw [hh y, mul_assoc]
    calc ∫ x, D x * g x ∂μ = ∫ x, D x * ∫ y, k x y * (D y * h y) ∂μ ∂μ :=
          integral_congr_ae (Eventually.of_forall fun x ↦
            congrArg (fun r : ℝ ↦ D x * r) (c1 x))
      _ = ∫ y, D y * h y * ∫ x, k x y * D x ∂μ ∂μ := form_swap μ hk hD (hD.mul hhc)
      _ = ∫ y, D y * (h y * h y) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          change D y * h y * ∫ x, k x y * D x ∂μ = D y * (h y * h y)
          have c3 : ∫ x, k x y * D x ∂μ = h y := by
            rw [hh y]
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            change k x y * D x = k y x * D x
            rw [hs x y]
          rw [c3, mul_assoc]
  have b2 : (∫ x, D x * h x ∂μ) ^ 2 ≤ Q * ∫ x, D x * g x ∂μ := by
    rw [b1, hQ]
    exact sq_integral_le μ hD hD0 hhc
  have b3 : (∫ x, D x * g x ∂μ) ^ 2 ≤ Q * (Q * T) := by
    have c1 := sq_integral_le μ hD hD0 hgc
    have c2 : ∫ x, D x * (g x * g x) ∂μ ≤ ∫ x, Q * (D x * pathK μ k D 3 x x) ∂μ := by
      refine integral_mono (integrable_cont (hD.mul (hgc.mul hgc)))
        (integrable_cont (continuous_const.mul (hD.mul hdiag))) fun x ↦ ?_
      change D x * (g x * g x) ≤ Q * (D x * pathK μ k D 3 x x)
      refine (mul_le_mul_of_nonneg_left (s1 x) (hD0 x)).trans (le_of_eq ?_)
      ring
    rw [integral_const_mul, ← hT] at c2
    rw [← hQ] at c1
    exact c1.trans (mul_le_mul_of_nonneg_left c2 hQ0)
  have b4 : ∫ x, D x * ∫ y, k x y * D y ∂μ ∂μ = ∫ x, D x * h x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x ↦
      congrArg (fun r : ℝ ↦ D x * r) (hh x).symm)
  rw [b4, ← hQ, ← hT]
  have b5 := pow_le_pow_left₀ (sq_nonneg (∫ x, D x * h x ∂μ)) b2 2
  have b6 := mul_le_mul_of_nonneg_left b3 (sq_nonneg Q)
  calc (∫ x, D x * h x ∂μ) ^ 4 = ((∫ x, D x * h x ∂μ) ^ 2) ^ 2 := by ring
    _ ≤ (Q * ∫ x, D x * g x ∂μ) ^ 2 := b5
    _ = Q ^ 2 * (∫ x, D x * g x ∂μ) ^ 2 := by ring
    _ ≤ Q ^ 2 * (Q * (Q * T)) := b6
    _ = Q ^ 4 * T := by ring

/-- The form of a kernel less the terms of a finite family, at one function. -/
lemma form_sub_sum_eq {ι : Type*} (hk : Continuous fun p : X × X ↦ k p.1 p.2)
    (φ : ι → X → ℝ) (lam : ι → ℝ) (T : Finset ι) (hφ : ∀ i ∈ T, Continuous (φ i))
    {f : X → ℝ} (hf : Continuous f) :
    ∫ x, f x * ∫ y, (k x y - ∑ i ∈ T, lam i * (φ i x * φ i y)) * f y ∂μ ∂μ =
      (∫ x, f x * ∫ y, k x y * f y ∂μ ∂μ) - ∑ i ∈ T, lam i * (∫ x, f x * φ i x ∂μ) ^ 2 := by
  have hky : ∀ x, Continuous fun y ↦ k x y := fun x ↦
    hk.comp ((continuous_const : Continuous fun _ : X ↦ x).prodMk continuous_id)
  have hKf : Continuous fun x ↦ ∫ y, k x y * f y ∂μ :=
    continuous_integral_compact μ (fun x y ↦ k x y * f y) (hk.mul (hf.comp continuous_snd))
  have e1 : ∀ x, f x * ∫ y, (k x y - ∑ i ∈ T, lam i * (φ i x * φ i y)) * f y ∂μ =
      (f x * ∫ y, k x y * f y ∂μ) -
        ∑ i ∈ T, lam i * (∫ y, f y * φ i y ∂μ) * (f x * φ i x) := by
    intro x
    have a1 : ∀ y, (k x y - ∑ i ∈ T, lam i * (φ i x * φ i y)) * f y =
        k x y * f y - ∑ i ∈ T, lam i * φ i x * (f y * φ i y) := fun y ↦ by
      rw [sub_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have i1 : Integrable (fun y ↦ k x y * f y) μ := integrable_cont ((hky x).mul hf)
    have i2 : ∀ i ∈ T, Integrable (fun y ↦ lam i * φ i x * (f y * φ i y)) μ := fun i hi ↦
      integrable_cont (continuous_const.mul (hf.mul (hφ i hi)))
    have a2 : ∫ y, (k x y - ∑ i ∈ T, lam i * (φ i x * φ i y)) * f y ∂μ =
        (∫ y, k x y * f y ∂μ) - ∑ i ∈ T, lam i * φ i x * ∫ y, f y * φ i y ∂μ := by
      refine (integral_congr_ae (Eventually.of_forall a1)).trans ?_
      rw [integral_sub i1 (integrable_finsetSum _ i2), integral_finsetSum _ i2]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    rw [a2, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have j1 : Integrable (fun x ↦ f x * ∫ y, k x y * f y ∂μ) μ := integrable_cont (hf.mul hKf)
  have j2 : ∀ i ∈ T, Integrable
      (fun x ↦ lam i * (∫ y, f y * φ i y ∂μ) * (f x * φ i x)) μ := fun i hi ↦
    integrable_cont (continuous_const.mul (hf.mul (hφ i hi)))
  refine (integral_congr_ae (Eventually.of_forall e1)).trans ?_
  rw [integral_sub j1 (integrable_finsetSum _ j2), integral_finsetSum _ j2]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]
  ring

end Kernels

/-- The integral of a positive continuous function on a compact space with a probability measure is
positive. -/
lemma integral_pos_cont {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : Y → ℝ} (hf : Continuous f) (h0 : ∀ y, 0 < f y) : 0 < ∫ y, f y ∂ν := by
  obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  have h1 : ∫ _ : Y, f y₀ ∂ν ≤ ∫ y, f y ∂ν :=
    integral_mono (integrable_const (f y₀)) (integrable_cont hf) fun y ↦
      isMinOn_iff.mp hy₀ y (Set.mem_univ y)
  rw [integral_const, probReal_univ, one_smul] at h1
  exact (h0 y₀).trans_le h1

/-! ## Part 2. The closed walk around a plaquette of the slice -/

section Square

variable {M : Fin 3 → ℕ}

lemma shift_ne (x : Site3D M) {a : Fin 3} (h : M a ≠ 1) : shiftSite3D x a ≠ x := by
  intro h'
  have h1 : shiftSite3D x a a = x a := congrFun h' a
  unfold shiftSite3D at h1
  rw [Function.update_self] at h1
  exact h (ZMod.one_eq_zero_iff.mp (add_eq_left.mp h1))

/-- The closed walk around a plaquette of the slice. -/
def squareWalk (q : Plaquette3D M) : List (Link3D M × Bool) :=
  [((q.1, q.2.1.1), false), ((shiftSite3D q.1 q.2.1.1, q.2.1.2), false),
    ((shiftSite3D q.1 q.2.1.2, q.2.1.1), true), ((q.1, q.2.1.2), true)]

lemma squareWalk_links (q : Plaquette3D M) :
    (squareWalk q).map Prod.fst =
      [(q.1, q.2.1.1), (shiftSite3D q.1 q.2.1.1, q.2.1.2),
        (shiftSite3D q.1 q.2.1.2, q.2.1.1), (q.1, q.2.1.2)] := rfl

lemma walkVal_squareWalk (q : Plaquette3D M) (V : Link3D M → SU2Group) :
    walkVal (squareWalk q) V = plaquetteHolonomy3D V q := by
  unfold squareWalk
  rw [walkVal_cons, walkVal_cons, walkVal_cons, walkVal_cons]
  change V (q.1, q.2.1.1) * (V (shiftSite3D q.1 q.2.1.1, q.2.1.2) *
      ((V (shiftSite3D q.1 q.2.1.2, q.2.1.1))⁻¹ * ((V (q.1, q.2.1.2))⁻¹ * 1))) =
    V (q.1, q.2.1.1) * V (shiftSite3D q.1 q.2.1.1, q.2.1.2) *
      (V (shiftSite3D q.1 q.2.1.2, q.2.1.1))⁻¹ * (V (q.1, q.2.1.2))⁻¹
  group

lemma chained_squareWalk (q : Plaquette3D M) : Chained q.1 (squareWalk q) q.1 := by
  have h := shiftSite3D_comm q.1 (ne_of_lt q.2.2).symm
  exact ⟨rfl, rfl, h, rfl, rfl⟩

lemma nodup_squareWalk (q : Plaquette3D M) (h1 : M q.2.1.1 ≠ 1) (h2 : M q.2.1.2 ≠ 1) :
    ((squareWalk q).map Prod.fst).Nodup := by
  have hab : q.2.1.1 ≠ q.2.1.2 := ne_of_lt q.2.2
  rw [squareWalk_links]
  refine List.nodup_cons.mpr ⟨fun h ↦ ?_, List.nodup_cons.mpr ⟨fun h ↦ ?_,
    List.nodup_cons.mpr ⟨fun h ↦ ?_, List.nodup_singleton _⟩⟩⟩
  · rcases List.mem_cons.mp h with h | h
    · exact hab (congrArg Prod.snd h)
    rcases List.mem_cons.mp h with h | h
    · exact shift_ne q.1 h2 (congrArg Prod.fst h).symm
    · exact hab (congrArg Prod.snd (List.mem_singleton.mp h))
  · rcases List.mem_cons.mp h with h | h
    · exact hab (congrArg Prod.snd h).symm
    · exact shift_ne q.1 h1 (congrArg Prod.fst (List.mem_singleton.mp h))
  · exact hab (congrArg Prod.snd (List.mem_singleton.mp h))

/-- Of two different plaquettes the first one has a link that the second one does not have. -/
lemma squareWalk_diff {q q' : Plaquette3D M} (h1 : M q.2.1.1 ≠ 1) (hne : q ≠ q') :
    ∃ e, e ∈ (squareWalk q).map Prod.fst ∧ e ∉ (squareWalk q').map Prod.fst := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := q
  obtain ⟨x', ⟨⟨a', b'⟩, hab'⟩⟩ := q'
  change M a ≠ 1 at h1
  have hlt : a < b := hab
  have hlt' : a' < b' := hab'
  have hmem : ∀ e : Link3D M,
      e ∈ [(x, a), (shiftSite3D x a, b), (shiftSite3D x b, a), (x, b)] →
        e ∈ [(x', a'), (shiftSite3D x' a', b'), (shiftSite3D x' b', a'), (x', b')] := hcon
  have m1 := hmem (x, a) (by simp)
  have m2 := hmem (x, b) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m1 m2
  have da : a = a' ∨ a = b' := by
    rcases m1 with h | h | h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
    · exact Or.inl h.2
    · exact Or.inr h.2
  have db : b = a' ∨ b = b' := by
    rcases m2 with h | h | h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
    · exact Or.inl h.2
    · exact Or.inr h.2
  have ha : a = a' := by
    rcases da with h | h
    · exact h
    · exfalso
      rcases db with h' | h'
      · rw [h, h'] at hlt
        exact lt_asymm hlt hlt'
      · rw [h, h'] at hlt
        exact lt_irrefl _ hlt
  have hb : b = b' := by
    rcases db with h | h
    · exfalso
      rw [ha, h] at hlt
      exact lt_irrefl _ hlt
    · exact h
  subst ha
  subst hb
  have hx1 : x = x' ∨ x = shiftSite3D x' b := by
    rcases m1 with h | h | h | h
    · exact Or.inl h.1
    · exact absurd h.2 hlt.ne
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hx2 : x = x' ∨ x = shiftSite3D x' a := by
    rcases m2 with h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact absurd h.2 hlt.ne'
    · exact Or.inl h.1
  have hxne : x ≠ x' := by
    intro h
    subst h
    exact hne rfl
  have h3 : shiftSite3D x' b = shiftSite3D x' a :=
    (hx1.resolve_left hxne).symm.trans (hx2.resolve_left hxne)
  have h4 : shiftSite3D x' b a = shiftSite3D x' a a := congrFun h3 a
  unfold shiftSite3D at h4
  rw [Function.update_of_ne hlt.ne, Function.update_self] at h4
  exact h1 (ZMod.one_eq_zero_iff.mp (add_eq_left.mp h4.symm))

end Square

/-! ## Part 3. The step over the live links -/

section Step

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "μS" => sliceHaar3D SU2Group M

variable (M) in
/-- The live links of the slice: their direction is in `A`. -/
def liveLinks (A : Finset (Fin 4)) : Finset (Link3D M) :=
  Finset.univ.filter fun e ↦ Fin.succ e.2 ∈ A

variable (M) in
/-- The live squares of the slice: both their directions are in `A`. -/
def liveSquares (A : Finset (Fin 4)) : Finset (Plaquette3D M) :=
  Finset.univ.filter fun q ↦ Fin.succ q.2.1.1 ∈ A ∧ Fin.succ q.2.1.2 ∈ A

lemma continuous_timeW (κ : ℝ) (A : Finset (Fin 4)) (e : Link3D M) :
    Continuous (timeW κ A e) := by
  unfold timeW
  split_ifs
  · exact continuous_wB κ
  · exact continuous_const

/-- The weights of one step as a product over the live links. -/
lemma stepWeight_timeW (κ : ℝ) (A : Finset (Fin 4)) (τ : Site3D M → SU2Group)
    (V W : Link3D M → SU2Group) :
    stepWeight (timeW κ A) τ V W =
      (tiltZ χ κ ^ (liveLinks M A).card)⁻¹ * wprod κ (gauge3D τ⁻¹ V) (liveLinks M A) W := by
  have h1 : ∀ e : Link3D M,
      timeW κ A e (τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹) =
        if Fin.succ e.2 ∈ A then
          Real.exp (κ * χ (W e * (gauge3D τ⁻¹ V e)⁻¹)) * (tiltZ χ κ)⁻¹ else 1 := by
    intro e
    have h : τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹ =
        τ e.1 * (W e * (gauge3D τ⁻¹ V e)⁻¹) * (τ e.1)⁻¹ := by
      simp only [gauge3D, Pi.inv_apply]
      group
    rw [h, timeW_conj]
    by_cases hA : Fin.succ e.2 ∈ A
    · rw [show timeW κ A e = wB κ from ite_eq_left hA, ite_eq_left hA]
      exact div_eq_mul_inv _ _
    · rw [show timeW κ A e = fun _ ↦ 1 from ite_eq_right hA, ite_eq_right hA]
  have h2 : ∏ e : Link3D M, timeW κ A e
        (τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹) =
      ∏ e ∈ liveLinks M A,
        Real.exp (κ * χ (W e * (gauge3D τ⁻¹ V e)⁻¹)) * (tiltZ χ κ)⁻¹ := by
    unfold liveLinks
    rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun e _ ↦ h1 e
  have h3 : stepWeight (timeW κ A) τ V W = ∏ e : Link3D M, timeW κ A e
        (τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹) := rfl
  rw [h3, h2, Finset.prod_mul_distrib, Finset.prod_const, inv_pow, mul_comm]
  rfl

/-- **A closed walk over live links is an eigenfunction of the step.** -/
theorem integral_stepKernel_mul_walk (κ : ℝ) (A : Finset (Fin 4))
    {g : List (Link3D M × Bool)} {a : Site3D M} (hg : Chained a g a)
    (hnd : (g.map Prod.fst).Nodup) (hl : ∀ e ∈ g.map Prod.fst, Fin.succ e.2 ∈ A)
    (V : Link3D M → SU2Group) :
    ∫ W, stepKernel SU2Group (timeW κ A) V W * χ (walkVal g W) ∂μS =
      spinLevel 1 κ ^ g.length * χ (walkVal g V) := by
  have hz : tiltZ χ κ ^ (liveLinks M A).card ≠ 0 :=
    pow_ne_zero _ (tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) κ).ne'
  have hS : ∀ e ∈ g.map Prod.fst, e ∈ liveLinks M A := fun e he ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ e, hl e he⟩
  have hcw : Continuous fun W : Link3D M → SU2Group ↦ χ (walkVal g W) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)
  have hF : Continuous fun p : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      stepWeight (timeW κ A) p.2 V p.1 * χ (walkVal g p.1) :=
    ((continuous_stepWeight (continuous_timeW κ A)).comp
      (((continuous_const : Continuous fun _ :
        (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦ V).prodMk continuous_fst).prodMk
        continuous_snd)).mul (hcw.comp continuous_fst)
  calc ∫ W, stepKernel SU2Group (timeW κ A) V W * χ (walkVal g W) ∂μS
      = ∫ W, ∫ τ, stepWeight (timeW κ A) τ V W * χ (walkVal g W)
          ∂(siteHaar3D SU2Group M) ∂μS := by
        refine integral_congr_ae (Eventually.of_forall fun W ↦ ?_)
        change (∫ τ, stepWeight (timeW κ A) τ V W ∂(siteHaar3D SU2Group M)) *
            χ (walkVal g W) =
          ∫ τ, stepWeight (timeW κ A) τ V W * χ (walkVal g W) ∂(siteHaar3D SU2Group M)
        exact (integral_mul_const _ _).symm
    _ = ∫ τ, ∫ W, stepWeight (timeW κ A) τ V W * χ (walkVal g W) ∂μS
          ∂(siteHaar3D SU2Group M) :=
        integral_integral_swap
          (f := fun W τ ↦ stepWeight (timeW κ A) τ V W * χ (walkVal g W)) (integrable_cont hF)
    _ = ∫ _ : Site3D M → SU2Group, spinLevel 1 κ ^ g.length * χ (walkVal g V)
          ∂(siteHaar3D SU2Group M) := by
        refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
        change ∫ W, stepWeight (timeW κ A) τ V W * χ (walkVal g W) ∂μS =
          spinLevel 1 κ ^ g.length * χ (walkVal g V)
        have h1 : ∀ W : Link3D M → SU2Group,
            stepWeight (timeW κ A) τ V W * χ (walkVal g W) =
              (tiltZ χ κ ^ (liveLinks M A).card)⁻¹ *
                (wprod κ (gauge3D τ⁻¹ V) (liveLinks M A) W * χ (walkVal g W)) := fun W ↦ by
          rw [stepWeight_timeW, mul_assoc]
        refine (integral_congr_ae (Eventually.of_forall h1)).trans ?_
        rw [integral_const_mul, integral_wprod_mul_charPlaq_walk κ (gauge3D τ⁻¹ V) g
          (liveLinks M A) hnd hS, charPlaq_walkVal_gauge3D τ⁻¹ V hg, mul_assoc,
          inv_mul_cancel_left₀ hz]
    _ = spinLevel 1 κ ^ g.length * χ (walkVal g V) := by
        rw [integral_const, probReal_univ, one_smul]

/-- The step keeps the constant function. -/
lemma integral_stepKernel (κ : ℝ) (A : Finset (Fin 4)) (V : Link3D M → SU2Group) :
    ∫ W, stepKernel SU2Group (timeW κ A) V W ∂μS = 1 := by
  have hc : Chained (fun _ ↦ 0 : Site3D M) ([] : List (Link3D M × Bool)) (fun _ ↦ 0) :=
    (rfl : (fun _ ↦ 0 : Site3D M) = fun _ ↦ 0)
  have h1 : ∀ W : Link3D M → SU2Group, χ (walkVal ([] : List (Link3D M × Bool)) W) = 2 :=
    fun W ↦ charPlaq_one
  have h : ∫ W, stepKernel SU2Group (timeW κ A) V W *
        χ (walkVal ([] : List (Link3D M × Bool)) W) ∂μS =
      spinLevel 1 κ ^ ([] : List (Link3D M × Bool)).length *
        χ (walkVal ([] : List (Link3D M × Bool)) V) :=
    integral_stepKernel_mul_walk κ A hc (by simp) (fun e he ↦ by simp at he) V
  have h2 : ∫ W, stepKernel SU2Group (timeW κ A) V W *
        χ (walkVal ([] : List (Link3D M × Bool)) W) ∂μS =
      (∫ W, stepKernel SU2Group (timeW κ A) V W ∂μS) * 2 := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun W ↦ ?_)
    exact congrArg (fun r : ℝ ↦ stepKernel SU2Group (timeW κ A) V W * r) (h1 W)
  rw [h2, h1 V, List.length_nil, pow_zero, one_mul] at h
  linarith

/-! ## Part 4. The form of the step at a density from below -/

/-- The constant function and the characters of the squares of the slice. -/
def sqFun : Option (Plaquette3D M) → (Link3D M → SU2Group) → ℝ
  | none => fun _ ↦ 1
  | some q => fun V ↦ χ (walkVal (squareWalk q) V)

/-- The values of the step at these functions. -/
def sqVal (κ : ℝ) : Option (Plaquette3D M) → ℝ
  | none => 1
  | some _ => spinLevel 1 κ ^ 4

/-- **The form of the step at a density from below**, by the live squares of the slice. -/
theorem form_ge {κ : ℝ} (hκ : 0 ≤ κ) {A : Finset (Fin 4)}
    (hM : ∀ a : Fin 3, Fin.succ a ∈ A → M a ≠ 1) {D : (Link3D M → SU2Group) → ℝ}
    (hD : Continuous D) :
    (∫ V, D V ∂μS) ^ 2 + ∑ q ∈ liveSquares M A,
        spinLevel 1 κ ^ 4 * (∫ V, D V * χ (plaquetteHolonomy3D V q) ∂μS) ^ 2 ≤
      ∫ V, D V * ∫ W, stepKernel SU2Group (timeW κ A) V W * D W ∂μS ∂μS := by
  classical
  choose b hb using fun e : Link3D M ↦ exists_spinSeries_timeW hκ A e
  have hk := continuous_stepKernel (M := M) (continuous_timeW κ A)
  have hs := stepKernel_symm (M := M) (continuous_timeW κ A) (timeW_conj κ A) (timeW_inv κ A)
  have hpos := posForm_stepKernel hb
  have hcw : ∀ q : Plaquette3D M, Continuous fun V : Link3D M → SU2Group ↦
      χ (walkVal (squareWalk q) V) := fun q ↦
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal (squareWalk q))
  -- the live squares
  have hl : ∀ q ∈ liveSquares M A, Fin.succ q.2.1.1 ∈ A ∧ Fin.succ q.2.1.2 ∈ A := fun q hq ↦
    (Finset.mem_filter.mp hq).2
  have hnd : ∀ q ∈ liveSquares M A, ((squareWalk q).map Prod.fst).Nodup := fun q hq ↦
    nodup_squareWalk q (hM _ (hl q hq).1) (hM _ (hl q hq).2)
  have hfirst : ∀ q : Plaquette3D M, (q.1, q.2.1.1) ∈ (squareWalk q).map Prod.fst := fun q ↦ by
    rw [squareWalk_links]
    exact List.mem_cons.mpr (Or.inl rfl)
  have hlinks : ∀ q ∈ liveSquares M A, ∀ e ∈ (squareWalk q).map Prod.fst,
      Fin.succ e.2 ∈ A := by
    intro q hq e he
    rw [squareWalk_links] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h | h
    · rw [h]
      exact (hl q hq).1
    · rw [h]
      exact (hl q hq).2
    · rw [h]
      exact (hl q hq).1
    · rw [h]
      exact (hl q hq).2
  have hmem : ∀ q, some q ∈ Finset.insertNone (liveSquares M A) → q ∈ liveSquares M A :=
    fun q hq ↦ Finset.some_mem_insertNone.mp hq
  have hzero : ∀ q ∈ liveSquares M A, ∫ V, χ (walkVal (squareWalk q) V) ∂μS = 0 :=
      fun q hq ↦ by
    have h := integral_charPlaq_walk_mul_eq_zero (hnd q hq) (hfirst q)
      (Φ := fun _ : Link3D M → SU2Group ↦ (1 : ℝ)) continuous_const (fun _ _ ↦ rfl)
    simpa only [mul_one] using h
  have hc : ∀ o ∈ Finset.insertNone (liveSquares M A), Continuous (sqFun (M := M) o) :=
      fun o _ ↦ by
    cases o with
    | none => exact continuous_const
    | some q => exact hcw q
  have hon : ∀ o ∈ Finset.insertNone (liveSquares M A),
      ∀ o' ∈ Finset.insertNone (liveSquares M A),
        ∫ V, sqFun o V * sqFun o' V ∂μS = if o = o' then 1 else 0 := by
    intro o ho o' ho'
    cases o with
    | none =>
        cases o' with
        | none =>
            change ∫ _ : Link3D M → SU2Group, (1 : ℝ) * 1 ∂μS =
              if (none : Option (Plaquette3D M)) = none then 1 else 0
            rw [ite_eq_left rfl, mul_one, integral_const, probReal_univ, one_smul]
        | some q' =>
            change ∫ V, (1 : ℝ) * χ (walkVal (squareWalk q') V) ∂μS =
              if (none : Option (Plaquette3D M)) = some q' then 1 else 0
            rw [ite_eq_right (by simp : ¬ (none : Option (Plaquette3D M)) = some q')]
            simp only [one_mul]
            exact hzero q' (hmem q' ho')
    | some q =>
        cases o' with
        | none =>
            change ∫ V, χ (walkVal (squareWalk q) V) * (1 : ℝ) ∂μS =
              if some q = (none : Option (Plaquette3D M)) then 1 else 0
            rw [ite_eq_right (by simp : ¬ some q = (none : Option (Plaquette3D M)))]
            simp only [mul_one]
            exact hzero q (hmem q ho)
        | some q' =>
            change ∫ V, χ (walkVal (squareWalk q) V) * χ (walkVal (squareWalk q') V) ∂μS =
              if some q = some q' then 1 else 0
            by_cases hqq : q = q'
            · subst hqq
              rw [ite_eq_left rfl]
              exact integral_charPlaq_walk_sq (hnd q (hmem q ho)) (hfirst q)
            · rw [ite_eq_right (fun h ↦ hqq (Option.some.inj h) : ¬ some q = some q')]
              obtain ⟨e, he, he'⟩ := squareWalk_diff (hM _ (hl q (hmem q ho)).1) hqq
              exact integral_charPlaq_walk_mul_eq_zero (hnd q (hmem q ho)) he (hcw q')
                fun U y ↦ by rw [walkVal_update_of_not_mem (squareWalk q') he']
  have hr : ∀ o ∈ Finset.insertNone (liveSquares M A), ∀ V : Link3D M → SU2Group,
      ∫ W, stepKernel SU2Group (timeW κ A) V W * sqFun o W ∂μS =
        sqVal (M := M) κ o * sqFun o V := by
    intro o ho V
    cases o with
    | none =>
        change ∫ W, stepKernel SU2Group (timeW κ A) V W * (1 : ℝ) ∂μS = 1 * 1
        simp only [mul_one]
        exact integral_stepKernel κ A V
    | some q =>
        exact integral_stepKernel_mul_walk κ A (chained_squareWalk q) (hnd q (hmem q ho))
          (hlinks q (hmem q ho)) V
  have hleft : ∀ o ∈ Finset.insertNone (liveSquares M A), ∀ W : Link3D M → SU2Group,
      ∫ V, sqFun o V * stepKernel SU2Group (timeW κ A) V W ∂μS =
        sqVal (M := M) κ o * sqFun o W := by
    intro o ho W
    rw [← hr o ho W]
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    change sqFun o V * stepKernel SU2Group (timeW κ A) V W =
      stepKernel SU2Group (timeW κ A) W V * sqFun o V
    rw [hs V W, mul_comm]
  have hmain := posForm_sub_sum μS (stepKernel SU2Group (timeW κ A)) hk hpos sqFun
    (sqVal κ) (Finset.insertNone (liveSquares M A)) hc hon hr hleft D hD
  rw [form_sub_sum_eq μS hk sqFun (sqVal κ) (Finset.insertNone (liveSquares M A)) hc hD,
    Finset.sum_insertNone] at hmain
  have e1 : sqVal (M := M) κ none * (∫ V, D V * sqFun (M := M) none V ∂μS) ^ 2 =
      (∫ V, D V ∂μS) ^ 2 := by
    change (1 : ℝ) * (∫ V, D V * (1 : ℝ) ∂μS) ^ 2 = (∫ V, D V ∂μS) ^ 2
    simp only [mul_one, one_mul]
  have e2 : ∑ q ∈ liveSquares M A, sqVal (M := M) κ (some q) *
        (∫ V, D V * sqFun (some q) V ∂μS) ^ 2 =
      ∑ q ∈ liveSquares M A,
        spinLevel 1 κ ^ 4 * (∫ V, D V * χ (plaquetteHolonomy3D V q) ∂μS) ^ 2 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change spinLevel 1 κ ^ 4 * (∫ V, D V * χ (walkVal (squareWalk q) V) ∂μS) ^ 2 =
      spinLevel 1 κ ^ 4 * (∫ V, D V * χ (plaquetteHolonomy3D V q) ∂μS) ^ 2
    simp only [walkVal_squareWalk]
  rw [e1, e2] at hmain
  linarith

end Step

/-! ## Part 5. The tori with the first side `1` and `4` in the variables of the slices -/

section Sides

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "μS" => sliceHaar3D SU2Group M

/-- The torus with the first side `4` as a closed chain of four equal steps. -/
lemma liveZ_eq_chain (κ : ℝ) {A : Finset (Fin 4)} (h0 : (0 : Fin 4) ∈ A) :
    liveZ κ (cons4 (3 + 1) M) A =
      ∫ V, layerWeight (spaceW κ A) V *
        pathK μS (stepKernel SU2Group (timeW κ A)) (layerWeight (spaceW κ A)) 3 V V ∂μS := by
  have hone : ∀ V : Link3D M → SU2Group, turn (fun _ ↦ (1 : SU2Group)) V = V := fun V ↦ by
    funext e
    rw [turn_apply, one_mul]
  have h := plaqPartition_eq_pathK SU2Group (M := M) (L := 3 + 1) (n := 3) rfl
    (W := liveW κ A) (wt := timeW κ A) (ws := spaceW κ A) (c := fun _ ↦ (1 : SU2Group))
    (continuous_timeW κ A) (continuous_spaceW κ A) (fun _ ↦ Subgroup.one_mem _)
    (fun t e u ↦ by rw [liveW_inl κ h0]; simp) (fun t q u ↦ by rw [liveW_inr])
  refine h.trans (integral_congr_ae (Eventually.of_forall fun V ↦ ?_))
  change layerWeight (spaceW κ A) V *
      pathK μS (stepKernel SU2Group (timeW κ A)) (layerWeight (spaceW κ A)) 3 V
        (turn (fun _ ↦ (1 : SU2Group)) V) =
    layerWeight (spaceW κ A) V *
      pathK μS (stepKernel SU2Group (timeW κ A)) (layerWeight (spaceW κ A)) 3 V V
  rw [hone]

/-- The torus with the first side `1` and the weight `1` on the plaquettes of this side is one
slice. -/
lemma plaqPartition_one {W : Plaquette4D (cons4 1 M) → SU2Group → ℝ}
    {ws : Plaquette3D M → SU2Group → ℝ} (hws : ∀ q, Continuous (ws q))
    (hWt : ∀ (t : ZMod 1) (e : Link3D M) (u : SU2Group),
      W (plaqSplitEquiv 1 M (Sum.inl (t, e))) u = 1)
    (hWs : ∀ (t : ZMod 1) (q : Plaquette3D M) (u : SU2Group),
      W (plaqSplitEquiv 1 M (Sum.inr (t, q))) u = ws q u) :
    plaqPartition SU2Group (cons4 1 M) W = ∫ V, layerWeight ws V ∂μS := by
  have h := plaqPartition_eq_pathK SU2Group (M := M) (L := 1) (n := 0) rfl (W := W)
    (wt := fun _ _ ↦ (1 : ℝ)) (ws := ws) (c := fun _ ↦ (1 : SU2Group))
    (fun _ ↦ continuous_const) hws (fun _ ↦ Subgroup.one_mem _) (fun t e u ↦ hWt t e u) hWs
  refine h.trans (integral_congr_ae (Eventually.of_forall fun V ↦ ?_))
  change layerWeight ws V * stepKernel SU2Group (fun (_ : Link3D M) (_ : SU2Group) ↦ (1 : ℝ)) V
      (turn (fun _ ↦ (1 : SU2Group)) V) = layerWeight ws V
  have h1 : stepKernel SU2Group (fun (_ : Link3D M) (_ : SU2Group) ↦ (1 : ℝ)) V
      (turn (fun _ ↦ (1 : SU2Group)) V) = 1 := by
    unfold stepKernel stepWeight
    simp only [Finset.prod_const_one]
    rw [integral_const, probReal_univ, one_smul]
  rw [h1, mul_one]

lemma liveW_inl_dead {L : ℕ} (κ : ℝ) {A : Finset (Fin 4)} (h0 : (0 : Fin 4) ∉ A) (t : ZMod L)
    (e : Link3D M) :
    liveW κ A (plaqSplitEquiv L M (Sum.inl (t, e))) = fun _ ↦ 1 := by
  rcases e with ⟨x, a⟩
  exact ite_eq_right fun h : (0 : Fin 4) ∈ A ∧ Fin.succ a ∈ A ↦ h0 h.1

lemma spaceW_erase (κ : ℝ) (A : Finset (Fin 4)) (q : Plaquette3D M) :
    spaceW κ (A.erase 0) q = spaceW κ A q := by
  have h : ∀ a : Fin 3, Fin.succ a ∈ A.erase 0 ↔ Fin.succ a ∈ A := fun a ↦
    ⟨fun h ↦ Finset.mem_of_mem_erase h, fun h ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero a, h⟩⟩
  change (if Fin.succ q.2.1.1 ∈ A.erase 0 ∧ Fin.succ q.2.1.2 ∈ A.erase 0 then wB κ
      else fun _ ↦ 1) =
    if Fin.succ q.2.1.1 ∈ A ∧ Fin.succ q.2.1.2 ∈ A then wB κ else fun _ ↦ 1
  by_cases hq : Fin.succ q.2.1.1 ∈ A ∧ Fin.succ q.2.1.2 ∈ A
  · rw [ite_eq_left hq, ite_eq_left ⟨(h _).mpr hq.1, (h _).mpr hq.2⟩]
  · rw [ite_eq_right hq, ite_eq_right fun h' ↦ hq ⟨(h _).mp h'.1, (h _).mp h'.2⟩]

/-- The slice as a torus with the first side `1`. -/
lemma liveZ_eq_slice (κ : ℝ) (A : Finset (Fin 4)) :
    liveZ κ (cons4 1 M) (A.erase 0) = ∫ V, layerWeight (spaceW κ A) V ∂μS :=
  plaqPartition_one (continuous_spaceW κ A)
    (fun t e u ↦ by rw [liveW_inl_dead κ (Finset.notMem_erase 0 A)])
    (fun t q u ↦ by rw [liveW_inr, spaceW_erase])

/-- A product with a factor put on one weight. -/
lemma prod_update_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → SU2Group → ℝ) (i₀ : ι)
    (s : SU2Group → ℝ) (u : ι → SU2Group) :
    ∏ i, Function.update w i₀ (fun v ↦ s v * w i₀ v) i (u i) = s (u i₀) * ∏ i, w i (u i) := by
  have h1 : ∏ i ∈ Finset.univ.erase i₀, Function.update w i₀ (fun v ↦ s v * w i₀ v) i (u i) =
      ∏ i ∈ Finset.univ.erase i₀, w i (u i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h2 : Function.update w i₀ (fun v ↦ s v * w i₀ v) i₀ (u i₀) =
      s (u i₀) * w i₀ (u i₀) := by
    rw [Function.update_self]
  have h3 : w i₀ (u i₀) * ∏ i ∈ Finset.univ.erase i₀, w i (u i) = ∏ i, w i (u i) :=
    Finset.mul_prod_erase Finset.univ (fun i ↦ w i (u i)) (Finset.mem_univ i₀)
  calc ∏ i, Function.update w i₀ (fun v ↦ s v * w i₀ v) i (u i)
      = Function.update w i₀ (fun v ↦ s v * w i₀ v) i₀ (u i₀) *
          ∏ i ∈ Finset.univ.erase i₀, Function.update w i₀ (fun v ↦ s v * w i₀ v) i (u i) :=
        (Finset.mul_prod_erase Finset.univ
          (fun i ↦ Function.update w i₀ (fun v ↦ s v * w i₀ v) i (u i))
          (Finset.mem_univ i₀)).symm
    _ = s (u i₀) * (w i₀ (u i₀) * ∏ i ∈ Finset.univ.erase i₀, w i (u i)) := by
        rw [h1, h2, mul_assoc]
    _ = s (u i₀) * ∏ i, w i (u i) := by rw [h3]

/-- The mean of one plaquette of the slice, on the torus with the first side `1`. -/
lemma integral_plaquette_eq_slice (κ : ℝ) (A : Finset (Fin 4)) (q : Plaquette3D M) :
    ∫ U : Link4D (cons4 1 M) → SU2Group,
        χ (plaquetteHolonomy4D U (plaqSplitEquiv 1 M (Sum.inr (0, q)))) *
          ∏ p, liveW κ (A.erase 0) p (plaquetteHolonomy4D U p)
        ∂(linkHaar4D SU2Group (cons4 1 M)) =
      ∫ V, layerWeight (spaceW κ A) V * χ (plaquetteHolonomy3D V q) ∂μS := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have h0 : (0 : Fin 4) ∉ A.erase 0 := Finset.notMem_erase 0 A
  have e1 : ∫ U : Link4D (cons4 1 M) → SU2Group,
        χ (plaquetteHolonomy4D U (plaqSplitEquiv 1 M (Sum.inr (0, q)))) *
          ∏ p, liveW κ (A.erase 0) p (plaquetteHolonomy4D U p)
        ∂(linkHaar4D SU2Group (cons4 1 M)) =
      plaqPartition SU2Group (cons4 1 M)
        (Function.update (liveW κ (A.erase 0)) (plaqSplitEquiv 1 M (Sum.inr (0, q)))
          fun v ↦ χ v * liveW κ (A.erase 0) (plaqSplitEquiv 1 M (Sum.inr (0, q))) v) :=
    integral_congr_ae (Eventually.of_forall fun U ↦
      (prod_update_mul (liveW κ (A.erase 0)) (plaqSplitEquiv 1 M (Sum.inr (0, q))) χ
        fun p ↦ plaquetteHolonomy4D U p).symm)
  have hws : ∀ q', Continuous (Function.update (spaceW κ A) q
      (fun v ↦ χ v * spaceW κ A q v) q') := fun q' ↦ by
    by_cases h : q' = q
    · rw [h, Function.update_self]
      exact hs.mul (continuous_spaceW κ A q)
    · rw [Function.update_of_ne h]
      exact continuous_spaceW κ A q'
  have e2 := plaqPartition_one (M := M)
    (W := Function.update (liveW κ (A.erase 0)) (plaqSplitEquiv 1 M (Sum.inr (0, q)))
      fun v ↦ χ v * liveW κ (A.erase 0) (plaqSplitEquiv 1 M (Sum.inr (0, q))) v)
    (ws := Function.update (spaceW κ A) q fun v ↦ χ v * spaceW κ A q v) hws
    (fun t e u ↦ by
      have hne : plaqSplitEquiv 1 M (Sum.inl (t, e)) ≠ plaqSplitEquiv 1 M (Sum.inr (0, q)) :=
        fun h ↦ Sum.inl_ne_inr ((plaqSplitEquiv 1 M).injective h)
      rw [Function.update_of_ne hne, liveW_inl_dead κ h0])
    (fun t q' u ↦ by
      have ht : t = 0 := Subsingleton.elim t 0
      by_cases h : q' = q
      · rw [ht, h, Function.update_self, Function.update_self, liveW_inr, spaceW_erase]
      · have hne : plaqSplitEquiv 1 M (Sum.inr (t, q')) ≠
            plaqSplitEquiv 1 M (Sum.inr (0, q)) := fun h' ↦
          h (congrArg Prod.snd (Sum.inr.inj ((plaqSplitEquiv 1 M).injective h')))
        rw [Function.update_of_ne hne, Function.update_of_ne h, liveW_inr, spaceW_erase])
  rw [e1, e2]
  refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
  change ∏ q', Function.update (spaceW κ A) q (fun v ↦ χ v * spaceW κ A q v) q'
      (plaquetteHolonomy3D V q') = layerWeight (spaceW κ A) V * χ (plaquetteHolonomy3D V q)
  rw [prod_update_mul (spaceW κ A) q χ fun q' ↦ plaquetteHolonomy3D V q', mul_comm]
  rfl

/-! ## Part 6. One side -/

/-- **One side of the torus.** The partition function on a torus with the first side `4` is at
least the fourth power of that of its slice times `1 + 4 R ^ 6 n`, `n` the number of the live
squares of the slice. -/
theorem liveZ_step {κ : ℝ} (hκ : 0 ≤ κ) {A : Finset (Fin 4)} (h0 : (0 : Fin 4) ∈ A)
    (hM : ∀ a : Fin 3, Fin.succ a ∈ A → M a = 3 + 1) :
    (liveZ κ (cons4 1 M) (A.erase 0) *
        (1 + 4 * spinLevel 1 κ ^ 6 * ((liveSquares M A).card : ℝ))) ^ 4 ≤
      liveZ κ (cons4 (3 + 1) M) A := by
  have hD : Continuous (layerWeight (spaceW κ A) : (Link3D M → SU2Group) → ℝ) :=
    continuous_layerWeight (continuous_spaceW κ A)
  have hD0 : ∀ V : Link3D M → SU2Group, 0 < layerWeight (spaceW κ A) V := fun V ↦
    Finset.prod_pos fun q _ ↦ spaceW_pos κ A q _
  have hR : 0 ≤ spinLevel 1 κ := spinLevel_nonneg 1 hκ
  have hk := continuous_stepKernel (M := M) (continuous_timeW κ A)
  have hs := stepKernel_symm (M := M) (continuous_timeW κ A) (timeW_conj κ A) (timeW_inv κ A)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∫ V, layerWeight (spaceW κ A) V ∂μS := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQ]
    exact integral_pos_cont hD hD0
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = spinLevel 1 κ := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    rw [hRdef]
    exact hR
  -- every live square
  have hsq : ∀ q ∈ liveSquares M A,
      2 * R * Q ≤ ∫ V, layerWeight (spaceW κ A) V * χ (plaquetteHolonomy3D V q) ∂μS := by
    rintro ⟨x, ab⟩ hq
    have hq2 := (Finset.mem_filter.mp hq).2
    have h1 : Fin.succ ab.1.1 ∈ A := hq2.1
    have h2 : Fin.succ ab.1.2 ∈ A := hq2.2
    have d1 : (plaqSplitEquiv 1 M (Sum.inr ((0 : ZMod 1), (x, ab)))).2.1.1 ∈ A.erase 0 := by
      change Fin.succ ab.1.1 ∈ A.erase 0
      exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _, h1⟩
    have d2 : (plaqSplitEquiv 1 M (Sum.inr ((0 : ZMod 1), (x, ab)))).2.1.2 ∈ A.erase 0 := by
      change Fin.succ ab.1.2 ∈ A.erase 0
      exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _, h2⟩
    have d3 : cons4 1 M (plaqSplitEquiv 1 M (Sum.inr ((0 : ZMod 1), (x, ab)))).2.1.1 =
        3 + 1 := by
      change M ab.1.1 = 3 + 1
      exact hM _ h1
    have h3 := plaquette_mean_ge hκ d1 d2 d3
    rw [liveZ_eq_slice, integral_plaquette_eq_slice, ← hQ, ← hRdef] at h3
    exact h3
  have hform := form_ge hκ (A := A) (fun a ha ↦ by rw [hM a ha]; norm_num) hD
  rw [← hQ, ← hRdef] at hform
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ V, layerWeight (spaceW κ A) V *
    ∫ W, stepKernel SU2Group (timeW κ A) V W * layerWeight (spaceW κ A) W ∂μS ∂μS := ⟨_, rfl⟩
  rw [← hJ] at hform
  have hsum : ((liveSquares M A).card : ℝ) * (R ^ 4 * (2 * R * Q) ^ 2) ≤
      ∑ q ∈ liveSquares M A, R ^ 4 *
        (∫ V, layerWeight (spaceW κ A) V * χ (plaquetteHolonomy3D V q) ∂μS) ^ 2 := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun q hq ↦ ?_
    have h4 : 0 ≤ 2 * R * Q := by positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 (hsq q hq) 2) (by positivity)
  have hJ1 : Q ^ 2 * (1 + 4 * R ^ 6 * ((liveSquares M A).card : ℝ)) ≤ J := by
    refine le_trans (le_of_eq ?_) ((add_le_add le_rfl hsum).trans hform)
    ring
  have hfour := pow_four_le μS hk hs hD fun V ↦ (hD0 V).le
  rw [← hJ, ← hQ, ← liveZ_eq_chain κ h0] at hfour
  have hn : 0 ≤ ((liveSquares M A).card : ℝ) := Nat.cast_nonneg _
  have h5 : Q ^ 4 * (Q * (1 + 4 * R ^ 6 * ((liveSquares M A).card : ℝ))) ^ 4 ≤
      Q ^ 4 * liveZ κ (cons4 (3 + 1) M) A := by
    have h6 : 0 ≤ Q ^ 2 * (1 + 4 * R ^ 6 * ((liveSquares M A).card : ℝ)) := by positivity
    refine le_trans (le_of_eq ?_) ((pow_le_pow_left₀ h6 hJ1 4).trans hfour)
    ring
  rw [liveZ_eq_slice, ← hQ, ← hRdef]
  exact le_of_mul_le_mul_left h5 (pow_pos hQ0 4)

/-- The number of the live squares of a slice. -/
lemma card_liveSquares (A : Finset (Fin 4)) :
    (liveSquares M A).card = (∏ a, M a) *
      ((Finset.univ : Finset { ab : Fin 3 × Fin 3 // ab.1 < ab.2 }).filter fun ab ↦
        Fin.succ ab.1.1 ∈ A ∧ Fin.succ ab.1.2 ∈ A).card := by
  have h : liveSquares M A = (Finset.univ : Finset (Site3D M)) ×ˢ
      ((Finset.univ : Finset { ab : Fin 3 × Fin 3 // ab.1 < ab.2 }).filter fun ab ↦
        Fin.succ ab.1.1 ∈ A ∧ Fin.succ ab.1.2 ∈ A) := by
    ext q
    simp [liveSquares]
  rw [h, Finset.card_product, Finset.card_univ, Fintype.card_pi]
  congr 1
  exact Finset.prod_congr rfl fun a _ ↦ ZMod.card (M a)

end Sides

/-! ## Part 7. The torus of side four -/

section Four

/-- The partition function on a torus with permuted axes. -/
lemma liveZ_of_perm (κ : ℝ) {N N' : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)]
    (σ : Equiv.Perm (Fin 4)) {A A' : Finset (Fin 4)} (hN : N ∘ σ = N')
    (hA : permAxes σ A = A') : liveZ κ N A = liveZ κ N' A' := by
  subst hN
  subst hA
  exact (liveZ_perm κ N σ A).symm

/-- With no live plaquette the partition function is `1`. -/
lemma liveZ_eq_one (κ : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {A : Finset (Fin 4)}
    (h : ∀ a b : Fin 4, a < b → ¬ (a ∈ A ∧ b ∈ A)) : liveZ κ N A = 1 := by
  have h1 : ∀ (p : Plaquette4D N) (u : SU2Group), liveW κ A p u = 1 := fun p u ↦ by
    rw [show liveW κ A p = fun _ ↦ 1 from ite_eq_right (h _ _ p.2.2)]
  unfold liveZ plaqPartition
  simp only [h1, Finset.prod_const_one]
  rw [integral_const, probReal_univ, one_smul]

/-- The sides of the slice of the step in one plane. -/
def sideA : Fin 3 → ℕ := ![1, 1, 3 + 1]

/-- The sides of the slice of the step in three axes. -/
def sideB : Fin 3 → ℕ := ![1, 3 + 1, 3 + 1]

/-- The sides of the slice of the step in four axes. -/
def sideC : Fin 3 → ℕ := ![3 + 1, 3 + 1, 3 + 1]

instance instNeZeroSideA (a : Fin 3) : NeZero (sideA a) := ⟨by revert a; decide +kernel⟩

instance instNeZeroSideB (a : Fin 3) : NeZero (sideB a) := ⟨by revert a; decide +kernel⟩

instance instNeZeroSideC (a : Fin 3) : NeZero (sideC a) := ⟨by revert a; decide +kernel⟩

/-- **The torus of side four with the weight over its mean on every plaquette.** -/
theorem liveZ_four_ge {κ : ℝ} (hκ : 0 ≤ κ) :
    ((1 + 64 * spinLevel 1 κ ^ 6) ^ 4 * (1 + 768 * spinLevel 1 κ ^ 6)) ^ 4 ≤
      liveZ κ (cons4 (3 + 1) sideC) Finset.univ := by
  have hR : 0 ≤ spinLevel 1 κ := spinLevel_nonneg 1 hκ
  have hR6 : 0 ≤ spinLevel 1 κ ^ 6 := pow_nonneg hR 6
  -- one plane
  have a1 := liveZ_step (M := sideA) hκ (A := {0, 3}) (by decide) (by decide +kernel)
  have a2 : liveZ κ (cons4 1 sideA) (({0, 3} : Finset (Fin 4)).erase 0) = 1 :=
    liveZ_eq_one κ _ (by decide +kernel)
  have a3 : 1 ≤ liveZ κ (cons4 (3 + 1) sideA) {0, 3} := by
    refine le_trans ?_ a1
    rw [a2, one_mul]
    refine one_le_pow₀ ?_
    have h : 0 ≤ 4 * spinLevel 1 κ ^ 6 * ((liveSquares sideA {0, 3}).card : ℝ) := by positivity
    linarith
  -- three axes
  have b0 : liveZ κ (cons4 1 sideB) (({0, 2, 3} : Finset (Fin 4)).erase 0) =
      liveZ κ (cons4 (3 + 1) sideA) {0, 3} :=
    liveZ_of_perm κ (Equiv.swap 0 2) (by decide +kernel) (by decide +kernel)
  have b1 := liveZ_step (M := sideB) hκ (A := {0, 2, 3}) (by decide) (by decide +kernel)
  have b2 : (liveSquares sideB {0, 2, 3}).card = 16 := by
    rw [card_liveSquares]
    decide +kernel
  have b3 : (1 + 64 * spinLevel 1 κ ^ 6) ^ 4 ≤ liveZ κ (cons4 (3 + 1) sideB) {0, 2, 3} := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 4) b1
    rw [b0, b2]
    have h1 : (1 : ℝ) * (1 + 4 * spinLevel 1 κ ^ 6 * ((16 : ℕ) : ℝ)) ≤
        liveZ κ (cons4 (3 + 1) sideA) {0, 3} * (1 + 4 * spinLevel 1 κ ^ 6 * ((16 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right a3 (by positivity)
    refine le_trans (le_of_eq ?_) h1
    push_cast
    ring
  -- four axes
  have c0 : liveZ κ (cons4 1 sideC) ((Finset.univ : Finset (Fin 4)).erase 0) =
      liveZ κ (cons4 (3 + 1) sideB) {0, 2, 3} :=
    liveZ_of_perm κ (Equiv.swap 0 1) (by decide +kernel) (by decide +kernel)
  have c1 := liveZ_step (M := sideC) hκ (A := Finset.univ) (Finset.mem_univ 0)
    (by decide +kernel)
  have c2 : (liveSquares sideC Finset.univ).card = 192 := by
    rw [card_liveSquares]
    decide +kernel
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 4) c1
  rw [c0, c2]
  have h1 : (1 + 64 * spinLevel 1 κ ^ 6) ^ 4 * (1 + 4 * spinLevel 1 κ ^ 6 * ((192 : ℕ) : ℝ)) ≤
      liveZ κ (cons4 (3 + 1) sideB) {0, 2, 3} *
        (1 + 4 * spinLevel 1 κ ^ 6 * ((192 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right b3 (by positivity)
  refine le_trans (le_of_eq ?_) h1
  push_cast
  ring

/-- With every axis live the partition function is that of Wilson over the means of the
plaquettes. -/
lemma liveZ_univ (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    liveZ β N Finset.univ = wilsonPartition4D SU2Group χ β N /
      tiltZ χ β ^ Fintype.card (Plaquette4D N) := by
  have h : ∀ U : Link4D N → SU2Group,
      ∏ p, liveW β Finset.univ p (plaquetteHolonomy4D U p) =
        wilsonBoltzmann4D χ β U / tiltZ χ β ^ Fintype.card (Plaquette4D N) := fun U ↦ by
    have h1 : ∀ p : Plaquette4D N, liveW β Finset.univ p (plaquetteHolonomy4D U p) =
        Real.exp (β * χ (plaquetteHolonomy4D U p)) / tiltZ χ β := fun p ↦ by
      have h2 : liveW β Finset.univ p = wB β :=
        ite_eq_left ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      rw [h2]
      rfl
    rw [Finset.prod_congr rfl fun p _ ↦ h1 p, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, ← Real.exp_sum, ← Finset.mul_sum]
    rfl
  unfold liveZ plaqPartition wilsonPartition4D
  rw [← integral_div]
  exact integral_congr_ae (Eventually.of_forall h)

/-- **The partition function of Wilson on the torus `4 ^ 4` from below**, at every coupling
`β ≥ 0`. The denominator is the product of the means of its `1536` plaquettes. -/
theorem wilsonPartition4D_four_ge {β : ℝ} (hβ : 0 ≤ β) :
    ((1 + 64 * spinLevel 1 β ^ 6) ^ 4 * (1 + 768 * spinLevel 1 β ^ 6)) ^ 4 ≤
      wilsonPartition4D SU2Group χ β (boxFull4D 2) /
        (tiltZ χ β ^ Fintype.card (Plaquette4D fun _ : Fin 4 ↦ 2)) ^ 16 := by
  have hcard : Fintype.card (Plaquette4D (boxFull4D 2)) =
      Fintype.card (Plaquette4D fun _ : Fin 4 ↦ 2) * 16 := by
    rw [card_plaquette4D, card_plaquette4D]
    decide +kernel
  have hbox : liveZ β (boxFull4D 2) Finset.univ =
      liveZ β (cons4 (3 + 1) sideC) Finset.univ :=
    liveZ_of_perm β (Equiv.refl (Fin 4)) (by decide +kernel) (by decide +kernel)
  rw [← pow_mul, ← hcard, ← liveZ_univ, hbox]
  exact liveZ_four_ge hβ

end Four

end

end Aperanton.TorusOfSideFourFromBelow4D
