/-
  Aperanton.PlaquetteSetJointLargeFieldBound4D
  The joint large-field bound for a SET of plaquettes of one reflection orbit, on a box of four
  even sides: the probability that every plaquette of the set has a deficit of at least `δ` is
  at most `(C exp (-(β δ / 4))) ^ (number of plaquettes)`. (UNB) is not proved; (A) is not
  proved; `hmgf` and `hoffB` are not proved.
-/
import Aperanton.PlaquetteArrangementChessboardJointBound4D

/-!
# The joint large-field bound for a set of plaquettes

WHY. The library's large-field bound (`plaquette_largeField_of_floor_evenBox`, row `EB4`) is the
bound of ONE rough plaquette: a marginal bound. The sum over sets of rough cells on the line
that gives `hoffB` needs the weight of a SET of rough plaquettes: the product of the one-plaquette
weights. Root 857 gives the joint bound of a set from the bound of the all-orbit total; the
all-orbit total of the exponential of the deficit is bounded by the library's two estimates of
the partition function. This module joins them.

WHAT THE MODULE HOLDS, on a box with `N μ = 2 n μ` whose half sides `n 2`, `n 3` are even, for
the plaquettes of the plane `(0, 1)` at the sites `(t₀, t₁, 2 k₂ + 1, 2 k₃ + 1)`.

* `JLF0` (`prod_zmod_val_eq_prod_range`, `orbitProd_eq_evenOrbitProd`). The product over the
  orbit in the indexing of root 857 is the library's `evenOrbitProd`.
* `JLF1` (`ymExpect4D_evenOrbitProd_exp_le`). THE ALL-ORBIT TOTAL. With `s ≤ s 1` and a floor
  `m` of the plaquette on an open `W ∋ 1`, for `0 ≤ θ ≤ β`: the expectation of the product over
  the whole orbit of `exp (θ (s 1 - s (U_p)))` is at most
  `((probHaar G W)⁻¹ ^ 16 * exp (24 β (s 1 - m))) ^ (number of plaquettes of the orbit)`.
* `JLF2` (`ymExpect4D_orbit_set_exp_deficit_le`). THE JOINT EXPONENTIAL MOMENT. For EVERY set `S`
  of plaquettes of the orbit the expectation of the product over `S` of
  `exp (θ (s 1 - s (U_p)))` is at most `((probHaar G W)⁻¹ ^ 16 * exp (24 β (s 1 - m))) ^ S.card`.
* `JLF3` (`orbit_plaquetteSet_largeField_of_floor`,
  `orbit_plaquetteSet_largeField_bound`). THE JOINT LARGE-FIELD BOUND. For every deficit `δ > 0`
  there is `C > 0`, free of the box, of the set and of the coupling, such that at every `β ≥ 0`
  and for EVERY set `S` of plaquettes of the orbit
  `wilsonProb4D {every plaquette of S has the deficit at least δ} ≤ (C exp (-(β δ / 4))) ^ S.card`.
  The constant and the rate are those of the one-plaquette bound of row `EB4`.

WHAT IT IS NOT. One orbit (one plane, the odd places of the two other axes); a set of
plaquettes of several orbits is bounded through Hölder's inequality over the orbits, which is
not in this module. It is a bound of rough PLAQUETTES of the bare Wilson measure; the bad cells
of one block step of the tower (root 852) also ask the block kernel, which is not in it. It
binds `ymExpect4D` and `wilsonProb4D`; it holds for every compact group.
-/

open MeasureTheory Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.WeakCouplingFloor4D
open Aperanton.PlaquetteChessboard4D Aperanton.PlaquetteLargeFieldRate4D
open Aperanton.EvenSideChessboard4D Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.PlaquetteArrangementChessboardJointBound4D

namespace Aperanton.PlaquetteSetJointLargeFieldBound4D

noncomputable section

/-! ## Section 0 (`JLF0`). The two indexings of the odd places -/

/-- A product over the residues modulo `n` of a function of the residue's value is the product
    over the range. -/
theorem prod_zmod_val_eq_prod_range {n : ℕ} [NeZero n] (f : ℕ → ℝ) :
    ∏ k : ZMod n, f k.val = ∏ j ∈ Finset.range n, f j := by
  refine Finset.prod_nbij' (fun k ↦ k.val) (fun j ↦ (j : ZMod n)) ?_ ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_range.mpr (ZMod.val_lt k)
  · intro j _
    exact Finset.mem_univ _
  · intro k _
    exact ZMod.natCast_zmod_val k
  · intro j hj
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
  · intro k _
    rfl

section Main

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The product over the orbit in the indexing of root 857 is the library's orbit product. -/
theorem orbitProd_eq_evenOrbitProd {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    [NeZero (n 2)] [NeZero (n 3)] (h : ℝ → ℝ) (s : G → ℝ) (U : Link4D N → G) :
    ∏ k₃ : ZMod (n 3), ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
      h (orbitPlaqVal s n U t₀ t₁ k₂ k₃) = evenOrbitProd h s n U :=
  (Finset.prod_congr rfl fun k₃ _ ↦
    prod_zmod_val_eq_prod_range (n := n 2) fun j₂ ↦ ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
      h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2))
        ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))))).trans
    (prod_zmod_val_eq_prod_range (n := n 3) fun j₃ ↦ ∏ j₂ ∈ Finset.range (n 2),
      ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
        h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2))
          ((2 * j₃ + 1 : ℕ) : ZMod (N 3)))))

/-! ## Section 1 (`JLF1`). The all-orbit total of the exponential of the deficit -/

/-- **`JLF1` (`ymExpect4D_evenOrbitProd_exp_le`).** The expectation of the product over the whole
    orbit of `exp (θ (s 1 - s (U_p)))` is at most the one-plaquette constant of row `EB3` to the
    number of plaquettes of the orbit. -/
theorem ymExpect4D_evenOrbitProd_exp_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) {s : G → ℝ}
    (hs : Continuous s) (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W)
    (h1W : (1 : G) ∈ W) {m : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, m ≤ s (a * b * c⁻¹ * d⁻¹))
    {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) :
    ymExpect4D G s β N (fun U ↦ evenOrbitProd (fun r ↦ Real.exp (θ * (s 1 - r))) s n U) ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - m))) ^
        (2 * n 0 * (2 * n 1) * n 2 * n 3) := by
  have hβ : 0 ≤ β := hθ0.trans hθβ
  have hv : 0 < ((probHaar G) W).toReal :=
    ENNReal.toReal_pos (hW.measure_pos (probHaar G) ⟨1, h1W⟩).ne' (measure_ne_top _ _)
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = 2 * n 0 * (2 * n 1) * n 2 * n 3 := ⟨_, rfl⟩
  have hcardL : Fintype.card (Link4D N) = 16 * V := by
    rw [card_link4D, Fin.prod_univ_four, hN 0, hN 1, hN 2, hN 3, hV]
    ring
  have hcardP : (Fintype.card (Plaquette4D N) : ℝ) = 24 * (V : ℝ) := by
    have hnat : Fintype.card (Plaquette4D N) = 24 * V := by
      rw [card_plaquette4D, Fin.prod_univ_four, hN 0, hN 1, hN 2, hN 3, hV]
      ring
    rw [hnat]; norm_num
  have hE0 : 0 ≤ ymExpect4D G s β N
      (fun U ↦ evenOrbitProd (fun r ↦ Real.exp (θ * (s 1 - r))) s n U) :=
    ymExpect4D_nonneg G hs β N fun U ↦ by
      unfold evenOrbitProd
      exact Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hA := ymExpect4D_evenOrbitProd_exp_mul_partition_le n hN hs hmax hθ0 hθβ
  rw [hcardP] at hA
  have hlow := wilsonPartition4D_ge_smallBall hs hW hm hβ N
  rw [hcardL, hcardP] at hlow
  rw [← hV]
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ, v = ((probHaar G) W).toReal := ⟨_, rfl⟩
  rw [← hvdef] at hv hlow ⊢
  have hD : 0 < v ^ (16 * V) * Real.exp (β * (m * (24 * (V : ℝ)))) :=
    mul_pos (pow_pos hv _) (Real.exp_pos _)
  have hform : (v⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - m))) ^ V *
      (v ^ (16 * V) * Real.exp (β * (m * (24 * (V : ℝ))))) =
      Real.exp (β * (s 1 * (24 * (V : ℝ)))) := by
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    have h1 : v⁻¹ ^ (16 * V) * v ^ (16 * V) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hv.ne', one_pow]
    calc v⁻¹ ^ (16 * V) * Real.exp ((V : ℝ) * (24 * β * (s 1 - m))) *
          (v ^ (16 * V) * Real.exp (β * (m * (24 * (V : ℝ)))))
        = (v⁻¹ ^ (16 * V) * v ^ (16 * V)) *
          (Real.exp ((V : ℝ) * (24 * β * (s 1 - m))) *
            Real.exp (β * (m * (24 * (V : ℝ))))) := by ring
      _ = Real.exp (β * (s 1 * (24 * (V : ℝ)))) := by
          rw [h1, one_mul, ← Real.exp_add]
          congr 1
          ring
  refine le_of_mul_le_mul_right ?_ hD
  rw [hform]
  exact (mul_le_mul_of_nonneg_left hlow hE0).trans hA

/-! ## Section 2 (`JLF2`). The joint exponential moment of a set of plaquettes -/

/-- **`JLF2` (`ymExpect4D_orbit_set_exp_deficit_le`).** For every set `S` of plaquettes of the
    orbit, the expectation of the product over `S` of `exp (θ (s 1 - s (U_p)))` is at most the
    one-plaquette constant of row `EB3` to the number of plaquettes of `S`. -/
theorem ymExpect4D_orbit_set_exp_deficit_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [NeZero (n 2)] [NeZero (n 3)] {n₂' n₃' : ℕ}
    (h2 : n 2 = 2 * n₂') (h3 : n 3 = 2 * n₃') {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {m : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, m ≤ s (a * b * c⁻¹ * d⁻¹))
    {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β)
    (S : Finset (ZMod (N 0) × ZMod (N 1) × ZMod (n 2) × ZMod (n 3))) :
    ymExpect4D G s β N (fun U ↦ ∏ i ∈ S,
        Real.exp (θ * (s 1 - orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2))) ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - m))) ^ S.card := by
  have hv : 0 < ((probHaar G) W).toReal :=
    ENNReal.toReal_pos (hW.measure_pos (probHaar G) ⟨1, h1W⟩).ne' (measure_ne_top _ _)
  have hW0 : 0 < (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - m)) :=
    mul_pos (pow_pos (inv_pos.mpr hv) _) (Real.exp_pos _)
  have hall := ymExpect4D_evenOrbitProd_exp_le n hN hs hmax hW h1W hm hθ0 hθβ
  have hfun : (fun U : Link4D N → G ↦ ∏ k₃ : ZMod (n 3), ∏ k₂ : ZMod (n 2),
      ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
        (fun r ↦ Real.exp (θ * (s 1 - r))) (orbitPlaqVal s n U t₀ t₁ k₂ k₃)) =
      fun U ↦ evenOrbitProd (fun r ↦ Real.exp (θ * (s 1 - r))) s n U :=
    funext fun U ↦ orbitProd_eq_evenOrbitProd n (fun r ↦ Real.exp (θ * (s 1 - r))) s U
  have hprodW : ∏ _k₃ : ZMod (n 3), ∏ _k₂ : ZMod (n 2), ∏ _t₁ : ZMod (N 1),
      ∏ _t₀ : ZMod (N 0),
        ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - m))) =
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - m))) ^
        (2 * n 0 * (2 * n 1) * n 2 * n 3) := by
    simp only [Finset.prod_const, Finset.card_univ, ZMod.card, ← pow_mul]
    rw [hN 0, hN 1]
  exact ymExpect4D_orbit_set_joint_le n hN h2 h3 hs hs_conj hs_inv β
    (h := fun r ↦ Real.exp (θ * (s 1 - r)))
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    (fun r ↦ (Real.exp_pos _).le) hW0
    (le_of_eq_of_le (congrArg (ymExpect4D G s β N) hfun) (hall.trans (le_of_eq hprodW.symm))) S

/-! ## Section 3 (`JLF3`). The joint large-field bound -/

/-- **`JLF3`, from a floor (`orbit_plaquetteSet_largeField_of_floor`).** With a floor of the
    plaquette at `δ / 96` on an open `W ∋ 1`: at every `β ≥ 0` and for every set `S` of
    plaquettes of the orbit, the probability that every plaquette of `S` has the deficit at
    least `δ` is at most `((probHaar G W)⁻¹ ^ 16 * exp (-(β δ / 4))) ^ S.card`. -/
theorem orbit_plaquetteSet_largeField_of_floor {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [NeZero (n 2)] [NeZero (n 3)] {n₂' n₃' : ℕ}
    (h2 : n 2 = 2 * n₂') (h3 : n 3 = 2 * n₃') {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (ZMod (N 0) × ZMod (N 1) × ZMod (n 2) × ZMod (n 3))) :
    wilsonProb4D G s β N
        {U | ∀ i ∈ S, δ ≤ s 1 - orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2} ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^ S.card := by
  have hcont : ∀ i : ZMod (N 0) × ZMod (N 1) × ZMod (n 2) × ZMod (n 3),
      Continuous (fun U : Link4D N → G ↦
        s 1 - orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2) := fun i ↦
    continuous_const.sub (continuous_plaqVal hs 0 1 lt01 _)
  have hmeas : MeasurableSet {U : Link4D N → G |
      ∀ i ∈ S, δ ≤ s 1 - orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2} := by
    have hEq : {U : Link4D N → G |
        ∀ i ∈ S, δ ≤ s 1 - orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2} =
        ⋂ i, ⋂ (_ : i ∈ S), {U : Link4D N → G |
          δ ≤ s 1 - orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2} := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hEq]
    exact (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (hcont i)).measurableSet
  have hFcont : Continuous (fun U : Link4D N → G ↦
      Real.exp (-(β / 2 * δ)) ^ S.card * ∏ i ∈ S,
        Real.exp (β / 2 * (s 1 - orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2))) :=
    continuous_const.mul (continuous_finsetProd _ fun i _ ↦
      Real.continuous_exp.comp (continuous_const.mul (hcont i)))
  have hle := wilsonProb4D_le_ymExpect4D G hs β N hmeas hFcont
    (fun U ↦ mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
      (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
    (fun U hU ↦ by
      have hU' : ∀ i ∈ S, δ ≤ s 1 - orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2 := hU
      have hrw : Real.exp (-(β / 2 * δ)) ^ S.card * ∏ i ∈ S,
          Real.exp (β / 2 * (s 1 - orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2)) =
          ∏ i ∈ S, (Real.exp (-(β / 2 * δ)) *
            Real.exp (β / 2 * (s 1 - orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
      rw [hrw]
      refine Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
        (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i hi ↦ ?_
      have h1 : (1 : ℝ) ≤ Real.exp (-(β / 2 * δ) +
          β / 2 * (s 1 - orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2)) :=
        Real.one_le_exp (by
          have := mul_le_mul_of_nonneg_left (hU' i hi) (by linarith : (0 : ℝ) ≤ β / 2)
          linarith)
      rw [Real.exp_add] at h1
      exact h1)
  have hEq := ymExpect4D_const_mul G s β N (Real.exp (-(β / 2 * δ)) ^ S.card)
    (fun U ↦ ∏ i ∈ S,
      Real.exp (β / 2 * (s 1 - orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2)))
  have hmom := ymExpect4D_orbit_set_exp_deficit_le n hN h2 h3 hs hs_conj hs_inv hmax hW h1W hm
    (θ := β / 2) (β := β) (by linarith) (by linarith) S
  have hfin : Real.exp (-(β / 2 * δ)) ^ S.card *
      ((((probHaar G) W).toReal)⁻¹ ^ 16 *
        Real.exp (24 * β * (s 1 - (s 1 - δ / 96)))) ^ S.card =
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^ S.card := by
    rw [← mul_pow]
    congr 1
    have h2e : Real.exp (-(β * δ / 4)) =
        Real.exp (-(β / 2 * δ)) * Real.exp (24 * β * (s 1 - (s 1 - δ / 96))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h2e]
    ring
  exact ((hle.trans (le_of_eq hEq)).trans
    (mul_le_mul_of_nonneg_left hmom (pow_nonneg (Real.exp_pos _).le _))).trans (le_of_eq hfin)

/-- **`JLF3` (`orbit_plaquetteSet_largeField_bound`).** THE JOINT LARGE-FIELD BOUND FOR A SET OF
    PLAQUETTES OF ONE ORBIT. For every deficit `δ > 0` there is a constant `C > 0`, free of the
    box, of the set and of the coupling, such that at every `β ≥ 0`, on every box with
    `N μ = 2 n μ` whose half sides `n 2`, `n 3` are even, and for EVERY set `S` of plaquettes of
    the orbit, the probability that every plaquette of `S` has the deficit at least `δ` is at
    most `(C * exp (-(β δ / 4))) ^ S.card`. -/
theorem orbit_plaquetteSet_largeField_bound {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
      (n : Fin 4 → ℕ) [NeZero (n 2)] [NeZero (n 3)] (n₂' n₃' : ℕ), (∀ μ, N μ = 2 * n μ) →
      n 2 = 2 * n₂' → n 3 = 2 * n₃' →
      ∀ S : Finset (ZMod (N 0) × ZMod (N 1) × ZMod (n 2) × ZMod (n 3)),
      wilsonProb4D G s β N
          {U | ∀ i ∈ S, δ ≤ s 1 - orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2} ≤
        (C * Real.exp (-(β * δ / 4))) ^ S.card := by
  obtain ⟨W, hW, h1W, hm⟩ := exists_open_plaquette_floor hs (η := δ / 96) (by positivity)
  have hv : 0 < ((probHaar G) W).toReal :=
    ENNReal.toReal_pos (hW.measure_pos (probHaar G) ⟨1, h1W⟩).ne' (measure_ne_top _ _)
  refine ⟨(((probHaar G) W).toReal)⁻¹ ^ 16, pow_pos (inv_pos.mpr hv) _, ?_⟩
  intro β hβ N _ n _ _ n₂' n₃' hN h2 h3 S
  exact orbit_plaquetteSet_largeField_of_floor n hN h2 h3 hs hs_conj hs_inv hmax hW h1W hm hβ S

end Main

end

end Aperanton.PlaquetteSetJointLargeFieldBound4D
