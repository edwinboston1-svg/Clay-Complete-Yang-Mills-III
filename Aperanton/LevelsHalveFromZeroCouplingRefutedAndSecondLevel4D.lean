/-
  Aperanton/LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D.lean -- THE HYPOTHESIS OF LH2
  AND LH3 OF ROOT 799 IS CONTRADICTORY: THE HALVING OF THE LEVELS FROM THE COUPLING ZERO TO A
  POSITIVE COUPLING IS FALSE, BECAUSE THE GRAM SLICE HAS A SECOND LEVEL THERE (LZ1 TO LZ6).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md,
  section 9DX (staked before this module, commit 061c95ce6f).  2026-12-05.

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  Nothing here proves either.  This module corrects
  the record of root 799 (`LevelsHalvingUnboundedCold4D`).

    LZ1 `gramEig_zero_coupling_eq_zero_off`: at the coupling zero every level but one is 0.
    LZ2 `oneLevel_of_levelsHalve_from_zero`: the halving from 0 gives one level.
    LZ3 `rankOne_of_eigenvalues_eq_zero_off`; `Loop4`, `loopChar`, `loopChar_gauge3D`,
        `loopChar_eq_sum`, `prod_polyModeFn_loopMode`.
    LZ4 `not_oneLevel_of_loop`: THE SECOND LEVEL at every positive coupling and every
        truncation `K ≥ 1`, on a slice with a closed loop of four links, for a character that
        is not constant.
    LZ5 `not_levelsHalve_from_zero`: for a carrier, on the slice of side four.
    LZ6 `levelsHalve_walk_hypothesis_false`: the hypotheses of LH2 are contradictory.

  WHAT THIS IS NOT.  LZ4 is about the truncations `K ≥ 1`; no limit in `K` is taken, so it is
  not a positivity of the exact defect.  Nothing is said about the halving between two
  positive couplings, which is the open statement of root 803.  No rung and no cold box is
  proved.  No orthogonality relation of matrix coefficients is used.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.LevelsHalvingUnboundedCold4D
import Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Aperanton.LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D

open Filter Topology MeasureTheory
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D
open Aperanton.LevelsHalvingUnboundedCold4D

noncomputable section

/-! ## Part 0. LZ3, the matrix lemma -/

/-- **LZ3 (`rankOne_of_eigenvalues_eq_zero_off`).** A real symmetric matrix whose eigenvalues
    vanish off one index is a multiple of the square of one vector. -/
theorem rankOne_of_eigenvalues_eq_zero_off {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (i₀ : I)
    (h0 : ∀ i, i ≠ i₀ → hA.eigenvalues i = 0) :
    ∃ (v : I → ℝ) (lam : ℝ), ∀ a b, A a b = lam * v a * v b := by
  have hspecH : A = (hA.eigenvectorUnitary : Matrix I I ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix I I ℝ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      hA.spectral_theorem
  refine ⟨fun a ↦ (hA.eigenvectorUnitary : Matrix I I ℝ) a i₀, hA.eigenvalues i₀,
    fun a b ↦ ?_⟩
  have h1 : A a b = ∑ i, (hA.eigenvectorUnitary : Matrix I I ℝ) a i * hA.eigenvalues i *
      (hA.eigenvectorUnitary : Matrix I I ℝ) b i := by
    have h := congrFun (congrFun hspecH a) b
    rw [h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
  rw [h1, Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [h0 i hi]; ring)
    (fun h ↦ absurd (Finset.mem_univ i₀) h)]
  ring

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. LZ1, LZ2: one level at the coupling zero, and what the halving carries -/

/-- The truncated partition function at the coupling zero is one. -/
theorem polyPartition4D_zero_coupling {d : ℕ} (R : ContUnitaryRep G d) (K : ℕ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : polyPartition4D G R 0 K N = 1 := by
  have hw0 : ∀ g : G, wPoly G R 0 K g = 1 := fun g ↦ by
    unfold wPoly
    rw [Finset.sum_range_succ']
    simp [zero_mul]
  have hb0 : ∀ U : Link4D N → G, polyBoltzmann4D G R 0 K U = 1 := fun U ↦ by
    unfold polyBoltzmann4D
    simp [hw0]
  unfold polyPartition4D
  simp [hb0]

/-- **LZ1 (`gramEig_zero_coupling_eq_zero_off`).** At the coupling zero, on every slice and at
    every truncation, every level of the Gram slice but one is zero. -/
theorem gramEig_zero_coupling_eq_zero_off (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (K : ℕ) :
    ∃ i₀ : SliceMode M d K, ∀ i, i ≠ i₀ → gramEig G M R 0 K i = 0 := by
  classical
  have e1 := polyPartition4D_zero_coupling G R K (cons4 1 M)
  rw [polyPartition4D_eq_sum_gramEig G R (le_refl (0 : ℝ)) M 1 one_pos] at e1
  have e2 := polyPartition4D_zero_coupling G R K (cons4 2 M)
  rw [polyPartition4D_eq_sum_gramEig G R (le_refl (0 : ℝ)) M 2 two_pos] at e2
  simp only [pow_one] at e1
  have hnn : ∀ i, 0 ≤ gramEig G M R 0 K i := fun i ↦ gramEig_nonneg G M R 0 K i
  have hle1 : ∀ i, gramEig G M R 0 K i ≤ 1 := fun i ↦ by
    rw [← e1]
    exact Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
  have hsum : ∑ i : SliceMode M d K,
      gramEig G M R 0 K i * (1 - gramEig G M R 0 K i) = 0 := by
    have hpt : ∀ i : SliceMode M d K, gramEig G M R 0 K i * (1 - gramEig G M R 0 K i) =
        gramEig G M R 0 K i - gramEig G M R 0 K i ^ 2 := fun i ↦ by ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, e1, e2, sub_self]
  have hzero : ∀ i, gramEig G M R 0 K i * (1 - gramEig G M R 0 K i) = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hnn j) (sub_nonneg.mpr (hle1 j))).mp hsum i (Finset.mem_univ i)
  have h01 : ∀ i, gramEig G M R 0 K i ≠ 0 → gramEig G M R 0 K i = 1 := fun i hi ↦ by
    rcases mul_eq_zero.mp (hzero i) with h | h
    · exact absurd h hi
    · linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : SliceMode M d K, gramEig G M R 0 K i₀ ≠ 0 := by
    by_contra hcon
    have hall : ∀ i : SliceMode M d K, gramEig G M R 0 K i = 0 := fun i ↦
      by_contra fun h ↦ hcon ⟨i, h⟩
    simp [hall] at e1
  refine ⟨i₀, fun i hi ↦ ?_⟩
  by_contra hne
  have hpair : gramEig G M R 0 K i + gramEig G M R 0 K i₀ ≤
      ∑ j : SliceMode M d K, gramEig G M R 0 K j := by
    rw [← Finset.sum_pair hi]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hnn j
  rw [e1, h01 i hne, h01 i₀ hi₀] at hpair
  norm_num at hpair

/-- **LZ2 (`oneLevel_of_levelsHalve_from_zero`).** The halving of the levels from the coupling
    zero to a coupling `β ≥ 0` leaves one level at `β`: every level but one is zero. -/
theorem oneLevel_of_levelsHalve_from_zero (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (h : LevelsHalve G M R 0 β K) :
    ∃ i₀ : SliceMode M d K, ∀ i, i ≠ i₀ → gramEig G M R β K i = 0 := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨j₀, hj₀⟩ := gramEig_zero_coupling_eq_zero_off G M R K
  refine ⟨σ j₀, fun i hi ↦ ?_⟩
  have hi' : σ.symm i ≠ j₀ := fun hEq ↦ hi (by rw [← hEq, Equiv.apply_symm_apply])
  have h1 := hσ (σ.symm i)
  rw [Equiv.apply_symm_apply] at h1
  have hz : gramModeRatio G M R 0 K (σ.symm i) = 0 := by
    unfold gramModeRatio
    rw [hj₀ _ hi', zero_div]
  rw [hz] at h1
  have hr : gramModeRatio G M R β K i = 0 :=
    pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h1 (sq_nonneg _))
  have htop := gramTopEig_pos G R hβ M K
  unfold gramModeRatio at hr
  exact (div_eq_zero_iff.mp hr).resolve_right htop.ne'

/-! ## Part 2. The modes of degree zero and one, and the parts of a matrix entry -/

/-- The mode of degree one with the base mode `α`. -/
def oneMode {d K : ℕ} (hK : 1 ≤ K) (α : BaseMode d) : PolyMode d K :=
  ⟨⟨1, Nat.lt_succ_of_le hK⟩, fun _ ↦ α⟩

/-- The mode function of the mode of degree zero is one. -/
theorem polyModeFn_default {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (g : G) :
    polyModeFn G R β (default : PolyMode d K) g = 1 := by
  change Real.sqrt (β ^ 0 / ((Nat.factorial 0 : ℕ) : ℝ)) *
    ∏ r : Fin 0, baseModeFn G R ((default : PolyMode d K).modes r) g = 1
  simp

/-- The mode function of a mode of degree one. -/
theorem polyModeFn_oneMode {d K : ℕ} (hK : 1 ≤ K) (R : ContUnitaryRep G d) (β : ℝ)
    (α : BaseMode d) (g : G) :
    polyModeFn G R β (oneMode hK α) g = Real.sqrt β * baseModeFn G R α g := by
  change Real.sqrt (β ^ 1 / ((Nat.factorial 1 : ℕ) : ℝ)) *
    ∏ _r : Fin 1, baseModeFn G R α g = Real.sqrt β * baseModeFn G R α g
  simp

/-- The base mode of the real part (`false`) or the imaginary part (`true`) of the matrix
    entry `(i, j)`. -/
def entryMode {d : ℕ} (s : Bool) (i j : Fin d) : BaseMode d :=
  bif s then Sum.inr (Sum.inr (Sum.inr (i, j))) else Sum.inr (Sum.inr (Sum.inl (i, j)))

/-- The real part (`false`) or the imaginary part (`true`) of a complex number. -/
def pt (s : Bool) (z : ℂ) : ℝ := bif s then z.im else z.re

/-- The unit that goes with a part: `1` for the real part, `I` for the imaginary part. -/
def cI (s : Bool) : ℂ := bif s then Complex.I else 1

theorem baseModeFn_entryMode {d : ℕ} (R : ContUnitaryRep G d) (s : Bool) (i j : Fin d)
    (g : G) : baseModeFn G R (entryMode s i j) g = pt s (R.ρ g i j) := by
  cases s <;> rfl

/-- The real part of a product of four complex numbers, as a sum over the sixteen choices of
    a part of each factor. -/
theorem re_mul_four (z₀ z₁ z₂ z₃ : ℂ) :
    (z₀ * z₁ * z₂ * z₃).re =
      ∑ s₀ : Bool, ∑ s₁ : Bool, ∑ s₂ : Bool, ∑ s₃ : Bool,
        (cI s₀ * cI s₁ * cI s₂ * cI s₃).re *
          (pt s₀ z₀ * pt s₁ z₁ * pt s₂ z₂ * pt s₃ z₃) := by
  simp only [Fintype.sum_bool, cI, pt, Bool.cond_true, Bool.cond_false]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im]
  ring

/-! ## Part 3. LZ3: a closed loop of four links and its character function -/

/-- A closed loop of four links in the direction zero of a slice: four distinct sites, each
    the shift of the one before, the first the shift of the last. -/
structure Loop4 (M : Fin 3 → ℕ) where
  /-- the four sites -/
  x : Fin 4 → Site3D M
  /-- the sites are distinct -/
  inj : Function.Injective x
  /-- the second site is the shift of the first -/
  s01 : shiftSite3D (x 0) 0 = x 1
  /-- the third site is the shift of the second -/
  s12 : shiftSite3D (x 1) 0 = x 2
  /-- the fourth site is the shift of the third -/
  s23 : shiftSite3D (x 2) 0 = x 3
  /-- the first site is the shift of the fourth -/
  s30 : shiftSite3D (x 3) 0 = x 0

/-- The `q`-th link of the loop. -/
def Loop4.link {M : Fin 3 → ℕ} (ℓ : Loop4 M) (q : Fin 4) : Link3D M := (ℓ.x q, 0)

theorem Loop4.link_injective {M : Fin 3 → ℕ} (ℓ : Loop4 M) : Function.Injective ℓ.link :=
  fun _ _ h ↦ ℓ.inj (congrArg Prod.fst h)

/-- The real character of the holonomy around the loop. -/
def loopChar {M : Fin 3 → ℕ} {d : ℕ} (R : ContUnitaryRep G d) (ℓ : Loop4 M)
    (V : Link3D M → G) : ℝ :=
  charPlaq G R (V (ℓ.link 0) * V (ℓ.link 1) * V (ℓ.link 2) * V (ℓ.link 3))

/-- **LZ3 (`loopChar_gauge3D`).** The loop function is gauge invariant. -/
theorem loopChar_gauge3D {M : Fin 3 → ℕ} {d : ℕ} (R : ContUnitaryRep G d) (ℓ : Loop4 M)
    (g : Site3D M → G) (V : Link3D M → G) :
    loopChar G R ℓ (gauge3D g V) = loopChar G R ℓ V := by
  have h0 : gauge3D g V (ℓ.link 0) = g (ℓ.x 0) * V (ℓ.link 0) * (g (ℓ.x 1))⁻¹ := by
    rw [← ℓ.s01]
    rfl
  have h1 : gauge3D g V (ℓ.link 1) = g (ℓ.x 1) * V (ℓ.link 1) * (g (ℓ.x 2))⁻¹ := by
    rw [← ℓ.s12]
    rfl
  have h2 : gauge3D g V (ℓ.link 2) = g (ℓ.x 2) * V (ℓ.link 2) * (g (ℓ.x 3))⁻¹ := by
    rw [← ℓ.s23]
    rfl
  have h3 : gauge3D g V (ℓ.link 3) = g (ℓ.x 3) * V (ℓ.link 3) * (g (ℓ.x 0))⁻¹ := by
    rw [← ℓ.s30]
    rfl
  unfold loopChar
  rw [h0, h1, h2, h3]
  refine (congrArg (charPlaq G R) ?_).trans (charPlaq_conj G R (g (ℓ.x 0)) _)
  group

/-- The slice mode with the base modes `c` on the four links of the loop, of degree zero on
    every other link. -/
def loopMode {M : Fin 3 → ℕ} {d K : ℕ} (hK : 1 ≤ K) (ℓ : Loop4 M) (c : Fin 4 → BaseMode d) :
    SliceMode M d K :=
  Function.extend ℓ.link (fun q ↦ oneMode hK (c q)) (fun _ ↦ default)

/-- **LZ3 (`prod_polyModeFn_loopMode`).** The product of the mode functions of a loop mode. -/
theorem prod_polyModeFn_loopMode {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ} (hK : 1 ≤ K)
    (R : ContUnitaryRep G d) (β : ℝ) (ℓ : Loop4 M) (c : Fin 4 → BaseMode d)
    (W : Link3D M → G) :
    ∏ e : Link3D M, polyModeFn G R β (loopMode hK ℓ c e) (W e) =
      Real.sqrt β ^ 4 * ∏ q : Fin 4, baseModeFn G R (c q) (W (ℓ.link q)) := by
  have h := Fintype.prod_of_injective ℓ.link ℓ.link_injective
    (fun q ↦ Real.sqrt β * baseModeFn G R (c q) (W (ℓ.link q)))
    (fun e ↦ polyModeFn G R β (loopMode hK ℓ c e) (W e))
    (fun e he ↦ by
      have hd : loopMode hK ℓ c e = default :=
        Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ he ⟨a, ha⟩
      rw [hd]
      exact polyModeFn_default G R β (W e))
    (fun q ↦ by
      have hd : loopMode hK ℓ c (ℓ.link q) = oneMode hK (c q) :=
        ℓ.link_injective.extend_apply _ _ q
      rw [hd, polyModeFn_oneMode])
  rw [← h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The index of the expansion of the loop function: four matrix indices `(i, l, k, j)` and
    four choices of a part. -/
abbrev LoopIdx (d : ℕ) : Type := Fin d × Fin d × Fin d × Fin d × Bool × Bool × Bool × Bool

/-- The coefficient of a term of the expansion. -/
def loopCoef {d : ℕ} : LoopIdx d → ℝ
  | (_, _, _, _, s₀, s₁, s₂, s₃) => (cI s₀ * cI s₁ * cI s₂ * cI s₃).re

/-- The base modes on the four links of a term of the expansion. -/
def loopModes {d : ℕ} : LoopIdx d → Fin 4 → BaseMode d
  | (i, l, k, j, s₀, s₁, s₂, s₃) =>
    ![entryMode s₀ i j, entryMode s₁ j k, entryMode s₂ k l, entryMode s₃ l i]

/-- **LZ3 (`loopChar_eq_sum`).** The loop function is a finite real combination of products
    of base modes on the four links. -/
theorem loopChar_eq_sum {M : Fin 3 → ℕ} {d : ℕ} (R : ContUnitaryRep G d) (ℓ : Loop4 M)
    (W : Link3D M → G) :
    loopChar G R ℓ W = ∑ t : LoopIdx d, loopCoef t *
      ∏ q : Fin 4, baseModeFn G R (loopModes t q) (W (ℓ.link q)) := by
  unfold loopChar charPlaq ContUnitaryRep.char Matrix.trace
  rw [R.ρ_mul, R.ρ_mul, R.ρ_mul]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [re_mul_four]
  refine Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦
    Finset.sum_congr rfl fun s₂ _ ↦ Finset.sum_congr rfl fun s₃ _ ↦ ?_
  rw [Fin.prod_univ_four]
  change _ = (cI s₀ * cI s₁ * cI s₂ * cI s₃).re *
    (baseModeFn G R (entryMode s₀ i j) (W (ℓ.link 0)) *
      baseModeFn G R (entryMode s₁ j k) (W (ℓ.link 1)) *
      baseModeFn G R (entryMode s₂ k l) (W (ℓ.link 2)) *
      baseModeFn G R (entryMode s₃ l i) (W (ℓ.link 3)))
  rw [baseModeFn_entryMode, baseModeFn_entryMode, baseModeFn_entryMode, baseModeFn_entryMode]

/-! ## Part 4. LZ4: the second level -/

/-- The slice mode of degree zero on every link: the vacuum's. -/
def vacMode (M : Fin 3 → ℕ) (d K : ℕ) : SliceMode M d K := fun _ ↦ default

theorem rawSliceFeat_vacMode {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (W : Link3D M → G) :
    rawSliceFeat G R β (vacMode M d K) W = halfSpat3D G R β K W := by
  change halfSpat3D G R β K W *
    ∏ e : Link3D M, polyModeFn G R β (default : PolyMode d K) (W e) = _
  rw [Finset.prod_eq_one fun e _ ↦ polyModeFn_default G R β (W e), mul_one]

theorem rawSliceFeat_loopMode {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ} (hK : 1 ≤ K)
    (R : ContUnitaryRep G d) (β : ℝ) (ℓ : Loop4 M) (c : Fin 4 → BaseMode d)
    (W : Link3D M → G) :
    rawSliceFeat G R β (loopMode hK ℓ c) W = halfSpat3D G R β K W *
      (Real.sqrt β ^ 4 * ∏ q : Fin 4, baseModeFn G R (c q) (W (ℓ.link q))) := by
  unfold rawSliceFeat
  rw [prod_polyModeFn_loopMode]

/-- A continuous function on the configurations of a slice whose square has integral zero is
    zero. -/
theorem eq_zero_of_integral_mul_self_eq_zero (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    {F : (Link3D M → G) → ℝ} (hF : Continuous F)
    (h : ∫ V, F V * F V ∂(sliceHaar3D G M) = 0) : ∀ V, F V = 0 := by
  have : (sliceHaar3D G M).IsOpenPosMeasure := by
    unfold sliceHaar3D
    infer_instance
  have hI : Integrable (fun V ↦ F V * F V) (sliceHaar3D G M) :=
    (hF.mul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun V ↦ mul_self_nonneg (F V)) hI).mp h
  have heq := (Continuous.ae_eq_iff_eq (sliceHaar3D G M) (hF.mul hF) continuous_zero).mp hae
  intro V
  exact mul_self_eq_zero.mp (congrFun heq V)

/-- **LZ4 (`not_oneLevel_of_loop`). THE SECOND LEVEL.** On a slice that carries a closed loop
    of four links, for a representation whose character is not constant, at every coupling
    `β > 0` and every truncation `K ≥ 1`: it is false that every level of the Gram slice but
    one is zero. -/
theorem not_oneLevel_of_loop (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ} (hK : 1 ≤ K)
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (ℓ : Loop4 M)
    (hχ : ∃ a : G, charPlaq G R a ≠ charPlaq G R 1) :
    ¬ ∃ i₀ : SliceMode M d K, ∀ i, i ≠ i₀ → gramEig G M R β K i = 0 := by
  rintro ⟨i₀, h0⟩
  let _ : DecidableEq (SliceMode M d K) := Classical.decEq _
  obtain ⟨v, lam, hG⟩ :=
    rankOne_of_eigenvalues_eq_zero_off (gramSlice_isHermitian G M R β (K := K)) i₀ h0
  have hpos : ∀ V : Link3D M → G, 0 < halfSpat3D G R β K V := fun V ↦ by
    unfold halfSpat3D spatWeight3D
    exact Real.sqrt_pos.mpr (Finset.prod_pos fun p _ ↦
      lt_of_lt_of_le one_pos (wPoly_bounds G R hβ.le K _).1)
  have havg0 : ∀ V : Link3D M → G,
      avgSliceFeat G R β (vacMode M d K) V = halfSpat3D G R β K V := fun V ↦ by
    unfold avgSliceFeat
    simp_rw [rawSliceFeat_vacMode, halfSpat3D_gauge3D]
    rw [integral_const]
    simp
  have hca : ∀ Γ : SliceMode M d K, Continuous (avgSliceFeat G R β Γ :
      (Link3D M → G) → ℝ) := fun Γ ↦ continuous_avgSliceFeat G R β Γ
  have hint : ∀ {F : (Link3D M → G) → ℝ}, Continuous F → Integrable F (sliceHaar3D G M) :=
    fun hF ↦ hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the vacuum's entry of the Gram slice is not zero
  have hG00 : gramSlice G M R β (vacMode M d K) (vacMode M d K) ≠ 0 := by
    intro hz
    have hall := eq_zero_of_integral_mul_self_eq_zero G M (hca (vacMode M d K)) hz
    have h1 := hall (fun _ ↦ 1)
    rw [havg0] at h1
    exact (hpos _).ne' h1
  have hv0 : v (vacMode M d K) ≠ 0 := fun h ↦ hG00 (by rw [hG, h]; ring)
  -- every averaged feature is a constant multiple of the vacuum's
  have hprop : ∀ (Δ : SliceMode M d K) (V : Link3D M → G), avgSliceFeat G R β Δ V =
      v Δ / v (vacMode M d K) * halfSpat3D G R β K V := by
    intro Δ
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = v Δ / v (vacMode M d K) := ⟨_, rfl⟩
    have huv : u * v (vacMode M d K) = v Δ := by rw [hu, div_mul_cancel₀ _ hv0]
    have hiaa : Integrable (fun V ↦ avgSliceFeat G R β Δ V * avgSliceFeat G R β Δ V)
        (sliceHaar3D G M) := hint ((hca Δ).mul (hca Δ))
    have hiab : Integrable (fun V ↦ avgSliceFeat G R β Δ V *
        avgSliceFeat G R β (vacMode M d K) V) (sliceHaar3D G M) :=
      hint ((hca Δ).mul (hca (vacMode M d K)))
    have hibb : Integrable (fun V ↦ avgSliceFeat G R β (vacMode M d K) V *
        avgSliceFeat G R β (vacMode M d K) V) (sliceHaar3D G M) :=
      hint ((hca (vacMode M d K)).mul (hca (vacMode M d K)))
    have hi1 : Integrable (fun V ↦ avgSliceFeat G R β Δ V * avgSliceFeat G R β Δ V -
        2 * u * (avgSliceFeat G R β Δ V * avgSliceFeat G R β (vacMode M d K) V))
        (sliceHaar3D G M) := hiaa.sub (hiab.const_mul _)
    have hi2 : Integrable (fun V ↦ 2 * u * (avgSliceFeat G R β Δ V *
        avgSliceFeat G R β (vacMode M d K) V)) (sliceHaar3D G M) := hiab.const_mul _
    have hi3 : Integrable (fun V ↦ u ^ 2 * (avgSliceFeat G R β (vacMode M d K) V *
        avgSliceFeat G R β (vacMode M d K) V)) (sliceHaar3D G M) := hibb.const_mul _
    have hsq : ∫ V, (avgSliceFeat G R β Δ V - u * avgSliceFeat G R β (vacMode M d K) V) *
        (avgSliceFeat G R β Δ V - u * avgSliceFeat G R β (vacMode M d K) V)
        ∂(sliceHaar3D G M) = 0 := by
      have e : ∀ V : Link3D M → G,
          (avgSliceFeat G R β Δ V - u * avgSliceFeat G R β (vacMode M d K) V) *
            (avgSliceFeat G R β Δ V - u * avgSliceFeat G R β (vacMode M d K) V) =
          avgSliceFeat G R β Δ V * avgSliceFeat G R β Δ V -
            2 * u * (avgSliceFeat G R β Δ V * avgSliceFeat G R β (vacMode M d K) V) +
            u ^ 2 * (avgSliceFeat G R β (vacMode M d K) V *
              avgSliceFeat G R β (vacMode M d K) V) := fun V ↦ by ring
      simp_rw [e]
      rw [integral_add hi1 hi3, integral_sub hiaa hi2, integral_const_mul,
        integral_const_mul]
      have e1 : ∫ V, avgSliceFeat G R β Δ V * avgSliceFeat G R β Δ V ∂(sliceHaar3D G M) =
          gramSlice G M R β Δ Δ := rfl
      have e2 : ∫ V, avgSliceFeat G R β Δ V * avgSliceFeat G R β (vacMode M d K) V
          ∂(sliceHaar3D G M) = gramSlice G M R β Δ (vacMode M d K) := rfl
      have e3 : ∫ V, avgSliceFeat G R β (vacMode M d K) V *
          avgSliceFeat G R β (vacMode M d K) V ∂(sliceHaar3D G M) =
          gramSlice G M R β (vacMode M d K) (vacMode M d K) := rfl
      rw [e1, e2, e3, hG, hG, hG]
      have e4 : lam * v Δ * v Δ - 2 * u * (lam * v Δ * v (vacMode M d K)) +
          u ^ 2 * (lam * v (vacMode M d K) * v (vacMode M d K)) =
          lam * (v Δ - u * v (vacMode M d K)) ^ 2 := by ring
      rw [e4, huv, sub_self]
      ring
    have hall := eq_zero_of_integral_mul_self_eq_zero G M
      (F := fun V ↦ avgSliceFeat G R β Δ V - u * avgSliceFeat G R β (vacMode M d K) V)
      ((hca Δ).sub (continuous_const.mul (hca (vacMode M d K)))) hsq
    intro V
    have hV := hall V
    rw [havg0] at hV
    rw [← hu]
    linarith
  -- the gauge average of every raw feature exists
  have hintraw : ∀ (Γ : SliceMode M d K) (V : Link3D M → G),
      Integrable (fun g : Site3D M → G ↦ rawSliceFeat G R β Γ (gauge3D g V))
        (siteHaar3D G M) := fun Γ V ↦
    ((continuous_rawSliceFeat G R β Γ).comp ((continuous_gauge3D_pair G).comp
      (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs4 : Real.sqrt β ^ 4 ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.mpr hβ).ne'
  -- the loop function is constant
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ∑ t : LoopIdx d, loopCoef t / Real.sqrt β ^ 4 *
      (v (loopMode hK ℓ (loopModes t)) / v (vacMode M d K)) := ⟨_, rfl⟩
  have hconst : ∀ V : Link3D M → G, loopChar G R ℓ V = κ := by
    intro V
    have hpt : ∀ W : Link3D M → G, halfSpat3D G R β K W * loopChar G R ℓ W =
        ∑ t : LoopIdx d, loopCoef t / Real.sqrt β ^ 4 *
          rawSliceFeat G R β (loopMode hK ℓ (loopModes t)) W := fun W ↦ by
      rw [loopChar_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [rawSliceFeat_loopMode, div_mul_eq_mul_div, eq_div_iff hs4]
      ring
    have hI : ∫ g : Site3D M → G, halfSpat3D G R β K (gauge3D g V) *
        loopChar G R ℓ (gauge3D g V) ∂(siteHaar3D G M) =
        halfSpat3D G R β K V * loopChar G R ℓ V := by
      simp_rw [halfSpat3D_gauge3D, loopChar_gauge3D]
      rw [integral_const]
      simp
    have hI2 : ∫ g : Site3D M → G, halfSpat3D G R β K (gauge3D g V) *
        loopChar G R ℓ (gauge3D g V) ∂(siteHaar3D G M) =
        ∑ t : LoopIdx d, loopCoef t / Real.sqrt β ^ 4 *
          avgSliceFeat G R β (loopMode hK ℓ (loopModes t)) V := by
      simp_rw [hpt]
      rw [integral_finsetSum _ fun t _ ↦ (hintraw _ V).const_mul _]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [integral_const_mul]
      rfl
    rw [hI] at hI2
    have hsum : ∑ t : LoopIdx d, loopCoef t / Real.sqrt β ^ 4 *
        avgSliceFeat G R β (loopMode hK ℓ (loopModes t)) V =
        κ * halfSpat3D G R β K V := by
      rw [hκ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hprop]
      ring
    rw [hsum] at hI2
    exact mul_left_cancel₀ (hpos V).ne' (by rw [hI2]; ring)
  -- and it is not constant
  obtain ⟨a, ha⟩ := hχ
  have h1 : loopChar G R ℓ (fun _ ↦ 1) = charPlaq G R 1 := by
    unfold loopChar
    simp
  have h2 : loopChar G R ℓ (Function.update (fun _ ↦ (1 : G)) (ℓ.link 0) a) =
      charPlaq G R a := by
    unfold loopChar
    rw [Function.update_self,
      Function.update_of_ne (ℓ.link_injective.ne (by decide : (1 : Fin 4) ≠ 0)),
      Function.update_of_ne (ℓ.link_injective.ne (by decide : (2 : Fin 4) ≠ 0)),
      Function.update_of_ne (ℓ.link_injective.ne (by decide : (3 : Fin 4) ≠ 0))]
    simp
  exact ha (by rw [← h2, ← h1, hconst, hconst])

/-! ## Part 5. LZ5, LZ6: the slice of side four, a carrier, and the hypothesis of LH2 -/

/-- The four sites `(q, 0, 0)` of the slice of side four. -/
def side4Site (q : Fin 4) : Site3D (slice4 1) :=
  fun a ↦ if a = 0 then ((q : ℕ) : ZMod (slice4 1 a)) else 0

theorem side4Site_injective : Function.Injective side4Site := by
  intro q q' h
  have hs : ((q : ℕ) : ZMod (slice4 1 0)) = ((q' : ℕ) : ZMod (slice4 1 0)) := by
    have := congrFun h 0
    simpa only [side4Site, ↓reduceIte] using this
  have h0 : ((q : ℕ) : ZMod 4) = ((q' : ℕ) : ZMod 4) := hs
  have h4 := congrArg ZMod.val h0
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt q.2, Nat.mod_eq_of_lt q'.2] at h4
  exact Fin.ext h4

theorem side4Site_shift (q : Fin 4) : shiftSite3D (side4Site q) 0 = side4Site (q + 1) := by
  funext a
  unfold shiftSite3D
  by_cases ha : a = 0
  · subst ha
    rw [Function.update_self]
    simp only [side4Site, ↓reduceIte]
    change ((q : ℕ) : ZMod 4) + 1 = (((q + 1 : Fin 4) : ℕ) : ZMod 4)
    rw [Fin.val_add, ZMod.natCast_mod]
    simp
  · rw [Function.update_of_ne ha]
    simp only [side4Site, ha, ↓reduceIte]

/-- The loop of four links around the direction zero of the slice of side four. -/
def side4Loop : Loop4 (slice4 1) where
  x := side4Site
  inj := side4Site_injective
  s01 := side4Site_shift 0
  s12 := side4Site_shift 1
  s23 := side4Site_shift 2
  s30 := side4Site_shift 3

/-- The real character of a carrier is not constant. -/
theorem carrier_char_nonconstant {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    ∃ a : G, charPlaq G C.rep a ≠ charPlaq G C.rep 1 := by
  by_contra hne
  have hcon : ∀ a : G, charPlaq G C.rep a = charPlaq G C.rep 1 := fun a ↦
    by_contra fun h ↦ hne ⟨a, h⟩
  have h0 := Psychrotes.integral_charPlaq_eq_zero C.two_le_dim C.rep C.subspace_irred
  have h1 : charPlaq G C.rep 1 = (d : ℝ) := by
    unfold charPlaq ContUnitaryRep.char
    rw [C.rep.ρ_one]
    simp [Matrix.trace_one]
  have h2 : ∫ g : G, charPlaq G C.rep g ∂(probHaar G) = (d : ℝ) := by
    simp_rw [hcon, h1]
    rw [integral_const]
    simp
  rw [h2] at h0
  have hd : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast C.two_le_dim
  linarith

/-- **LZ5 (`not_levelsHalve_from_zero`).** For a carrier, a coupling `β > 0` and a truncation
    `K ≥ 1`: the halving of the levels from the coupling zero to `β` on the slice of side
    four is false. -/
theorem not_levelsHalve_from_zero {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    (hβ : 0 < β) {K : ℕ} (hK : 1 ≤ K) : ¬ LevelsHalve G (slice4 1) C.rep 0 β K := fun h ↦
  not_oneLevel_of_loop G (slice4 1) hK C.rep hβ side4Loop (carrier_char_nonconstant G C)
    (oneLevel_of_levelsHalve_from_zero G (slice4 1) C.rep hβ.le h)

/-- **LZ6 (`levelsHalve_walk_hypothesis_false`).** The hypotheses of LH2 of
    `LevelsHalvingUnboundedCold4D` (a schedule that starts at `0` and diverges, and the
    halving of the levels at every side under `aW 4` of every step at every large
    truncation) are contradictory, for every carrier. -/
theorem levelsHalve_walk_hypothesis_false {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (βs : ℕ → ℝ) (h0 : βs 0 = 0) (hβs : ∀ j, 0 ≤ βs j) (htop : Tendsto βs atTop atTop)
    (hlev : ∀ (j N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep (βs j) (βs (j + 1)) K) : False := by
  classical
  have hex : ∃ n, 0 < βs n := by
    obtain ⟨n, hn⟩ := (htop.eventually (eventually_ge_atTop (1 : ℝ))).exists
    exact ⟨n, lt_of_lt_of_le one_pos hn⟩
  have hpos : 0 < βs (Nat.find hex) := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, h0] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hjz : βs j = 0 := by
    have hmin := Nat.find_min hex (by omega : j < Nat.find hex)
    exact le_antisymm (not_lt.mp hmin) (hβs j)
  have hcold : swapDefect4D G C.wilsonPlaq (βs j) 1 ≤ W9Walk.aW 4 := by
    rw [hjz, swapDefect4D_beta_zero]
    exact W9Walk.aW_nonneg 4
  obtain ⟨K, hK, hK1⟩ := ((hlev j 1 hcold).and (eventually_ge_atTop 1)).exists
  rw [hjz] at hK
  have hp : 0 < βs (j + 1) := by
    rw [hj] at hpos
    exact hpos
  exact not_levelsHalve_from_zero G C hp hK1 hK

end

end Aperanton.LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D
