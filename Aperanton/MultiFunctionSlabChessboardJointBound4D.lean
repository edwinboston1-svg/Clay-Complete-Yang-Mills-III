/-
  Aperanton.MultiFunctionSlabChessboardJointBound4D
  The reflection estimate along one axis for an ARRANGEMENT of several slab functions, on a torus
  of every even side, and with it the joint bound for a set of slabs. (UNB) is not proved; (A) is
  not proved; `hmgf` and `hoffB` are not proved.
-/
import Aperanton.EvenSideChessboard4D

/-!
# The slab chessboard for several functions at once, and the joint bound for a set of slabs

WHY. The library's reflection estimate (`ymExpect4D_even_slab_axis0`, row `ES3`) bounds ONE slab
function at ONE slab by the total of its copies on all slabs. The sum over sets of rough cells on
the line that gives `hoffB` needs the JOINT bound for a set of cells, which is a different
inequality: different functions sit at different slabs. Root 852's bound of one rough cell is a
marginal bound; this module is the first joint one.

WHAT THE MODULE HOLDS.

* `MSC1` (`arrangement_le_one_of_reflection_positive`,
  `arrangement_le_prod_of_reflection_positive`). COMBINATORICS ONLY. On a ring of `2 n` slabs let
  `Z` assign a number that is not negative to every arrangement of kinds (a map from the slabs to
  a finite set of kinds), with the mirror inequality at every cut:
  `Z τ ^ 2 ≤ Z (keepRefl n c τ) * Z (otherRefl n c τ)`. If the constant arrangement of each kind
  `a` has `Z ≤ w a ^ (2 n)` with `w a > 0`, then `Z τ ≤ ∏ t, w (τ t)` for every arrangement. The
  proof is the maximizer argument: both mirror images of a maximal arrangement are maximal,
  mirroring at the end of a run of one kind doubles the run (`keepRefl_run_double`), and a run
  of `n` slabs mirrors to the constant arrangement (`keepRefl_const_of_run`).
* `MSC2` (`slabArrangement_rp`). ON THE LATTICE. For a family of slab functions with the
  hypotheses of row `ES3` (continuous, covariant under the shifts and the site reflection of
  the axis `0`, the first `n` slabs not reading the negative half), the Wilson expectation of the
  product of the functions of an arrangement has the mirror inequality at every cut (row `ES1`
  at the cut `0`, the shifts for the others).
* `MSC3` (`ymExpect4D_multi_slab_chess_axis0`). THE SLAB CHESSBOARD FOR SEVERAL FUNCTIONS. With
  functions that are not negative: if for each kind `a` the expectation of the product of its
  copies on all slabs is at most `w a ^ (N 0)`, then for EVERY arrangement `τ`
  `ymExpect4D (∏ t, g (τ t) · t) ≤ ∏ t, w (τ t)`.
* `MSC4` (`ymExpect4D_slab_set_joint_le`). THE JOINT BOUND FOR A SET OF SLABS. For one slab
  function with `ymExpect4D (∏ over all slabs) ≤ w ^ (N 0)` and EVERY set `B` of slabs,
  `ymExpect4D (∏ t ∈ B, g · t) ≤ w ^ B.card`.

WHAT IT IS NOT. One axis: the cells of `MSC4` are whole slabs of the axis `0`; the bound for a
set of unit cells needs the same estimate along the four axes in turn, with the kinds of one
axis being the arrangements of the other three. No bound of the all-slabs total of a rough
function is in this module. It binds `ymExpect4D`; it holds for every compact group and every
coupling.
-/

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.SiteReflectionSchwarz4D Aperanton.EvenSideChessboard4D

namespace Aperanton.MultiFunctionSlabChessboardJointBound4D

noncomputable section

/-! ## Section 1 (`MSC1`). Arrangements on a ring of `2 n` slabs and their mirror images -/

/-- The arrangement `τ` mirrored at the cut `c`: it is `τ` on the `n` slabs from `c`, and their
    mirror image on the other `n` slabs. -/
def keepRefl {m : ℕ} {A : Type*} (n : ℕ) (c : ZMod m) (τ : ZMod m → A) : ZMod m → A :=
  fun t ↦ if (t - c).val < n then τ t else τ (2 * c - 1 - t)

/-- The arrangement `τ` mirrored at the cut `c` the other way: it is `τ` on the `n` slabs before
    `c`, and their mirror image on the `n` slabs from `c`. -/
def otherRefl {m : ℕ} {A : Type*} (n : ℕ) (c : ZMod m) (τ : ZMod m → A) : ZMod m → A :=
  fun t ↦ if (t - c).val < n then τ (2 * c - 1 - t) else τ t

/-- The residue of the mirror image `-t - 1` of a slab. -/
theorem neg_sub_one_val {m : ℕ} [NeZero m] (t : ZMod m) : (-t - 1).val = m - 1 - t.val := by
  have hlt : t.val < m := ZMod.val_lt t
  have h1 : 1 ≤ m := NeZero.one_le
  have hc : ((m - 1 - t.val : ℕ) : ZMod m) = -t - 1 := by
    rw [Nat.cast_sub (show t.val ≤ m - 1 by omega), Nat.cast_sub h1, ZMod.natCast_self,
      Nat.cast_one, ZMod.natCast_zmod_val]
    ring
  rw [← hc, ZMod.val_natCast_of_lt (show m - 1 - t.val < m by omega)]

/-- On a ring of `2 n` slabs, `2 n` is zero. -/
theorem two_mul_half_eq_zero {m n : ℕ} (hm : m = 2 * n) : 2 * (n : ZMod m) = 0 := by
  have h : ((2 * n : ℕ) : ZMod m) = 0 := by
    rw [← hm]
    exact ZMod.natCast_self m
  rwa [Nat.cast_mul, Nat.cast_ofNat] at h

theorem otherRefl_zero_of_lt {m : ℕ} {A : Type*} (n : ℕ) (τ : ZMod m → A) {t : ZMod m}
    (ht : t.val < n) : otherRefl n 0 τ t = τ (-t - 1) := by
  change (if (t - 0).val < n then τ (2 * 0 - 1 - t) else τ t) = τ (-t - 1)
  rw [sub_zero, ite_eq_left ht]
  exact congrArg τ (by ring)

theorem otherRefl_zero_mirror_of_lt {m n : ℕ} [NeZero m] (hm : m = 2 * n) {A : Type*}
    (τ : ZMod m → A) {t : ZMod m} (ht : t.val < n) :
    otherRefl n 0 τ (-t - 1) = τ (-t - 1) := by
  have hneg : ¬ (-t - 1 - 0 : ZMod m).val < n := by
    rw [sub_zero, neg_sub_one_val]
    have := ZMod.val_lt t
    omega
  change (if (-t - 1 - 0 : ZMod m).val < n then τ (2 * 0 - 1 - (-t - 1)) else τ (-t - 1)) =
    τ (-t - 1)
  rw [ite_eq_right hneg]

theorem keepRefl_zero_of_lt {m : ℕ} {A : Type*} (n : ℕ) (τ : ZMod m → A) {t : ZMod m}
    (ht : t.val < n) : keepRefl n 0 τ t = τ t := by
  change (if (t - 0).val < n then τ t else τ (2 * 0 - 1 - t)) = τ t
  rw [sub_zero, ite_eq_left ht]

theorem keepRefl_zero_mirror_of_lt {m n : ℕ} [NeZero m] (hm : m = 2 * n) {A : Type*}
    (τ : ZMod m → A) {t : ZMod m} (ht : t.val < n) : keepRefl n 0 τ (-t - 1) = τ t := by
  have hneg : ¬ (-t - 1 - 0 : ZMod m).val < n := by
    rw [sub_zero, neg_sub_one_val]
    have := ZMod.val_lt t
    omega
  change (if (-t - 1 - 0 : ZMod m).val < n then τ (-t - 1) else τ (2 * 0 - 1 - (-t - 1))) = τ t
  rw [ite_eq_right hneg]
  exact congrArg τ (by ring)

/-- A run of `n` slabs of one kind, from the cut, mirrors to the constant arrangement. -/
theorem keepRefl_const_of_run {m n : ℕ} [NeZero m] (hm : m = 2 * n) {A : Type*}
    (τ : ZMod m → A) (s : ZMod m) (a : A)
    (hrun : ∀ k : ℕ, k < n → τ (s + (k : ZMod m)) = a) :
    keepRefl n s τ = fun _ ↦ a := by
  funext t
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < m ∧ t = s + (k : ZMod m) :=
    ⟨(t - s).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩
  change (if (s + (k : ZMod m) - s).val < n then τ (s + (k : ZMod m))
    else τ (2 * s - 1 - (s + (k : ZMod m)))) = a
  rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hk]
  by_cases h : k < n
  · rw [ite_eq_left h]
    exact hrun k h
  · rw [ite_eq_right h]
    have hcast : ((m - 1 - k : ℕ) : ZMod m) = -1 - (k : ZMod m) := by
      rw [Nat.cast_sub (show k ≤ m - 1 by omega), Nat.cast_sub (show 1 ≤ m by omega),
        ZMod.natCast_self, Nat.cast_one, zero_sub]
    have hpos : 2 * s - 1 - (s + (k : ZMod m)) = s + ((m - 1 - k : ℕ) : ZMod m) := by
      rw [hcast]
      ring
    rw [hpos]
    exact hrun _ (by omega)

/-- A run of `ℓ < n` slabs of one kind, mirrored at its far end, is a run of `2 ℓ` slabs. -/
theorem keepRefl_run_double {m n : ℕ} [NeZero m] (hm : m = 2 * n) {A : Type*}
    (τ : ZMod m → A) (s : ZMod m) (a : A) {ℓ : ℕ} (hℓ : ℓ < n)
    (hrun : ∀ k : ℕ, k < ℓ → τ (s + (k : ZMod m)) = a) (k : ℕ) (hk : k < 2 * ℓ) :
    keepRefl n (s + (ℓ : ZMod m) + (n : ZMod m)) τ (s + (k : ZMod m)) = a := by
  have h2 : 2 * (n : ZMod m) = 0 := two_mul_half_eq_zero hm
  change (if (s + (k : ZMod m) - (s + (ℓ : ZMod m) + (n : ZMod m))).val < n
    then τ (s + (k : ZMod m))
    else τ (2 * (s + (ℓ : ZMod m) + (n : ZMod m)) - 1 - (s + (k : ZMod m)))) = a
  by_cases hkl : k < ℓ
  · have hpos : s + (k : ZMod m) - (s + (ℓ : ZMod m) + (n : ZMod m)) =
        ((k + n - ℓ : ℕ) : ZMod m) := by
      rw [Nat.cast_sub (show ℓ ≤ k + n by omega), Nat.cast_add]
      linear_combination (-1 : ZMod m) * h2
    rw [hpos, ZMod.val_natCast_of_lt (show k + n - ℓ < m by omega),
      ite_eq_left (show k + n - ℓ < n by omega)]
    exact hrun k hkl
  · have hpos : s + (k : ZMod m) - (s + (ℓ : ZMod m) + (n : ZMod m)) =
        ((k - ℓ + n : ℕ) : ZMod m) := by
      rw [Nat.cast_add, Nat.cast_sub (show ℓ ≤ k by omega)]
      linear_combination (-1 : ZMod m) * h2
    rw [hpos, ZMod.val_natCast_of_lt (show k - ℓ + n < m by omega),
      ite_eq_right (show ¬ k - ℓ + n < n by omega)]
    have hmir : 2 * (s + (ℓ : ZMod m) + (n : ZMod m)) - 1 - (s + (k : ZMod m)) =
        s + ((2 * ℓ - 1 - k : ℕ) : ZMod m) := by
      rw [Nat.cast_sub (show k ≤ 2 * ℓ - 1 by omega), Nat.cast_sub (show 1 ≤ 2 * ℓ by omega),
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linear_combination h2
    rw [hmir]
    exact hrun _ (by omega)

/-- **`MSC1`, the normalised form (`arrangement_le_one_of_reflection_positive`).** A function of
    arrangements that is not negative, has the mirror inequality at every cut, and is at most `1`
    at every constant arrangement, is at most `1` at every arrangement. -/
theorem arrangement_le_one_of_reflection_positive {m n : ℕ} [NeZero m] (hm : m = 2 * n)
    {A : Type*} [Finite A] (Z : (ZMod m → A) → ℝ) (hZ0 : ∀ τ, 0 ≤ Z τ)
    (hRP : ∀ (c : ZMod m) (τ : ZMod m → A),
      Z τ ^ 2 ≤ Z (keepRefl n c τ) * Z (otherRefl n c τ))
    (hconst : ∀ a : A, Z (fun _ ↦ a) ≤ 1) (τ : ZMod m → A) : Z τ ≤ 1 := by
  have : Nonempty (ZMod m → A) := ⟨τ⟩
  obtain ⟨τ₀, hmax⟩ := Finite.exists_max Z
  suffices hM : Z τ₀ ≤ 1 from (hmax τ).trans hM
  rcases le_or_gt (Z τ₀) 0 with hle | hMpos
  · linarith
  have hclos : ∀ σ : ZMod m → A, Z σ = Z τ₀ → ∀ c : ZMod m, Z (keepRefl n c σ) = Z τ₀ := by
    intro σ hσ c
    have hk := hmax (keepRefl n c σ)
    have ho := hmax (otherRefl n c σ)
    have h := hRP c σ
    rw [hσ, pow_two] at h
    have h' : Z τ₀ * Z τ₀ ≤ Z (keepRefl n c σ) * Z τ₀ :=
      h.trans (mul_le_mul_of_nonneg_left ho (hZ0 _))
    exact le_antisymm hk (le_of_mul_le_mul_right h' hMpos)
  have hbase : ∀ ℓ : ℕ, n ≤ ℓ → ∀ σ : ZMod m → A, Z σ = Z τ₀ → ∀ (s : ZMod m) (a : A),
      (∀ k : ℕ, k < ℓ → σ (s + (k : ZMod m)) = a) → Z τ₀ ≤ 1 := by
    intro ℓ hnℓ σ hσ s a hrun
    have hc := hclos σ hσ s
    rw [keepRefl_const_of_run hm σ s a fun k hk ↦ hrun k (lt_of_lt_of_le hk hnℓ)] at hc
    rw [← hc]
    exact hconst a
  have key : ∀ d ℓ : ℕ, 0 < ℓ → n - ℓ ≤ d → ∀ σ : ZMod m → A, Z σ = Z τ₀ →
      ∀ (s : ZMod m) (a : A), (∀ k : ℕ, k < ℓ → σ (s + (k : ZMod m)) = a) → Z τ₀ ≤ 1 := by
    intro d
    induction d with
    | zero =>
      intro ℓ _ hd σ hσ s a hrun
      exact hbase ℓ (by omega) σ hσ s a hrun
    | succ d ih =>
      intro ℓ hℓ hd σ hσ s a hrun
      by_cases hnℓ : n ≤ ℓ
      · exact hbase ℓ hnℓ σ hσ s a hrun
      · have hlt : ℓ < n := not_le.mp hnℓ
        exact ih (2 * ℓ) (by omega) (by omega)
          (keepRefl n (s + (ℓ : ZMod m) + (n : ZMod m)) σ) (hclos σ hσ _) s a
          (keepRefl_run_double hm σ s a hlt hrun)
  refine key n 1 one_pos (by omega) τ₀ rfl 0 (τ₀ 0) fun k hk ↦ ?_
  have hk0 : k = 0 := by omega
  subst hk0
  rw [Nat.cast_zero, add_zero]

/-- **`MSC1`, the form with weights (`arrangement_le_prod_of_reflection_positive`).** With the
    constant arrangement of each kind `a` at most `w a ^ m`, `w a > 0`: every arrangement is at
    most the product of the weights of its kinds. -/
theorem arrangement_le_prod_of_reflection_positive {m n : ℕ} [NeZero m] (hm : m = 2 * n)
    {A : Type*} [Finite A] (Z : (ZMod m → A) → ℝ) (hZ0 : ∀ τ, 0 ≤ Z τ)
    (hRP : ∀ (c : ZMod m) (τ : ZMod m → A),
      Z τ ^ 2 ≤ Z (keepRefl n c τ) * Z (otherRefl n c τ))
    (w : A → ℝ) (hw : ∀ a, 0 < w a) (hconst : ∀ a : A, Z (fun _ ↦ a) ≤ w a ^ m)
    (τ : ZMod m → A) : Z τ ≤ ∏ t : ZMod m, w (τ t) := by
  have hP : ∀ σ : ZMod m → A, 0 < ∏ t : ZMod m, w (σ t) := fun σ ↦
    Finset.prod_pos fun t _ ↦ hw _
  have hsplit : ∀ (c : ZMod m) (σ : ZMod m → A),
      (∏ t : ZMod m, w (keepRefl n c σ t)) * (∏ t : ZMod m, w (otherRefl n c σ t)) =
        (∏ t : ZMod m, w (σ t)) ^ 2 := by
    intro c σ
    have hmir : ∏ t : ZMod m, w (σ (2 * c - 1 - t)) = ∏ t : ZMod m, w (σ t) :=
      Equiv.prod_comp (Equiv.subLeft (2 * c - 1)) fun t ↦ w (σ t)
    calc (∏ t : ZMod m, w (keepRefl n c σ t)) * (∏ t : ZMod m, w (otherRefl n c σ t))
        = ∏ t : ZMod m, (w (σ t) * w (σ (2 * c - 1 - t))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          change w (if (t - c).val < n then σ t else σ (2 * c - 1 - t)) *
            w (if (t - c).val < n then σ (2 * c - 1 - t) else σ t) =
              w (σ t) * w (σ (2 * c - 1 - t))
          by_cases h : (t - c).val < n
          · rw [ite_eq_left h, ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right h, mul_comm]
      _ = (∏ t : ZMod m, w (σ t)) * ∏ t : ZMod m, w (σ (2 * c - 1 - t)) :=
          Finset.prod_mul_distrib
      _ = (∏ t : ZMod m, w (σ t)) ^ 2 := by rw [hmir, pow_two]
  have hnorm := arrangement_le_one_of_reflection_positive hm
    (fun σ ↦ Z σ / ∏ t : ZMod m, w (σ t)) (fun σ ↦ div_nonneg (hZ0 σ) (hP σ).le)
    (fun c σ ↦ by
      show (Z σ / ∏ t : ZMod m, w (σ t)) ^ 2 ≤
        (Z (keepRefl n c σ) / ∏ t : ZMod m, w (keepRefl n c σ t)) *
          (Z (otherRefl n c σ) / ∏ t : ZMod m, w (otherRefl n c σ t))
      rw [div_pow, div_mul_div_comm, hsplit c σ]
      exact div_le_div_of_nonneg_right (hRP c σ) (sq_nonneg _))
    (fun a ↦ by
      change Z (fun _ ↦ a) / ∏ _t : ZMod m, w a ≤ 1
      rw [Finset.prod_const, Finset.card_univ, ZMod.card]
      exact (div_le_one (pow_pos (hw a) m)).mpr (hconst a)) τ
  exact (div_le_one (hP τ)).mp hnorm

/-- The product over the ring of `2 n` slabs, split into the first `n` slabs and their mirror
    images. -/
theorem prod_split_halves {m n : ℕ} [NeZero m] (hm : m = 2 * n) (φ : ZMod m → ℝ) :
    ∏ t : ZMod m, φ t =
      (∏ t ∈ Finset.univ.filter (fun t : ZMod m ↦ t.val < n), φ t) *
        ∏ t ∈ Finset.univ.filter (fun t : ZMod m ↦ t.val < n), φ (-t - 1) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : ZMod m ↦ t.val < n) φ]
  congr 1
  symm
  refine Finset.prod_nbij' (fun t ↦ -t - 1) (fun t ↦ -t - 1) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have h := (Finset.mem_filter.mp ht).2
    have hlt := ZMod.val_lt t
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [neg_sub_one_val]
    omega
  · intro t ht
    have h := (Finset.mem_filter.mp ht).2
    have hlt := ZMod.val_lt t
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [neg_sub_one_val]
    omega
  · intro t _
    show -(-t - 1) - 1 = t
    ring
  · intro t _
    show -(-t - 1) - 1 = t
    ring
  · intro t _
    rfl

/-! ## Section 2 (`MSC2`). The mirror inequality of an arrangement of slab functions -/

section HalfProducts

variable {G : Type*} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The product of the slab functions of an arrangement over the first `n` slabs. -/
def posHalfProd (n : ℕ) {A : Type*} (g : A → (Link4D N → G) → ZMod (N 0) → ℝ)
    (σ : ZMod (N 0) → A) (U : Link4D N → G) : ℝ :=
  ∏ t ∈ Finset.univ.filter (fun t : ZMod (N 0) ↦ t.val < n), g (σ t) U t

theorem posHalfProd_supp (n : ℕ) {A : Type*} (g : A → (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_supp : ∀ a (t : ℕ), t < n → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      g a U (t : ZMod (N 0)) = g a V (t : ZMod (N 0)))
    (σ : ZMod (N 0) → A) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    posHalfProd n g σ U = posHalfProd n g σ V :=
  Finset.prod_congr rfl fun t ht ↦ by
    have h := hg_supp (σ t) t.val (Finset.mem_filter.mp ht).2 U V hUV
    rwa [ZMod.natCast_zmod_val] at h

theorem continuous_posHalfProd [TopologicalSpace G] (n : ℕ) {A : Type*}
    (g : A → (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_cont : ∀ a t, Continuous (fun U ↦ g a U t)) (σ : ZMod (N 0) → A) :
    Continuous (posHalfProd n g σ) := by
  change Continuous fun U : Link4D N → G ↦
    ∏ t ∈ Finset.univ.filter (fun t : ZMod (N 0) ↦ t.val < n), g (σ t) U t
  exact continuous_finsetProd _ fun t _ ↦ hg_cont (σ t) t

variable [Group G]

theorem posHalfProd_refl (n : ℕ) {A : Type*} (g : A → (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_refl : ∀ a U t, g a (reflLinkConfig0 U) t = g a U (-t - 1))
    (σ : ZMod (N 0) → A) (U : Link4D N → G) :
    posHalfProd n g σ (reflLinkConfig0 U) =
      ∏ t ∈ Finset.univ.filter (fun t : ZMod (N 0) ↦ t.val < n), g (σ t) U (-t - 1) :=
  Finset.prod_congr rfl fun t _ ↦ hg_refl (σ t) U t

theorem full_eq_refl_mul {n : ℕ} (hN0 : N 0 = 2 * n) {A : Type*}
    (g : A → (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_refl : ∀ a U t, g a (reflLinkConfig0 U) t = g a U (-t - 1))
    (τ : ZMod (N 0) → A) (U : Link4D N → G) :
    ∏ t : ZMod (N 0), g (τ t) U t =
      posHalfProd n g (fun t ↦ τ (-t - 1)) (reflLinkConfig0 U) * posHalfProd n g τ U := by
  rw [posHalfProd_refl n g hg_refl (fun t ↦ τ (-t - 1)) U, mul_comm]
  exact prod_split_halves hN0 (fun t ↦ g (τ t) U t)

theorem full_otherRefl_eq {n : ℕ} (hN0 : N 0 = 2 * n) {A : Type*}
    (g : A → (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_refl : ∀ a U t, g a (reflLinkConfig0 U) t = g a U (-t - 1))
    (τ : ZMod (N 0) → A) (U : Link4D N → G) :
    ∏ t : ZMod (N 0), g (otherRefl n 0 τ t) U t =
      posHalfProd n g (fun t ↦ τ (-t - 1)) (reflLinkConfig0 U) *
        posHalfProd n g (fun t ↦ τ (-t - 1)) U := by
  rw [posHalfProd_refl n g hg_refl (fun t ↦ τ (-t - 1)) U, mul_comm,
    prod_split_halves hN0 (fun t ↦ g (otherRefl n 0 τ t) U t)]
  congr 1
  · exact Finset.prod_congr rfl fun t ht ↦ by
      rw [otherRefl_zero_of_lt n τ (Finset.mem_filter.mp ht).2]
  · exact Finset.prod_congr rfl fun t ht ↦ by
      rw [otherRefl_zero_mirror_of_lt hN0 τ (Finset.mem_filter.mp ht).2]

theorem full_keepRefl_eq {n : ℕ} (hN0 : N 0 = 2 * n) {A : Type*}
    (g : A → (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_refl : ∀ a U t, g a (reflLinkConfig0 U) t = g a U (-t - 1))
    (τ : ZMod (N 0) → A) (U : Link4D N → G) :
    ∏ t : ZMod (N 0), g (keepRefl n 0 τ t) U t =
      posHalfProd n g τ (reflLinkConfig0 U) * posHalfProd n g τ U := by
  rw [posHalfProd_refl n g hg_refl τ U, mul_comm,
    prod_split_halves hN0 (fun t ↦ g (keepRefl n 0 τ t) U t)]
  congr 1
  · exact Finset.prod_congr rfl fun t ht ↦ by
      rw [keepRefl_zero_of_lt n τ (Finset.mem_filter.mp ht).2]
  · exact Finset.prod_congr rfl fun t ht ↦ by
      rw [keepRefl_zero_mirror_of_lt hN0 τ (Finset.mem_filter.mp ht).2]

end HalfProducts

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The Wilson expectation of the product of the slab functions of an arrangement of kinds along
    the axis `0`. -/
def slabArrangement (s : G → ℝ) (β : ℝ) {A : Type*}
    (g : A → (Link4D N → G) → ZMod (N 0) → ℝ) (τ : ZMod (N 0) → A) : ℝ :=
  ymExpect4D G s β N (fun U ↦ ∏ t : ZMod (N 0), g (τ t) U t)

/-- The expectation of an arrangement does not change when the arrangement is turned around the
    ring. -/
theorem slabArrangement_shift (s : G → ℝ) (β : ℝ) {A : Type*}
    (g : A → (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_shift : ∀ a U (j : ℤ) t, g a (shift0Conf j U) t = g a U (t + (j : ZMod (N 0))))
    (τ : ZMod (N 0) → A) (c : ZMod (N 0)) :
    slabArrangement s β g (fun t ↦ τ (t - c)) = slabArrangement s β g τ := by
  unfold slabArrangement
  rw [← ymExpect4D_shift0Conf G s β N ((c.val : ℕ) : ℤ)
    (fun U ↦ ∏ t : ZMod (N 0), g (τ t) U t)]
  refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
  have hc : (((c.val : ℕ) : ℤ) : ZMod (N 0)) = c := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  symm
  calc ∏ t : ZMod (N 0), g (τ t) (shift0Conf ((c.val : ℕ) : ℤ) U) t
      = ∏ t : ZMod (N 0), g (τ t) U (t + c) := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [hg_shift, hc]
    _ = ∏ t : ZMod (N 0), g (τ (t - c)) U t :=
        Fintype.prod_equiv (Equiv.addRight c) _ _ fun t ↦ by
          change g (τ t) U (t + c) = g (τ (t + c - c)) U (t + c)
          rw [add_sub_cancel_right]

/-- The mirror inequality of an arrangement at the cut `0`: row `ES1` for the two half
    products. -/
theorem slabArrangement_rp_zero {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {A : Type*}
    (g : A → (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_cont : ∀ a t, Continuous (fun U ↦ g a U t))
    (hg_supp : ∀ a (t : ℕ), t < n → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      g a U (t : ZMod (N 0)) = g a V (t : ZMod (N 0)))
    (hg_refl : ∀ a U t, g a (reflLinkConfig0 U) t = g a U (-t - 1))
    (τ : ZMod (N 0) → A) :
    slabArrangement s β g τ ^ 2 ≤
      slabArrangement s β g (keepRefl n 0 τ) * slabArrangement s β g (otherRefl n 0 τ) := by
  have hSch := site_refl_schwarz hN0 hn hs hs_conj hs_inv β
    (continuous_posHalfProd n g hg_cont fun t ↦ τ (-t - 1))
    (continuous_posHalfProd n g hg_cont τ)
    (posHalfProd_supp n g hg_supp fun t ↦ τ (-t - 1)) (posHalfProd_supp n g hg_supp τ)
  have e1 : (fun U : Link4D N → G ↦ ∏ t : ZMod (N 0), g (τ t) U t) = fun U ↦
      posHalfProd n g (fun t ↦ τ (-t - 1)) (reflLinkConfig0 U) * posHalfProd n g τ U :=
    funext fun U ↦ full_eq_refl_mul hN0 g hg_refl τ U
  have e2 : (fun U : Link4D N → G ↦ ∏ t : ZMod (N 0), g (otherRefl n 0 τ t) U t) = fun U ↦
      posHalfProd n g (fun t ↦ τ (-t - 1)) (reflLinkConfig0 U) *
        posHalfProd n g (fun t ↦ τ (-t - 1)) U :=
    funext fun U ↦ full_otherRefl_eq hN0 g hg_refl τ U
  have e3 : (fun U : Link4D N → G ↦ ∏ t : ZMod (N 0), g (keepRefl n 0 τ t) U t) = fun U ↦
      posHalfProd n g τ (reflLinkConfig0 U) * posHalfProd n g τ U :=
    funext fun U ↦ full_keepRefl_eq hN0 g hg_refl τ U
  unfold slabArrangement
  rw [e1, e2, e3]
  exact hSch.trans (le_of_eq (mul_comm _ _))

/-- **`MSC2` (`slabArrangement_rp`).** The mirror inequality of an arrangement of slab functions
    at every cut of the ring. -/
theorem slabArrangement_rp {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {A : Type*}
    (g : A → (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_cont : ∀ a t, Continuous (fun U ↦ g a U t))
    (hg_supp : ∀ a (t : ℕ), t < n → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      g a U (t : ZMod (N 0)) = g a V (t : ZMod (N 0)))
    (hg_refl : ∀ a U t, g a (reflLinkConfig0 U) t = g a U (-t - 1))
    (hg_shift : ∀ a U (j : ℤ) t, g a (shift0Conf j U) t = g a U (t + (j : ZMod (N 0))))
    (c : ZMod (N 0)) (τ : ZMod (N 0) → A) :
    slabArrangement s β g τ ^ 2 ≤
      slabArrangement s β g (keepRefl n c τ) * slabArrangement s β g (otherRefl n c τ) := by
  have h0 := slabArrangement_rp_zero hN0 hn hs hs_conj hs_inv β g hg_cont hg_supp hg_refl
    (fun t ↦ τ (t + c))
  have hk : keepRefl n 0 (fun t ↦ τ (t + c)) = fun t ↦ keepRefl n c τ (t - (-c)) := by
    funext t
    change (if (t - 0).val < n then τ (t + c) else τ (2 * 0 - 1 - t + c)) =
      (if (t - (-c) - c).val < n then τ (t - (-c)) else τ (2 * c - 1 - (t - (-c))))
    have e1 : t - (-c) - c = t - 0 := by ring
    have e2 : t - (-c) = t + c := by ring
    have e3 : 2 * c - 1 - (t + c) = 2 * 0 - 1 - t + c := by ring
    rw [e1, e2, e3]
  have ho : otherRefl n 0 (fun t ↦ τ (t + c)) = fun t ↦ otherRefl n c τ (t - (-c)) := by
    funext t
    change (if (t - 0).val < n then τ (2 * 0 - 1 - t + c) else τ (t + c)) =
      (if (t - (-c) - c).val < n then τ (2 * c - 1 - (t - (-c))) else τ (t - (-c)))
    have e1 : t - (-c) - c = t - 0 := by ring
    have e2 : t - (-c) = t + c := by ring
    have e3 : 2 * c - 1 - (t + c) = 2 * 0 - 1 - t + c := by ring
    rw [e1, e2, e3]
  have hτ : (fun t ↦ τ (t + c)) = fun t ↦ τ (t - (-c)) :=
    funext fun t ↦ by rw [sub_neg_eq_add]
  rw [hk, ho, slabArrangement_shift s β g hg_shift (keepRefl n c τ) (-c),
    slabArrangement_shift s β g hg_shift (otherRefl n c τ) (-c), hτ,
    slabArrangement_shift s β g hg_shift τ (-c)] at h0
  exact h0

/-! ## Section 3 (`MSC3`). The slab chessboard for several functions -/

/-- **`MSC3` (`ymExpect4D_multi_slab_chess_axis0`).** On a torus whose axis `0` has the side
    `2 n`, `n ≥ 1`: a finite family of slab functions, each continuous, not negative, covariant
    under the shifts and the site reflection, and not reading the negative half at the first `n`
    slabs. If for each kind `a` the expectation of the product of its copies on all slabs is at
    most `w a ^ (N 0)` with `w a > 0`, then for every arrangement `τ` of kinds on the slabs
    `ymExpect4D (∏ t, g (τ t) · t) ≤ ∏ t, w (τ t)`. -/
theorem ymExpect4D_multi_slab_chess_axis0 {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {A : Type*} [Finite A]
    (g : A → (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_cont : ∀ a t, Continuous (fun U ↦ g a U t)) (hg_nn : ∀ a U t, 0 ≤ g a U t)
    (hg_supp : ∀ a (t : ℕ), t < n → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      g a U (t : ZMod (N 0)) = g a V (t : ZMod (N 0)))
    (hg_refl : ∀ a U t, g a (reflLinkConfig0 U) t = g a U (-t - 1))
    (hg_shift : ∀ a U (j : ℤ) t, g a (shift0Conf j U) t = g a U (t + (j : ZMod (N 0))))
    (w : A → ℝ) (hw : ∀ a, 0 < w a)
    (hconst : ∀ a, ymExpect4D G s β N (fun U ↦ ∏ t : ZMod (N 0), g a U t) ≤ w a ^ (N 0))
    (τ : ZMod (N 0) → A) :
    ymExpect4D G s β N (fun U ↦ ∏ t : ZMod (N 0), g (τ t) U t) ≤
      ∏ t : ZMod (N 0), w (τ t) :=
  arrangement_le_prod_of_reflection_positive hN0 (slabArrangement s β g)
    (fun _ ↦ ymExpect4D_nonneg G hs β N fun U ↦ Finset.prod_nonneg fun t _ ↦ hg_nn _ U t)
    (fun c σ ↦ slabArrangement_rp hN0 hn hs hs_conj hs_inv β g hg_cont hg_supp hg_refl
      hg_shift c σ)
    w hw hconst τ

/-! ## Section 4 (`MSC4`). The joint bound for a set of slabs -/

/-- The family of two kinds: the slab function, and the function `1`. -/
def boolSlab (g : (Link4D N → G) → ZMod (N 0) → ℝ) :
    Bool → (Link4D N → G) → ZMod (N 0) → ℝ
  | true => g
  | false => fun _ _ ↦ 1

/-- The weights of the two kinds. -/
def boolWeight (w : ℝ) : Bool → ℝ
  | true => w
  | false => 1

/-- **`MSC4` (`ymExpect4D_slab_set_joint_le`).** THE JOINT BOUND FOR A SET OF SLABS. For one slab
    function with the hypotheses of row `ES3`: if the expectation of the product of its copies on
    all slabs is at most `w ^ (N 0)`, `w > 0`, then for every set `B` of slabs the expectation of
    the product of its copies on the slabs of `B` is at most `w ^ B.card`. -/
theorem ymExpect4D_slab_set_joint_le {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (g : (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_cont : ∀ t, Continuous (fun U ↦ g U t)) (hg_nn : ∀ U t, 0 ≤ g U t)
    (hg_supp : ∀ (t : ℕ), t < n → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      g U (t : ZMod (N 0)) = g V (t : ZMod (N 0)))
    (hg_refl : ∀ U t, g (reflLinkConfig0 U) t = g U (-t - 1))
    (hg_shift : ∀ U (j : ℤ) t, g (shift0Conf j U) t = g U (t + (j : ZMod (N 0))))
    {w : ℝ} (hw : 0 < w)
    (hall : ymExpect4D G s β N (fun U ↦ ∏ t : ZMod (N 0), g U t) ≤ w ^ (N 0))
    (B : Finset (ZMod (N 0))) :
    ymExpect4D G s β N (fun U ↦ ∏ t ∈ B, g U t) ≤ w ^ B.card := by
  classical
  have hprod : ∀ U : Link4D N → G,
      ∏ t : ZMod (N 0), boolSlab g (decide (t ∈ B)) U t = ∏ t ∈ B, g U t := by
    intro U
    have h1 : ∏ t ∈ B, boolSlab g (decide (t ∈ B)) U t =
        ∏ t : ZMod (N 0), boolSlab g (decide (t ∈ B)) U t :=
      Finset.prod_subset (Finset.subset_univ B) fun t _ ht ↦ by
        rw [decide_eq_false ht]
        rfl
    rw [← h1]
    exact Finset.prod_congr rfl fun t ht ↦ by
      rw [decide_eq_true ht]
      rfl
  have hwprod : ∏ t : ZMod (N 0), boolWeight w (decide (t ∈ B)) = w ^ B.card := by
    have h1 : ∏ t ∈ B, boolWeight w (decide (t ∈ B)) =
        ∏ t : ZMod (N 0), boolWeight w (decide (t ∈ B)) :=
      Finset.prod_subset (Finset.subset_univ B) fun t _ ht ↦ by
        rw [decide_eq_false ht]
        rfl
    rw [← h1, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun t ht ↦ by
      rw [decide_eq_true ht]
      rfl
  have hmain := ymExpect4D_multi_slab_chess_axis0 hN0 hn hs hs_conj hs_inv β (boolSlab g)
    (fun a t ↦ by
      cases a
      · change Continuous fun _ : Link4D N → G ↦ (1 : ℝ)
        exact continuous_const
      · exact hg_cont t)
    (fun a U t ↦ by
      cases a
      · change (0 : ℝ) ≤ 1
        exact zero_le_one
      · exact hg_nn U t)
    (fun a t ht U V hUV ↦ by
      cases a
      · rfl
      · exact hg_supp t ht U V hUV)
    (fun a U t ↦ by
      cases a
      · rfl
      · exact hg_refl U t)
    (fun a U j t ↦ by
      cases a
      · rfl
      · exact hg_shift U j t)
    (boolWeight w)
    (fun a ↦ by
      cases a
      · change (0 : ℝ) < 1
        exact zero_lt_one
      · exact hw)
    (fun a ↦ by
      cases a
      · change ymExpect4D G s β N (fun _ ↦ ∏ _t : ZMod (N 0), (1 : ℝ)) ≤ (1 : ℝ) ^ (N 0)
        rw [Finset.prod_const_one, one_pow, ymExpect4D_const G hs β N 1]
      · exact hall)
    (fun t ↦ decide (t ∈ B))
  rw [hwprod] at hmain
  have hfun : (fun U : Link4D N → G ↦ ∏ t : ZMod (N 0), boolSlab g (decide (t ∈ B)) U t) =
      fun U ↦ ∏ t ∈ B, g U t := funext hprod
  rw [hfun] at hmain
  exact hmain

end Lattice

end

end Aperanton.MultiFunctionSlabChessboardJointBound4D
