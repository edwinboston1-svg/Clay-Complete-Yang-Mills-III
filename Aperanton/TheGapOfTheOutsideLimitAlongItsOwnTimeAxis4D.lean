/-
  Aperanton.TheGapOfTheOutsideLimitAlongItsOwnTimeAxis4D
  The gap of the limit of the outside statement, carried from the coordinate 0 to the time axis
  of the outside statement and written in its own reflected product; the clustering it gives.
-/
import Aperanton.ColdBoxesAlongTheOutsideCouplingsGiveTheGapOfTheOutsideLimit4D
import Aperanton.SeparatedTensorsOfTheOutsideStatementAreFlatAtCollisions4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# The gap of the outside limit along its own time axis

## What it binds
`GapAlongAxisZero` and the joint statement of root 1270; the clause `euclidean` of the outside
statement on separated tensors (root 1271); the reflection `WilsonOS.reflect` of the coordinate
`3`, the reflected product `WilsonOS.reflectedProduct` and the translation `WilsonOS.translate`
of the outside statement.

## What it proves
* `TG1` (`schwinger_swap`): FROM the Euclidean axioms: the Schwinger functions of a separated
  family are unchanged when the coordinates `0` and `3` are exchanged in every test.
* `TG2` (`tensor_append_reflect`): the tensor of the reflected tests of one family with the
  tests of another is the reflected product of the two tensors.
* `TG3` (`gapAlongTimeAxis_of_gapAlongAxisZero`): FROM the Euclidean axioms and
  `GapAlongAxisZero S ℓ`: `GapAlongTimeAxis S ℓ`.  For a separated family `f` carried by a slab
  `τ₁ ≤ x₃ ≤ τ₂` with `1 ≤ τ₁`, with `F` the tensor of `f`:
  `|Re S(reflectedProduct F (translate (τ e₃) F)) - (Re S(F))²|` is at most
  `(1 / 2) ^ (τ / (64 ℓ))` times `max (Re S(reflectedProduct F F) - (Re S(F))²) 0`.
  The reflected product is the term of the pairing of reflection positivity of the outside
  statement.
* `TG4` (`cluster_of_gapAlongTimeAxis`): the reflected product of `F` with its translate by `τ`
  tends to the square of `S(F)` as `τ` tends to infinity.
* `TG5` (`outside_limit_with_gap_along_time`): THE JOINT STATEMENT WITH THE TIME AXIS.  FROM the
  outside statement and cold boxes of bounded physical side along its couplings: the limit has
  every clause of the outside statement, the gap along the coordinate `0` and the gap along the
  time axis.

## From which hypotheses
`TG5` has the two hypotheses of root 1270's `OG12`: the outside statement, a hypothesis in this
library, and `ColdAlong`, the gap premise asked on the couplings of the outside statement.
-/

namespace Aperanton.OutsideTimeGap

open Filter Topology
open scoped ContDiff
open YangMills YangMills.Wilson
open Aperanton.OutsideGap Aperanton.OutsideFlat

noncomputable section

/-! ## Part 1. The exchange of the coordinates 0 and 3 -/

/-- The exchange of the coordinates `0` and `3` of a point of four-space. -/
def swapPt (x : Point) : Point := fun i => x (Equiv.swap (0 : Fin 4) 3 i)

theorem swapPt_swapPt (x : Point) : swapPt (swapPt x) = x := by
  funext i
  simp [swapPt]

theorem contDiff_swapPt : ContDiff ℝ ∞ swapPt :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (Equiv.swap (0 : Fin 4) 3 i)

/-- The exchange as a homeomorphism. -/
def swapHomeo : Point ≃ₜ Point where
  toFun := swapPt
  invFun := swapPt
  left_inv := swapPt_swapPt
  right_inv := swapPt_swapPt
  continuous_toFun := contDiff_swapPt.continuous
  continuous_invFun := contDiff_swapPt.continuous

/-- The matrix of the exchange. -/
def swapM : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if j = Equiv.swap (0 : Fin 4) 3 i then 1 else 0

theorem swapM_mulVec (x : Point) : swapM.mulVec x = swapPt x := by
  funext i
  simp [swapM, Matrix.mulVec, dotProduct, swapPt]

theorem swapM_mul_self : swapM * swapM = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
    swapM_mulVec, swapM_mulVec, swapPt_swapPt, Matrix.toLin'_one, LinearMap.id_apply]

theorem swapM_transpose : swapM.transpose = swapM := by
  ext i j
  have h : (i = Equiv.swap (0 : Fin 4) 3 j) ↔ (j = Equiv.swap (0 : Fin 4) 3 i) :=
    ⟨fun h => by rw [h, Equiv.swap_apply_self], fun h => by rw [h, Equiv.swap_apply_self]⟩
  simp only [swapM, Matrix.transpose_apply, Matrix.of_apply, h]

theorem swapM_mem : swapM ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, swapM_transpose]
  exact swapM_mul_self

theorem swapM_inv : swapM⁻¹ = swapM := Matrix.inv_eq_right_inv swapM_mul_self

theorem swap_zero : Equiv.swap (0 : Fin 4) 3 0 = 3 := Equiv.swap_apply_left _ _

theorem swap_three : Equiv.swap (0 : Fin 4) 3 3 = 0 := Equiv.swap_apply_right _ _

theorem swap_one : Equiv.swap (0 : Fin 4) 3 1 = 1 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

theorem swap_two : Equiv.swap (0 : Fin 4) 3 2 = 2 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

theorem swapPt_refl0 (y : Point) : swapPt (refl0 y) = WilsonOS.reflect (swapPt y) := by
  funext i
  fin_cases i
  · simp [swapPt, refl0, WilsonOS.reflect]
  · simp [swapPt, refl0, WilsonOS.reflect, swap_one]
  · simp [swapPt, refl0, WilsonOS.reflect, swap_two]
  · simp [swapPt, refl0, WilsonOS.reflect]

theorem swapPt_back0 (s : ℝ) (y : Point) :
    swapPt (back0 s y) = swapPt y - Pi.single 3 s := by
  funext i
  fin_cases i
  · simp [swapPt, back0]
  · simp [swapPt, back0, swap_one]
  · simp [swapPt, back0, swap_two]
  · simp [swapPt, back0]

/-! ## Part 2. The Schwinger functions under the exchange -/

/-- **`TG1`.** The Schwinger functions of a separated family are unchanged when the coordinates
`0` and `3` are exchanged in every test. -/
theorem schwinger_swap {S : WilsonOS.Family} (hS : WilsonOS.EuclideanAxioms S) :
    ∀ (k : ℕ) (G : Fin k → Point → ℝ), Separated G →
      S k (WilsonOS.tensor fun i y => G i (swapPt y)) = S k (WilsonOS.tensor G)
  | 0, G, _ => by
    have h : (WilsonOS.tensor fun i y => G i (swapPt y)) = WilsonOS.tensor G := by
      funext x
      simp [WilsonOS.tensor]
    rw [h]
  | m + 1, G, hG => by
    have h := euclidean_on_separated hS m G hG swapM swapM_mem 0
    have hfun : (fun x : WilsonOS.Config (m + 1) =>
        WilsonOS.tensor G fun i => swapM⁻¹.mulVec (x i - 0)) =
        WilsonOS.tensor fun i y => G i (swapPt y) := by
      funext x
      simp only [sub_zero, swapM_inv, swapM_mulVec]
      rfl
    rw [hfun] at h
    exact h

theorem comp_swap_comp_swap {k : ℕ} (G : Fin k → Point → ℝ) :
    (fun i x => (fun i y => G i (swapPt y)) i (swapHomeo x)) = G := by
  funext i x
  exact congrArg (G i) (swapPt_swapPt x)

theorem append_comp {p q : ℕ} (a : Fin p → Point → ℝ) (b : Fin q → Point → ℝ)
    (φ : Point → Point) :
    (fun i y => Fin.append a b i (φ y)) =
      Fin.append (fun i y => a i (φ y)) (fun i y => b i (φ y)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

/-- **`TG2`.** The tensor of the reflected tests of one family with the tests of another is the
reflected product of the two tensors. -/
theorem tensor_append_reflect {p q : ℕ} (f : Fin p → Point → ℝ) (g : Fin q → Point → ℝ) :
    WilsonOS.tensor (Fin.append (fun i x => f i (WilsonOS.reflect x)) g) =
      WilsonOS.reflectedProduct (WilsonOS.tensor f) (WilsonOS.tensor g) := by
  funext z
  simp only [WilsonOS.tensor, WilsonOS.reflectedProduct, WilsonOS.reflectConj]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, map_prod, Complex.conj_ofReal]

theorem translate_tensor {q : ℕ} (w : Point) (g : Fin q → Point → ℝ) :
    WilsonOS.translate w (WilsonOS.tensor g) = WilsonOS.tensor fun j x => g j (x - w) := rfl

/-! ## Part 3. The gap along the time axis -/

/-- **THE GAP ALONG THE TIME AXIS OF THE OUTSIDE STATEMENT**, in its reflected product, with the
rate `log 2 / (64 ℓ)`. -/
def GapAlongTimeAxis (S : WilsonOS.Family) (ℓ : ℝ) : Prop :=
  ∀ (n : ℕ) (f : Fin n → Point → ℝ) (τ₁ τ₂ τ : ℕ), 1 ≤ τ₁ → τ₁ ≤ τ₂ → Separated f →
    (∀ i x, f i x ≠ 0 → (τ₁ : ℝ) ≤ x 3 ∧ x 3 ≤ (τ₂ : ℝ)) →
    |(S (n + n) (WilsonOS.reflectedProduct (WilsonOS.tensor f)
          (WilsonOS.translate (Pi.single 3 (τ : ℝ)) (WilsonOS.tensor f)))).re -
        (S n (WilsonOS.tensor f)).re ^ 2| ≤
      (1 / 2 : ℝ) ^ ((τ : ℝ) / (64 * ℓ)) *
        max ((S (n + n) (WilsonOS.reflectedProduct (WilsonOS.tensor f)
            (WilsonOS.tensor f))).re - (S n (WilsonOS.tensor f)).re ^ 2) 0

/-- **`TG3`.** The gap along the coordinate `0` is the gap along the time axis. -/
theorem gapAlongTimeAxis_of_gapAlongAxisZero {S : WilsonOS.Family}
    (hS : WilsonOS.EuclideanAxioms S) {ℓ : ℝ} (h : GapAlongAxisZero S ℓ) :
    GapAlongTimeAxis S ℓ := by
  intro n f τ₁ τ₂ τ h1 h12 hsep hslab
  -- the family read along the coordinate 0
  have hsepf : Separated (fun i y => f i (swapPt y)) :=
    separated_comp_homeo hsep swapHomeo contDiff_swapPt
  have hslabf : ∀ i x, (fun i y => f i (swapPt y)) i x ≠ 0 →
      (τ₁ : ℝ) ≤ x 0 ∧ x 0 ≤ (τ₂ : ℝ) := by
    intro i x hx
    have h3 := hslab i (swapPt x) hx
    have e : swapPt x 3 = x 0 := by
      simp [swapPt]
    rw [e] at h3
    exact h3
  have hlow : ∀ i x, (fun i y => f i (swapPt y)) i x ≠ 0 → (τ₁ : ℝ) ≤ x 0 :=
    fun i x hx => (hslabf i x hx).1
  have key := h n (fun i y => f i (swapPt y)) τ₁ τ₂ τ h1 h12 hsepf hslabf
  -- the two appended families along the coordinate 0 are the families along the time axis read
  -- through the exchange
  have hfam1 : Fin.append (fun i x => (fun i y => f i (swapPt y)) i (refl0 x))
      (fun i x => (fun i y => f i (swapPt y)) i (back0 (τ : ℝ) x)) =
      fun i y => Fin.append (fun i x => f i (WilsonOS.reflect x))
        (fun i x => f i (x - Pi.single 3 (τ : ℝ))) i (swapPt y) := by
    rw [append_comp]
    congr 1
    · funext i x
      simp only [swapPt_refl0]
    · funext i x
      simp only [swapPt_back0]
  have hfam2 : Fin.append (fun i x => (fun i y => f i (swapPt y)) i (refl0 x))
      (fun i y => f i (swapPt y)) =
      fun i y => Fin.append (fun i x => f i (WilsonOS.reflect x)) f i (swapPt y) := by
    rw [append_comp]
    congr 1
    funext i x
    simp only [swapPt_refl0]
  -- the families along the time axis are separated
  have hA1 := separated_refl_back hsepf τ₁ h1 hlow (τ : ℝ) (Nat.cast_nonneg τ)
  have hA2 := separated_refl_self hsepf τ₁ h1 hlow
  have hG1 : Separated (Fin.append (fun i x => f i (WilsonOS.reflect x))
      (fun i x => f i (x - Pi.single 3 (τ : ℝ)))) := by
    have h' := separated_comp_homeo hA1 swapHomeo contDiff_swapPt
    rw [hfam1] at h'
    rw [comp_swap_comp_swap] at h'
    exact h'
  have hG2 : Separated (Fin.append (fun i x => f i (WilsonOS.reflect x)) f) := by
    have h' := separated_comp_homeo hA2 swapHomeo contDiff_swapPt
    rw [hfam2] at h'
    rw [comp_swap_comp_swap] at h'
    exact h'
  -- the three Schwinger functions
  have e1 := schwinger_swap hS (n + n) _ hG1
  have e2 := schwinger_swap hS (n + n) _ hG2
  have e3 := schwinger_swap hS n f hsep
  rw [hfam1, hfam2, e1, e2, e3, tensor_append_reflect, tensor_append_reflect] at key
  exact key

/-- **`TG4`.** The reflected product of a tensor with its translate along the time axis tends to
the square of the Schwinger function. -/
theorem cluster_of_gapAlongTimeAxis {S : WilsonOS.Family} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : GapAlongTimeAxis S ℓ) (n : ℕ) (f : Fin n → Point → ℝ) (τ₁ τ₂ : ℕ) (h1 : 1 ≤ τ₁)
    (h12 : τ₁ ≤ τ₂) (hsep : Separated f)
    (hslab : ∀ i x, f i x ≠ 0 → (τ₁ : ℝ) ≤ x 3 ∧ x 3 ≤ (τ₂ : ℝ)) :
    Tendsto (fun τ : ℕ => (S (n + n) (WilsonOS.reflectedProduct (WilsonOS.tensor f)
        (WilsonOS.translate (Pi.single 3 (τ : ℝ)) (WilsonOS.tensor f)))).re) atTop
      (𝓝 ((S n (WilsonOS.tensor f)).re ^ 2)) := by
  have hr0 : 0 < (1 / 2 : ℝ) ^ (1 / (64 * ℓ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : (1 / 2 : ℝ) ^ (1 / (64 * ℓ)) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hpow : Tendsto (fun τ : ℕ => ((1 / 2 : ℝ) ^ (1 / (64 * ℓ))) ^ τ *
      max ((S (n + n) (WilsonOS.reflectedProduct (WilsonOS.tensor f)
        (WilsonOS.tensor f))).re - (S n (WilsonOS.tensor f)).re ^ 2) 0) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const
      (max ((S (n + n) (WilsonOS.reflectedProduct (WilsonOS.tensor f)
        (WilsonOS.tensor f))).re - (S n (WilsonOS.tensor f)).re ^ 2) 0)
    rwa [zero_mul] at this
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun τ => dist_nonneg) (fun τ => ?_) hpow
  rw [Real.dist_eq]
  have hb := h n f τ₁ τ₂ τ h1 h12 hsep hslab
  have he : (1 / 2 : ℝ) ^ ((τ : ℝ) / (64 * ℓ)) = ((1 / 2 : ℝ) ^ (1 / (64 * ℓ))) ^ τ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  rw [he] at hb
  exact hb

/-- **`TG5`. THE JOINT STATEMENT WITH THE TIME AXIS.**  FROM the outside statement of the
continuum limit of SU(2) and cold boxes of bounded physical side along the couplings of every
one of its sequences of cutoffs: the limit has every clause of the outside statement, the gap
along the coordinate `0` and the gap along the time axis. -/
theorem outside_limit_with_gap_along_time (hOut : ContinuumLimitFor (specialUnitary 2))
    (hCold : ∀ (L M : ℕ+) (g₀ : ℝ) (K : ℕ → ℕ+), StrictMono K →
      (∀ j, IsLeast (couplingsAt (specialUnitary 2) L M (K j) g₀)
        (bareCoupling (specialUnitary 2) L M (K j) g₀)) →
      ∃ ℓ : ℝ, 0 < ℓ ∧ ColdAlong L M g₀ K ℓ) :
    ∃ L₀ : ℕ, ∀ L : ℕ+, Odd (L:ℕ) → L₀ ≤ (L:ℕ) →
      ∃ (M : ℕ+) (δ : ℝ), 8 ≤ physicalSide L M ∧ 0 < δ ∧
        ∀ g₀ ∈ Set.Ioo (0:ℝ) δ, ∃ (K m : ℕ → ℕ+) (v : ℕ → ℕ → ℕ+) (S : WilsonOS.Family),
          OutsideLimitData (specialUnitary 2) L M g₀ K m v S ∧
            ∃ ℓ : ℝ, 0 < ℓ ∧ GapAlongAxisZero S ℓ ∧ GapAlongTimeAxis S ℓ := by
  obtain ⟨L₀, h⟩ := outside_limit_with_gap hOut hCold
  refine ⟨L₀, fun L ho hL => ?_⟩
  obtain ⟨M, δ, h8, hδ, hmain⟩ := h L ho hL
  refine ⟨M, δ, h8, hδ, fun g₀ hg₀ => ?_⟩
  obtain ⟨K, m, v, S, hD, ℓ, hℓ, hgap⟩ := hmain g₀ hg₀
  have hD' := hD
  obtain ⟨-, -, -, -, -, -, hE, -⟩ := hD'
  exact ⟨K, m, v, S, hD, ℓ, hℓ, hgap, gapAlongTimeAxis_of_gapAlongAxisZero hE hgap⟩

end

end Aperanton.OutsideTimeGap
