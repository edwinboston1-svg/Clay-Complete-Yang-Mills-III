/-
  Aperanton.TheOsterwalderSchraderDatumOfTheOutsideLimitIsNotTheVacuumAlone4D
  The Osterwalder–Schrader datum of the limit of the outside statement has a vector orthogonal
  to the vacuum of positive norm; with the mass gap, a state that is not zero, is orthogonal to
  the vacuum and decays at the rate of the gap.
-/
import Aperanton.TheOsterwalderSchraderDatumOfTheOutsideLimitAndItsMassGap4D
import Aperanton.ColdBoxesAlongTheOutsideCouplingsAreColdBoxesAtUnboundedCouplings4D
import Mathlib.Geometry.Manifold.PartitionOfUnity

set_option linter.style.header false
set_option autoImplicit false

/-!
# The Osterwalder–Schrader datum of the outside limit is not the vacuum alone

## What it binds
The datum `outsideOSData` and its mass gap (root 1275); the clause of the outside statement
`∃ f : Fin 2 → Point → ℝ, Separated f ∧ 0 < (S 2 (tensor f)).re`; its lattice moments
`centeredMoment` and their convergence to the limit (root 1270); the clauses `linear`,
`euclidean` and `permutation` of the Euclidean axioms on separated tensors (roots 1271, 1273).

## What it proves
* `NV1` (`centeredMoment_one`, `onePoint_eq_zero`): the lattice moment of one centred smeared
  energy is zero, so the one-point function of the limit is zero on every test.
* `NV2` (`S2_sum`): the two-point function of the limit is additive over finite sums in each
  of its two tests, on pairs with disjoint supports.
* `NV3` (`exists_small_pieces`): a smooth function with compact support is a finite sum of
  smooth functions, each carried by a ball of a given radius around a point of its support.
* `NV4` (`exists_reflected_form`): for two smooth compactly supported functions separated by a
  coordinate plane `x μ = s`, the two-point function is the Schwinger function of a reflected
  product of two tensors carried by positive times (the exchange of the coordinates `μ` and
  `3`, a translation, and the invariance of the limit).
* `NV5` (`exists_orthogonal_vector`): FROM the Euclidean axioms, vanishing one-point functions
  and one separated pair with a positive two-point function: a vector `x` of the datum with
  `S x vac = 0` and `0 < S x x`.
* `NV6` (`exists_hilbert_vector`, `nontrivial_of_outsideLimitData`): a vector of the completed
  Hilbert space that is orthogonal to the vacuum and is not zero.
* `NV7` (`outside_limit_with_nonvacuous_mass_gap`): THE JOINT STATEMENT.  FROM the outside
  statement and cold boxes of bounded physical side along its couplings: the limit, the mass
  gap of its datum, and a state orthogonal to the vacuum, not zero, whose norm under the
  semigroup is at most `exp(-(log 2 / (64 ℓ)) t)` times its norm.

* `NV8` (`outside_bridge`): THE WHOLE BRIDGE IN ONE STATEMENT.  FROM the same two hypotheses:
  cold boxes of SU(2) at unbounded couplings (root 1276); and for every admitted `L` and `g₀` one
  limit `S` with every clause of the outside statement, the gap along the time axis (root 1272),
  the mass gap of its datum (root 1275), a state orthogonal to the vacuum that is not zero and
  decays at the rate of the gap (`NV7`), and exponential clustering between every two tensors
  carried by positive times at every real time (root 1275, `OD7`).

* `NV9` (`outside_bridge_of_cold_tori`): the statement of `NV8` FROM the outside statement and
  the premise on its own tori (root 1276, `ColdTorus`): for every sequence of cutoffs, the box
  with as many sites on a side as the torus of some physical side `2 L ^ m₀` of the outside
  statement is cold at the couplings of the cutoffs, from some cutoff on.

* `NV10` (`bridge_of_frequentlyColdTorus`): THE BRIDGE FOR ONE LIMIT, FROM AN ANCHOR THAT RECURS.
  FROM the clauses of the outside statement for one limit `S` along cutoffs `K`, and one `m₀`
  such that the torus of physical side `2 L ^ m₀` is cold at infinitely many of the cutoffs
  (root 1276, `FrequentlyColdTorus`): the same `S` has the gap along the time axis at
  `ℓ = 2 L ^ m₀`, its datum has the mass gap `log 2 / (64 · 2 L ^ m₀)`, there is a state
  orthogonal to the vacuum that is not zero and decays at that rate, and `S` clusters
  exponentially at that rate between every two tensors carried by positive times.

* `NV11` (`bridge_of_coldScale`): THE BRIDGE FROM THE TWO STATEMENTS.  FROM the clauses of the
  outside statement for one limit `S` with `2 ≤ L`, a cold scale `ColdScale Φ β₀` of the
  library's SU(2), and the tuned couplings within it at infinitely many cutoffs
  (`TunedWithin Φ L M g₀ K C`, root 1276): for some `m₀` the same `S` has the gap along the
  time axis at `2 L ^ m₀`, its datum has the mass gap `log 2 / (64 · 2 L ^ m₀)`, and there is a
  state orthogonal to the vacuum that is not zero and decays at that rate.

## From which hypotheses
`NV7` and `NV8` have the two hypotheses of root 1270's `OG12`; `NV9` has the outside statement
and the premise on its tori; `NV10` has the clauses for one limit and the recurrence of the cold
torus.  The module derives none of them.
-/

namespace Aperanton.OutsideNonTrivial

open Filter Topology Set
open scoped ContDiff ComplexConjugate
open YangMills YangMills.Wilson
open Aperanton.OutsideFlat Aperanton.OutsidePairing Aperanton.OutsideGap
open Aperanton.OutsideTimeGap Aperanton.OutsideDatum Aperanton.W4Bridge
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe Aperanton.OutsideBridge
open Aperanton.PlaquetteEnergyCluster4D
open Aperanton.OutsideAnchor Aperanton.UnboundedCold Aperanton.ClayYangMillsDefs

noncomputable section

/-! ## Part 1. The one-point functions vanish -/

theorem continuous_energySum {B : Fin 4 → ℕ} [∀ μ, NeZero (B μ)] (c : Plaquette4D B → ℝ) :
    Continuous (energySum su2GaugeCarrier.rep c) := by
  unfold energySum
  refine continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_const.sub ?_)
  exact ((continuous_charPlaq SU2Group su2GaugeCarrier.rep).comp
    (continuous_plaquetteHolonomy4D SU2Group p)).div_const _

/-- **`NV1`, the lattice.** The moment of one centred smeared energy is zero. -/
theorem centeredMoment_one (L m K : ℕ) [NeZero L] (β : ℝ) (f : Fin 1 → Point → ℝ) :
    centeredMoment (specialUnitary 2) L m K β f = 0 := by
  rw [centeredMoment_eq su2CarrierIso L m K β f]
  have hcont := continuous_energySum (B := cube4 (siteCount L m K)) (cf L m K (f 0))
  have hprod : centredProduct su2GaugeCarrier.rep (fun i => cf L m K (f i))
      (fun i => ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq (β / 2)
        (cube4 (siteCount L m K)) (energySum su2GaugeCarrier.rep (cf L m K (f i)))) =
      fun W => energySum su2GaugeCarrier.rep (cf L m K (f 0)) W -
        ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq (β / 2) (cube4 (siteCount L m K))
          (energySum su2GaugeCarrier.rep (cf L m K (f 0))) := by
    funext W
    simp [centredProduct]
  rw [hprod, Aperanton.Peristrophe.ymExpect4D_sub su2GaugeCarrier.continuous_wilsonPlaq _ hcont
    continuous_const,
    Aperanton.Peristrophe.ymExpect4D_const su2GaugeCarrier.continuous_wilsonPlaq, sub_self]

variable {S : WilsonOS.Family}

/-- **`NV1`, the limit.** The one-point function of the limit of the outside statement is
zero. -/
theorem onePoint_eq_zero {L M : ℕ+} {g₀ : ℝ} {K m : ℕ → ℕ+} {v : ℕ → ℕ → ℕ+}
    (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S) {f : Fin 1 → Point → ℝ}
    (hsep : Separated f) : S 1 (WilsonOS.tensor f) = 0 := by
  have hD' := hD
  obtain ⟨-, -, -, -, -, hconv, -⟩ := hD'
  obtain ⟨z, -, -, hlim⟩ := hconv 1 f hsep
  have hzero : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (S 1 (WilsonOS.tensor f))) := by
    refine hlim.congr fun j => ?_
    rw [centeredMoment_one]
    exact Complex.ofReal_zero
  exact tendsto_nhds_unique hzero tendsto_const_nhds

/-! ## Part 2. Pairs of tests -/

/-- A smooth function with compact support. -/
def Bump (u : Point → ℝ) : Prop := ContDiff ℝ ∞ u ∧ HasCompactSupport u

theorem separated_pair {u v : Point → ℝ} (hu : Bump u) (hv : Bump v)
    (hd : Disjoint (tsupport u) (tsupport v)) : Separated ![u, v] := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact hu
    · exact hv
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij

theorem separated_single {g : Point → ℝ} (hg : Bump g) : Separated ![g] := by
  refine ⟨fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  fin_cases i
  exact hg

theorem tensor_pair (u v : Point → ℝ) (x : WilsonOS.Config 2) :
    WilsonOS.tensor ![u, v] x = (u (x 0) : ℂ) * (v (x 1) : ℂ) := by
  simp [WilsonOS.tensor, Fin.prod_univ_two]

theorem tensor_single (g : Point → ℝ) (x : WilsonOS.Config 1) :
    WilsonOS.tensor ![g] x = (g (x 0) : ℂ) := by
  simp [WilsonOS.tensor]

theorem carriedInj_tensor {n : ℕ} {f : Fin n → Point → ℝ} (hf : Separated f) :
    CarriedInj (WilsonOS.tensor f) := by
  refine ⟨contDiff_tensor hf, supportBox f, isCompact_supportBox hf,
    tsupport_tensor_subset f (isCompact_supportBox hf).isClosed, fun x hx => ?_⟩
  intro i j hij
  by_contra hne
  have hi : x i ∈ tsupport (f i) := hx i (Set.mem_univ i)
  have hj : x j ∈ tsupport (f j) := hx j (Set.mem_univ j)
  rw [← hij] at hj
  exact (Set.disjoint_left.mp (hf.2 hne)) hi hj

theorem carriedInj_sum {N : ℕ} {ι : Type*} (s : Finset ι) (A : ι → WilsonOS.Test N)
    (hA : ∀ a ∈ s, CarriedInj (A a)) : CarriedInj (∑ a ∈ s, A a) := by
  classical
  revert hA
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty]
    exact carriedIn_zero _
  · intro a s ha ih hA
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hA b (Finset.mem_insert_of_mem hb))

/-- The Schwinger function of a finite sum of tests carried by distinct points. -/
theorem S_sum (hS : WilsonOS.EuclideanAxioms S) (N : ℕ) {ι : Type*} (s : Finset ι)
    (A : ι → WilsonOS.Test N) (hA : ∀ a ∈ s, CarriedInj (A a)) :
    S N (∑ a ∈ s, A a) = ∑ a ∈ s, S N (A a) := by
  classical
  revert hA
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty, Finset.sum_empty, S_zero hS]
  · intro a s ha ih hA
    have hAs : ∀ b ∈ s, CarriedInj (A b) := fun b hb => hA b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      S_add hS N (flat_of_carriedInj (hA a (Finset.mem_insert_self a s)))
        (flat_of_carriedInj (carriedInj_sum s A hAs)), ih hAs]

theorem tensor_pair_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (u : ι → Point → ℝ)
    (v : κ → Point → ℝ) :
    WilsonOS.tensor ![∑ a ∈ s, u a, ∑ b ∈ t, v b] =
      ∑ p ∈ s ×ˢ t, WilsonOS.tensor ![u p.1, v p.2] := by
  funext x
  simp only [tensor_pair, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul_sum,
    Finset.sum_product]

/-- **`NV2`.** The two-point function is additive over finite sums in each test. -/
theorem S2_sum (hS : WilsonOS.EuclideanAxioms S) {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (u : ι → Point → ℝ) (v : κ → Point → ℝ) (hu : ∀ a ∈ s, Bump (u a))
    (hv : ∀ b ∈ t, Bump (v b))
    (hd : ∀ a ∈ s, ∀ b ∈ t, Disjoint (tsupport (u a)) (tsupport (v b))) :
    S 2 (WilsonOS.tensor ![∑ a ∈ s, u a, ∑ b ∈ t, v b]) =
      ∑ p ∈ s ×ˢ t, S 2 (WilsonOS.tensor ![u p.1, v p.2]) := by
  rw [tensor_pair_sum, S_sum hS 2]
  intro p hp
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  exact carriedInj_tensor (separated_pair (hu _ hp1) (hv _ hp2) (hd _ hp1 _ hp2))

/-- The two-point function does not depend on the order of the two tests. -/
theorem S2_swap (hS : WilsonOS.EuclideanAxioms S) {u v : Point → ℝ}
    (hsep : Separated ![u, v]) :
    S 2 (WilsonOS.tensor ![u, v]) = S 2 (WilsonOS.tensor ![v, u]) := by
  have h := permutation_on_separated hS 1 ![u, v] hsep (Equiv.swap 0 1)
  have hfun : (fun x : WilsonOS.Config (1 + 1) =>
      WilsonOS.tensor ![u, v] fun i => x (Equiv.swap 0 1 i)) = WilsonOS.tensor ![v, u] := by
    funext x
    simp only [tensor_pair]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
  rw [hfun] at h
  exact h.symm

/-! ## Part 3. Small pieces -/

/-- **`NV3`.** A smooth function with compact support is a finite sum of smooth functions, each
carried by a ball of radius `η` around a point of its support. -/
theorem exists_small_pieces {u : Point → ℝ} (hu : Bump u) {η : ℝ} (hη : 0 < η) :
    ∃ (t : Finset Point) (w : t → Point → ℝ),
      (∀ c : t, Bump (w c) ∧ tsupport (w c) ⊆ Metric.ball (c : Point) η ∧
        tsupport (w c) ⊆ tsupport u) ∧
      (∀ c ∈ t, c ∈ tsupport u) ∧ u = ∑ c : t, w c := by
  have hK : IsCompact (tsupport u) := hu.2
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun c => Metric.ball c η)
    (fun c _ => Metric.ball_mem_nhds c hη)
  have hU : tsupport u ⊆ ⋃ c : t, Metric.ball (c : Point) η := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hxc⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ Point)
    hK.isClosed (fun c : t => Metric.ball (c : Point) η) (fun _ => Metric.isOpen_ball) hU
  refine ⟨t, fun c x => ρ c x * u x, fun c => ⟨⟨?_, ?_⟩, ?_, ?_⟩, htK, ?_⟩
  · have h1 : ContDiff ℝ ∞ (ρ c) := contMDiff_iff_contDiff.mp (ρ c).contMDiff
    exact h1.mul hu.1
  · exact hu.2.mul_left (f := ⇑(ρ c))
  · exact tsupport_mul_subset_left.trans (hρ c)
  · exact tsupport_mul_subset_right
  · funext x
    rw [Finset.sum_apply, ← Finset.sum_mul]
    by_cases hx : x ∈ tsupport u
    · have h1 := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h1
      rw [h1, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-! ## Part 4. The motion onto the reflection plane -/

/-- The exchange of the coordinates `μ` and `3`. -/
def swapAt (μ : Fin 4) (x : Point) : Point := fun i => x (Equiv.swap μ 3 i)

theorem swapAt_swapAt (μ : Fin 4) (x : Point) : swapAt μ (swapAt μ x) = x := by
  funext i
  simp [swapAt]

/-- The matrix of the exchange of the coordinates `μ` and `3`. -/
def swapMat (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if j = Equiv.swap μ 3 i then 1 else 0

theorem swapMat_mulVec (μ : Fin 4) (x : Point) : (swapMat μ).mulVec x = swapAt μ x := by
  funext i
  simp [swapMat, Matrix.mulVec, dotProduct, swapAt]

theorem swapMat_mul_self (μ : Fin 4) : swapMat μ * swapMat μ = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
    swapMat_mulVec, swapMat_mulVec, swapAt_swapAt, Matrix.toLin'_one, LinearMap.id_apply]

theorem swapMat_transpose (μ : Fin 4) : (swapMat μ).transpose = swapMat μ := by
  ext i j
  have h : (i = Equiv.swap μ 3 j) ↔ (j = Equiv.swap μ 3 i) :=
    ⟨fun h => by rw [h, Equiv.swap_apply_self], fun h => by rw [h, Equiv.swap_apply_self]⟩
  simp only [swapMat, Matrix.transpose_apply, Matrix.of_apply, h]

theorem swapMat_mem (μ : Fin 4) : swapMat μ ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, swapMat_transpose]
  exact swapMat_mul_self μ

theorem swapMat_inv (μ : Fin 4) : (swapMat μ)⁻¹ = swapMat μ :=
  Matrix.inv_eq_right_inv (swapMat_mul_self μ)

/-- The affine map that exchanges the coordinates `μ` and `3` and adds `s` to the coordinate
`μ`. -/
def moveTo (μ : Fin 4) (s : ℝ) (y : Point) : Point :=
  fun i => y (Equiv.swap μ 3 i) + if i = μ then s else 0

/-- The inverse of `moveTo`. -/
def moveBack (μ : Fin 4) (s : ℝ) (x : Point) : Point :=
  fun i => x (Equiv.swap μ 3 i) - if Equiv.swap μ 3 i = μ then s else 0

theorem moveTo_moveBack (μ : Fin 4) (s : ℝ) (x : Point) : moveTo μ s (moveBack μ s x) = x := by
  funext i
  simp only [moveTo, moveBack, Equiv.swap_apply_self]
  ring

theorem moveBack_moveTo (μ : Fin 4) (s : ℝ) (y : Point) : moveBack μ s (moveTo μ s y) = y := by
  funext i
  simp only [moveTo, moveBack, Equiv.swap_apply_self]
  ring

/-- `moveTo` as a homeomorphism. -/
def moveHomeo (μ : Fin 4) (s : ℝ) : Point ≃ₜ Point where
  toFun := moveTo μ s
  invFun := moveBack μ s
  left_inv := moveBack_moveTo μ s
  right_inv := moveTo_moveBack μ s
  continuous_toFun :=
    continuous_pi fun i => (continuous_apply (Equiv.swap μ 3 i)).add continuous_const
  continuous_invFun :=
    continuous_pi fun i => (continuous_apply (Equiv.swap μ 3 i)).sub continuous_const

theorem contDiff_moveTo (μ : Fin 4) (s : ℝ) : ContDiff ℝ ∞ (moveTo μ s) :=
  contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (Equiv.swap μ 3 i)).add contDiff_const

theorem moveTo_apply_self (μ : Fin 4) (s : ℝ) (y : Point) : moveTo μ s y μ = y 3 + s := by
  simp [moveTo]

/-- `moveTo` is the motion of the clause `euclidean` at the exchange matrix and the translation
by `-s` along the coordinate `3`. -/
theorem swapMat_inv_mulVec_sub (μ : Fin 4) (s : ℝ) (y : Point) :
    (swapMat μ)⁻¹.mulVec (y - Pi.single 3 (-s)) = moveTo μ s y := by
  rw [swapMat_inv, swapMat_mulVec]
  funext i
  by_cases h : i = μ
  · subst h
    simp [swapAt, moveTo]
  · have hne : Equiv.swap μ 3 i ≠ 3 := by
      intro h3
      apply h
      have h4 := congrArg (Equiv.swap μ 3) h3
      rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h4
      exact h4
    simp [swapAt, moveTo, h, hne]

/-- The reflection of the time coordinate as a homeomorphism. -/
def reflectHomeo : Point ≃ₜ Point where
  toFun := WilsonOS.reflect
  invFun := WilsonOS.reflect
  left_inv := reflect_reflect
  right_inv := reflect_reflect
  continuous_toFun := contDiff_reflect.continuous
  continuous_invFun := contDiff_reflect.continuous

/-- **`NV4`.** The two-point function of two tests separated by a coordinate plane is the
Schwinger function of a reflected product of two tensors carried by positive times. -/
theorem exists_reflected_form (hS : WilsonOS.EuclideanAxioms S) {u v : Point → ℝ}
    (hu : Bump u) (hv : Bump v) {μ : Fin 4} {s : ℝ} (hlt : ∀ x ∈ tsupport u, x μ < s)
    (hgt : ∀ x ∈ tsupport v, s < x μ) :
    ∃ (g h : Point → ℝ) (_ : Separated ![g])
      (_ : ∀ i, tsupport (![g] i) ⊆ {y : Point | 0 < y 3}) (_ : Separated ![h])
      (_ : ∀ i, tsupport (![h] i) ⊆ {y : Point | 0 < y 3}),
      S 2 (WilsonOS.tensor ![u, v]) =
        S (1 + 1) (WilsonOS.reflectedProduct (WilsonOS.tensor ![g]) (WilsonOS.tensor ![h])) := by
  have hdisj : Disjoint (tsupport u) (tsupport v) :=
    Set.disjoint_left.mpr fun x hxu hxv => lt_asymm (hlt x hxu) (hgt x hxv)
  have hsep := separated_pair hu hv hdisj
  obtain ⟨g, hgdef⟩ : ∃ g : Point → ℝ, g = fun y => u (moveTo μ s (WilsonOS.reflect y)) :=
    ⟨_, rfl⟩
  obtain ⟨h, hhdef⟩ : ∃ h : Point → ℝ, h = fun y => v (moveTo μ s y) := ⟨_, rfl⟩
  have hgB : Bump g := by
    rw [hgdef]
    exact ⟨hu.1.comp ((contDiff_moveTo μ s).comp contDiff_reflect),
      hu.2.comp_homeomorph (reflectHomeo.trans (moveHomeo μ s))⟩
  have hhB : Bump h := by
    rw [hhdef]
    exact ⟨hv.1.comp (contDiff_moveTo μ s), hv.2.comp_homeomorph (moveHomeo μ s)⟩
  have hg' : tsupport g ⊆ {y : Point | 0 < y 3} := by
    intro y hy
    have h1 := tsupport_comp_eq_preimage u (reflectHomeo.trans (moveHomeo μ s))
    have hy' : y ∈ (reflectHomeo.trans (moveHomeo μ s)) ⁻¹' tsupport u := by
      rw [← h1]
      rw [hgdef] at hy
      exact hy
    have hy'' : moveTo μ s (WilsonOS.reflect y) ∈ tsupport u := hy'
    have h2 := hlt _ hy''
    rw [moveTo_apply_self, reflect_three] at h2
    change 0 < y 3
    linarith
  have hh' : tsupport h ⊆ {y : Point | 0 < y 3} := by
    intro y hy
    have h1 := tsupport_comp_eq_preimage v (moveHomeo μ s)
    have hy' : y ∈ (moveHomeo μ s) ⁻¹' tsupport v := by
      rw [← h1]
      rw [hhdef] at hy
      exact hy
    have hy'' : moveTo μ s y ∈ tsupport v := hy'
    have h2 := hgt _ hy''
    rw [moveTo_apply_self] at h2
    change 0 < y 3
    linarith
  have hE := euclidean_on_separated hS 1 ![u, v] hsep (swapMat μ) (swapMat_mem μ)
    (Pi.single 3 (-s))
  have hfun : (fun x : WilsonOS.Config (1 + 1) => WilsonOS.tensor ![u, v] fun i =>
      (swapMat μ)⁻¹.mulVec (x i - Pi.single 3 (-s))) =
      WilsonOS.reflectedProduct (WilsonOS.tensor ![g]) (WilsonOS.tensor ![h]) := by
    funext x
    simp only [tensor_pair, swapMat_inv_mulVec_sub, WilsonOS.reflectedProduct,
      WilsonOS.reflectConj, tensor_single, Complex.conj_ofReal]
    rw [hgdef, hhdef]
    change ((u (moveTo μ s (x 0)) : ℝ) : ℂ) * ((v (moveTo μ s (x 1)) : ℝ) : ℂ) =
      ((u (moveTo μ s (WilsonOS.reflect (WilsonOS.reflect (x 0)))) : ℝ) : ℂ) *
        ((v (moveTo μ s (x 1)) : ℝ) : ℂ)
    rw [reflect_reflect]
  rw [hfun] at hE
  refine ⟨g, h, separated_single hgB, fun i => ?_, separated_single hhB, fun i => ?_, hE.symm⟩
  · fin_cases i
    exact hg'
  · fin_cases i
    exact hh'

/-! ## Part 5. A vector orthogonal to the vacuum -/

/-- **`NV5`. THE DATUM IS NOT THE VACUUM ALONE.**  FROM the Euclidean axioms, vanishing one-point
functions and one separated pair with a positive two-point function: a vector of the datum that
is orthogonal to the vacuum and has positive norm. -/
theorem exists_orthogonal_vector (hS : WilsonOS.EuclideanAxioms S)
    (h1 : ∀ f : Fin 1 → Point → ℝ, Separated f → S 1 (WilsonOS.tensor f) = 0)
    (h2 : ∃ f : Fin 2 → Point → ℝ, Separated f ∧ 0 < (S 2 (WilsonOS.tensor f)).re) :
    ∃ x : Vec, formVec hS x vac = 0 ∧ 0 < formVec hS x x := by
  obtain ⟨f, hsep, hpos⟩ := h2
  have hf : f = ![f 0, f 1] := by
    funext i
    fin_cases i <;> rfl
  have hu : Bump (f 0) := hsep.1 0
  have hv : Bump (f 1) := hsep.1 1
  have hdisj : Disjoint (tsupport (f 0)) (tsupport (f 1)) := hsep.2 (by decide)
  obtain ⟨r, hr, hdist⟩ := Metric.exists_pos_forall_lt_edist hu.2 (isClosed_tsupport _) hdisj
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hη : (0 : ℝ) < (r : ℝ) / 4 := by positivity
  obtain ⟨t₀, w₀, hw₀, ht₀, hsum₀⟩ := exists_small_pieces hu hη
  obtain ⟨t₁, w₁, hw₁, ht₁, hsum₁⟩ := exists_small_pieces hv hη
  have hpd : ∀ (a : t₀) (b : t₁), Disjoint (tsupport (w₀ a)) (tsupport (w₁ b)) :=
    fun a b => hdisj.mono (hw₀ a).2.2 (hw₁ b).2.2
  have e : WilsonOS.tensor f = WilsonOS.tensor ![∑ c : t₀, w₀ c, ∑ c : t₁, w₁ c] := by
    rw [← hsum₀, ← hsum₁, ← hf]
  have hS2 : S 2 (WilsonOS.tensor f) =
      ∑ p ∈ (Finset.univ : Finset t₀) ×ˢ (Finset.univ : Finset t₁),
        S 2 (WilsonOS.tensor ![w₀ p.1, w₁ p.2]) := by
    rw [e]
    exact S2_sum hS _ _ w₀ w₁ (fun a _ => (hw₀ a).1) (fun b _ => (hw₁ b).1)
      (fun a _ b _ => hpd a b)
  have hre : 0 < ∑ p ∈ (Finset.univ : Finset t₀) ×ˢ (Finset.univ : Finset t₁),
      (S 2 (WilsonOS.tensor ![w₀ p.1, w₁ p.2])).re := by
    rw [← Complex.re_sum, ← hS2]
    exact hpos
  obtain ⟨⟨a, b⟩, -, hab⟩ := Finset.exists_ne_zero_of_sum_ne_zero hre.ne'
  have hab' : (S 2 (WilsonOS.tensor ![w₀ a, w₁ b])).re ≠ 0 := hab
  have hd := hdist _ (ht₀ a a.2) _ (ht₁ b b.2)
  have hd' : (r : ℝ) < dist (a : Point) (b : Point) := by
    rw [edist_nndist, ENNReal.coe_lt_coe] at hd
    exact_mod_cast hd
  have hex : ∃ μ : Fin 4, (r : ℝ) < dist ((a : Point) μ) ((b : Point) μ) := by
    by_contra hcon
    have hall : ∀ μ : Fin 4, dist ((a : Point) μ) ((b : Point) μ) ≤ (r : ℝ) :=
      fun μ => not_lt.mp fun hlt => hcon ⟨μ, hlt⟩
    exact absurd ((dist_pi_le_iff hr'.le).mpr hall) (not_le.mpr hd')
  obtain ⟨μ, hμ⟩ := hex
  rw [Real.dist_eq] at hμ
  have hxa : ∀ x ∈ tsupport (w₀ a), |x μ - (a : Point) μ| < (r : ℝ) / 4 := by
    intro x hx
    have h3 : dist x (a : Point) < (r : ℝ) / 4 := Metric.mem_ball.mp ((hw₀ a).2.1 hx)
    have h4 := dist_le_pi_dist x (a : Point) μ
    rw [Real.dist_eq] at h4
    linarith
  have hyb : ∀ y ∈ tsupport (w₁ b), |y μ - (b : Point) μ| < (r : ℝ) / 4 := by
    intro y hy
    have h3 : dist y (b : Point) < (r : ℝ) / 4 := Metric.mem_ball.mp ((hw₁ b).2.1 hy)
    have h4 := dist_le_pi_dist y (b : Point) μ
    rw [Real.dist_eq] at h4
    linarith
  have key : ∃ (g h : Point → ℝ) (_ : Separated ![g])
      (_ : ∀ i, tsupport (![g] i) ⊆ {y : Point | 0 < y 3}) (_ : Separated ![h])
      (_ : ∀ i, tsupport (![h] i) ⊆ {y : Point | 0 < y 3}),
      (S (1 + 1) (WilsonOS.reflectedProduct (WilsonOS.tensor ![g])
        (WilsonOS.tensor ![h]))).re ≠ 0 := by
    rcases lt_or_ge ((a : Point) μ) ((b : Point) μ) with hlt | hge
    · have habs : |(a : Point) μ - (b : Point) μ| = (b : Point) μ - (a : Point) μ := by
        rw [abs_of_neg (by linarith)]
        ring
      rw [habs] at hμ
      obtain ⟨g, h, hg, hg', hh, hh', he⟩ := exists_reflected_form hS (hw₀ a).1 (hw₁ b).1
        (μ := μ) (s := ((a : Point) μ + (b : Point) μ) / 2)
        (fun x hx => by
          have h5 := abs_lt.mp (hxa x hx)
          linarith [h5.2])
        (fun y hy => by
          have h5 := abs_lt.mp (hyb y hy)
          linarith [h5.1])
      exact ⟨g, h, hg, hg', hh, hh', by rw [← he]; exact hab'⟩
    · have habs : |(a : Point) μ - (b : Point) μ| = (a : Point) μ - (b : Point) μ :=
        abs_of_nonneg (by linarith)
      rw [habs] at hμ
      obtain ⟨g, h, hg, hg', hh, hh', he⟩ := exists_reflected_form hS (hw₁ b).1 (hw₀ a).1
        (μ := μ) (s := ((a : Point) μ + (b : Point) μ) / 2)
        (fun y hy => by
          have h5 := abs_lt.mp (hyb y hy)
          linarith [h5.2])
        (fun x hx => by
          have h5 := abs_lt.mp (hxa x hx)
          linarith [h5.1])
      refine ⟨g, h, hg, hg', hh, hh', ?_⟩
      rw [← he, ← S2_swap hS (separated_pair (hw₀ a).1 (hw₁ b).1 (hpd a b))]
      exact hab'
  obtain ⟨g, h, hg, hg', hh, hh', hne⟩ := key
  have hform : formVec hS (gen ![g] hg hg') (gen ![h] hh hh') ≠ 0 := by
    rw [formVec_gen]
    exact hne
  refine ⟨gen ![h] hh hh', ?_, ?_⟩
  · rw [formVec_gen_vac, h1 _ hh, Complex.zero_re]
  · have hcs := formVec_cs hS (gen ![g] hg hg') (gen ![h] hh hh')
    have h0 := formVec_nonneg hS (gen ![h] hh hh')
    have hsq : 0 < formVec hS (gen ![g] hg hg') (gen ![h] hh hh') ^ 2 := by positivity
    rcases h0.lt_or_eq with hpos' | hzero
    · exact hpos'
    · rw [← hzero, mul_zero] at hcs
      linarith

/-- **`NV6`.** A vector of the completed Hilbert space of the datum that is orthogonal to the
vacuum and is not zero. -/
theorem exists_hilbert_vector (hS : WilsonOS.EuclideanAxioms S)
    (h1 : ∀ f : Fin 1 → Point → ℝ, Separated f → S 1 (WilsonOS.tensor f) = 0)
    (h2 : ∃ f : Fin 2 → Point → ℝ, Separated f ∧ 0 < (S 2 (WilsonOS.tensor f)).re) :
    ∃ ψ : OSHilbert (outsideOSData hS),
      inner ℝ (osVacuum (outsideOSData hS)) ψ = 0 ∧ ψ ≠ 0 := by
  obtain ⟨x, hx0, hxx⟩ := exists_orthogonal_vector hS h1 h2
  refine ⟨osEmbed (outsideOSData hS) x, ?_, ?_⟩
  · unfold osVacuum
    rw [osEmbed_inner, (outsideOSData hS).S_symm]
    exact hx0
  · intro h0
    have hn := osEmbed_norm_sq (outsideOSData hS) x
    rw [h0, norm_zero] at hn
    have hz : formVec hS x x = 0 := by
      have h3 : (outsideOSData hS).S x x = 0 := by
        rw [← hn]
        ring
      exact h3
    linarith

/-- **`NV6`, on the limit.** The datum of the limit of the outside statement has a vector
orthogonal to the vacuum that is not zero. -/
theorem nontrivial_of_outsideLimitData {L M : ℕ+} {g₀ : ℝ} {K m : ℕ → ℕ+} {v : ℕ → ℕ → ℕ+}
    (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S)
    (hS : WilsonOS.EuclideanAxioms S) :
    ∃ ψ : OSHilbert (outsideOSData hS),
      inner ℝ (osVacuum (outsideOSData hS)) ψ = 0 ∧ ψ ≠ 0 := by
  have hD' := hD
  obtain ⟨-, -, -, -, -, -, -, -, h2, -⟩ := hD'
  exact exists_hilbert_vector hS (fun f hf => onePoint_eq_zero hD hf) h2

/-- **`NV7`. THE JOINT STATEMENT WITH A STATE ABOVE THE VACUUM.**  FROM the outside statement of
the continuum limit of SU(2) and cold boxes of bounded physical side along the couplings of every
one of its sequences of cutoffs: the limit has every clause of the outside statement, its datum
has the mass gap `log 2 / (64 ℓ)`, and there is a state orthogonal to the vacuum, not zero, whose
norm under the semigroup is at most `exp(-(log 2 / (64 ℓ)) t)` times its norm. -/
theorem outside_limit_with_nonvacuous_mass_gap (hOut : ContinuumLimitFor (specialUnitary 2))
    (hCold : ∀ (L M : ℕ+) (g₀ : ℝ) (K : ℕ → ℕ+), StrictMono K →
      (∀ j, IsLeast (couplingsAt (specialUnitary 2) L M (K j) g₀)
        (bareCoupling (specialUnitary 2) L M (K j) g₀)) →
      ∃ ℓ : ℝ, 0 < ℓ ∧ ColdAlong L M g₀ K ℓ) :
    ∃ L₀ : ℕ, ∀ L : ℕ+, Odd (L:ℕ) → L₀ ≤ (L:ℕ) →
      ∃ (M : ℕ+) (δ : ℝ), 8 ≤ physicalSide L M ∧ 0 < δ ∧
        ∀ g₀ ∈ Set.Ioo (0:ℝ) δ, ∃ (K m : ℕ → ℕ+) (v : ℕ → ℕ → ℕ+) (S : WilsonOS.Family),
          OutsideLimitData (specialUnitary 2) L M g₀ K m v S ∧
            ∃ (hS : WilsonOS.EuclideanAxioms S) (ℓ : ℝ), 0 < ℓ ∧
              OSHasMassGap (outsideOSData hS) (Real.log 2 / (64 * ℓ)) ∧
              ∃ ψ : OSHilbert (outsideOSData hS),
                inner ℝ (osVacuum (outsideOSData hS)) ψ = 0 ∧ ψ ≠ 0 ∧
                ∀ t : ℝ, 0 ≤ t → ‖osSemigroup (outsideOSData hS) t ψ‖ ≤
                  Real.exp (-(Real.log 2 / (64 * ℓ)) * t) * ‖ψ‖ := by
  obtain ⟨L₀, h⟩ := outside_limit_with_mass_gap hOut hCold
  refine ⟨L₀, fun L ho hL => ?_⟩
  obtain ⟨M, δ, h8, hδ, hmain⟩ := h L ho hL
  refine ⟨M, δ, h8, hδ, fun g₀ hg₀ => ?_⟩
  obtain ⟨K, m, v, S, hD, hS, ℓ, hℓ, -, hgap⟩ := hmain g₀ hg₀
  obtain ⟨ψ, hψ0, hψne⟩ := nontrivial_of_outsideLimitData hD hS
  have hgap' := hgap
  obtain ⟨-, hdecay, -⟩ := hgap'
  exact ⟨K, m, v, S, hD, hS, ℓ, hℓ, hgap, ψ, hψ0, hψne, fun t ht => (hdecay ht ψ hψ0).1⟩

/-- **`NV8`. THE WHOLE BRIDGE IN ONE STATEMENT.**  FROM the outside statement of the continuum
limit of SU(2) and cold boxes of bounded physical side along the couplings of every one of its
sequences of cutoffs: cold boxes of SU(2) at unbounded couplings; and for every admitted `L` and
`g₀` one limit `S` with every clause of the outside statement, the gap along the time axis, the
mass gap of its Osterwalder–Schrader datum, a state orthogonal to the vacuum that is not zero and
decays at the rate of the gap, and exponential clustering between every two tensors carried by
positive times at every real time. -/
theorem outside_bridge (hOut : ContinuumLimitFor (specialUnitary 2))
    (hCold : ∀ (L M : ℕ+) (g₀ : ℝ) (K : ℕ → ℕ+), StrictMono K →
      (∀ j, IsLeast (couplingsAt (specialUnitary 2) L M (K j) g₀)
        (bareCoupling (specialUnitary 2) L M (K j) g₀)) →
      ∃ ℓ : ℝ, 0 < ℓ ∧ ColdAlong L M g₀ K ℓ) :
    UnboundedCold
        (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) ∧
    ∃ L₀ : ℕ, ∀ L : ℕ+, Odd (L:ℕ) → L₀ ≤ (L:ℕ) →
      ∃ (M : ℕ+) (δ : ℝ), 8 ≤ physicalSide L M ∧ 0 < δ ∧
        ∀ g₀ ∈ Set.Ioo (0:ℝ) δ, ∃ (K m : ℕ → ℕ+) (v : ℕ → ℕ → ℕ+) (S : WilsonOS.Family),
          OutsideLimitData (specialUnitary 2) L M g₀ K m v S ∧
            ∃ (hS : WilsonOS.EuclideanAxioms S) (ℓ : ℝ), 0 < ℓ ∧
              GapAlongTimeAxis S ℓ ∧
              OSHasMassGap (outsideOSData hS) (Real.log 2 / (64 * ℓ)) ∧
              (∃ ψ : OSHilbert (outsideOSData hS),
                inner ℝ (osVacuum (outsideOSData hS)) ψ = 0 ∧ ψ ≠ 0 ∧
                ∀ t : ℝ, 0 ≤ t → ‖osSemigroup (outsideOSData hS) t ψ‖ ≤
                  Real.exp (-(Real.log 2 / (64 * ℓ)) * t) * ‖ψ‖) ∧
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
  refine ⟨unboundedCold_of_outside_statement hOut hCold, ?_⟩
  obtain ⟨L₀, h⟩ := outside_limit_with_mass_gap hOut hCold
  refine ⟨L₀, fun L ho hL => ?_⟩
  obtain ⟨M, δ, h8, hδ, hmain⟩ := h L ho hL
  refine ⟨M, δ, h8, hδ, fun g₀ hg₀ => ?_⟩
  obtain ⟨K, m, v, S, hD, hS, ℓ, hℓ, hgapT, hgap⟩ := hmain g₀ hg₀
  obtain ⟨ψ, hψ0, hψne⟩ := nontrivial_of_outsideLimitData hD hS
  have hgap' := hgap
  obtain ⟨-, hdecay, -⟩ := hgap'
  exact ⟨K, m, v, S, hD, hS, ℓ, hℓ, hgapT, hgap,
    ⟨ψ, hψ0, hψne, fun t ht => (hdecay ht ψ hψ0).1⟩,
    fun n k f g hf hf' hg hg' t ht => schwinger_cluster hS hℓ hgapT hf hf' hg hg' ht⟩

/-- **`NV9`. THE WHOLE BRIDGE FROM THE PREMISE ON THE TORI OF THE OUTSIDE STATEMENT.**  The
statement of `NV8`, FROM the outside statement of the continuum limit of SU(2) and, for every one
of its sequences of cutoffs, one physical side `2 L ^ m₀` whose torus is cold along the couplings
of the cutoffs. -/
theorem outside_bridge_of_cold_tori (hOut : ContinuumLimitFor (specialUnitary 2))
    (hT : ∀ (L M : ℕ+) (g₀ : ℝ) (K : ℕ → ℕ+), StrictMono K →
      (∀ j, IsLeast (couplingsAt (specialUnitary 2) L M (K j) g₀)
        (bareCoupling (specialUnitary 2) L M (K j) g₀)) →
      ∃ m₀ : ℕ, ColdTorus L M g₀ K m₀) :
    UnboundedCold
        (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) ∧
    ∃ L₀ : ℕ, ∀ L : ℕ+, Odd (L:ℕ) → L₀ ≤ (L:ℕ) →
      ∃ (M : ℕ+) (δ : ℝ), 8 ≤ physicalSide L M ∧ 0 < δ ∧
        ∀ g₀ ∈ Set.Ioo (0:ℝ) δ, ∃ (K m : ℕ → ℕ+) (v : ℕ → ℕ → ℕ+) (S : WilsonOS.Family),
          OutsideLimitData (specialUnitary 2) L M g₀ K m v S ∧
            ∃ (hS : WilsonOS.EuclideanAxioms S) (ℓ : ℝ), 0 < ℓ ∧
              GapAlongTimeAxis S ℓ ∧
              OSHasMassGap (outsideOSData hS) (Real.log 2 / (64 * ℓ)) ∧
              (∃ ψ : OSHilbert (outsideOSData hS),
                inner ℝ (osVacuum (outsideOSData hS)) ψ = 0 ∧ ψ ≠ 0 ∧
                ∀ t : ℝ, 0 ≤ t → ‖osSemigroup (outsideOSData hS) t ψ‖ ≤
                  Real.exp (-(Real.log 2 / (64 * ℓ)) * t) * ‖ψ‖) ∧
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
                        (WilsonOS.tensor g))).re - (S k (WilsonOS.tensor g)).re ^ 2)) :=
  outside_bridge hOut (coldAlong_premise_of_coldTorus_premise hT)

/-- **`NV10`. THE BRIDGE FOR ONE LIMIT, FROM AN ANCHOR THAT RECURS.**  FROM the clauses of the
outside statement for one limit `S` along the cutoffs `K`, and one physical side `2 L ^ m₀` whose
torus is cold at infinitely many of the cutoffs: the same `S` has the gap along the time axis at
`ℓ = 2 L ^ m₀`, its Osterwalder–Schrader datum has the mass gap `log 2 / (64 ℓ)`, there is a
state orthogonal to the vacuum that is not zero and decays at that rate, and `S` clusters
exponentially at that rate between every two tensors carried by positive times. -/
theorem bridge_of_frequentlyColdTorus {L M : ℕ+} {g₀ : ℝ} {K m : ℕ → ℕ+} {v : ℕ → ℕ → ℕ+}
    (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S) {m₀ : ℕ}
    (hF : FrequentlyColdTorus L M g₀ K m₀) :
    ∃ hS : WilsonOS.EuclideanAxioms S,
      GapAlongTimeAxis S (physicalSide L m₀) ∧
      OSHasMassGap (outsideOSData hS) (Real.log 2 / (64 * physicalSide L m₀)) ∧
      (∃ ψ : OSHilbert (outsideOSData hS),
        inner ℝ (osVacuum (outsideOSData hS)) ψ = 0 ∧ ψ ≠ 0 ∧
        ∀ t : ℝ, 0 ≤ t → ‖osSemigroup (outsideOSData hS) t ψ‖ ≤
          Real.exp (-(Real.log 2 / (64 * physicalSide L m₀)) * t) * ‖ψ‖) ∧
      ∀ (n k : ℕ) (f : Fin n → Point → ℝ) (g : Fin k → Point → ℝ), Separated f →
        (∀ i, tsupport (f i) ⊆ {y : Point | 0 < y 3}) → Separated g →
        (∀ i, tsupport (g i) ⊆ {y : Point | 0 < y 3}) → ∀ t : ℝ, 0 ≤ t →
        |(S (n + k) (WilsonOS.reflectedProduct (WilsonOS.tensor f)
              (WilsonOS.translate (Pi.single 3 t) (WilsonOS.tensor g)))).re -
            (S n (WilsonOS.tensor f)).re * (S k (WilsonOS.tensor g)).re| ≤
          Real.exp (-(Real.log 2 / (64 * physicalSide L m₀)) * t) *
            (Real.sqrt ((S (n + n) (WilsonOS.reflectedProduct (WilsonOS.tensor f)
                (WilsonOS.tensor f))).re - (S n (WilsonOS.tensor f)).re ^ 2) *
              Real.sqrt ((S (k + k) (WilsonOS.reflectedProduct (WilsonOS.tensor g)
                (WilsonOS.tensor g))).re - (S k (WilsonOS.tensor g)).re ^ 2)) := by
  obtain ⟨φ, hφ, hcold⟩ := exists_cold_subsequence hF
  have hD' := outsideLimitData_subseq hD hφ
  have hℓ : 0 < physicalSide L m₀ := by
    unfold physicalSide
    positivity
  have hgap0 := gap_of_outsideLimitData L M g₀ (fun i => K (φ i)) (fun i => m (φ i))
    (fun i => v (φ i)) S hD' hℓ (coldAlong_of_coldTorus hcold)
  have hD'' := hD
  obtain ⟨-, -, -, -, -, -, hS, -⟩ := hD''
  have hgapT := gapAlongTimeAxis_of_gapAlongAxisZero hS hgap0
  have hgap := outsideOSData_hasMassGap hS hℓ hgapT
  obtain ⟨ψ, hψ0, hψne⟩ := nontrivial_of_outsideLimitData hD hS
  have hgap' := hgap
  obtain ⟨-, hdecay, -⟩ := hgap'
  exact ⟨hS, hgapT, hgap, ⟨ψ, hψ0, hψne, fun t ht => (hdecay ht ψ hψ0).1⟩,
    fun n k f g hf hf' hg hg' t ht => schwinger_cluster hS hℓ hgapT hf hf' hg hg' ht⟩

/-- **`NV11`. THE BRIDGE FROM THE TWO STATEMENTS.**  FROM the clauses of the outside statement
for one limit `S` with `2 ≤ L`, a cold scale `Φ` of the library's SU(2) above some coupling, and
the tuned couplings within it at infinitely many cutoffs: for some `m₀` the same `S` has the gap
along the time axis at `ℓ = 2 L ^ m₀`, its Osterwalder–Schrader datum has the mass gap
`log 2 / (64 ℓ)`, and there is a state orthogonal to the vacuum that is not zero and decays at
that rate. -/
theorem bridge_of_coldScale {L M : ℕ+} {g₀ : ℝ} {K m : ℕ → ℕ+} {v : ℕ → ℕ → ℕ+}
    (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S) (hL : 2 ≤ (L : ℕ))
    {Φ : ℝ → ℝ} {β₀ C : ℝ} (hscale : ColdScale Φ β₀) (htuned : TunedWithin Φ L M g₀ K C) :
    ∃ (m₀ : ℕ) (hS : WilsonOS.EuclideanAxioms S),
      GapAlongTimeAxis S (physicalSide L m₀) ∧
      OSHasMassGap (outsideOSData hS) (Real.log 2 / (64 * physicalSide L m₀)) ∧
      ∃ ψ : OSHilbert (outsideOSData hS),
        inner ℝ (osVacuum (outsideOSData hS)) ψ = 0 ∧ ψ ≠ 0 ∧
        ∀ t : ℝ, 0 ≤ t → ‖osSemigroup (outsideOSData hS) t ψ‖ ≤
          Real.exp (-(Real.log 2 / (64 * physicalSide L m₀)) * t) * ‖ψ‖ := by
  obtain ⟨m₀, hF⟩ := exists_frequentlyColdTorus_of_coldScale hD hL hscale htuned
  obtain ⟨hS, hgapT, hgap, hψ, -⟩ := bridge_of_frequentlyColdTorus hD hF
  exact ⟨m₀, hS, hgapT, hgap, hψ⟩

end

end Aperanton.OutsideNonTrivial
