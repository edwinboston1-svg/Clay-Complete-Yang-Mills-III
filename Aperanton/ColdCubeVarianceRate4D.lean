/-
  Aperanton/ColdCubeVarianceRate4D.lean -- ONE COLD BOX GIVES THE VARIANCE CLUSTER INEQUALITY AT A
  RATE THAT DOES NOT DEPEND ON THE TORUS.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 53 (staked at 82ecb5195f, before any code and before any run).  The lattice half of (T),
  fourth module: the bridge between the cold boxes of `coldCouplings` and the cluster inequality of
  `WordVarianceCluster4D`.

  WHAT WAS READ IN THE KERNEL.  The hypothesis of `wilson_slab_variance_cluster` (WV5) is
  `exactAxis0Defect G R β N Ms < log 2` with `Ms` the WHOLE slice of the torus on which it is read.
  On the cubic torus of side `2M` that defect is the swap defect at the side `M`, half the torus,
  and the decay of WV5 is `η_M ^ (h / M)`, `η_M = exp (swapDefect4D β M) - 1`.  With `η_M` bounded by a
  constant the rate falls like the inverse of the torus.  The kernel holds the doubling law of the
  swap defect (`interfaceICrit_swapDefect4D_char`) and its chain (`Psychrotes.dyadic_decay`):
  `68 A(β, 2^k N₀) ≤ (17/20)^(2^k)` from one cold box.  No module joined the chain to a cluster
  theorem.

  WHAT IS PROVED, for a compact group with the tree's instances, a continuous unitary
  representation `R` of dimension `d`, `A = swapDefect4D G (charPlaq G R)`:
   CR1.  `swapDefect4D_eq_exactAxis0Defect_cubeRep`: `A β N = exactAxis0Defect G R β N (2N, 2N, 2N)`
         at `0 ≤ β`.  (The statement of `InfiniteVolumeCoherent4D` for a carrier, for a
         representation.)
   CR2.  `coldCube_defect_le`: `A β N₀ ≤ 1/80` gives, at every `k`, `0 ≤ A β (2^k N₀) ≤ 1/80` and
         `exp (A β (2^k N₀)) - 1 ≤ (17/20)^(2^k)`.
   CR3.  `rpow_rate_le`: `0 ≤ η ≤ (17/20)^(2^k)`, `0 < N₀`, `0 ≤ x` give
         `η ^ (x / (2^k N₀)) ≤ (17/20) ^ (x / N₀)`.
   CR4.  `coldCube_slab_variance_cluster`: one cold box `N₀` at `β ≥ 0`, `M = 2^k N₀`; on the torus
         `cons4 (2M) (2M, 2M, 2M)`, for a finite combination of slabs of one width `w` with
         plaquettes of both kinds, gaps `g, h, g'` with `2 (w + 1) + g + h + g' = 2M`, `M ≤ g' + 1`:
           `|pairE (g + h) g' - meanE ^ 2| ≤
              (17/20) ^ (h / N₀) * max (pairE g (g' + h) - meanE ^ 2) 0 +
              12 (∑ |a_i| slabC_i) ^ 2 (17/20) ^ (2^k)`.
         The rate `log (20/17) / N₀` is the cold side's, whatever the torus.

  The tools are WV5 and the doubling chain: `W = 0`; what is claimed is the join.

  WHAT IS NOT PROVED.  That any coupling of a schedule is cold ((UNB), the blueprint's B.1 and
  B.2).  The sign of `pairE g (g' + h) - meanE ^ 2` (hence the positive part).  The reading of CR4 on
  functions of the configuration, the forms of the cube field, the step from the site lag 1 to
  the site lag 0, `MeshContraction`; (V); `hoffB`, `hrot`, `hUrsell4_lb`.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.WordVarianceCluster4D
import Aperanton.ColdSetStructure4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.ColdCubeVarianceRate4D

open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D Aperanton.WeightedGramBlocks
open Aperanton.WeightedSliceTrace4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WordVarianceCluster4D

noncomputable section

/-! ## Part 1. Three facts of real numbers -/

/-- On `[0, 1/80]`: `exp A - 1 ≤ 68 A`. -/
lemma exp_sub_one_le_bar {A : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ 1 / 80) : Real.exp A - 1 ≤ 68 * A := by
  have hpos := Real.exp_pos A
  have h := Real.add_one_le_exp (-A)
  have hexp : Real.exp A * Real.exp (-A) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : Real.exp A * (-A + 1) ≤ 1 := by
    calc Real.exp A * (-A + 1) ≤ Real.exp A * Real.exp (-A) :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = 1 := hexp
  have hEA : Real.exp A * A ≤ Real.exp A * (1 / 80) := mul_le_mul_of_nonneg_left h1 hpos.le
  have hE : Real.exp A ≤ 80 / 79 := by nlinarith
  have hEA2 : Real.exp A * A ≤ 80 / 79 * A := mul_le_mul_of_nonneg_right hE h0
  nlinarith

/-- A defect at the bar is under `log 2`. -/
lemma lt_log_two_of_le_bar {A : ℝ} (h : A ≤ 1 / 80) : A < Real.log 2 := by
  have := Real.log_two_gt_d9
  linarith

/-- **CR3.** A base under `(17/20)^(2^k)` raised to `x / (2^k N₀)` is under `(17/20)^(x / N₀)`. -/
lemma rpow_rate_le {N₀ : ℕ} (hN₀ : 0 < N₀) (k : ℕ) {M : ℕ} (hM : M = 2 ^ k * N₀) {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ (17 / 20 : ℝ) ^ (2 ^ k)) {x : ℝ} (hx : 0 ≤ x) :
    η ^ (x / (M : ℝ)) ≤ (17 / 20 : ℝ) ^ (x / (N₀ : ℝ)) := by
  subst hM
  have hN₀R : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcast : ((2 ^ k * N₀ : ℕ) : ℝ) = (2 : ℝ) ^ k * (N₀ : ℝ) := by push_cast; ring
  have hexp0 : 0 ≤ x / ((2 ^ k * N₀ : ℕ) : ℝ) := by
    rw [hcast]
    positivity
  calc η ^ (x / ((2 ^ k * N₀ : ℕ) : ℝ))
      ≤ ((17 / 20 : ℝ) ^ (2 ^ k)) ^ (x / ((2 ^ k * N₀ : ℕ) : ℝ)) :=
        Real.rpow_le_rpow hη0 hη hexp0
    _ = (17 / 20 : ℝ) ^ (x / (N₀ : ℝ)) := by
        rw [← Real.rpow_natCast (17 / 20 : ℝ) (2 ^ k),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 17 / 20)]
        congr 1
        rw [hcast]
        push_cast
        field_simp

/-! ## Part 2. The cold cube -/

section Cube

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

lemma boxHalf4D_eq_cons4 (N : ℕ) : boxHalf4D N = cons4 N (fun _ : Fin 3 ↦ 2 * N) := by
  funext μ
  fin_cases μ <;> rfl

lemma boxFull4D_eq_cons4 (N : ℕ) : boxFull4D N = cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N) := by
  funext μ
  fin_cases μ <;> rfl

omit [T2Space G] [SecondCountableTopology G] in
/-- **CR1.** On the cube the swap defect is the defect of the axis `0` over the slice `(2N)³`. -/
theorem swapDefect4D_eq_exactAxis0Defect_cubeRep {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] :
    swapDefect4D G (charPlaq G R) β N = exactAxis0Defect G R β N (fun _ : Fin 3 ↦ 2 * N) := by
  have hN : 0 < N := NeZero.pos N
  have hN2 : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  have e1 := wilsonPartition4D_congr_sides G (s := charPlaq G R) (β := β) (boxHalf4D_eq_cons4 N)
  have e2 := wilsonPartition4D_congr_sides G (s := charPlaq G R) (β := β) (boxFull4D_eq_cons4 N)
  unfold swapDefect4D exactAxis0Defect
  rw [dite_eq_left hN, max_eq_left hβ, e1, e2]

/-- **CR2.** One cold box: along its doublings the defect stays under the bar and the excited
weight is under `(17/20)^(2^k)`. -/
theorem coldCube_defect_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} {N₀ : ℕ}
    (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ) :
    0 ≤ swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) ∧
      swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) ≤ 1 / 80 ∧
      Real.exp (swapDefect4D G (charPlaq G R) β (2 ^ k * N₀)) - 1 ≤ (17 / 20 : ℝ) ^ (2 ^ k) := by
  have IC : InterfaceICrit (swapDefect4D G (charPlaq G R)) := interfaceICrit_swapDefect4D_char G R
  have h0 := IC.hA_nonneg β (2 ^ k * N₀)
  have hd := Aperanton.Psychrotes.dyadic_decay IC hcold k
  have hpow : (17 / 20 : ℝ) ^ (2 ^ k) ≤ 17 / 20 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (pow_ne_zero k two_ne_zero)
  have hle : swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) ≤ 1 / 80 := by linarith
  refine ⟨h0, hle, ?_⟩
  have h68 := exp_sub_one_le_bar h0 hle
  linarith

/-- **CR4. ONE COLD BOX, EVERY DYADIC TORUS, ONE RATE.**  The variance form of the cluster bound
on the torus of side `2^(k+1) N₀`, its decay at the rate of the cold side `N₀`. -/
theorem coldCube_slab_variance_cluster {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀)
    {ι : Type*} [Fintype ι]
    (sl : ι → SlabTail (fun _ : Fin 3 ↦ 2 * M) × (Plaquette3D (fun _ : Fin 3 ↦ 2 * M) → ℕ))
    (a : ι → ℝ) (w : ℕ) (hw : ∀ i, (sl i).1.length = w) (g h g' : ℕ)
    (hL : 2 * (w + 1) + g + h + g' = 2 * M) (hg' : M ≤ g' + 1) :
    |pairE G R β (2 * M) (fun _ : Fin 3 ↦ 2 * M) sl a (g + h) g' -
        meanE G R β (2 * M) (fun _ : Fin 3 ↦ 2 * M) sl a (w + 1 + g + h + g') ^ 2| ≤
      (17 / 20 : ℝ) ^ ((h : ℝ) / (N₀ : ℝ)) *
          max (pairE G R β (2 * M) (fun _ : Fin 3 ↦ 2 * M) sl a g (g' + h) -
            meanE G R β (2 * M) (fun _ : Fin 3 ↦ 2 * M) sl a (w + 1 + g + h + g') ^ 2) 0 +
        12 * (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) := by
  obtain ⟨hA0, hA80, hAexp⟩ := coldCube_defect_le G R hcold k
  have hdef : exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M) =
      swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) := by
    rw [← swapDefect4D_eq_exactAxis0Defect_cubeRep G R hβ M, hM]
  have hA : exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M) < Real.log 2 := by
    rw [hdef]
    exact lt_log_two_of_le_bar hA80
  have hmain := wilson_slab_variance_cluster G R hβ (fun _ : Fin 3 ↦ 2 * M) M (2 * M) hA sl a w
    hw g h g' hL hg'
  have hη0 : 0 ≤ Real.exp (exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M)) - 1 := by
    rw [hdef]
    linarith [Real.add_one_le_exp (swapDefect4D G (charPlaq G R) β (2 ^ k * N₀))]
  have hηρ : Real.exp (exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M)) - 1 ≤
      (17 / 20 : ℝ) ^ (2 ^ k) := by
    rw [hdef]
    exact hAexp
  set η : ℝ := Real.exp (exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M)) - 1 with hη
  set V : ℝ := pairE G R β (2 * M) (fun _ : Fin 3 ↦ 2 * M) sl a g (g' + h) -
    meanE G R β (2 * M) (fun _ : Fin 3 ↦ 2 * M) sl a (w + 1 + g + h + g') ^ 2 with hV
  have hρ1 : (17 / 20 : ℝ) ^ (2 ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hη1 : η ≤ 1 := le_trans hηρ hρ1
  have hrate : η ^ ((h : ℝ) / (M : ℝ)) ≤ (17 / 20 : ℝ) ^ ((h : ℝ) / (N₀ : ℝ)) :=
    rpow_rate_le hN₀ k hM hη0 hηρ (Nat.cast_nonneg h)
  have hpow0 : 0 ≤ η ^ ((h : ℝ) / (M : ℝ)) := Real.rpow_nonneg hη0 _
  have hterm1 : η ^ ((h : ℝ) / (M : ℝ)) * V ≤ (17 / 20 : ℝ) ^ ((h : ℝ) / (N₀ : ℝ)) * max V 0 :=
    calc η ^ ((h : ℝ) / (M : ℝ)) * V ≤ η ^ ((h : ℝ) / (M : ℝ)) * max V 0 :=
          mul_le_mul_of_nonneg_left (le_max_left V 0) hpow0
      _ ≤ (17 / 20 : ℝ) ^ ((h : ℝ) / (N₀ : ℝ)) * max V 0 :=
          mul_le_mul_of_nonneg_right hrate (le_max_right V 0)
  have hq1 : 1 ≤ (g' + 1) / M := (Nat.le_div_iff_mul_le (NeZero.pos M)).mpr (by omega)
  have hpow_le : η ^ ((g' + 1) / M) ≤ η := by
    calc η ^ ((g' + 1) / M) ≤ η ^ 1 := pow_le_pow_of_le_one hη0 hη1 hq1
      _ = η := pow_one η
  have hC0 : 0 ≤ 12 * (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) ^ 2 := by positivity
  have hterm2 : 12 * (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) ^ 2 * η ^ ((g' + 1) / M) ≤
      12 * (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) :=
    mul_le_mul_of_nonneg_left (le_trans hpow_le hηρ) hC0
  linarith

end Cube

end

end Aperanton.ColdCubeVarianceRate4D
