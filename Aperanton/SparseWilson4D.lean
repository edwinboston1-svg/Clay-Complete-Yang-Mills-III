/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D
import Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
import Aperanton.DefectSlopeLocalShift4D
import Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D
import Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
import Aperanton.TwoWallsAtTheWilsonComparison4D
import Aperanton.FiniteWilsonCost
import Aperanton.DefectCurvatureSeamCovariance4D
import Aperanton.SignedTwoLoop

/-!
# Sparse Wilson comparisons on the two-loop ladder

At each coupling the retained event limits the number of rough plaquettes in
every periodic ball. The half and full boxes use the same cutoff. The results
compare unnormalized partition functions and conditional moments.

* `orbit_cost` controls the signed increment integrated over the tilt.
* `wall_iff_sparseStarts` characterizes the Wilson cold route by finite paths.
* `simultaneous_response` controls the log comparison and both coupling
  responses at the same setting.
* `orbit_obstruction` gives simultaneous lower bounds on the retained
  responses at a single point whenever a sufficiently late step fails.

See the preprint, Sections 6.2 and 6.4.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
namespace Aperanton.SparseWilson
noncomputable section

/-! ## 1. Simultaneous sparsity in all metric balls for the Wilson measure on an even torus. -/

section SparseBox

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

def localPlaqs (r : ℕ) (z : Site4D N) : Finset (Plaquette4D N) :=
  (siteInfBall N r z) ×ˢ Finset.univ

def witnesses (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (r k : ℕ) :
    Finset (Finset (Plaquette4D N)) :=
  Finset.univ.biUnion fun z ↦ (localPlaqs (N := N) r z).powersetCard k

lemma witness_size (r k : ℕ) (S : Finset (Plaquette4D N)) (h : S ∈ witnesses N r k) :
    S.card = k := by
  obtain ⟨_,_,hs⟩ := Finset.mem_biUnion.mp h
  exact (Finset.mem_powersetCard.mp hs).2

theorem witness_count (r k : ℕ) :
    (witnesses N r k).card ≤ Fintype.card (Site4D N) * (6 * (2*r+1)^4)^k := by
  classical
  unfold witnesses
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _z : Site4D N, (6 * (2*r+1)^4)^k := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      rw [Finset.card_powersetCard]
      refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ k)
      rw [localPlaqs, Finset.card_product, Finset.card_univ, card_orientedPlanes4D, mul_comm]
      exact Nat.mul_le_mul_left _ (card_siteInfBall_le N r z)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

def sparse (ε : ℝ) (r k : ℕ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Set (Link4D N → G) :=
  (⋃ S ∈ witnesses N r k, roughPlaqAnimalEvent4D F ε S)ᶜ

theorem sparse_iff (ε : ℝ) (r k : ℕ) (U : Link4D N → G) :
    U ∈ sparse F ε r k N ↔ ∀ z : Site4D N,
      ((localPlaqs r z).filter (fun p ↦ ε ≤ (d:ℝ) -
        F.wilsonPlaq (plaquetteHolonomy4D U p))).card < k := by
  classical
  constructor
  · intro hu z
    by_contra! hv
    obtain ⟨S,hs,hk⟩ := Finset.exists_subset_card_eq hv
    have ha (p) (hp : p ∈ S) := Finset.mem_filter.mp (hs hp)
    have hw : S ∈ witnesses N r k := Finset.mem_biUnion.mpr
      ⟨z, Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨fun p hp ↦ (ha p hp).1,hk⟩⟩
    exact hu (Set.mem_iUnion₂.mpr ⟨S,hw,fun p hp ↦ (ha p hp).2⟩)
  · intro h hu
    obtain ⟨S,hw,hr⟩ := Set.mem_iUnion₂.mp hu
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hs,hk⟩ := Finset.mem_powersetCard.mp hz
    apply (not_le.mpr (h z))
    rw [← hk]
    exact Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr ⟨hs hp, hr p hp⟩

lemma rough_meas (ε : ℝ) (S : Finset (Plaquette4D N)) :
    MeasurableSet (roughPlaqAnimalEvent4D F ε S) := by
  have heq : roughPlaqAnimalEvent4D F ε S =
      ⋂ p ∈ (S : Set (Plaquette4D N)),
        {U : Link4D N → G | ε ≤ (d:ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)} := by
    ext U; simp [roughPlaqAnimalEvent4D]
  rw [heq]
  refine (isClosed_biInter fun p _ ↦ ?_).measurableSet
  exact isClosed_le continuous_const
    (continuous_const.sub ((continuous_charPlaq G F.rep).comp (continuous_plaquetteHolonomy4D G p)))

lemma sparse_meas (ε : ℝ) (r k : ℕ) :
    MeasurableSet (sparse F ε r k N) := by
  exact (MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦ rough_meas F ε S).compl

def escape (ε β : ℝ) (r k : ℕ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :=
  ymExpect4D G F.wilsonPlaq β N ((sparse F ε r k N)ᶜ.indicator fun _ ↦ (1:ℝ))

lemma escape_nonneg (ε β : ℝ) (r k : ℕ) :
    0 ≤ escape F ε β r k N := by
  apply div_nonneg _ (wilsonPartition4D_pos G (continuous_charPlaq G F.rep) β N).le
  apply integral_nonneg
  intro U
  exact mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

theorem escape_le (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    {ε β : ℝ} (hε : 0 < ε) (hβ : slrpPeierlsBetaMin d ε 1 ≤ β) (r k : ℕ) :
    escape F ε β r k N ≤
      (Fintype.card (Site4D N) : ℝ) * (6 * (2*(r:ℝ)+1)^4)^k *
        Real.exp (-(ε/48 * β * k)) := by
  classical
  have hb : ((witnesses N r k).card : ℝ) ≤
      (Fintype.card (Site4D N) : ℝ) * (6 * (2*(r:ℝ)+1)^4)^k * 1^k := by
    rw [one_pow, mul_one]
    exact_mod_cast witness_count (N := N) r k
  have hh := peierls_plaqAnimal_and_summedCluster_exp_le_evenBox.2.2.1 F n hN
    hε (le_refl (1:ℝ)) (M_0 := (Fintype.card (Site4D N) : ℝ) * (6 * (2*(r:ℝ)+1)^4)^k)
    (by positivity) hβ (witnesses N r k) hb
    (fun S hS ↦ (witness_size r k S hS).ge)
  refine le_trans ?_ hh
  unfold escape ymExpect4D
  refine div_le_div_of_nonneg_right ?_
    (wilsonPartition4D_pos G (continuous_charPlaq G F.rep) β N).le
  have hw : Integrable (wilsonBoltzmann4D F.wilsonPlaq β) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G
      (continuous_wilsonBoltzmann4D G (continuous_charPlaq G F.rep) β)
  have hi (E : Set (Link4D N → G)) (hE : MeasurableSet E) :
      Integrable (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * E.indicator (fun _ ↦ (1:ℝ)) U)
        (linkHaar4D G N) := by
    have he : (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * E.indicator (fun _ ↦ (1:ℝ)) U) =
        E.indicator (wilsonBoltzmann4D F.wilsonPlaq β) := by
      funext U; by_cases h : U ∈ E <;> simp [h]
    rw [he]
    exact hw.indicator hE
  refine integral_mono (hi _ (sparse_meas F ε r k).compl) ?_ ?_
  · simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun S _ ↦ hi _ (rough_meas F ε S)
  · intro U
    apply mul_le_mul_of_nonneg_left _ (wilsonBoltzmann4D_pos _ _ _).le
    have ht (S : Finset (Plaquette4D N)) :
        0 ≤ (roughPlaqAnimalEvent4D F ε S).indicator (fun _ ↦ (1:ℝ)) U :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    by_cases h : U ∈ (sparse F ε r k N)ᶜ
    · rw [Set.indicator_of_mem h]
      unfold sparse at h
      rw [compl_compl] at h
      obtain ⟨S,hS,hU⟩ := Set.mem_iUnion₂.mp h
      exact (Set.indicator_of_mem hU (fun _ ↦ (1:ℝ))).symm.le.trans
        (Finset.single_le_sum (fun T _ ↦ ht T) hS)
    · rw [Set.indicator_of_notMem h]
      exact Finset.sum_nonneg fun S _ ↦ ht S

end SparseBox

/-! ## 2. Mesoscopic sparsity and the unnormalized Wilson integral. -/

section SparseScale

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

def radius (ε β : ℝ) : ℕ := ⌊Real.exp (ε*β/384)⌋₊

theorem local_count_paid {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) (k : ℕ) :
    (6 * (2 * (radius ε β : ℝ) + 1)^4)^k * Real.exp (-(ε/48 * β * k)) ≤
      486^k * Real.exp (-(ε/96 * β * k)) := by
  let a := ε*β/384
  have he : 1 ≤ Real.exp a := Real.one_le_exp (by unfold a; positivity)
  have hr : (radius ε β : ℝ) ≤ Real.exp a := Nat.floor_le (Real.exp_pos _).le
  have hz : 2 * (radius ε β : ℝ) + 1 ≤ 3 * Real.exp a := by linarith
  have hp := pow_le_pow_left₀ (by positivity) hz 4
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 6)) k)
    (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_pow (3:ℝ) (Real.exp a), ← Real.exp_nat_mul,
    ← mul_assoc, mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 1
  · norm_num
  · congr 1
    unfold a
    push_cast
    ring

def bound (M k : ℕ) (q : ℝ) (j : ℕ) :=
  (2 * (M:ℝ))^4 * 486^k * Real.exp ((j:ℝ)*(-q))

lemma bound_nn (M k : ℕ) (q : ℝ) (j : ℕ) : 0 ≤ bound M k q j := by
  unfold bound
  positivity

theorem bound_summable (M k : ℕ) {q : ℝ} (hq : 0 < q) :
    Summable (bound M k q) :=
  (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hq)).mul_left _

def cap (ε s q : ℝ) : ℕ := ⌈(4 * Real.log 2 + q) * 96 / (ε*s)⌉₊

lemma cap_spec {ε s q : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    4 * Real.log 2 + q ≤ ε/96 * s * (cap ε s q : ℝ) := by
  have h := (div_le_iff₀ (mul_pos hε hs)).mp
    (show (4 * Real.log 2 + q) * 96 / (ε*s) ≤ (cap ε s q : ℝ) from Nat.le_ceil _)
  linarith

lemma volume_paid {M j k : ℕ} {ε s β q : ℝ} (hε : 0 < ε)
    (hk : 4 * Real.log 2 + q ≤ ε / 96 * s * (k : ℝ)) (hβ : s * j ≤ β) :
    ((2 * ((2^j * M : ℕ):ℝ))^4 * 486^k) * Real.exp (-(ε/96 * β * k)) ≤
      bound M k q j := by
  have ha : ((2:ℝ) * ((2^j * M : ℕ):ℝ))^4 * 486^k =
      ((2 * (M:ℝ))^4 * 486^k) * Real.exp (4 * (j:ℝ) * Real.log 2) := by
    rw [mul_assoc (4:ℝ) (j:ℝ), show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    push_cast
    ring
  unfold bound
  rw [ha, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) j)
  have h₂ := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ ε/96 * (k:ℝ))
  linarith

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)


theorem escape_dyadic {j M : ℕ} {s ε β q : ℝ}
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    (hv : Fintype.card (Site4D N) ≤ (2 * (2 ^ j * M)) ^ 4)
    (hε : 0 < ε) (hs : 0 < s) (hβ : slrpPeierlsBetaMin d ε 1 ≤ β) (hy : s * j ≤ β) :
    escape F ε β (radius ε β) (cap ε s q) N ≤ bound M (cap ε s q) q j := by
  let k := cap ε s q
  have hv' : (Fintype.card (Site4D N) : ℝ) ≤ (2 * ((2^j * M : ℕ):ℝ))^4 := by exact_mod_cast hv
  refine (escape_le F n hN hε hβ (radius ε β) k).trans ?_
  rw [mul_assoc]
  apply le_trans (mul_le_mul hv' (local_count_paid hε ((by positivity : 0 ≤ s*j).trans hy) k)
    (by positivity) (by positivity))
  rw [← mul_assoc]
  exact volume_paid hε (cap_spec hε hs) hy

/-- The actual unnormalized integral with the simultaneous sparsity restriction. -/
def sparseZ (ε β : ℝ) (k : ℕ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :=
  ∫ U in sparse F ε (radius ε β) k N, wilsonBoltzmann4D F.wilsonPlaq β U ∂(linkHaar4D G N)

lemma partition_eq (ε β : ℝ) (k : ℕ) :
    sparseZ F ε β k N =
      (1 - escape F ε β (radius ε β) k N) * wilsonPartition4D G F.wilsonPlaq β N := by
  let E := sparse F ε (radius ε β) k N
  let W := wilsonBoltzmann4D F.wilsonPlaq β (N := N)
  have hw : Integrable W (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G
      (continuous_wilsonBoltzmann4D G (continuous_charPlaq G F.rep) β)
  have hZ : 0 < wilsonPartition4D G F.wilsonPlaq β N :=
    wilsonPartition4D_pos G (continuous_charPlaq G F.rep) β N
  have hm : MeasurableSet E := sparse_meas F ε _ k
  have he : (fun U ↦ W U * Eᶜ.indicator (fun _ ↦ (1:ℝ)) U) = Eᶜ.indicator W := by
    funext U; by_cases h : U ∈ Eᶜ <;> simp [h]
  change _ = (1 - (∫ U, W U * Eᶜ.indicator (fun _ ↦ (1:ℝ)) U ∂(linkHaar4D G N)) /
    wilsonPartition4D G F.wilsonPlaq β N) * _
  rw [he, integral_indicator hm.compl, sub_mul, one_mul, div_mul_cancel₀ _ hZ.ne']
  exact eq_sub_of_add_eq (integral_add_compl hm hw)

theorem log_sparseZ {ε β δ : ℝ} {k : ℕ}
    (he : escape F ε β (radius ε β) k N ≤ δ) (hd : δ ≤ 1 / 2) :
    0 < sparseZ F ε β k N ∧
    Real.log (sparseZ F ε β k N) ≤ Real.log (wilsonPartition4D G F.wilsonPlaq β N) ∧
    Real.log (wilsonPartition4D G F.wilsonPlaq β N) - Real.log (sparseZ F ε β k N) ≤ 2*δ := by
  let u := escape F ε β (radius ε β) k N
  have hu : 0 ≤ u := escape_nonneg F ε β _ k
  have hz : 0 < wilsonPartition4D G F.wilsonPlaq β N :=
    wilsonPartition4D_pos G (continuous_charPlaq G F.rep) β N
  have hul : u ≤ δ := he
  have h : 0 < 1-u := by linarith
  rw [partition_eq]
  change 0 < (1-u) * _ ∧ Real.log ((1-u)*_) ≤ _ ∧ _ - Real.log ((1-u)*_) ≤ _
  rw [Real.log_mul h.ne' hz.ne']
  refine ⟨mul_pos h hz, add_le_of_nonpos_left (Real.log_nonpos h.le (by linarith)), ?_⟩
  have hi : (1-u)⁻¹ ≤ 1+2*δ := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hul) (show 0 ≤ δ from hu.trans hul),
      mul_nonneg (show 0 ≤ δ from hu.trans hul) (show 0 ≤ 1-2*δ by linarith)]
  have hl := Real.one_sub_inv_le_log_of_pos h
  change _ - (Real.log (1-u) + _) ≤ _
  linarith

end SparseScale

/-! ## 3. The unnormalized Wilson half/full comparison restricted to sparse fields. -/

section SparseComparison

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

open Aperanton.DefectSlopeLocalShift4D
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D

def comparison (ε β : ℝ) (k L : ℕ) [NeZero L] : ℝ :=
  2 * Real.log (sparseZ F ε β k (boxHalf4D L)) -
    Real.log (sparseZ F ε β k (boxFull4D L))

theorem swap_approx (M : ℕ) [NeZero M] {j : ℕ} (hj : 1 ≤ j) {s ε β q : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hβ : slrpPeierlsBetaMin d ε 1 ≤ β) (hy : s * j ≤ β)
    (hd : bound M (cap ε s q) q j ≤ 1 / 2) :
    |swapDefect4D G F.wilsonPlaq β (2^j*M) - comparison F ε β (cap ε s q) (2^j*M)| ≤
      4 * bound M (cap ε s q) q j := by
  have hev : ∃ t, 2^j*M = 2*t := by
    cases j with
    | zero => omega
    | succ i => exact ⟨2^i*M, by ring⟩
  obtain ⟨t,ht⟩ := hev
  have hf : ∀ μ, boxFull4D (2^j*M) μ = 2 * (2^j*M) := by intro μ; fin_cases μ <;> rfl
  have hh : ∀ μ, boxHalf4D (2^j*M) μ = 2 * boxHalf4D t μ := by
    intro μ
    rw [ht]
    fin_cases μ <;> rfl
  have vh : Fintype.card (Site4D (boxHalf4D (2^j*M))) ≤ (2*(2^j*M))^4 := by
    rw [card_site4D_half, mul_pow (2 : ℕ) (2^j*M) 4]
    exact Nat.mul_le_mul_right _ (by decide)
  have vf : Fintype.card (Site4D (boxFull4D (2^j*M))) ≤ (2*(2^j*M))^4 := by
    rw [card_site4D_full, mul_pow (2 : ℕ) (2^j*M) 4]
    exact le_rfl
  obtain ⟨_,h₁,h₂⟩ := log_sparseZ F (escape_dyadic F (boxHalf4D t) hh vh hε hs hβ hy) hd
  obtain ⟨_,h₃,h₄⟩ := log_sparseZ F (escape_dyadic F (fun _ ↦ 2^j*M) hf vf hε hs hβ hy) hd
  have hbp := (by positivity : 0 ≤ s*j).trans hy
  rw [swapDefect4D_eq_logs F.wilsonPlaq hbp, comparison, abs_le]
  constructor <;> linarith

theorem grows {s : ℝ} (hs : 0 < s) :
    Tendsto (fun j : ℕ ↦ s * (j : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop hs

theorem eventually_swap (M : ℕ) [NeZero M] {s ε q : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hq : 0 < q) :
    ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, s*j ≤ β →
      |swapDefect4D G F.wilsonPlaq β (2^j*M) - comparison F ε β (cap ε s q) (2^j*M)| ≤
        4 * bound M (cap ε s q) q j := by
  filter_upwards [eventually_ge_atTop 1,
    (grows hs).eventually (eventually_ge_atTop (slrpPeierlsBetaMin d ε 1)),
    (bound_summable M (cap ε s q) hq).tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with j hj hb hd
  exact fun _ hy ↦ swap_approx F M hj hε hs (hb.trans hy) hy hd.le

end SparseComparison

/-! ## 4. Integrate the signed slope first. The discarded sector enters through the
difference of two endpoint corrections, with an absolutely summable cost. -/

section SparseTilt

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineUnificationAndReduction4D
open Aperanton.UnifiedColdRouteAtTheWilsonComparison4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D

open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D

theorem integral_slope (a : ℝ) {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (L : ℕ) [NeZero L] :
    (∫ t in (0:ℝ)..1, tiltSlope G F.wilsonPlaq a β b L t) =
      swapDefect4D G F.wilsonPlaq β (2*L) - swapDefect4D G F.wilsonPlaq b L := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have ht : Continuous (tiltSlope G F.wilsonPlaq a β b L) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_tiltSlope_eq_two_expVar_sub_expVar hs a β b L t).1.continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_tiltDefect G hs a β b L t) (ht.intervalIntegrable 0 1),
    tiltDefect_one G hs a hβ hb L, tiltDefect_zero G]

/-- The same error bound works for all real staple strengths, simultaneously. -/
theorem integrated_error (M : ℕ) [NeZero M] {s ε q : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hq : 0 < q) :
    ∀ᶠ j : ℕ in atTop, ∀ a β b : ℝ, s*((j+1:ℕ):ℝ) ≤ β → s*j ≤ b →
      |(∫ t in (0:ℝ)..1, tiltSlope G F.wilsonPlaq a β b (2^j*M) t) -
        (comparison F ε β (cap ε s q) (2^(j+1)*M) -
         comparison F ε b (cap ε s q) (2^j*M))| ≤
      4 * bound M (cap ε s q) q (j+1) + 4 * bound M (cap ε s q) q j := by
  have ev := eventually_swap F M hε hs hq
  filter_upwards [ev, (tendsto_add_atTop_nat 1).eventually ev] with j hj hj'
  intro a β b hβ hb
  have h₁ := abs_le.mp (hj b hb)
  have h₂ := abs_le.mp (hj' β hβ)
  rw [integral_slope F a ((by positivity : 0 ≤ s*((j+1:ℕ):ℝ)).trans hβ)
    ((by positivity : 0 ≤ s*j).trans hb), show 2*(2^j*M) = 2^(j+1)*M by ring, abs_le]
  constructor <;> linarith

/-- On the exact carrier two-loop orbit no cold initialization is required for
absolute summability of the difference between the two signed increments. -/
theorem orbit_cost (M : ℕ) [NeZero M] (a : ℕ → ℝ) {x ε q : ℝ}
    (hx : 0 < x) (hε : 0 < ε) (hq : 0 < q) :
    let c := faithfulOneLoopSlope F
    let y := twoLoopOrbit c x
    let k := cap ε (c * Real.log 2) q
    Summable fun j : ℕ ↦
      |(∫ t in (0:ℝ)..1, tiltSlope G F.wilsonPlaq (a j) (y (j+1)) (y j) (2^j*M) t) -
        (comparison F ε (y (j+1)) k (2^(j+1)*M) - comparison F ε (y j) k (2^j*M))| := by
  intro c y k
  have hc : 0 < c := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  have hs : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
  have hy (j : ℕ) : c * Real.log 2 * (j : ℝ) ≤ y j := by
    rw [mul_comm]
    exact (le_add_of_nonneg_left hx.le).trans (twoLoopOrbit_ge_linear hc hx j)
  have ht := (bound_summable M k hq).mul_left (4:ℝ)
  apply Summable.of_norm_bounded_eventually_nat (((summable_nat_add_iff 1).mpr ht).add ht)
  filter_upwards [integrated_error F M hε hs hq] with j hj
  rw [Real.norm_eq_abs, abs_abs]
  exact hj (a j) _ _ (hy (j+1)) (hy j)

end SparseTilt

/-! ## 5. A finite-horizon criterion for the Wilson wall. The unrestricted charge
is used only after translating a sufficiently late segment to a new base side.
This avoids passing to a limit under moving field cutoffs. -/

section SparseWall

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineUnificationAndReduction4D
open Aperanton.UnifiedColdRouteAtTheWilsonComparison4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D

open Aperanton.FiniteWilsonCost

def speed (c : ℝ) := c*Real.log 2/2

theorem speed_pos {c : ℝ} (hc : 0 < c) : 0 < speed c :=
  half_pos (mul_pos hc (Real.log_pos (by norm_num)))

/-- Uniform lower and upper envelopes for every finite path of bounded cost. -/
theorem path_bounds {c Y B : ℝ} (hc : 0 < c) {n : ℕ} {y p : ℕ → ℝ}
    (hy : y 0 ≤ Y) (hl : ∀ j ≤ n, c ≤ y j)
    (hp : ∀ j, |y (j + 1) - twoLoopStep c (y j)| ≤ p j)
    (hb : ∑ j ∈ Finset.range n, p j ≤ B) {i : ℕ} (hi : i ≤ n) :
    (i:ℝ)*(c*Real.log 2) - B ≤ y i ∧
    y i ≤ Y + i*(c*Real.log 2 + (51/121:ℝ)*c^2*Real.log 2/c) + B := by
  let a := c * Real.log 2
  let b := (51/121:ℝ)*c^2*Real.log 2
  have hb' : 0 ≤ b := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold b
    positivity
  have env : ∀ j ≤ n,
      (j:ℝ)*a - ∑ l ∈ Finset.range j, p l ≤ y j ∧
      y j ≤ Y + j*(a+b/c) + ∑ l ∈ Finset.range j, p l := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, Finset.sum_range_zero, sub_zero, add_zero]
      exact ⟨hc.le.trans (hl 0 (Nat.zero_le _)), hy⟩
    | succ j ih =>
      intro hj
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      have h₃ : |y (j+1) - (y j + a + b/y j)| ≤ p j := hp j
      have h₄ := div_le_div_of_nonneg_left hb' hc (hl j (by omega))
      have h₅ := div_nonneg hb' (hc.le.trans (hl j (by omega)))
      rw [Finset.sum_range_succ, Nat.cast_succ]
      obtain ⟨h₆,h₇⟩ := abs_le.mp h₃
      constructor <;> linarith
  have htot : ∑ j ∈ Finset.range i, p j ≤ B :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      (fun j _ _ ↦ (abs_nonneg _).trans (hp j))).trans hb
  obtain ⟨h₁,h₂⟩ := env i hi
  exact ⟨(sub_le_sub_left htot _).trans h₁, h₂.trans (add_le_add_right htot _)⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

def sparseCharge (ε q : ℝ) (M : ℕ) [NeZero M] (y : ℕ → ℝ) (j : ℕ) :=
  |y (j+1) - twoLoopStep (faithfulOneLoopSlope F) (y j)| +
    (max 0 (comparison F ε (y j) (cap ε (speed (faithfulOneLoopSlope F)) q) (2^j*M)
      - 1/70))^2

def sparseStarts (ε q : ℝ) : Prop :=
  ∃ (M : ℕ) (_hm : NeZero M) (Y B : ℝ), ∀ n : ℕ, ∃ y : ℕ → ℝ,
    y 0 ≤ Y ∧ (∀ j ≤ n, faithfulOneLoopSlope F ≤ y j) ∧
    ∑ j ∈ Finset.range n, sparseCharge F ε q M y j ≤ B

/-- Cost bound B fixes a single scale after which the comparison works
simultaneously for all horizons, couplings and admissible trajectories. -/
theorem uniform_tail (M : ℕ) [NeZero M] {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (B : ℝ) :
    let c := faithfulOneLoopSlope F
    ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, (j:ℝ)*(c*Real.log 2) - B ≤ β →
      |swapDefect4D G F.wilsonPlaq β (2^j*M) -
        comparison F ε β (cap ε (speed c) q) (2^j*M)| ≤ 1/560 := by
  intro c
  have hs := speed_pos (show 0 < c from ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F)
  filter_upwards [eventually_swap F M hε hs hq,
    (grows hs).eventually (eventually_ge_atTop B),
    (bound_summable M (cap ε (speed c) q) hq).tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2240))] with j hj hb hd
  intro β hy
  have h : speed c * j ≤ β := by
    change B ≤ speed c * j at hb
    unfold speed at hb ⊢
    linarith
  exact (hj β h).trans (by linarith)

theorem wall_iff_sparseStarts {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    TwoWallsToClayStandard4D.Wall1WeakCouplingColdRoute4D
      (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) ↔ sparseStarts F ε q := by
  let c := faithfulOneLoopSlope F
  have hc : 0 < c := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  constructor
  · intro hw
    have hr := (TwoWallsAtTheWilsonComparison4D.wall1_iff_unifiedColdRoute hc).mp hw
    obtain ⟨ch⟩ := summableTwoLoopColdChain_of_unified_cold_route hc hr
    let : NeZero ch.M := ⟨by have := ch.hM; omega⟩
    have hs : Summable (sparseCharge F ε q ch.M ch.y) := by
      apply Summable.of_norm_bounded_eventually_nat ch.herr_sum
      filter_upwards [uniform_tail F ch.M hε hq (∑' j, ch.err j)] with j hj
      have hp := path_bounds hc (le_refl (ch.y 0)) (fun i _ ↦ ch.hy_ge i) ch.hstep
        (ch.herr_sum.sum_le_tsum (Finset.range j) (fun i _ ↦ ch.herr_nn i)) (le_refl j)
      have hcmp := (abs_le.mp (hj _ hp.1)).1
      have hzero : comparison F ε (ch.y j) (cap ε (speed c) q) (2^j*ch.M) - 1/70 ≤ 0 := by
        linarith [ch.hcold j]
      rw [Real.norm_eq_abs, sparseCharge, max_eq_left hzero, zero_pow (by decide : 2 ≠ 0),
        add_zero, abs_abs]
      exact ch.hstep j
    refine ⟨ch.M, inferInstance, ch.y 0, ∑' j, sparseCharge F ε q ch.M ch.y j,
      fun n ↦ ⟨ch.y, le_rfl, fun j _ ↦ ch.hy_ge j, hs.sum_le_tsum _ ?_⟩⟩
    exact fun j _ ↦ add_nonneg (abs_nonneg _) (sq_nonneg _)
  · rintro ⟨M,hm,Y,B,h⟩
    obtain ⟨R,hR⟩ := eventually_atTop.mp (uniform_tail F M hε hq B)
    apply (wall_iff_boundedStarts F).mpr
    refine ⟨2^R*M, Y + R*(c*Real.log 2 + (51/121:ℝ)*c^2*Real.log 2/c) + B, B,
      Nat.one_le_iff_ne_zero.mpr (NeZero.ne _), ?_⟩
    intro n
    obtain ⟨y,hy,hl,hb⟩ := h (R+n)
    let p := sparseCharge F ε q M y
    have hp (j : ℕ) : |y (j+1) - twoLoopStep c (y j)| ≤ p j :=
      le_add_of_nonneg_right (sq_nonneg _)
    have env {i : ℕ} (hi : i ≤ R+n) := path_bounds hc hy hl hp hb hi
    let z (j : ℕ) := y (R+j)
    refine ⟨z, (env (Nat.le_add_right R n)).2, fun j hj ↦ hl (R+j) (by omega), ?_⟩
    have he : ∑ j ∈ Finset.range n, p (R+j) ≤ B := by
      change ∑ j ∈ Finset.range (R+n), p j ≤ B at hb
      rw [Finset.sum_range_add] at hb
      exact (le_add_of_nonneg_left (Finset.sum_nonneg
        (fun i _ ↦ (abs_nonneg _).trans (hp i)))).trans hb
    refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_) he
    have hjn := Finset.mem_range.mp hj
    have hcmp := (abs_le.mp (hR (R+j) (Nat.le_add_right R j) (y (R+j))
      (env (i := R+j) (by omega)).1)).2
    simp only [charge, z, p, sparseCharge, ← Nat.add_assoc,
      show 2^j*(2^R*M) = 2^(R+j)*M by rw [pow_add]; ring]
    apply add_le_add le_rfl
    apply pow_le_pow_left₀ (le_max_left _ _)
    exact max_le_max le_rfl (by linarith)

end SparseWall

/-! ## 6. Expectations conditional on the same event used for the log ratio. -/

section SparseMoments

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

open Aperanton.Klitys
open Aperanton.DefectSlopeLocalShift4D


def sparseMean (ε β : ℝ) (k : ℕ) (X : (Link4D N → G) → ℝ) :=
  (∫ U in sparse F ε (radius ε β) k N,
    wilsonBoltzmann4D F.wilsonPlaq β U * X U ∂(linkHaar4D G N)) / sparseZ F ε β k N

theorem mean_bound {ε β δ A : ℝ} {k : ℕ}
    (he : escape F ε β (radius ε β) k N ≤ δ) (hd : δ ≤ 1 / 2)
    {X : (Link4D N → G) → ℝ} (hx : Continuous X) (ha : 0 ≤ A) (hxA : ∀ U, |X U| ≤ A) :
    |sparseMean F ε β k X| ≤ A ∧
    |ymExpect4D G F.wilsonPlaq β N X - sparseMean F ε β k X| ≤ 2*A*δ := by
  let W := wilsonBoltzmann4D F.wilsonPlaq β (N := N)
  let μ := linkHaar4D G N
  let E := sparse F ε (radius ε β) k N
  let Z := wilsonPartition4D G F.wilsonPlaq β N
  let u := escape F ε β (radius ε β) k N
  let m := sparseMean F ε β k X
  have hm : MeasurableSet E := sparse_meas F ε _ k
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hw : Continuous W := continuous_wilsonBoltzmann4D G hs β
  have hz : 0 < Z := wilsonPartition4D_pos G hs β N
  have hz' := (log_sparseZ F he hd).1
  have boundX (D : Set (Link4D N → G)) :
      |∫ U in D, W U * X U ∂μ| ≤ (∫ U in D, W U ∂μ) * A := by
    rw [← integral_mul_const]
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le
      (integrable_continuous_linkHaar4D G (hw.mul continuous_const)).integrableOn
      (Eventually.of_forall fun U ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < W U from wilsonBoltzmann4D_pos _ _ _)]
        exact mul_le_mul_of_nonneg_left (hxA U) (wilsonBoltzmann4D_pos _ _ _).le)
  have hmA : |m| ≤ A := by
    unfold m sparseMean
    rw [abs_div, abs_of_pos hz', div_le_iff₀ hz', mul_comm A]
    exact boundX E
  refine ⟨hmA, ?_⟩
  have hsplit : Integrable (fun U ↦ W U * X U) μ :=
    integrable_continuous_linkHaar4D G (hw.mul hx)
  have h1 : (∫ U in E, W U * X U ∂μ) = m * ((1-u)*Z) := by
    change _ = m * ((1-escape F ε β (radius ε β) k N)*wilsonPartition4D G F.wilsonPlaq β N)
    rw [← partition_eq]
    exact (div_mul_cancel₀ _ hz'.ne').symm
  have h2 : (∫ U in Eᶜ, W U ∂μ) = u * Z := by
    have heq : (∫ U in E, W U ∂μ) = (1-u)*Z := partition_eq F ε β k
    have ht : (∫ U in E, W U ∂μ) + (∫ U in Eᶜ, W U ∂μ) = Z :=
      integral_add_compl hm (integrable_continuous_linkHaar4D G hw)
    linarith
  have hu : 0 ≤ u := escape_nonneg F _ _ _ _
  have ho := boundX Eᶜ
  rw [h2] at ho
  change |(∫ U, W U * X U ∂μ) / Z - m| ≤ _
  rw [← integral_add_compl hm hsplit, h1, div_sub' hz.ne', abs_div, abs_of_pos hz,
    div_le_iff₀ hz]
  rw [show m*((1-u)*Z) + (∫ U in Eᶜ, W U * X U ∂μ) - Z*m =
      (∫ U in Eᶜ, W U * X U ∂μ) - m*(u*Z) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg hu hz.le)]
  have h3 := mul_le_mul_of_nonneg_right hmA (mul_nonneg hu hz.le)
  have h4 := mul_le_mul_of_nonneg_left (show u ≤ δ from he) (mul_nonneg ha hz.le)
  linarith

def sparseVar (ε β : ℝ) (k : ℕ) (X : (Link4D N → G) → ℝ) :=
  sparseMean F ε β k (fun U ↦ X U ^ 2) - sparseMean F ε β k X ^ 2

theorem moments {ε β δ A : ℝ} {k : ℕ}
    (he : escape F ε β (radius ε β) k N ≤ δ) (hd : δ ≤ 1 / 2)
    {X : (Link4D N → G) → ℝ} (hx : Continuous X) (ha : 0 ≤ A) (hxA : ∀ U, |X U| ≤ A) :
    let M := ymExpect4D G F.wilsonPlaq β N X
    let V := ymExpect4D G F.wilsonPlaq β N (fun U ↦ X U ^ 2) - M^2
    |M - sparseMean F ε β k X| ≤ 2*A*δ ∧
    |V - sparseVar F ε β k X| ≤ 6*A^2*δ := by
  intro M V
  obtain ⟨hm,hdm⟩ := mean_bound F he hd hx ha hxA
  have hM : |M| ≤ A := WilsonTimeSymmetries4D.abs_ymExpect4D_le G
    (show Continuous F.wilsonPlaq from continuous_charPlaq G F.rep) β N hx hxA
  have hsq := (mean_bound F he hd (hx.pow 2) (sq_nonneg A) (fun U ↦ by
    change |X U ^ 2| ≤ A ^ 2
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hxA U) 2)).2
  refine ⟨hdm, ?_⟩
  let m := sparseMean F ε β k X
  have hsum : |M + m| ≤ A + A := (abs_add_le _ _).trans (add_le_add hM hm)
  have hdiff : |M^2 - m^2| ≤ 2*A*δ*(A+A) := by
    rw [sq_sub_sq, abs_mul, mul_comm (2*A*δ)]
    exact mul_le_mul hsum hdm (abs_nonneg _) (add_nonneg ha ha)
  unfold V sparseVar
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add hsq hdiff).trans (by apply le_of_eq; ring))

end SparseMoments

/-! ## 7. Signed slope and curvature on the two periodic boxes. The cutoff is
held fixed at each evaluation of a moment. No derivative of a moving
indicator occurs. -/

section SparseResponse

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

open Aperanton.Klitys
open Aperanton.DefectSlopeLocalShift4D


def actionScale (d M j : ℕ) := (1 + 6 * (2*(M:ℝ))^4*d) * ((2:ℝ)^j)^4

lemma scale_one (d M j : ℕ) : 1 ≤ actionScale d M j := by
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))

def rate (q : ℝ) := q + 8*Real.log 2

def responseBound (d M k : ℕ) (q : ℝ) (j : ℕ) :=
  18 * (actionScale d M j)^2 * bound M k (rate q) j

theorem response_summable (d M k : ℕ) {q : ℝ} (hq : 0 < q) :
    Summable (responseBound d M k q) := by
  have eq : responseBound d M k q =
      fun j ↦ (18 * (1 + 6 * (2*(M:ℝ))^4*d)^2) * bound M k q j := by
    funext j
    have h : ((2:ℝ)^j)^8 * Real.exp ((j:ℝ)*(-rate q)) = Real.exp ((j:ℝ)*(-q)) := by
      rw [show (2:ℝ)^j = Real.exp ((j:ℝ)*Real.log 2) by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)],
        ← Real.exp_nat_mul, ← Real.exp_add]
      unfold rate
      push_cast
      congr 1
      ring
    unfold responseBound actionScale bound
    rw [← h]
    ring
  rw [eq]
  exact (bound_summable M k hq).mul_left _

def slope (ε β : ℝ) (k L : ℕ) [NeZero L] :=
  2 * sparseMean F ε β k (N := boxHalf4D L) (plaqSum F.wilsonPlaq) -
    sparseMean F ε β k (N := boxFull4D L) (plaqSum F.wilsonPlaq)

def curvature (ε β : ℝ) (k L : ℕ) [NeZero L] :=
  2 * sparseVar F ε β k (N := boxHalf4D L) (plaqSum F.wilsonPlaq) -
    sparseVar F ε β k (N := boxFull4D L) (plaqSum F.wilsonPlaq)

lemma action_moments {j M k : ℕ} {ε β δ : ℝ}
    (hv : Fintype.card (Site4D N) ≤ (2 * (2 ^ j * M)) ^ 4)
    (he : escape F ε β (radius ε β) k N ≤ δ) (hd : δ ≤ 1 / 2) :
    let X := (plaqSum F.wilsonPlaq : (Link4D N → G) → ℝ)
    |ymExpect4D G F.wilsonPlaq β N X - sparseMean F ε β k X| ≤ 2 * actionScale d M j * δ ∧
    |actionVariance F.wilsonPlaq β N - sparseVar F ε β k X| ≤ 6 * (actionScale d M j)^2 * δ := by
  intro X
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hx : Continuous X := continuous_plaqSum hs
  refine moments F he hd hx (zero_le_one.trans (scale_one d M j)) ?_
  intro U
  refine (abs_plaqSum_le (show ∀ g, |F.wilsonPlaq g| ≤ (d:ℝ) from
    abs_charPlaq_le_dim G F.rep) U).trans ?_
  rw [card_site4D] at hv
  have hv' : (∏ μ : Fin 4, (N μ : ℝ)) ≤ (2 * (2^j * (M:ℝ)))^4 := by exact_mod_cast hv
  calc
    _ ≤ 6 * (2 * (2^j * (M:ℝ)))^4 * d := by gcongr
    _ ≤ actionScale d M j := by
      unfold actionScale
      rw [add_mul]
      apply le_add_of_nonneg_of_le (by positivity)
      exact le_of_eq (by ring)

lemma signed_le {x y x' y' b : ℝ} (h₁ : |x - x'| ≤ b) (h₂ : |y - y'| ≤ b) :
    |(2*x-y) - (2*x'-y')| ≤ 3*b := by
  rw [abs_le] at *
  constructor <;> linarith

/-- All three errors at the SAME coupling, uniformly for every β ≥ s*j.
The extra 8 log 2 in the rate pays the square of the four-volume. -/
theorem simultaneous_response (M : ℕ) [NeZero M] {ε s q : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hq : 0 < q) :
    let k := cap ε s (rate q)
    let e := responseBound d M k q
    Summable e ∧ ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, s*j ≤ β →
      |swapDefect4D G F.wilsonPlaq β (2^j*M) - comparison F ε β k (2^j*M)| ≤ e j ∧
      |defectSlope F.wilsonPlaq β (2^j*M) - slope F ε β k (2^j*M)| ≤ e j ∧
      |defectCurvature F.wilsonPlaq β (2^j*M) - curvature F ε β k (2^j*M)| ≤ e j := by
  intro k e
  refine ⟨response_summable d M k hq, ?_⟩
  have hrate : 0 < rate q := add_pos hq (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  filter_upwards [eventually_ge_atTop 1,
    (grows hs).eventually (eventually_ge_atTop (slrpPeierlsBetaMin d ε 1)),
    (bound_summable M k hrate).tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with j hj hb hd
  intro β hy
  have hβ : slrpPeierlsBetaMin d ε 1 ≤ β := hb.trans hy
  have hev : ∃ t, 2^j*M = 2*t := by
    cases j with
    | zero => omega
    | succ i => exact ⟨2^i*M, by ring⟩
  obtain ⟨t,ht⟩ := hev
  have hf : ∀ μ, boxFull4D (2^j*M) μ = 2 * (2^j*M) := by intro μ; fin_cases μ <;> rfl
  have hh : ∀ μ, boxHalf4D (2^j*M) μ = 2 * boxHalf4D t μ := by
    intro μ
    rw [ht]
    fin_cases μ <;> rfl
  have vh : Fintype.card (Site4D (boxHalf4D (2^j*M))) ≤ (2*(2^j*M))^4 := by
    rw [card_site4D_half, mul_pow (2 : ℕ) (2^j*M) 4]
    exact Nat.mul_le_mul_right _ (by decide)
  have vf : Fintype.card (Site4D (boxFull4D (2^j*M))) ≤ (2*(2^j*M))^4 := by
    rw [card_site4D_full, mul_pow (2 : ℕ) (2^j*M) 4]
    exact le_rfl
  have eh : escape F ε β (radius ε β) k (boxHalf4D (2^j*M)) ≤ bound M k (rate q) j :=
    escape_dyadic F (boxHalf4D t) hh vh hε hs hβ hy
  have ef : escape F ε β (radius ε β) k (boxFull4D (2^j*M)) ≤ bound M k (rate q) j :=
    escape_dyadic F (fun _ ↦ 2^j*M) hf vf hε hs hβ hy
  obtain ⟨sh,ch⟩ := action_moments F vh eh hd.le
  obtain ⟨sf,cf⟩ := action_moments F vf ef hd.le
  have ha := scale_one d M j
  have hδ := bound_nn M k (rate q) j
  have hL := NeZero.pos (2^j*M)
  refine ⟨(swap_approx F M hj hε hs hβ hy hd.le).trans ?_, ?_, ?_⟩
  · unfold e responseBound
    exact mul_le_mul_of_nonneg_right (by nlinarith) hδ
  · rw [defectSlope, meanActionHalf_of_pos _ _ hL, meanActionFull_of_pos _ _ hL, slope]
    refine (signed_le sh sf).trans ?_
    unfold e responseBound
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hδ
  · rw [defectCurvature, actionVarianceHalf_of_pos _ _ hL, actionVarianceFull_of_pos _ _ hL,
      curvature]
    exact (signed_le ch cf).trans (by unfold e responseBound; apply le_of_eq; ring)

end SparseResponse

/-! ## 8. A failure at the exact two-loop step requires a joint excess in the
conditional Wilson moments at one common intermediate coupling. -/

section SparseContact

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

open Aperanton.Klitys Aperanton.SignedWilson
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D

lemma step_upper {y : ℝ} (hy : 4 * faithfulOneLoopSlope F ≤ y) :
    stepSize F y ≤ 2 * faithfulOneLoopSlope F := by
  let c := faithfulOneLoopSlope F
  have hc : 0 < c := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  change 4*c ≤ y at hy
  have hy0 : 0 < y := by linarith
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hd : (51/121:ℝ)*c^2*Real.log 2 / y ≤ c := by
    rw [div_le_iff₀ hy0]
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg c), mul_le_mul_of_nonneg_left hy hc.le]
  change y + c * Real.log 2 + (51/121:ℝ)*c^2*Real.log 2/y - y ≤ 2*c
  linarith [mul_le_mul_of_nonneg_left hl hc.le]

theorem sparse_contact (M : ℕ) [NeZero M] {ε s q : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hq : 0 < q) :
    let c := faithfulOneLoopSlope F
    let k := cap ε (s/2) (rate q)
    let e := responseBound d (2*M) k q
    Summable e ∧ ∀ᶠ j : ℕ in atTop, ∀ y : ℝ, s*j ≤ y →
      swapDefect4D G F.wilsonPlaq y (2^j*M) ≤ 1/80 →
      1/80 < swapDefect4D G F.wilsonPlaq (carrierTwoLoopStep F y) (2*(2^j*M)) →
      ∃ t ∈ Ioo (-2:ℝ) 1,
        let h := stepSize F y
        let x := y+h*t
        let L := 2*(2^j*M)
        0 < x ∧ swapDefect4D G F.wilsonPlaq x L < 1/80 ∧
        comparison F ε x k L ≤ (t+2)*(t+3)/960 + e j ∧
        |h * slope F ε x k L - (2*t+5)/960| ≤ 2*c * e j ∧
        1/480 ≤ h^2 * curvature F ε x k L + (2*c)^2 * e j := by
  intro c k e
  have hc : 0 < c := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  obtain ⟨hsum,ev⟩ := simultaneous_response F (2*M) hε (half_pos hs) hq
  refine ⟨hsum, ?_⟩
  filter_upwards [ev, (grows (half_pos hs)).eventually (eventually_ge_atTop (4*c))]
    with j hj hj'
  intro y hy hcold hfail
  change 4*c ≤ s/2 * j at hj'
  have hy4 : 4 * faithfulOneLoopSlope F ≤ y := by change 4*c ≤ y; linarith
  let h := stepSize F y
  have hh : 0 < h := (step_range F hy4).1
  have hh' : h ≤ 2*c := step_upper F hy4
  have heq : y+h = carrierTwoLoopStep F y := by unfold h stepSize; ring
  obtain ⟨t,ht,hx,ha,hb,hp,hv⟩ :=
    failure_contact F (2^j*M) (NeZero.pos _) y h hh (step_range F hy4).2 hcold
      (by rw [heq]; exact hfail)
  let x := y + h*t
  let L := 2*(2^j*M)
  have hx' : s/2 * j ≤ x := by
    unfold x
    linarith [mul_lt_mul_of_pos_left ht.1 hh]
  have hjx := hj x hx'
  have move {m n : ℕ} [NeZero m] [NeZero n] (heq' : m = n)
      (P : (l : ℕ) → [NeZero l] → Prop) (hP : P m) : P n := by
    subst n
    exact hP
  let Resp (l : ℕ) [NeZero l] : Prop :=
      |swapDefect4D G F.wilsonPlaq x l - comparison F ε x k l| ≤ e j ∧
      |defectSlope F.wilsonPlaq x l - slope F ε x k l| ≤ e j ∧
      |defectCurvature F.wilsonPlaq x l - curvature F ε x k l| ≤ e j
  obtain ⟨hd,hp',hv'⟩ := move (show 2^j*(2*M) = L by unfold L; ring) Resp hjx
  have en : 0 ≤ e j := (abs_nonneg _).trans hd
  refine ⟨t,ht,hx,ha,?_,?_,?_⟩
  · change comparison F ε x k L ≤ (t+2)*(t+3)/960 + e j
    have low : -(e j) ≤ swapDefect4D G F.wilsonPlaq x L - comparison F ε x k L :=
      (abs_le.mp hd).1
    change swapDefect4D G F.wilsonPlaq x L ≤ (t+2)*(t+3)/960 at hb
    linarith
  · change |h * slope F ε x k L - (2*t+5)/960| ≤ _
    change h * defectSlope F.wilsonPlaq x L = (2*t+5)/960 at hp
    rw [← hp, ← mul_sub, abs_mul, abs_of_pos hh, abs_sub_comm]
    exact mul_le_mul hh' hp' (abs_nonneg _) (by positivity)
  · change 1/480 ≤ h^2 * curvature F ε x k L + (2*c)^2 * e j
    change 1/480 ≤ h^2 * defectCurvature F.wilsonPlaq x L at hv
    have hub : defectCurvature F.wilsonPlaq x L - curvature F ε x k L ≤ e j :=
      (abs_le.mp hv').2
    have hmul := mul_le_mul_of_nonneg_left hub (sq_nonneg h)
    have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hh' 2) en
    linarith

end SparseContact

/-! ## 9. A joint lower bound on the retained Wilson mean and variance differences
at a single interior coupling on the exact two-loop orbit. -/

section SparseOrbit

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

open Aperanton.Klitys Aperanton.SignedWilson
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D

theorem orbit_obstruction (M : ℕ) [NeZero M] {ε q x₀ : ℝ}
    (hε : 0 < ε) (hq : 0 < q) (hx₀ : 0 < x₀) :
    let c := faithfulOneLoopSlope F
    let k := cap ε (c * Real.log 2 / 2) (rate q)
    let y := twoLoopOrbit c x₀
    ∀ᶠ j : ℕ in atTop,
      swapDefect4D G F.wilsonPlaq (y j) (2^j*M) ≤ 1/80 →
      1/80 < swapDefect4D G F.wilsonPlaq (y (j+1)) (2^(j+1)*M) →
      ∃ t ∈ Ioo (-2:ℝ) 1,
        let h := stepSize F (y j)
        let x := y j+h*t
        let L := 2*(2^j*M)
        0 < x ∧ swapDefect4D G F.wilsonPlaq x L < 1/80 ∧
        comparison F ε x k L < 1/70 ∧
        1/1920 < h * slope F ε x k L ∧
        1/960 < h^2 * curvature F ε x k L := by
  intro c k y
  have hc : 0 < c := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  have hs : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
  obtain ⟨hsum, hev⟩ := sparse_contact F M hε hs hq
  let e := responseBound d (2*M) k q
  have ht : Tendsto e atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have tend (C : ℝ) : Tendsto (fun j ↦ C*e j) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul C
  filter_upwards [hev, ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/560)),
    (tend (2*c)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1920)),
    (tend ((2*c)^2)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/960))] with j hj hd hp hv
  intro hgood hbad
  have hy : c * Real.log 2 * (j : ℝ) ≤ y j := by
    rw [mul_comm]
    exact (le_add_of_nonneg_left hx₀.le).trans (twoLoopOrbit_ge_linear hc hx₀ j)
  have hstep : y (j+1) = carrierTwoLoopStep F (y j) := twoLoopOrbit_succ c x₀ j
  rw [hstep, show 2^(j+1)*M = 2*(2^j*M) by ring] at hbad
  obtain ⟨t,hta,hx,ha,hb,hp',hv'⟩ := hj (y j) hy hgood hbad
  change e j < 1/560 at hd
  change 2*c*e j < 1/1920 at hp
  change (2*c)^2 * e j < 1/960 at hv
  have ht₁ := hta.1
  have ht₂ := hta.2
  have hr : (t+2)*(t+3)/960 ≤ 1/80 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ t+6 by linarith)]
  refine ⟨t,hta,hx,ha,?_,?_,?_⟩
  · linarith! only [hb, hr, hd]
  · linarith! only [(abs_le.mp hp').1, hp, ht₁]
  · linarith! only [hv', hv]

end SparseOrbit

end
end Aperanton.SparseWilson
