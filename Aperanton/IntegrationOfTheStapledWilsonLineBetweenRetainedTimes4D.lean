import Aperanton.StraightSpatialBondAsAStapledWilsonLine4D
import Aperanton.ConditionalWilsonResamplingAcrossTwoSeparatedSetsOfTimes4D

/-!
# Exact integration between retained Wilson times

The map reading three distinct spins is an onto homomorphism from
the original history group. The product Haar measure therefore gives
exactly the three-spin integral of the four-step kernel. Integration
of a shared endpoint joins two such kernels by Haar convolution.
-/

noncomputable section

open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D (History)
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D
  (Route patch norm_fix norm_cont)
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D renaming norm → marginal
open Aperanton.PersistenceUnderConditionalWilsonResamplingSchedules4D (Ignores)
open Aperanton.ConditionalWilsonResamplingAcrossTwoSeparatedSetsOfTimes4D
  (norm_twice ignore_part factor_product)
open Aperanton.StraightSpatialBondAsAStapledWilsonLine4D
open Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D
  (Triple act side lineKernel)
local notation "energy" => Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.line
open Aperanton.LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D
  (K Positive Piece step step_positive line join productKernel positive_product)

namespace Aperanton.IntegrationOfTheStapledWilsonLineBetweenRetainedTimes4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "ν" => probHaar G
local notation "μ" => (Measure.pi fun _ : Fin 3 ↦ probHaar G)

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {N : ℕ}
local notation "Z" => Link3D S
local notation "Ω" => History S N
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N

theorem integrate_selected {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (ρ : Measure Y)
    [Measure.IsHaarMeasure ρ] [IsProbabilityMeasure ρ]
    (F : Ω → Y) (hc : Continuous F) (ho : Function.Surjective F)
    (h₁ : F 1 = 1) (hm : ∀ a b, F (a * b) = F a * F b)
    {f : Y → ℝ} (hf : Continuous f) :
    (∫ b, f (F b) ∂πN) = ∫ y, f y ∂ρ := by
  let p : Ω →* Y := ⟨⟨F,h₁⟩,hm⟩
  let _ : Measure.IsHaarMeasure (sliceHaar3D G S) := by unfold sliceHaar3D; infer_instance
  let _ : Measure.IsHaarMeasure (siteHaar3D G S) := by unfold siteHaar3D; infer_instance
  let _ : MeasurableMul (Link3D S → G) := inferInstance
  let _ : MeasurableMul (Site3D S → G) := inferInstance
  let _ : MeasurableMul (Field S) := inferInstance
  let _ : Measure.IsHaarMeasure ((sliceHaar3D G S).prod (siteHaar3D G S)) := inferInstance
  let _ : Measure.IsHaarMeasure (πN) := by unfold product; infer_instance
  have hp : MeasurePreserving F πN ρ :=
    MonoidHom.measurePreserving (f := p) hc ho (by rw [measure_univ, measure_univ])
  exact (integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (congrArg (fun m ↦ ∫ y, f y ∂m) hp.map_eq)

omit [∀ i, NeZero (S i)] in
theorem spin_cont (e : Z) (i : ℕ) : Continuous (fun a : Ω ↦ spin e a i) :=
  (continuous_apply e).comp (continuous_fst.comp (coord_cont i))

theorem one_spin (e : Z) (i : ℕ) {f : G → ℝ} (hf : Continuous f) :
    (∫ b : Ω, f (spin e b i) ∂πN) = ∫ y, f y ∂ν := by
  refine integrate_selected ν _ (spin_cont e i) ?_ rfl (fun _ _ ↦ rfl) hf
  exact fun y ↦ ⟨fun _ ↦ (fun _ ↦ y,1),rfl⟩

def trio (e : Z) (l : ℕ) (a : Ω) : Triple := fun i ↦ spin e a (l + i.val + 1)

theorem three_spins (e : Z) {l : ℕ} (hl : l + 3 ≤ N) {f : Triple → ℝ} (hf : Continuous f) :
    (∫ b : Ω, f (trio e l b) ∂πN) = ∫ y, f y ∂μ := by
  refine integrate_selected μ _ (continuous_pi fun i ↦ spin_cont e (l + i.val + 1))
    ?_ rfl (fun _ _ ↦ rfl) hf
  intro y
  let j (i : Fin 3) := tick N (l + i.val + 1)
  have hj : Function.Injective j := by
    intro i k h
    have he := congrArg Fin.val h
    change min (l + i.val + 1) N = min (l + k.val + 1) N at he
    omega
  refine ⟨fun k ↦ (fun _ ↦ Function.extend j y (fun _ ↦ 1) k,1), ?_⟩
  funext i
  exact hj.extend_apply y (fun _ ↦ 1) i

variable (t : ℝ) (H : Environment) (e : Link3D S)

def piece (l : ℕ) : Piece where
  d := fun i ↦ H.d (l + i.val)
  s := fun i ↦ H.s (l + i.val + 1)
  u := ⟨site t (H.s l), site_cont t (H.s l)⟩
  pos := fun _ ↦ Real.exp_pos _

def chain (l : ℕ) (n : ℕ) := piece t H (l + 4 * n)

def density (l n : ℕ) (a : Ω) := stretch t H l n (spin e a)

def gap (l n : ℕ) (a : Ω) :=
  marginal (straight e) (Ioo l (l + n)) (density t H e l n) a

omit [∀ i, NeZero (S i)] in
theorem density_cont (l n : ℕ) : Continuous (density (N := N) t H e l n) := by
  unfold density stretch
  refine continuous_finsetProd _ fun i _ ↦ ?_
  refine ((site_cont t _).comp (spin_cont e _)).mul ?_
  unfold link act
  exact Real.continuous_exp.comp (continuous_const.mul
    ((continuous_charPlaq G su2FundRep).comp
      (((continuous_const.mul (spin_cont e _)).mul continuous_const).mul (spin_cont e _).inv)))

theorem energy_cont (p : Piece) (x z : G) :
    Continuous (fun q ↦ Real.exp (t * energy p.d p.s x z q)) := by
  have h : Continuous chi := continuous_charPlaq G su2FundRep
  have he (i : Fin 3) : Continuous (fun q : Triple ↦ side p.s q i) :=
    continuous_finsetSum _ fun k _ ↦ h.comp (continuous_const.mul (continuous_apply i).inv)
  have hd (i : Fin 4) : Continuous (act (p.d i)) :=
    (continuous_const.mul continuous_id).mul continuous_const
  unfold Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.line
  fun_prop

theorem four_formula (l : ℕ) (x : ℕ → G) :
    let p := piece t H l
    stretch t H l 4 x = site t (H.s l) (x l) *
      Real.exp (t * energy p.d p.s (x l) (x (l + 4)) (fun i ↦ x (l + i.val + 1))) := by
  dsimp only
  simp only [stretch, prod_range_succ, prod_range_zero, one_mul, add_zero,
    atom, site, link, piece,
    Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.line, side,
    ← Real.exp_add]
  congr 1
  norm_num
  ring

omit [∀ i, NeZero (S i)] in
theorem four_patch {l : ℕ} (hl : l + 4 ≤ N) (a b : Ω) :
    let p := piece t H l
    density t H e l 4 (patch (straight e) (Ioo l (l + 4)) a b) =
      site t (H.s l) (spin e a l) * Real.exp
        (t * energy p.d p.s (spin e a l) (spin e a (l + 4)) (trio e l b)) := by
  dsimp only [density]
  have hi (i : Fin 3) : l + i.val + 1 ∈ Ioo l (l + 4) := mem_Ioo.mpr (by omega)
  rw [four_formula]
  simp only [spin_patch e _ a b (show l ≤ N by omega), spin_patch e _ a b hl,
    left_notMem_Ioo, right_notMem_Ioo, ite_false]
  have h : (fun i : Fin 3 ↦
      spin e (patch (straight e) (Ioo l (l + 4)) a b) (l + i.val + 1)) = trio e l b := by
    funext i
    rw [spin_patch e _ a b (by omega), ite_eq_left (hi i)]
    rfl
  rw [h]

theorem gap_four {l : ℕ} (hl : l + 4 ≤ N) (a : Ω) :
    gap t H e l 4 a = step t (piece t H l) (spin e a l) (spin e a (l + 4)) := by
  let p := piece t H l
  have he := three_spins e (show l + 3 ≤ N by omega)
    (energy_cont t p (spin e a l) (spin e a (l + 4)))
  unfold gap marginal
  simp_rw [four_patch t H e hl a]
  rw [integral_const_mul, he]
  rfl

omit [∀ i, NeZero (S i)] in
theorem density_append (l n m : ℕ) (a : Ω) :
    density t H e l (n + m) a = density t H e l n a * density t H e (l + n) m a := by
  unfold density stretch
  rw [prod_range_add]
  simp only [add_assoc]

omit [∀ i, NeZero (S i)] in
theorem density_equal {l n : ℕ} {a b : Ω}
    (h : ∀ i, l ≤ i → i ≤ l + n → spin e a i = spin e b i) :
    density t H e l n a = density t H e l n b := by
  unfold density stretch
  refine prod_congr rfl fun i hi ↦ ?_
  have := mem_range.mp hi
  rw [h (l + i) (by omega) (by omega), h (l + i + 1) (by omega) (by omega)]

omit [∀ i, NeZero (S i)] in
theorem density_patch {l n : ℕ} (hl : l + n ≤ N) {u v : Finset ℕ}
    (h : ∀ i, l ≤ i → i ≤ l + n → (i ∈ u ↔ i ∈ v)) (a b : Ω) :
    density t H e l n (patch (straight e) u a b) =
      density t H e l n (patch (straight e) v a b) := by
  refine density_equal t H e fun i hi hi' ↦ ?_
  rw [spin_patch e _ _ _ (hi'.trans hl), spin_patch e _ _ _ (hi'.trans hl)]
  simp only [h i hi hi']

theorem gap_cut {l n m : ℕ} (hl : l + n + m ≤ N) {u v : Finset ℕ}
    (hu : u ⊆ Ioo l (l + n)) (hv : v ⊆ Ioo (l + n) (l + n + m)) (a : Ω) :
    marginal (straight e) (u ∪ v) (density t H e l (n + m)) a =
    marginal (straight e) u (density t H e l n) a *
      marginal (straight e) v (density t H e (l + n) m) a := by
  have hd : Disjoint u v := disjoint_left.mpr fun {_} hi hj ↦
    (mem_Ioo.mp (hu hi)).2.asymm (mem_Ioo.mp (hv hj)).1
  rw [← factor_product (straight e) hd (density_cont t H e _ _) (density_cont t H e _ _)]
  refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
  dsimp only
  rw [density_append]
  refine congrArg₂ (· * ·) (density_patch t H e (show l + n ≤ N by omega) ?_ a b)
    (density_patch t H e hl ?_ a b)
  · intro i _ hi
    have hn : i ∉ v := fun h ↦ hi.not_gt (mem_Ioo.mp (hv h)).1
    simp [hn]
  · intro i hi _
    have hn : i ∉ u := fun h ↦ hi.not_gt (mem_Ioo.mp (hu h)).2
    simp [hn]

theorem close_middle (r : Route S) {w : Ω → ℝ} (hw : Continuous w)
    {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (a : Ω) :
    marginal r s w a = ∫ b, marginal r (s.erase i) w (patch r {i} a b) ∂πN := by
  have hh : Ignores r (s.erase i) (marginal r (s.erase i) w) := norm_fix r _ Subset.rfl
  have he : s \ s.erase i = {i} := by
    ext k
    simp only [mem_sdiff, mem_erase, mem_singleton]
    by_cases h : k = i
    · subst k
      simp [hi]
    · simp [h]
  rw [← norm_twice r hw (erase_subset i s)]
  refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
  simpa only [he] using ignore_part r hh (erase_subset i s) a b

theorem split_gap {l n m : ℕ} (hl : l + n + m ≤ N) (hn : 0 < n) (hm : 0 < m) (a : Ω) :
    gap t H e l (n + m) a =
      ∫ b, gap t H e l n (patch (straight e) {l + n} a b) *
        gap t H e (l + n) m (patch (straight e) {l + n} a b) ∂πN := by
  have hi : l + n ∈ Ioo l (l + (n + m)) := mem_Ioo.mpr (by omega)
  have he : (Ioo l (l + (n + m))).erase (l + n) =
      Ioo l (l + n) ∪ Ioo (l + n) (l + n + m) := by
    ext
    simp only [mem_erase, mem_Ioo, mem_union]
    omega
  unfold gap
  rw [close_middle _ (density_cont _ _ _ _ _) hi, he]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ gap_cut t H e hl Subset.rfl Subset.rfl _)

def Evaluates (N l n : ℕ) (p : K) : Prop :=
  ∀ a : History S N, gap t H e l n a = p (spin e a l) (spin e a (l + n))

theorem merge {l n m : ℕ} (hl : l + n + m ≤ N) (hn : 0 < n) (hm : 0 < m)
    {p q : K} (hp : Positive p) (hq : Positive q)
    (he : Evaluates t H e N l n p) (hf : Evaluates t H e N (l + n) m q) :
    Evaluates t H e N l (n + m) (join p q) := by
  intro a
  rw [split_gap t H e hl hn hm]
  have hc : Continuous (fun y ↦ p (spin e a l) y * q y (spin e a (l + (n + m)))) :=
    (hp.left (spin e a l)).mul (hq.right (spin e a (l + (n + m))))
  unfold join
  rw [← one_spin (N := N) e (l + n) hc]
  refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
  dsimp only
  rw [he, hf, spin_patch e _ a b (show l ≤ N by omega),
    spin_patch e _ a b (show l + n ≤ N by omega), spin_patch e _ a b hl]
  simp only [mem_singleton, ite_true, ite_eq_right (show l ≠ l + n by omega),
    ite_eq_right (show l + n + m ≠ l + n by omega)]
  rw [add_assoc]

theorem gap_line (l n : ℕ) (hl : l + 4 * (n + 1) ≤ N) :
    Evaluates t H e N l (4 * (n + 1)) (line t (chain t H l) n) := by
  induction n with
  | zero =>
    intro a
    simpa only [line, productKernel, chain, Nat.mul_zero, Nat.add_zero] using
      gap_four t H e hl a
  | succ n ih =>
    let p := line t (chain t H l) n
    let q := piece t H (l + 4 * (n + 1))
    have hp : Positive p := positive_product (fun i ↦
      step_positive t (chain t H l i)) n
    have hq := step_positive t q
    have hm : l + 4 * (n + 1) + 4 ≤ N := by omega
    have hf : Evaluates t H e N (l + 4 * (n + 1)) 4 (step t q) := gap_four t H e hm
    have ha := merge t H e hm (by omega) (by decide) hp hq (ih (by omega)) hf
    rw [show 4 * (n + 1 + 1) = 4 * (n + 1) + 4 by omega]
    exact ha

end Aperanton.IntegrationOfTheStapledWilsonLineBetweenRetainedTimes4D
