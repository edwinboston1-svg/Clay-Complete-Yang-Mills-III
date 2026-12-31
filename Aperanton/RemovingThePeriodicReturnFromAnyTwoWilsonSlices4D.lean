import Aperanton.EarlierWilsonReflectionsAndTheOneStepPhysicalRate4D

/-!
# Remove a periodic return while keeping both tested cuts fixed

The two arc lengths are independent. Convergence costs a fixed-volume
strict contraction and the square norm of the actual tested open arc.
There is no assumption about the physical rate of that contraction.
-/

noncomputable section

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D (integrable_of_continuous_compact)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
open Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D
open Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D
open Aperanton.WeightedGramBlocks (integral_mul_sq_le)
open Aperanton.SliceInsertionTrace4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.FreeAndPeriodicCylinderBoundsForTheRetainedWilsonTrace4D (evolve_iterate)
open private wilson_cycle cycle_with_cuts marked_chain mid from
  Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D

namespace Aperanton.WilsonSquareSignal

section Return

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
  {w : Y → Y → ℝ} {v : Y → ℝ}

/-- Deflate in the exact normalization. -/
def residual (w : Y → Y → ℝ) (v : Y → ℝ) (n : ℕ) :=
  subtractMode (slab μ w n) v 1

theorem return_bound (hw : Continuous (Function.uncurry w)) (hs : ∀ x y, w x y = w y x)
    (hv : Continuous v) (hn : energy μ v = 1) (he : ∀ x, evolve μ w v x = 1 * v x)
    {r : ℝ} (h : ∀ f, Continuous f → (∫ x, v x * f x ∂μ) = 0 →
      energy μ (evolve μ w f) ≤ r ^ 2 * energy μ f) (n : ℕ) :
    mass μ (residual μ w v n) ≤ (r ^ 2) ^ n * mass μ (residual μ w v 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc := continuous_slab μ hw n
    have hd (i : ℕ) : Continuous (Function.uncurry (residual μ w v i)) :=
      subtract_cont (continuous_slab μ hw i) hv 1
    have ho (x) : (∫ y, v y * residual μ w v n x y ∂μ) = 0 := by
      have hvv : (∫ y, v y * v y ∂μ) = 1 := by simp_rw [← sq]; exact hn
      simp_rw [mul_comm (v _) (residual μ w v n x _)]
      change evolve μ (subtractMode (slab μ w n) v 1) v x = 0
      rw [subtract_evolve μ hc hv 1 hv, slab_wave μ hw hv he, hvv, one_pow, mul_one, sub_self]
    have ht (x) : evolve μ w (residual μ w v n x) = residual μ w v (n+1) x := by
      funext y
      have hy : Continuous (w y) := hw.comp (continuous_const.prodMk continuous_id)
      have hx : Continuous (slab μ w n x) := hc.comp (continuous_const.prodMk continuous_id)
      have hh : evolve μ w (slab μ w n x) y = slab μ w (n+1) x y := by
        rw [slab_symm μ hw hs (n+1) x y, slab]
        unfold joinSlabs evolve
        simp_rw [slab_symm μ hw hs n x]
      calc
        _ = evolve μ w (slab μ w n x) y - v x * evolve μ w v y := by
          unfold evolve
          erw [← integral_const_mul, ← integral_sub (integrable_of_continuous_compact μ (hy.mul hx))
            ((integrable_of_continuous_compact μ (hy.mul hv)).const_mul _)]
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only [residual, subtractMode, Pi.mul_apply]
          ring
        _ = _ := by rw [hh, he]; simp only [residual, subtractMode, one_mul]
    rw [pow_succ', mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (sq_nonneg r))
    rw [← rows_total μ (hd (n+1)), ← rows_total μ (hd n), ← integral_const_mul]
    refine integral_mono (integrable_of_continuous_compact μ (rows_cont μ (hd (n+1))))
      ((integrable_of_continuous_compact μ (rows_cont μ (hd n))).const_mul _) fun x ↦ ?_
    change energy μ (residual μ w v (n+1) x) ≤ r ^ 2 * energy μ (residual μ w v n x)
    rw [← ht]
    exact h _ ((hd n).comp (continuous_const.prodMk continuous_id)) (ho x)

def testArc (w : Y → Y → ℝ) (m : ℕ) (F : Y × Y → ℝ) (p : Y × Y) :=
  slab μ w m p.1 p.2 * F p

def periodic (w : Y → Y → ℝ) (m n : ℕ) (F : Y × Y → ℝ) :=
  ∫ p : Y × Y, testArc μ w m F p * slab μ w n p.1 p.2 ∂μ.prod μ

def ground (w : Y → Y → ℝ) (v : Y → ℝ) (m : ℕ) (F : Y × Y → ℝ) :=
  ∫ p : Y × Y, testArc μ w m F p * (v p.1 * v p.2) ∂μ.prod μ

theorem price_return (hw : Continuous (Function.uncurry w)) (hv : Continuous v)
    (m n : ℕ) {F : Y × Y → ℝ} (hf : Continuous F) :
    (periodic μ w m n F - ground μ w v m F) ^ 2 ≤
      energy (μ.prod μ) (testArc μ w m F) * mass μ (residual μ w v n) := by
  have ha : Continuous (testArc μ w m F) := (continuous_slab μ hw m).mul hf
  have hb := continuous_slab μ hw n
  have hc : Continuous (fun p : Y × Y ↦ v p.1 * v p.2) :=
    (hv.comp continuous_fst).mul (hv.comp continuous_snd)
  have hr : Continuous (Function.uncurry (residual μ w v n)) := subtract_cont hb hv 1
  have he : periodic μ w m n F - ground μ w v m F =
      ∫ p, testArc μ w m F p * residual μ w v n p.1 p.2 ∂μ.prod μ := by
    unfold periodic ground
    erw [← integral_sub (integrable_of_continuous_compact _ (ha.mul hb))
      (integrable_of_continuous_compact _ (ha.mul hc))]
    simp only [residual, subtractMode, one_mul, mul_sub, Pi.mul_apply, Function.uncurry]
  rw [he]
  simpa only [energy, mass, sq, Function.uncurry] using integral_mul_sq_le (μ.prod μ) ha hr

theorem return_limit (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hs : ∀ x y, w x y = w y x) (hv : Continuous v) (hv' : ∀ x, 0 < v x)
    (hn : energy μ v = 1) (he : ∀ x, evolve μ w v x = 1 * v x)
    (m : ℕ) {F : Y × Y → ℝ} (hf : Continuous F) :
    Tendsto (fun n ↦ periodic μ w m n F) atTop (𝓝 (ground μ w v m F)) := by
  obtain ⟨r,hr,hr',h⟩ := finite_contraction μ hw hp hs hv hv' hn zero_lt_one he
  have hh : r ^ 2 < 1 := by nlinarith
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hh
  have ha := ((ht.mul_const (mass μ (residual μ w v 0))).const_mul
    (energy (μ.prod μ) (testArc μ w m F))).sqrt
  simp only [zero_mul, mul_zero, Real.sqrt_zero] at ha
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ha)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((price_return μ hw hv m n hf).trans
    (mul_le_mul_of_nonneg_left (return_bound μ hw hs hv hn he h n) (energy_nonneg _ _)))

theorem ground_pair (hw : Continuous (Function.uncurry w)) (hv : Continuous v)
    (m : ℕ) {a b : Y → ℝ} (ha : Continuous a) (hb : Continuous b) :
    ground μ w v m (fun p ↦ a p.1 * b p.2) =
      ∫ x, (v x * a x) * (evolve μ w)^[m+1] (fun y ↦ v y * b y) x ∂μ := by
  have hc : Continuous (fun p : Y × Y ↦ a p.1 * b p.2) :=
    (ha.comp continuous_fst).mul (hb.comp continuous_snd)
  have hd : Continuous (fun p : Y × Y ↦ v p.1 * v p.2) :=
    (hv.comp continuous_fst).mul (hv.comp continuous_snd)
  unfold ground
  erw [integral_prod _ (integrable_of_continuous_compact _
    (((continuous_slab μ hw m).mul hc).mul hd)), evolve_iterate μ hw (hv.mul hb)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  unfold evolve
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [testArc, Pi.mul_apply, Function.uncurry]
  ring

theorem ground_one (hw : Continuous (Function.uncurry w)) (hv : Continuous v)
    (hn : energy μ v = 1) (he : ∀ x, evolve μ w v x = 1 * v x) (m : ℕ) :
    ground μ w v m (fun _ ↦ 1) = 1 := by
  have h := ground_pair μ hw hv m (a := fun _ ↦ 1) (b := fun _ ↦ 1)
    continuous_const continuous_const
  simp only [mul_one, power_wave μ he, one_pow, one_mul, ← sq] at h
  exact h.trans hn

end Return

set_option synthInstance.maxSize 512
section Fields

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]
local notation "G" => SU2Group
local notation "X" => (Link3D S → G)
local notation "σ" => sliceHaar3D G S
local notation "K" t:max => wilsonLayer su2GaugeCarrier t S

def divided (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (t l : ℝ) (x y : Link3D S → G) :=
  wilsonLayer su2GaugeCarrier t S x y / l

variable {t l : ℝ} {v : (Link3D S → SU2Group) → ℝ}
local notation "W" => divided S t l

theorem divided_ct (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (t l : ℝ) :
    Continuous (Function.uncurry (divided S t l)) :=
  (wilsonLayer_continuous su2GaugeCarrier t S).div_const l

theorem divided_symm (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (t l : ℝ)
    (x y : Link3D S → G) : divided S t l x y = divided S t l y x := by
  unfold divided
  rw [wilsonLayer_symm su2GaugeCarrier t S x y]

theorem divided_wave (hl : 0 < l) (he : ∀ x, evolve σ (K t) v x = l * v x) (x) :
    evolve σ W v x = 1 * v x := by
  change (evolve σ W)^[1] v x = _
  rw [show (evolve σ W)^[1] v x = (evolve σ (K t))^[1] v x / l ^ 1 from
    scaled_iterate σ (K t) l v 1 x]
  simp only [Function.iterate_one, he, pow_one, one_mul, mul_div_cancel_left₀ _ hl.ne']

def cuts (S : Fin 3 → ℕ) (m n : ℕ) (U : Link4D (cons4 (n + m + 1 + 1) S) → G) :=
  (sliceAt ((ZMod.finEquiv (n + m + 1 + 1)) 0) U,
    sliceAt ((ZMod.finEquiv (n + m + 1 + 1)) (mid m n).succ) U)

variable (m n : ℕ)
local notation "N" => cons4 (n + m + 1 + 1) S
local notation "B" => wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq t

theorem marked (_hl : 0 < l) {F : X × X → ℝ} (hf : Continuous F) :
    (∫ U, B U * F (cuts S m n U) ∂linkHaar4D G N) / l ^ (n + m + 1 + 1) =
      periodic σ W m n F := by
  have hw := divided_ct S t l
  unfold cuts
  rw [wilson_cycle su2GaugeCarrier t S (n + m + 1 + 1) _ _ F hf]
  rw [← integral_div]
  have h (f : ZMod (n + m + 1 + 1) → X) : (∏ i, (K t) (f i) (f (i+1))) *
      F (f ((ZMod.finEquiv (n + m + 1 + 1)) 0), f ((ZMod.finEquiv (n + m + 1 + 1))
        (mid m n).succ)) / l ^ (n + m + 1 + 1) =
      (∏ i, W (f i) (f (i+1))) * F (f ((ZMod.finEquiv (n + m + 1 + 1)) 0),
        f ((ZMod.finEquiv (n + m + 1 + 1)) (mid m n).succ)) := by
    unfold divided
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ZMod.card,
      div_mul_eq_mul_div]
  simp_rw [h]
  rw [cycle_with_cuts σ hw (n+m+1) (mid m n) F hf]
  have hc : Continuous (testArc σ W m F) := (continuous_slab σ hw m).mul hf
  unfold periodic
  erw [integral_prod _ (integrable_of_continuous_compact _ (hc.mul (continuous_slab σ hw n)))]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  refine (marked_chain σ hw m n x x (fun y ↦ F (x,y))
    (hf.comp (continuous_const.prodMk continuous_id))).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [testArc, Pi.mul_apply, Function.uncurry]
  rw [slab_symm σ hw (divided_symm S t l) n y x]
  ring

def expectation (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (t : ℝ) (m n : ℕ)
    (F : (Link3D S → G) × (Link3D S → G) → ℝ) :=
  ymExpect4D G su2GaugeCarrier.wilsonPlaq t (cons4 (n + m + 1 + 1) S) (fun U ↦ F (cuts S m n U))

theorem ratio_eq (hl : 0 < l) {F : X × X → ℝ} (hf : Continuous F) :
    expectation S t m n F = periodic σ W m n F / periodic σ W m n (fun _ ↦ 1) := by
  rw [← marked m n hl hf, ← marked m n hl (F := fun _ ↦ 1) continuous_const]
  simp only [mul_one, div_div_div_cancel_right₀ (pow_ne_zero (n + m + 1 + 1) hl.ne')]
  rfl

theorem vacuum_limit (hl : 0 < l) (hv : Continuous v) (hp : ∀ x, 0 < v x)
    (hn : energy σ v = 1) (he : ∀ x, evolve σ (K t) v x = l * v x)
    {F : X × X → ℝ} (hf : Continuous F) :
    Tendsto (fun k ↦ expectation S t m k F) atTop (𝓝 (ground σ W v m F)) := by
  have hw := divided_ct S t l
  have hw' : ∀ x y, 0 < W x y := fun x y ↦ div_pos (wilsonLayer_pos su2GaugeCarrier t S x y) hl
  have hs := divided_symm S t l
  have hg := divided_wave hl he
  have h := return_limit σ hw hw' hs hv hp hn hg m hf
  have h₀ := return_limit σ hw hw' hs hv hp hn hg m (F := fun _ ↦ 1) continuous_const
  rw [ground_one σ hw hv hn hg] at h₀
  simp_rw [ratio_eq m _ hl hf]
  have hd := h.div h₀ one_ne_zero
  rw [div_one] at hd
  exact hd

end Fields
end Aperanton.WilsonSquareSignal
