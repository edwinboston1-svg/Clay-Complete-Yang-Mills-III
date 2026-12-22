import Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D

/-!
# Local Metropolis energies from a single Wilson transfer

Replace each temporal interaction by a positive weight followed by a
geometric number of small independent rotations. The incoming law and
the conditional prediction both change. The forward map on functions
is the inverse of twice the identity minus the rotation average.
Its adjoint inverse on the product of temporal factors acts on one
factor at a time.

The exact loss of predicted square at each insertion is the sum of two
squares. They control the Metropolis energy on either side of that
insertion. The sum over links at a random cut has a constant independent
of the coupling, the degree and the number of links.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open scoped NNReal
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D
  (pair pair_pos pair_action pair_marginal Invariant weight weight_nn weighted_edges energy)
open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D (mean mean_cont)
open Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D (sum_rawSliceFeat_mul)

namespace Aperanton.GeometricLinkRotationsAndTheWilsonTransferEnergy4D

local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "μG" => probHaar G

private lemma cInt {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Inversion

variable {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y] [CompactSpace Y]
variable (u : Y → G → Y) (hu : Continuous (Function.uncurry u))

def act (f : Y → ℝ) (x : Y) := ∫ z, f (u x z) ∂μG

include hu in
theorem act_cont {f : Y → ℝ} (hf : Continuous f) : Continuous (act u f) :=
  continuous_integral_compact μG (fun x z ↦ f (u x z)) (hf.comp hu)

def half (hu : Continuous (Function.uncurry u)) (f : C(Y, ℝ)) (h : C(Y, ℝ)) : C(Y, ℝ) :=
  ⟨fun x ↦ (f x + act u h x) / 2,
    (f.continuous.add (act_cont u hu h.continuous)).div_const _⟩

theorem halve (f : C(Y, ℝ)) : ContractingWith (1 / 2 : ℝ≥0) (half u hu f) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g h ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  refine (ContinuousMap.dist_le (by positivity)).mpr fun x ↦ ?_
  have hv : Continuous (u x) := hu.comp (continuous_const.prodMk continuous_id)
  have hd : |act u g x - act u h x| ≤ dist g h := by
    unfold act
    erw [← integral_sub (cInt (g.continuous.comp hv)) (cInt (h.continuous.comp hv))]
    refine abs_integral_le_integral_abs.trans ?_
    have hc := (g.continuous.comp hv).sub (h.continuous.comp hv)
    refine (integral_mono (cInt hc.abs)
      (cInt (continuous_const (y := dist g h))) (fun z ↦ ?_)).trans_eq ?_
    · exact Real.dist_eq _ _ ▸ ContinuousMap.dist_apply_le_dist (f := g) (g := h) (u x z)
    · simp
  rw [Real.dist_eq]
  change |(f x + act u g x) / 2 - (f x + act u h x) / 2| ≤ _
  rw [show (f x + act u g x) / 2 - (f x + act u h x) / 2 =
      (act u g x - act u h x) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hd]

def solve (hu : Continuous (Function.uncurry u)) (f : C(Y, ℝ)) : C(Y, ℝ) :=
  ContractingWith.fixedPoint _ (halve u hu f)

def undo (hu : Continuous (Function.uncurry u)) (f : C(Y, ℝ)) : C(Y, ℝ) :=
  ⟨fun x ↦ 2 * f x - act u f x, (continuous_const.mul f.continuous).sub
    (act_cont u hu f.continuous)⟩

theorem solve_eq (f : C(Y, ℝ)) (x : Y) :
    2 * solve u hu f x = f x + act u (solve u hu f) x := by
  have h := congrArg (fun g : C(Y, ℝ) ↦ g x) (halve u hu f).fixedPoint_isFixedPt
  change (f x + act u (solve u hu f) x) / 2 = solve u hu f x at h
  linarith only [h]

theorem undo_solve (f : C(Y, ℝ)) : undo u hu (solve u hu f) = f := by
  ext x
  exact sub_eq_of_eq_add (solve_eq u hu f x)

theorem solve_undo (f : C(Y, ℝ)) : solve u hu (undo u hu f) = f := by
  symm
  apply (halve u hu (undo u hu f)).fixedPoint_unique
  ext x
  change (2 * f x - act u f x + act u f x) / 2 = f x
  ring

theorem solve_pos (f : C(Y, ℝ)) (hf : ∀ x, 0 < f x) (x) : 0 < solve u hu f x := by
  let v := solve u hu f
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn ⟨x, Set.mem_univ x⟩ v.continuous.continuousOn
  have h : v y ≤ act u v y := by
    have hv : Continuous (u y) := hu.comp (continuous_const.prodMk continuous_id)
    have h' := integral_mono (μ := μG) (cInt (continuous_const (y := v y)))
      (cInt (v.continuous.comp hv)) (fun z ↦ hy (Set.mem_univ (u y z)))
    simpa [act, Function.comp_def] using h'
  have he : 2 * v y = f y + act u v y := solve_eq u hu f y
  exact lt_of_lt_of_le (by linarith only [h, he, hf y] : 0 < v y) (hy (Set.mem_univ x))

variable (v : Y → G → Y) (hv : Continuous (Function.uncurry v))

omit [FirstCountableTopology Y] [CompactSpace Y] in
include hu hv in
theorem act_comm (h : ∀ x z w, v (u x z) w = u (v x w) z) (f : C(Y, ℝ)) (x : Y) :
    act u (act v f) x = act v (act u f) x := by
  have hx : Continuous (u x) := hu.comp (continuous_const.prodMk continuous_id)
  unfold act
  rw [integral_integral_swap]
  · simp_rw [h]
  · exact cInt (f.continuous.comp (hv.comp ((hx.comp continuous_fst).prodMk continuous_snd)))

include hu in
theorem act_undo (f : C(Y, ℝ)) (x : Y) :
    act u (undo v hv f) x = 2 * act u f x - act u (act v f) x := by
  have hx : Continuous (u x) := hu.comp (continuous_const.prodMk continuous_id)
  change ∫ z, 2 * f (u x z) - act v f (u x z) ∂μG = _
  rw [integral_sub, integral_const_mul]
  · rfl
  · exact cInt (continuous_const.mul (f.continuous.comp hx))
  · exact cInt ((act_cont v hv f.continuous).comp hx)

theorem solve_comm (h : ∀ x z w, v (u x z) w = u (v x w) z) (f : C(Y, ℝ)) :
    solve u hu (solve v hv f) = solve v hv (solve u hu f) := by
  have he (g : C(Y, ℝ)) : undo v hv (undo u hu g) = undo u hu (undo v hv g) := by
    ext x
    change 2 * (2 * g x - act u g x) - act v (undo u hu g) x =
      2 * (2 * g x - act v g x) - act u (undo v hv g) x
    rw [act_undo v hv u hu, act_undo u hu v hv, act_comm u hu v hv h]
    ring
  have hi : Function.Injective (undo u hu) := Function.LeftInverse.injective (solve_undo u hu)
  have hj : Function.Injective (undo v hv) := Function.LeftInverse.injective (solve_undo v hv)
  apply hi
  apply hj
  rw [undo_solve, undo_solve, he, undo_solve, undo_solve]

end Inversion

variable {S : Fin 3 → ℕ}

local notation "X" => Config S
local notation "Z" => Link3D S
local notation "μS" => sliceHaar3D G S

section Sweep

variable (g : Link3D S → C(G, G))

def move (e : Z) (z : G) : X := fun i ↦ if i = e then g e z else 1

def turn (e : Z) (x : X) (z : G) := x * move g e z

theorem move_cont (e : Z) : Continuous (move g e) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = e
  · simp only [move, hi, ↓reduceIte]
    exact (g e).continuous
  · simp only [move, hi, ↓reduceIte]
    exact continuous_const

theorem turn_cont (e : Z) : Continuous (Function.uncurry (turn g e)) :=
  continuous_fst.mul ((move_cont g e).comp continuous_snd)

variable [∀ i, NeZero (S i)]

def smooth (e : Z) : Function.End C(X, ℝ) := solve (turn g e) (turn_cont g e)

theorem smooth_eq (e : Z) (f : C(X, ℝ)) (x : X) :
    2 * smooth g e f x = f x + act (turn g e) (smooth g e f) x :=
  solve_eq (turn g e) (turn_cont g e) f x

theorem smooth_comm (e i : Z) : Commute (smooth g e) (smooth g i) := by
  by_cases hi : i = e
  · rw [hi]
  change (smooth g e * smooth g i) = (smooth g i * smooth g e)
  funext f
  apply solve_comm
  intro x z w
  funext j
  by_cases h : j = i
  · simp [turn, move, h, hi]
  · simp [turn, move, h]

def sweep (a : Finset Z) : Function.End C(X, ℝ) :=
  Finset.noncommProd a (smooth g) (fun e _ i _ _ ↦ smooth_comm g e i)

theorem sweep_empty (f : C(X, ℝ)) : sweep g ∅ f = f := by
  exact congrArg (fun z : Function.End C(X, ℝ) ↦ z f)
    (Finset.noncommProd_empty (smooth g) (fun i _ j _ _ ↦ smooth_comm g i j))

theorem sweep_insert {a : Finset Z} {e : Z} (he : e ∉ a) (f : C(X, ℝ)) :
    sweep g (insert e a) f = smooth g e (sweep g a f) := by
  exact congrArg (fun z : Function.End C(X, ℝ) ↦ z f)
    (Finset.noncommProd_insert_of_notMem a e (smooth g)
      (fun i _ j _ _ ↦ smooth_comm g i j) he)

theorem sweep_pos (a : Finset Z) (f : C(X, ℝ)) (hf : ∀ x, 0 < f x) :
    ∀ x, 0 < sweep g a f x := by
  induction a using Finset.induction_on with
  | empty => rw [sweep_empty]; exact hf
  | @insert e a he ih =>
    rw [sweep_insert g he]
    exact solve_pos _ (turn_cont g e) _ ih

end Sweep

section Price

variable [∀ i, NeZero (S i)]
variable (g : Link3D S → C(G, G)) (e : Link3D S)

def quad (h a f : X → ℝ) := ∫ x, h x * (a x * f x ^ 2) ∂μS

def price (h a f : X → ℝ) :=
  ∫ x, ∫ z, min (h x * a x) (h (turn g e x z) * a (turn g e x z)) *
    (f x - f (turn g e x z)) ^ 2 ∂μG ∂μS

def residual (h a f v : X → ℝ) (x : X) := h x * a x * (f x - v x) ^ 2

def jump (h b v : X → ℝ) (x : X) (z : G) :=
  h x * b (turn g e x z) * (v x - v (turn g e x z)) ^ 2

variable {h d a b f v : Config S → ℝ}

omit [∀ i, NeZero (S i)] in
theorem turn_right (x : X) : Continuous (turn g e x) :=
  continuous_const.mul (move_cont g e)

omit [∀ i, NeZero (S i)] in
theorem jump_cont (hh : Continuous h) (hb : Continuous b) (hv : Continuous v) :
    Continuous (Function.uncurry (jump g e h b v)) :=
  ((hh.comp continuous_fst).mul (hb.comp (turn_cont g e))).mul
    (((hv.comp continuous_fst).sub (hv.comp (turn_cont g e))).pow 2)

omit [∀ i, NeZero (S i)] in
theorem residual_cont (hh : Continuous h) (ha : Continuous a) (hf : Continuous f)
    (hv : Continuous v) : Continuous (residual h a f v) :=
  (hh.mul ha).mul ((hf.sub hv).pow 2)

omit [∀ i, NeZero (S i)] in
theorem price_cont (hh : Continuous h) (ha : Continuous a) (hf : Continuous f) :
    Continuous (fun r : X × G ↦ min (h r.1 * a r.1)
      (h (turn g e r.1 r.2) * a (turn g e r.1 r.2)) *
      (f r.1 - f (turn g e r.1 r.2)) ^ 2) :=
  (((hh.mul ha).comp continuous_fst).min ((hh.mul ha).comp (turn_cont g e))).mul
    (((hf.comp continuous_fst).sub (hf.comp (turn_cont g e))).pow 2)

omit [∀ i, NeZero (S i)] in
theorem variance_identity (hb : Continuous b) (hv : Continuous v)
    (ha : ∀ y, 2 * b y = a y + act (turn g e) b y)
    (hf : ∀ y, 2 * (b y * v y) = a y * f y + act (turn g e) (fun x ↦ b x * v x) y)
    (h : X → ℝ) (x : X) :
    h x * (a x * f x ^ 2) -
      h x * (2 * (b x * v x ^ 2) - act (turn g e) (fun y ↦ b y * v y ^ 2) x) =
    residual h a f v x + ∫ z, jump g e h b v x z ∂μG := by
  have hc := hb.comp (turn_right g e x)
  have hw := hv.comp (turn_right g e x)
  have he (z) : jump g e h b v x z = h x *
      (v x ^ 2 * b (turn g e x z) -
        2 * v x * (b (turn g e x z) * v (turn g e x z)) +
          b (turn g e x z) * v (turn g e x z) ^ 2) := by unfold jump; ring
  simp_rw [he]
  rw [integral_const_mul, integral_add, integral_sub, integral_const_mul, integral_const_mul]
  · have ha' := ha x
    have hf' := hf x
    unfold residual act at *
    linarith only [congrArg (h x * v x ^ 2 * ·) ha', congrArg (2 * h x * v x * ·) hf']
  · exact cInt (continuous_const.mul hc)
  · exact cInt (continuous_const.mul (hc.mul hw))
  · exact cInt ((continuous_const.mul hc).sub (continuous_const.mul (hc.mul hw)))
  · exact cInt (hc.mul (hw.pow 2))

structure Update (h d a b f v : X → ℝ) : Prop where
  ch : Continuous h
  cd : Continuous d
  ca : Continuous a
  cb : Continuous b
  cf : Continuous f
  cv : Continuous v
  ph : ∀ x, 0 < h x
  pd : ∀ x, 0 < d x
  pa : ∀ x, 0 < a x
  pb : ∀ x, 0 < b x
  row : ∀ x, d x ≤ 2 * h x
  step : ∀ x z, 2 * h (turn g e x z) ≤ 3 * h x
  mass : ∀ x, 2 * b x = a x + act (turn g e) b x
  mean : ∀ x, 2 * (b x * v x) = a x * f x + act (turn g e) (fun y ↦ b y * v y) x
  adjoint : ∀ F : X → ℝ, Continuous F →
    ∫ x, d x * F x ∂μS = ∫ x, h x * (2 * F x - act (turn g e) F x) ∂μS

variable {g e}

theorem Update.decompose (U : Update g e h d a b f v) :
    quad h a f - quad d b v =
      ∫ x, residual h a f v x + ∫ z, jump g e h b v x z ∂μG ∂μS := by
  have hw : Continuous (fun y ↦ b y * v y ^ 2) := U.cb.mul (U.cv.pow 2)
  unfold quad
  rw [U.adjoint _ hw, ← integral_sub]
  · exact integral_congr_ae (Eventually.of_forall (variance_identity g e U.cb U.cv U.mass U.mean h))
  · exact cInt (U.ch.mul (U.ca.mul (U.cf.pow 2)))
  · exact cInt (U.ch.mul ((continuous_const.mul hw).sub (act_cont _ (turn_cont g e) hw)))

theorem Update.le_new (U : Update g e h d a b f v) (x : X) : a x ≤ 2 * b x := by
  rw [U.mass]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ (U.pb _).le)

theorem Update.le_jump (U : Update g e h d a b f v) (x : X) (z : G) :
    max (h (turn g e x z) * a (turn g e x z)) (d (turn g e x z) * b (turn g e x z)) ≤
      3 * (h x * b (turn g e x z)) := by
  let y := turn g e x z
  have hl : 2 * h y * b y ≤ 3 * (h x * b y) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (U.step x z) (U.pb y).le
  exact max_le ((mul_le_mul_of_nonneg_left (U.le_new y) (U.ph y).le).trans
    ((by ring : h y * (2 * b y) = 2 * h y * b y).le.trans hl))
    ((mul_le_mul_of_nonneg_right (U.row y) (U.pb y).le).trans hl)

theorem three (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
  linarith only [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

theorem Update.both (U : Update g e h d a b f v) (x : X) (z : G) :
    let y := turn g e x z
    max (min (h x * a x) (h y * a y) * (f x - f y) ^ 2)
        (min (d x * b x) (d y * b y) * (v x - v y) ^ 2) ≤
      3 * residual h a f v x + 3 * residual h a f v y + 9 * jump g e h b v x z := by
  intro y
  let l := min (h x * a x) (h y * a y)
  have hl : 0 ≤ l := le_min (mul_pos (U.ph _) (U.pa _)).le (mul_pos (U.ph _) (U.pa _)).le
  obtain ⟨ha, hb⟩ := max_le_iff.mp (U.le_jump x z)
  have hp := mul_le_mul_of_nonneg_right (min_le_left (h x * a x) (h y * a y))
    (sq_nonneg (f x - v x))
  have hq := mul_le_mul_of_nonneg_right (min_le_right (h x * a x) (h y * a y))
    (sq_nonneg (f y - v y))
  have hr := mul_le_mul_of_nonneg_right ((min_le_right (h x * a x) (h y * a y)).trans ha)
    (sq_nonneg (v x - v y))
  have hs := mul_le_mul_of_nonneg_right ((min_le_right (d x * b x) (d y * b y)).trans hb)
    (sq_nonneg (v x - v y))
  have he := mul_le_mul_of_nonneg_left (three (f x - v x) (v x - v y) (v y - f y)) hl
  have hrn (w) : 0 ≤ residual h a f v w :=
    mul_nonneg (mul_pos (U.ph _) (U.pa _)).le (sq_nonneg _)
  have hj : 0 ≤ jump g e h b v x z :=
    mul_nonneg (mul_pos (U.ph _) (U.pb _)).le (sq_nonneg _)
  apply max_le
  · unfold residual jump
    unfold l at he
    dsimp [y] at *
    linarith only [he, hp, hq, hr]
  · have hv := hrn x
    have hw := hrn y
    unfold jump at hj ⊢
    unfold residual at hv hw ⊢
    dsimp only [y] at hs hw ⊢
    linarith only [hs, hj, hv, hw]

theorem Update.estimate (U : Update g e h d a b f v) :
    max (price g e h a f) (price g e d b v) ≤ 9 * (quad h a f - quad d b v) := by
  let A := residual h a f v
  let B := jump g e h b v
  have hc : Continuous A := residual_cont U.ch U.ca U.cf U.cv
  have hb : Continuous (Function.uncurry B) := jump_cont g e U.ch U.cb U.cv
  have hv : Continuous (fun r : X × G ↦ A (turn g e r.1 r.2)) := hc.comp (turn_cont g e)
  let cost := fun x z ↦ 3 * A x + 3 * A (turn g e x z) + 9 * B x z
  have hu : Continuous (Function.uncurry cost) :=
    ((continuous_const.mul (hc.comp continuous_fst)).add (continuous_const.mul hv)).add
      (continuous_const.mul hb)
  have aux (w : X → G → ℝ) (hw : Continuous (Function.uncurry w))
      (hle : ∀ x z, w x z ≤ cost x z) :
      ∫ x, ∫ z, w x z ∂μG ∂μS ≤ ∫ x, ∫ z, cost x z ∂μG ∂μS := by
    erw [← integral_prod _ (cInt hw), ← integral_prod _ (cInt hu)]
    exact integral_mono (cInt hw) (cInt hu) (fun r ↦ hle r.1 r.2)
  have h₁ : price g e h a f ≤ ∫ x, ∫ z, cost x z ∂μG ∂μS :=
    aux _ (price_cont g e U.ch U.ca U.cf) (fun x z ↦ le_trans (le_max_left _ _) (U.both x z))
  have h₂ : price g e d b v ≤ ∫ x, ∫ z, cost x z ∂μG ∂μS :=
    aux _ (price_cont g e U.cd U.cb U.cv) (fun x z ↦ le_trans (le_max_right _ _) (U.both x z))
  refine (max_le h₁ h₂).trans ?_
  have ha : ∫ x, ∫ z, A (turn g e x z) ∂μG ∂μS = ∫ x, A x ∂μS := by
    let _ : Measure.IsMulRightInvariant μS := by unfold sliceHaar3D; infer_instance
    rw [integral_integral_swap]
    · simp_rw [turn, integral_mul_right_eq_self A, integral_const, probReal_univ, one_smul]
    · exact cInt hv
  have hp (x) : ∫ z, cost x z ∂μG =
      3 * A x + 3 * (∫ z, A (turn g e x z) ∂μG) + 9 * ∫ z, B x z ∂μG := by
    have hcx := hc.comp (turn_right g e x)
    have hbx : Continuous (B x) := hb.comp (continuous_const.prodMk continuous_id)
    unfold cost
    rw [integral_add, integral_add, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul]
    · exact cInt continuous_const
    · exact cInt (continuous_const.mul hcx)
    · exact cInt (continuous_const.add (continuous_const.mul hcx))
    · exact cInt (continuous_const.mul hbx)
  have ht := continuous_integral_compact μG (fun x z ↦ A (turn g e x z)) hv
  have hm := continuous_integral_compact μG B hb
  simp_rw [hp]
  rw [U.decompose]
  change _ ≤ 9 * ∫ x, A x + ∫ z, B x z ∂μG ∂μS
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
    ha, integral_add (cInt hc) (cInt hm)]
  · have hn : 0 ≤ ∫ x, A x ∂μS := integral_nonneg fun x ↦
      mul_nonneg (mul_pos (U.ph _) (U.pa _)).le (sq_nonneg _)
    linarith only [hn]
  · exact cInt (continuous_const.mul hc)
  · exact cInt (continuous_const.mul ht)
  · exact cInt ((continuous_const.mul hc).add (continuous_const.mul ht))
  · exact cInt (continuous_const.mul hm)

end Price

section Dual

variable [∀ i, NeZero (S i)]
variable (g : Link3D S → C(G, G)) (e : Link3D S)

def reverse (x : X) (z : G) := x * (move g e z)⁻¹

omit [∀ i, NeZero (S i)] in
theorem reverse_cont : Continuous (Function.uncurry (reverse g e)) :=
  continuous_fst.mul ((move_cont g e).comp continuous_snd).inv

theorem dual_act {h f : X → ℝ} (hh : Continuous h) (hf : Continuous f) :
    ∫ x, act (reverse g e) h x * f x ∂μS = ∫ x, h x * act (turn g e) f x ∂μS := by
  let _ : Measure.IsMulRightInvariant μS := by unfold sliceHaar3D; infer_instance
  have he (z) : ∫ x, h (reverse g e x z) * f x ∂μS = ∫ x, h x * f (turn g e x z) ∂μS := by
    rw [← integral_mul_right_eq_self (fun x ↦ h (reverse g e x z) * f x) (move g e z)]
    simp only [reverse, turn, mul_inv_cancel_right]
  unfold act
  simp_rw [← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap, integral_integral_swap (μ := μS)
    (f := fun x z ↦ h x * f (turn g e x z))]
  · simp_rw [he]
  · exact cInt ((hh.comp continuous_fst).mul (hf.comp (turn_cont g e)))
  · exact cInt ((hh.comp (reverse_cont g e)).mul (hf.comp continuous_fst))

theorem dual {h d : X → ℝ} (hh : Continuous h)
    (hd : ∀ x, d x = 2 * h x - act (reverse g e) h x)
    (f : X → ℝ) (hf : Continuous f) :
    ∫ x, d x * f x ∂μS = ∫ x, h x * (2 * f x - act (turn g e) f x) ∂μS := by
  have he (x) : d x * f x = h x * (2 * f x) - act (reverse g e) h x * f x := by rw [hd]; ring
  simp_rw [he, mul_sub]
  rw [integral_sub, dual_act g e hh hf, integral_sub]
  · exact cInt (hh.mul (continuous_const.mul hf))
  · exact cInt (hh.mul (act_cont _ (turn_cont g e) hf))
  · exact cInt (hh.mul (continuous_const.mul hf))
  · exact cInt ((act_cont _ (reverse_cont g e) hh).mul hf)

end Dual

private lemma onPair {Y D : Type} [TopologicalSpace Y] [TopologicalSpace D]
    {f : Y → Y → ℝ} (hf : Continuous (Function.uncurry f)) {u v : D → Y}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun x ↦ f (u x) (v x)) :=
  hf.comp (hu.prodMk hv)

private lemma swapped {Y : Type} [TopologicalSpace Y] {f : Y → Y → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous (Function.uncurry (fun y x ↦ f x y)) :=
  hf.comp continuous_swap

section Factors

variable (g : Link3D S → C(G, G)) (t : ℝ) (k : ℕ)

def bond (t : ℝ) (k : ℕ) (x y : G) := wPoly G R t k (x * y⁻¹)

def LocalStep (g : Z → C(G, G)) (t : ℝ) (k : ℕ) : Prop :=
  ∀ e z x y, 2 * bond t k x (y * g e z) ≤ 3 * bond t k x y ∧
    2 * bond t k x (y * (g e z)⁻¹) ≤ 3 * bond t k x y

def adjusted (e : Z) (x y : G) :=
  2 * bond t k x y - ∫ z, bond t k x (y * (g e z)⁻¹) ∂μG

theorem bond_cont : Continuous (Function.uncurry (bond t k)) :=
  (continuous_wPoly G R t k).comp (continuous_fst.mul continuous_snd.inv)

theorem adjusted_cont (e : Z) : Continuous (Function.uncurry (adjusted g t k e)) :=
  (continuous_const.mul (bond_cont t k)).sub
    (continuous_integral_compact μG (fun (p : G × G) z ↦ bond t k p.1 (p.2 * (g e z)⁻¹))
      (onPair (bond_cont t k) (continuous_fst.comp continuous_fst)
        ((continuous_snd.comp continuous_fst).mul ((g e).continuous.comp continuous_snd).inv)))

variable {g t k}

theorem bond_pos (ht : 0 ≤ t) (k : ℕ) (x y : G) : 0 < bond t k x y :=
  zero_lt_one.trans_le (wPoly_bounds G R ht k _).1

theorem adjusted_bounds (ht : 0 ≤ t) (hg : LocalStep g t k) (e : Z) (x y : G) :
    0 < adjusted g t k e x y ∧ adjusted g t k e x y ≤ 2 * bond t k x y := by
  have hc : Continuous (fun z ↦ bond t k x (y * (g e z)⁻¹)) :=
    onPair (bond_cont t k) continuous_const (continuous_const.mul (g e).continuous.inv)
  have he : ∫ z, bond t k x (y * (g e z)⁻¹) ∂μG ≤ 3 * bond t k x y / 2 := by
    refine (integral_mono (cInt hc) (cInt (continuous_const (y := 3 * bond t k x y / 2)))
      (fun z ↦ ?_)).trans_eq ?_
    · linarith only [(hg e z x y).2]
    · simp
  unfold adjusted
  exact ⟨by linarith only [he, bond_pos ht k x y], sub_le_self _
    (integral_nonneg fun z ↦ (bond_pos ht k _ _).le)⟩

variable [∀ i, NeZero (S i)] {b : Modes S k}

def factor (g : Z → C(G, G)) (t : ℝ) (k : ℕ) (a : Finset Z) (e : Z) (x y : X) :=
  if e ∈ a then adjusted g t k e (x e) (y e) else bond t k (x e) (y e)

def left (t : ℝ) (b : Modes S k) (x : X) :=
  vacuum S t k b x * halfSpat3D G R t k x

def row (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (a : Finset Z) (x y : X) :=
  left t b x / gramTopEig G S R t k * ∏ i, factor g t k a i x y

local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k

theorem left_cont (t : ℝ) (b : Modes S k) : Continuous (left t b) :=
  (vacuum_cont S t k b).mul (continuous_halfSpat3D G R t k)

theorem left_pos (ht : 0 ≤ t) (hb : E b = Λ) (x : X) : 0 < left t b x :=
  mul_pos (vacuum_pos S t k ht hb x) (spatial_pos S t k ht x)

theorem row_joint (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (a : Finset Z) :
    Continuous (Function.uncurry (row g t b a)) := by
  refine (((left_cont t b).comp continuous_fst).div_const _).mul
    (continuous_finsetProd _ fun i _ ↦ ?_)
  have hx : Continuous (fun p : X × X ↦ p.1 i) := (continuous_apply i).comp continuous_fst
  have hy : Continuous (fun p : X × X ↦ p.2 i) := (continuous_apply i).comp continuous_snd
  by_cases h : i ∈ a
  · simp only [factor, h, ↓reduceIte]
    exact onPair (adjusted_cont g t k i) hx hy
  · simp only [factor, h, ↓reduceIte]
    exact onPair (bond_cont t k) hx hy

private lemma fixLeft {Y : Type} [TopologicalSpace Y] {f : Y → Y → ℝ}
    (hf : Continuous (Function.uncurry f)) (x) : Continuous (f x) :=
  hf.comp (continuous_const.prodMk continuous_id)

theorem row_cont (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (a : Finset Z) (x : X) :
    Continuous (row g t b a x) := fixLeft (row_joint g t b a) x

omit [∀ i, NeZero (S i)] in
theorem factor_pos (ht : 0 ≤ t) (hg : LocalStep g t k) (a : Finset Z) (e : Z) (x y : X) :
    0 < factor g t k a e x y := by
  unfold factor
  split
  · exact (adjusted_bounds ht hg e _ _).1
  · exact bond_pos ht k _ _

theorem row_pos (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k) (a : Finset Z)
    (x y : X) : 0 < row g t b a x y :=
  mul_pos (div_pos (left_pos ht hb x) (gramTopEig_pos G R ht S k))
    (Finset.prod_pos fun i _ ↦ factor_pos ht hg a i x y)

variable {a : Finset (Link3D S)} {e : Link3D S}

theorem isolate (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (he : e ∉ a) (x y : X) :
    ∃ c : ℝ, 0 < c ∧ row g t b a x y = c * bond t k (x e) (y e) ∧
      row g t b (insert e a) x y = c * adjusted g t k e (x e) (y e) ∧
      ∀ z : G, row g t b a x (y * move g e z) = c * bond t k (x e) (y e * g e z) ∧
        row g t b a x (y * (move g e z)⁻¹) = c * bond t k (x e) (y e * (g e z)⁻¹) := by
  let rest (d : Finset Z) (u : X) := ∏ i ∈ univ.erase e, factor g t k d i x u
  let c := left t b x / Λ * rest a y
  have hr (d : Finset Z) (u : X) : row g t b d x u =
      left t b x / Λ * rest d u * factor g t k d e x u := by
    unfold row rest
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ e)]
  have hm (u : X) (hu : ∀ i, i ≠ e → u i = y i) : rest a u = rest a y := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [factor, hu i (Finset.mem_erase.mp hi).1]
  have hi : rest (insert e a) y = rest a y := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [factor, (Finset.mem_erase.mp hi).1]
  refine ⟨c, mul_pos (div_pos (left_pos ht hb x) (gramTopEig_pos G R ht S k))
    (Finset.prod_pos fun i _ ↦ factor_pos ht hg a i x y), ?_, ?_, fun z ↦ ?_⟩
  · rw [hr]
    simp [factor, he, c]
  · rw [hr, hi]
    simp [factor, c]
  · rw [hr, hr, hm (y * move g e z) (fun i hi ↦ by simp [move, hi]),
      hm (y * (move g e z)⁻¹) (fun i hi ↦ by simp [move, hi])]
    simp [c, factor, he, move]

theorem row_update (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (he : e ∉ a) (x y : X) :
    row g t b (insert e a) x y = 2 * row g t b a x y -
      act (reverse g e) (row g t b a x) y ∧
    row g t b (insert e a) x y ≤ 2 * row g t b a x y ∧
    ∀ z, 2 * row g t b a x (turn g e y z) ≤ 3 * row g t b a x y := by
  obtain ⟨c, hc, h₀, h₁, h₂⟩ := isolate ht hb hg he x y
  rw [h₀, h₁]
  refine ⟨?_, ?_, fun z ↦ ?_⟩
  · unfold adjusted act reverse
    simp_rw [(fun z ↦ (h₂ z).2), integral_const_mul]
    ring
  · rw [mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (adjusted_bounds ht hg e _ _).2 hc.le
  · rw [turn, (h₂ z).1, mul_left_comm (2 : ℝ), mul_left_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hg e z (x e) (y e)).1 hc.le

theorem row_empty (g : Z → C(G, G)) (ht : 0 ≤ t) (b : Modes S k) (x y : X) :
    row g t b ∅ x y * left t b y = pair t b x y := by
  unfold row left pair
  unfold Aperanton.StraightTransportsBetweenTwoPrescribedWilsonSlices4D.raw
  rw [sum_rawSliceFeat_mul G R ht]
  simp only [factor, Finset.notMem_empty, ↓reduceIte, bond]
  ring

end Factors

section Splice

variable [∀ i, NeZero (S i)]
variable {g : Link3D S → C(G, G)} {t : ℝ} {k : ℕ} {b : Modes S k}
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "V" => vacuum S t k b
local notation "P" => mean S t k b

def column (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (a : Finset Z) (y : X) :=
  ∫ x, row g t b a x y ∂μS

theorem column_cont (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (a : Finset Z) :
    Continuous (column g t b a) :=
  continuous_integral_compact μS (fun y x ↦ row g t b a x y) (swapped (row_joint g t b a))

theorem row_left (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (a : Finset Z) (y : X) :
    Continuous (fun x ↦ row g t b a x y) :=
  fixLeft (f := fun y x ↦ row g t b a x y) (swapped (row_joint g t b a)) y

theorem column_pos (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (a : Finset Z) (y : X) : 0 < column g t b a y := by
  have : (sliceHaar3D G S).IsOpenPosMeasure := by unfold sliceHaar3D; infer_instance
  have h := row_left g t b a y
  exact integral_pos_of_integrable_nonneg_nonzero h (cInt h)
    (fun x ↦ (row_pos ht hb hg a x y).le) (row_pos ht hb hg a y y).ne'

theorem column_sum (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (a : Finset Z) {f : X → ℝ}
    (hf : Continuous f) :
    ∫ y, column g t b a y * f y ∂μS = ∫ x, ∫ y, row g t b a x y * f y ∂μS ∂μS := by
  unfold column
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap]
  exact cInt ((swapped (row_joint g t b a)).mul (hf.comp continuous_fst))

theorem column_adjoint (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    {a : Finset Z} {e : Z} (he : e ∉ a) (F : X → ℝ) (hf : Continuous F) :
    ∫ y, column g t b (insert e a) y * F y ∂μS =
      ∫ y, column g t b a y * (2 * F y - act (turn g e) F y) ∂μS := by
  have hc : Continuous (fun y ↦ 2 * F y - act (turn g e) F y) :=
    (continuous_const.mul hf).sub (act_cont _ (turn_cont g e) hf)
  rw [column_sum g t b _ hf, column_sum g t b a hc]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ dual g e (row_cont g t b a x)
    (fun y ↦ (row_update ht hb hg he x y).1) F hf)

def profile (t : ℝ) (b : Modes S k) : C(X, ℝ) := ⟨left t b, left_cont t b⟩

def weightAt (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (a : Finset Z) : C(X, ℝ) :=
  sweep g a (profile t b)

def signal (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (a : Finset Z) (f : C(X, ℝ)) (y : X) :=
  sweep g a (profile t b * f) y / weightAt g t b a y

theorem weightAt_pos (g : Z → C(G, G)) (ht : 0 ≤ t) (hb : E b = Λ) (a : Finset Z)
    (y : X) : 0 < weightAt g t b a y :=
  sweep_pos g a (profile t b) (left_pos ht hb) y

theorem signal_cont (g : Z → C(G, G)) (ht : 0 ≤ t) (hb : E b = Λ) (a : Finset Z)
    (f : C(X, ℝ)) : Continuous (signal g t b a f) :=
  (sweep g a (profile t b * f)).continuous.div (weightAt g t b a).continuous
    (fun y ↦ (weightAt_pos g ht hb a y).ne')

theorem signal_times (g : Z → C(G, G)) (ht : 0 ≤ t) (hb : E b = Λ) (a : Finset Z)
    (f : C(X, ℝ)) (y : X) :
    weightAt g t b a y * signal g t b a f y = sweep g a (profile t b * f) y :=
  mul_div_cancel₀ _ (weightAt_pos g ht hb a y).ne'

theorem update (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    {a : Finset Z} {e : Z} (he : e ∉ a) (f : C(X, ℝ)) :
    Update g e (column g t b a) (column g t b (insert e a))
      (weightAt g t b a) (weightAt g t b (insert e a))
      (signal g t b a f) (signal g t b (insert e a) f) := by
  refine ⟨column_cont _ _ _ _, column_cont _ _ _ _, (weightAt _ _ _ _).continuous,
    (weightAt _ _ _ _).continuous, signal_cont g ht hb _ f, signal_cont g ht hb _ f,
    column_pos ht hb hg _, column_pos ht hb hg _, weightAt_pos g ht hb _, weightAt_pos g ht hb _,
    fun y ↦ ?_, fun y z ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, column_adjoint ht hb hg he⟩
  · unfold column
    rw [← integral_const_mul]
    exact integral_mono (cInt (row_left g t b _ y))
      (cInt (continuous_const.mul (row_left g t b _ y)))
      (fun x ↦ (row_update ht hb hg he x y).2.1)
  · unfold column
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono (cInt (continuous_const.mul (row_left g t b _ _)))
      (cInt (continuous_const.mul (row_left g t b _ _)))
      (fun x ↦ (row_update ht hb hg he x y).2.2 z)
  · unfold weightAt
    rw [sweep_insert g he]
    exact smooth_eq _ _ _ _
  · simp_rw [signal_times g ht hb, sweep_insert g he]
    exact smooth_eq _ _ _ _

theorem propagate (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k) (a : Finset Z)
    (F : C(X, ℝ)) (x : X) :
    ∫ y, row g t b a x y * sweep g a F y ∂μS = ∫ y, row g t b ∅ x y * F y ∂μS := by
  induction a using Finset.induction_on with
  | empty => rw [sweep_empty]
  | @insert e a he ih =>
    rw [sweep_insert g he, dual g e (row_cont g t b a x)
      (fun y ↦ (row_update ht hb hg he x y).1) _ (smooth g e (sweep g a F)).continuous]
    have hh (y) : 2 * smooth g e (sweep g a F) y -
        act (turn g e) (smooth g e (sweep g a F)) y = sweep g a F y :=
      sub_eq_of_eq_add (smooth_eq _ _ _ _)
    simp_rw [hh]
    exact ih

theorem conditional_mass (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (a : Finset Z) (x : X) :
    ∫ y, row g t b a x y * weightAt g t b a y ∂μS = V x ^ 2 := by
  unfold weightAt
  rw [propagate ht hb hg, ← pair_marginal ht hb]
  exact integral_congr_ae (Eventually.of_forall (row_empty g ht b x))

theorem conditional_action (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (a : Finset Z) (f : C(X, ℝ)) (hi : Invariant f) (x : X) :
    ∫ y, row g t b a x y * (weightAt g t b a y * signal g t b a f y) ∂μS =
      V x ^ 2 * P f x := by
  simp_rw [signal_times g ht hb]
  rw [propagate ht hb hg, ← pair_action ht hb f.continuous hi]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change row g t b ∅ x y * (left t b y * f y) = _
  rw [← mul_assoc, row_empty g ht]

def retained (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (f : C(X, ℝ)) (a : Finset Z) :=
  quad (column g t b a) (weightAt g t b a) (signal g t b a f)

theorem conditional_bound (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (a : Finset Z) (f : C(X, ℝ)) (hi : Invariant f) (x : X) :
    V x ^ 2 * P f x ^ 2 ≤
      ∫ y, row g t b a x y * (weightAt g t b a y * signal g t b a f y ^ 2) ∂μS := by
  let r := row g t b a x
  let w := (weightAt g t b a : X → ℝ)
  let s := signal g t b a f
  let c := P f x
  have hr : Continuous r := row_cont g t b a x
  have hw : Continuous w := (weightAt _ _ _ _).continuous
  have hs : Continuous s := signal_cont g ht hb a f
  have h : (∫ y, 2 * c * (r y * (w y * s y)) - c ^ 2 * (r y * w y) ∂μS) ≤
      ∫ y, r y * (w y * s y ^ 2) ∂μS := by
    refine integral_mono (cInt ((continuous_const.mul (hr.mul (hw.mul hs))).sub
      (continuous_const.mul (hr.mul hw)))) (cInt (hr.mul (hw.mul (hs.pow 2)))) fun y ↦ ?_
    have hp : 0 < r y * w y := mul_pos (row_pos ht hb hg a x y) (weightAt_pos g ht hb a y)
    linarith only [mul_nonneg hp.le (sq_nonneg (s y - c))]
  erw [integral_sub, integral_const_mul, integral_const_mul, conditional_action ht hb hg a f hi x,
    conditional_mass ht hb hg a x] at h
  · unfold c at h
    exact le_trans (by apply le_of_eq; ring) h
  · exact cInt (continuous_const.mul (hr.mul (hw.mul hs)))
  · exact cInt (continuous_const.mul (hr.mul hw))

theorem retained_lower (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (a : Finset Z) (f : C(X, ℝ)) (hi : Invariant f) :
    energy t b (P f) ≤ retained g t b f a := by
  have hv : Continuous (fun y ↦ weightAt g t b a y * signal g t b a f y ^ 2) :=
    (weightAt g t b a).continuous.mul ((signal_cont g ht hb a f).pow 2)
  unfold retained quad
  rw [column_sum g t b a hv]
  exact integral_mono (cInt (((vacuum_cont S t k b).pow 2).mul
      ((mean_cont S t k ht hb f.continuous).pow 2)))
    (cInt (continuous_integral_compact μS (fun x y ↦
      row g t b a x y * (weightAt g t b a y * signal g t b a f y ^ 2))
      ((row_joint g t b a).mul (hv.comp continuous_snd))))
    (conditional_bound ht hb hg a f hi)

theorem exact_empty (g : Z → C(G, G)) (ht : 0 ≤ t) (hb : E b = Λ) (f : C(X, ℝ)) :
    retained g t b f ∅ = energy t b f := by
  have he (y : X) : column g t b ∅ y * left t b y = V y ^ 2 := by
    unfold column
    rw [← integral_mul_const, ← pair_marginal ht hb]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change row g t b ∅ x y * left t b y = pair t b y x
    rw [row_empty g ht b x y]
    unfold pair
    rw [Aperanton.StraightTransportsBetweenTwoPrescribedWilsonSlices4D.raw_symm t k x y]
    ring
  have hv (y : X) : signal g t b ∅ f y = f y := by
    unfold signal weightAt
    rw [sweep_empty, sweep_empty]
    exact mul_div_cancel_left₀ _ (left_pos ht hb y).ne'
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change column g t b ∅ y * (weightAt g t b ∅ y * signal g t b ∅ f y ^ 2) = _
  rw [hv, weightAt, sweep_empty, ← mul_assoc]
  exact congrArg (· * f y ^ 2) (he y)

def bill (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (f : C(X, ℝ)) (a : Finset Z) :=
  ∑ e, price g e (column g t b a) (weightAt g t b a) (signal g t b a f)

def average (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (f : C(X, ℝ)) :=
  ∑ a, weight a * bill g t b f a

open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D (edgeTotal delta)

theorem bill_bound (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (f : C(X, ℝ)) (a : Finset Z) :
    bill g t b f a ≤ 9 * edgeTotal (fun s ↦ -retained g t b f s) a := by
  unfold bill edgeTotal
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  simp only [delta, neg_sub_neg]
  by_cases he : e ∈ a
  · have h := (update ht hb hg (Finset.notMem_erase e a) f).estimate
    rw [Finset.insert_erase he] at h
    rw [Finset.insert_eq_of_mem he]
    exact le_trans (le_max_right _ _) h
  · rw [Finset.erase_eq_of_notMem he]
    exact le_trans (le_max_left _ _) (update ht hb hg he f).estimate

theorem main_estimate (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (f : C(X, ℝ)) (hi : Invariant f) :
    average g t b f ≤ 9 * (energy t b f - energy t b (P f)) := by
  have h := Finset.sum_le_sum (s := (univ : Finset (Finset Z))) fun a _ ↦
    mul_le_mul_of_nonneg_left (bill_bound ht hb hg f a) (weight_nn a)
  simp_rw [mul_left_comm (weight _) (9 : ℝ)] at h
  rw [← Finset.mul_sum, weighted_edges, neg_sub_neg, exact_empty g ht hb] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (retained_lower ht hb hg univ f hi) _) (by norm_num))

theorem mean_preserved (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (a : Finset Z) (f : C(X, ℝ)) (hi : Invariant f) :
    ∫ y, column g t b a y * (weightAt g t b a y * signal g t b a f y) ∂μS =
      ∫ y, V y ^ 2 * f y ∂μS := by
  have hc : Continuous (fun y ↦ weightAt g t b a y * signal g t b a f y) :=
    (weightAt g t b a).continuous.mul (signal_cont g ht hb a f)
  rw [column_sum g t b a hc]
  simp_rw [conditional_action ht hb hg a f hi]
  exact Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D.stationary S t k ht hb f.continuous

theorem total_mass (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k) (a : Finset Z) :
    ∫ y, column g t b a y * weightAt g t b a y ∂μS = Λ := by
  rw [column_sum g t b a (weightAt g t b a).continuous]
  simp_rw [conditional_mass ht hb hg a]
  simp_rw [sq]
  rw [vacuum_norm, hb]

end Splice

section Scale

open Aperanton.SimultaneousRightTranslationsOfTheWilsonTransferLaw4D (total)
open Aperanton.SimultaneousLocalRotationResponsesOfTheWilsonTransition4D (log_upper rate_bounds)
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
open Aperanton.SimpleLieMatrixReduction4D (frobNorm frobNorm_nonneg)

def size (g : G) :=
  frobNorm (1 : Matrix (Fin 2) (Fin 2) ℂ) * frobNorm (su2FundRep.ρ g - 1)

theorem size_nn (g : G) : 0 ≤ size g := mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)

theorem size_inv (g : G) : size g⁻¹ = size g := by
  unfold size
  rw [frobNorm_rho_inv_sub_one]

theorem bond_ratio (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y s : G) :
    bond t k x (y * s) ≤ Real.exp (t * size s) * bond t k x y := by
  let a := shiftedChar G R (x * y⁻¹)
  let b := shiftedChar G R (x * (y * s)⁻¹)
  have ha : 0 ≤ a := zero_le_one.trans (shiftedChar_bounds G R _).1
  have hb : 0 ≤ b := zero_le_one.trans (shiftedChar_bounds G R _).1
  have h := pairClose_mul R (pairClose_refl R x) (pairClose_inv R (pairClose_mul_right R y s))
  rw [zero_add] at h
  have h₁ : b - a ≤ size s := by
    unfold b a shiftedChar size
    linarith only [(abs_le.mp (pairClose_charPlaq R h).1).2]
  have hl : Real.log (bond t k x (y * s)) - Real.log (bond t k x y) ≤ t * size s := by
    change Real.log (total k t b) - Real.log (total k t a) ≤ _
    exact (log_upper k ht ha hb).trans
      (mul_le_mul_of_nonneg_left h₁ (rate_bounds k ht ha).1 |>.trans
        (mul_le_mul_of_nonneg_right (rate_bounds k ht ha).2 (size_nn _)))
  rw [← Real.log_le_log_iff (bond_pos ht k _ _) (mul_pos (Real.exp_pos _) (bond_pos ht k _ _)),
    Real.log_mul (Real.exp_pos _).ne' (bond_pos ht k _ _).ne', Real.log_exp]
  linarith only [hl]

theorem local_of_size (k : ℕ) {t : ℝ} (ht : 0 ≤ t) {g : Z → C(G, G)}
    (hg : ∀ e z, t * size (g e z) ≤ Real.log (3 / 2)) : LocalStep g t k := by
  intro e z x y
  have h (s) (hs : t * size s ≤ Real.log (3 / 2)) :
      2 * bond t k x (y * s) ≤ 3 * bond t k x y := by
    have hi := Real.exp_le_exp.mpr hs
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at hi
    linarith only [bond_ratio k ht x y s,
      mul_le_mul_of_nonneg_right hi (bond_pos ht k x y).le]
  exact ⟨h _ (hg e z), h _ (by rw [size_inv]; exact hg e z)⟩

def orbit (s : X) (e : Z) : C(G, G) :=
  ⟨fun z ↦ z * s e * z⁻¹, (continuous_id.mul continuous_const).mul continuous_id.inv⟩

theorem local_orbit (k : ℕ) {t : ℝ} (ht : 0 ≤ t) {s : X}
    (hs : ∀ e, t * size (s e) ≤ Real.log (3 / 2)) : LocalStep (orbit s) t k := by
  let g : Z → C(G, G) := fun e ↦ ⟨fun _ ↦ s e, continuous_const⟩
  intro e z x y
  have h := local_of_size k ht (g := g) (fun i _ ↦ hs i) e z (x * z) (y * z)
  change 2 * bond t k x (y * (z * s e * z⁻¹)) ≤ _ ∧
    2 * bond t k x (y * (z * s e * z⁻¹)⁻¹) ≤ _
  change 2 * bond t k (x * z) (y * z * s e) ≤ _ ∧
    2 * bond t k (x * z) (y * z * (s e)⁻¹) ≤ _ at h
  unfold bond at h ⊢
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h ⊢
  exact h

end Scale

section Propagation

open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D (transition_joint)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D (band_bound)

variable [∀ i, NeZero (S i)] {t : ℝ} {k : ℕ} {b : Modes S k}

local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "V" => vacuum S t k b
local notation "P" => mean S t k b
local notation "p" => transition S t k b
local notation "B" => energy t b

theorem next_invariant (t : ℝ) (b : Modes S k) (f : X → ℝ) :
    Invariant (mean S t k b f) := by
  intro g x
  simp only [mean, transition, layer, avgSliceFeat_gauge3D, vacuum, wave_gauge]

theorem symmetry (ht : 0 ≤ t) (hb : E b = Λ) {f h : X → ℝ}
    (hf : Continuous f) (hh : Continuous h) :
    ∫ x, V x ^ 2 * h x * P f x ∂μS = ∫ y, V y ^ 2 * f y * P h y ∂μS := by
  have hc : Continuous (fun r : X × X ↦ V r.1 ^ 2 * h r.1 * (p r.1 r.2 * f r.2)) :=
    ((((vacuum_cont S t k b).pow 2).mul hh).comp continuous_fst).mul
      ((transition_joint S t k ht hb).mul (hf.comp continuous_snd))
  simp only [mean, ← integral_const_mul]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun y ↦
      integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    change V x ^ 2 * h x * (p x y * f y) = V y ^ 2 * f y * (p y x * h x)
    linear_combination (h x * f y) * reversible S t k ht hb x y
  · exact cInt hc

theorem diminishing (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f) :
    B (P f) - B (P (P f)) ≤ B f - B (P f) := by
  have h₁ := mean_cont S t k ht hb hf
  have h₂ := mean_cont S t k ht hb h₁
  have hc := (vacuum_cont S t k b).pow 2
  have he : 2 * B (P f) =
      2 * ∫ x, V x ^ 2 * f x * P (P f) x ∂μS := by
    rw [← symmetry ht hb hf h₁]
    simp only [energy, ← mul_assoc, sq]
  have h : 2 * B (P f) ≤ B f + B (P (P f)) := by
    rw [he, ← integral_const_mul]
    unfold energy
    erw [← integral_add (cInt (hc.mul (hf.pow 2))) (cInt (hc.mul (h₂.pow 2)))]
    refine integral_mono (cInt (continuous_const.mul ((hc.mul hf).mul h₂)))
      (cInt ((hc.mul (hf.pow 2)).add (hc.mul (h₂.pow 2)))) (fun x ↦ ?_)
    simp only [Pi.mul_apply, Pi.pow_apply]
    linarith only [mul_nonneg (sq_nonneg (V x)) (sq_nonneg (f x - P (P f) x))]
  linarith only [h]

theorem iterate_cont (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (n : ℕ) : Continuous (P^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact mean_cont S t k ht hb ih

theorem late_drop (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f) (n : ℕ) :
    (n + 1 : ℝ) * (B (P^[n] f) - B (P (P^[n] f))) ≤ B f - B (P (P^[n] f)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    linarith only [ih, mul_le_mul_of_nonneg_left
      (diminishing ht hb (iterate_cont ht hb hf n)) (show 0 ≤ (n : ℝ) + 1 by positivity)]

def propagated (ht : 0 ≤ t) (hb : E b = Λ) (n : ℕ) (f : C(X, ℝ)) : C(X, ℝ) :=
  ⟨P^[n] f, iterate_cont ht hb f.continuous n⟩

theorem late_bill (ht : 0 ≤ t) (hb : E b = Λ) {g : Z → C(G, G)} (hg : LocalStep g t k)
    {n : ℕ} (hn : 0 < n) (f : C(X, ℝ)) :
    (n + 1 : ℝ) * average g t b (propagated ht hb n f) ≤
      9 * (B f - B (P (P^[n] f))) := by
  have hi : Invariant (propagated ht hb n f) := by
    change Invariant (P^[n] f)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Function.iterate_succ_apply']
    exact next_invariant _ _ _
  have h := main_estimate ht hb hg _ hi
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n : ℝ) + 1)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (late_drop ht hb f.continuous n) (by norm_num)

theorem interval_rotations {j : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j) (hb : E b = Λ)
    {s : X} (hs : ∀ e, 3 / 20 * (j : ℝ) * size (s e) ≤ Real.log (3 / 2))
    {n : ℕ} (hn : 2 ^ j ≤ 2 * n) (f : C(X, ℝ)) :
    (2 : ℝ) ^ j * average (orbit s) t b (propagated (band_bound hj ht).1.le hb n f) ≤
      18 * B f := by
  have hp := (band_bound hj ht).1.le
  have hg := local_orbit k hp (s := s) (fun e ↦
    (mul_le_mul_of_nonneg_right (band_bound hj ht).2 (size_nn (s e))).trans (hs e))
  have hj' : 0 < 2 ^ j := by positivity
  have hv := late_bill hp hb hg (n := n) (by omega) f
  have hu : (2 : ℝ) ^ j ≤ 2 * (n : ℝ) := by exact_mod_cast hn
  have hb' : 0 ≤ B (P (P^[n] f)) :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have ha : 0 ≤ average (orbit s) t b (propagated hp hb n f) :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (weight_nn a) (Finset.sum_nonneg fun e _ ↦
      integral_nonneg fun y ↦ integral_nonneg fun z ↦ mul_nonneg
        (le_min (mul_pos (column_pos hp hb hg _ _) (weightAt_pos _ hp hb _ _)).le
          (mul_pos (column_pos hp hb hg _ _) (weightAt_pos _ hp hb _ _)).le) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_right hu ha).trans (by linarith only [hv, ha, hb'])

end Propagation

end Aperanton.GeometricLinkRotationsAndTheWilsonTransferEnergy4D
