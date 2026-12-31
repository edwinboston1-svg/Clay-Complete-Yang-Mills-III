import Aperanton.TheSquaredConditionalVarianceDifferenceAcrossWilsonTiltTimes4D
import Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D

/-!
# Boundary flux on the first actual Wilson wall

We test the quantifiers with a lower bound alone on the remainder in the
coupling. No upper bound or convergence to zero is inferred from that condition.
-/

namespace Aperanton.WilsonPinnedFlux4D
open Aperanton.WilsonWallDrift4D
open scoped Quaternion
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D
  (quat quat_mul quat_one norm_quat)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D
  (charPlaq_eq_two_sub exists_quat_eq norm_mul_inv_inv_sub_one quat_inv)
open Aperanton.WilsonTiltOriginCheck4D
open Aperanton.WilsonFifthLength4D
open Aperanton.WilsonLateTilt4D
open Aperanton.WilsonRingLoss4D
open Aperanton.SignedOrderWilson4D
open Aperanton.HeldOriginWilson4D (origin shiftOn)
open Filter Topology
open MeasureTheory hiding average
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.PinnedHeadTest4D
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.Peristrophe (cube4)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D (uvAnnulusRadius)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (eventually_uvAnnulusRadius)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integral_pos_cont integrable_cont)

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "π₀" => linkHaar4D G (cube4 M)
local notation "Face" => Plaquette4D (cube4 M)

def len (g : G) := ‖quat g - 1‖
theorem pos_len (g : G) : 0 ≤ len g := norm_nonneg _
theorem len_one : len 1 = 0 := by simp [len,quat_one]
theorem read_len (g : G) : χ g = 2 - len g ^ 2 := charPlaq_eq_two_sub _
theorem len_inv (g : G) : len g⁻¹ = len g := by
  have h : quat g * (quat g⁻¹ - 1) = -(quat g - 1) := by
    rw [mul_sub, ← quat_mul, mul_inv_cancel, quat_one, mul_one, neg_sub]
  have k := congrArg norm h
  rw [norm_mul, norm_quat, one_mul, norm_neg] at k
  exact k

theorem len_mul (g h : G) : len (g*h) ≤ len g + len h := by
  unfold len
  rw [quat_mul, show quat g * quat h - 1 =
    quat g - 1 + quat g * (quat h - 1) by rw [mul_sub, mul_one]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_quat, one_mul]

theorem len_pow (g : G) (n : ℕ) : len (g^n) ≤ n * len g := by
  induction n with
  | zero => simp [len_one]
  | succ n h =>
    rw [pow_succ, Nat.cast_succ]
    linarith only [h,len_mul (g^n) g]

theorem almost (g : G) (n : ℕ) : n * len g ≤ len (g^n) + (n:ℝ)^2 * len g ^ 2 := by
  let z := quat g - 1
  have h (k : ℕ) : ‖quat (g^k) - 1 - (k:ℝ) • z‖ ≤ (k:ℝ)^2 * len g ^ 2 := by
    induction k with
    | zero => simp [quat_one]
    | succ k ih =>
      have he : quat (g^(k+1)) - 1 - ((k+1:ℕ):ℝ) • z =
          quat (g^k) - 1 - (k:ℝ) • z + (quat (g^k) - 1) * (quat g - 1) := by
        rw [pow_succ,quat_mul,Nat.cast_succ,add_smul,one_smul,sub_mul,mul_sub,one_mul,mul_one]
        unfold z
        abel
      rw [he]
      refine (norm_add_le _ _).trans ((add_le_add ih (le_of_eq (norm_mul _ _))).trans ?_)
      rw [Nat.cast_succ]
      change _ + len (g^k) * len g ≤ _
      linarith only [mul_le_mul_of_nonneg_right (len_pow g k) (pos_len g),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (len g)),sq_nonneg (len g)]
  have h' := norm_sub_norm_le ((n:ℝ) • z) (quat (g^n) - 1)
  rw [norm_sub_rev ((n:ℝ) • z),norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at h'
  exact sub_le_iff_le_add'.mp (h'.trans (h n))

theorem tiny_len {r : ℝ} (hr : 0 < r) : ∃ g : G, 0 < len g ∧ len g < r := by
  let a := min (r/2) 1
  have ha : 0 < a := lt_min (by positivity) zero_lt_one
  have hb : a ≤ 1 := min_le_right _ _
  let x := 1 - a^2/2
  have hx : 0 ≤ 1 - x^2 := by
    have hi : x ∈ Set.Icc (0:ℝ) 1 := by
      unfold x
      constructor <;> nlinarith
    nlinarith [hi.1,hi.2]
  let q : ℍ := ⟨x,Real.sqrt (1-x^2),0,0⟩
  have hq : ‖q‖ = 1 := by
    have h := Quaternion.normSq_eq_norm_mul_self q
    rw [Quaternion.normSq_def'] at h
    simp only [q,← sq,Real.sq_sqrt hx] at h
    nlinarith [norm_nonneg q]
  obtain ⟨g,hg⟩ := exists_quat_eq hq
  have hw := read_len g
  have he : χ g / 2 = x := congrArg (fun y : ℍ ↦ y.re) hg
  unfold x at he
  have he' : len g = a := by nlinarith [pos_len g]
  exact ⟨g,he'.symm ▸ ha,he'.symm ▸
    (show a < r from lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩

abbrev plane : {p : Fin 4 × Fin 4 // p.1 < p.2} := ⟨(0,1),by decide⟩
def field (g : G) (l : L) : G := if l.2 = 1 then g ^ (l.1 0).val else 1
def gap (U : Ω) (p : Face) := len (plaquetteHolonomy4D U p)
def planePoint (z : ZMod M × ZMod M) (i j : ℕ) : Λ := ![(i:ZMod M),j,z.1,z.2]
def gridFace (z : ZMod M × ZMod M) (i j : ℕ) : Face := (planePoint z i j,plane)

omit [NeZero M] in
theorem field_gap (g : G) (z : ZMod M × ZMod M) (i j : ℕ) (hi : i < M - 1) :
    gap (field g) (gridFace z i j) = len g := by
  have h : ((i : ZMod M)+1).val = i+1 := by
    rw [← Nat.cast_succ,ZMod.val_natCast_of_lt (by omega)]
  have h0 (y : Λ) : field g (y,0) = 1 := rfl
  have h1 (y : Λ) : field g (y,1) = g ^ (y 0).val := rfl
  simp only [gap,gridFace,plane,plaquetteHolonomy4D,h0,h1,one_mul,inv_one,mul_one]
  have hi' : (i:ZMod M).val = i := ZMod.val_natCast_of_lt (by omega)
  change len (g ^ ((i:ZMod M)+1).val * (g ^ (i:ZMod M).val)⁻¹) = _
  rw [h,hi',pow_succ',mul_inv_cancel_right]

omit [NeZero M] in
theorem off_plane (g : G) (p : Face) (h : p.2 ≠ plane) : gap (field g) p = 0 := by
  rcases p with ⟨x,⟨⟨i,j⟩,lt⟩⟩
  have hi : i ≠ 0 ∨ j ≠ 1 := by
    by_contra! he
    exact h (by simp [he.1,he.2,plane])
  change i < j at lt
  have hj : j ≠ 0 := by omega
  rcases hi with hi|hi
  · simp [gap,plaquetteHolonomy4D,field,shiftSite4D,Function.update_of_ne (Ne.symm hi),
      Function.update_of_ne (Ne.symm hj)]
    split_ifs <;> simp [len_one]
  · simp [gap,plaquetteHolonomy4D,field,shiftSite4D,hi,Function.update_of_ne (Ne.symm hj),len_one]


def mid (M R : ℕ) : Site4D (cube4 M) := fun _ ↦ (R+2:ℕ)
def anchors (M R : ℕ) [NeZero M] (g : G) (l : Link4D (cube4 M)) : Option G :=
  if torusInfDist M (mid M R) l.1 ≤ 4 * R / 5 then none else some (field g l)

theorem seals (R : ℕ) (g : G) : throughRadius (mid M R) (4 * R / 5) (anchors M R g) := by
  intro l
  simp [anchors]

theorem far {R : ℕ} (hM : 4 * R + 8 ≤ M) (x y : ZMod M)
    (hm : x.val = R + 2) (h : y.val = 0 ∨ y.val = M - 1) :
    4 * R / 5 < Aperanton.RescaledOffDiagShellBound4D.torusCoordDist M x y := by
  unfold Aperanton.RescaledOffDiagShellBound4D.torusCoordDist
  rcases h with h|h
  · have he := ZMod.val_sub (a := x) (b := y) (by omega)
    have hn : x - y ≠ 0 := ZMod.val_pos.mp (by omega)
    rw [← neg_sub x y,ZMod.neg_val,ite_eq_right hn]
    omega
  · have he := ZMod.val_sub (a := y) (b := x) (by omega)
    have hn : y - x ≠ 0 := ZMod.val_pos.mp (by omega)
    rw [← neg_sub y x,ZMod.neg_val,ite_eq_right hn]
    omega

theorem sealed {R : ℕ} (hM : 4 * R + 8 ≤ M) (g : G) (V : Ω) (y : Λ)
    (k i : Fin 4) (h : (y i).val = 0 ∨ (y i).val = M - 1) :
    fill (anchors M R g) V (y,k) = field g (y,k) := by
  have hr : torusInfDist M (mid M R) y > 4 * R / 5 := by
    apply lt_of_lt_of_le _ (Finset.le_sup (f := fun j ↦
      Aperanton.RescaledOffDiagShellBound4D.torusCoordDist M (mid M R j) (y j)) (Finset.mem_univ i))
    have hm : (mid M R i).val = R+2 := ZMod.val_natCast_of_lt (show R+2 < M by omega)
    exact far hM _ _ hm h
  simp [fill,anchors,not_le.mpr hr]

def hor (V : Ω) (z : ZMod M × ZMod M) (i j : ℕ) := quat (V (planePoint z i j,0))
def vert (V : Ω) (z : ZMod M × ZMod M) (i j : ℕ) := quat (V (planePoint z i j,1))
def along (a : ℕ → ℍ) : ℕ → ℍ
  | 0 => 1
  | n+1 => along a n * a n

theorem unit_along {a : ℕ → ℍ} (ha : ∀ i, ‖a i‖ = 1) (n : ℕ) : ‖along a n‖ = 1 := by
  induction n <;> simp_all [along,norm_mul]

omit [NeZero M] in
theorem rung (V : Ω) (z : ZMod M × ZMod M) (i j : ℕ) :
    ‖hor V z i j * vert V z (i+1) j - vert V z i j * hor V z i (j+1)‖ =
      gap V (gridFace z i j) := by
  have he : shiftSite4D (planePoint z i j) 0 = planePoint z (i+1) j := by
    funext k; fin_cases k <;> simp [shiftSite4D,Function.update,planePoint] <;> rfl
  have hf : shiftSite4D (planePoint z i j) 1 = planePoint z i (j+1) := by
    funext k; fin_cases k <;> simp [shiftSite4D,Function.update,planePoint] <;> rfl
  simp only [gap, len, gridFace, plane, plaquetteHolonomy4D,he,hf, quat_mul,quat_inv]
  exact (norm_mul_inv_inv_sub_one (norm_quat _) (norm_quat _)).symm

def lineH (V : Ω) (z : ZMod M × ZMod M) (j : ℕ) := along (fun i ↦ hor V z i j)
def lineV (V : Ω) (z : ZMod M × ZMod M) (i : ℕ) := along (vert V z i)

omit [NeZero M] in
theorem ladder (V : Ω) (z : ZMod M × ZMod M) (j n : ℕ) :
    ‖lineH V z j n * vert V z n j - vert V z 0 j * lineH V z (j+1) n‖ ≤
      ∑ i ∈ Finset.range n, gap V (gridFace z i j) := by
  induction n with
  | zero => simp [lineH,along]
  | succ n ih =>
    have he : lineH V z j (n+1) * vert V z (n+1) j - vert V z 0 j * lineH V z (j+1) (n+1) =
        (lineH V z j n * vert V z n j - vert V z 0 j * lineH V z (j+1) n) * hor V z n (j+1) +
          lineH V z j n * (hor V z n j * vert V z (n+1) j - vert V z n j * hor V z n (j+1)) := by
      simp only [lineH,along]; noncomm_ring
    rw [he,Finset.sum_range_succ]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,show ‖hor V z n (j+1)‖ = 1 from norm_quat _,mul_one]
      exact ih
    · rw [norm_mul,show ‖lineH V z j n‖ = 1 from unit_along (fun _ ↦ norm_quat _) n,one_mul,rung]

omit [NeZero M] in
theorem rect (V : Ω) (z : ZMod M × ZMod M) (n m : ℕ) :
    ‖lineH V z 0 n * lineV V z n m - lineV V z 0 m * lineH V z m n‖ ≤
      ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n, gap V (gridFace z i j) := by
  induction m with
  | zero => simp [lineV,along]
  | succ m ih =>
    have he : lineH V z 0 n * lineV V z n (m+1) - lineV V z 0 (m+1) * lineH V z (m+1) n =
        (lineH V z 0 n * lineV V z n m - lineV V z 0 m * lineH V z m n) * vert V z n m +
          lineV V z 0 m * (lineH V z m n * vert V z n m - vert V z 0 m * lineH V z (m+1) n) := by
      simp only [lineV,along]; noncomm_ring
    rw [he,Finset.sum_range_succ]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, show ‖vert V z n m‖ = 1 from norm_quat _,mul_one]
      exact ih
    · rw [norm_mul,show ‖lineV V z 0 m‖ = 1 from unit_along (fun _ ↦ norm_quat _) m,one_mul]
      exact ladder V z m n

theorem flux {R : ℕ} (hM : 4 * R + 8 ≤ M) (g : G) (U : Ω) (z : ZMod M × ZMod M) :
    let V := fill (anchors M R g) U
    len (g^((M - 1)*(M - 1))) ≤
      ∑ j ∈ Finset.range (M - 1), ∑ i ∈ Finset.range (M - 1), gap V (gridFace z i j) := by
  intro V
  have hh (j) (hj : j = 0 ∨ j = M - 1) (n) : lineH V z j n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h : ((planePoint z n j) 1).val = j := by
        exact ZMod.val_natCast_of_lt (show j < M by omega)
      change lineH V z j n * hor V z n j = _
      rw [ih,hor,show V _ = _ from sealed hM g U (planePoint z n j) 0 1 (by rwa [h])]
      simp [field,quat_one]
  have hv (i) (hi : i = 0 ∨ i = M - 1) (n) : lineV V z i n = quat (g^(i*n)) := by
    induction n with
    | zero => simp [lineV,along,quat_one]
    | succ n ih =>
      have h : ((planePoint z i n) 0).val = i := by
        exact ZMod.val_natCast_of_lt (show i < M by omega)
      change lineV V z i n * vert V z i n = _
      rw [ih,vert,show V _ = _ from sealed hM g U (planePoint z i n) 1 0 (by rwa [h]),
        Nat.mul_succ,pow_add,quat_mul]
      simp [field,h]
  have hw := rect V z (M - 1) (M - 1)
  rw [hh 0 (.inl rfl),hh _ (.inr rfl),hv 0 (.inl rfl),hv _ (.inr rfl),
    zero_mul,pow_zero,quat_one,one_mul,one_mul] at hw
  exact hw

def rowSet (M : ℕ) [NeZero M] :=
  (Finset.univ : Finset (ZMod M × ZMod M)) ×ˢ
    (Finset.range (M - 1) ×ˢ Finset.range (M - 1))
def readAt (a : (ZMod M × ZMod M) × ℕ × ℕ) := gridFace a.1 a.2.2 a.2.1
theorem grid_inj : Set.InjOn (readAt (M := M)) ↑(rowSet M) := by
  rintro ⟨⟨u,v⟩,j,i⟩ ha ⟨⟨u',v'⟩,j',i'⟩ hb he
  simp [rowSet] at ha hb
  have hf := congrArg Prod.fst he
  have hh (k : Fin 4) := congrFun hf k
  have h₀ := congrArg ZMod.val (hh 0)
  have h₁ := congrArg ZMod.val (hh 1)
  have h₂ := hh 2
  have h₃ := hh 3
  change (i:ZMod M).val = (i':ZMod M).val at h₀
  change (j:ZMod M).val = (j':ZMod M).val at h₁
  change u = u' at h₂
  change v = v' at h₃
  simp only [ZMod.val_natCast_of_lt (show i < M by omega),
    ZMod.val_natCast_of_lt (show i' < M by omega)] at h₀
  simp only [ZMod.val_natCast_of_lt (show j < M by omega),
    ZMod.val_natCast_of_lt (show j' < M by omega)] at h₁
  simp [h₀,h₁,h₂,h₃]

theorem outside_grid {R : ℕ} (hM : 4 * R + 8 ≤ M) (g : G) (U : Ω)
    (p : Face) (hp : p ∉ (rowSet M).image readAt) :
    gap (field g) p = 0 ∨ gap (fill (anchors M R g) U) p = gap (field g) p := by
  by_cases hh : p.2 = plane
  case neg => exact .inl (off_plane g p hh)
  obtain ⟨y,q⟩ := p
  change q = plane at hh
  subst q
  have h : (y 0).val = M - 1 ∨ (y 1).val = M - 1 := by
    by_contra! he
    have h₀ : (y 0).val < M := (y 0).val_lt
    have h₁ : (y 1).val < M := (y 1).val_lt
    apply hp
    refine Finset.mem_image.mpr ⟨((y 2,y 3),(y 1).val,(y 0).val),by simp [rowSet];omega,?_⟩
    refine Prod.ext ?_ rfl
    funext k
    fin_cases k
    · exact ZMod.natCast_zmod_val (y 0)
    · exact ZMod.natCast_zmod_val (y 1)
    · rfl
    · rfl
  have hi : ∃ i : Fin 4, (y i).val = M - 1 :=
    h.elim (fun a ↦ ⟨0,a⟩) (fun a ↦ ⟨1,a⟩)
  obtain ⟨i,hi⟩ := hi
  have hs (j) : ((shiftSite4D y j) i).val = 0 ∨ ((shiftSite4D y j) i).val = M - 1 := by
    by_cases hj : i = j
    · subst j
      left
      have he : y i + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val (y i),hi,← Nat.cast_succ,
          show (M - 1).succ = M by omega]
        exact ZMod.natCast_self M
      simp [shiftSite4D,he]
    · simp [shiftSite4D,hj,hi]
  right
  simp only [gap,plaquetteHolonomy4D,sealed hM g U y _ i (.inr hi),
    sealed hM g U _ _ i (hs _)]

def areaError (M : ℕ) [NeZero M] : ℝ :=
  (Fintype.card (ZMod M × ZMod M):ℝ) * (((M - 1)*(M - 1):ℕ):ℝ)^2
def heat (V : Ω) := ∑ p : Face, χ (plaquetteHolonomy4D V p)

theorem compared {R : ℕ} (hM : 4 * R + 8 ≤ M) (g : G) (U : Ω) :
    let V := fill (anchors M R g) U
    ∑ p : Face, (gap (field g) p - gap V p) * gap (field g) p ≤
      areaError M * len g ^ 3 := by
  intro V
  let f := fun p : Face ↦ (gap (field g) p - gap V p) * gap (field g) p
  have ho : ∑ p, f p = ∑ a ∈ rowSet M, f (readAt a) := by
    rw [← Finset.sum_image grid_inj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro p _ h
    rcases outside_grid hM g U p h with he|he <;> simp [f,V,he]
  change ∑ p, f p ≤ _
  rw [ho,rowSet,Finset.sum_product]
  let k := (M - 1)*(M - 1)
  have ht (z : ZMod M × ZMod M) :
      ∑ a ∈ Finset.range (M - 1) ×ˢ Finset.range (M - 1), f (readAt (z,a)) ≤
        (k:ℝ)^2 * len g ^ 3 := by
    rw [Finset.sum_product]
    have hh : ∀ (j i : ℕ), i ∈ Finset.range (M - 1) →
        f (readAt (z,j,i)) = (len g - gap V (gridFace z i j))*len g := by
      intro j i hi
      simp only [f,readAt,field_gap g z i j (Finset.mem_range.mp hi)]
    have hl : ∀ j : ℕ, ∑ i ∈ Finset.range (M - 1), f (readAt (z,j,i)) =
        ((M - 1:ℕ) * len g - ∑ i ∈ Finset.range (M - 1), gap V (gridFace z i j)) * len g := by
      intro j
      rw [Finset.sum_congr rfl (fun i hi ↦ hh j i hi),← Finset.sum_mul,
        Finset.sum_sub_distrib, Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    simp only [hl,← Finset.sum_mul,Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
    have he : (k:ℝ)*len g ≤ (∑ j ∈ Finset.range (M - 1), ∑ i ∈ Finset.range (M - 1),
        gap V (gridFace z i j)) + (k:ℝ)^2 * len g ^ 2 :=
      (almost g k).trans (add_le_add (flux hM g U z) le_rfl)
    rw [show ((M - 1:ℕ):ℝ) * ((M - 1:ℕ):ℝ) * len g = (k:ℝ)*len g by
      unfold k; rw [Nat.cast_mul]]
    linarith only [mul_le_mul_of_nonneg_right he (pos_len g)]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun z _ ↦ ht z)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold k areaError
  ring

theorem flux_price {R : ℕ} (hM : 4 * R + 8 ≤ M) (g : G) (U : Ω) (p : Face) :
    let V := fill (anchors M R g) U
    (gap (field g) p - gap V p)^2 ≤ heat (field (M := M) g) - heat V +
      2 * areaError M * len g ^ 3 := by
  intro V
  let A : Ω := field g
  have h : ∑ q, (gap A q - gap V q)^2 =
      heat A - heat V + 2 * ∑ q, (gap A q - gap V q) * gap A q := by
    rw [heat,heat,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro q _
    rw [read_len,read_len]
    unfold gap
    ring
  have hl := Finset.single_le_sum (s := Finset.univ)
    (f := fun q ↦ (gap A q-gap V q)^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
  rw [h] at hl
  rw [mul_assoc (2:ℝ)]
  exact hl.trans (add_le_add le_rfl (by gcongr; exact compared hM g U))


theorem spin (g h : G) : len (g*h) = len (h*g) := by
  have he := charPlaq_conj G su2FundRep g (h*g)
  rw [mul_assoc (a := g) (b := h*g),mul_inv_cancel_right,read_len,read_len] at he
  nlinarith [pos_len (g*h),pos_len (h*g)]

/-- The last and first link of a face have the same base and hence
the same pin status. The three resulting slots allow a cyclic cut even
when the two other bases have different statuses. -/
theorem triple (a b c : Prop) [Decidable a] [Decidable b] [Decidable c]
    (A B C : G) (i j k : ℤ) (g : G) :
    len ((if a then A else g^i) * (if b then B else g^j) * (if c then C else g^k)) =
      len (g ^ ((if a then 0 else i) + (if b then 0 else j) + (if c then 0 else k)) *
        (if a ∧ ¬b ∧ c then C*A else
          (if a then A else 1) * (if b then B else 1) * (if c then C else 1))) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    simp only [ha,hb,hc,zpow_add,ite_true,ite_false,not_true_eq_false,not_false_eq_true,
      and_true,and_false,zero_add,add_zero,zpow_zero,one_mul,mul_one]
  · exact spin _ _
  · rw [mul_assoc,spin A,mul_assoc]
  · rw [mul_assoc,spin]
  · rw [mul_assoc]
  · rw [spin _ (g^k), ← mul_assoc,show g^k * g^i = g^i * g^k by rw [← zpow_add,add_comm,zpow_add]]

def expo (l : L) : ℤ := if l.2 = 1 then (l.1 0).val else 0
omit [NeZero M] in
theorem exponent (l : L) (g : G) : field g l = g ^ expo l := by
  unfold field expo
  split
  · exact (zpow_natCast _ _).symm
  · simp

theorem blocks (R : ℕ) (p : Face) :
    ∃ (i : ℤ) (W : Ω → G), i.natAbs ≤ 4*M ∧ W 1 = 1 ∧
      ∀ (g : G) (U : Ω), gap (fill (anchors M R g) U) p = len (g^i * W U) := by
  let μ := p.2.1.1
  let ν := p.2.1.2
  let x := p.1
  let y := shiftSite4D x μ
  let z := shiftSite4D x ν
  let H := fun x ↦ torusInfDist M (mid M R) x ≤ 4 * R / 5
  let i := -expo (x,ν) + expo (x,μ)
  let j := expo (y,ν)
  let k := -expo (z,μ)
  let W := fun U : Ω ↦ if H x ∧ ¬H y ∧ H z then (U (z,μ))⁻¹ * ((U (x,ν))⁻¹ * U (x,μ)) else
    ((if H x then (U (x,ν))⁻¹ * U (x,μ) else 1) *
    (if H y then U (y,ν) else 1) * (if H z then (U (z,μ))⁻¹ else 1))
  refine ⟨(if H x then 0 else i)+(if H y then 0 else j)+(if H z then 0 else k), W,
    ?_, by simp [W], ?_⟩
  · have he (e : L) : 0 ≤ expo e ∧ expo e ≤ (M:ℤ) := by
      have : (e.1 0).val < M := (e.1 0).val_lt
      unfold expo
      split <;> omega
    have hx := he (x,ν)
    have hx' := he (x,μ)
    have hy := he (y,ν)
    have hz := he (z,μ)
    unfold i j k
    split_ifs <;> omega
  intro g U
  let V := fill (anchors M R g) U
  change len (V (x,μ) * V (y,ν) * (V (z,μ))⁻¹ * (V (x,ν))⁻¹) = _
  rw [spin _ ((V (x,ν))⁻¹),← mul_assoc,← mul_assoc]
  have hf (w l) : V (w,l) = if H w then U (w,l) else g ^ expo (w,l) := by
    simp [V,fill,anchors,H,exponent];split <;> rfl
  have hx : (V (x,ν))⁻¹ * V (x,μ) = if H x then (U (x,ν))⁻¹ * U (x,μ) else g^i := by
    rw [hf,hf]
    split <;> simp [i,zpow_add]
  have hz : (V (z,μ))⁻¹ = if H z then (U (z,μ))⁻¹ else g^k := by
    rw [hf];split <;> simp [k]
  rw [hx,hf y,hz]
  exact triple (H x) (H y) (H z) _ _ _ i j k g

theorem reverse_price (g w : G) (N : ℕ) :
    N * len g ^ 2 + len ((g⁻¹)^N) ^ 2 -
      (N * len (g*w)^2 + len ((g⁻¹)^N*w)^2) ≤
      2 * ((N:ℝ)+1)^3 * len g ^ 3 := by
  let x := len g
  let y := len (g*w)
  let z := len ((g⁻¹)^N*w)
  have hh : len (g^(N+1)) ≤ y+z := by
    have ht := len_mul (g*w) (((g⁻¹)^N*w)⁻¹)
    rw [len_inv] at ht
    rwa [mul_inv_rev,← inv_pow,inv_inv,mul_assoc,mul_inv_cancel_left,← pow_succ'] at ht
  have ha := almost g (N+1)
  rw [Nat.cast_succ] at ha
  have hv : ((N:ℝ)+1)*x ≤ y + z + ((N:ℝ)+1)^2*x^2 :=
    ha.trans (add_le_add hh le_rfl)
  have hn : 0 ≤ x := pos_len _
  have hz := mul_le_mul_of_nonneg_right hv (show 0 ≤ 2*(N:ℝ)*x by positivity)
  have hu := len_pow (g⁻¹) N
  rw [len_inv] at hu
  have hw := pow_le_pow_left₀ (pos_len _) hu 2
  change _ ≤ ((N:ℝ)*x)^2 at hw
  change N*x^2 + len ((g⁻¹)^N) ^ 2 - (N*y^2 + z^2) ≤ 2 * ((N:ℝ)+1)^3 * x ^ 3
  linarith only [hz,hw,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sq_nonneg (y-x)),
    sq_nonneg (z-N*x),show 0 ≤ ((N:ℝ)+1)^2 * x^3 by positivity]

def penalty (M N : ℕ) [NeZero M] :=
  (Fintype.card (Plaquette4D (cube4 M)):ℝ) * (2 * ((N:ℝ)+1)^3 * (4*(M:ℝ))^3)

def score (R : ℕ) (g : G) (V : Ω) := heat (fill (anchors M R g) V)

def blend (R N : ℕ) (g : G) (V : Ω) :=
  (N:ℝ) * score R g V + score R ((g⁻¹)^N) V

def internal (R : ℕ) (p : Face) := ∀ (g : G) (V : Ω),
  gap (fill (anchors M R g) V) p = gap V p

theorem neutral_price (R N : ℕ) (g : G) (U : Ω) (p : Face) (hi : internal R p) :
    gap U p ^ 2 ≤ blend R N g (1 : Ω) - blend R N g U + penalty M N * len g ^ 3 := by
  let f := fun (V : Ω) (q : Face) ↦ (N:ℝ) * gap (fill (anchors M R g) V) q ^ 2 +
    gap (fill (anchors M R ((g⁻¹)^N)) V) q ^ 2
  let r := 2 * ((N:ℝ)+1)^3 * (4*(M:ℝ))^3 * len g^3
  have hr : 0 ≤ r := by have := pos_len g; unfold r; positivity
  have h (q : Face) : f 1 q - f U q ≤ r := by
    obtain ⟨i,W,hi',hw,hb⟩ := blocks R q
    simp only [f,hb,hw,mul_one]
    have he : ((g⁻¹)^N)^i = ((g^i)⁻¹)^N := by
      rw [← zpow_natCast,← zpow_mul, mul_comm, zpow_mul,zpow_natCast,inv_zpow]
    rw [he]
    apply (reverse_price (g^i) (W U) N).trans
    have hl : len (g^i) ≤ 4*(M:ℝ)*len g := by
      have hle : len (g^i) ≤ (i.natAbs:ℝ)*len g := by
        cases i with
        | ofNat n => simpa using len_pow g n
        | negSucc n => simpa [zpow_negSucc,len_inv] using len_pow g (n+1)
      exact hle.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (pos_len _))
    unfold r
    rw [mul_assoc (2 * _),← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos_len _) hl 3) (by positivity)
  have hp : gap U p ^ 2 ≤ r - (f 1 p - f U p) := by
    unfold internal at hi
    simp only [f,hi,show gap (1 : Ω) p = 0 by simp [gap,plaquetteHolonomy4D,len_one]]
    linarith only [hr,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sq_nonneg (gap U p))]
  have hs := hp.trans (Finset.single_le_sum (s := Finset.univ)
    (f := fun q ↦ r - (f 1 q - f U q)) (fun q _ ↦ sub_nonneg.mpr (h q)) (Finset.mem_univ p))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  have he : ∑ q, (f 1 q - f U q) = blend R N g U - blend R N g (1:Ω) := by
    simp only [blend,score,heat,read_len,f,gap,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  rw [he] at hs
  unfold r at hs
  unfold penalty
  linarith only [hs]

def sampleZ (M R : ℕ) : ZMod M × ZMod M := (↑(R+2+3 * R / 5:ℕ),↑(R+2:ℕ))
def probe (M R : ℕ) [NeZero M] := gridFace (sampleZ M R) (R+2) (R+2)

theorem flat_plane {R : ℕ} (hr : 128 ≤ R) (hm : 4 * R + 8 ≤ M) (a b : ℕ) (ha : a ≤ 1)
    (hb : b ≤ 1) :
    torusInfDist M (mid M R) (planePoint (sampleZ M R) (R+2+a) (R+2+b)) = 3 * R / 5 := by
  let f := fun (i : Fin 4) ↦ Aperanton.RescaledOffDiagShellBound4D.torusCoordDist M
    (mid M R i) (planePoint (sampleZ M R) (R+2+a) (R+2+b) i)
  have h (d : ℕ) (hd : d ≤ R) :
      Aperanton.RescaledOffDiagShellBound4D.torusCoordDist M (↑(R+2:ℕ)) (↑(R+2+d:ℕ)) = d := by
    unfold Aperanton.RescaledOffDiagShellBound4D.torusCoordDist
    rw [Nat.cast_add (R+2) d, add_sub_cancel_left, show (↑(R+2:ℕ):ZMod M) -
      ((↑(R+2:ℕ):ZMod M)+d) = -(d:ZMod M) by abel, ZMod.neg_val]
    by_cases h₀ : d = 0
    · simp [h₀]
    have hn : (d:ZMod M) ≠ 0 := ZMod.val_pos.mp (by rw [ZMod.val_natCast_of_lt (by omega)];omega)
    rw [ite_eq_right hn,ZMod.val_natCast_of_lt (by omega)]
    omega
  have h₀ : f 0 = a := h _ (by omega)
  have h₁ : f 1 = b := h _ (by omega)
  have h₂ : f 2 = 3 * R / 5 := h _ (by omega)
  have h₃ : f 3 = 0 := h 0 (by omega)
  change Finset.univ.sup f = _
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    exact (show ∀ k : Fin 4, f k ≤ 3 * R / 5 by
      intro k
      fin_cases k
      · exact h₀.le.trans (by omega)
      · exact h₁.le.trans (by omega)
      · exact h₂.le
      · exact h₃.le.trans (by omega)) i
  · exact h₂.ge.trans (Finset.le_sup (f := f) (Finset.mem_univ _))

theorem observed {R : ℕ} (hr : 128 ≤ R) (hm : 4 * R + 8 ≤ M)
    (U V : Ω) (h : ∀ l, torusInfDist M (mid M R) l.1 = 3 * R / 5 → U l = V l) :
    gap U (probe M R) = gap V (probe M R) := by
  let z := sampleZ M R
  let x := planePoint z (R+2) (R+2)
  have he : shiftSite4D x 0 = planePoint z (R+2+1) (R+2) := by
    funext k; fin_cases k <;> simp [shiftSite4D,Function.update,x,planePoint] <;> rfl
  have hf : shiftSite4D x 1 = planePoint z (R+2) (R+2+1) := by
    funext k; fin_cases k <;> simp [shiftSite4D,Function.update,x,planePoint] <;> rfl
  have hx (i) : U (x,i) = V (x,i) := h _ (flat_plane hr hm 0 0 (by decide) (by decide))
  have hy : U (shiftSite4D x 0,1) = V (shiftSite4D x 0,1) :=
    h _ (by rw [he]; exact flat_plane hr hm 1 0 le_rfl (by decide))
  have hz : U (shiftSite4D x 1,0) = V (shiftSite4D x 1,0) :=
    h _ (by rw [hf]; exact flat_plane hr hm 0 1 (by decide) le_rfl)
  change len (U (x,0) * U (shiftSite4D x 0,1) * (U (shiftSite4D x 1,0))⁻¹ * (U (x,1))⁻¹) = _
  rw [hx,hx,hy,hz]
  rfl

theorem free_probe {R : ℕ} (hr : 128 ≤ R) (hm : 4 * R + 8 ≤ M) : internal R (probe M R) := by
  intro g U
  refine observed hr hm _ _ ?_
  intro l hl
  simp [fill,anchors,hl,show 3 * R / 5 ≤ 4 * R / 5 by omega]

def detect (R : ℕ) (g : G) (U : Ω) := min 1 (gap U (probe M R) / len g)
theorem detect_cont (R : ℕ) (g : G) : Continuous (detect (M := M) R g) := by
  have hc : Continuous (fun V : Ω ↦ χ (plaquetteHolonomy4D V (probe M R))) := by
    exact (continuous_charPlaq G su2FundRep).comp (continuous_plaquetteHolonomy4D G _)
  have he : (fun V : Ω ↦ gap V (probe M R)) = fun V ↦
      Real.sqrt (2 - χ (plaquetteHolonomy4D V (probe M R))) := by
    funext V
    rw [read_len,sub_sub_cancel,Real.sqrt_sq (pos_len _)]
    rfl
  unfold detect
  refine continuous_const.min (Continuous.div_const ?_ _)
  rw [he]
  exact (continuous_const.sub hc).sqrt

theorem detect_bounds (R : ℕ) (g : G) (U : Ω) :
    0 ≤ detect R g U ∧ detect R g U ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (pos_len _) (pos_len _)),min_le_left _ _⟩

theorem heat_cont : Continuous (heat (M := M)) := by
  apply continuous_finsetSum
  intro p _
  exact (continuous_charPlaq G su2FundRep).comp (continuous_plaquetteHolonomy4D G _)

theorem at_trial (R : ℕ) (g : G) : fill (anchors M R g) (field g) = field g := by
  funext l
  simp [fill,anchors]
  split <;> rfl

/-- A finite Gibbs comparison. A positive continuous bump pays its
actual Haar mass. No lower bound uniform in the volume is used. -/
theorem cold {A ρ f : Ω → ℝ} (ha : Continuous A) (hc : Continuous ρ) (hf : Continuous f)
    (hp : ∀ U, 0 < ρ U) (hb : ∀ U, f U ≤ 1)
    (U : Ω) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ V, 1 / 4 < f V → A V ≤ A U - δ) :
    ∀ᶠ β : ℝ in atTop,
      (∫ V, Real.exp (β * A V) * ρ V * f V ∂π₀) ≤
        3/8 * ∫ V, Real.exp (β * A V) * ρ V ∂π₀ := by
  let c := A U - δ
  let b := fun V ↦ min 1 (max 0 (A V - c - δ/2))
  have hbc : Continuous b := continuous_const.min
    (continuous_const.max ((ha.sub continuous_const).sub continuous_const))
  have bp (V) : 0 ≤ b V := le_min zero_le_one (le_max_left _ _)
  let r := ∫ V, ρ V * b V ∂π₀
  have hr : 0 < r := by
    have : (π₀).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
    have bu : 0 < b U := lt_min zero_lt_one (lt_max_of_lt_right (by unfold c; linarith))
    exact integral_pos_of_integrable_nonneg_nonzero (hc.mul hbc) (integrable_cont (hc.mul hbc))
      (fun V ↦ mul_nonneg (hp V).le (bp V)) (mul_pos (hp U) bu).ne'
  have he := (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const
    (show (0:ℝ) < δ/2 by positivity))).eventually
      (eventually_ge_atTop (8 * (∫ V, ρ V ∂π₀) / r))
  filter_upwards [he,eventually_ge_atTop 0] with β hβ h₀
  change 8 * _ / r ≤ Real.exp (β * (δ/2)) at hβ
  let w := fun V ↦ Real.exp (β * A V) * ρ V
  have wc : Continuous w := (continuous_const.mul ha).rexp.mul hc
  let d := Real.exp (β * (c+δ/2)) / 8
  have hpw (V) : 0 < w V := mul_pos (Real.exp_pos _) (hp V)
  have hi (V) : w V * f V - 3/8 * w V + d * (ρ V * b V) ≤ Real.exp (β*c) * ρ V := by
    by_cases hl : A V ≤ c
    · have hz : b V = 0 := by
        unfold b
        rw [max_eq_left (by linarith),min_eq_right zero_le_one]
      rw [hz,mul_zero,mul_zero,add_zero]
      have hw : w V ≤ Real.exp (β*c) * ρ V :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hl h₀)) (hp V).le
      linarith only [hw,hpw V,mul_le_mul_of_nonneg_left (hb V) (hpw V).le]
    have hl' : f V ≤ 1 / 4 := le_of_not_gt (fun h' ↦ hl (h V h'))
    have hm : d * (ρ V * b V) ≤ w V / 8 := by
      by_cases hg : c + δ/2 ≤ A V
      · unfold d w
        have h₁ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hg h₀)) (hp V).le
        have h₂ : b V ≤ 1 := min_le_left _ _
        linarith only [h₁,mul_le_mul_of_nonneg_left h₂
          (mul_pos (Real.exp_pos (β*(c+δ/2))) (hp V)).le]
      have hz : b V = 0 := by
        unfold b
        rw [max_eq_left (by linarith),min_eq_right zero_le_one]
      rw [hz,mul_zero,mul_zero]
      exact div_nonneg (hpw V).le (by norm_num)
    linarith only [hm,mul_le_mul_of_nonneg_left hl' (hpw V).le,
      mul_pos (Real.exp_pos (β*c)) (hp V)]
  have i₁ := integrable_cont (ν := π₀) (wc.mul hf)
  have i₂ := (integrable_cont (ν := π₀) wc).const_mul (3/8)
  have i₃ := (integrable_cont (ν := π₀) (hc.mul hbc)).const_mul d
  have ha' := integral_mono ((i₁.sub i₂).add i₃)
    ((integrable_cont (ν := π₀) hc).const_mul (Real.exp (β*c))) hi
  erw [integral_add (i₁.sub i₂) i₃,integral_sub i₁ i₂,integral_const_mul,integral_const_mul,
    integral_const_mul] at ha'
  have hs : Real.exp (β*c) * (∫ V, ρ V ∂π₀) ≤ d*r := by
    unfold d
    rw [mul_add,Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mp hβ) (Real.exp_pos (β*c)).le]
  change (∫ V, w V * f V ∂π₀) ≤ 3/8 * ∫ V, w V ∂π₀
  change (∫ V, w V * f V ∂π₀) - 3/8 * (∫ V, w V ∂π₀) + d*r ≤ _ at ha'
  linarith only [hs,ha']

open Aperanton.WilsonInnerRecord4D (localHead)
def profile (t : ℝ) (u v : L → Option G) (V : Ω) :=
  (1-t) * heat (fill u V) + t * heat (fill v V)

theorem normalized (t : ℝ) (R : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ)
    (u v : L → Option G) (hv : ∀ l, u l = none ↔ v l = none)
    {f : Ω → ℝ} (hf : Continuous f) (hb : ∀ V, f V ≤ 1)
    (U : Ω) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ V, 1 / 4 < f (fill u V) → profile t u v V ≤ profile t u v U - δ) :
    ∀ᶠ β : ℝ in atTop, average β t (origin β R c b σ x u v) u f ≤ 3/8 := by
  let S := fun β ↦ localHead β R c b σ x
  let Y := fun β ↦ origin β R c b σ x u v
  let ρ := fun V ↦ Real.exp (t * S 0 (fill u V))
  have hs : Continuous ρ :=
    (continuous_const.mul ((WilsonInnerRecord4D.head_cont _ _ _ _ _ _).comp (pin_field u))).rexp
  have ha : Continuous (profile t u v) :=
    (continuous_const.mul (heat_cont.comp (pin_field u))).add
      (continuous_const.mul (heat_cont.comp (pin_field v)))
  filter_upwards [cold ha hs (hf.comp (pin_field u)) (fun _ ↦ Real.exp_pos _)
    (fun _ ↦ hb _) U hd h] with β hβ
  have hc : Continuous (Y β) := mixed_cont β (source_cont _ _ _ _ _ _) u v
  let k := S β 1 - S 0 1
  have hk (V : Ω) : S β V = S 0 V + k := by
    unfold k S localHead source centeredHead
    simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Fin.sum_univ_one]
    ring
  have he (w : L → Option G) (hw : ∀ l, u l = none ↔ w l = none) (V) :
      fill w (fill u V) = fill w V := by
    funext l
    by_cases hl : w l = none
    · simp [fill,hl,(hw l).mpr hl]
    · cases hh : w l with
      | none => contradiction
      | some z => simp [fill,hh]
  have hw (V : Ω) : wilsonBoltzmann4D χ β (fill u V) *
      PinnedHeadTest4D.tilt (Y β) t (fill u V) =
      Real.exp (t*k) * (Real.exp (β * profile t u v V) * ρ V) := by
    change _ * Real.exp (t * (S β (fill u V) + boundaryLog β v (fill u V) -
      boundaryLog β u (fill u V))) = _
    rw [hk,boundaryLog,boundaryLog,he v hv,he u (fun _ ↦ Iff.rfl)]
    unfold ρ profile heat wilsonBoltzmann4D wilsonAction4D
    rw [Real.log_exp,Real.log_exp,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  change average β t (Y β) u f ≤ _
  rw [average,meanAt,div_le_iff₀ (denominator_pos β t hc u),parent_form_step,parent_form_step]
  simp only [← mul_assoc]
  simp only [hw]
  have hn : (fun V ↦ Real.exp (t*k) * (Real.exp (β * profile t u v V) * ρ V) * f (fill u V)) =
      fun V ↦ Real.exp (t*k) * (Real.exp (β * profile t u v V) * ρ V * f (fill u V)) := by
    funext;ring
  rw [hn,integral_const_mul,integral_const_mul,mul_left_comm (3/8:ℝ)]
  exact mul_le_mul_of_nonneg_left hβ (Real.exp_pos _).le

theorem chosen (N : ℕ) :
    ∃ g : G, 0 < len g ∧
      2 * areaError M * len g ^ 3 ≤ len g ^ 2 / 32 ∧
      penalty M N * len g ^ 3 ≤ len g ^ 2 / 32 := by
  let B := 1 + |2 * areaError M| + |penalty M N|
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨g,hg,h⟩ := tiny_len (show 0 < 1/(32*B) by positivity)
  have hl : B * len g ≤ 1/32 := by linarith only [(lt_div_iff₀ (by positivity)).mp h]
  refine ⟨g,hg,?_,?_⟩
  · have hk : 2*areaError M ≤ B := by
      unfold B
      linarith only [le_abs_self (2*areaError M),abs_nonneg (penalty M N)]
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (len g)),
      mul_le_mul_of_nonneg_right hk (pow_nonneg hg.le 3)]
  · have hk : penalty M N ≤ B := by
      unfold B
      linarith only [le_abs_self (penalty M N),abs_nonneg (2*areaError M)]
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (len g)),
      mul_le_mul_of_nonneg_right hk (pow_nonneg hg.le 3)]

theorem endpoints {R : ℕ} (hr : 128 ≤ R) (hm : 4 * R + 8 ≤ M) (N : ℕ)
    (c : Bool → ℝ) (b σ : Bool) (g : G) (hg : 0 < len g)
    (ha : 2 * areaError M * len g ^ 3 ≤ len g ^ 2 / 32)
    (hb : penalty M N * len g ^ 3 ≤ len g ^ 2 / 32) :
    let u := anchors M R g
    let v := anchors M R ((g⁻¹)^N)
    let a := 1 / ((N:ℝ)+1)
    ∀ᶠ β : ℝ in atTop, let Y := origin β R c b σ (mid M R) u v
      1 / 4 ≤ average β 0 Y u (detect R g) - average β a Y u (detect R g) := by
  intro u v a
  have hv (l) : u l = none ↔ v l = none :=
    (seals _ _ l).trans (seals _ _ l).symm
  let f : Ω → ℝ := detect R g
  let p := probe M R
  let z := sampleZ M R
  have hf : Continuous f := detect_cont _ _
  have hi : internal R p := free_probe hr hm
  have ha' : 0 < a := by unfold a; positivity
  have he : gap (field g) p = len g := field_gap g z _ _ (by omega)
  have h₀ : ∀ᶠ β : ℝ in atTop,
      average β 0 (origin β R c b σ (mid M R) u v) u (fun V ↦ 1 - f V) ≤ 3/8 := by
    apply normalized _ _ _ _ _ _ u v hv (continuous_const.sub hf)
      (fun V ↦ sub_le_self _ (detect_bounds R g V).1) (field g) (δ := len g^2/32)
      (by positivity)
    intro V h
    have hx : gap (fill u V) p < 3/4 * len g := by
      change 1 - min 1 (gap (fill u V) p / len g) > 1 / 4 at h
      exact (div_lt_iff₀ hg).mp ((min_lt_iff.mp
        (show min 1 (gap (fill u V) p / len g) < 3/4 by linarith)).resolve_left (by norm_num))
    have hl := flux_price hm g V p
    dsimp only at hl
    rw [he] at hl
    have ht : (len g / 4)^2 ≤ (len g - gap (fill u V) p)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hx]) _
    simp only [profile,sub_zero,one_mul,zero_mul,add_zero,u,at_trial]
    unfold u at ht
    linarith only [ht,ha,hl]
  have h₁ : ∀ᶠ β : ℝ in atTop,
      average β a (origin β R c b σ (mid M R) u v) u f ≤ 3/8 := by
    apply normalized _ _ _ _ _ _ u v hv hf (fun V ↦ (detect_bounds R g V).2)
      (1:Ω) (δ := a * (len g^2/32)) (by positivity)
    intro V h
    change 1 / 4 < min 1 (gap (fill (anchors M R g) V) p / len g) at h
    rw [hi] at h
    have hx := (lt_div_iff₀ hg).mp (lt_min_iff.mp h).2
    have hl := neutral_price R N g V p hi
    have ht : (len g / 4)^2 ≤ gap V p ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hx]) _
    have hk (W) : profile a u v W = a * blend R N g W := by
      unfold profile blend score u v
      rw [show 1-a = a*N by unfold a; field_simp; ring]
      ring
    rw [hk,hk,← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith only [hl,ht,hb]) ha'.le
  filter_upwards [h₀,h₁] with β hzero hend
  intro Y
  have hy : Continuous Y := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have hz := avg_sub β 0 hy u (continuous_const (y := 1)) hf
  rw [mean_on_fiber β 0 hy u (fun _ ↦ 1) 1 (fun _ ↦ rfl)] at hz
  change average β 0 Y u (fun V ↦ 1 - f V) ≤ _ at hzero
  change average β a Y u f ≤ _ at hend
  change _ ≤ average β 0 Y u f - average β a Y u f
  linarith only [hz,hzero,hend]

/-- A bounded wall reading that changes on a short interval forces
large integrated energy. This tests the actual centered score. -/
theorem short_test (β : ℝ) {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G)
    (T : Finset L) {f : Ω → ℝ} (hf : Continuous f) (hb : ∀ V, 0 ≤ f V ∧ f V ≤ 1)
    (hfix : ∀ V W, f (fill (fasten T u V) W) = f V)
    (N : ℕ) (he : 1 / 4 ≤ average β 0 Y u f - average β (1 / ((N : ℝ) + 1)) Y u f) :
    ((N:ℝ)+1)/32 ≤ twoEnds β Y u T := by
  let k := (N:ℝ)+1
  let a := 1/k
  have hk : 0 < k := by unfold k; positivity
  have ha : 0 < a := by unfold a; positivity
  have hu : a ≤ 1 := (div_le_iff₀ hk).mpr (by unfold k; linarith)
  let W := fun t ↦ wallEnergy β t Y u T
  let C := covPath β Y u Set.univ f
  have hi : IntervalIntegrable W MeasureTheory.volume 0 1 := energy_time β hy u T
  have hi' := hi.mono_set (show Set.uIcc 0 a ⊆ Set.uIcc (0:ℝ) 1 by
    rw [Set.uIcc_of_le ha.le,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl hu)
  have hj := (cov_cont β u hy hf MeasurableSet.univ).intervalIntegrable
    (μ := MeasureTheory.volume) 0 a
  have hder : (∫ t in (0:ℝ)..a, C t) = average β a Y u f - average β 0 Y u f := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ average_deriv β u hy hf MeasurableSet.univ t) hj,Set.indicator_univ]
  have hstep (t : ℝ) : -k/2 * C t ≤ W t + k^2/16 := by
    let d := wallSignal β t Y u T
    have hd : Continuous d := wallSignal_cont β t hy u T
    have hc : C t = average β t Y u (fun V ↦ f V * d V) := wall_test β t hy hf u T hfix
    have ht := ordered_mean β t hy u
      (f := fun V ↦ (-1)*d V^2 + (-k/2)*(f V*d V))
      (g := fun _ ↦ k^2/16)
      ((continuous_const.mul (hd.pow 2)).add (continuous_const.mul (hf.mul hd)))
      continuous_const fun V ↦ by
        linarith only [sq_nonneg (d V+k/4*f V),
          mul_nonneg (sq_nonneg k) (sub_nonneg.mpr
            (show f V^2 ≤ 1 by nlinarith [(hb V).1,(hb V).2]))]
    rw [mean_linear β t hy u (f := fun V ↦ d V^2) (g := fun V ↦ f V*d V)
      (hd.pow 2) (hf.mul hd),
      mean_on_fiber β t hy u (fun _ ↦ k^2/16) (k^2/16) (fun _ ↦ rfl),← hc] at ht
    change _ ≤ average β t Y u (fun V ↦ d V ^ 2) + _
    linarith only [ht]
  have ic : IntervalIntegrable (fun _ ↦ k^2/16) MeasureTheory.volume 0 a := intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on ha.le (hj.const_mul (-k/2)) (hi'.add ic)
    (fun t _ ↦ hstep t)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi' ic,
    intervalIntegral.integral_const,smul_eq_mul] at h
  change -k/2 * (∫ t in (0:ℝ)..a, C t) ≤ _ at h
  rw [hder,sub_zero,show a*(k^2/16)=k/16 by unfold a;field_simp] at h
  have hle : (∫ t in (0:ℝ)..a, W t) ≤ (∫ t in (0:ℝ)..1, W t) :=
    intervalIntegral.integral_mono_interval le_rfl ha.le hu (ae_of_all _ fun t ↦
      wall_nonneg β t hy u T) hi
  have he' := (two_sides β hy u T).2
  rw [intervalIntegral.integral_comp_sub_left (f := W),sub_self,sub_zero] at he'
  change 1 / 4 ≤ average β 0 Y u f - average β a Y u f at he
  change k/32 ≤ _
  change (∫ t in (0:ℝ)..1, W t) ≤ _ at he'
  linarith only [h,hle,he',mul_le_mul_of_nonneg_left he hk.le]

theorem first_le (β : ℝ) {q : ℝ} (hq : 0 ≤ q) {Y : Ω → ℝ}
    (hy : Continuous Y) (u : L → Option G) (T : ℕ → Finset L) :
    twoEnds β Y u (T 0) ≤ allEnds β q Y u T := by
  have ht (i : ℕ) : 0 ≤ twoEnds β Y u (T i) := by
    rw [ends_eq β hy]
    exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (wall_nonneg β t hy u _)
  unfold allEnds SignedOrderWilson4D.total
  simpa only [pow_zero,one_mul] using Finset.single_le_sum (s := Finset.range 5)
    (f := fun i ↦ q^i * twoEnds β Y u (T i))
    (fun i _ ↦ mul_nonneg (pow_nonneg hq i) (ht i)) (show 0 ∈ Finset.range 5 by decide)

theorem fixed_side {R : ℕ} (hr : 128 ≤ R) (hm : 4 * R + 8 ≤ M) (N : ℕ)
    (c : Bool → ℝ) :
    ∃ u v : L → Option G, throughRadius (mid M R) (4 * R / 5) u ∧
      throughRadius (mid M R) (4 * R / 5) v ∧
      ∀ᶠ β : ℝ in atTop, ∀ (b σ : Bool) (D : ℕ) (q : ℝ), 0 ≤ q →
        ((N:ℝ)+1)/32 ≤ allEnds β q (origin β R c b σ (mid M R) u v) u
          (nearPair (mid M R) R D) := by
  obtain ⟨g,hg,ha,hb⟩ := chosen (M := M) N
  let u := anchors M R g
  let v := anchors M R ((g⁻¹)^N)
  refine ⟨u,v,seals _ _,seals _ _,?_⟩
  have h (b σ) := endpoints hr hm N c b σ g hg ha hb
  filter_upwards [h false false,h false true,h true false,h true true] with β h₀ h₁ h₂ h₃
  intro b σ D q hq
  let Y := origin β R c b σ (mid M R) u v
  have hy : Continuous Y := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  refine le_trans ?_ (first_le β hq hy u (nearPair (mid M R) R D))
  refine short_test β hy u _ (detect_cont R g) (detect_bounds R g) ?_ N ?_
  · intro V W
    have he := observed hr hm (fill (fasten (nearPair (mid M R) R D 0) u V) W) V
      (fun l hl ↦ by simp [fill,fasten,nearPair,radius,hl])
    unfold detect
    rw [he]
  cases b <;> cases σ
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

local notation "slopeC" => oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
local notation "sched" => twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup

/-- One sequence, then all signs, both heads and every nonnegative
geometric weight. The sequence is allowed to grow, as the lower-bound
hypothesis in physical_ends permits. -/
theorem diagonal_schedule (c : Bool → ℝ) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    {b₀ : ℝ} (hb : 2 * slopeC ≤ b₀) :
    ∃ db : ℕ → ℝ, (∀ m, -slopeC ≤ db m) ∧ Tendsto db atTop atTop ∧
    ∀ᶠ m : ℕ in atTop,
      let R := uvAnnulusRadius 16 (twoLoopSpacing 1 1 m)
      let β := sched b₀ db m
      let M₂ := twoLoopTorusSide 1 K m
      let x := mid M₂ R
      ∃ u v : Link4D (cube4 M₂) → Option G, throughRadius x (4 * R / 5) u ∧
        throughRadius x (4 * R / 5) v ∧
        ∀ (b σ : Bool) (D : ℕ) (P : ℝ), 0 ≤ P →
          let q := P * (R:ℝ)^3 * Real.exp (-(β * (53899/2500)))
          (m:ℝ) < allEnds β q (origin β R c b σ x u v) u (nearPair x R D) := by
  let R := fun m ↦ uvAnnulusRadius 16 (twoLoopSpacing 1 1 m)
  let B := fun m ↦ twoLoopTorusSide 1 K m
  let good := fun (m : ℕ) (d : ℝ) ↦
    let x := mid (B m) (R m)
    ∃ u v : Link4D (cube4 (B m)) → Option G, throughRadius x (4*R m/5) u ∧
      throughRadius x (4*R m/5) v ∧
      ∀ (b σ : Bool) (D : ℕ) (q : ℝ), 0 ≤ q →
      (m:ℝ) < allEnds (sched b₀ (fun _ ↦ d) m) q
        (origin (sched b₀ (fun _ ↦ d) m) (R m) c b σ x u v) u (nearPair x (R m) D)
  have hh (m : ℕ) : ∃ d : ℝ, m ≤ d ∧ (128 ≤ R m → 4*R m+8 ≤ B m → good m d) := by
    by_cases hl : 128 ≤ R m ∧ 4*R m+8 ≤ B m
    case neg => exact ⟨m,le_rfl,fun h h' ↦ False.elim (hl ⟨h,h'⟩)⟩
    obtain ⟨u,v,hu,hv,h⟩ := fixed_side hl.1 hl.2 (32*m) c
    obtain ⟨β,hβ⟩ := (h.and (eventually_ge_atTop (sched b₀ (fun _ ↦ 0) m + m))).exists
    let d := β - sched b₀ (fun _ ↦ 0) m
    have hd : sched b₀ (fun _ ↦ d) m = β := by unfold d twoLoopBetaSchedule; ring
    refine ⟨d,le_sub_iff_add_le'.mpr hβ.2,fun _ _ ↦ ⟨u,v,hu,hv,?_⟩⟩
    intro b σ D q hq
    rw [hd]
    exact lt_of_lt_of_le (by push_cast;linarith) (hβ.1 b σ D q hq)
  choose db hdb hgood using hh
  have hs := (oneLoopSlope_and_dyadicStep_pos G su2IsCompactConnectedSimpleLieGroup).1
  have hs₀ : 0 < b₀ := by linarith
  refine ⟨db,fun m ↦ by linarith only [hs,hs₀,hdb m,Nat.cast_nonneg (α := ℝ) m],
    tendsto_atTop_mono hdb (tendsto_natCast_atTop_atTop (R := ℝ)),?_⟩
  filter_upwards [eventually_ge_atTop 7,hK.eventually (eventually_ge_atTop 3)] with m hm hk
  have hl : 128 ≤ R m := by
    unfold R
    rw [dyadic_radius]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hb' : 4*R m+8 ≤ B m := by
    have he : B m = 2 * (2 ^ K m * R m) := by
      unfold B R twoLoopTorusSide dyadicConfBase
      rw [dyadic_radius]
      ring
    have hf := Nat.mul_le_mul_right (R m) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    rw [he]
    omega
  obtain ⟨u,v,hu,hv,h⟩ := hgood m hl hb'
  exact ⟨u,v,hu,hv,fun b σ D P hP ↦ h b σ D _ (by positivity)⟩

def E (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (x : Λ) (R k : ℕ) :=
  ∫ t in (0:ℝ)..1, wallEnergy β t Y u (rim x R k)

theorem range_E (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (hm : 4 * R + 8 ≤ M)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {k : ℕ} (hk : k ≤ R / 32) :
    let Y := origin β R c b σ x u v
    E β Y u x R 0 ≤ E β Y u x R k ∧ E β Y u x R k ≤ scalePrice β R c := by
  intro Y
  have hy : Continuous Y := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have ho := one_range β hr (by omega) c b σ x hu hv
  constructor
  · rcases Nat.eq_zero_or_pos k with rfl|h
    · exact le_rfl
    refine intervalIntegral.integral_mono_on zero_le_one (energy_time β hy u _)
      (energy_time β hy u _) ?_
    intro t _
    refine (one_ring β t hr c b σ x hu hv h hk).trans ?_
    exact mul_le_of_le_one_left (wall_nonneg β t hy u _) (sub_le_self _
      (guaranteed_bounds β (inclusion x R h)).1.le)
  refine le_trans ?_ (held_pressure β hy u ho)
  exact intervalIntegral.integral_mono_on zero_le_one (energy_time β hy u _)
    ((remaining_cont β hy u).intervalIntegrable _ _) fun t _ ↦ wall_le β t hy u 0 ho
      (rim_order hr x hu hk) (fun _ he ↦ Finset.mem_toList.mpr he)

theorem growth_bound (F : ℕ → ℝ) {a J : ℕ} (ha : a ≤ J)
    {C H r : ℝ} (hc : 0 ≤ C) (hr : 1 ≤ r) (hh : H ≤ r ^ (J - a))
    (top : F J ≤ H)
    (h : ∀ i, a ≤ i → i < J → (r - 1) * max 0 (F i - C) ≤ F (i + 1) - F i) :
    F a ≤ C+1 := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have step (k : ℕ) (hk : a+k ≤ J) : r^k * (F a-C) ≤ F (a+k)-C := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hl := (mul_le_mul_of_nonneg_left (le_max_right 0 (F (a+k)-C))
        (sub_nonneg.mpr hr)).trans (h (a+k) (by omega) (by omega))
      rw [pow_succ',mul_assoc,← Nat.add_assoc]
      linarith only [hl,mul_le_mul_of_nonneg_left (ih (by omega)) hp.le]
  have he := step (J-a) (by omega)
  rw [Nat.add_sub_of_le ha] at he
  have hn : F a-C ≤ 1 := by
    apply le_of_mul_le_mul_left _ (pow_pos hp (J-a))
    rw [mul_one]
    linarith only [hc,he,hh,top]
  linarith only [hn]

theorem growth_fails (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (hm : 4 * R + 8 ≤ M)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {a : ℕ} (ha : a < R / 32) {C r : ℝ} (hc : 0 ≤ C) (hr' : 1 ≤ r)
    (hh : scalePrice β R c ≤ r ^ (R / 32 - a)) :
    let Y := origin β R c b σ x u v
    let F := E β Y u x R
    C+1 < allEnds β 0 Y u (nearPair x R 1) →
    ∃ i, a ≤ i ∧ i < R / 32 ∧ F (i + 1) - F i < (r - 1)*max 0 (F i - C) := by
  intro Y F h
  by_contra! hn
  have h₁ := (range_E β hr hm c b σ x hu hv ha.le).1
  have h₂ := (range_E β hr hm c b σ x hu hv (k := R / 32) le_rfl).2
  have h₃ := growth_bound F ha.le hc hr' hh h₂ hn
  have hy : Continuous Y := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have h₄ := (two_sides β hy u (rim x R 0)).1
  rw [intervalIntegral.integral_comp_sub_left (f := fun t ↦ wallEnergy β t Y u (rim x R 0)),
    sub_self,sub_zero] at h₄
  have he : allEnds β 0 Y u (nearPair x R 1) = twoEnds β Y u (rim x R 0) := by
    simp [allEnds,SignedOrderWilson4D.total,Finset.sum_range_succ,rim,nearPair]
  rw [he] at h
  exact h.not_ge (h₄.trans (h₁.trans h₃))

/-- Use the clean comparison with a single centre, before choosing either
head, its sign or any of the six disclosure lists. -/
theorem clean_obstruction (c : Bool → ℝ) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    {b₀ : ℝ} (hb : 2 * slopeC ≤ b₀) :
    ∃ db : ℕ → ℝ, (∀ m, -slopeC ≤ db m) ∧ Tendsto db atTop atTop ∧
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧ ∀ᶠ m : ℕ in atTop,
      let R := uvAnnulusRadius 16 (twoLoopSpacing 1 1 m)
      let β := sched b₀ db m
      let M₂ := twoLoopTorusSide 1 K m
      let x := mid M₂ R
      let q := P * (R:ℝ)^3 * Real.exp (-(β * (53899/2500)))
      q * R ≤ 1 ∧ ∃ u v : Link4D (cube4 M₂) → Option G, throughRadius x (4 * R / 5) u ∧
        throughRadius x (4 * R / 5) v ∧
        ∀ (b σ : Bool) (es : ℕ → List (Link4D (cube4 M₂))),
        (∀ i, i ≤ 5 → (es i).Nodup ∧ ∀ l, l ∈ es i ↔ l ∈ nearPair x R D i) →
        let S := source β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x)
        (m:ℝ) < 3/2 * cleanPrice β q (mixed β S u v) u 5 es + 1/4 := by
  obtain ⟨db,hd,ht,h⟩ := diagonal_schedule c hK hb
  obtain ⟨D,P,hD,hP,hx⟩ := physical_ends (M₁ := 1) (show (0:ℝ)<1 by norm_num)
    (show (0:ℝ)<16 by norm_num) hb hd hK
  refine ⟨db,hd,ht,D,P,hD,hP,?_⟩
  filter_upwards [h,hx c 1 zero_lt_one] with m hm hh
  intro R β M₂ x q
  obtain ⟨u,v,hu,hv,ha⟩ := hm
  refine ⟨hh.1,u,v,hu,hv,?_⟩
  intro b σ es he
  have he' := (hh.2 1 (fun _ ↦ b) (fun _ ↦ σ) (fun _ ↦ x)
    (fun i j hne ↦ (hne (Subsingleton.elim i j)).elim) (fun _ ↦ u) (fun _ ↦ v)
    (fun _ ↦ hu) (fun _ ↦ hv) (fun _ ↦ es) (fun _ ↦ he)).2
  simp only [Fin.sum_univ_one,Nat.cast_one,one_mul] at he'
  exact (ha b σ D P hP.le).trans_le he'

/-- No onset uniform over the convergent remainders. Here the remainder
is chosen AFTER the tested index, and is zero at every other index. -/
theorem one_spike (c : Bool → ℝ) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    {b₀ : ℝ} (hb : 2 * slopeC ≤ b₀) :
    ∀ᶠ m : ℕ in atTop,
    ∃ db : ℕ → ℝ, (∀ j, -slopeC ≤ db j) ∧ Tendsto db atTop (𝓝 0) ∧
      (∀ j, j ≠ m → db j = 0) ∧
      let R := uvAnnulusRadius 16 (twoLoopSpacing 1 1 m)
      let β := sched b₀ db m
      let M₂ := twoLoopTorusSide 1 K m
      let x := mid M₂ R
      ∃ u v : Link4D (cube4 M₂) → Option G, throughRadius x (4 * R / 5) u ∧
        throughRadius x (4 * R / 5) v ∧
        ∀ (b σ : Bool) (D : ℕ) (P : ℝ), 0 ≤ P →
          let q := P * (R:ℝ)^3 * Real.exp (-(β * (53899/2500)))
          (m:ℝ) < allEnds β q (origin β R c b σ x u v) u (nearPair x R D) := by
  obtain ⟨d,hd,_,h⟩ := diagonal_schedule c hK hb
  filter_upwards [h] with m hm
  let db := fun j ↦ if j = m then d m else 0
  have he (j : ℕ) (hj : j ≠ m) : db j = 0 := by simp [db,hj]
  have h₀ : -slopeC ≤ 0 := neg_nonpos.mpr
    (oneLoopSlope_and_dyadicStep_pos G su2IsCompactConnectedSimpleLieGroup).1.le
  refine ⟨db,fun j ↦ ?_,?_,he,?_⟩
  · unfold db
    split
    · exact hd m
    · exact h₀
  · apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [eventually_gt_atTop m] with j hj using (he j hj.ne').symm
  · have eq : sched b₀ db m = sched b₀ d m := by simp [twoLoopBetaSchedule,db]
    rw [eq]
    exact hm

end
end Aperanton.WilsonPinnedFlux4D
