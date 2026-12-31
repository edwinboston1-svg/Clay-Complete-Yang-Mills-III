import Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D

/-!
# A common conditional force for an incomplete Wilson record

A two-site belt separates all the core boxes together from the varied link.
No step assumes that other shells or the other first records are complete.
Three copies of raw probability Haar supply belt, interior, exterior. Unused
coordinates, including overwritten pins, integrate to one.

Factor the actual plaquette weight before differentiating the exterior
factor. The interior has no dependence on the trial. The score at the
trial therefore projects to exactly the same function of the belt for
the ordinary mass, the jointly tilted mass and the site insertion.
-/

namespace Aperanton.TheJointSeparatingLayerAtAWilsonPivot4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.Peristrophe Aperanton.ContinuumO4Restoration4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
open Aperanton.PeriodicCirclePinByPinTwistBridge4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D

open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

variable {M : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "L" => Link4D N
local notation "Ω" => (L → G₂)
local notation "Λ" => Site4D N

local notation "π₀" => linkHaar4D G₂ N

variable {n : ℕ}

def near (x : Fin n → Λ) (r : ℕ) (a : Λ) := ∃ j, torusInfDist M (x j) a ≤ r

open scoped Classical in
def join (x : Fin n → Λ) (r : ℕ) (y u v : Ω) : Ω := fun l ↦
  if near x r l.1 then u l else if near x (r+2) l.1 then y l else v l

omit [NeZero M] in
theorem join_cont (x : Fin n → Λ) (r : ℕ)
    {T : Type*} [TopologicalSpace T] {y u v : T → Ω}
    (hy : Continuous y) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t ↦ join x r (y t) (u t) (v t)) := by
  classical
  refine continuous_pi fun l ↦ ?_
  by_cases hl : near x r l.1
  · simp only [join, ite_eq_left hl]
    exact (continuous_apply l).comp hu
  by_cases ho : near x (r+2) l.1
  · simp only [join, ite_eq_right hl, ite_eq_left ho]
    exact (continuous_apply l).comp hy
  simp only [join, ite_eq_right hl, ite_eq_right ho]
  exact (continuous_apply l).comp hv

omit [NeZero M] in
theorem diagonal (x : Fin n → Λ) (r : ℕ)
    (y u v : Ω) :
    join x r y (y*u) (y*v) = y * join x r 1 u v := by
  classical
  funext l
  simp only [join, Pi.mul_apply, Pi.one_apply]
  split_ifs <;> simp

theorem reassemble (x : Fin n → Λ) (r : ℕ)
    {g : Ω → ℝ} (hg : Continuous g) :
    (∫ y, ∫ u, ∫ v, g (join x r y u v) ∂π₀ ∂π₀ ∂π₀) = ∫ U, g U ∂π₀ := by
  let _ : (π₀).IsMulLeftInvariant := by unfold linkHaar4D; infer_instance
  let _ : (π₀).IsMulRightInvariant := by unfold linkHaar4D; infer_instance
  let _ : (Measure.prod π₀ π₀).IsMulLeftInvariant := inferInstance
  let t := fun p : Ω × Ω ↦ join x r 1 p.1 p.2
  have ht : Continuous t := join_cont x r continuous_const continuous_fst continuous_snd
  have he (y : Ω) : (∫ u, ∫ v, g (join x r y u v) ∂π₀ ∂π₀) =
      ∫ p, g (y * t p) ∂(Measure.prod π₀ π₀) := by
    have hi : Integrable (fun p : Ω × Ω ↦ g (join x r y p.1 p.2)) (Measure.prod π₀ π₀) :=
      intC (hg.comp (join_cont x r continuous_const continuous_fst continuous_snd))
    rw [← integral_prod _ hi,
      ← integral_mul_left_eq_self (fun p : Ω × Ω ↦ g (join x r y p.1 p.2)) (y, y)]
    exact integral_congr_ae (ae_of_all _ fun p ↦ congrArg g (diagonal x r y p.1 p.2))
  simp_rw [he]
  rw [integral_integral_swap]
  · simp_rw [integral_mul_right_eq_self g, integral_const, probReal_univ, one_smul]
  exact intC (hg.comp (continuous_fst.mul (ht.comp continuous_snd)))



def W (β : ℝ) (h : L → Option G₂) (e : L)
    (z : G₂) (U : Ω) := wilsonBoltzmann4D χ β (pin h e z U)

def inside (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L)
    (y u : Ω) :=
  W β h e 1 (join x r y u 1) / W β h e 1 (join x r y 1 1)

def outside (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L)
    (z : G₂) (y v : Ω) := W β h e z (join x r y 1 v)

theorem W_pos (β : ℝ) (h : L → Option G₂) (e : L)
    (z : G₂) (U : Ω) : 0 < W β h e z U := wilsonBoltzmann4D_pos χ β _

theorem W_cont (β : ℝ) (h : L → Option G₂) (e : L)
    (z : G₂) : Continuous (W β h e z) :=
  (continuous_wilsonBoltzmann4D G₂ (continuous_charPlaq G₂ su2FundRep) β).comp (pin_cont h e z)

theorem face_eq (p : Plaquette4D N) {U V : Ω}
    (heq : ∀ l : L, torusInfDist M p.1 l.1 ≤ 1 → U l = V l) :
    plaquetteHolonomy4D U p = plaquetteHolonomy4D V p := by
  have hb (j : Fin 4) : U (p.1, j) = V (p.1, j) :=
    heq _ (by simp [torusInfDist_self])
  have hs (j k : Fin 4) : U (shiftSite4D p.1 j, k) = V (shiftSite4D p.1 j, k) :=
    heq _ (torusInfDist_shiftSite4D_le_one p.1 j)
  simp only [plaquetteHolonomy4D, hb, hs]

/-- The factorization is valid for every trial, including in a record
whose held faces are interspersed with freely varying ones. -/
theorem factor_weight (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L)
    (he : ¬near x (r+2) e.1) (z : G₂) (y u v : Ω) :
    W β h e z (join x r y u v) = inside x r β h e y u * outside x r β h e z y v := by
  classical
  let P := fun z u v ↦ pin h e z (join x r y u v)
  let A := fun z u v (p : Plaquette4D N) ↦ χ (plaquetteHolonomy4D (P z u v) p)
  have square (p : Plaquette4D N) :
      A z u v p + A 1 1 1 p = A 1 u 1 p + A z 1 v p := by
    by_cases hc : near x (r+1) p.1
    · obtain ⟨j,hj⟩ := hc
      have eq (a : Ω) : A z a v p = A 1 a 1 p := by
        apply congrArg χ
        refine face_eq p fun l hl ↦ ?_
        have hn : near x (r+2) l.1 :=
          ⟨j, (torusInfDist_triangle (x j) p.1 l.1).trans (by omega)⟩
        have hne : l ≠ e := fun eql ↦ he (eql ▸ hn)
        simp only [P, pin, ite_eq_right hne, join, ite_eq_left hn]
      rw [eq, eq]
    have eq (w : G₂) (b : Ω) : A w u b p = A w 1 b p := by
      apply congrArg χ
      refine face_eq p fun l hl ↦ ?_
      have hn : ¬near x r l.1 := by
        rintro ⟨j,hj⟩
        apply hc
        refine ⟨j, (torusInfDist_triangle (x j) l.1 p.1).trans ?_⟩
        rw [torusInfDist_symm M l.1 p.1]
        omega
      simp only [P, pin, join, ite_eq_right hn]
    rw [eq, eq, add_comm]
  have ht : wilsonAction4D χ β (P z u v) + wilsonAction4D χ β (P 1 1 1) =
      wilsonAction4D χ β (P 1 u 1) + wilsonAction4D χ β (P z 1 v) := by
    unfold wilsonAction4D
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact congrArg (β * ·) (Finset.sum_congr rfl fun p _ ↦ square p)
  have hw : W β h e z (join x r y u v) * W β h e 1 (join x r y 1 1) =
      W β h e 1 (join x r y u 1) * W β h e z (join x r y 1 v) := by
    unfold W wilsonBoltzmann4D
    rw [← Real.exp_add, ← Real.exp_add]
    exact congrArg Real.exp ht
  unfold inside outside
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff (W_pos β h e 1 _).ne').2 hw

def score (β : ℝ) (h : L → Option G₂) (e : L)
    (z : G₂) (i : Fin 3) (U : Ω) := su2WilsonScore β e i (pin h e z U)

theorem score_cont (β : ℝ) (h : L → Option G₂) (e : L)
    (z : G₂) (i : Fin 3) : Continuous (score β h e z i) :=
  continuous_pair (g := su2WilsonActionLieDerivAt β e i)
    (a := fun _ : Ω ↦ (0 : ℝ)) (b := pin h e z)
    (continuous_su2WilsonActionLieDerivAt β e i) continuous_const (pin_cont h e z)

theorem W_deriv (β : ℝ) (h : L → Option G₂) (e : L)
    (z : G₂) (i : Fin 3) (U : Ω) :
    HasDerivAt (fun t ↦ W β h e (z * su2PauliRot i t) U)
      (W β h e z U * score β h e z i U) 0 := by
  simp only [W, pin_right, score, su2WilsonScore]
  simpa only [su2PauliRot_zero, linkRightMul_one] using
    hasDerivAt_wilsonBoltzmann4D_pauliRot β e i 0 (pin h e z U)

theorem score_outside (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L)
    (he : ¬near x (r+2) e.1) (z : G₂) (i : Fin 3) (y u v : Ω) :
    score β h e z i (join x r y u v) = score β h e z i (join x r y 1 v) := by
  have hd := W_deriv β h e z i (join x r y u v)
  simp_rw [factor_weight x r β h e he] at hd
  have hh := (hd.unique ((W_deriv β h e z i (join x r y 1 v)).const_mul
    (inside x r β h e y u)))
  rw [← factor_weight x r β h e he] at hh
  apply mul_left_cancel₀ (W_pos β h e z (join x r y u v)).ne'
  rw [hh, ← mul_assoc]
  exact congrArg (· * score β h e z i (join x r y 1 v))
    (factor_weight x r β h e he z y u v).symm

/-- At fixed pins an interior insertion depends only on the interior copy. -/
def Internal (x : Fin n → Λ) (r : ℕ)
    (f : Ω → ℝ) : Prop := ∀ U V : Ω,
  (∀ l : L, near x r l.1 → U l = V l) → f U = f V

theorem core_internal (x : Fin n → Λ) (r : ℕ) (β : ℝ)
    (R : ℕ) (hr : R / 2 + 2 ≤ r) (c : Bool → ℝ)
    (b ε : Fin n → Bool) :
    Internal x r (site β R c b ε x) ∧
    Internal x r (fun U ↦ Real.exp (source β R c b ε x U)) := by
  have hc (U V : Ω) (ha : ∀ l : L, near x r l.1 → U l = V l)
      (j : Fin n) (y : Λ) (hy : torusInfDist M (x j) y ≤ R/2) :
      centeredHead β (b j) y U = centeredHead β (b j) y V := by
    refine head_local _ _ _ fun a k hk ↦ ha (a, k) ⟨j, ?_⟩
    exact (torusInfDist_triangle _ y a).trans (by omega)
  constructor
  · intro U V ha
    unfold site
    apply congrArg (fun t : ℝ ↦ (((R / 2 + 1 : ℕ) : ℝ) ^ 4) * t)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc U V ha j (x j) (by rw [torusInfDist_self]; exact Nat.zero_le _)]
  intro U V ha
  apply congrArg Real.exp
  unfold source
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  apply congrArg (fun t : ℝ ↦ amplitude R c b ε j * t)
  exact Finset.sum_congr rfl fun y hy ↦ hc U V ha j y (torusInfDist_le_of_mem_coreBoxAt hy)



def belt (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    (f : Ω → ℝ) (y : Ω) :=
  ∫ u, ∫ v, W β h e z (join x r y u v) * f (pin h e z (join x r y u v)) ∂π₀ ∂π₀

def avg (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    (f : Ω → ℝ) (y : Ω) :=
  ∫ v, outside x r β h e z y v * f (join x r y 1 v) ∂π₀

def force (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    (i : Fin 3) (y : Ω) :=
  avg x r β h e z (score β h e z i) y / avg x r β h e z (fun _ ↦ 1) y

theorem positive_mean {g : Ω → ℝ} (hg : Continuous g) (hp : ∀ U, 0 < g U) :
    0 < ∫ U, g U ∂π₀ := by
  rw [integral_pos_iff_support_of_nonneg (fun U ↦ (hp U).le) (intC hg)]
  rw [show Function.support g = Set.univ from Set.eq_univ_of_forall fun U ↦ (hp U).ne',
    measure_univ]
  exact one_pos

theorem avg_cont (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    {f : Ω → ℝ} (hf : Continuous f) :
    Continuous (avg x r β h e z f) :=
  continuous_integral_compact π₀ _ (((W_cont β h e z).mul hf).comp
    (join_cont x r continuous_fst continuous_const continuous_snd))

theorem avg_pos (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    (y : Ω) : 0 < avg x r β h e z (fun _ ↦ 1) y :=
  positive_mean (((W_cont β h e z).mul continuous_const).comp
    (join_cont x r continuous_const continuous_const continuous_id))
    (fun _ ↦ mul_pos (W_pos β h e z _) one_pos)

theorem force_cont (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    (i : Fin 3) : Continuous (force x r β h e z i) :=
  (avg_cont x r β h e z (score_cont β h e z i)).div
    (avg_cont x r β h e z continuous_const) (fun y ↦ (avg_pos x r β h e z y).ne')

theorem belt_cont (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    {f : Ω → ℝ} (hf : Continuous f) :
    Continuous (belt x r β h e z f) := by
  unfold belt
  refine continuous_integral_compact π₀ _ ?_
  refine continuous_integral_compact π₀ _ ?_
  exact ((W_cont β h e z).mul (hf.comp (pin_cont h e z))).comp
    (join_cont x r (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst) continuous_snd)

theorem belt_pos (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    {f : Ω → ℝ} (hf : Continuous f) (hp : ∀ U, 0 < f U) (y : Ω) :
    0 < belt x r β h e z f y := by
  have hc := (W_cont β h e z).mul (hf.comp (pin_cont h e z))
  refine positive_mean (continuous_integral_compact π₀ _ (hc.comp
    (join_cont x r continuous_const continuous_fst continuous_snd))) fun u ↦ ?_
  exact positive_mean (hc.comp (join_cont x r continuous_const continuous_const continuous_id))
    fun _ ↦ mul_pos (W_pos β h e z _) (hp _)

theorem belt_mass (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    {f : Ω → ℝ} (hf : Continuous f) :
    (∫ y, belt x r β h e z f y ∂π₀) = mass β h e f z :=
  reassemble x r ((W_cont β h e z).mul (hf.comp (pin_cont h e z)))

/-- The projection equality at each belt, before averaging or applying
any inequality. The two factors may have arbitrary signs. -/
theorem belt_flux (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    (he : ¬near x (r+2) e.1) {f : Ω → ℝ} (hi : Internal x r f)
    (i : Fin 3) (y : Ω) :
    belt x r β h e z (fun U ↦ su2WilsonScore β e i U * f U) y =
      belt x r β h e z f y * force x r β h e z i y := by
  classical
  have freeze (u v : Ω) : f (pin h e z (join x r y u v)) = f (pin h e z u) := by
    refine hi _ _ fun l hl ↦ ?_
    simp only [pin, join, ite_eq_left hl]
  unfold belt
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  let K := inside x r β h e y u * f (pin h e z u)
  have eq (v : Ω) : W β h e z (join x r y u v) *
      (su2WilsonScore β e i (pin h e z (join x r y u v)) * f (pin h e z (join x r y u v))) =
      K * (outside x r β h e z y v * score β h e z i (join x r y 1 v)) := by
    change W _ _ _ _ _ * (score β h e z i _ * _) = _
    rw [score_outside x r β h e he, factor_weight x r β h e he, freeze]
    unfold K
    ring
  have eq₀ (v : Ω) : W β h e z (join x r y u v) * f (pin h e z (join x r y u v)) =
      K * (outside x r β h e z y v * 1) := by
    rw [factor_weight x r β h e he, freeze]
    unfold K
    ring
  simp_rw [eq, eq₀, integral_const_mul]
  change K * avg x r β h e z (score β h e z i) y =
    K * avg x r β h e z (fun _ ↦ 1) y * _
  unfold force
  rw [mul_assoc K (avg x r β h e z (fun _ ↦ 1) y),
    mul_div_cancel₀ _ (avg_pos x r β h e z y).ne']

theorem layer_integral (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    (he : ¬near x (r+2) e.1)
    {f : Ω → ℝ} (hf : Continuous f) (hi : Internal x r f) (i : Fin 3) :
    response π₀ (belt x r β h e z f) (force x r β h e z i) = flux β h e f z i := by
  unfold response
  simp_rw [← belt_flux x r β h e z he hi i]
  exact belt_mass x r β h e z (((continuous_su2WilsonActionLieDerivAt β e i).comp
    ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).mul hf)

set_option maxHeartbeats 1500000 in
-- Normalize three separate integrals and their fluxes on the complete link space.
/-- Unconditional finite comparison of the actual angular currents.
V only contains within-law fluctuations of the force after integrating
the entire exterior. No independent choices of trial occur. -/
theorem wilson_comparison (x : Fin n → Λ) (r : ℕ) (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    (R : ℕ) (hr : R / 2 + 2 ≤ r) (he : ¬near x (r+2) e.1)
    (c : Bool → ℝ) (b ε : Fin n → Bool) :
    let X := site β R c b ε x
    let T := fun U ↦ Real.exp (source β R c b ε x U)
    let a := mass β h e (fun _ ↦ 1) z
    let t := mass β h e T z
    let g := mass β h e X z
    let da := flux β h e (fun _ ↦ 1) z
    let dt := flux β h e T z
    let dg := flux β h e X z
    let p := fun y ↦ belt x r β h e z (fun _ ↦ 1) y / a
    let q := fun y ↦ belt x r β h e z T y / t
    let s := fun y ↦ belt x r β h e z X y / a - (g/a) * p y
    let V := ∑ i, spread π₀ p q (force x r β h e z i) (da i / a) (dt i / t)
    (∑ i, (likeCurrent a t (da i) (dt i) / (a^2*t))^2) ≤
      charge π₀ p q (fun y ↦ p y - q y) * V ∧
    (∑ i, (signedCurrent a t g (da i) (dt i) (dg i) / (a^2*t))^2) ≤
      charge π₀ p q (fun y ↦ p y + s y - q y) * V := by
  intro X T a t g da dt dg p q s V
  obtain ⟨hX,hT⟩ := core_internal x r β R hr c b ε
  have h₀ : Continuous (fun _ : Ω ↦ (1 : ℝ)) := continuous_const
  have ct : Continuous T := Real.continuous_exp.comp (source_cont β R c b ε x)
  have cx : Continuous X := site_cont β R c b ε x
  have pt : ∀ U, 0 < T U := fun _ ↦ Real.exp_pos _
  have ha : 0 < a := mass_pos β h e h₀ (fun _ ↦ one_pos) z
  have ht : 0 < t := mass_pos β h e ct pt z
  have cp : Continuous p := (belt_cont x r β h e z h₀).div_const a
  have cq : Continuous q := (belt_cont x r β h e z ct).div_const t
  have cs : Continuous s :=
    ((belt_cont x r β h e z cx).div_const a).sub (continuous_const.mul cp)
  have np : (∫ y, p y ∂π₀) = 1 := by
    unfold p
    rw [integral_div, belt_mass x r β h e z h₀, div_self ha.ne']
  have nq : (∫ y, q y ∂π₀) = 1 := by
    unfold q
    rw [integral_div, belt_mass x r β h e z ct, div_self ht.ne']
  have ns : (∫ y, s y ∂π₀) = 0 := by
    unfold s
    erw [integral_sub (intC ((belt_cont x r β h e z cx).div_const a))
      (intC (continuous_const.mul cp)), integral_div, integral_const_mul,
      np, mul_one, belt_mass x r β h e z cx, sub_self]
  have hp (i) : response π₀ p (force x r β h e z i) = da i / a := by
    have hu := layer_integral x r β h e z he h₀ (fun _ _ _ ↦ rfl) i
    unfold response at hu ⊢
    unfold p
    simp_rw [div_mul_eq_mul_div, integral_div, hu]
    rfl
  refine both_currents ha ht cp cq cs (force_cont x r β h e z)
    (fun y ↦ div_pos (belt_pos x r β h e z h₀ (fun _ ↦ one_pos) y) ha)
    (fun y ↦ div_pos (belt_pos x r β h e z ct pt y) ht) np nq ns hp ?_ ?_
  · intro i
    have hu := layer_integral x r β h e z he ct hT i
    unfold response at hu ⊢
    unfold q
    simp_rw [div_mul_eq_mul_div, integral_div, hu]
    rfl
  intro i
  have hv := layer_integral x r β h e z he cx hX i
  have hu := hp i
  unfold response at hv hu ⊢
  unfold s
  have cf := force_cont x r β h e z i
  simp only [sub_mul]
  erw [integral_sub (intC (((belt_cont x r β h e z cx).div_const a).mul cf))
    (intC ((continuous_const.mul cp).mul cf))]
  change (∫ y, belt x r β h e z X y / a * force x r β h e z i y ∂π₀) -
    (∫ y, g/a * p y * force x r β h e z i y ∂π₀) = _
  simp_rw [mul_assoc (g/a), integral_const_mul, hu]
  rw [show (fun y ↦ belt x r β h e z X y / a * force x r β h e z i y) =
      fun y ↦ belt x r β h e z X y * force x r β h e z i y / a from
      funext fun _ ↦ div_mul_eq_mul_div _ _ _, integral_div, hv]

end
end Aperanton.TheJointSeparatingLayerAtAWilsonPivot4D
