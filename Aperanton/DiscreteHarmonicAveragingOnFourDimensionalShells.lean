/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WeitzenbockLatticeGreenTent4D

/-!
# Discrete harmonic averaging on four-dimensional shells

Use the Dirichlet Green function of each finite ball. The explicit supersolution
1 / (2 + |x|²) bounds the mass crossing any one boundary edge. Averaging over
consecutive radii gives an exact mean value formula with positive weights and
a source term for the lattice Laplacian.
-/

namespace Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells

open Aperanton.WeitzenbockLatticeGreenTent4D

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4

/-! ## Comparison on a finite lattice domain -/

def boundary (D : Finset Z) (u : Z → ℝ) : Prop :=
  ∀ x ∈ D, ∀ i, (shiftZ4 x i ∉ D → u (shiftZ4 x i) ≤ 0) ∧
    (unshiftZ4 x i ∉ D → u (unshiftZ4 x i) ≤ 0)

theorem maximum_principle (D : Finset Z) (u : Z → ℝ) (hb : boundary D u)
    (hl : ∀ x ∈ D, 0 ≤ lapZ4 u x) : ∀ x ∈ D, u x ≤ 0 := by
  intro z hz
  by_contra! hp
  obtain ⟨y,hy,hmax⟩ := D.exists_max_image u ⟨z,hz⟩
  let E := D.filter (fun x ↦ u x = u y)
  have hE : y ∈ E := Finset.mem_filter.mpr ⟨hy,rfl⟩
  obtain ⟨x,hx,ht⟩ := E.exists_max_image (fun x ↦ x 0) ⟨y,hE⟩
  obtain ⟨hd,he⟩ := Finset.mem_filter.mp hx
  have hpos : 0 < u x := he.symm ▸ hp.trans_le (hmax z hz)
  have hne (w : Z) (h : w ∉ D → u w ≤ 0) : u w ≤ u x := by
    by_cases hw : w ∈ D
    · exact (hmax w hw).trans_eq he.symm
    exact (h hw).trans hpos.le
  have h₁ (i : Fin 4) := hne _ (hb x hd i).1
  have h₂ (i : Fin 4) := hne _ (hb x hd i).2
  have hs : u (shiftZ4 x 0) < u x := by
    refine lt_of_le_of_ne (h₁ 0) (fun h ↦ ?_)
    have hu : shiftZ4 x 0 ∈ D := by
      by_contra hnot
      exact hpos.not_ge (h ▸ (hb x hd 0).1 hnot)
    have hmem : shiftZ4 x 0 ∈ E := Finset.mem_filter.mpr ⟨hu,h.trans he⟩
    have := ht _ hmem
    simp [shiftZ4] at this
  have ha := hl x hd
  rw [lapZ4_eq_sum_secondDiff] at ha
  refine ha.not_gt (Finset.sum_neg' (fun i _ ↦ ?_) ⟨0,Finset.mem_univ _,?_⟩)
  · linarith only [h₁ i,h₂ i]
  linarith only [hs,h₂ 0]

theorem lap_sub (f g : Z → ℝ) (x : Z) :
    lapZ4 (fun y ↦ f y - g y) x = lapZ4 f x - lapZ4 g x := by
  simp only [lapZ4_eq_sum_secondDiff,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem lap_neg (f : Z → ℝ) (x : Z) :
    lapZ4 (fun y ↦ -f y) x = -lapZ4 f x := by
  simp only [lapZ4_eq_sum_secondDiff,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

def extend (D : Finset Z) (u : D → ℝ) (x : Z) : ℝ :=
  if hx : x ∈ D then u ⟨x,hx⟩ else 0

def dirichlet (D : Finset Z) : (D → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun u x := -lapZ4 (extend D u) x.val
  map_add' u v := by
    funext x
    have ht (y : Z) : extend D (u + v) y = extend D u y + extend D v y := by
      unfold extend
      split <;> simp
    simp only [Pi.add_apply,lapZ4_eq_sum_secondDiff,ht,← neg_add,← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  map_smul' c u := by
    funext x
    have ht (y : Z) : extend D (c • u) y = c * extend D u y := by
      unfold extend
      split <;> simp
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,lapZ4_eq_sum_secondDiff,
      ht,mul_neg,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem dirichlet_injective (D : Finset Z) : Function.Injective (dirichlet D) := by
  have hle (u v : D → ℝ) (h : dirichlet D u = dirichlet D v) (x : D) : u x ≤ v x := by
    have hb : boundary D (fun y ↦ extend D u y - extend D v y) := by
      intro y _ i
      constructor <;> intro hn <;> simp [extend,hn]
    have hr (y) (hy : y ∈ D) : 0 ≤ lapZ4 (fun w ↦ extend D u w - extend D v w) y := by
      have he : -lapZ4 (extend D u) y = -lapZ4 (extend D v) y := congrFun h ⟨y,hy⟩
      rw [lap_sub,neg_inj.mp he,sub_self]
    have ht := maximum_principle D _ hb hr x.val x.property
    simpa [extend] using ht
  intro u v h
  exact funext fun x ↦ le_antisymm (hle u v h x) (hle v u h.symm x)

/-- The pole is at zero. -/
def IsGreen (D : Finset Z) (g : Z → ℝ) : Prop :=
  (∀ x, x ∉ D → g x = 0) ∧ ∀ x ∈ D, -lapZ4 g x = if x = 0 then 1 else 0

theorem green_exists (D : Finset Z) : ∃ g, IsGreen D g := by
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective (dirichlet_injective D)
    (fun x ↦ if x.val = 0 then 1 else 0)
  exact ⟨extend D u,fun x hx ↦ by simp [extend,hx],fun x hx ↦ congrFun hu ⟨x,hx⟩⟩

theorem IsGreen.nonneg {D : Finset Z} {g : Z → ℝ} (h : IsGreen D g) (x : Z) :
    0 ≤ g x := by
  by_cases hx : x ∈ D
  · have hb : boundary D (fun y ↦ -g y) := by
      intro y _ i
      constructor <;> intro hn <;> simp [h.1 _ hn]
    have hl (y) (hy : y ∈ D) : 0 ≤ lapZ4 (fun w ↦ -g w) y := by
      rw [lap_neg,h.2 y hy]
      split <;> norm_num
    exact neg_nonpos.mp (maximum_principle D _ hb hl x hx)
  exact (h.1 x hx).ge

/-! ## A rational supersolution in dimension four -/

def rho (x : Z) : ℝ := ∑ i, (x i : ℝ) ^ 2

theorem rho_nn (x : Z) : 0 ≤ rho x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem coord_le (x : Z) (i : Fin 4) : (x i : ℝ) ^ 2 ≤ rho x :=
  Finset.single_le_sum (f := fun i ↦ (x i : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)

theorem rho_zero : rho 0 = 0 := by simp [rho]

theorem rho_step (x : Z) (i : Fin 4) :
    rho (shiftZ4 x i) = rho x + 1 + 2 * x i ∧
    rho (unshiftZ4 x i) = rho x + 1 - 2 * x i := by
  have h₁ (k : Fin 4) : (shiftZ4 x i k : ℝ) ^ 2 =
      (x k : ℝ) ^ 2 + if k = i then 1 + 2 * (x i : ℝ) else 0 := by
    by_cases hk : k = i
    · subst k
      simp [shiftZ4]
      ring
    simp [shiftZ4,hk]
  have h₂ (k : Fin 4) : (unshiftZ4 x i k : ℝ) ^ 2 =
      (x k : ℝ) ^ 2 + if k = i then 1 - 2 * (x i : ℝ) else 0 := by
    by_cases hk : k = i
    · subst k
      simp [unshiftZ4]
      ring
    simp [unshiftZ4,hk]
  unfold rho
  simp_rw [h₁,h₂,Finset.sum_add_distrib]
  simp [add_assoc,sub_eq_add_neg]

theorem lap_rho (x : Z) : lapZ4 rho x = 8 := by
  rw [lapZ4_eq_sum_secondDiff]
  calc
    _ = ∑ _i : Fin 4, (2 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
      rw [(rho_step x i).1,(rho_step x i).2]
      ring
    _ = _ := by simp; norm_num

def majorant (x : Z) := 1 / (2 + rho x)

theorem rational_step {t u : ℝ} (ht : 2 ≤ t) (hu : u ^ 2 ≤ t - 2) :
    1 / (t + 1 + 2 * u) + 1 / (t + 1 - 2 * u) - 2 * (1 / t) ≤
      2 / (t * (t + 1)) * (4 * t * u ^ 2 / (t - 1) ^ 2 - 1) := by
  have ht' : 0 < t := by linarith only [ht]
  have hs : 0 < (t - 1) ^ 2 := by exact pow_pos (by linarith) _
  have hd : (t - 1) ^ 2 ≤ (t + 1 + 2 * u) * (t + 1 - 2 * u) := by
    linarith only [hu]
  have hp := hs.trans_le hd
  have h₁ := left_ne_zero_of_mul hp.ne'
  have h₂ := right_ne_zero_of_mul hp.ne'
  calc
    _ = 2 / (t * (t + 1)) *
        (4 * t * u ^ 2 / ((t + 1 + 2 * u) * (t + 1 - 2 * u)) - 1) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub (div_le_div_of_nonneg_left (by positivity) hs hd) le_rfl)
      (by positivity)

theorem majorant_super (x : Z) :
    (if x = 0 then (1 : ℝ) else 0) ≤ -lapZ4 majorant x := by
  by_cases hx : x = 0
  · subst x
    have he (i : Fin 4) : majorant (shiftZ4 0 i) + majorant (unshiftZ4 0 i) -
        2 * majorant 0 = -(1 : ℝ) / 3 := by
      unfold majorant
      rw [(rho_step 0 i).1,(rho_step 0 i).2,rho_zero]
      norm_num
    rw [lapZ4_eq_sum_secondDiff]
    simp_rw [he]
    norm_num
  let t := 2 + rho x
  have ht : 2 ≤ t := le_add_of_nonneg_right (rho_nn x)
  have h' : 0 < t := by linarith
  have hs : 0 < t - 1 := by linarith
  have hv (i : Fin 4) :
      majorant (shiftZ4 x i) + majorant (unshiftZ4 x i) - 2 * majorant x ≤
        2 / (t * (t + 1)) * (4 * t * (x i : ℝ) ^ 2 / (t - 1) ^ 2 - 1) := by
    unfold majorant
    rw [(rho_step x i).1,(rho_step x i).2,← add_assoc,← add_assoc,← add_sub_assoc,← add_assoc]
    exact rational_step ht (by linarith only [coord_le x i])
  simp only [hx,↓reduceIte,neg_nonneg,lapZ4_eq_sum_secondDiff]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hv i)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ?_)
  change 4 * t * rho x / (t - 1) ^ 2 ≤ ((4 : ℕ) : ℝ) * 1
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have he : rho x = t - 2 := by unfold t; ring
  rw [he]
  linarith

/-! ## Dirichlet estimates on balls -/

variable {R : ℕ} {g : Z → ℝ}

def disc (R : ℕ) := (boxZ4 R).filter (fun x ↦ rho x < (R : ℝ) ^ 2)

theorem rho_sup_le (x : Z) {s : ℕ} (h : rho x ≤ (s : ℝ) ^ 2) :
    infNormZ4 x ≤ s := by
  refine Finset.sup_le fun i _ ↦ ?_
  have hu := (coord_le x i).trans h
  have he : (((x i).natAbs : ℕ) : ℝ) ^ 2 = (x i : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
  have ha := le_of_sq_le_sq (he.le.trans hu) (by positivity)
  exact_mod_cast ha

theorem mem_disc (x : Z) (R : ℕ) : x ∈ disc R ↔ rho x < (R : ℝ) ^ 2 :=
  ⟨fun h ↦ (Finset.mem_filter.mp h).2,fun h ↦ Finset.mem_filter.mpr
    ⟨(mem_boxZ4_iff R x).mpr (rho_sup_le x h.le),h⟩⟩

theorem step_on_disc {x : Z} (hx : x ∈ disc R) (i : Fin 4) :
    rho (shiftZ4 x i) < ((R : ℝ) + 1) ^ 2 ∧
    rho (unshiftZ4 x i) < ((R : ℝ) + 1) ^ 2 := by
  have hr := (mem_disc x R).mp hx
  have hi := (coord_le x i).trans hr.le
  have hu := le_of_sq_le_sq hi (by positivity : (0 : ℝ) ≤ R)
  have hl := le_of_sq_le_sq ((neg_sq _).le.trans hi) (by positivity : (0 : ℝ) ≤ R)
  rw [(rho_step x i).1,(rho_step x i).2]
  constructor <;> linarith only [hr,hu,hl]

def cap (R : ℕ) (x : Z) := majorant x - 1 / (2 + ((R : ℝ) + 1) ^ 2)

theorem cap_nonneg {x : Z} (hx : rho x < ((R : ℝ) + 1) ^ 2) :
    0 ≤ cap R x := by
  rw [cap,majorant,sub_nonneg]
  exact one_div_le_one_div_of_le (by have := rho_nn x; positivity)
    (add_le_add le_rfl hx.le)

theorem IsGreen.bound (h : IsGreen (disc R) g) (x : Z) (hx : x ∈ disc R) :
    g x ≤ cap R x := by
  have hb : boundary (disc R) (fun y ↦ g y - cap R y) := by
    intro y hy i
    obtain ⟨h₁,h₂⟩ := step_on_disc hy i
    constructor
    · intro hn
      simp only [h.1 _ hn,sub_nonpos]
      exact cap_nonneg h₁
    intro hn
    simp only [h.1 _ hn,sub_nonpos]
    exact cap_nonneg h₂
  have hl (y) (hy : y ∈ disc R) : 0 ≤ lapZ4 (fun z ↦ g z - cap R z) y := by
    have he : lapZ4 (cap R) y = lapZ4 majorant y := by
      simp only [lapZ4_eq_sum_secondDiff,cap]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [lap_sub,he]
    linarith only [h.2 y hy,majorant_super y]
  exact sub_nonpos.mp (maximum_principle _ _ hb hl x hx)

/-- An interior neighbor of an exterior point lies in the last unit layer. -/
theorem last_layer (hR : 1 ≤ R) {x : Z} (i : Fin 4)
    (ho : shiftZ4 x i ∉ disc R ∨ unshiftZ4 x i ∉ disc R) :
    ((R : ℝ) - 1) ^ 2 ≤ rho x := by
  by_contra! ht
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : 0 ≤ (R : ℝ) - 1 := sub_nonneg.mpr hr
  have hh := (coord_le x i).trans ht.le
  have hu := le_of_sq_le_sq hh hs
  have hl := le_of_sq_le_sq ((neg_sq _).le.trans hh) hs
  rcases ho with h|h
  · apply h
    rw [mem_disc,(rho_step x i).1]
    linarith only [ht,hu]
  apply h
  rw [mem_disc,(rho_step x i).2]
  linarith only [ht,hl]

theorem cap_layer (hR : 1 ≤ R) {x : Z} (hx : ((R : ℝ) - 1) ^ 2 ≤ rho x) :
    cap R x ≤ 8 / (R : ℝ) ^ 3 := by
  let t := 2 + rho x
  let u := 2 + ((R : ℝ) + 1) ^ 2
  have hr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R from hR)
  have ht : (R : ℝ) ^ 2 / 2 ≤ t := by
    unfold t
    linarith only [hx,sq_nonneg ((R : ℝ) - 2)]
  have hu : (R : ℝ) ^ 2 ≤ u := by unfold u; linarith only [hr]
  have hp : 0 < t := (by positivity : 0 < (R : ℝ) ^ 2 / 2).trans_le ht
  have hq : 0 < u := (by positivity : 0 < (R : ℝ) ^ 2).trans_le hu
  have hdiff : u - t ≤ 4 * R := by unfold t u; linarith only [hx]
  change 1 / t - 1 / u ≤ _
  calc
    _ = (u - t) / (t * u) := by field_simp
    _ ≤ (4 * R) / ((R : ℝ) ^ 2 / 2 * (R : ℝ) ^ 2) :=
      (div_le_div_of_nonneg_right hdiff (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul ht hu (sq_nonneg _) hp.le))
    _ = _ := by field_simp; ring

theorem IsGreen.edge (h : IsGreen (disc R) g) (hR : 1 ≤ R) (x : Z) (hx : x ∉ disc R)
    (i : Fin 4) :
    g (shiftZ4 x i) ≤ 8 / (R : ℝ) ^ 3 ∧ g (unshiftZ4 x i) ≤ 8 / (R : ℝ) ^ 3 := by
  have h₁ : unshiftZ4 (shiftZ4 x i) i ∉ disc R := by rwa [unshiftZ4_shiftZ4]
  have h₂ : shiftZ4 (unshiftZ4 x i) i ∉ disc R := by rwa [shiftZ4_unshiftZ4]
  constructor
  · by_cases ha : shiftZ4 x i ∈ disc R
    · exact (h.bound _ ha).trans (cap_layer hR (last_layer hR i (Or.inr h₁)))
    rw [h.1 _ ha]
    positivity
  by_cases ha : unshiftZ4 x i ∈ disc R
  · exact (h.bound _ ha).trans (cap_layer hR (last_layer hR i (Or.inl h₂)))
  rw [h.1 _ ha]
  positivity

/-! ## Exit distribution and Green representation -/

def exitMass (g : Z → ℝ) (x : Z) := (if x = 0 then (1 : ℝ) else 0) + lapZ4 g x

theorem IsGreen.interior (h : IsGreen (disc R) g) {x : Z} (hx : x ∈ disc R) :
    exitMass g x = 0 := by
  rw [exitMass,← h.2 x hx,neg_add_cancel]

theorem IsGreen.outside (h : IsGreen (disc R) g) (hR : 1 ≤ R) {x : Z}
    (hx : x ∉ disc R) :
    exitMass g x = ∑ i, (g (shiftZ4 x i) + g (unshiftZ4 x i)) := by
  have hn : x ≠ 0 := by
    intro he
    apply hx
    rw [he,mem_disc,rho_zero]
    positivity
  simp only [exitMass,hn,↓reduceIte,zero_add,lapZ4_eq_sum_secondDiff,h.1 x hx,mul_zero,sub_zero]

theorem IsGreen.exit_bounds (h : IsGreen (disc R) g) (hR : 1 ≤ R) (x : Z) :
    0 ≤ exitMass g x ∧ exitMass g x ≤ 64 / (R : ℝ) ^ 3 := by
  by_cases hx : x ∈ disc R
  · rw [h.interior hx]
    exact ⟨le_rfl,by positivity⟩
  rw [h.outside hR hx]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ add_nonneg (h.nonneg _) (h.nonneg _),?_⟩
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ add_le_add (h.edge hR x hx i).1 (h.edge hR x hx i).2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem IsGreen.layer (h : IsGreen (disc R) g) (hR : 1 ≤ R) {x : Z}
    (hx : exitMass g x ≠ 0) : (R : ℝ) ^ 2 ≤ rho x ∧ rho x < ((R : ℝ) + 1) ^ 2 := by
  have hn : x ∉ disc R := fun hi ↦ hx (h.interior hi)
  refine ⟨not_lt.mp (fun hs ↦ hn ((mem_disc _ _).mpr hs)),?_⟩
  by_contra ht
  apply hx
  rw [h.outside hR hn]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h₁ : shiftZ4 x i ∉ disc R := fun hu ↦
    ht (by simpa only [unshiftZ4_shiftZ4] using (step_on_disc hu i).2)
  have h₂ : unshiftZ4 x i ∉ disc R := fun hu ↦
    ht (by simpa only [shiftZ4_unshiftZ4] using (step_on_disc hu i).1)
  rw [h.1 _ h₁,h.1 _ h₂,add_zero]

theorem IsGreen.represent (h : IsGreen (disc R) g) {K : ℕ} (hk : R ≤ K) (f : Z → ℝ) :
    f 0 = (∑ x ∈ boxZ4 (K+1), exitMass g x * f x) -
      ∑ x ∈ boxZ4 (K+1), g x * lapZ4 f x := by
  have hs (x) (hx : x ∉ boxZ4 K) : g x = 0 := h.1 x fun hi ↦
    hx (boxZ4_mono hk (Finset.mem_filter.mp hi).1)
  have hz : (0 : Z) ∈ boxZ4 (K+1) := by
    rw [mem_boxZ4_iff]
    simp [infNormZ4]
  simp only [exitMass,add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',hz,↓reduceIte]
  rw [add_sub_assoc,eq_comm,add_eq_left,sub_eq_zero]
  simpa only [mul_comm] using sum_mul_lapZ4_eq_sum_lapZ4_mul f g hs

/-- Uniform averages over the integer radii R through 2R-1. -/
def layers (R : ℕ) := Finset.Ico R (2 * R)

theorem layers_card (R : ℕ) : (layers R).card = R := by
  rw [layers,Nat.card_Ico]
  omega

def blend (R : ℕ) (v : ℕ → Z → ℝ) (x : Z) :=
  (∑ i ∈ layers R, v i x) / (R : ℝ)

def green (R : ℕ) : Z → ℝ := Classical.choose (green_exists (disc R))

theorem green_spec (R : ℕ) : IsGreen (disc R) (green R) :=
  Classical.choose_spec (green_exists (disc R))

def kernel (R : ℕ) := blend R green

def weights (R : ℕ) := blend R (fun i ↦ exitMass (green i))

theorem layer_mem {i : ℕ} (hi : i ∈ layers R) : R ≤ i ∧ i < 2 * R :=
  Finset.mem_Ico.mp hi

theorem weights_nonneg (hR : 1 ≤ R) (x : Z) : 0 ≤ weights R x :=
  div_nonneg (Finset.sum_nonneg fun i hi ↦
    ((green_spec i).exit_bounds (hR.trans (layer_mem hi).1) x).1) (Nat.cast_nonneg R)

theorem kernel_nonneg (R : ℕ) (x : Z) : 0 ≤ kernel R x :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ (green_spec i).nonneg x) (Nat.cast_nonneg R)

theorem layer_unique {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) {x : Z}
    (ha : exitMass (green i) x ≠ 0) (hb : exitMass (green k) x ≠ 0) : i = k := by
  obtain ⟨h₁,h₂⟩ := (green_spec i).layer hi ha
  obtain ⟨h₃,h₄⟩ := (green_spec k).layer hk hb
  have he : (i : ℝ) < k + 1 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (h₁.trans_lt h₄)
  have hf : (k : ℝ) < i + 1 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (h₃.trans_lt h₂)
  have ha' : i < k + 1 := by exact_mod_cast he
  have hb' : k < i + 1 := by exact_mod_cast hf
  omega

theorem weights_bound (hR : 1 ≤ R) (x : Z) : weights R x ≤ 64 / (R : ℝ) ^ 4 := by
  have hr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R from hR)
  have hs : (∑ i ∈ layers R, exitMass (green i) x) ≤ 64 / (R : ℝ) ^ 3 := by
    by_cases h : ∀ i ∈ layers R, exitMass (green i) x = 0
    · rw [Finset.sum_eq_zero h]
      positivity
    push Not at h
    obtain ⟨i,hi,ha⟩ := h
    have hu := (layer_mem hi).1
    have ht := hR.trans hu
    rw [Finset.sum_eq_single_of_mem i hi (fun k hk hn ↦ by
      by_contra hc
      exact hn (layer_unique (hR.trans (layer_mem hk).1) ht hc ha))]
    exact ((green_spec i).exit_bounds ht x).2.trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hr.le (by exact_mod_cast hu) _))
  refine (div_le_div_of_nonneg_right hs hr.le).trans_eq ?_
  field_simp

theorem weights_layer (hR : 1 ≤ R) {x : Z} (hw : weights R x ≠ 0) :
    (R : ℝ) ^ 2 ≤ rho x ∧ rho x < (2 * (R : ℝ)) ^ 2 := by
  have hs : ¬ ∀ i ∈ layers R, exitMass (green i) x = 0 := by
    intro h
    exact hw (by unfold weights blend; rw [Finset.sum_eq_zero h,zero_div])
  push Not at hs
  obtain ⟨i,hi,ha⟩ := hs
  obtain ⟨hl,hu⟩ := layer_mem hi
  obtain ⟨hh,ht⟩ := (green_spec i).layer (hR.trans hl) ha
  exact ⟨(pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl) _).trans hh,
    ht.trans_le (pow_le_pow_left₀ (by positivity) (by
      exact_mod_cast (show i + 1 ≤ 2 * R from hu)) _)⟩

theorem kernel_mem {x : Z} (hw : kernel R x ≠ 0) : infNormZ4 x < 2 * R := by
  have hs : ¬ ∀ i ∈ layers R, green i x = 0 := by
    intro h
    exact hw (by unfold kernel blend; rw [Finset.sum_eq_zero h,zero_div])
  push Not at hs
  obtain ⟨i,hi,ha⟩ := hs
  have hx : x ∈ disc i := Classical.byContradiction fun hn ↦ ha ((green_spec i).1 x hn)
  exact (rho_sup_le x ((mem_disc x i).mp hx).le).trans_lt (layer_mem hi).2

theorem sum_blend (R : ℕ) (s : Finset Z) (v : ℕ → Z → ℝ) (f : Z → ℝ) :
    (∑ x ∈ s, blend R v x * f x) =
      (∑ i ∈ layers R, ∑ x ∈ s, v i x * f x) / (R : ℝ) := by
  simp only [blend,div_mul_eq_mul_div,Finset.sum_mul,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem representation (hR : 1 ≤ R) (f : Z → ℝ) :
    f 0 = (∑ x ∈ boxZ4 (2 * R), weights R x * f x) -
      ∑ x ∈ boxZ4 (2 * R), kernel R x * lapZ4 f x := by
  have hr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R from hR)
  rw [weights,kernel,sum_blend,sum_blend,← sub_div,← Finset.sum_sub_distrib]
  have he (i) (hi : i ∈ layers R) :
      (∑ x ∈ boxZ4 (2 * R), exitMass (green i) x * f x) -
        (∑ x ∈ boxZ4 (2 * R), green i x * lapZ4 f x) = f 0 := by
    have hu := (layer_mem hi).2
    have hh := (green_spec i).represent (K := 2 * R - 1) (by omega) f
    rwa [show 2 * R - 1 + 1 = 2 * R by omega,eq_comm] at hh
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,layers_card]
  field_simp

theorem weights_sum (hR : 1 ≤ R) : ∑ x ∈ boxZ4 (2 * R), weights R x = 1 := by
  have h : ∀ x, lapZ4 (fun _ ↦ 1) x = 0 := by
    intro x
    rw [lapZ4_eq_sum_secondDiff]
    exact Finset.sum_eq_zero fun _ _ ↦ by norm_num
  simpa only [h,mul_one,mul_zero,Finset.sum_const_zero,sub_zero] using
    (representation hR (fun _ ↦ 1)).symm

theorem kernel_sum (hR : 1 ≤ R) :
    ∑ x ∈ boxZ4 (2 * R), kernel R x ≤ (R : ℝ) ^ 2 / 2 := by
  have h := representation hR rho
  simp only [rho_zero,lap_rho,← Finset.sum_mul] at h
  have hu (x : Z) : weights R x * rho x ≤ weights R x * (2 * (R : ℝ)) ^ 2 := by
    by_cases hw : weights R x = 0
    · rw [hw,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (weights_layer hR hw).2.le (weights_nonneg hR _)
  have ht := Finset.sum_le_sum (s := boxZ4 (2 * R)) fun x _ ↦ hu x
  rw [← Finset.sum_mul,weights_sum hR] at ht
  linarith only [ht,h]

theorem weights_square (hR : 1 ≤ R) :
    ∑ x ∈ boxZ4 (2 * R), weights R x ^ 2 ≤ 64 / (R : ℝ) ^ 4 := by
  have hu (x : Z) : weights R x ^ 2 ≤ weights R x * (64 / (R : ℝ) ^ 4) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (weights_bound hR x) (weights_nonneg hR x)
  refine (Finset.sum_le_sum fun x _ ↦ hu x).trans_eq ?_
  rw [← Finset.sum_mul,weights_sum hR,one_mul]

end
end Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells
