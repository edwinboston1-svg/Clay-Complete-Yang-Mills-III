/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D

/-!
# The energy lost between two radii in terms of alternating Wilson shells

Let X(s) be the conditional mean of the centred Wilson cube given
the exterior at radius s. On each group of four layers form the
two differences

  X(s) - X(s+4),       X(s) - 2 X(s+2) + X(s+4).

They have equal second moments. Differences in distinct groups
are orthogonal even if the two groups touch. Multiply the first
difference by cos(2(i+1)θ) and the second by sin(2(i+1)θ). The sum
of the two resulting squared norms is precisely the energy lost.

Choose (2m+1)θ = π/2 for m groups. A trigonometric telescoping
identity now expresses the second sum as cot θ times the difference
of two observables on disjoint sets of links. This gives an exact
penalty for disagreement on alternating layers.
-/

namespace Aperanton.AlternatingWilsonShellsAndTheEnergyLostInOneDoubling4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumO4Restoration4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (shell shell_continuous shell_gauge shell_collar raw raw_full successive)
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D
  (law full integrable)
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
variable {M : ℕ} [NeZero M] {r s m n : ℕ} {β θ : ℝ}
local notation "Ω" => (Link4D (cube4 M) → G₂)

abbrev mass (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) :=
  raw β (Set.univ : Set (Link4D (cube4 M) → SU2Group)) r

def pair (β : ℝ) (F H : Ω → ℝ) := ∫ U, F U * H U ∂law M β

def normSq (β : ℝ) (F : Ω → ℝ) := pair β F F

variable {F H K : (Link4D (cube4 M) → SU2Group) → ℝ}

theorem pair_comm (β : ℝ) (F H : Ω → ℝ) : pair β F H = pair β H F := by
  unfold pair
  simp only [mul_comm]

theorem pair_add (β : ℝ) (hf : Continuous F) (hh : Continuous H) (hk : Continuous K) :
    pair β (fun U ↦ F U + H U) K = pair β F K + pair β H K := by
  unfold pair
  simp only [add_mul]
  exact integral_add (integrable β (hf.mul hk)) (integrable β (hh.mul hk))

theorem pair_sub (β : ℝ) (hf : Continuous F) (hh : Continuous H) (hk : Continuous K) :
    pair β (fun U ↦ F U - H U) K = pair β F K - pair β H K := by
  unfold pair
  simp only [sub_mul]
  exact integral_sub (integrable β (hf.mul hk)) (integrable β (hh.mul hk))

theorem pair_scale (β c : ℝ) (F H : Ω → ℝ) :
    pair β (fun U ↦ c * F U) H = c * pair β F H := by
  unfold pair
  simp only [mul_assoc,integral_const_mul]

theorem norm_sq (β : ℝ) (F : Ω → ℝ) : normSq β F = ∫ U, F U ^ 2 ∂law M β := by
  simp only [normSq,pair,sq]

theorem norm_nn (β : ℝ) (F : Ω → ℝ) : 0 ≤ normSq β F := by
  rw [norm_sq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

theorem norm_scale (β c : ℝ) (F : Ω → ℝ) :
    normSq β (fun U ↦ c * F U) = c ^ 2 * normSq β F := by
  simp only [norm_sq,mul_pow,integral_const_mul]

theorem norm_sub (β : ℝ) (hf : Continuous F) (hh : Continuous H) :
    normSq β (fun U ↦ F U - H U) = normSq β F + normSq β H - 2 * pair β F H := by
  have hc : Continuous (fun U ↦ F U - H U) := hf.sub hh
  rw [normSq,pair_sub β hf hh hc,pair_comm β F,pair_comm β H,
    pair_sub β hf hh hf,pair_sub β hf hh hh,pair_comm β H F]
  unfold normSq
  ring

theorem norm_add (β : ℝ) (hf : Continuous F) (hh : Continuous H) :
    normSq β (fun U ↦ F U + H U) = normSq β F + normSq β H + 2 * pair β F H := by
  have hc : Continuous (fun U ↦ F U + H U) := hf.add hh
  rw [normSq,pair_add β hf hh hc,pair_comm β F,pair_comm β H,
    pair_add β hf hh hf,pair_add β hf hh hh,pair_comm β H F]
  unfold normSq
  ring

omit [NeZero M] in
theorem scale_cts (c : ℝ) (hf : Continuous F) :
    Continuous (fun U ↦ c * F U) := continuous_const.mul hf

theorem shell_pair (M : ℕ) [NeZero M] (β : ℝ) (h : r ≤ s) :
    pair β (shell M β r) (shell M β s) = mass M β s := by
  have hc : Continuous (fun U ↦ shell M β r U * shell M β s U) :=
    (shell_continuous ..).mul (shell_continuous ..)
  exact (full β hc).trans (successive M β h)

theorem shell_norm (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) :
    normSq β (shell M β r) = mass M β r :=
  shell_pair M β le_rfl

def diff (M : ℕ) [NeZero M] (β : ℝ) (s : ℕ) (U : Link4D (cube4 M) → G₂) :=
  shell M β s U - shell M β (s+2) U

theorem diff_cts (M : ℕ) [NeZero M] (β : ℝ) (s : ℕ) : Continuous (diff M β s) :=
  (shell_continuous M β _).sub (shell_continuous M β _)

theorem diff_norm (M : ℕ) [NeZero M] (β : ℝ) (s : ℕ) :
    normSq β (diff M β s) = mass M β s - mass M β (s+2) := by
  unfold diff
  rw [norm_sub β (shell_continuous ..) (shell_continuous ..),shell_norm,shell_norm,
    shell_pair M β (Nat.le_add_right s 2)]
  ring

theorem diff_pair (M : ℕ) [NeZero M] (β : ℝ) (h : r + 2 ≤ s) :
    pair β (diff M β r) (shell M β s) = 0 := by
  unfold diff
  rw [pair_sub β (shell_continuous ..) (shell_continuous ..) (shell_continuous ..),
    shell_pair M β h,shell_pair M β (show r ≤ s by omega),sub_self]

def block (M : ℕ) [NeZero M] (β z : ℝ) (s : ℕ) (U : Link4D (cube4 M) → G₂) :=
  diff M β s U + z * diff M β (s+2) U

theorem block_cts (M : ℕ) [NeZero M] (β z : ℝ) (s : ℕ) : Continuous (block M β z s) :=
  (diff_cts M β _).add (continuous_const.mul (diff_cts M β _))

theorem block_pair (M : ℕ) [NeZero M] (β z : ℝ) (h : r + 4 ≤ s) :
    pair β (block M β z r) (shell M β s) = 0 := by
  unfold block
  rw [pair_add β (diff_cts ..) (scale_cts _ (diff_cts ..)) (shell_continuous ..),
    pair_scale,diff_pair M β (show r + 2 ≤ s by omega),
    diff_pair M β (show r + 2 + 2 ≤ s by omega),mul_zero,add_zero]

theorem block_norm (M : ℕ) [NeZero M] (β : ℝ) {z : ℝ} (hz : z ^ 2 = 1) (r : ℕ) :
    normSq β (block M β z r) = mass M β r - mass M β (r+4) := by
  have ho : pair β (diff M β r) (diff M β (r+2)) = 0 := by
    rw [pair_comm]
    change pair β (fun U ↦ shell M β (r+2) U - shell M β (r+4) U) (diff M β r) = 0
    rw [pair_sub β (shell_continuous ..) (shell_continuous ..) (diff_cts ..),
      pair_comm β (shell M β _),diff_pair M β le_rfl,
      pair_comm β (shell M β _),diff_pair M β (show r + 2 ≤ r + 4 by omega),sub_self]
  unfold block
  rw [norm_add β (diff_cts ..) (scale_cts _ (diff_cts ..)),norm_scale,hz,
    diff_norm,diff_norm,pair_comm,pair_scale,pair_comm,ho]
  change mass M β r - mass M β (r+2) +
    1 * (mass M β (r+2) - mass M β (r+4)) + 2 * (z * 0) = _
  ring

def blend (M : ℕ) [NeZero M] (β z : ℝ) (w : ℕ → ℝ) (r m : ℕ)
    (U : Link4D (cube4 M) → G₂) :=
  ∑ i ∈ Finset.range m, w i * block M β z (r + 4*i) U

theorem blend_cts (M : ℕ) [NeZero M] (β z : ℝ) (w : ℕ → ℝ) (r m : ℕ) :
    Continuous (blend M β z w r m) :=
  continuous_finsetSum _ fun _ _ ↦ scale_cts _ (block_cts ..)

theorem blend_step (M : ℕ) [NeZero M] (β z : ℝ) (w : ℕ → ℝ) (r m : ℕ) :
    blend M β z w r (m+1) =
      fun U ↦ blend M β z w r m U + w m * block M β z (r+4*m) U := by
  funext U
  exact Finset.sum_range_succ _ _

theorem blend_pair (M : ℕ) [NeZero M] (β z : ℝ) (w : ℕ → ℝ) (h : r + 4 * m ≤ s) :
    pair β (blend M β z w r m) (shell M β s) = 0 := by
  induction m with
  | zero => simp [pair,blend]
  | succ m ih =>
    rw [blend_step,pair_add β (blend_cts ..) (scale_cts _ (block_cts ..))
      (shell_continuous ..),pair_scale,ih (by omega),
      block_pair M β z (show r + 4*m + 4 ≤ s by omega),mul_zero,add_zero]

theorem blend_diff (M : ℕ) [NeZero M] (β z : ℝ) (w : ℕ → ℝ) (h : r + 4 * m ≤ s) :
    pair β (diff M β s) (blend M β z w r m) = 0 := by
  unfold diff
  rw [pair_sub β (shell_continuous ..) (shell_continuous ..) (blend_cts ..),
    pair_comm β (shell M β _),blend_pair M β z w h,pair_comm β (shell M β _),
    blend_pair M β z w (show r + 4*m ≤ s+2 by omega),sub_self]

theorem blend_norm_step (M : ℕ) [NeZero M] (β : ℝ) {z : ℝ} (hz : z ^ 2 = 1)
    (w : ℕ → ℝ) (r m : ℕ) :
    normSq β (blend M β z w r (m+1)) =
      normSq β (blend M β z w r m) +
        (w m) ^ 2 * (mass M β (r+4*m) - mass M β (r+4*(m+1))) := by
  have hc : pair β (block M β z (r+4*m)) (blend M β z w r m) = 0 := by
    unfold block
    rw [pair_add β (diff_cts ..) (scale_cts _ (diff_cts ..)) (blend_cts ..),
      pair_scale,blend_diff M β z w le_rfl,
      blend_diff M β z w (show r + 4*m ≤ r + 4*m + 2 by omega),mul_zero,add_zero]
  rw [blend_step,norm_add β (blend_cts ..) (scale_cts _ (block_cts ..)),
    norm_scale,block_norm M β hz,pair_comm,pair_scale,hc,mul_zero,mul_zero,add_zero,
    show r + 4*m + 4 = r + 4*(m+1) by omega]

theorem dissipation (M : ℕ) [NeZero M] (β : ℝ) (φ : ℕ → ℝ) (r m : ℕ) :
    normSq β (blend M β 1 (fun i ↦ Real.cos (φ i)) r m) +
      normSq β (blend M β (-1) (fun i ↦ Real.sin (φ i)) r m) =
        mass M β r - mass M β (r + 4*m) := by
  induction m with
  | zero => simp [normSq,pair,blend]
  | succ m ih =>
    rw [blend_norm_step M β (show (1:ℝ)^2 = 1 by norm_num),
      blend_norm_step M β (show (-1:ℝ)^2 = 1 by norm_num)]
    linear_combination ih + (mass M β (r+4*m) - mass M β (r+4*(m+1))) *
      Real.cos_sq_add_sin_sq (φ m)

def phase (θ : ℝ) (i : ℕ) := 2 * (i + (1:ℝ)) * θ

def evenSide (M : ℕ) [NeZero M] (β θ : ℝ) (r m : ℕ) (U : Link4D (cube4 M) → G₂) :=
  shell M β r U - blend M β 1 (fun i ↦ Real.cos (phase θ i)) r m U

def oddSide (M : ℕ) [NeZero M] (β θ : ℝ) (r m : ℕ) (U : Link4D (cube4 M) → G₂) :=
  ∑ i ∈ Finset.range m,
    (2 * (Real.sin θ / Real.cos θ) * Real.sin (phase θ i)) * shell M β (r+4*i+2) U

theorem even_cts (M : ℕ) [NeZero M] (β θ : ℝ) (r m : ℕ) :
    Continuous (evenSide M β θ r m) :=
  (shell_continuous ..).sub (blend_cts ..)

theorem odd_cts (M : ℕ) [NeZero M] (β θ : ℝ) (r m : ℕ) :
    Continuous (oddSide M β θ r m) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (shell_continuous ..)

theorem telescope (β θ : ℝ) (hc : Real.cos θ ≠ 0) (r m : ℕ) (U : Ω) :
    Real.cos θ * (evenSide M β θ r m U - oddSide M β θ r m U) -
      Real.sin θ * blend M β (-1) (fun i ↦ Real.sin (phase θ i)) r m U =
        Real.cos ((2*(m:ℝ)+1)*θ) * shell M β (r+4*m) U := by
  induction m with
  | zero => simp [evenSide,oddSide,blend]
  | succ m ih =>
    have hp : Real.cos ((2*(m:ℝ)+1)*θ) =
        Real.cos (phase θ m) * Real.cos θ + Real.sin (phase θ m) * Real.sin θ := by
      rw [show (2*(m:ℝ)+1)*θ = phase θ m - θ by unfold phase; ring,Real.cos_sub]
    have hn : Real.cos ((2*((m+1:ℕ):ℝ)+1)*θ) =
        Real.cos (phase θ m) * Real.cos θ - Real.sin (phase θ m) * Real.sin θ := by
      rw [show (2*((m+1:ℕ):ℝ)+1)*θ = phase θ m + θ by unfold phase; push_cast; ring,
        Real.cos_add]
    rw [hp] at ih
    unfold evenSide oddSide at ih ⊢
    rw [hn,blend_step,blend_step,Finset.sum_range_succ,
      show r+4*(m+1) = r+4*m+4 by omega]
    simp only [block,diff]
    have hsc : Real.cos θ * (Real.sin θ / Real.cos θ) = Real.sin θ := by
      field_simp
    linear_combination ih - 2 * Real.sin (phase θ m) * shell M β (r+4*m+2) U * hsc

def angle (m : ℕ) := Real.pi / (4*m+2:ℝ)
def price (m : ℕ) := (Real.cos (angle m) / Real.sin (angle m)) ^ 2

theorem angle_bounds (hm : 1 ≤ m) :
    0 < Real.sin (angle m) ∧ 1/2 ≤ Real.cos (angle m) ∧ (m:ℝ)*Real.sin (angle m) ≤ 1 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h : 0 < angle m := by unfold angle; positivity
  have h₁ : angle m ≤ Real.pi / 3 := by
    unfold angle
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  refine ⟨Real.sin_pos_of_pos_of_lt_pi h (by linarith [Real.pi_pos]),?_,?_⟩
  · rw [←Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h.le (by linarith [Real.pi_pos]) h₁
  · apply le_trans (mul_le_mul_of_nonneg_left (Real.sin_le h.le) (by positivity))
    unfold angle
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four]

theorem price_lb (hm : 1 ≤ m) : (m:ℝ)^2 / 4 ≤ price m := by
  obtain ⟨hs,hc,hb⟩ := angle_bounds hm
  have hu : (m:ℝ)/2 ≤ Real.cos (angle m) / Real.sin (angle m) :=
    (le_div_iff₀ hs).2 (by nlinarith)
  rw [show (m:ℝ)^2 / 4 = ((m:ℝ)/2)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) hu 2

theorem balance (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (hm : 1 ≤ m) :
    mass M β r - mass M β (r+4*m) =
      normSq β (fun U ↦ shell M β r U - evenSide M β (angle m) r m U) +
        price m * normSq β (fun U ↦ evenSide M β (angle m) r m U -
          oddSide M β (angle m) r m U) := by
  obtain ⟨hs,hc,_⟩ := angle_bounds hm
  have he : (2*(m:ℝ)+1)*angle m = Real.pi / 2 := by
    unfold angle
    field_simp
    ring
  have h₁ : (fun U ↦ shell M β r U - evenSide M β (angle m) r m U) =
      blend M β 1 (fun i ↦ Real.cos (phase (angle m) i)) r m := by
    funext U
    simp only [evenSide,sub_sub_cancel]
  have h₂ : blend M β (-1) (fun i ↦ Real.sin (phase (angle m) i)) r m =
      fun U ↦ (Real.cos (angle m) / Real.sin (angle m)) *
        (evenSide M β (angle m) r m U - oddSide M β (angle m) r m U) := by
    funext U
    have ht := telescope β (angle m) (by linarith) r m U
    rw [he,Real.cos_pi_div_two,zero_mul] at ht
    rw [div_mul_eq_mul_div,eq_div_iff hs.ne']
    linarith
  have hd := dissipation M β (phase (angle m)) r m
  rw [h₂,norm_scale] at hd
  rw [h₁]
  exact hd.symm

/-- Offset zero gives the even bands, offset two the odd bands. -/
def band (M : ℕ) [NeZero M] (r m j : ℕ) (e : Link4D (cube4 M)) :=
  ∃ i < m, r + 4*i + j < torusInfDist M 0 e.1 ∧ torusInfDist M 0 e.1 ≤ r + 4*i + j + 2

theorem disjoint {e : Link4D (cube4 M)} (h : band M r (m + 1) 0 e) : ¬band M r m 2 e := by
  obtain ⟨i,_,hi,hi'⟩ := h
  rintro ⟨j,_,hj,hj'⟩
  omega

theorem even_local (β θ : ℝ) (hr : 1 ≤ r) {U V : Ω}
    (h : ∀ e, band M r (m + 1) 0 e → U e = V e) :
    evenSide M β θ r m U = evenSide M β θ r m V := by
  have hs (i : ℕ) (hi : i ≤ m) : shell M β (r+4*i) U = shell M β (r+4*i) V := by
    refine shell_collar β (show 1 ≤ r+4*i by omega) ?_
    intro e he he'
    unfold ballLinkPred at he
    exact h e ⟨i,by omega,Nat.lt_of_not_ge he,he'⟩
  have h₀ := hs 0 (by omega)
  simp only [mul_zero,add_zero] at h₀
  unfold evenSide blend
  rw [h₀]
  refine congrArg (fun x : ℝ ↦ shell M β r V - x) ?_
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hb (W : Ω) : block M β 1 (r+4*i) W =
      shell M β (r+4*i) W - shell M β (r+4*(i+1)) W := by
    rw [show r+4*(i+1) = r+4*i+2+2 by omega]
    unfold block diff
    ring
  rw [hb,hb,hs i (by omega),hs (i+1) (by omega)]

theorem odd_local (β θ : ℝ) (hr : 1 ≤ r) {U V : Ω}
    (h : ∀ e, band M r m 2 e → U e = V e) :
    oddSide M β θ r m U = oddSide M β θ r m V := by
  unfold oddSide
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hs : shell M β (r+4*i+2) U = shell M β (r+4*i+2) V := by
    refine shell_collar β (show 1 ≤ r+4*i+2 by omega) ?_
    intro e he he'
    unfold ballLinkPred at he
    exact h e ⟨i,Finset.mem_range.mp hi,Nat.lt_of_not_ge he,he'⟩
  rw [hs]

theorem even_gauge (β θ : ℝ) (r m : ℕ) (γ : Site4D (cube4 M) → G₂) (U : Ω) :
    evenSide M β θ r m (gaugeTransform4D γ U) = evenSide M β θ r m U := by
  simp only [evenSide,blend,block,diff,shell_gauge]

theorem odd_gauge (β θ : ℝ) (r m : ℕ) (γ : Site4D (cube4 M) → G₂) (U : Ω) :
    oddSide M β θ r m (gaugeTransform4D γ U) = oddSide M β θ r m U := by
  simp only [oddSide,shell_gauge]

/-- The exact surplus above a proposed decay factor. -/
theorem surplus (M : ℕ) [NeZero M] (β c : ℝ) (r : ℕ) (hm : 1 ≤ m) :
    let A := evenSide M β (angle m) r m
    let B := oddSide M β (angle m) r m
    c * mass M β (r+4*m) - mass M β r =
      c * (c - 1) * normSq β A - c * price m * normSq β (fun U ↦ A U - B U) -
      normSq β (fun U ↦ shell M β r U - c * A U) := by
  dsimp only
  have h := balance M β r hm
  rw [norm_sub β (shell_continuous ..) (even_cts ..),shell_norm] at h
  rw [norm_sub β (shell_continuous ..) (scale_cts _ (even_cts ..)),
    norm_scale,shell_norm,pair_comm β (shell M β _),pair_scale,pair_comm β (evenSide M β _ _ _)]
  linear_combination -c * h

end
end Aperanton.AlternatingWilsonShellsAndTheEnergyLostInOneDoubling4D
