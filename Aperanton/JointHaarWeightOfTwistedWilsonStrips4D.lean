import Aperanton.TwistedWilsonSlice4D

/-!
# The weight under a joint probability on whole configurations

We average the integrand itself under changes of one link. This avoids a
choice of product coordinates for the lattice or an exchange of integrals.
The geometric hypotheses in `JointFilling` specify an ordered peeling of the
strip and the remaining projected words. None specifies a moment.
-/

set_option autoImplicit false

namespace WilsonStrip
open MeasureTheory Link

variable {Ω : Type*} [MeasurableSpace Ω] {law : Measure Ω} {weight : Ω → ℝ} {n : ℕ}

/-- A left translation of x can be implemented without changing the listed
other quantities c, by a transformation of the given joint law. -/
def Fresh {Y : Type*} (law : Measure Ω) (x : Ω → Link) (c : Ω → Y) : Prop :=
  ∀ z : Link, ∃ T : Ω → Ω, MeasurePreserving T law law ∧
    ∀ u, x (T u) = z * x u ∧ c (T u) = c u

/-- Each step exhibits the loop as x followed by a remaining word r. The
square consists of x followed by the inverse of w. The next integrand uses
w in place of x. The unchanged factor t includes all the remaining faces. -/
inductive Joins (law : Measure Ω) : ℕ → (Ω → ℝ) → (Ω → ℝ) → Prop where
  | done {f g : Ω → ℝ} (he : ∀ u, f u = g u) : Joins law 0 f g
  | step {m : ℕ} {f g : Ω → ℝ} (x w r : Ω → Link) (t : Ω → ℝ)
      (hf : ∀ u, f u = tr (x u * r u) * tr (x u * (w u)⁻¹) * t u)
      (hx : Fresh law x (fun u => (w u, r u, t u)))
      (next : Joins law m (fun u => tr (w u * r u) * t u) g) :
      Joins law (m+1) f g

/-- A strip of n squares leaving the two projected loops and their central
square. The variables a and b denote the complete arm products. -/
def JointFilling (law : Measure Ω) (weight : Ω → ℝ) (n : ℕ) : Prop :=
  ∃ a b p q r s : Ω → Link,
    Fresh law a (fun u => (b u, p u, q u, r u, s u)) ∧
    Fresh law b (fun u => (p u, q u, r u, s u)) ∧
    Fresh law p (fun u => (q u, r u, s u)) ∧
    Joins law n weight (fun u => firstLoop (a u) (b u) (p u) (q u) *
      secondLoop (a u) (b u) (r u) (s u) * middleSquare (p u) (q u) (r u) (s u))

private theorem average_joint {Y : Type*} {x : Ω → Link} {c : Ω → Y}
    (hx : Fresh law x c) {f : Ω → ℝ} (hf : Integrable f law)
    (F : Link → Y → ℝ) (he : ∀ u, f u = F (x u) (c u)) (g : Ω → ℝ)
    (K : ℝ) (hk : K ≠ 0)
    (h : ∀ u, f u + F (i * x u) (c u) + F (j * x u) (c u) +
      F (k * x u) (c u) = 4 * K * g u) :
    Integrable g law ∧ (∫ u, f u ∂law) = K * (∫ u, g u ∂law) := by
  let S (z : Link) (u : Ω) := F (z * x u) (c u)
  have trans (z : Link) : Integrable (S z) law ∧
      (∫ u, S z u ∂law) = ∫ u, f u ∂law := by
    obtain ⟨T, hp, ht⟩ := hx z
    have eq : S z = f ∘ T := by
      ext u
      simp only [S, Function.comp_apply, he, (ht u).1, (ht u).2]
    rw [eq]
    refine ⟨hp.integrable_comp_of_integrable hf, ?_⟩
    have hm : AEStronglyMeasurable f (Measure.map T law) := by
      rw [hp.map_eq]
      exact hf.aestronglyMeasurable
    have hi := integral_map hp.measurable.aemeasurable hm
    rw [hp.map_eq] at hi
    exact hi.symm
  have h2 : Integrable (fun u => f u + S i u) law := hf.add (trans i).1
  have h3 : Integrable (fun u => f u + S i u + S j u) law := h2.add (trans j).1
  have h4 : Integrable (fun u => f u + S i u + S j u + S k u) law := h3.add (trans k).1
  have eq : (fun u => f u + S i u + S j u + S k u) = fun u => 4*K*g u := funext h
  constructor
  · rw [eq] at h4
    have h0 : (4:ℝ)*K ≠ 0 := mul_ne_zero (by norm_num) hk
    simpa only [inv_mul_cancel_left₀ h0] using h4.const_mul (4*K)⁻¹
  · have et := congrArg (fun w : Ω → ℝ => ∫ u, w u ∂law) eq
    rw [integral_add h3 (trans k).1, integral_add h2 (trans j).1,
        integral_add hf (trans i).1, (trans i).2, (trans j).2, (trans k).2,
        integral_const_mul] at et
    linarith only [et]

theorem Joins.integral {g : Ω → ℝ} (joins : Joins law n weight g)
    (hf : Integrable weight law) :
    Integrable g law ∧ (∫ u, weight u ∂law) = (1/2)^n * (∫ u, g u ∂law) := by
  induction joins with
  | done he =>
    rw [funext he] at hf ⊢
    exact ⟨hf, by rw [pow_zero, one_mul]⟩
  | @step m f g x w r t he hx _ ih =>
    have h := average_joint hx hf
      (fun a y => tr (a * y.2.1) * tr (a * y.1⁻¹) * y.2.2) he
      (fun u => tr (w u * r u) * t u) (1/2) (by norm_num) (by
        intro u
        rw [he]
        have e := translated_pair (x u) (r u) (w u)⁻¹
        rw [← mul_inv_rev, tr_inv] at e
        dsimp only
        rw [← add_mul, ← add_mul, ← add_mul, e]
        ring)
    obtain ⟨hg, eg⟩ := ih h.1
    refine ⟨hg, ?_⟩
    rw [h.2, eg, pow_succ]
    ring

private theorem integrate_first_arm {a b p q r s : Ω → Link}
    (hx : Fresh law a (fun u => (b u, p u, q u, r u, s u)))
    (hf : Integrable (fun u => firstLoop (a u) (b u) (p u) (q u) *
      secondLoop (a u) (b u) (r u) (s u) * middleSquare (p u) (q u) (r u) (s u)) law) :
    let g := fun u => tr (b u * (q u * (s u)⁻¹) * b u * ((r u)⁻¹ * p u)) *
      middleSquare (p u) (q u) (r u) (s u)
    Integrable g law ∧ (∫ u, firstLoop (a u) (b u) (p u) (q u) *
      secondLoop (a u) (b u) (r u) (s u) * middleSquare (p u) (q u) (r u) (s u) ∂law) =
        (1/2) * (∫ u, g u ∂law) := by
  apply average_joint hx hf
    (fun a (b,p,q,r,s) => firstLoop a b p q * secondLoop a b r s * middleSquare p q r s)
    (fun _ => rfl) _ _ (by norm_num)
  intro u
  dsimp only [firstLoop, secondLoop]
  rw [← add_mul, ← add_mul, ← add_mul, translated_pair, ← tr_inv, mul_inv_rev, inv_inv]
  have rotate : tr ((r u * (b u)⁻¹ * s u)⁻¹ * (p u * b u * q u)) =
      tr (b u * (q u * (s u)⁻¹) * b u * ((r u)⁻¹ * p u)) := by
    rw [tr_swap]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [tr_swap (p u)]
    simp only [mul_assoc]
  rw [rotate]
  ring

private theorem integrate_second_arm {b p q r s : Ω → Link}
    (hx : Fresh law b (fun u => (p u, q u, r u, s u)))
    (hf : Integrable (fun u => tr (b u * (q u * (s u)⁻¹) * b u * ((r u)⁻¹ * p u)) *
      middleSquare (p u) (q u) (r u) (s u)) law) :
    let g := fun u => middleSquare (p u) (q u) (r u) (s u) * middleSquare (p u) (q u) (r u) (s u)
    Integrable g law ∧ (∫ u, tr (b u * (q u * (s u)⁻¹) * b u * ((r u)⁻¹ * p u)) *
      middleSquare (p u) (q u) (r u) (s u) ∂law) = -(1/2) * (∫ u, g u ∂law) := by
  apply average_joint hx hf
    (fun b (p,q,r,s) => tr (b * (q*s⁻¹) * b * (r⁻¹*p)) * middleSquare p q r s)
    (fun _ => rfl) _ _ (by norm_num)
  intro u
  dsimp only
  rw [← add_mul, ← add_mul, ← add_mul, translated_sandwich]
  have rotate : tr ((q u * (s u)⁻¹)⁻¹ * ((r u)⁻¹ * p u)) =
      middleSquare (p u) (q u) (r u) (s u) := by
    unfold middleSquare
    rw [tr_swap (p u)]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [rotate]
  ring

theorem JointFilling.integral [IsProbabilityMeasure law] (h : JointFilling law weight n)
    (hf : Integrable weight law) :
    (∫ u, weight u ∂law) = (1/2)^n * (-(1/4)) := by
  obtain ⟨a,b,p,q,r,s,ha,hb,hp,hj⟩ := h
  obtain ⟨hf₁, h₁⟩ := hj.integral hf
  obtain ⟨hf₂, h₂⟩ := integrate_first_arm ha hf₁
  obtain ⟨hf₃, h₃⟩ := integrate_second_arm hb hf₂
  have h₄ := (average_joint hp hf₃
    (fun p (q,r,s) => middleSquare p q r s * middleSquare p q r s)
    (fun _ => rfl) (fun _ => 1) 1 (by norm_num) (by
      intro u
      dsimp only [middleSquare]
      rw [translated_pair, inv_mul_cancel, tr_one]
      norm_num)).2
  rw [h₁, h₂, h₃, h₄, integral_const, probReal_univ, one_smul]
  ring

end WilsonStrip
