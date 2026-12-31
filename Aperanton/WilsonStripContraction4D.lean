import Aperanton.HaarTraceContractions4D

/-!
# Exact contraction of a strip of arbitrary length

For each oriented edge x on the starting layer, w is its counterpart transported
back along the two time links. The plaquette has trace tr(x w⁻¹). Traversing the
strip uses a fresh integrated x at each step. All other links are fixed here.
-/

set_option autoImplicit false

namespace WilsonStrip
open MeasureTheory Link

/-- The accumulator is the ordered product of starting-layer links already visited.
Each step introduces the trace of the corresponding elementary square. -/
noncomputable def stripIntegral (μ : Measure Link) (start : Link) : List Link → ℝ
  | [] => tr start
  | w :: ws => ∫ x, tr (x * w⁻¹) * stripIntegral μ (start * x) ws ∂μ

/-- Transport the other-layer edges by the time links at consecutive vertices. -/
def transported (time : ℕ → Link) (offset : ℕ) : List Link → List Link
  | [] => []
  | w :: ws => time offset * w * (time (offset+1))⁻¹ ::
      transported time (offset+1) ws

@[simp] theorem transported_length (time : ℕ → Link) (offset : ℕ) (ws : List Link) :
    (transported time offset ws).length = ws.length := by
  induction ws generalizing offset with
  | nil => rfl
  | cons w ws ih => simp only [transported, List.length_cons, ih]

theorem transported_product (time : ℕ → Link) (offset : ℕ) (ws : List Link) :
    (transported time offset ws).prod =
      time offset * ws.prod * (time (offset + ws.length))⁻¹ := by
  induction ws generalizing offset with
  | nil => simp [transported]
  | cons w ws ih =>
    simp only [transported, List.prod_cons, List.length_cons, ih,
      mul_assoc, inv_mul_cancel_left]
    rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc]

/-- On a closed loop the first and final time links coincide. -/
def closeTime (time : ℕ → Link) (n i : ℕ) : Link :=
  if i = n then time 0 else time i

theorem transported_trace (time : ℕ → Link) (ws : List Link) :
    tr (transported (closeTime time ws.length) 0 ws).prod = tr ws.prod := by
  rw [transported_product, Nat.zero_add]
  have e : closeTime time ws.length 0 = time 0 := by unfold closeTime; split <;> rfl
  rw [e, show closeTime time ws.length ws.length = time 0 by simp [closeTime], tr_conjugate]

noncomputable def closedStrip (μ : Measure Link) (time : ℕ → Link) (ws : List Link) : ℝ :=
  stripIntegral μ 1 (transported (closeTime time ws.length) 0 ws)

variable (μ : Measure Link) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- One face glues to the loop, contributing the dimension reciprocal. -/
theorem glue_edge (start w rest : Link) :
    (∫ x, tr (x * w⁻¹) * tr (start * x * rest) ∂μ) =
      (1/2) * tr (start * w * rest) := by
  have h (x : Link) : tr (start * x * rest) = tr (x * (rest * start)) := by
    rw [mul_assoc, tr_swap start, mul_assoc]
  simp only [h]
  rw [haar_trace_pair, inv_inv]

theorem strip_contraction (start : Link) (ws : List Link) :
    stripIntegral μ start ws = (1/2)^ws.length * tr (start * ws.prod) := by
  induction ws generalizing start with
  | nil => simp [stripIntegral]
  | cons w ws ih =>
    simp only [stripIntegral, ih, List.length_cons, List.prod_cons, pow_succ]
    have rearrange (x : Link) :
        tr (x*w⁻¹) * ((1/2)^ws.length * tr (start*x*ws.prod)) =
        (1/2)^ws.length * (tr (x*w⁻¹) * tr (start*x*ws.prod)) := by ring
    simp only [rearrange]
    rw [integral_const_mul, glue_edge, mul_assoc start, mul_assoc]

/-- The initial loop and all the time plaquettes collapse to the transported loop. -/
theorem closed_strip_contraction (time : ℕ → Link) (ws : List Link) :
    closedStrip μ time ws = (1/2)^ws.length * tr ws.prod := by
  rw [closedStrip, strip_contraction, transported_length, one_mul, transported_trace]

end WilsonStrip
