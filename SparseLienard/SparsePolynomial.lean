module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Interval

@[expose] public section

/-! Polynomial value, derivative and the primitive of the squared slope
divided by radius. Coefficient expressions may depend on interval inputs. -/

namespace SparseLienard.Certificate
open Polynomial
variable {ι : Type}

abbrev Terms (ι : Type) := List (ℕ × Expr ι)

namespace Terms

def atArg (ts : Terms ι) (x : Expr ι) : Expr ι :=
  ts.foldr (fun t z => t.2 * x^t.1 + z) 0

def slope (ts : Terms ι) : Terms ι :=
  ts.map fun (i,a) => (i-1, Expr.const i * a)

def actionTerm (t u : ℕ × Expr ι) : ℕ × Expr ι :=
  (t.1+u.1-2, Expr.const ((t.1 : ℚ)*u.1/(t.1+u.1-2 : ℕ)) * t.2 * u.2)

def action (ts : Terms ι) : Terms ι :=
  ts.flatMap fun t => ts.map (actionTerm t)

noncomputable def polynomial (v : ι → ℝ) : Terms ι → ℝ[X]
  | [] => 0
  | (i,a) :: ts => monomial i (a.value v) + polynomial v ts

theorem value_atArg (ts : Terms ι) (x : Expr ι) (v : ι → ℝ) :
    (ts.atArg x).value v = (ts.polynomial v).eval (x.value v) := by
  induction ts with
  | nil => simp [atArg, polynomial, Expr.value]
  | cons t ts ih =>
    obtain ⟨i,a⟩ := t
    change a.value v * x.value v ^ i + (atArg ts x).value v = _
    simp [polynomial, ih]

theorem polynomial_slope (ts : Terms ι) (v : ι → ℝ) :
    ts.slope.polynomial v = (ts.polynomial v).derivative := by
  induction ts with
  | nil => simp [slope, polynomial]
  | cons t ts ih =>
    obtain ⟨i,a⟩ := t
    change monomial _ ((i : ℝ) * a.value v) + _ = _
    simp only [polynomial, derivative_add, derivative_monomial]
    rw [← ih, mul_comm]
    rfl

/-- Evaluation of a cross term in the antiderivative. The exponents in
the manuscript all exceed one, so the denominator is strictly positive. -/
private theorem cross_derivative (v : ι → ℝ) (x : ℝ) (i j : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (a b : Expr ι) :
    x * ((monomial (i+j-2)
      ((Expr.const ((i : ℚ)*j/(i+j-2 : ℕ)) * a * b).value v) : ℝ[X]).derivative.eval x) =
    ((monomial i (a.value v) : ℝ[X]).derivative.eval x) *
    ((monomial j (b.value v) : ℝ[X]).derivative.eval x) := by
  have hn : 0 < i+j-2 := by omega
  have hn' : ((i+j-2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change x * ((monomial _ (((((i : ℚ)*j/(i+j-2 : ℕ)) : ℚ) : ℝ) * _ * _) : ℝ[X]).derivative.eval x) = _
  simp only [derivative_monomial, eval_monomial, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
  have powId : x*x^(i+j-2-1) = x^(i-1)*x^(j-1) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  field_simp [hn']
  linear_combination (norm := ring) ((a.value v)*(b.value v)) * powId

private theorem row_derivative (v : ι → ℝ) (x : ℝ) (i : ℕ) (a : Expr ι) (hi : 2 ≤ i)
    (ts : Terms ι) (degrees : ∀ t ∈ ts, 2 ≤ t.1) :
    x * (polynomial v (ts.map (actionTerm (i,a)))).derivative.eval x =
    ((monomial i (a.value v) : ℝ[X]).derivative.eval x) * (ts.polynomial v).derivative.eval x := by
  induction ts with
  | nil => simp [polynomial]
  | cons t ts ih =>
    obtain ⟨j,b⟩ := t
    simp only [List.map_cons, actionTerm, polynomial, derivative_add, eval_add, mul_add]
    rw [cross_derivative v x i j hi (degrees (j,b) (by simp)) a b, ih (fun t ht => degrees t (by simp [ht]))]

private theorem polynomial_append (v : ι → ℝ) (p q : Terms ι) :
    (p ++ q).polynomial v = p.polynomial v + q.polynomial v := by
  induction p with
  | nil => simp [polynomial]
  | cons t ts ih => cases t; simp [polynomial, ih, add_assoc]

private theorem cross_sum (v : ι → ℝ) (x : ℝ) (p q : Terms ι)
    (hp : ∀ t ∈ p, 2 ≤ t.1) (hq : ∀ t ∈ q, 2 ≤ t.1) :
    x * (polynomial v (p.flatMap fun t => q.map (actionTerm t))).derivative.eval x =
    (p.polynomial v).derivative.eval x * (q.polynomial v).derivative.eval x := by
  induction p with
  | nil => simp [polynomial]
  | cons t ts ih =>
    obtain ⟨i,a⟩ := t
    simp only [List.flatMap_cons, polynomial_append, polynomial, derivative_add, eval_add, mul_add, add_mul]
    rw [row_derivative v x i a (hp (i,a) (by simp)) q hq, ih (fun t ht => hp t (by simp [ht]))]

theorem action_hasDerivAt (p : Terms ι) (v : ι → ℝ) (x : ℝ) (hx : x ≠ 0)
    (degrees : ∀ t ∈ p, 2 ≤ t.1) :
    HasDerivAt (fun r => (p.action.polynomial v).eval r) (((p.polynomial v).derivative.eval x)^2/x) x := by
  convert! (p.action.polynomial v).hasDerivAt x using 1
  apply (div_eq_iff hx).mpr
  simpa [pow_two, action, mul_comm] using (cross_sum v x p p degrees degrees).symm

theorem action_integral (p : Terms ι) (v : ι → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (degrees : ∀ t ∈ p, 2 ≤ t.1) :
    (∫ r in a..b, ((p.polynomial v).derivative.eval r)^2/r) =
      (p.action.polynomial v).eval b - (p.action.polynomial v).eval a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [Set.uIcc_of_le hab]
    exact fun x hx => action_hasDerivAt _ _ _ (ha.trans_le hx.1).ne' degrees
  · apply ContinuousOn.intervalIntegrable
    apply ((p.polynomial v).derivative.continuous.pow 2).continuousOn.div continuousOn_id
    rw [Set.uIcc_of_le hab]
    exact fun x hx => (ha.trans_le hx.1).ne'

end Terms
end SparseLienard.Certificate
