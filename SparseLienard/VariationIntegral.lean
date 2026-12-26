module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CappedWeight

@[expose] public section

/-! Exact integrations of the two terms in a Stieltjes first variation
on rising arcs and flat portions of a capped envelope. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

/-- Integrated interior terms of the first variation, with separate
integrability for adjoining pieces. Endpoint values can be assigned
independently at the finitely many jump radii of the cap derivative. -/
structure VariationIntegral (χ m : ℝ → ℝ) (g k : ℝ[X]) (a b total : ℝ) : Prop where
  first : IntervalIntegrable (fun x => χ x*g.derivative.eval x) volume a b
  second : IntervalIntegrable (fun x => m x*k.derivative.eval x) volume a b
  sum_eq : (∫ x in a..b, χ x*g.derivative.eval x)+(∫ x in a..b, m x*k.derivative.eval x)=total

theorem VariationIntegral.append {χ m : ℝ → ℝ} {g k : ℝ[X]} {a b c u v : ℝ}
    (left : VariationIntegral χ m g k a b u) (right : VariationIntegral χ m g k b c v) :
    VariationIntegral χ m g k a c (u+v) := by
  refine ⟨left.first.trans right.first,left.second.trans right.second,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals left.first right.first,
    ← intervalIntegral.integral_add_adjacent_intervals left.second right.second]
  linarith only [left.sum_eq,right.sum_eq]

private theorem eval_slice {f p : ℝ → ℝ} (pc : Continuous p) {a b : ℝ} (ab : a ≤ b)
    (eq : EqOn f p (Ioo a b)) :
    IntervalIntegrable f volume a b ∧ (∫ x in a..b, f x)=∫ x in a..b, p x := by
  exact ⟨(intervalIntegrable_congr_uIoo (uIoo_of_le ab ▸ eq)).mpr (pc.intervalIntegrable _ _),
    intervalIntegral.integral_congr_Ioo_of_le ab eq⟩

theorem VariationIntegral.flat (g k : ℝ[X]) {χ m : ℝ → ℝ} {a b u v : ℝ} (ab : a ≤ b)
    (flat : ∀ x∈Ioo a b, χ x=u ∧ m x=v) :
    VariationIntegral χ m g k a b (u*(g.eval b-g.eval a)+v*(k.eval b-k.eval a)) := by
  obtain ⟨first,F⟩ := eval_slice (g.derivative.continuous.const_mul u) ab
    (f := fun x => χ x*g.derivative.eval x) (fun x hx => congrArg (·*g.derivative.eval x) (flat x hx).1)
  obtain ⟨second,G⟩ := eval_slice (k.derivative.continuous.const_mul v) ab
    (f := fun x => m x*k.derivative.eval x) (fun x hx => congrArg (·*k.derivative.eval x) (flat x hx).2)
  refine ⟨first,second,?_⟩
  rw [F,G,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => g.hasDerivAt x) (g.derivative.continuous.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => k.hasDerivAt x) (k.derivative.continuous.intervalIntegrable _ _)]

theorem VariationIntegral.rise {E Q g k : ℝ[X]} {χ m : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (gd : ∀ x, E.derivative.eval x=x*g.eval x) (kd : ∀ x, Q.derivative.eval x=x*k.eval x)
    (rise : ∀ x∈Ioo a b, χ x=Q.eval x ∧ m x=E.eval x) :
    VariationIntegral χ m g k a b
      (E.eval b*k.eval b-E.eval a*k.eval a-(radialVariation g Q b-radialVariation g Q a)) := by
  obtain ⟨first,F⟩ := eval_slice (Q.continuous.mul g.derivative.continuous) ab
    (f := fun x => χ x*g.derivative.eval x) (fun x hx => congrArg (·*g.derivative.eval x) (rise x hx).1)
  obtain ⟨second,G⟩ := eval_slice (E.continuous.mul k.derivative.continuous) ab
    (f := fun x => m x*k.derivative.eval x) (fun x hx => congrArg (·*k.derivative.eval x) (rise x hx).2)
  let Z := g*Q.derivative-g.derivative*Q
  have area : radialVariation g Q a+(∫ x in a..b, Z.eval x)=radialVariation g Q b :=
    intervalIntegral.integral_add_adjacent_intervals (Z.continuous.intervalIntegrable _ _) (Z.continuous.intervalIntegrable _ _)
  have identity (x : ℝ) : Q.eval x*g.derivative.eval x+E.eval x*k.derivative.eval x+Z.eval x=
      (E*k).derivative.eval x := by
    simp only [Z,eval_sub,eval_mul,derivative_mul,eval_add,gd,kd]; ring
  have iF : IntervalIntegrable (fun x => Q.eval x*g.derivative.eval x) volume a b := (Q.continuous.mul g.derivative.continuous).intervalIntegrable (μ := volume) a b
  have iG : IntervalIntegrable (fun x => E.eval x*k.derivative.eval x) volume a b := (E.continuous.mul k.derivative.continuous).intervalIntegrable (μ := volume) a b
  have sum := intervalIntegral.integral_congr (μ := volume) (a := a) (b := b) (fun x _ => identity x)
  rw [intervalIntegral.integral_add (iF.add iG) (Z.continuous.intervalIntegrable _ _),
    intervalIntegral.integral_add iF iG,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (E*k).hasDerivAt x)
      ((E*k).derivative.continuous.intervalIntegrable _ _),eval_mul,eval_mul] at sum
  refine ⟨first,second,?_⟩
  rw [F,G]; simp only [Pi.mul_apply]; linarith only [sum,area]

theorem VariationIntegral.weighted {χ m : ℝ → ℝ} {g k : ℝ[X]} {A total : ℝ}
    (I : VariationIntegral χ m g k 0 A total) :
    inwardWeightedAction χ g A+inwardWeightedAction m k A =
      χ A*g.eval A-χ 0*g.eval 0+m A*k.eval A-m 0*k.eval 0-total := by
  unfold inwardWeightedAction; linarith only [I.sum_eq]

end SparseLienard
