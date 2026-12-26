module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PolynomialScaleFamily
public import SparseLienard.RadialVariation

@[expose] public section

/-! Smooth families with finitely many polynomial terms. Linear operations
on the radius variable preserve this presentation. Evaluation and integration
to a moving endpoint are jointly continuously differentiable. -/
noncomputable section
namespace SparseLienard
open Polynomial MeasureTheory Set
open scoped ContDiff

inductive SmoothPoly {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] : (A → ℝ[X]) → Prop
  | fixed (P : ℝ[X]) : SmoothPoly (fun _ => P)
  | add {F G : A → ℝ[X]} : SmoothPoly F → SmoothPoly G → SmoothPoly (fun z => F z+G z)
  | weight (a : A → ℝ) (sm : ContDiff ℝ 1 a) {F : A → ℝ[X]} :
      SmoothPoly F → SmoothPoly (fun z => C (a z)*F z)

namespace SmoothPoly
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {F G : A → ℝ[X]}

theorem transform (h : SmoothPoly F) (op : ℝ[X] → ℝ[X]) (plus : ∀ p q, op (p+q)=op p+op q)
    (scale : ∀ c p, op (C c*p)=C c*op p) : SmoothPoly (fun z => op (F z)) := by
  induction h with
  | fixed p => exact fixed _
  | add _ _ f g => simp only [plus]; exact f.add g
  | weight a sm _ f => simp only [scale]; exact weight a sm f

theorem prod (f : SmoothPoly F) (g : SmoothPoly G) : SmoothPoly (fun z => F z*G z) := by
  induction f with
  | fixed p => exact g.transform (p*·) (fun _ _ => mul_add ..) (fun _ _ => mul_left_comm ..)
  | add _ _ f₁ f₂ => simp only [add_mul]; exact f₁.add f₂
  | weight a sm _ f => simp only [mul_assoc]; exact weight a sm f

theorem derivPoly (f : SmoothPoly F) : SmoothPoly (fun z => (F z).derivative) :=
  f.transform derivative (fun _ _ => derivative_add) derivative_C_mul

theorem divXPoly (f : SmoothPoly F) : SmoothPoly (fun z => (F z).divX) :=
  f.transform divX (fun _ _ => divX_add) (fun _ _ => divX_C_mul)

theorem sum {ι : Type*} (s : Finset ι) (V : ι → A → ℝ[X]) (h : ∀ i∈s, SmoothPoly (V i)) :
    SmoothPoly (fun z => ∑ i∈s, V i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fixed _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]; exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem eval (h : SmoothPoly F) : ContDiff ℝ 1 (fun z : A × ℝ => (F z.1).eval z.2) := by
  induction h with
  | fixed p =>
    have sm : ContDiff ℝ 1 p.eval := by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) p 1
    exact sm.comp contDiff_snd
  | add _ _ f g => simp only [eval_add]; exact f.add g
  | weight a sm _ f => simp only [eval_C_mul]; exact (sm.comp contDiff_fst).mul f

theorem movingIntegral (h : SmoothPoly F) :
    ContDiff ℝ 1 (fun z : A × ℝ => ∫ x in (0:ℝ)..z.2, (F z.1).eval x) := by
  induction h with
  | fixed p =>
    have d (x : ℝ) : HasDerivAt (fun y : ℝ => ∫ v in (0:ℝ)..y, p.eval v) (p.eval x) x :=
      intervalIntegral.integral_hasDerivAt_right (p.continuous.intervalIntegrable _ _)
        p.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter p.continuous.continuousAt
    apply ContDiff.comp (g := fun y : ℝ => ∫ v in (0:ℝ)..y, p.eval v) _ contDiff_snd
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (d x).differentiableAt,?_⟩
    rw [show deriv (fun y : ℝ => ∫ v in (0:ℝ)..y, p.eval v)=p.eval from funext (fun x => (d x).deriv)]
    exact p.continuous
  | @add f g _ _ df dg =>
    simp only [eval_add,intervalIntegral.integral_add ((f _).continuous.intervalIntegrable ..)
      ((g _).continuous.intervalIntegrable ..)]
    exact df.add dg
  | weight a sm _ f =>
    simp only [eval_C_mul,intervalIntegral.integral_const_mul]; exact (sm.comp contDiff_fst).mul f

end SmoothPoly
end SparseLienard
