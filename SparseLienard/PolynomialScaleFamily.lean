module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ParametricLevel
public import SparseLienard.ScaleInsertion

@[expose] public section

/-! Polynomial dependence on inverse scale, including the limiting polynomial
at zero. The outer variable is the radius and the inner variable the parameter. -/
noncomputable section
namespace SparseLienard
open Polynomial Filter
open scoped Topology ContDiff

def specialize (F : ℝ[X][X]) (u : ℝ) : ℝ[X] := F.map (evalRingHom u)

@[simp] theorem specialize_add (F G : ℝ[X][X]) (u : ℝ) : specialize (F+G) u=specialize F u+specialize G u := Polynomial.map_add ..
@[simp] theorem specialize_mul (F G : ℝ[X][X]) (u : ℝ) : specialize (F*G) u=specialize F u*specialize G u := Polynomial.map_mul ..
@[simp] theorem specialize_sub (F G : ℝ[X][X]) (u : ℝ) : specialize (F-G) u=specialize F u-specialize G u := Polynomial.map_sub ..
@[simp] theorem specialize_constant (F : ℝ[X]) (u : ℝ) : specialize (F.map C) u=F := by
  have eq : (evalRingHom u).comp C=RingHom.id ℝ := by ext; simp
  rw [specialize,Polynomial.map_map,eq,Polynomial.map_id]

@[simp] theorem specialize_derivative (F : ℝ[X][X]) (u : ℝ) :
    (specialize F u).derivative=specialize F.derivative u := derivative_map ..

theorem specialize_contDiff (F : ℝ[X][X]) (n : ℕ∞ω) :
    ContDiff ℝ n (fun z : ℝ × ℝ => (specialize F z.1).eval z.2) := by
  simp only [specialize,eval_map,eval₂_eq_sum,Polynomial.sum,coe_evalRingHom]
  apply ContDiff.sum
  intro i _
  have sm : ContDiff ℝ n (F.coeff i).eval := by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) (F.coeff i) n
  exact (sm.comp contDiff_fst).mul (contDiff_snd.pow i)

theorem specialize_smooth (F : ℝ[X][X]) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ => (specialize F z.1).eval z.2) := specialize_contDiff F 1

theorem specialize_limit {ι : Type*} {l : Filter ι} (F : ℝ[X][X]) {u x : ι → ℝ} {t r : ℝ}
    (ut : Tendsto u l (𝓝 t)) (xr : Tendsto x l (𝓝 r)) :
    Tendsto (fun i => (specialize F (u i)).eval (x i)) l (𝓝 ((specialize F t).eval r)) :=
  by
    let g := fun z : ℝ × ℝ => (specialize F z.1).eval z.2
    have cg : ContinuousAt g (t,r) := (specialize_smooth F).continuous.continuousAt
    have coords : Tendsto (fun i => (u i,x i)) l (𝓝 (t,r)) := ut.prodMk_nhds xr
    exact (cg.tendsto.comp coords : Tendsto (g ∘ (fun i => (u i,x i))) l (𝓝 (g (t,r))))

/-- The normalized family for a leading block with a lower-degree polynomial remainder. -/
def scaleFamily (P B : ℝ[X]) (d : ℕ) (a : ℝ) : ℝ[X][X] :=
  B.map C + ∑ i ∈ P.support, C (C (P.coeff i/a)*X^(d-i))*X^i

theorem scaleFamily_eval (P B : ℝ[X]) (d : ℕ) (a u x : ℝ) :
    (specialize (scaleFamily P B d a) u).eval x=B.eval x+dilatedRemainder P d u x/a := by
  simp only [scaleFamily,specialize,Polynomial.map_add,Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,eval_add,eval_finsetSum,eval_mul,
    eval_pow,eval_X,eval_C,coe_evalRingHom,Polynomial.map_map]
  have idhom : (evalRingHom u).comp C=RingHom.id ℝ := by ext t; simp
  rw [idhom,Polynomial.map_id,dilatedRemainder,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem scaleFamily_zero {P : ℝ[X]} {d : ℕ} (deg : P.natDegree<d) (B : ℝ[X]) (a : ℝ) :
    specialize (scaleFamily P B d a) 0=B := by
  apply Polynomial.funext
  intro x
  rw [scaleFamily_eval,dilatedRemainder_zero deg,zero_div,add_zero]

theorem scaleFamily_dilates {P B : ℝ[X]} {d : ℕ} (deg : P.natDegree≤d) {a : ℝ} (an : a≠0)
    {shape : ℝ → ℝ} (value : ∀ x, B.eval x=x^d*shape x) {S : ℝ} (sp : 0<S) (x : ℝ) :
    insertedProfile P a d shape S (S*x)=(a*S^d)*(specialize (scaleFamily P B d a) S⁻¹).eval x := by
  rw [scaleFamily_eval,dilatedRemainder_inverse deg sp,value,insertedProfile,mul_div_cancel_left₀ x sp.ne',mul_pow]
  field_simp
  ring

/-- The derivative identity follows from exact radial dilation; it may be
iterated for curvature or applied to the two radial action factors. -/
theorem derivative_dilation {P B : ℝ[X]} {s A : ℝ}
    (eq : ∀ x, P.eval (s*x)=A*B.eval x) (x : ℝ) :
    s*P.derivative.eval (s*x)=A*B.derivative.eval x := by
  have left := (P.hasDerivAt (s*x)).comp x ((hasDerivAt_id x).const_mul s)
  have right := (B.hasDerivAt x).const_mul A
  have same : P.eval ∘ HMul.hMul s=(fun y => A*B.eval y) := funext eq
  rw [same] at left
  simpa [mul_comm] using left.unique right

theorem second_derivative_dilation {P B : ℝ[X]} {s A : ℝ} (sn : s≠0)
    (eq : ∀ x, P.eval (s*x)=A*B.eval x) (x : ℝ) :
    s^2*P.derivative.derivative.eval (s*x)=A*B.derivative.derivative.eval x := by
  have one (y : ℝ) : P.derivative.eval (s*y)=(A/s)*B.derivative.eval y := by
    have := derivative_dilation eq y
    field_simp
    linear_combination this
  have two := derivative_dilation one x
  field_simp at two
  linear_combination two

/-- A simple critical point of the limiting profile persists with its curvature
sign in the rescaled family. This construction takes place at zero inverse scale. -/
theorem specialized_critical_point (F : ℝ[X][X]) {r : ℝ}
    (root : (specialize F 0).derivative.eval r=0)
    (nz : (specialize F 0).derivative.derivative.eval r≠0) :
    ∃ R : ℝ → ℝ, R 0=r ∧ ContDiffAt ℝ 1 R 0 ∧
      ∀ᶠ u in 𝓝 (0:ℝ), (specialize F u).derivative.eval (R u)=0 ∧
        0<(specialize F u).derivative.derivative.eval (R u)*(specialize F 0).derivative.derivative.eval r := by
  let f := fun z : ℝ × ℝ => (specialize F.derivative z.1).eval z.2
  have der := (specialize F.derivative 0).hasDerivAt r
  obtain ⟨R,initial,smooth,hits,_⟩ := regular_scalar_level (f := f) (specialize_smooth F.derivative).contDiffAt
    (by simpa [f] using root) der (by simpa using nz)
  have lim : Tendsto R (𝓝 0) (𝓝 r) := initial ▸ smooth.continuousAt.tendsto
  have curv := (specialize_limit F.derivative.derivative (tendsto_id (x := 𝓝 (0:ℝ))) lim).mul_const
    ((specialize F.derivative.derivative 0).eval r)
  have pos := curv.eventually_const_lt (mul_self_pos.mpr (by simpa using nz))
  exact ⟨R,initial,smooth,by simpa only [specialize_derivative,f,id_eq] using hits.and pos⟩

end SparseLienard
