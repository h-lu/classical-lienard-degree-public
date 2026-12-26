module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldDescent
public import SparseLienard.SmoothPolynomialFamily
public import SparseLienard.ScaledRadialAction

@[expose] public section

/-! Polynomial dependence of the actual radial profiles, their radial
derivatives and their slope after division by the radius. -/
noncomputable section
namespace SparseLienard.R48Fold
open Polynomial Set Filter MeasureTheory
open scoped Topology

def crestPoly (d : ℕ) (c : ℝ) : ℝ[X] := C c*(X^d-C (d/(d+8:ℝ))*X^(d+8))

theorem crestPoly_eval (d : ℕ) (c x : ℝ) : (crestPoly d c).eval x=crest d c x := by simp [crestPoly,crest]

def jetPoly (P : ℝ[X]) (d m : ℕ) (σ t : ℝ) (w : Controls) : ℝ[X] :=
  (∑ i∈P.eraseLead.support, C (P.eraseLead.coeff i*t^(d-1-i))*(C σ*X)^i)+
    C (w.1*t^(d-1-m))*(C σ*X)^m+C w.2.1*(C σ*X)^(d+1)+C w.2.2*(C σ*X)^(d+3)

theorem jetPoly_eval (P : ℝ[X]) (d m : ℕ) (σ t : ℝ) (w : Controls) (x : ℝ) :
    (jetPoly P d m σ t w).eval x=firstJet P d m t w (σ*x) := by
  simp [jetPoly,firstJet,dilatedRemainder,eval_finsetSum]

def radial (P : ℝ[X]) (d m : ℕ) (σ t : ℝ) (w : Controls) :=
  crestPoly d P.leadingCoeff+C t*jetPoly P d m σ t w

theorem smooth_jetPoly (P : ℝ[X]) (d m : ℕ) (σ : ℝ) :
    SmoothPoly (fun z : ℝ × Controls => jetPoly P d m σ z.1 z.2) := by
  unfold jetPoly
  apply SmoothPoly.add
  · apply SmoothPoly.add
    · apply SmoothPoly.add
      · apply SmoothPoly.sum; intro i _
        exact SmoothPoly.weight _ (by fun_prop) (.fixed _)
      · exact SmoothPoly.weight _ (by fun_prop) (.fixed _)
    · exact SmoothPoly.weight _ (by fun_prop) (.fixed _)
  · exact SmoothPoly.weight _ (by fun_prop) (.fixed _)

theorem smooth_radial (P : ℝ[X]) (d m : ℕ) (σ : ℝ) :
    SmoothPoly (fun z : ℝ × Controls => radial P d m σ z.1 z.2) :=
  (SmoothPoly.fixed _).add (.weight _ contDiff_fst (smooth_jetPoly P d m σ))

@[simp] theorem radial_zero (P : ℝ[X]) (d m : ℕ) (σ : ℝ) (w : Controls) :
    radial P d m σ 0 w=crestPoly d P.leadingCoeff := by simp [radial]

theorem radial_eq {P : ℝ[X]} {d m : ℕ} (degree : P.natDegree=d) (md : m<d-1)
    (ed : Even d) {R : ℝ} (rp : 0<R) (w : Controls) (σ : ℝ) (side : σ=1 ∨ σ= -1) :
    radial P d m σ R⁻¹ w=(normalized P d m R w).comp (C σ*X) := by
  apply Polynomial.funext; intro x
  simp only [radial,eval_add,eval_C_mul,jetPoly_eval,crestPoly_eval,eval_comp,eval_X,
    normalized_eval degree md rp,crest_side ed _ _ _ side]

theorem radial_slope {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (md : m<d-1) (mm : 2 ≤ m) (ed : Even d) {R : ℝ} (rp : 0<R) (w : Controls)
    (σ : ℝ) (side : σ=1 ∨ σ= -1) (x : ℝ) :
    x*(radial P d m σ R⁻¹ w).derivative.divX.eval x=σ*(normalized P d m R w).derivative.eval (σ*x) := by
  let F := normalized P d m R w
  have zero := ((double_zero_iff _).mp (normalized_double_zero dvd (by omega : 2≤d) mm R w)).2
  have der (y : ℝ) : ((F.comp (C σ*X)).derivative).eval y=σ*F.derivative.eval (σ*y) := by
    simp only [derivative_comp,derivative_C_mul,derivative_X,mul_one,eval_mul,eval_comp,eval_C,eval_X]
  rw [radial_eq degree md ed rp w σ side,divX_eval_sub_axis (F.comp (C σ*X)).derivative x,der,der]
  simp only [mul_zero,F,zero,sub_zero]

theorem radial_slope_factor {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (md : m<d-1) (mm : 2 ≤ m) (ed : Even d) {R : ℝ} (rp : 0<R) (w : Controls)
    (σ : ℝ) (side : σ=1 ∨ σ= -1) (x : ℝ) :
    let Q := radial P d m σ R⁻¹ w
    Q.derivative.eval x=x*Q.derivative.divX.eval x := by
  have der : (radial P d m σ R⁻¹ w).derivative.eval x=σ*(normalized P d m R w).derivative.eval (σ*x) := by
    simp only [radial_eq degree md ed rp w σ side,derivative_comp,derivative_C_mul,
      derivative_X,mul_one,eval_mul,eval_comp,eval_C,eval_X]
  exact der.trans (radial_slope dvd degree md mm ed rp w σ side x).symm

end SparseLienard.R48Fold
