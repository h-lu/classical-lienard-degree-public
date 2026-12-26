module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldAction

@[expose] public section

/-! Independence of the two terminal shape controls. The direction that
preserves the M2 crest coefficient has a strictly positive M3 action
variation on every descent of positive length. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Polynomial MeasureTheory

def tangent (d : ℕ) : ℝ[X] := X^(d+3)-X^(d+1)

theorem crest_slope_poly {d : ℕ} (hd : 2≤d) (c : ℝ) :
    (crestPoly d c).derivative.divX=C (c*d)*X^(d-2)*(1-X^8) := by
  let g : ℝ[X] := C (c*d)*X^(d-2)*(1-X^8)
  have fact : (crestPoly d c).derivative=X*g := by
    apply Polynomial.funext; intro x
    simp only [crest_derivative (by omega : 1≤d),g,eval_mul,eval_sub,eval_one,eval_pow,eval_X,eval_C]
    rw [show d-1=(d-2)+1 by omega,pow_succ]; ring
  change (crestPoly d c).derivative.divX=g
  rw [fact]; ext i; simp [coeff_divX]

theorem tangent_wronskian {d : ℕ} (hd : 2≤d) (c : ℝ) :
    let g := (crestPoly d c).derivative.divX
    g*(tangent d).derivative-g.derivative*tangent d=
      C (c*d)*(X^(d-2))^2*X^2*(X^2-1)^3*(C 3*X^4+C 4*X^2+C 3) := by
  dsimp only
  rw [crest_slope_poly hd]
  have expr : tangent d=X^(d-2)*(X^5-X^3) := by
    unfold tangent; rw [mul_sub,← pow_add,← pow_add,show d-2+5=d+3 by omega,show d-2+3=d+1 by omega]
  rw [expr]
  simp only [derivative_mul,derivative_sub,derivative_one,derivative_C,zero_mul,zero_add,
    derivative_X_pow]
  norm_num
  simp only [C_ofNat]
  ring

theorem tangent_action_pos {d : ℕ} (hd : 2≤d) {c z : ℝ} (cp : 0<c) (zp : 1<z) :
    let g := (crestPoly d c).derivative.divX
    0<radialVariation g (tangent d) z-radialVariation g (tangent d) 1 := by
  let g := (crestPoly d c).derivative.divX
  let f := g*(tangent d).derivative-g.derivative*tangent d
  have val (x : ℝ) (hx : 1<x) : 0<f.eval x := by
    have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
    have xp := zero_lt_one.trans hx
    have q := sub_pos.mpr (one_lt_pow₀ hx (by decide : 2≠0))
    rw [show f=_ from tangent_wronskian hd c]
    simp only [eval_add,eval_mul,eval_sub,eval_C,eval_one,eval_pow,eval_X]
    positivity
  have pos := intervalIntegral.integral_pos zp f.continuous.continuousOn (fun x hx => (val x hx.1).le)
    ⟨z,right_mem_Icc.mpr zp.le,val z zp⟩
  have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f.continuous.intervalIntegrable 0 1)
    (f.continuous.intervalIntegrable 1 z)
  change 0<(∫ x in (0:ℝ)..z, f.eval x)-(∫ x in (0:ℝ)..1, f.eval x)
  linarith only [split,pos]

theorem radialVariation_add_right (g P Q : ℝ[X]) (r : ℝ) :
    radialVariation g (P+Q) r=radialVariation g P r+radialVariation g Q r := by
  let f := g*P.derivative-g.derivative*P
  let h := g*Q.derivative-g.derivative*Q
  have := intervalIntegral.integral_add (μ := volume) (f.continuous.intervalIntegrable 0 r) (h.continuous.intervalIntegrable 0 r)
  rw [← show (∫ x in (0:ℝ)..r, f.eval x+h.eval x)=radialVariation g P r+radialVariation g Q r from this]
  apply intervalIntegral.integral_congr; intro x _
  simp only [f,h,derivative_add,eval_sub,eval_mul,eval_add]; ring

def shear (w : Controls) (a b : ℝ) : Controls := (w.1,w.2.1+a-b,w.2.2+b)

theorem shear_coefficients (P : ℝ[X]) (d : ℕ) (w : Controls) (a b : ℝ) :
    oddJet P d (shear w a b)=oddJet P d w+C a*X^(d+1)+C b*tangent d := by
  simp only [oddJet,shear,tangent,map_sub,map_add]; ring

theorem shear_action (P : ℝ[X]) (d : ℕ) (w : Controls) (a b z : ℝ) :
    let g := (crestPoly d P.leadingCoeff).derivative.divX
    actionCoefficient P d (shear w a b) z=actionCoefficient P d w z+
      a*(radialVariation g (X^(d+1)) z-radialVariation g (X^(d+1)) 1)+
      b*(radialVariation g (tangent d) z-radialVariation g (tangent d) 1) := by
  simp only [actionCoefficient,shear_coefficients,radialVariation_add_right,radialVariation_C_right]; ring

end SparseLienard.R48Fold
