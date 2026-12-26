module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldCalibrationBox
public import SparseLienard.PolynomialInsertion

@[expose] public section

/-! Exact support of the terminal extension. Both odd coefficients stay
nonzero near the common zero of the two limiting shape functionals. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Polynomial MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 650000

def baseDirection (d : ℕ) : ℝ[X] := X^(d-1)-X^(d+1)

theorem base_wronskian {d : ℕ} (hd : 2≤d) (c : ℝ) :
    let g := (crestPoly d c).derivative.divX
    g*(baseDirection d).derivative-g.derivative*baseDirection d=
      -(C (c*d)*(X^(d-2))^2*(X^2-1)^2*(X^2-1+C 3*X^4+C 5*X^6)) := by
  dsimp only
  rw [crest_slope_poly hd]
  have expr : baseDirection d=X^(d-2)*(X-X^3) := by
    unfold baseDirection
    rw [mul_sub,← pow_succ,← pow_add,show d-2+1=d-1 by omega,show d-2+3=d+1 by omega]
  rw [expr]
  simp only [derivative_mul,derivative_sub,derivative_one,derivative_C,zero_mul,zero_add,
    derivative_X_pow,derivative_X]
  norm_num
  simp only [C_ofNat]
  ring

theorem base_action_neg {d : ℕ} (hd : 2≤d) {c z : ℝ} (cp : 0<c) (zp : 1<z) :
    let g := (crestPoly d c).derivative.divX
    radialVariation g (baseDirection d) z-radialVariation g (baseDirection d) 1<0 := by
  let g := (crestPoly d c).derivative.divX
  let f := g*(baseDirection d).derivative-g.derivative*baseDirection d
  have val (x : ℝ) (hx : 1<x) : 0<(-f).eval x := by
    have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
    have xp := zero_lt_one.trans hx
    have delta := sub_pos.mpr (one_lt_pow₀ hx (by decide : 2≠0))
    rw [show f=_ from base_wronskian hd c,neg_neg]
    simp only [eval_add,eval_mul,eval_sub,eval_C,eval_one,eval_pow,eval_X]
    positivity
  have pos := intervalIntegral.integral_pos zp (-f).continuous.continuousOn (fun x hx => (val x hx.1).le)
    ⟨z,right_mem_Icc.mpr zp.le,val z zp⟩
  simp only [eval_neg,intervalIntegral.integral_neg] at pos
  have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f.continuous.intervalIntegrable 0 1)
    (f.continuous.intervalIntegrable 1 z)
  change (∫ x in (0:ℝ)..z, f.eval x)-(∫ x in (0:ℝ)..1, f.eval x)<0
  linarith only [split,pos]

theorem calibrated_center_coefficients {P : ℝ[X]} {d : ℕ} (hd : 2≤d) (cp : 0<P.leadingCoeff)
    {z : ℝ} (zp : 1<z) : ∃ κ>0,
      (calibratedControls P d z 0 0 0).2.1= -(P.coeff (d-1))*(1+κ) ∧
      (calibratedControls P d z 0 0 0).2.2=P.coeff (d-1)*κ := by
  let g := (crestPoly d P.leadingCoeff).derivative.divX
  let B := radialVariation g (baseDirection d) z-radialVariation g (baseDirection d) 1
  let Y := radialVariation g (tangent d) z-radialVariation g (tangent d) 1
  let χ := P.coeff (d-1)
  have Bn : B<0 := base_action_neg hd cp zp
  have Yp : 0<Y := tangent_action_pos hd cp zp
  have eq : oddJet P d (0,-χ,0)=C χ*baseDirection d := by
    simp only [oddJet,baseDirection,map_neg,map_zero,zero_mul,add_zero,χ]; ring
  have seed : actionCoefficient P d (0,-χ,0) z=χ*B := by
    simp only [actionCoefficient,eq,radialVariation_C_right,B,g]; ring
  let κ := -B/Y
  have kp : 0<κ := div_pos (neg_pos.mpr Bn) Yp
  have v : (calibratedControls P d z 0 0 0).2.2=χ*κ := by
    change (0-actionCoefficient P d (0,-χ,0) z-0*_)/Y=χ*(-B/Y)
    rw [seed]; ring
  have u : (calibratedControls P d z 0 0 0).2.1= -χ*(1+κ) := by
    change -χ+0-(calibratedControls P d z 0 0 0).2.2= -χ*(1+κ)
    rw [v]; ring
  exact ⟨κ,kp,u,v⟩

theorem small_calibrated_support {P : ℝ[X]} {d : ℕ} (hd : 2≤d) (cp : 0<P.leadingCoeff)
    (next : P.coeff (d-1)≠0) {z : ℝ} (zp : 1<z) :
    ∃ r>0, ∀ q a b : ℝ, a∈Ioo (-r) r → b∈Ioo (-r) r →
      (calibratedControls P d z q a b).2.1≠0 ∧ (calibratedControls P d z q a b).2.2≠0 := by
  obtain ⟨κ,kp,u,v⟩ := calibrated_center_coefficients hd cp zp
  let c := fun t : ℝ × ℝ => (calibratedControls P d z 0 t.1 t.2).2
  have cont : Continuous c := by dsimp only [c,calibratedControls]; fun_prop
  have un : (c (0,0)).1≠0 := u ▸ mul_ne_zero (neg_ne_zero.mpr next) (by linarith only [kp])
  have vn : (c (0,0)).2≠0 := v ▸ mul_ne_zero next kp.ne'
  have near := ((continuous_fst.comp cont).continuousAt.eventually_ne un).and
    ((continuous_snd.comp cont).continuousAt.eventually_ne vn)
  obtain ⟨r,rp,all⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨r,rp,fun q a b ha hb => all (y := (a,b)) ?_⟩
  simpa only [Prod.dist_eq,Real.dist_eq,sub_zero] using max_lt (abs_lt.mpr ha) (abs_lt.mpr hb)

theorem extension_support {P : ℝ[X]} {d : ℕ} (hd : 0<d) (deg : P.natDegree≤d) {c R u v : ℝ}
    (cp : 0<c) (rp : 0<R) (un : u≠0) (vn : v≠0) :
    (extension P d c R u v).support=P.support∪{d+1,d+3,d+8} := by
  classical
  have adjoin (A : ℝ[X]) (k : ℕ) (high : A.natDegree<k) (t : ℝ) (nz : t≠0) :
      (A+C t*X^k).support=A.support∪{k} := by
    have one : (C t*X^k).support={k} := by rw [C_mul_X_pow_eq_monomial,support_monomial _ nz]
    have dis : Disjoint A.support (C t*X^k).support := by
      rw [one,Finset.disjoint_singleton_right]
      exact fun mem => high.not_ge (le_natDegree_of_mem_supp _ mem)
    rw [support_add_separated dis,one]
  let A := P+C (u/R^2)*X^(d+1)
  let B := A+C (v/R^4)*X^(d+3)
  have da : A.natDegree≤d+1 := natDegree_add_le_of_degree_le (by omega) (natDegree_C_mul_X_pow_le ..)
  have db : B.natDegree≤d+3 := natDegree_add_le_of_degree_le (by omega) (natDegree_C_mul_X_pow_le ..)
  have sa := adjoin P (d+1) (by omega) (u/R^2) (div_ne_zero un (pow_ne_zero _ rp.ne'))
  have sb := adjoin A (d+3) (by omega) (v/R^4) (div_ne_zero vn (pow_ne_zero _ rp.ne'))
  have last : 0<c*((d:ℝ)/(d+8:ℝ))/R^8 := by positivity
  have sc := adjoin B (d+8) (by omega) _ (neg_ne_zero.mpr last.ne')
  change (B-C (c*((d:ℝ)/(d+8:ℝ))/R^8)*X^(d+8)).support=_
  rw [sub_eq_add_neg,← neg_mul,← map_neg,sc,show B.support=_ from sb,show A.support=_ from sa]
  ext k
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

end SparseLienard.R48Fold
