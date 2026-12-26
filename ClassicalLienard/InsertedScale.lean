module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.RetainedScale

@[expose] public section

noncomputable section
namespace ClassicalLienard.Well
open Set Filter Polynomial SparseLienard
open scoped Topology

def modelPoly (m : ℕ) (s : ℝ) : ℝ[X] := X^m*(1+C s*X+X^2)

@[simp] theorem modelPoly_eval (m : ℕ) (s x : ℝ) : (modelPoly m s).eval x=model m s x := by
  simp [modelPoly,model]

theorem modelPoly_growth {m : ℕ} (hm : 0 < m) {a s : ℝ} (ap : 0<a) (small : a<2) (side : s=a ∨ s= -a) :
    Tendsto (modelPoly m s).eval atTop atTop := by
  have dp : 0<1-a/2 := by linarith
  apply tendsto_atTop_mono' atTop _ ((tendsto_pow_atTop (α:=ℝ) hm.ne').const_mul_atTop dp)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [modelPoly_eval]
  have floor := model_floor ap.le hx m side
  exact (le_mul_of_one_le_right (mul_nonneg dp.le (pow_nonneg hx m)) (by nlinarith only [sq_nonneg x] : 1≤1+x^2)).trans floor

/-- On the remote scale, the old degree-m block can have arbitrarily many
folds. At every transverse first crossing of the limiting well, both
physical retained actions divided by (cR^m)²/R² converge. -/
theorem inserted_outer_costs {P : ℝ[X]} {m : ℕ} (degree : P.natDegree=m) (hm : 2 < m)
    (lead : 0<P.leadingCoeff) (zero : P.eval 0=0) {a s Y r : ℝ} (ap : 0<a) (small : a<2)
    (side : s=a ∨ s= -a) (yp : 0<Y) (first : FirstCrossing (modelPoly m s) 1 Y r) :
    let c := P.leadingCoeff
    let H := fun R : ℝ => c*R^m
    let V := fun R => insert P m c s R
    let B := modelPoly m s
    (∀ᶠ R : ℝ in atTop, FirstCrossing (V R) 1 (H R*Y) (firstEntry (V R) (H R*Y))) ∧
    Tendsto (fun R => upperCostAt (V R) (V R).derivative.divX (H R*Y)/((H R)^2/R^2)) atTop
      (𝓝 (upperCostAt B B.derivative.divX Y)) ∧
    Tendsto (fun R => incomingCost (V R) (V R).derivative.divX (H R*Y)/((H R)^2/R^2)) atTop
      (𝓝 (incomingCost B B.derivative.divX Y)) := by
  intro c H V B
  let F := scaleFamily P.eraseLead B m c
  let U := specialize F
  let G := specialize F.derivative.divX
  have mp : 0 < m := by omega
  have deg : P.eraseLead.natDegree < m := by have := P.eraseLead_natDegree_le; omega
  have uz : U 0=B := scaleFamily_zero deg B c
  have gz (t : ℝ) : G t=(U t).derivative.divX := by simp [U,G]
  have bz : B.eval 0=0 := by simp [B,model,zero_pow mp.ne']
  have grow := modelPoly_growth (m:=m) mp ap small side
  have gs : Continuous (fun z : ℝ×ℝ => (G z.1).derivative.eval z.2) := by
    simpa only [G,specialize_derivative] using (specialize_smooth F.derivative.divX.derivative).continuous
  have ds : Continuous (fun z : ℝ×ℝ => (U z.1).derivative.eval z.2) := by
    simpa only [U,specialize_derivative] using (specialize_smooth F.derivative).continuous
  have scale (R : ℝ) (rp : 0<R) (x : ℝ) : (V R).eval (R*x)=H R*(U R⁻¹).eval x := by
    have spec := normalized_eq degree mp lead rp s x
    have hpos := mul_pos lead (pow_pos rp m)
    change (V R).eval (R*x)=H R*(specialize (scaleFamily P.eraseLead B m c) R⁻¹).eval x
    rw [scaleFamily_eval,show B.eval x=model m s x from modelPoly_eval ..]
    change _=H R*normalized P m c s R⁻¹ x
    rw [spec]
    exact (mul_div_cancel₀ _ hpos.ne').symm
  let d := (1-a/2)/2
  have dp : 0<d := by dsimp [d]; linarith
  obtain ⟨K,kp,floor⟩ := insertion_minorant degree mp lead ap small side
  have lower (R : ℝ) (rp : 1≤R) (z : ℝ) (zp : 0≤z) : d*z^m-K/c≤(U R⁻¹).eval z := by
    have pos := zero_lt_one.trans_le rp
    have hpos : 0<H R := mul_pos lead (pow_pos pos m)
    have raw := floor R pos (R*z) (mul_nonneg pos.le zp)
    change c*d*(R*z)^m-K≤(V R).eval (R*z) at raw
    rw [scale R pos,mul_pow] at raw
    have cn : c≠0 := lead.ne'
    have kpow : K≤K*R^m := le_mul_of_one_le_right kp (one_le_pow₀ rp)
    apply (mul_le_mul_iff_right₀ hpos).mp
    change (c*R^m)*(d*z^m-K/c)≤(c*R^m)*(U R⁻¹).eval z
    rw [show (c*R^m)*(d*z^m-K/c)=c*d*(R^m*z^m)-K*R^m by field_simp [cn]]
    exact (sub_le_sub_left kpow _).trans raw
  have bound : Tendsto (fun z : ℝ => d*z^m-K/c) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(K/c))
      ((tendsto_pow_atTop mp.ne').const_mul_atTop dp)
  obtain ⟨S,tail⟩ := eventually_atTop.mp ((bound.eventually_ge_atTop (Y+1)).and
    ((grow.eventually_ge_atTop (Y+1)).and (eventually_ge_atTop (0:ℝ))))
  have valid (R : ℝ) (rp : 1≤R) : (U R⁻¹).eval 0=0 ∧ Tendsto (U R⁻¹).eval atTop atTop ∧ ∀ z≥S, Y+1≤(U R⁻¹).eval z := by
    have pos := zero_lt_one.trans_le rp
    have hpos : 0<H R := mul_pos lead (pow_pos pos m)
    have atAxis := scale R pos 0
    simp only [mul_zero,V,insert_eval,zero,zero_pow mp.ne',zero_mul,add_zero] at atAxis
    refine ⟨(mul_eq_zero.mp atAxis.symm).resolve_left hpos.ne',tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (0:ℝ)).mono (fun z hz => lower R rp z hz)) bound,?_⟩
    exact fun z hz => (tail z hz).1.trans (lower R rp z (tail z hz).2.2)
  have uniform := (eventually_ge_atTop (1:ℝ)).mono valid
  obtain ⟨radii,_,cross,upper,inc⟩ := stable_positive_costs (U:=U) (g:=G) tendsto_inv_atTop_zero yp
    (tail S le_rfl).2.2 zero_lt_one (specialize_smooth F) ds (specialize_smooth F.derivative.divX).continuous gs
    (by rw [uz]; exact first) (by rw [uz]; exact bz) (by rw [uz]; exact grow) (fun z hz => by rw [uz]; exact (tail z hz).2.1) uniform
  have scaled := cross.and uniform
  have eqs : ∀ᶠ R : ℝ in atTop, FirstCrossing (V R) 1 (H R*Y) (firstEntry (V R) (H R*Y)) ∧
      upperCostAt (V R) (V R).derivative.divX (H R*Y)/((H R)^2/R^2)=upperCost (U R⁻¹) (G R⁻¹) (radii R) ∧
      incomingCost (V R) (V R).derivative.divX (H R*Y)/((H R)^2/R^2)=incomingCost (U R⁻¹) (G R⁻¹) Y := by
    filter_upwards [scaled,eventually_gt_atTop (0:ℝ)] with R data rp
    have hpos : 0<H R := mul_pos lead (pow_pos rp m)
    have fac : 0<(H R)^2/R^2 := div_pos (sq_pos_of_pos hpos) (sq_pos_of_pos rp)
    have i := data.1.scale rp hpos (scale R rp)
    have action := positive_costs_dilation rp hpos (scale R rp) data.2.1 data.2.2.1 yp data.1
    refine ⟨i.firstEntry_eq.symm ▸ i,?_,?_⟩
    · rw [action.1,mul_div_cancel_left₀ _ fac.ne',upperCostAt,data.1.firstEntry_eq,gz]
    · rw [action.2,mul_div_cancel_left₀ _ fac.ne',gz]
  rw [gz,uz] at upper inc
  rw [upperCostAt,first.firstEntry_eq]
  exact ⟨eqs.mono (fun _ h => h.1),upper.congr' (eqs.mono (fun _ h => h.2.1.symm)),
    inc.congr' (eqs.mono (fun _ h => h.2.2.symm))⟩

end ClassicalLienard.Well

