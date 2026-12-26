module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CompactUpperGap
public import SparseLienard.OrdinaryLaunchCap

public section

/-! The compact upper-hit Laplace formula on the descent of a crest.
The action minimum is attained at the earlier of the two actual turns. -/
noncomputable section
namespace SparseLienard
open Set Polynomial MeasureTheory
open scoped NNReal
set_option maxHeartbeats 540000
attribute [local irreducible] turnPotential field outwardAction

theorem HalfFlight.upper_eq_of_lower {P : ℝ[X]} {ε σ h k b : ℝ}
    (H : HalfFlight (field P ε) σ h b) (K : HalfFlight (field P ε) σ k b) : h=k := by
  obtain ⟨A,_⟩ := H.exists_flip
  obtain ⟨B,_⟩ := K.exists_flip
  exact neg_inj.mp (A.unique_hit B).2

/-- A finite outer barrier bounds the turn from above. The loss in the
initial climb gives the lower bound from a strict launch buffer. -/
theorem HalfFlight.turn_radius_bounds {P : ℝ[X]} {ε σ h b r R M : ℝ}
    (H : HalfFlight (field P ε) σ h b) (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (rp : 0<R) (barrier : h<P.eval (σ*R)) (early : ∀ x∈Icc 0 r, P.eval (σ*x)≤M)
    (room : M+Real.sqrt ε*r<h) :
    r<Real.sqrt (2*turnPotential P ε σ h) ∧ Real.sqrt (2*turnPotential P ε σ h)≤R := by
  obtain ⟨t,ti,tr,_⟩ := H.unique_turn zero ep
  have val := sub_eq_zero.mp tr
  have pos := H.side t ti
  have sqr : (σ*H.path t 0)^2=(H.path t 0)^2 := by rw [mul_pow,sq σ,unit,one_mul]
  rw [H.turnPotential_eq ep zero ti val,show 2*((H.path t 0)^2/2)=(H.path t 0)^2 by ring,← sqr,Real.sqrt_sq pos.le]
  constructor
  · by_contra! before
    obtain ⟨x,loc,_,_,cost⟩ := H.prefix_max_at_launch ep unit zero ti val
    have maxH := early x ⟨loc.1,loc.2.trans before⟩
    linarith only [cost,maxH,room,mul_le_mul_of_nonneg_left before (Real.sqrt_nonneg ε)]
  · by_contra! past
    exact barrier.not_ge (passed_value_le_upper_hit H ep.le unit rp ⟨t,⟨ti.1.le,ti.2.le⟩,past⟩)

private theorem minimum_on_descent (q g : ℝ[X]) {p R a b m : ℝ} (pp : 0≤p) (am : a ≤ m) (mb : m ≤ b)
    (pStart : p≤Real.sqrt (2*a)) (stop : Real.sqrt (2*b)≤R)
    (peak : ∀ x∈Icc 0 p, q.eval x≤q.eval p) (fall : AntitoneOn q.eval (Icc p R))
    (slope : ∀ x, q.derivative.eval x=x*g.eval x)
    (least : outwardAction q.eval g (Real.sqrt (2*m))≤outwardAction q.eval g (Real.sqrt (2*a))) :
    outwardAction q.eval g (Real.sqrt (2*m))=∫ x in p..Real.sqrt (2*a), x*(g.eval x)^2 := by
  let s := Real.sqrt (2*a)
  let t := Real.sqrt (2*m)
  have st : s≤t := Real.sqrt_le_sqrt (by linarith only [am])
  have tR : t≤R := (Real.sqrt_le_sqrt (by linarith only [mb] : 2*m≤2*b)).trans stop
  have evalS := outwardAction_after_crest q g pp pStart peak (fall.mono (Icc_subset_Icc_right (st.trans tR))) slope
  have evalT := outwardAction_after_crest q g pp (pStart.trans st) peak (fall.mono (Icc_subset_Icc_right tR)) slope
  have cont : Continuous (fun x : ℝ => x*(g.eval x)^2) := continuous_id.mul (g.continuous.pow 2)
  have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (cont.intervalIntegrable p s) (cont.intervalIntegrable s t)
  have pos := intervalIntegral.integral_nonneg (μ := volume) (f := fun x => x*(g.eval x)^2) st
    (fun x hx => mul_nonneg ((pp.trans pStart).trans hx.1) (sq_nonneg _))
  rw [evalT,evalS] at least
  rw [evalT]
  exact le_antisymm least (by dsimp only [s,t] at split pos; linarith only [split,pos])

/-- The earlier turn lies on a descent from the dominating crest. With
an interval of at least ε in turning potential, the gap of the squared
physical upper hits has an explicit logarithmic error on the common cut. -/
theorem crest_descent_upper_gap {P g : ℝ[X]} {ε σ h k b c p R : ℝ}
    (H : HalfFlight (field P ε) σ h b) (K : HalfFlight (field P ε) σ k c)
    (dvd : X^2∣P) (ep : 0<ε) (unit : σ*σ=1) (cb : c<b) (pp : 0≤p) (rp : 0<R)
    (barrier : P.eval (σ*R)<c) (slope : ∀ x, x*g.eval x=σ*P.derivative.eval (σ*x))
    (L : ℝ≥0) (bound : ∀ x∈Icc 0 R, |g.eval x|≤L)
    (var : ∀ x∈Icc 0 R, |g.eval 0|+(∫ r in (0:ℝ)..x, |g.derivative.eval r|)≤L)
    (peak : ∀ x∈Icc 0 p, P.eval (σ*x)≤P.eval (σ*p))
    (fall : AntitoneOn (fun x => P.eval (σ*x)) (Icc p R))
    (pStart : p≤Real.sqrt (2*turnPotential P ε σ h))
    (length : ε≤turnPotential P ε σ k-turnPotential P ε σ h) :
    h<k ∧ |-ε*Real.log ((k^2-h^2)/2)-(∫ x in p..Real.sqrt (2*turnPotential P ε σ h), x*(g.eval x)^2)|≤
      Real.sqrt ε*R*L+2*(L:ℝ)^2*ε+ε*(|Real.log ε|+Real.log (max 1 (R^2/2)))+ε*|Real.log ε| := by
  have zero := ((double_zero_iff P).mp dvd).1
  have tH := H.reflected_turnPotential ep zero
  have tK := K.reflected_turnPotential ep zero
  have before : -b< -c := neg_lt_neg cb
  obtain ⟨u,v,lt,⟨A⟩,⟨B⟩,m,loc,least,rate⟩ := compact_upper_log_rate dvd ep unit (neg_pos.mpr H.lower_neg) before rp
    (by simpa only [neg_neg] using barrier) slope L bound var (by rwa [tH,tK])
  simp only [neg_neg] at A B
  obtain rfl := H.upper_eq_of_lower A
  obtain rfl := K.upper_eq_of_lower B
  let q := P.comp (C σ*X)
  have qv (x : ℝ) : q.eval x=P.eval (σ*x) := by simp [q,eval_comp]
  have qd (x : ℝ) : q.derivative.eval x=x*g.eval x := by
    change (P.comp (C σ*X)).derivative.eval x=_
    rw [derivative_comp P (C σ*X),slope]
    simp only [derivative_mul,derivative_C,zero_mul,derivative_X,mul_one,zero_add,eval_mul,eval_C,eval_comp,eval_X]
  have qeq : q.eval=(fun x => P.eval (σ*x)) := funext qv
  obtain ⟨F,_,_⟩ := K.exists_flip
  obtain ⟨t,ts,turn,_⟩ := F.unique_turn (by simp [zero]) ep
  have pos := F.side t ts
  have rad : σ*F.path t 0≤R := by
    by_contra! past
    have val := passed_value_le_upper_hit F ep.le unit rp ⟨t,⟨ts.1.le,ts.2.le⟩,past⟩
    rw [eval_neg] at val; linarith only [barrier,val]
  have stop : Real.sqrt (2*turnPotential P ε σ k)≤R := by
    rw [← tK,F.turnPotential_eq ep (by simp [zero]) ts (sub_eq_zero.mp turn)]
    have sqr : (σ*F.path t 0)^2=(F.path t 0)^2 := by rw [mul_pow,sq σ,unit,one_mul]
    rw [show 2*((F.path t 0)^2/2)=(F.path t 0)^2 by ring,← sqr,Real.sqrt_sq pos.le]
    exact rad
  have minimum := minimum_on_descent q g pp loc.1 loc.2 pStart stop (by simpa only [qv] using peak)
    (by rwa [qeq]) qd (by rw [qeq]; exact least _ (left_mem_Icc.mpr (loc.1.trans loc.2)))
  rw [qeq] at minimum
  dsimp only at rate
  rw [minimum] at rate
  let gap := (k^2-h^2)/2
  have gp : 0<gap := div_pos (sub_pos.mpr (pow_lt_pow_left₀ lt H.upper_pos.le (by decide : (2:ℕ)≠0))) (by norm_num)
  have log : Real.log gap=Real.log ((k^2-h^2)/(2*ε))+Real.log ε := by
    rw [← div_div]
    change Real.log gap=Real.log (gap/ε)+Real.log ε
    rw [Real.log_div gp.ne' ep.ne',sub_add_cancel]
  refine ⟨lt,?_⟩
  change |-ε*Real.log gap-_|≤_
  rw [log,show ∀ a b A : ℝ, -ε*(a+b)-A=(-ε*a-A)+(-ε*b) by intros; ring]
  exact (abs_add_le ..).trans (add_le_add rate (by rw [abs_mul,abs_neg,abs_of_pos ep]))

end SparseLienard
