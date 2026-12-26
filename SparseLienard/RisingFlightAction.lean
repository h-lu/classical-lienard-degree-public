module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ReferenceTurnAction

public section

/-! Total physical divergence at a rising turn. A bound on all backward
drops accounts for small nonmonotone pieces of the polynomial near the axis. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
set_option maxHeartbeats 700000
attribute [local irreducible] field lowerHit turnRadius

private theorem envelope_action_error (q g p : ℝ[X]) {z δ : ℝ} (zp : 0≤z)
    (same : p.eval z=q.eval z) (small : ∀ x∈Icc 0 z, |p.eval x-suffixMin q.eval z x|≤δ) :
    |inwardAction q.eval g z-(∫ x in (0:ℝ)..z, p.derivative.eval x*g.eval x)|≤
      δ*(|g.eval 0|+∫ x in (0:ℝ)..z, |g.derivative.eval x|) := by
  let a := fun x => p.eval x-suffixMin q.eval z x
  have qc : ContDiff ℝ 1 q.eval := by simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) q 1)
  obtain ⟨k,lip⟩ := qc.contDiffOn.exists_lipschitzOnWith (s := Icc 0 z) one_ne_zero (convex_Icc _ _) isCompact_Icc
  have mc := (suffixMin_lipschitz lip).continuousOn
  have ac : ContinuousOn a (Icc 0 z) := p.continuous.continuousOn.sub mc
  have val := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := z)
    (fun x _ => (p*g).hasDerivAt x) ((p*g).derivative.continuous.intervalIntegrable _ _)
  simp only [derivative_mul,eval_add,eval_mul] at val
  rw [intervalIntegral.integral_add (f := fun x => p.derivative.eval x*g.eval x) (g := fun x => p.eval x*g.derivative.eval x) ((p.derivative.continuous.mul g.continuous).intervalIntegrable _ _)
    ((p.continuous.mul g.derivative.continuous).intervalIntegrable _ _)] at val
  have combine : (∫ x in (0:ℝ)..z, a x*g.derivative.eval x)=(∫ x in (0:ℝ)..z, p.eval x*g.derivative.eval x)-
      ∫ x in (0:ℝ)..z, suffixMin q.eval z x*g.derivative.eval x := by
    simp only [a,sub_mul]
    exact intervalIntegral.integral_sub ((p.continuous.mul g.derivative.continuous).intervalIntegrable _ _)
      ((mc.mul g.derivative.continuous.continuousOn).intervalIntegrable_of_Icc zp)
  have exactError : inwardAction q.eval g z-(∫ x in (0:ℝ)..z, p.derivative.eval x*g.eval x)=
      a 0*g.eval 0+∫ x in (0:ℝ)..z, a x*g.derivative.eval x := by
    rw [inwardAction,← same,combine]; dsimp only [a]; linarith only [val]
  have size : |∫ x in (0:ℝ)..z, a x*g.derivative.eval x|≤δ*(∫ x in (0:ℝ)..z, |g.derivative.eval x|) := by
    apply (intervalIntegral.abs_integral_le_integral_abs zp).trans
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zp ((ac.mul g.derivative.continuous.continuousOn).abs.intervalIntegrable_of_Icc zp)
      ((continuous_const.mul g.derivative.continuous.abs).intervalIntegrable _ _)
    intro x hx
    change |a x*g.derivative.eval x|≤δ*|g.derivative.eval x|
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (small x hx) (abs_nonneg _)
  rw [exactError,mul_add]
  apply (abs_add_le ..).trans
  rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_right (small 0 (left_mem_Icc.mpr zp)) (abs_nonneg _)) size

theorem HalfFlight.rising_turn_action {P Q : ℝ[X]} {ε σ h b C δ L : ℝ}
    (F : HalfFlight (field P ε) σ h b) (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (coord : ∀ x, Q.eval x=P.eval (σ*x)) (slope : ∀ x, x*Q.derivative.divX.eval x=σ*P.derivative.eval (σ*x))
    (factor : ∀ x, Q.derivative.eval x=x*Q.derivative.divX.eval x)
    (cut : turnRadius P ε σ h≤C)
    (drop : ∀ x∈Icc 0 C, ∀ y∈Icc x C, Q.eval x-Q.eval y≤δ)
    (variation : ∀ x∈Icc 0 C, |Q.derivative.divX.eval 0|+
      (∫ u in (0:ℝ)..x, |Q.derivative.divX.derivative.eval u|)≤L) :
    let z := turnRadius P ε σ h
    let g := Q.derivative.divX
    |h-Q.eval z|≤Real.sqrt ε*C+δ ∧ |ε*sideAction F-slopeIntegral g g 0 z|≤2*(Real.sqrt ε*C+δ)*L := by
  let z := turnRadius P ε σ h
  let g := Q.derivative.divX
  obtain ⟨t,inside,tr,_⟩ := F.unique_turn zero ep
  have turn := sub_eq_zero.mp tr
  have rad : σ*F.path t 0=z := (F.turnRadius_eq ep unit zero inside turn).symm
  have zp : 0<z := rad ▸ F.side t inside
  have qc : (fun x => P.eval (σ*x))=Q.eval := funext fun x => (coord x).symm
  obtain ⟨x,hx,peak,positive,near⟩ := F.prefix_max_at_launch ep unit zero inside turn
  rw [rad] at hx peak near
  simp only [← coord] at peak positive near
  have nn : 0≤δ := by simpa only [sub_self] using drop z ⟨zp.le,cut⟩ z ⟨le_rfl,cut⟩
  have step := drop x ⟨hx.1,hx.2.trans cut⟩ z ⟨hx.2,cut⟩
  have endpoint := peak z (right_mem_Icc.mpr zp.le)
  have growth := mul_le_mul_of_nonneg_left cut (Real.sqrt_nonneg ε)
  refine ⟨by rw [abs_of_nonneg (by linarith only [endpoint,positive] : 0≤h-Q.eval z)]; linarith only [step,near,growth],?_⟩
  let V := |g.eval 0|+∫ u in (0:ℝ)..z, |g.derivative.eval u|
  have Vn : 0≤V := add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg zp.le (fun _ _ => abs_nonneg _))
  have Vb : V≤L := variation z ⟨zp.le,cut⟩
  have core := envelope_action_error Q g Q zp.le rfl (by
    intro x hx
    obtain ⟨v,hv,eq,least⟩ := suffixMin_attained hx.2 Q.continuous.continuousOn
    rw [← eq,abs_of_nonneg (sub_nonneg.mpr (least x (left_mem_Icc.mpr hx.2)))]
    exact drop x ⟨hx.1,hx.2.trans cut⟩ v ⟨hv.1,hv.2.trans cut⟩)
  have top := envelope_action_error (-Q) (-g) (Polynomial.C (-Q.eval z)) zp.le (by simp) (by
    intro x hx
    obtain ⟨v,hv,eq,least⟩ := suffixMin_attained hx.2 (-Q).continuous.continuousOn
    rw [← eq,abs_of_nonneg (sub_nonneg.mpr (by simpa using least z (right_mem_Icc.mpr hx.2)))]
    simpa only [eval_C,eval_neg,neg_sub_neg] using drop v ⟨hx.1.trans hv.1,hv.2.trans cut⟩ z ⟨hv.2,cut⟩)
  have toInt : (∫ x in (0:ℝ)..z, Q.derivative.eval x*g.eval x)=slopeIntegral g g 0 z := by
    apply intervalIntegral.integral_congr; intro x _; exact congrArg (· *g.eval x) (factor x)
  rw [toInt] at core
  simp only [derivative_C,eval_zero,zero_mul,intervalIntegral.integral_zero,sub_zero,derivative_neg,eval_neg,abs_neg] at top
  have go := F.outward_action_error ep unit zero inside turn slope
  have back := F.inward_action_error ep unit zero inside turn slope
  dsimp only at go back
  rw [qc,rad] at go back
  change |outwardAction Q.eval g z|≤δ*V at top
  let f := fun v => σ*P.derivative.eval (F.path v 0)
  have cont : ContinuousOn f (Icc 0 F.time) := continuousOn_const.mul (P.derivative.continuous.comp_continuousOn
    ((continuous_apply 0).comp_continuousOn F.solves.continuousOn))
  have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((cont.mono (Icc_subset_Icc_right inside.2.le)).intervalIntegrable_of_Icc inside.1.le)
    ((cont.mono (Icc_subset_Icc_left inside.1.le)).intervalIntegrable_of_Icc inside.2.le)
  have budget := mul_le_mul_of_nonneg_right (add_le_add_right growth δ) Vn
  have cap := mul_le_mul_of_nonneg_left Vb (add_nonneg (growth.trans' (mul_nonneg (Real.sqrt_nonneg _) zp.le)) nn)
  change |ε*(∫ v in (0:ℝ)..F.time,f v)-slopeIntegral g g 0 z|≤_
  rw [← split,mul_add]
  change |-ε*(∫ v in (0:ℝ)..t,f v)-outwardAction Q.eval g z|≤Real.sqrt ε*z*V at go
  change |ε*(∫ v in t..F.time,f v)-inwardAction Q.eval g z|≤Real.sqrt ε*z*V at back
  change |inwardAction Q.eval g z-slopeIntegral g g 0 z|≤δ*V at core
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp go).1,(abs_le.mp go).2,(abs_le.mp back).1,(abs_le.mp back).2,
    (abs_le.mp top).1,(abs_le.mp top).2,(abs_le.mp core).1,(abs_le.mp core).2,budget,cap]

end SparseLienard
