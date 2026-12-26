module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.DescendingMark
public import SparseLienard.CompactUpperGap
public import SparseLienard.CompactCrestGeometry
public import SparseLienard.MovingDescentAction

@[expose] public section

/-! The total physical divergence integral for a flight with a prescribed
negative lower hit beyond a regular crest. The inward envelope is constant
when the prefix lies strictly above the terminal layer. -/
noncomputable section
namespace SparseLienard
open Set Polynomial MeasureTheory
set_option maxHeartbeats 700000

def sideAction {P : ℝ[X]} {ε σ h b : ℝ} (F : HalfFlight (field P ε) σ h b) : ℝ :=
  ∫ t in (0:ℝ)..F.time, σ*P.derivative.eval (F.path t 0)

theorem HalfFlight.reference_turn_action {P Q : ℝ[X]} {ε σ h H l C L : ℝ}
    (F : HalfFlight (field P ε) σ h (-H)) (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (G : RegularCrest Q l C) (coord : ∀ x, Q.eval x=P.eval (σ*x))
    (slope : ∀ x, x*Q.derivative.divX.eval x=σ*P.derivative.eval (σ*x))
    (factor : ∀ x, Q.derivative.eval x=x*Q.derivative.divX.eval x)
    (past : l≤turnRadius P ε σ h) (cut : turnRadius P ε σ h≤C)
    (early : ∀ x∈Icc 0 l, -H+Real.sqrt ε*C<Q.eval x)
    (variation : ∀ x∈Icc 0 C, |Q.derivative.divX.eval 0|+
      (∫ u in (0:ℝ)..x, |Q.derivative.divX.derivative.eval u|)≤L) :
    let z := turnRadius P ε σ h
    let g := Q.derivative.divX
    |Q.eval z+H|≤Real.sqrt ε*C ∧
      |-ε*sideAction F-slopeIntegral g g G.radius z|≤2*Real.sqrt ε*C*L := by
  let z := turnRadius P ε σ h
  let g := Q.derivative.divX
  obtain ⟨t,inside,tr,_⟩ := F.unique_turn zero ep
  have turn := sub_eq_zero.mp tr
  have rad : σ*F.path t 0=z := (F.turnRadius_eq ep unit zero inside turn).symm
  have zp : 0<z := rad ▸ F.side t inside
  have qc : (fun x => P.eval (σ*x))=Q.eval := funext (fun x => (coord x).symm)
  obtain ⟨x,loc,minimal,sgn,bound⟩ := F.inward_suffix ep unit zero inside turn (right_mem_Icc.mpr inside.2.le)
  simp only [F.finish,axis_x,axis_y,mul_zero,zero_pow (by decide : 2≠0),sub_zero,sub_neg_eq_add,rad,← coord] at loc minimal sgn bound
  have drop : Q.eval x+H≤Real.sqrt ε*C := by
    have aux : Q.eval x+H≤Real.sqrt ε*z := by
      apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity : 0≤Real.sqrt ε*z)
      rwa [mul_pow,Real.sq_sqrt ep.le]
    exact aux.trans (mul_le_mul_of_nonneg_left cut (Real.sqrt_nonneg ε))
  have later : l<x := lt_of_not_ge fun bad => by linarith only [early x ⟨loc.1,bad⟩,drop]
  have minval := G.strictAntiOn.antitoneOn ⟨G.before.le.trans later.le,loc.2.trans cut⟩
    ⟨G.before.le.trans past,cut⟩ loc.2
  have eq : Q.eval z=Q.eval x := le_antisymm minval (minimal z (right_mem_Icc.mpr zp.le))
  have minAct := inwardAction_at_minimum Q g zp.le (fun v hv => eq ▸ minimal v hv)
  have maxAct := outwardAction_after_crest Q g G.pos.le (G.before.le.trans past)
    (fun x hx => G.maximum x ⟨hx.1,hx.2.trans ((G.before.le.trans past).trans cut)⟩)
    (G.strictAntiOn.antitoneOn.mono (Icc_subset_Icc_right cut)) factor
  have cost : (∫ x in G.radius..z,x*(g.eval x)^2)=slopeIntegral g g G.radius z := by
    apply intervalIntegral.integral_congr; intro x _; dsimp; ring
  have go := F.outward_action_error ep unit zero inside turn slope
  have back := F.inward_action_error ep unit zero inside turn slope
  dsimp only at go back
  rw [qc,rad,maxAct,cost] at go
  rw [qc,rad,minAct,sub_zero] at back
  let f := fun v => σ*P.derivative.eval (F.path v 0)
  have cont : ContinuousOn f (Icc 0 F.time) := continuousOn_const.mul (P.derivative.continuous.comp_continuousOn
    ((continuous_apply 0).comp_continuousOn F.solves.continuousOn))
  have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((cont.mono (Icc_subset_Icc_right inside.2.le)).intervalIntegrable_of_Icc inside.1.le)
    ((cont.mono (Icc_subset_Icc_left inside.1.le)).intervalIntegrable_of_Icc inside.2.le)
  have var := variation z ⟨zp.le,cut⟩
  have V0 : 0≤L := (add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg zp.le (fun _ _ => abs_nonneg _))).trans var
  have budget := (mul_le_mul_of_nonneg_left var (mul_nonneg (Real.sqrt_nonneg ε) zp.le)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cut (Real.sqrt_nonneg ε)) V0)
  refine ⟨by rw [eq,abs_of_nonneg sgn]; exact drop,?_⟩
  change |-ε*(∫ v in (0:ℝ)..F.time,f v)-slopeIntegral g g G.radius z|≤_
  rw [← split,mul_add]
  have g₁ := abs_le.mp (go.trans budget)
  have g₂ := abs_le.mp (back.trans budget)
  change -_≤ -ε*(∫ v in (0:ℝ)..t,f v)-slopeIntegral g g G.radius z ∧ _ at g₁
  change -_≤ ε*(∫ v in t..F.time,f v) ∧ _ at g₂
  apply abs_le.mpr
  constructor <;> linarith only [g₁.1,g₁.2,g₂.1,g₂.2]

end SparseLienard
