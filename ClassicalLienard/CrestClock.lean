module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.FiniteClock
public import ClassicalLienard.InwardWeight

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Polynomial SparseLienard MeasureTheory

/-- Reflected flights that pass a trough at 2d have a bounded final
clock even if their polynomial has a linear germ. -/
theorem reflected_clock_bound {P : ℝ[X]} {ε σ h b τ d δ : ℝ}
    (F : HalfFlight (field P ε) σ h b) (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (tm : τ∈Ioo 0 F.time) (turn : F.path τ 1=P.eval (F.path τ 0))
    (dp : 0<d) (coverage : 2*d<σ*F.path τ 0) (gap : 0<δ)
    (trough : ∀ x∈Icc 0 d, P.eval (σ*(2*d))+δ≤P.eval (σ*x)) :
    ε*(F.time-τ)≤(h-b)/d+d*(ε/δ) := by
  obtain ⟨y,G,_,budget⟩ := inward_clock_split F ep unit zero tm turn dp coverage
  let q := fun x => P.eval (σ*x)
  have full : 0≤2*d := by linarith only [dp]
  have sub : Icc 0 d⊆Icc 0 (2*d) := Icc_subset_Icc_right (by linarith)
  have last := G.below (2*d) (right_mem_Icc.mpr full)
  have floor (x : ℝ) (hx : x∈Icc 0 d) : δ≤q x-y x := by
    have small := G.monotoneOn ep.le le_rfl (sub hx) (right_mem_Icc.mpr full) (sub hx).2
    dsimp only [q]; linarith only [last,small,trough x hx]
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  have cont : ContinuousOn (fun x => ε/(q x-y x)) (Icc 0 d) :=
    continuousOn_const.div (qc.continuousOn.sub (G.continuous.mono sub)) (fun x hx => (gap.trans_le (floor x hx)).ne')
  have val := intervalIntegral.integral_mono_on (μ:=volume) dp.le (cont.intervalIntegrable_of_Icc dp.le) (g:=fun _ : ℝ => ε/δ)
    intervalIntegrable_const (fun x hx => div_le_div_of_nonneg_left ep.le gap (floor x hx))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at val
  exact budget.trans (add_le_add le_rfl val)

/-- A regular polynomial weight handles the nonconstant part of the
divergence. The error from the actual linear coefficient is its absolute
value times a uniformly bounded scaled flight duration. -/
theorem reflected_divergence_error {P Q : ℝ[X]} {ε σ h b τ d δ : ℝ}
    (F : HalfFlight (field P ε) σ h b) (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (profile : ∀ x, Q.eval x=P.eval (σ*x)) (tm : τ∈Ioo 0 F.time) (turn : F.path τ 1=P.eval (F.path τ 0))
    (dp : 0<d) (coverage : 2*d<σ*F.path τ 0) (gap : 0<δ) (trough : ∀ x∈Icc 0 d, Q.eval (2*d)+δ≤Q.eval x) :
    let r := σ*F.path τ 0
    let g := Q.derivative.divX
    |ε*(∫ t in τ..F.time, σ*P.derivative.eval (F.path t 0))-inwardAction Q.eval g r| ≤
      Real.sqrt ε*r*(|g.eval 0|+∫ x in (0:ℝ)..r, |g.derivative.eval x|)+
        |Q.derivative.eval 0| *((h-b)/d+d*(ε/δ)) := by
  intro r g
  let c := Q.derivative.eval 0
  let regular := fun t => (σ*F.path t 0)*g.eval (σ*F.path t 0)
  have slope (x : ℝ) : Q.derivative.eval x=σ*P.derivative.eval (σ*x) := by
    have jet := Q.hasDerivAt x
    rw [funext profile] at jet
    convert! jet.unique ((P.hasDerivAt _).comp x ((hasDerivAt_id x).const_mul σ)) using 1
    simp; ring
  have decomp (t : ℝ) : σ*P.derivative.eval (F.path t 0)=regular t+c := by
    have eq := congrArg (eval (σ*F.path t 0)) Q.derivative.X_mul_divX_add
    simp only [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero] at eq
    rw [slope (σ*F.path t 0),← mul_assoc,unit,one_mul] at eq
    exact eq.symm
  have clock := reflected_clock_bound F ep unit zero tm turn dp coverage gap (by simpa only [← profile] using trough)
  have absClock : |ε*((F.time-τ)*c)|≤ |c| *((h-b)/d+d*(ε/δ)) := by
    rw [show ε*((F.time-τ)*c)=c*(ε*(F.time-τ)) by ring,abs_mul,abs_of_nonneg (mul_nonneg ep.le (sub_nonneg.mpr tm.2.le))]
    exact mul_le_mul_of_nonneg_left clock (abs_nonneg c)
  have st := inward_weight_error g F ep unit zero tm turn
  rw [← funext profile] at st
  have rc : ContinuousOn regular (Icc τ F.time) := by
    have xc := continuousOn_const (c:=σ) |>.mul ((continuous_apply 0).comp_continuousOn
      (F.solves.continuousOn.mono (Icc_subset_Icc_left tm.1.le : Icc τ F.time⊆Icc 0 F.time)))
    exact xc.mul (g.continuous.comp_continuousOn xc)
  simp_rw [decomp]
  rw [intervalIntegral.integral_add (rc.intervalIntegrable_of_Icc tm.2.le) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,mul_add,show ε*(∫ t in τ..F.time, regular t)+ε*((F.time-τ)*c)-inwardAction Q.eval g r=
      (ε*(∫ t in τ..F.time, regular t)-inwardAction Q.eval g r)+ε*((F.time-τ)*c) by ring]
  exact (abs_add_le ..).trans (add_le_add st absClock)

end ClassicalLienard.Cap
