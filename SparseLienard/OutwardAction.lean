module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SuffixAction
public import SparseLienard.Envelope

@[expose] public section

/-! Finite outgoing divergence and the upper running-envelope action.
Reflection of the ordinate and reversal of time turn this into the
inward estimate on the very same physical trajectory. -/
noncomputable section
namespace SparseLienard
open Set Polynomial MeasureTheory

/-- Both the upper running envelope and its weight change sign under
reflection of the ordinate. -/
def outwardAction (q : ℝ → ℝ) (g : ℝ[X]) (r : ℝ) := inwardAction (fun x => -q x) (-g) r

theorem HalfFlight.outward_action_error {P g : ℝ[X]} {ε σ h b t : ℝ}
    (H : HalfFlight (field P ε) σ h b) (he : 0<ε) (unit : σ*σ=1) (p0 : P.eval 0=0)
    (ht : t∈Ioo 0 H.time) (turn : H.path t 1=P.eval (H.path t 0))
    (slope : ∀ x, x*g.eval x=σ*P.derivative.eval (σ*x)) :
    let r := σ*H.path t 0
    |-ε*(∫ s in (0:ℝ)..t, σ*P.derivative.eval (H.path s 0))-outwardAction (fun x => P.eval (σ*x)) g r| ≤
      Real.sqrt ε*r*(|g.eval 0|+(∫ x in (0:ℝ)..r, |g.derivative.eval x|)) := by
  obtain ⟨G,time,x,y⟩ := H.exists_flip_coordinates
  have tm : H.time-t∈Ioo 0 G.time := ⟨sub_pos.mpr ht.2,time ▸ sub_lt_self _ ht.1⟩
  have atTurn : G.path (H.time-t) 1=(-P).eval (G.path (H.time-t) 0) := by
    rw [x,y,sub_sub_cancel,eval_neg,turn]
  have reflect := G.inward_action_error (g := -g) he unit (by simp [p0]) tm atTurn
    (fun u => by simp [slope u])
  have rev : (∫ s in H.time-t..G.time, σ*(-P).derivative.eval (G.path s 0)) =
      -(∫ s in (0:ℝ)..t, σ*P.derivative.eval (H.path s 0)) := by
    simp only [time,x,derivative_neg,eval_neg,mul_neg,intervalIntegral.integral_neg]
    have eq := intervalIntegral.integral_comp_sub_left (fun s => σ*P.derivative.eval (H.path s 0))
      (a := H.time-t) (b := H.time) H.time
    simpa only [sub_self,sub_sub_cancel] using congrArg Neg.neg eq
  dsimp only at reflect
  rw [rev] at reflect
  simpa only [x,sub_sub_cancel,derivative_neg,eval_neg,abs_neg,outwardAction,mul_neg,neg_mul] using reflect

end SparseLienard
