module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CompactTurnRate
public import SparseLienard.FiniteFlight
public import SparseLienard.OutwardAction

public section

/-! Compact upper-axis gaps between finite descending reference shots.
Reflecting the ordinate and reversing physical time preserve each turning
radius. A single finite radial barrier constructs the entire strip. -/
noncomputable section
namespace SparseLienard
open Set Polynomial MeasureTheory
open scoped NNReal

/-- The same physical turn has the same potential when shot from the
opposite axis endpoint in the reflected field. -/
theorem HalfFlight.reflected_turnPotential {P : ℝ[X]} {ε σ u b : ℝ}
    (H : HalfFlight (field P ε) σ u b) (ep : 0<ε) (zero : P.eval 0=0) :
    turnPotential (-P) ε σ (-b)=turnPotential P ε σ u := by
  obtain ⟨G,tm,x,y⟩ := H.exists_flip_coordinates
  obtain ⟨t,inside,turn,_⟩ := H.unique_turn zero ep
  have loc : H.time-t∈Ioo 0 G.time := ⟨sub_pos.mpr inside.2,tm ▸ sub_lt_self _ inside.1⟩
  have atTurn : G.path (H.time-t) 1=(-P).eval (G.path (H.time-t) 0) := by
    rw [x,y,sub_sub_cancel,eval_neg,sub_eq_zero.mp turn]
  rw [G.turnPotential_eq ep (by simp [zero]) loc atTurn,H.turnPotential_eq ep zero inside (sub_eq_zero.mp turn),x,sub_sub_cancel]

/-- Past a crest that dominates the prefix, the upper running action is
the integral of the squared slope in potential coordinates. -/
theorem outwardAction_after_crest (q g : ℝ[X]) {p r : ℝ} (pp : 0≤p) (pr : p≤r)
    (peak : ∀ x∈Icc 0 p, q.eval x≤q.eval p) (fall : AntitoneOn q.eval (Icc p r))
    (slope : ∀ x, q.derivative.eval x=x*g.eval x) :
    outwardAction q.eval g r=∫ x in p..r, x*(g.eval x)^2 := by
  have base := inwardAction_at_minimum (-q) (-g) pp (fun x hx => by simpa using neg_le_neg (peak x hx))
  have inc : MonotoneOn (-q).eval (Icc p r) := fun _ hx _ hy xy => by simpa using neg_le_neg (fall hx hy xy)
  have gain := inwardAction_rise (-q) (-g) pp pr inc
  rw [base,sub_zero] at gain
  simpa only [outwardAction,eval_neg,derivative_neg,neg_mul_neg,slope,mul_assoc,← sq] using gain

/-- Both shots have the prescribed negative lower hits. The logarithm
uses their actual positive upper-axis ordinates and the minimum of the
outward action over the interval of their physical turns. -/
theorem compact_upper_log_rate {P g : ℝ[X]} {ε σ h β R : ℝ}
    (dvd : X^2∣P) (ep : 0<ε) (unit : σ*σ=1) (hp : 0<h) (hb : h<β) (rp : 0<R)
    (barrier : P.eval (σ*R)< -β) (slope : ∀ x, x*g.eval x=σ*P.derivative.eval (σ*x))
    (L : ℝ≥0) (bound : ∀ x∈Icc 0 R, |g.eval x|≤L)
    (var : ∀ x∈Icc 0 R, |g.eval 0|+(∫ r in (0:ℝ)..x, |g.derivative.eval r|)≤L)
    (length : ε≤turnPotential (-P) ε σ β-turnPotential (-P) ε σ h) :
    ∃ u v : ℝ, u<v ∧ Nonempty (HalfFlight (field P ε) σ u (-h)) ∧
      Nonempty (HalfFlight (field P ε) σ v (-β)) ∧
      let K := Icc (turnPotential P ε σ u) (turnPotential P ε σ v)
      let I := fun k => outwardAction (fun x => P.eval (σ*x)) g (Real.sqrt (2*k))
      ∃ m∈K, (∀ k∈K, I m≤I k) ∧ |-ε*Real.log ((v^2-u^2)/(2*ε))-I m|≤
        Real.sqrt ε*R*L+2*(L:ℝ)^2*ε+ε*(|Real.log ε|+Real.log (max 1 (R^2/2))) := by
  let Q := -P
  let l := lowerHit (field Q ε) σ
  have z := ((double_zero_iff P).mp dvd).1
  have zero : Q.eval 0=0 := by simp [Q,z]
  have stop : β<Q.eval (σ*R) := by dsimp [Q]; rw [eval_neg]; linarith only [barrier]
  have flights (x : ℝ) (hx : x∈Icc h β) : Nonempty (HalfFlight (field Q ε) σ x (l x)) := by
    obtain ⟨b,⟨H⟩⟩ := halfFlight_of_radius_barrier (P := Q) (dvd_neg.mpr dvd) ep unit (hp.trans_le hx.1) rp (hx.2.trans_lt stop)
    change Nonempty (HalfFlight (field Q ε) σ x (lowerHit (field Q ε) σ x))
    rw [lowerHit_eq H]; exact ⟨H⟩
  let A := (flights h (left_mem_Icc.mpr hb.le)).some
  let B := (flights β (right_mem_Icc.mpr hb.le)).some
  obtain ⟨t,ti,tr,_⟩ := B.unique_turn zero ep
  have cut : σ*B.path t 0≤R := by
    by_contra! no
    exact stop.not_ge (passed_value_le_upper_hit B ep.le unit rp ⟨t,⟨ti.1.le,ti.2.le⟩,no⟩)
  have top : turnPotential Q ε σ β≤R^2/2 := by
    rw [B.turnPotential_eq ep zero ti (sub_eq_zero.mp tr)]
    have sqc := pow_le_pow_left₀ (B.side t ti).le cut 2
    rw [mul_pow,sq σ,unit,one_mul] at sqc
    linarith only [sqc]
  have raw := compact_inward_log_rate (P := Q) (g := -g) zero ep unit hb rp.le flights
    (fun x => by simp [Q,slope x]) L (by simpa only [eval_neg,abs_neg] using bound)
    (by simpa only [derivative_neg,eval_neg,abs_neg] using var) top length
  have flip {x b : ℝ} (F : HalfFlight (field Q ε) σ x b) :
      Nonempty (HalfFlight (field P ε) σ (-b) (-x)) := by
    obtain ⟨G,_⟩ := F.exists_flip
    simpa only [Q,neg_neg] using (show Nonempty (HalfFlight (field (-Q) ε) σ (-b) (-x)) from ⟨G⟩)
  have order := A.lower_lt_of_launch B ep unit (dvd_neg.mpr dvd) hb
  have ta := A.reflected_turnPotential ep zero
  have tb := B.reflected_turnPotential ep zero
  simp only [Q,neg_neg] at ta tb
  refine ⟨-l h,-l β,neg_lt_neg order,flip A,flip B,?_⟩
  change turnPotential P ε σ (-l h)=turnPotential Q ε σ h at ta
  change turnPotential P ε σ (-l β)=turnPotential Q ε σ β at tb
  dsimp only
  rw [ta,tb]
  simpa only [Q,l,turnInwardAction,outwardAction,eval_neg,neg_sq] using raw

end SparseLienard
