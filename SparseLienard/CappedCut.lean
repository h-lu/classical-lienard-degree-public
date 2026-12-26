module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CappedAction

@[expose] public section

/-! Stabilization and a uniform size bound for the incoming action
after a common radial cut. Both concern the actual suffix minimum. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

def slopeVariation (g : ℝ[X]) (R : ℝ) :=
  |g.eval R|+|g.eval 0|+(∫ x in (0:ℝ)..R, |g.derivative.eval x|)

theorem slopeVariation_nonneg (g : ℝ[X]) {R : ℝ} (r0 : 0≤R) : 0 ≤ slopeVariation g R := by
  unfold slopeVariation
  exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (intervalIntegral.integral_nonneg r0 (fun x _ => abs_nonneg _))

private theorem cap_continuous {q : ℝ → ℝ} (qc : ContDiff ℝ 1 q) (R h : ℝ) :
    ContinuousOn (fun x => min h (suffixMin q R x)) (Icc 0 R) := by
  obtain ⟨k,lip⟩ := qc.contDiffOn.exists_lipschitzOnWith (s := Icc 0 R) one_ne_zero (convex_Icc ..) isCompact_Icc
  exact continuousOn_const.inf (suffixMin_lipschitz lip).continuousOn

theorem capped_action_bound {q : ℝ → ℝ} (g : ℝ[X]) (qc : ContDiff ℝ 1 q) {R h B : ℝ}
    (rp : 0≤R) (hp : 0≤h) (qb : ∀ x∈Icc 0 R, |q x|≤B) :
    |cappedInwardAction q g h R|≤B*slopeVariation g R := by
  have bound (x : ℝ) (hx : x∈Icc 0 R) : |min h (suffixMin q R x)-0|≤B := by
    obtain ⟨v,hv,eq,_⟩ := suffixMin_attained hx.2 qc.continuous.continuousOn
    have b := abs_le.mp (qb v ⟨hx.1.trans hv.1,hv.2⟩)
    have bn := (abs_nonneg (q v)).trans (qb v ⟨hx.1.trans hv.1,hv.2⟩)
    rw [sub_zero,←eq]
    exact abs_le.mpr ⟨le_min (by linarith) b.1,(min_le_right ..).trans b.2⟩
  have cmp := inwardWeightedAction_sub_le g rp (cap_continuous qc R h) (m := fun _ => 0) continuousOn_const (fun x hx => (abs_sub_comm ..).trans_le (bound x hx))
  simpa only [cappedInwardAction,slopeVariation,inwardWeightedAction,zero_mul,intervalIntegral.integral_zero,
    sub_self,sub_zero] using cmp

/-- Once the entire tail is above the cap, increasing the cut adds
zero action. This permits choosing a later contraction strip from
an action bound obtained entirely on an earlier compact interval. -/
theorem capped_action_cut {q : ℝ → ℝ} (g : ℝ[X]) (qc : ContDiff ℝ 1 q) {A B h : ℝ}
    (ap : 0≤A) (ab : A≤B) (tail : ∀ x≥A, h≤q x) :
    cappedInwardAction q g h B=cappedInwardAction q g h A := by
  let m := fun R x => min h (suffixMin q R x)
  have shared (x : ℝ) (xa : x≤A) : m B x=m A x :=
    (cappedTailMinimum_eq_finite (xa.trans ab) qc.continuous.continuousOn (fun r hr => tail r (ab.trans hr))).symm.trans
      (cappedTailMinimum_eq_finite xa qc.continuous.continuousOn tail)
  have flat (x : ℝ) (hx : x∈Icc A B) : m B x=h := by
    obtain ⟨v,hv,eq,_⟩ := suffixMin_attained hx.2 qc.continuous.continuousOn
    exact min_eq_left ((tail v (hx.1.trans hv.1)).trans eq.le)
  have cont := (cap_continuous qc B h).mul g.derivative.continuous.continuousOn
  have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((cont.mono (Icc_subset_Icc_right ab)).intervalIntegrable_of_Icc ap)
    ((cont.mono (Icc_subset_Icc_left ap)).intervalIntegrable_of_Icc ab)
  have low : (∫ x in (0:ℝ)..A, m B x*g.derivative.eval x)=∫ x in (0:ℝ)..A, m A x*g.derivative.eval x := by
    apply intervalIntegral.integral_congr; rw [uIcc_of_le ap]; intro x hx; exact congrArg (·*g.derivative.eval x) (shared x hx.2)
  have high : (∫ x in A..B, m B x*g.derivative.eval x)=h*(g.eval B-g.eval A) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (a := A) (b := B) (fun x _ => g.hasDerivAt x)
      (g.derivative.continuous.intervalIntegrable _ _),← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; rw [uIcc_of_le ab]; intro x hx; exact congrArg (·*g.derivative.eval x) (flat x hx)
  change (∫ x in (0:ℝ)..A, m B x*g.derivative.eval x)+(∫ x in A..B, m B x*g.derivative.eval x)=
    (∫ x in (0:ℝ)..B, m B x*g.derivative.eval x) at split
  rw [low,high] at split
  change m B B*g.eval B-m B 0*g.eval 0-_=m A A*g.eval A-m A 0*g.eval 0-_
  rw [flat B (right_mem_Icc.mpr ab),← shared A le_rfl,flat A (left_mem_Icc.mpr ab),shared 0 ap]
  linarith only [split]

end SparseLienard
