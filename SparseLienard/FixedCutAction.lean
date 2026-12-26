module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CappedAction

public section

/-! Reading a capped action up to a radius strictly inside its common
exterior cutoff. The cap at the interior radius already contains all
later valleys. -/
noncomputable section
namespace SparseLienard
open Set Polynomial MeasureTheory
open scoped Topology

theorem suffixMin_split {q : ℝ → ℝ} (qc : Continuous q) {x d A : ℝ} (xd : x≤d) (dA : d≤A) :
    suffixMin q A x = min (suffixMin q d x) (suffixMin q A d) := by
  obtain ⟨v,hv,atV,minV⟩ := suffixMin_attained (xd.trans dA) qc.continuousOn
  obtain ⟨u,hu,atU,minU⟩ := suffixMin_attained xd qc.continuousOn
  obtain ⟨w,hw,atW,minW⟩ := suffixMin_attained dA qc.continuousOn
  rw [← atV,← atU,← atW]
  refine le_antisymm (le_min (minV u ⟨hu.1,hu.2.trans dA⟩) (minV w ⟨xd.trans hw.1,hw.2⟩)) ?_
  rcases le_total v d with vd|dv
  · exact (min_le_left ..).trans (minU v ⟨hv.1,vd⟩)
  · exact (min_le_right ..).trans (minW v ⟨dv,hv.2⟩)

theorem inwardWeightedAction_congr (g : ℝ[X]) {d : ℝ} (dp : 0≤d)
    {m n : ℝ → ℝ} (same : EqOn m n (Icc 0 d)) : inwardWeightedAction m g d=inwardWeightedAction n g d := by
  have area := intervalIntegral.integral_congr (μ := volume) (a := (0:ℝ)) (b := d)
    (f := fun x => m x*g.derivative.eval x) (g := fun x => n x*g.derivative.eval x)
    (by rw [uIcc_of_le dp]; intro x hx; exact congrArg (·*g.derivative.eval x) (same hx))
  unfold inwardWeightedAction
  rw [area,same (right_mem_Icc.mpr dp),same (left_mem_Icc.mpr dp)]

/-- The cap at a fixed radius after launch gives exactly the prefix
of the same height-capped envelope used by the incoming estimates. -/
theorem capped_action_prefix {q : ℝ → ℝ} (qc : Continuous q) (g : ℝ[X]) {d A : ℝ} (dp : 0≤d)
    (dA : d≤A) (h : ℝ) (tail : ∀ x≥A, h≤q x) :
    cappedInwardAction q g (cappedTailMinimum q h d) d =
      inwardWeightedAction (fun x => min h (suffixMin q A x)) g d := by
  rw [cappedTailMinimum_eq_finite dA qc.continuousOn tail]
  apply inwardWeightedAction_congr g dp
  intro x hx
  change min (min h (suffixMin q A d)) (suffixMin q d x) = min h (suffixMin q A x)
  rw [suffixMin_split qc hx.2 dA]
  simp only [min_left_comm,min_comm]

end SparseLienard
