module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SuffixAction

public section

/-! Computing the running-minimum action on consecutive monotone and level-return intervals. -/

noncomputable section
namespace SparseLienard
open Set Polynomial MeasureTheory

private theorem suffixMin_eq_value {q : ℝ → ℝ} (qc : Continuous q) {l r s : ℝ}
    (hs : s ∈ Icc l r) (low : ∀ x ∈ Icc l r, q s ≤ q x) : suffixMin q r l=q s := by
  obtain ⟨v,hv,ev,mv⟩ := suffixMin_attained (hs.1.trans hs.2) qc.continuousOn
  rw [← ev]; exact le_antisymm (mv _ hs) (low _ hv)

private theorem suffixMin_append {q : ℝ → ℝ} (qc : Continuous q) {x a b : ℝ} (xa : x ≤ a) (ab : a ≤ b)
    (newFloor : ∀ t ∈ Icc a b, q a ≤ q t) : suffixMin q b x = suffixMin q a x := by
  obtain ⟨v,hv,ev,mv⟩ := suffixMin_attained xa qc.continuousOn
  rw [← ev]
  apply suffixMin_eq_value qc ⟨hv.1,hv.2.trans ab⟩
  intro t ht
  rcases le_total t a with before|after
  · exact mv t ⟨ht.1,before⟩
  · exact (mv a (right_mem_Icc.mpr xa)).trans (newFloor t ⟨after,ht.2⟩)

/-- Reaching the minimum value of the whole radial interval has zero inward action. -/
theorem inwardAction_at_minimum (q g : ℝ[X]) {a : ℝ} (a0 : 0 ≤ a)
    (low : ∀ x ∈ Icc 0 a, q.eval a ≤ q.eval x) : inwardAction q.eval g a=0 := by
  have whole (x : ℝ) (hx : x ∈ Icc 0 a) : suffixMin q.eval a x=q.eval a :=
    suffixMin_eq_value q.continuous (right_mem_Icc.mpr hx.2) (fun v hv => low v ⟨hx.1.trans hv.1,hv.2⟩)
  unfold inwardAction
  rw [whole 0 (left_mem_Icc.mpr a0)]
  rw [intervalIntegral.integral_congr (g := fun x => q.eval a*g.derivative.eval x)
    (by rw [uIcc_of_le a0]; intro t ht; exact congrArg (· * g.derivative.eval t) (whole t ht)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => g.hasDerivAt x)
      (g.derivative.continuous.intervalIntegrable _ _)]
  ring

/-- Extending past a radial interval on which the old endpoint remains the
minimum splits off just the action on that interval. -/
private theorem inwardAction_split (q g : ℝ[X]) {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b)
    (floor : ∀ x ∈ Icc a b, q.eval a ≤ q.eval x) :
    inwardAction q.eval g b-inwardAction q.eval g a =
      q.eval b*g.eval b-q.eval a*g.eval a-∫ x in a..b,suffixMin q.eval b x*g.derivative.eval x := by
  have shared (x : ℝ) (hx : x ≤ a) := suffixMin_append q.continuous hx ab floor
  have sm : ContDiff ℝ 1 q.eval := by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) q 1
  obtain ⟨k,lip⟩ := sm.contDiffOn.exists_lipschitzOnWith (s := Icc 0 b) one_ne_zero (convex_Icc ..) isCompact_Icc
  have integrand := (suffixMin_lipschitz lip).continuousOn.mul g.derivative.continuous.continuousOn
  have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((integrand.mono (Icc_subset_Icc_right ab)).intervalIntegrable_of_Icc a0)
    ((integrand.mono (Icc_subset_Icc_left a0)).intervalIntegrable_of_Icc ab)
  simp only [Pi.mul_apply] at split
  have old : (∫ x in (0:ℝ)..a, suffixMin q.eval b x*g.derivative.eval x) =
       ∫ x in (0:ℝ)..a, suffixMin q.eval a x*g.derivative.eval x := by
    apply intervalIntegral.integral_congr; rw [uIcc_of_le a0]; intro x hx; exact congrArg (· * g.derivative.eval x) (shared x hx.2)
  rw [old] at split
  unfold inwardAction
  rw [shared 0 a0]
  linarith only [split]

theorem inwardAction_level (q g : ℝ[X]) {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b)
    (equal : q.eval b=q.eval a) (floor : ∀ x ∈ Icc a b, q.eval a ≤ q.eval x) :
    inwardAction q.eval g b=inwardAction q.eval g a := by
  have split := inwardAction_split q g a0 ab floor
  have constant (x : ℝ) (hx : x ∈ Icc a b) : suffixMin q.eval b x=q.eval a :=
    (suffixMin_eq_value q.continuous (right_mem_Icc.mpr hx.2) (by
      intro t ht; rw [equal]; exact floor t ⟨hx.1.trans ht.1,ht.2⟩)).trans equal
  rw [intervalIntegral.integral_congr (g := fun x => q.eval a*g.derivative.eval x)
    (by rw [uIcc_of_le ab]; intro t ht; exact congrArg (· * g.derivative.eval t) (constant t ht)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => g.hasDerivAt x)
      (g.derivative.continuous.intervalIntegrable _ _),equal] at split
  linarith only [split]

/-- Action gained on an increasing radial interval is the integral of q' g. -/
theorem inwardAction_rise (q g : ℝ[X]) {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b)
    (inc : MonotoneOn q.eval (Icc a b)) :
    inwardAction q.eval g b-inwardAction q.eval g a = ∫ x in a..b,q.derivative.eval x*g.eval x := by
  have floor := fun x (hx : x ∈ Icc a b) => inc (left_mem_Icc.mpr ab) hx hx.1
  have split := inwardAction_split q g a0 ab floor
  have level (x : ℝ) (hx : x ∈ Icc a b) : suffixMin q.eval b x=q.eval x :=
    suffixMin_eq_value q.continuous (left_mem_Icc.mpr hx.2) (fun v hv => inc hx ⟨hx.1.trans hv.1,hv.2⟩ hv.1)
  rw [intervalIntegral.integral_congr (g := fun x => q.eval x*g.derivative.eval x)
    (by rw [uIcc_of_le ab]; intro t ht; exact congrArg (· * g.derivative.eval t) (level t ht))] at split
  have prod := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun x _ => (q*g).hasDerivAt x)
    ((q*g).derivative.continuous.intervalIntegrable _ _)
  simp only [derivative_mul,eval_add,eval_mul] at prod
  rw [intervalIntegral.integral_add (f := fun x => q.derivative.eval x*g.eval x) (g := fun x => q.eval x*g.derivative.eval x) ((q.derivative.continuous.mul g.continuous).intervalIntegrable _ _)
    ((q.continuous.mul g.derivative.continuous).intervalIntegrable _ _)] at prod
  linarith

end SparseLienard
