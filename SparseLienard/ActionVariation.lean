module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SuffixAction

public section

/-! Finite variation of the running-minimum action under movement of the turning potential. -/

noncomputable section
namespace SparseLienard
open Set Polynomial MeasureTheory
open scoped NNReal

/-- If the radial derivative equals r*g(r), a uniform bound for g is a Lipschitz
constant for the profile in turning potential r²/2, including at the axis. -/
theorem profile_potential_bound {q : ℝ → ℝ} {g : ℝ[X]} {L R : ℝ} (qc : Continuous q)
    (dq : ∀ x, HasDerivAt q (x*g.eval x) x) (bound : ∀ x ∈ Icc 0 R, |g.eval x| ≤ L)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
    |q b-q a| ≤ L*((b^2-a^2)/2) := by
  let f := fun x : ℝ => L*(x^2/2)
  have fc : Continuous f := by fun_prop
  have df (x : ℝ) : HasDerivAt f (L*x) x := by
    dsimp [f]; convert! (((hasDerivAt_pow 2 x).div_const 2).const_mul L) using 1; ring
  have cmp (v : ℝ → ℝ) (dv : ∀ x, HasDerivAt v (x*g.eval x) x ∨ HasDerivAt v (-(x*g.eval x)) x)
      (vc : Continuous v) : v b-v a ≤ f b-f a := by
    have mono : MonotoneOn (fun x => f x-v x) (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fc.sub vc).continuousOn
      · intro x _
        rcases dv x with pos|neg
        · exact ((df x).sub pos).differentiableAt.differentiableWithinAt
        · exact ((df x).sub neg).differentiableAt.differentiableWithinAt
      intro x hx
      have ix := interior_subset hx
      have h := abs_le.mp (bound x ⟨ha.trans ix.1,ix.2.trans hb⟩)
      rcases dv x with p|n
      · rw [((df x).sub p).deriv]; nlinarith only [mul_le_mul_of_nonneg_left h.2 (ha.trans ix.1)]
      · rw [((df x).sub n).deriv]; nlinarith only [mul_le_mul_of_nonneg_left h.1 (ha.trans ix.1)]
    linarith only [mono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]
  have up := cmp q (fun x => Or.inl (dq x)) qc
  have down := cmp (fun x => -q x) (fun x => Or.inr (dq x).neg) qc.neg
  apply abs_le.mpr
  dsimp only [f] at up down
  constructor <;> linarith

/-- When extending a turn, the maximum change of any old suffix minimum
is bounded by the oscillation from the old turn on the newly added interval. -/
theorem suffixMin_turn_shift {q : ℝ → ℝ} {x a b d : ℝ} (qc : Continuous q)
    (xa : x ≤ a) (ab : a ≤ b) (d0 : 0 ≤ d) (osc : ∀ y ∈ Icc a b, |q y-q a| ≤ d) :
    |suffixMin q b x-suffixMin q a x| ≤ d := by
  obtain ⟨v,hv,ev,mv⟩ := suffixMin_attained (xa.trans ab) qc.continuousOn
  obtain ⟨u,hu,eu,mu⟩ := suffixMin_attained xa qc.continuousOn
  rw [← ev,← eu,abs_of_nonpos (sub_nonpos.mpr (mv u ⟨hu.1,hu.2.trans ab⟩)),neg_sub]
  by_cases before : v ≤ a
  · exact (sub_nonpos.mpr (mu v ⟨hv.1,before⟩)).trans d0
  · have cmp := (abs_le.mp (osc v ⟨le_of_not_ge before,hv.2⟩)).1
    linarith [mu a (right_mem_Icc.mpr xa)]

/-- Uniform finite action-shift estimate on a radial interval. The variable
(a²/2) is the turning potential. The profile inequalities are confined to [a,b]. -/
theorem inwardAction_turn_shift {q : ℝ → ℝ} (g : ℝ[X]) {a b d L : ℝ} (qa : ContDiff ℝ 1 q)
    (a0 : 0 ≤ a) (ab : a ≤ b) (d0 : 0 ≤ d)
    (osc : ∀ x ∈ Icc a b, |q x-q a| ≤ d) (gb : |g.eval b| ≤ L)
    (var : |g.eval 0| + (∫ x in (0:ℝ)..b, |g.derivative.eval x|) ≤ L) :
    |inwardAction q g b-inwardAction q g a| ≤ 2*d*L := by
  let la := suffixMin q a
  let lb := suffixMin q b
  let dg := fun x => g.derivative.eval x
  let A := Icc 0 a
  let B := Icc 0 b
  let E := Icc a b
  have b0 := a0.trans ab
  have subA : A ⊆ B := Icc_subset_Icc_right ab
  have subE : E ⊆ B := Icc_subset_Icc_left a0
  obtain ⟨k,lip⟩ := qa.contDiffOn.exists_lipschitzOnWith (s := B) one_ne_zero (convex_Icc _ _) isCompact_Icc
  have ca : ContinuousOn la A := (suffixMin_lipschitz (lip.mono subA)).continuousOn
  have cb : ContinuousOn lb B := (suffixMin_lipschitz lip).continuousOn
  have cd : Continuous dg := g.derivative.continuous
  have old (x : ℝ) (hx : x ∈ A) : |lb x-la x| ≤ d :=
    suffixMin_turn_shift qa.continuous hx.2 ab d0 osc
  have newBound (x : ℝ) (hx : x ∈ E) : |lb x-q a| ≤ d := by
    obtain ⟨v,hv,eq,_⟩ := suffixMin_attained hx.2 qa.continuous.continuousOn
    change |suffixMin q b x-q a| ≤ d
    rw [← eq]; exact osc v ⟨hx.1.trans hv.1,hv.2⟩
  have subInt {i j : ℝ} {u v : ℝ → ℝ} (le : i ≤ j)
      (uc : ContinuousOn u (Icc i j)) (vc : ContinuousOn v (Icc i j)) :
      (∫ x in i..j, (u x-v x)*dg x) = (∫ x in i..j, u x*dg x)-(∫ x in i..j, v x*dg x) := by
    simp only [sub_mul]
    exact intervalIntegral.integral_sub ((uc.mul cd.continuousOn).intervalIntegrable_of_Icc le)
      ((vc.mul cd.continuousOn).intervalIntegrable_of_Icc le)
  have estimate {i j : ℝ} {p : ℝ → ℝ} (le : i ≤ j) (pc : ContinuousOn p (Icc i j))
      (small : ∀ x ∈ Icc i j, |p x| ≤ d) :
      |∫ x in i..j, p x*dg x| ≤ d*(∫ x in i..j, |dg x|) := by
    apply (intervalIntegral.abs_integral_le_integral_abs le).trans
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on le ((pc.mul cd.continuousOn).abs.intervalIntegrable_of_Icc le)
      ((continuous_const.mul cd.abs).intervalIntegrable _ _)
    intro x hx; change |p x*dg x| ≤ d*|dg x|; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (small x hx) (abs_nonneg _)
  let oldInt := ∫ x in (0:ℝ)..a, (lb x-la x)*dg x
  let newInt := ∫ x in a..b, (lb x-q a)*dg x
  have oldSmall := estimate a0 ((cb.mono subA).sub ca) old
  have newSmall := estimate ab ((cb.mono subE).sub continuousOn_const) newBound
  have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (((cb.mono subA).mul cd.continuousOn).intervalIntegrable_of_Icc a0)
    (((cb.mono subE).mul cd.continuousOn).intervalIntegrable_of_Icc ab)
  have oldId := subInt a0 (cb.mono subA) ca
  have newId := subInt ab (cb.mono subE) (continuousOn_const (c := q a))
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => g.hasDerivAt x) (cd.intervalIntegrable _ _)] at newId
  have id : inwardAction q g b-inwardAction q g a =
      (q b-q a)*g.eval b-(lb 0-la 0)*g.eval 0-oldInt-newInt := by
    change oldInt=_ at oldId
    change newInt=_ at newId
    change _ + _ = ∫ x in (0:ℝ)..b,lb x*dg x at split
    change q b*g.eval b-lb 0*g.eval 0-(∫ x in (0:ℝ)..b, lb x*dg x)-
      (q a*g.eval a-la 0*g.eval 0-(∫ x in (0:ℝ)..a,la x*dg x)) = _
    linear_combination split+oldId+newId
  have mass := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (cd.abs.intervalIntegrable 0 a) (cd.abs.intervalIntegrable a b)
  have axis := mul_le_mul_of_nonneg_right (old 0 (left_mem_Icc.mpr a0)) (abs_nonneg (g.eval 0))
  have endTerm := mul_le_mul_of_nonneg_right (osc b (right_mem_Icc.mpr ab)) (abs_nonneg (g.eval b))
  rw [id]
  let U := (q b-q a)*g.eval b
  let V := (lb 0-la 0)*g.eval 0
  have triangle : |U-V-oldInt-newInt| ≤ |U|+|V|+|oldInt|+|newInt| :=
    (abs_sub (U-V-oldInt) newInt).trans (add_le_add
      ((abs_sub (U-V) oldInt).trans (add_le_add (abs_sub U V) le_rfl)) le_rfl)
  apply triangle.trans
  simp only [U,V,abs_mul]
  change |oldInt| ≤ _ at oldSmall
  change |newInt| ≤ _ at newSmall
  have total := add_le_add (add_le_add (add_le_add endTerm axis) oldSmall) newSmall
  apply total.trans
  change |g.eval 0|+(∫ x in (0:ℝ)..b,|dg x|) ≤ L at var
  rw [← mass] at var
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add gb var) d0]

end SparseLienard
