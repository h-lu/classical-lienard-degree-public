module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SmoothPolynomialFamily

public section

/-! Bounds on a compact radial polynomial family. Positivity of the
limiting descending slope gives a uniform lower bound after perturbation. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem SmoothPoly.compact_eval_bound {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : A → ℝ[X]} (sm : SmoothPoly F) {K : Set A} (compact : IsCompact K) (a b : ℝ) :
    ∃ M≥(0:ℝ), ∀ w∈K, ∀ x∈Icc a b, |(F w).eval x|≤M := by
  let f := fun z : A × ℝ => |(F z.1).eval z.2|
  obtain ⟨M,bound⟩ := ((compact.prod (isCompact_Icc (a := a) (b := b))).image sm.eval.continuous.abs).bddAbove
  exact ⟨max 0 M,le_max_left ..,fun w hw x hx =>
    (bound (mem_image_of_mem f (show (w,x)∈K ×ˢ Icc a b from ⟨hw,hx⟩))).trans (le_max_right ..)⟩

theorem SmoothPoly.uniform_falling {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : ℝ × A → ℝ[X]} (sm : SmoothPoly F) {K : Set A} (compact : IsCompact K) {E : ℝ[X]}
    (atZero : ∀ w, F (0,w)=E) {l r : ℝ} (lr : l≤r) (neg : ∀ x∈Icc l r, E.eval x<0) :
    ∃ N>0, ∀ᶠ t in 𝓝 (0:ℝ), ∀ w∈K, ∀ x∈Icc l r, N≤ -(F (t,w)).eval x := by
  obtain ⟨p,hp,minimal⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lr) E.continuous.neg.continuousOn
  let N := -E.eval p/2
  have np : 0<N := half_pos (neg_pos.mpr (neg p hp))
  refine ⟨N,np,?_⟩
  have continuous : Continuous (fun q : ℝ × A × ℝ => -(F (q.1,q.2.1)).eval q.2.2) :=
    sm.eval.continuous.neg.comp (by fun_prop : Continuous (fun q : ℝ × A × ℝ => ((q.1,q.2.1),q.2.2)))
  have event : ∀ᶠ t in 𝓝 (0:ℝ), ∀ q∈K ×ˢ Icc l r, N< -(F (t,q.1)).eval q.2 := by
    apply (compact.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro q hq
    apply continuousAt_const.eventually_lt continuous.continuousAt
    change N< -(F (0,q.1)).eval q.2
    rw [atZero]; exact (half_lt_self (neg_pos.mpr (neg p hp))).trans_le (isMinOn_iff.mp minimal q.2 hq.2)
  filter_upwards [event] with t ht
  exact fun w hw x hx => (ht (w,x) ⟨hw,hx⟩).le

end SparseLienard
