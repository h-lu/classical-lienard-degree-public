module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.WellCostSigns

public section

noncomputable section
namespace ClassicalLienard.Well
open Set Filter Polynomial SparseLienard
open scoped Topology

/-- For either old profile and every old bounded cutoff, the three
physical heights of the inserted well lie beyond the cutoff. Both
types of positive action tests have the strict alternating signs. -/
theorem insert_three_positive {P M : ℝ[X]} {m : ℕ} (pd : P.natDegree=m) (md : M.natDegree=m)
    (hm : 2 < m) (lead : 0<P.leadingCoeff) (same : M.leadingCoeff=P.leadingCoeff)
    (pz : P.eval 0=0) (mz : M.eval 0=0) {a : ℝ} (ap : 0<a) (small : a<2)
    (W : Reversal m a) (cut : ℝ) :
    ∀ᶠ R : ℝ in atTop, let c := P.leadingCoeff
      let H := c*R^m
      let U := insert P m c a R
      let V := insert M m c (-a) R
      ∀ i : Fin 3, let Y := H*W.heights i
        cut<Y ∧ FirstCrossing U 1 Y (firstEntry U Y) ∧ FirstCrossing V 1 Y (firstEntry V Y) ∧
        0<(-1:ℝ)^i.val*(upperCostAt U U.derivative.divX Y-upperCostAt V V.derivative.divX Y) ∧
        0<(-1:ℝ)^i.val*(incomingCost U U.derivative.divX Y-incomingCost V V.derivative.divX Y) := by
  dsimp only
  apply eventually_all.mpr
  intro i
  obtain ⟨fp,fm,pu,mu,sign⟩ := W.model_positive_costs (by omega) ap i
  have yp := W.height_pos i
  have plus := inserted_outer_costs pd hm lead pz ap small (.inl rfl) yp fp
  have minus := inserted_outer_costs md hm (same ▸ lead) mz ap small (.inr rfl) yp fm
  simp only [same] at minus
  have far := (((tendsto_pow_atTop (α:=ℝ) (by omega : m≠0)).const_mul_atTop lead).atTop_mul_const yp).eventually_gt_atTop cut
  have us := ((plus.2.1.sub minus.2.1).const_mul ((-1:ℝ)^i.val)).eventually_const_lt sign
  rw [pu,mu] at sign
  have ins := ((plus.2.2.sub minus.2.2).const_mul ((-1:ℝ)^i.val)).eventually_const_lt sign
  filter_upwards [far,plus.1,minus.1,us,ins,eventually_gt_atTop (0:ℝ)] with R bottom right left up inc rp
  have pos : 0<(P.leadingCoeff*R^m)^2/R^2 := div_pos (sq_pos_of_pos (mul_pos lead (pow_pos rp m))) (sq_pos_of_pos rp)
  have remove (u v : ℝ) (test : 0<(-1:ℝ)^i.val*(u/((P.leadingCoeff*R^m)^2/R^2)-v/((P.leadingCoeff*R^m)^2/R^2))) :
      0<(-1:ℝ)^i.val*(u-v) := by
    rw [← sub_div,mul_div_assoc'] at test
    exact (div_pos_iff_of_pos_right pos).mp test
  exact ⟨bottom,right,left,remove _ _ up,remove _ _ inc⟩

/-- Proposition 4.3 with the paper's orientation. The upper signs are
−β(+,-,+) and the incoming signs are β(+,-,+) in its reversed order. -/
theorem insert_new_positive_list {P M : ℝ[X]} {m : ℕ} (pd : P.natDegree=m) (md : M.natDegree=m)
    (hm : 2 < m) (lead : 0<P.leadingCoeff) (same : M.leadingCoeff=P.leadingCoeff)
    (pz : P.eval 0=0) (mz : M.eval 0=0) {a β : ℝ} (ap : 0<a) (small : a<2)
    (unit : β=1 ∨ β= -1) (W : Reversal m a) (cut : ℝ) :
    ∀ᶠ R : ℝ in atTop, let c := P.leadingCoeff
      let U := insert P m c (-β*a) R
      let V := insert M m c (β*a) R
      ∀ i : Fin 3, let Y := c*R^m*W.heights i
        cut<Y ∧ FirstCrossing U 1 Y (firstEntry U Y) ∧ FirstCrossing V 1 Y (firstEntry V Y) ∧
        0<(-β)*(-1:ℝ)^i.val*(upperCostAt U U.derivative.divX Y-upperCostAt V V.derivative.divX Y) ∧
        0<β*(-1:ℝ)^i.val*(incomingCost V V.derivative.divX Y-incomingCost U U.derivative.divX Y) := by
  dsimp only
  rcases unit with rfl|rfl
  · have old := insert_three_positive md pd hm (same ▸ lead) same.symm mz pz ap small W cut
    simp only [same] at old
    filter_upwards [old] with R works i
    obtain ⟨low,cm,cp,up,inc⟩ := works i
    simp only [one_mul,neg_one_mul]
    exact ⟨low,cp,cm,by linarith only [up],inc⟩
  · have old := insert_three_positive pd md hm lead same pz mz ap small W cut
    filter_upwards [old] with R works i
    obtain ⟨low,cp,cm,up,inc⟩ := works i
    simp only [neg_neg,one_mul,neg_one_mul]
    exact ⟨low,cp,cm,up,by linarith only [inc]⟩

end ClassicalLienard.Well

