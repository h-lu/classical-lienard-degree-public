module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.TailAction
public import ClassicalLienard.MarkLists
import all ClassicalLienard.RetainedIncoming

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory
open Octic (largestEntry prefixAction deletion)
open scoped Topology
open private prefix_increment from ClassicalLienard.RetainedIncoming

private theorem cap_at_terminal (P g : ℝ[X]) {v : ℝ} (vp : 0≤v) :
    cappedInwardAction P.eval g (P.eval v) v=inwardAction P.eval g v := by
  have same (x : ℝ) (hx : x∈Icc 0 v) : min (P.eval v) (suffixMin P.eval v x)=suffixMin P.eval v x := by
    obtain ⟨_,_,value,least⟩ := suffixMin_attained hx.2 P.continuous.continuousOn
    exact min_eq_right (value ▸ least v (right_mem_Icc.mpr hx.2))
  unfold cappedInwardAction inwardWeightedAction inwardAction
  dsimp only
  rw [same v (right_mem_Icc.mpr vp),same 0 (left_mem_Icc.mpr vp),show suffixMin P.eval v v=P.eval v by simp [suffixMin]]
  congr 1; apply intervalIntegral.integral_congr; rw [uIcc_of_le vp]; intro x hx
  exact congrArg (·*g.derivative.eval x) (same x hx)

/-- Beyond a fixed radius every deletion from the growing prefix is
constant. This works for any finite core, without requiring a stored
classification of all earlier folds. -/
theorem eventually_high_cost {P : ℝ[X]} (deg : 2<P.natDegree) (cp : 0<P.leadingCoeff)
    (z : P.eval 0=0) (slope : P.derivative.eval 0=0) :
    ∃ C : ℝ, ∀ᶠ h : ℝ in atTop, 0<h ∧ FirstCrossing P 1 h (firstEntry P h) ∧
      ∀ s : Bool, positiveCost s P h=prefixAction P (largestEntry P h)+C := by
  have dp : 0<P.derivative.natDegree := by rw [natDegree_derivative]; omega
  have ct : 0<P.derivative.leadingCoeff := by rw [leadingCoeff_derivative]; positivity
  have rise := P.derivative.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp dp) ct.le
  obtain ⟨K,ready⟩ := ((rise.eventually_gt_atTop 0).and (eventually_gt_atTop (0:ℝ))).exists_forall_of_atTop
  have kp := (ready K le_rfl).2
  have inc : StrictMonoOn P.eval (Ici K) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) P.continuous.continuousOn
    rw [interior_Ici]
    intro x hx; rw [(P.hasDerivAt x).deriv]; exact (ready x hx.le).1
  obtain ⟨B,bound⟩ := (isCompact_Icc.image P.continuous).bddAbove
  let g := P.derivative.divX
  let C := inwardAction P.eval g K-prefixAction P K
  have grow := P.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (by omega)) cp.le
  refine ⟨C,?_⟩
  filter_upwards [eventually_gt_atTop B,eventually_gt_atTop (0:ℝ)] with h hb hp
  let v := largestEntry P h
  obtain ⟨vp,hit,_⟩ := largest_entry_spec z grow hp
  change P.eval v=h at hit
  have pre (x : ℝ) (hx : x∈Icc 0 K) : P.eval x<h := (bound (mem_image_of_mem _ hx)).trans_lt hb
  have kv : K<v := by by_contra! le; exact (pre v ⟨vp.le,le⟩).ne hit
  have first : FirstCrossing P 1 h v := by
    refine ⟨vp,by simpa using hit,?_,by simpa using (ready v kv.le).1⟩
    intro x hx
    rcases le_or_gt x K with le|gt
    · simpa only [one_mul] using pre x ⟨hx.1,le⟩
    · simpa only [one_mul,← hit] using inc gt.le kv.le hx.2
  refine ⟨hp,first.firstEntry_eq.symm ▸ first,?_⟩
  have low : IsLeast (P.eval '' Ici v) (P.eval v) :=
    ⟨mem_image_of_mem _ self_mem_Ici,by rintro _ ⟨x,hx,rfl⟩; exact inc.monotoneOn kv.le (kv.le.trans hx) hx⟩
  have w (x : ℝ) : P.derivative.eval x*g.eval x=P.derivative.eval x^2/x := by
    have val : x*g.eval x=P.derivative.eval x := by rw [divX_eval_sub_axis,slope,sub_zero]
    rw [← val]; rcases eq_or_ne x 0 with rfl|xn
    · simp
    · field_simp
  have add := inwardAction_rise P g kp.le kv.le (inc.monotoneOn.mono Icc_subset_Ici_self)
  have eq : (∫ x in K..v, P.derivative.eval x*g.eval x)=deletion P K v := by simp only [w,deletion]
  rw [eq,← prefix_increment slope] at add
  have cost : inwardAction P.eval g v=prefixAction P v+C := by dsimp only [C]; linarith only [add]
  intro s
  cases s
  · change cappedInwardAction P.eval g (postTurnHeight P.eval (firstEntry P h)) (firstEntry P h)=_
    rw [first.firstEntry_eq,show postTurnHeight P.eval v=P.eval v from low.csInf_eq,cap_at_terminal P g vp.le]; exact cost
  · change cappedInwardAction P.eval g h v=_
    conv_lhs => rw [← hit,cap_at_terminal P g vp.le]
    exact cost

/-- The common far positive level of the even-degree assembly uses
the actual incoming and ordinary costs, including every old well. -/
theorem high_cost_pair {E C : ℝ[X]} {m j : ℕ} (ed : E.natDegree=m) (cd : C.natDegree=j)
    (gap : m=j+3) (hj : 0<j) (cp : 0<E.leadingCoeff) (cn : C≠0)
    (ez : E.derivative.eval 0=0) (cz : C.derivative.eval 0=0) (ezero : E.eval 0=0) (czero : C.eval 0=0)
    {s : ℝ} (sign : 0<s*C.leadingCoeff) (B : ℝ) :
    ∃ H>B, 0<H ∧ FirstCrossing (E+C) 1 H (firstEntry (E+C) H) ∧ FirstCrossing (E-C) 1 H (firstEntry (E-C) H) ∧
      ∀ k : Bool, 0< -s*(positiveCost k (E+C) H-positiveCost k (E-C) H) := by
  have low : C.natDegree<E.natDegree := by omega
  have pd := (natDegree_add_eq_left_of_natDegree_lt low).trans ed
  have md := (natDegree_sub_eq_left_of_natDegree_lt low).trans ed
  have plus : 0<(E+C).leadingCoeff := (leadingCoeff_add_of_degree_lt' (degree_lt_degree low)) ▸ cp
  have minus : 0<(E-C).leadingCoeff := by rw [sub_eq_add_neg,leadingCoeff_add_of_degree_lt' (by simpa using degree_lt_degree low)]; exact cp
  obtain ⟨A,pa⟩ := eventually_high_cost (P:=E+C) (by omega) plus (by simp [ezero,czero]) (by simp [ez,cz])
  obtain ⟨D,ma⟩ := eventually_high_cost (P:=E-C) (by omega) minus (by simp [ezero,czero]) (by simp [ez,cz])
  have grow := E.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (by omega)) cp.le
  have lim := positive_tail_action ed cd (by omega) hj (by omega) cp cn ez cz (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 Fin.elim0 Fin.elim0
  have tail : Tendsto (fun R : ℝ => (A-D)/R^(m+j-2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  have diff := (lim.add tail).const_mul (-s)
  have exponent : (j:ℝ)-m+2= -1 := by rw [gap]; push_cast; ring
  have den : 0<(m:ℝ)+j-2 := by exact_mod_cast (show (0:ℤ)<(m:ℤ)+j-2 by omega)
  have mp : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have good : 0< -s*(2*(m:ℝ)*E.leadingCoeff*C.leadingCoeff*((j:ℝ)-m+2)/((m:ℝ)+j-2)+0) := by
    rw [exponent,add_zero]
    convert! div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) mp) cp) sign) den using 1
    ring
  obtain ⟨R,changeS,⟨hp,pf,pv⟩,⟨_,mf,mv⟩,out,rp⟩ := ((diff.eventually_const_lt good).and
    ((grow.eventually pa).and ((grow.eventually ma).and ((grow.eventually_gt_atTop B).and (eventually_gt_atTop (0:ℝ)))))).exists
  refine ⟨E.eval R,out,hp,pf,mf,fun k => ?_⟩
  rw [pv k,mv k]
  simpa only [highAction,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,tailRoot,← add_div,← mul_div_assoc,
    div_pos_iff_of_pos_right (pow_pos rp _),show ∀ a b c d : ℝ, a-b+(c-d)=a+c-(b+d) by intros; ring] using changeS

end ClassicalLienard

