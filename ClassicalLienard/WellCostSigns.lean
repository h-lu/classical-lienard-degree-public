module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.InsertedScale
import all ClassicalLienard.RetainedIncoming

@[expose] public section

noncomputable section
namespace ClassicalLienard.Well
open Set Filter Polynomial SparseLienard
open private prefix_increment from ClassicalLienard.RetainedIncoming
open Octic (largestEntry prefixAction deletion)

theorem modelPoly_derivative {m : ℕ} (mp : 1 ≤ m) (s z : ℝ) :
    (modelPoly m s).derivative.eval z=z^(m-1)*bend m s z := by
  have same : (modelPoly m s).eval=model m s := funext (modelPoly_eval m s)
  rw [← ((modelPoly m s).hasDerivAt z).deriv,same,(model_deriv mp s z).deriv]

private theorem model_weight {m : ℕ} (hm : 2 ≤ m) (s x : ℝ) :
    x*(modelPoly m s).derivative.divX.eval x=(modelPoly m s).derivative.eval x := by
  rw [divX_eval_sub_axis,modelPoly_derivative (by omega : 1 ≤ m) s 0,zero_pow (by omega : m-1≠0),zero_mul,sub_zero]

private theorem model_prefix {m : ℕ} (hm : 2 ≤ m) (s v : ℝ) :
    prefixAction (modelPoly m s) v=actionPrimitive m s v := by
  have d (z : ℝ) : (modelPoly m s).derivative.eval z=deriv (model m s) z := by
    rw [modelPoly_derivative (by omega : 1 ≤ m),(model_deriv (by omega : 1 ≤ m) s z).deriv]
  simp only [prefixAction,primitive_eq hm,d]

/-- If a sample has exactly one crossing with the whole later profile
strictly higher, its two intrinsic actions have precisely the same
retained itinerary. -/
private theorem costs_at_single_entry {P g : ℝ[X]} {Y r : ℝ} (first : FirstCrossing P 1 Y r)
    (after : ∀ x>r, Y<P.eval x) (w : ∀ x, x*g.eval x=P.derivative.eval x) :
    upperCostAt P g Y=inwardAction P.eval g r ∧ incomingCost P g Y=inwardAction P.eval g r := by
  have value : P.eval r=Y := by simpa using first.hit
  have floor (x : ℝ) (hx : r≤x) : P.eval r≤P.eval x :=
    hx.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun lt => value ▸ (after x lt).le)
  have top : IsGreatest {x : ℝ | 0<x ∧ P.eval x=Y} r :=
    ⟨⟨first.radius,value⟩,fun x hx => le_of_not_gt (fun later => (after x later).ne' hx.2)⟩
  have minR : IsLeast (P.eval '' Ici r) (P.eval r) :=
    ⟨⟨r,self_mem_Ici,rfl⟩,by rintro _ ⟨x,hx,rfl⟩; exact floor x hx⟩
  have smooth : ContDiff ℝ 1 P.eval := by simpa using Polynomial.contDiff_aeval (𝕜:=ℝ) P 1
  have act := (ordinary_minimum_eq_capped g smooth (fun x => w x ▸ P.hasDerivAt x) first.radius.le le_rfl floor).1
  exact ⟨by rw [upperCostAt,first.firstEntry_eq,upperCost,postTurnHeight,minR.csInf_eq,← act],
    by rw [incomingCost,show largestEntry P Y=r from top.csSup_eq,← value,← act]⟩

def Reversal.heights {m : ℕ} {a : ℝ} (W : Reversal m a) : Fin 3 → ℝ := ![W.Y₁,W.Y₂,W.Y₃]

theorem Reversal.height_pos {m : ℕ} {a : ℝ} (W : Reversal m a) (i : Fin 3) : 0<W.heights i := by
  have first := W.levels.1
  have mid := first.trans (W.levels.2.1.trans (W.levels.2.2.1.trans W.levels.2.2.2.1))
  have high := mid.trans W.levels.2.2.2.2
  fin_cases i <;> first | exact first | exact mid | exact high

theorem Reversal.model_positive_costs {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ap : 0<a) (W : Reversal m a) :
    let P := modelPoly m a
    let M := modelPoly m (-a)
    ∀ i : Fin 3, let Y := W.heights i
      FirstCrossing P 1 Y (W.plus i) ∧ FirstCrossing M 1 Y (W.minus i) ∧
      upperCostAt P P.derivative.divX Y=incomingCost P P.derivative.divX Y ∧
      upperCostAt M M.derivative.divX Y=incomingCost M M.derivative.divX Y ∧
      0<(-1:ℝ)^i.val*(upperCostAt P P.derivative.divX Y-upperCostAt M M.derivative.divX Y) := by
  intro P M
  have mp : 1 ≤ m := by omega
  have positiveM : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have ps (x : ℝ) (xp : 0<x) : 0<P.derivative.eval x := by
    rw [show P=modelPoly m a from rfl,modelPoly_derivative mp]; unfold bend; positivity
  have plusMono : StrictMonoOn P.eval (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) P.continuous.continuousOn
    rw [interior_Ici]; intro x hx; rw [(P.hasDerivAt x).deriv]; exact ps x hx
  have pp := W.folds.1.trans W.folds.2.1
  have qp := pp.trans W.folds.2.2
  have md (x : ℝ) : deriv M.eval x=x^(m-1)*(((m:ℝ)+2)*(x-W.p)*(x-W.q)) := by
    rw [(M.hasDerivAt x).deriv,show M=modelPoly m (-a) from rfl,modelPoly_derivative mp,W.factor]
  have pieces : OneValley M.eval W.p W.q := by
    apply oneValley_of_derivative_signs pp W.folds.2.2 M.continuous
    · intro x hx; rw [md,mul_assoc ((m:ℝ)+2)]
      exact mul_pos (pow_pos hx.1 _) (mul_pos (by positivity) (mul_pos_of_neg_of_neg (sub_neg.mpr hx.2) (sub_neg.mpr (hx.2.trans W.folds.2.2))))
    · intro x hx; rw [md]; exact mul_neg_of_pos_of_neg (pow_pos (pp.trans hx.1) _) (mul_neg_of_pos_of_neg (mul_pos (by positivity) (sub_pos.mpr hx.1)) (sub_neg.mpr hx.2))
    · intro x hx; rw [md]; exact mul_pos (pow_pos (qp.trans hx) _) (mul_pos (mul_pos (by positivity) (sub_pos.mpr (W.folds.2.2.trans hx))) (sub_pos.mpr hx))
  have lands : M.eval W.landing=M.eval W.q := by simpa only [M,modelPoly_eval] using W.lands
  have floor (x : ℝ) (hx : W.landing≤x) : M.eval W.q≤M.eval x := by
    rcases le_total x W.p with lo|hi
    · exact lands ▸ pieces.firstRise.monotoneOn ⟨W.folds.1.le,W.folds.2.1.le⟩ ⟨W.folds.1.le.trans hx,lo⟩ hx
    · rcases le_total x W.q with atQ|past
      · exact pieces.descent.antitoneOn ⟨hi,atQ⟩ ⟨W.folds.2.2.le,le_rfl⟩ atQ
      · exact pieces.lastRise.monotoneOn self_mem_Ici past past
  have jump : RetainedPath M W.q [(W.landing,W.q)] :=
    ((RetainedPath.axis (P:=M)).rise W.folds.1.le (pieces.firstRise.monotoneOn.mono (Icc_subset_Icc_right W.folds.2.1.le))).jump
      (W.folds.2.1.trans W.folds.2.2).le lands.symm (fun x hx => lands.symm ▸ floor x hx.1)
  have small : W.minus 0<W.landing := W.minus_entries.2.1
  have early : W.Y₁<M.eval W.q := by simpa only [M,modelPoly_eval] using W.levels.2.1
  have peak : M.eval W.p<W.Y₂ := by simpa only [M,modelPoly_eval] using W.levels.2.2.2.1
  intro i
  let Y := W.heights i
  let u := W.plus i
  let v := W.minus i
  have up := W.plus_positive i
  have eP : P.eval u=Y := by simpa only [P,modelPoly_eval,u,Y,heights] using (W.entries i).1
  have eM : M.eval v=Y := by simpa only [M,modelPoly_eval,v,Y,heights] using (W.entries i).2
  have cP : FirstCrossing P 1 Y u := by
    refine ⟨up,by simpa using eP,?_,by simpa using ps u up⟩
    intro x hx; simpa using (plusMono hx.1 up.le hx.2).trans_eq eP
  have pc := costs_at_single_entry cP (fun x hx => eP ▸ plusMono up.le (up.trans hx).le hx) (model_weight hm a)
  have ppath := ((RetainedPath.axis (P:=P)).rise up.le (plusMono.monotoneOn.mono Icc_subset_Ici_self)).action (model_weight hm a)
  have vp : 0<v := by fin_cases i <;> first | exact W.minus_entries.1 | exact qp.trans W.minus_entries.2.2.1 | exact qp.trans W.minus_entries.2.2.2
  have slope : 0<M.derivative.eval v := by
    have tr := (W.transverse i).2
    rwa [← funext (modelPoly_eval m (-a)),((modelPoly m (-a)).hasDerivAt v).deriv] at tr
  have geom : (∀ x∈Ico 0 v, M.eval x<Y) ∧ (∀ x>v, Y<M.eval x) ∧
      inwardAction M.eval M.derivative.divX v=(if i=0 then actionPrimitive m (-a) v else retained m a W.landing W.q v) := by
    by_cases initial : i=0
    · subst i
      have pre : v<W.p := small.trans W.folds.2.1
      have action := ((RetainedPath.axis (P:=M)).rise vp.le (pieces.firstRise.monotoneOn.mono (Icc_subset_Icc_right pre.le))).action (model_weight hm (-a))
      refine ⟨fun x hx => (pieces.firstRise ⟨hx.1,(hx.2.trans pre).le⟩ ⟨vp.le,pre.le⟩ hx.2).trans_eq eM,?_,?_⟩
      · intro x hx; rcases le_total x W.landing with lo|later
        · exact eM ▸ pieces.firstRise ⟨vp.le,pre.le⟩ ⟨(vp.trans hx).le,lo.trans W.folds.2.1.le⟩ hx
        · exact early.trans_le (floor x later)
      · simpa only [ite_true,List.map_nil,List.sum_nil,sub_zero,M,model_prefix hm] using action.2
    · have later : W.q<v ∧ M.eval W.p<Y := by
        fin_cases i
        · exact (initial rfl).elim
        · exact ⟨W.minus_entries.2.2.1,peak⟩
        · exact ⟨W.minus_entries.2.2.2,peak.trans W.levels.2.2.2.2⟩
      have qv := later.1
      have action := (jump.rise qv.le (pieces.lastRise.monotoneOn.mono Icc_subset_Ici_self)).action (model_weight hm (-a))
      refine ⟨?_,fun x hx => eM ▸ pieces.lastRise qv.le (qv.trans hx).le hx,?_⟩
      · intro x hx; rcases le_total x W.p with low|high
        · exact (pieces.firstRise.monotoneOn ⟨hx.1,low⟩ ⟨pp.le,le_rfl⟩ low).trans_lt later.2
        · rcases le_total x W.q with mid|outer
          · exact (pieces.descent.antitoneOn ⟨le_rfl,W.folds.2.2.le⟩ ⟨high,mid⟩ high).trans_lt later.2
          · exact (pieces.lastRise outer qv.le hx.2).trans_eq eM
      · have dif := prefix_increment (P:=M) (by simpa only [zero_mul] using (model_weight hm (-a) 0).symm) W.landing W.q
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at action
        rw [ite_eq_right initial,retained,← model_prefix hm,← model_prefix hm,← model_prefix hm]
        linarith only [action.2,dif]
  have cM : FirstCrossing M 1 Y v := ⟨vp,by simpa using eM,by simpa using geom.1,by simpa using slope⟩
  have mc := costs_at_single_entry cM geom.2.1 (model_weight hm (-a))
  refine ⟨cP,cM,pc.1.trans pc.2.symm,mc.1.trans mc.2.symm,?_⟩
  rw [pc.1,mc.1,geom.2.2,ppath.2]
  simp only [List.map_nil,List.sum_nil,sub_zero,model_prefix hm]
  fin_cases i
  · simpa [u,v] using sub_pos.mpr W.small
  · simpa [u,v] using sub_pos.mpr W.middle
  · simpa [u,v] using sub_pos.mpr W.large

end ClassicalLienard.Well

