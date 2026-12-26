module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.DirectShot
import all ClassicalLienard.DirectShot

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
open private reflected_direct from ClassicalLienard.DirectShot
attribute [local irreducible] field turnPotential turnRadius chart radialChart
set_option maxHeartbeats 1000000

theorem direct_marks {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (gm : 2 < m) (jm : j < m)
    (jp : 1 < j) (even : Even m) (cp : 0<P.leadingCoeff) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (b M σ : ℝ) (side : σ=1 ∨ σ= -1) (D : DescendingCuts (crest m P.leadingCoeff) 1) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M,
      let F := chart P m j b R⁻¹ w
      let ε := (R/R^m)^2
      ∃ x∈Icc D.left D.cut, ∃ S : DescendingMark F ε σ 1 x, S.lower= -(1/2) ∧
        S.reference=referenceHeight P m j b R 1 σ w ∧
        |(S.flight.path S.time 1-(-(1/2)))/(2/R^(m-j))|≤D.cut/(2*R^(j-1)) ∧
        D.buffer≤turnRadius F ε σ S.reference ∧ turnRadius F ε σ S.reference≤D.cut ∧
        ε≤turnPotential F ε σ S.reference-turnPotential F ε σ S.upper := by
  let E := crest m P.leadingCoeff
  have geom := crest_geometry (m:=m) (by omega) cp
  have peak : 0<2*P.leadingCoeff/((m:ℝ)+2) := by positivity
  obtain ⟨a,⟨ap,ea⟩,_⟩ := geom.2.2.2 (-(5/8)) (by linarith only [peak])
  obtain ⟨v,⟨vp,ev⟩,_⟩ := geom.2.2.2 (-(3/4)) (by linarith only [peak])
  have fall := geom.2.1
  have dc := (D.interval.trans D.separated).trans D.finite
  have cut := D.beyond.trans dc
  have cc := zero_lt_one.trans cut
  have la : D.left<a := by
    by_contra! bad
    have e := fall.antitoneOn ap.le D.beyond.le bad
    linarith only [e,ea,D.left_pos]
  have av : a<v := by
    by_contra! bad
    have e := fall.antitoneOn vp.le ap.le bad
    linarith only [e,ea,ev]
  have vc : v<D.cut := by
    by_contra! bad
    have e := fall.antitoneOn cut.le vp.le bad
    linarith only [e,ev,D.barrier]
  have low {t x : ℝ} (tp : 1≤t) (hx : x∈Icc 0 t) : min 0 (E t)≤E x := by
    rcases le_or_gt x 1 with le|gt
    · have asc := geom.1.monotoneOn (left_mem_Icc.mpr zero_le_one) ⟨hx.1,le⟩ hx.1
      have axis : crest m P.leadingCoeff 0=0 := by simp [crest,zero_pow (show m≠0 by omega)]
      exact (min_le_left ..).trans (axis ▸ asc)
    · exact (min_le_right ..).trans (fall.antitoneOn gt.le tp hx.2)
  let tol := min (1/16:ℝ) (-1-E D.cut)
  have tolP : 0<tol := lt_min (by norm_num) (sub_pos.mpr D.barrier)
  have speed : Tendsto (fun R : ℝ => R/R^m) atTop (𝓝 0) := by
    have inv : Tendsto (fun R : ℝ => 1/R^(m-1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
    apply inv.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    rw [show R^m=R^(m-1)*R by rw [← pow_succ]; congr 1; omega]; field_simp
  have gap : 0<(v^2-a^2)/2 := by
    have p := (sq_lt_sq₀ (zero_lt_one.trans ap).le (zero_lt_one.trans vp).le).mpr av
    linarith only [p]
  have slow := (speed.mul_const D.cut).eventually_lt_const (by norm_num : (0:ℝ)*D.cut<1/8)
  have long := (speed.pow 2).eventually_lt_const (by simpa using gap : (0:ℝ)^2<(v^2-a^2)/2)
  filter_upwards [chart_marks degree (by omega) jm even zero focus b M 0 zero_lt_one D,
    regular_chart_crest degree (by omega) jm even cp b M σ side D,
    chart_uniform degree jm even b M D.cut tolP,slow,long,eventually_gt_atTop (0:ℝ)] with R marks crests close tiny length rp
  intro w hw F ε
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have p := pow_pos rp m
  have ep := sq_pos_of_pos (div_pos rp p)
  have sqr : Real.sqrt ε=R/R^m := Real.sqrt_sq (div_pos rp p).le
  have f := chart_focus degree jm zero focus rp b w
  obtain ⟨_,_,T,_,past,stop,_⟩ := marks w hw σ side 0 (by simp)
  have near (x : ℝ) (hx : x∈Icc 0 D.cut) : |F.eval (σ*x)-E x|<tol := close w hw σ side x hx
  have small : tol≤1/16 := min_le_left .. 
  have left (x : ℝ) (hx : x∈Icc 0 D.left) : -F.eval (σ*x)≤1/8 := by
    have e := low D.beyond.le hx
    rw [min_eq_left D.left_pos.le] at e
    linarith only [e,(abs_lt.mp (near x ⟨hx.1,hx.2.trans dc.le⟩)).1,small]
  have cap (x : ℝ) (hx : x∈Icc 0 v) : -F.eval (σ*x)≤7/8 := by
    have e := low vp.le hx
    change min 0 (crest m P.leadingCoeff v)≤E x at e
    rw [ev,min_eq_right (by norm_num)] at e
    linarith only [e,(abs_lt.mp (near x ⟨hx.1,hx.2.trans vc.le⟩)).1,small]
  have wa : F.eval (σ*a)< -(1/2) := by
    have ne := (abs_lt.mp (near a ⟨(zero_lt_one.trans ap).le,(av.trans vc).le⟩)).2
    change F.eval (σ*a)-crest m P.leadingCoeff a<tol at ne
    linarith only [ne,ea,small]
  have outer : F.eval (σ*D.cut)< -1 := by
    linarith only [(abs_lt.mp (near D.cut (right_mem_Icc.mpr cc.le))).2,(min_le_right (1/16:ℝ) (-1-E D.cut) : tol≤ -1-E D.cut)]
  obtain ⟨x,hx,S,lower,ref,err,later,endR,lg⟩ := reflected_direct f.1 f.2 ep unit
    (fun x => radialChart_eval P m j b σ R⁻¹ x w) (crests w hw).some (zero_lt_one.trans D.beyond) la av vc left wa cap outer
    (by change Real.sqrt ε*D.cut<1/8; rwa [sqr]) length.le T.refFlight past.le stop
  refine ⟨x,hx,S,lower,ref.trans T.reference_eq,?_,later,endR,lg⟩
  rw [sub_neg_eq_add,abs_div,abs_of_pos (div_pos (by norm_num) (pow_pos rp _))]
  have powers : R^m=R^(m-j)*(R^(j-1)*R) := by rw [← pow_succ,← pow_add]; congr 1; omega
  apply (div_le_div_of_nonneg_right err (div_pos (by norm_num) (pow_pos rp (m-j))).le).trans_eq
  rw [sqr,powers]; field_simp

end ClassicalLienard.Cap

