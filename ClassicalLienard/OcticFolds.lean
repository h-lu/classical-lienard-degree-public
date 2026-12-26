module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.OcticAction
public import SparseLienard.CriticalPortrait

public section

noncomputable section
namespace ClassicalLienard.Octic
open Set Filter Polynomial
open scoped Topology
set_option maxHeartbeats 680000

/-- Homogeneous coordinates for z in the positive half-line: y=z/(1+z).
The endpoint y=1 records the leading term at infinity. -/
private def term (i : ℕ) : ℝ[X] := X^i*(1-X)^(6-i)
private def base : ℝ[X] := C (9/4 : ℝ)*X^2*(1-C 2*X)^2
private def correction (s t : ℝ) : ℝ[X] :=
  C 2*term 0+C (304/17 : ℝ)*term 2-C (440/17 : ℝ)*term 4+
  C (t*(60166953/4624))*(term 2-term 4)+
  C s*(C 15*term 1-C (115/2:ℝ)*term 3+C (91/2:ℝ)*term 5+
    C (g*t)*(C 5*term 3-C (65/7:ℝ)*term 5))
private def shape (s t : ℝ) := base+C (t^2)*correction s t

private theorem shape_identity (s t : ℝ) {z : ℝ} (zp : 0≤z) :
    (sideProfile s t).derivative.eval z = z*(1+z)^6*(shape s t).eval (z/(1+z)) := by
  have nz : 1+z≠0 := by positivity
  simp [shape,base,correction,term,sideProfile,E,oddPart,B,H,g,derivative_mul,derivative_pow]
  field_simp
  ring

private theorem shape_cont (s : ℝ) : Continuous (fun p : ℝ×ℝ => (shape s p.1).eval p.2) ∧
    Continuous (fun p : ℝ×ℝ => (correction s p.1).eval p.2) ∧
    Continuous (fun p : ℝ×ℝ => (shape s p.1).derivative.derivative.eval p.2) := by
  simp only [shape,correction,derivative_add,derivative_sub,derivative_C_mul,eval_add,eval_mul,eval_C,eval_sub]
  exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

private def left : ℝ := 49/100
private def right : ℝ := 51/100

private theorem base_pos {y : ℝ} (nz : y≠0) (other : y≠1/2) : 0<base.eval y := by
  have ne : 1-2*y≠0 := by intro z; apply other; linarith
  simp only [base,eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one]
  positivity

attribute [local irreducible] shape correction base sideProfile

private theorem shape_control (s : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ),
    (∀ y ∈ Icc 0 left ∪ Icc right 1, 0<(shape s t).eval y) ∧
    (∀ y ∈ Icc left right, 0<(shape s t).derivative.derivative.eval y) := by
  obtain ⟨sc,cc,dd⟩ := shape_cont s
  have off : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y∈Icc 0 left ∪ Icc right 1,
      0<(shape s t).eval y ∨ 0<(correction s t).eval y := by
    apply (isCompact_Icc.union isCompact_Icc).eventually_forall_of_forall_eventually
    intro y hy
    rcases eq_or_ne y 0 with rfl|nz
    · exact ((cc.continuousAt (x:=(0,(0:ℝ)))).eventually_const_lt (by norm_num [correction,term] : 0<(correction s 0).eval 0)).mono fun _ h => Or.inr h
    · have other : y≠1/2 := by
        intro eq; subst y
        rcases hy with hl|hr
        · norm_num [left] at hl
        · norm_num [right] at hr
      have pos : 0<(shape s 0).eval y := by simpa [shape] using base_pos nz other
      exact ((sc.continuousAt (x:=(0,y))).eventually_const_lt pos).mono fun _ h => Or.inl h
  have inside : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y∈Icc left right, 0<(shape s t).derivative.derivative.eval y := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    apply (dd.continuousAt (x:=(0,y))).eventually_const_lt
    have l : 49/100≤y := hy.1
    change 0<(shape s 0).derivative.derivative.eval y
    simp [shape,base,derivative_mul,derivative_pow]
    nlinarith only [sq_nonneg (y-1/2),l]
  filter_upwards [off.filter_mono nhdsWithin_le_nhds,inside.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t outside convex tp
  refine ⟨fun y hy => ?_,convex⟩
  rcases outside y hy with pos|pert
  · exact pos
  · have bp : 0≤base.eval y := by simp [base]; positivity
    have tp' : 0<t := tp
    simpa only [shape,eval_add,eval_mul,eval_C] using add_pos_of_nonneg_of_pos bp (mul_pos (sq_pos_of_pos tp') pert)

private theorem no_three {Q : ℝ[X]} (curv : ∀ y ∈ Icc left right, 0<Q.derivative.derivative.eval y)
    {x y z : ℝ} (hx : x∈Icc left right) (hz : z∈Icc left right) (xy : x<y) (yz : y<z)
    (qx : Q.eval x=0) (qy : Q.eval y=0) (qz : Q.eval z=0) : False := by
  have inc : StrictMonoOn Q.derivative.eval (Icc left right) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) Q.derivative.continuous.continuousOn
    intro u hu; rw [interior_Icc] at hu
    rw [(Q.derivative.hasDerivAt u).deriv]; exact curv u ⟨hu.1.le,hu.2.le⟩
  obtain ⟨a,ha,da⟩ := exists_deriv_eq_zero xy Q.continuous.continuousOn (qx.trans qy.symm)
  obtain ⟨b,hb,db⟩ := exists_deriv_eq_zero yz Q.continuous.continuousOn (qy.trans qz.symm)
  have lt := inc (show a∈Icc left right from ⟨hx.1.trans ha.1.le, (ha.2.trans yz).le.trans hz.2⟩)
    ⟨(hx.1.trans xy.le).trans hb.1.le,hb.2.le.trans hz.2⟩ (ha.2.trans hb.1)
  change Q.derivative.eval a < Q.derivative.eval b at lt
  rwa [← (Q.hasDerivAt a).deriv,← (Q.hasDerivAt b).deriv,da,db,lt_self_iff_false] at lt

private theorem at_most_two (s : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y z : ℝ, 0<x → x<y → y<z →
    (sideProfile s t).derivative.eval x=0 → (sideProfile s t).derivative.eval y=0 →
      (sideProfile s t).derivative.eval z=0 → False := by
  filter_upwards [shape_control s] with t h
  let v := fun z : ℝ => z/(1+z)
  have inside {z : ℝ} (zp : 0<z) (crit : (sideProfile s t).derivative.eval z=0) :
      v z ∈ Icc left right ∧ (shape s t).eval (v z)=0 := by
    have den : 0<1+z := by linarith
    have vz : v z ∈ Icc 0 1 := ⟨(div_pos zp den).le, (div_le_one den).mpr (by linarith)⟩
    rw [shape_identity s t zp.le] at crit
    have eq : (shape s t).eval (v z)=0 := (mul_eq_zero.mp crit).resolve_left (mul_pos zp (pow_pos den _)).ne'
    refine ⟨⟨?_,?_⟩,eq⟩
    · by_contra! small
      exact (h.1 _ (.inl ⟨vz.1,small.le⟩)).ne' eq
    · by_contra! large
      exact (h.1 _ (.inr ⟨large.le,vz.2⟩)).ne' eq
  have inc {x y : ℝ} (xp : 0<x) (lt : x<y) : v x<v y := by
    apply (div_lt_div_iff₀ (by positivity : 0<1+x) (by linarith : 0<1+y)).mpr
    nlinarith only [lt]
  intro x y z xp xy yz qx qy qz
  obtain ⟨ix,ex⟩ := inside xp qx
  obtain ⟨_,ey⟩ := inside (xp.trans xy) qy
  obtain ⟨iz,ez⟩ := inside ((xp.trans xy).trans yz) qz
  exact no_three h.2 ix iz (inc xp xy) (inc (xp.trans xy) yz) ex ey ez

/-- For each signed octic profile the two folds of the cubic layer are
all its positive critical points. Their curvatures have opposite signs
and both heights converge to 3/32. -/
theorem all_folds {s : ℝ} (side : s=1 ∨ s= -1) :
    ∃ p q : ℝ → ℝ, Tendsto p (𝓝 0) (𝓝 1) ∧ Tendsto q (𝓝 0) (𝓝 1) ∧
      Tendsto (fun t => (sideProfile s t).eval (p t)) (𝓝 0) (𝓝 (3/32 : ℝ)) ∧
      Tendsto (fun t => (sideProfile s t).eval (q t)) (𝓝 0) (𝓝 (3/32 : ℝ)) ∧
      Tendsto (fun t => (p t-1)/t) (𝓝[>] (0:ℝ)) (𝓝 (-Real.sqrt ((2-s)/3))) ∧
      Tendsto (fun t => (q t-1)/t) (𝓝[>] (0:ℝ)) (𝓝 (Real.sqrt ((2-s)/3))) ∧
      Tendsto (fun t => ((sideProfile s t).eval (p t)-(E t).eval 1)/(3*t^3)) (𝓝[>] (0:ℝ))
        (𝓝 (-8*s+2*(Real.sqrt ((2-s)/3))^3)) ∧
      Tendsto (fun t => ((sideProfile s t).eval (q t)-(E t).eval 1)/(3*t^3)) (𝓝[>] (0:ℝ))
        (𝓝 (-8*s-2*(Real.sqrt ((2-s)/3))^3)) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0<p t ∧ p t<q t ∧
        (sideProfile s t).derivative.derivative.eval (p t)<0 ∧ 0<(sideProfile s t).derivative.derivative.eval (q t) ∧
        ∀ z>0, (sideProfile s t).derivative.eval z=0 ↔ z=p t ∨ z=q t := by
  let k := Real.sqrt ((2-s)/3)
  have d : 0<(2-s)/3 := by rcases side with rfl|rfl <;> norm_num
  have kp : 0<k := Real.sqrt_pos.mpr d
  have sq : k^2=(2-s)/3 := Real.sq_sqrt d.le
  obtain ⟨l,lc,lc',la⟩ := local_fold (s:=s) (b:= -k) (by nlinarith only [sq]) (neg_ne_zero.mpr kp.ne')
  obtain ⟨r,rc,rc',ra⟩ := local_fold (s:=s) (b:=k) (by linarith only [sq]) kp.ne'
  let p := fun t => 1+t*l t
  let q := fun t => 1+t*r t
  have coordinates {f : ℝ → ℝ} {u : ℝ} (h : Tendsto f (𝓝 0) (𝓝 u)) : Tendsto (fun t => 1+t*f t) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_id.mul h)
  have values {f : ℝ → ℝ} (h : Tendsto f (𝓝 0) (𝓝 1)) :
      Tendsto (fun t => (sideProfile s t).eval (f t)) (𝓝 0) (𝓝 (3/32 : ℝ)) := by
    have cont : Continuous (fun z : ℝ×ℝ => (sideProfile s z.1).eval z.2) := by
      simp [sideProfile,E,oddPart,B,H]; fun_prop
    have at0 : (sideProfile s 0).eval 1 = 3/32 := by norm_num [sideProfile,E,oddPart,B,H]
    have path : Tendsto (fun t : ℝ => (sideProfile s t).eval (f t)) (𝓝 0) (𝓝 ((sideProfile s 0).eval 1)) :=
      (cont.tendsto (0,1)).comp (tendsto_id.prodMk_nhds h)
    rwa [at0] at path
  have pl : Tendsto p (𝓝 0) (𝓝 1) := coordinates lc
  have ql : Tendsto q (𝓝 0) (𝓝 1) := coordinates rc
  have height {v₀ : ℝ} {v : ℝ → ℝ} (vc : Tendsto v (𝓝 0) (𝓝 v₀)) :
      Tendsto (fun t => ((sideProfile s t).eval (1+t*v t)-(E t).eval 1)/(3*t^3)) (𝓝[>] (0:ℝ))
        (𝓝 (SplitCubic.curve (-2+s) (-8*s) v₀)) := by
    have lim := ((layer_smooth s).continuous.tendsto (0,v₀)).comp (tendsto_id.prodMk_nhds vc)
    change Tendsto (fun t : ℝ => layer s t (v t)) _ (𝓝 (layer s 0 v₀)) at lim
    rw [layer_zero] at lim
    apply (lim.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t tp
    have pos : 0<t := tp
    rw [layer_identity]; field_simp; ring
  have upper : SplitCubic.curve (-2+s) (-8*s) (-k)= -8*s+2*k^3 := by
    unfold SplitCubic.curve; nlinarith only [congrArg (fun u : ℝ => u*k) sq]
  have lower : SplitCubic.curve (-2+s) (-8*s) k= -8*s-2*k^3 := by
    unfold SplitCubic.curve; nlinarith only [congrArg (fun u : ℝ => u*k) sq]
  have chart {v : ℝ → ℝ} {a : ℝ} (h : Tendsto v (𝓝 0) (𝓝 a)) :
      Tendsto (fun t => (1+t*v t-1)/t) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    apply (h.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t tp
    have pos : 0<t := tp
    field_simp; ring
  refine ⟨p,q,pl,ql,values pl,values ql,chart lc,chart rc,upper ▸ height lc,lower ▸ height rc,?_⟩
  filter_upwards [pl.eventually_const_lt (by norm_num : (0:ℝ)<1) |>.filter_mono nhdsWithin_le_nhds,
    (lc.eventually_lt rc (neg_lt_self kp)).filter_mono nhdsWithin_le_nhds,lc',rc',
    la.eventually_lt_const (by linarith : 6*(-k)<0),ra.eventually_const_lt (by linarith : 0<6*k),
    at_most_two s,self_mem_nhdsWithin] with t pp order lp rq cl cr all tp
  have pos : 0<t := tp
  have ordered : p t<q t := add_lt_add_right (mul_lt_mul_of_pos_left order pos) 1
  have arg : 0<3*t := by positivity
  refine ⟨pp,ordered,neg_of_div_neg_left cl arg.le,(div_pos_iff_of_pos_right arg).mp cr,?_⟩
  intro z zp
  constructor
  · intro root
    by_contra! neither
    rcases lt_or_gt_of_ne neither.1 with less|more
    · exact all z (p t) (q t) zp less ordered root lp rq
    · rcases lt_or_gt_of_ne neither.2 with less|more'
      · exact all (p t) z (q t) pp more less lp root rq
      · exact all (p t) (q t) z pp ordered more' lp rq root
  · rintro (rfl|rfl)
    · exact lp
    · exact rq

theorem positive_on_ray {s : ℝ} (side : s=1 ∨ s= -1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z>0, 0<(sideProfile s t).eval z := by
  obtain ⟨p,q,_,_,pv,qv,_,_,_,_,folds⟩ := all_folds side
  filter_upwards [folds,(pv.eventually_const_lt (by norm_num : (0:ℝ)<3/32)).filter_mono nhdsWithin_le_nhds,
    (qv.eventually_const_lt (by norm_num : (0:ℝ)<3/32)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/15)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t all pp qp small tp
  have pos : 0<t := tp
  obtain ⟨ed,ec,od,_⟩ := seed_degrees pos small
  have low : (C s*oddPart t).natDegree < (E t).natDegree := (natDegree_C_mul_le ..).trans_lt (by omega)
  have deg : 0<(sideProfile s t).degree := natDegree_pos_iff_degree_pos.mp (by
    rw [sideProfile,natDegree_add_eq_left_of_natDegree_lt low,ed]; decide)
  have lc : 0≤(sideProfile s t).leadingCoeff := by
    rw [sideProfile,leadingCoeff_add_of_degree_lt' (degree_lt_degree low),leadingCoeff,ed,ec]; norm_num
  apply SparseLienard.positive_of_positive_critical_values (by simp [sideProfile,E,oddPart,B,H])
    ((sideProfile s t).tendsto_atTop_of_leadingCoeff_nonneg deg lc)
  intro x xp critical
  rcases (all.2.2.2.2 x xp).mp critical with eq|eq
  · simpa only [eq] using pp
  · simpa only [eq] using qp

end ClassicalLienard.Octic

