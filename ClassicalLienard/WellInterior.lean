module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.WellAction
public import SparseLienard.Persistence

@[expose] public section

noncomputable section
namespace ClassicalLienard.Well
open Set Filter
open scoped Topology

def bend (m : ℕ) (a z : ℝ) := (m:ℝ)+a*(m+1)*z+(m+2)*z^2

theorem model_deriv {m : ℕ} (hm : 1 ≤ m) (a z : ℝ) :
    HasDerivAt (model m a) (z^(m-1)*bend m a z) z := by
  have power : z^m=z^(m-1)*z := by rw [← pow_succ,Nat.sub_add_cancel hm]
  convert! (hasDerivAt_pow m z).mul (((hasDerivAt_const z (1:ℝ)).add ((hasDerivAt_id z).const_mul a)).add (hasDerivAt_pow 2 z)) using 1
  simp only [Pi.add_apply,id_eq,bend,power]
  ring

def actionPrimitive (m : ℕ) (a x : ℝ) :=
  ∫ z in (0:ℝ)..x, z^(2*m-3)*(bend m a z)^2

theorem primitive_continuous (m : ℕ) : Continuous (fun p : ℝ×ℝ => actionPrimitive m p.1 p.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (s:=Prod.snd)
  · unfold Function.uncurry bend; fun_prop
  · exact continuous_snd

theorem density_formula {m : ℕ} (hm : 2 ≤ m) (a z : ℝ) :
    z^(2*m-3)*(bend m a z)^2 = (deriv (model m a) z)^2/z := by
  rw [(model_deriv (by omega : 1 ≤ m) a z).deriv,mul_pow,← pow_mul]
  by_cases hz : z=0
  · simp [hz,zero_pow (by omega : 2*m-3≠0)]
  · apply (eq_div_iff hz).mpr
    rw [mul_right_comm,← pow_succ,show 2*m-3+1=(m-1)*2 by omega]

theorem primitive_eq {m : ℕ} (hm : 2 ≤ m) (a x : ℝ) : actionPrimitive m a x =
    ∫ z in (0:ℝ)..x, (deriv (model m a) z)^2/z :=
  intervalIntegral.integral_congr (fun z _ => density_formula hm a z)

theorem primitive_difference {m : ℕ} (hm : 2 ≤ m) (a q v : ℝ) :
    actionPrimitive m a v-actionPrimitive m a q = ∫ z in q..v, (deriv (model m a) z)^2/z := by
  have cont : Continuous (fun z : ℝ => z^(2*m-3)*(bend m a z)^2) := by unfold bend; fun_prop
  rw [← intervalIntegral.integral_congr (f := fun z => z^(2*m-3)*(bend m a z)^2)
    (fun z _ => density_formula hm a z)]
  exact sub_eq_iff_eq_add.mpr (by
    rw [add_comm]; exact (intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable ..) (cont.intervalIntegrable ..)).symm)

private theorem fold_branch (m : ℕ) {x : ℝ} (zero : bend m (-2) x=0)
    (simple : -2*((m:ℝ)+1)+2*(m+2)*x ≠ 0) :
    ∃ z : ℝ → ℝ, z 2 = x ∧ ContinuousAt z 2 ∧ ∀ᶠ a in 𝓝 (2:ℝ), bend m (-a) (z a)=0 := by
  let f := fun p : ℝ×ℝ => bend m (-p.1) p.2
  have smooth : ContDiff ℝ 1 f := by unfold f bend; fun_prop
  have derivative := (((hasDerivAt_const x (m:ℝ)).add ((hasDerivAt_id x).const_mul ((-2:ℝ)*(m+1)))).add
    ((hasDerivAt_pow 2 x).const_mul ((m:ℝ)+2))).deriv
  have nz : deriv (fun t => f (2,t)) x ≠ 0 := by
    change deriv (bend m (-2)) x ≠ 0
    change deriv (bend m (-2)) x = _ at derivative
    rw [derivative]
    convert simple using 1; norm_num; ring
  obtain ⟨z,atTwo,sm,eq,_⟩ := PlanarDynamics.exists_contDiffAt_time_of_transverse (g:=f) (p:=(2:ℝ)) (T:=x) smooth.contDiffAt zero nz
  exact ⟨z,atTwo,sm.continuousAt,eq⟩

private theorem level_branch {m : ℕ} (hm : 1 ≤ m) {s x Y : ℝ} (zero : model m (s*2) x=Y)
    (simple : x^(m-1)*bend m (s*2) x ≠ 0) :
    ∃ z : ℝ×ℝ → ℝ, z (2,Y)=x ∧ ContinuousAt z (2,Y) ∧
      ∀ᶠ p in 𝓝 ((2,Y):ℝ×ℝ), model m (s*p.1) (z p)=p.2 := by
  let f := fun p : (ℝ×ℝ)×ℝ => model m (s*p.1.1) p.2-p.1.2
  have smooth : ContDiff ℝ 1 f := by unfold f model; fun_prop
  have nz : deriv (fun t => f ((2,Y),t)) x ≠ 0 := by
    change deriv (fun t => model m (s*2) t-Y) x ≠ 0
    rwa [((model_deriv hm (s*2) x).sub_const Y).deriv]
  obtain ⟨z,base,sm,eq,_⟩ := PlanarDynamics.exists_contDiffAt_time_of_transverse (g:=f) (p:=((2,Y):ℝ×ℝ)) (T:=x) smooth.contDiffAt (sub_eq_zero.mpr zero) nz
  exact ⟨z,base,sm.continuousAt,eq.mono (fun _ e => sub_eq_zero.mp e)⟩

private theorem model_at_two (d : ℕ) {s : ℝ} (ss : s=1 ∨ s= -1) (x : ℝ) :
    model (2*d) (s*2) x = (rootHeight d s x)^2 := by
  simp only [model,rootHeight,mul_pow,mul_comm 2 d,pow_mul]
  rcases ss with rfl|rfl <;> ring

/-- At every a just below two there is an actual height above the local
maximum at which even the outer retained minus interval outweighs the whole
plus interval. Both entry radii and both folds solve the actual polynomial equations. -/
theorem middle_level {d : ℕ} (hd : 4 ≤ d) :
    ∀ᶠ a in 𝓝[<] (2:ℝ), 0<a ∧ ∃ p q Y u v : ℝ,
      0<p ∧ p<q ∧ q<v ∧ 0<u ∧ bend (2*d) (-a) p=0 ∧ bend (2*d) (-a) q=0 ∧
      (∀ z, bend (2*d) (-a) z=((2*d:ℕ)+2:ℝ)*(z-p)*(z-q)) ∧
      0 < model (2*d) (-a) q ∧ model (2*d) (-a) p < Y ∧
      model (2*d) a u=Y ∧ model (2*d) (-a) v=Y ∧
      (∫ x in (0:ℝ)..u, (deriv (model (2*d) a) x)^2/x) <
        ∫ x in q..v, (deriv (model (2*d) (-a)) x)^2/x := by
  let m := 2*d
  let p₀ : ℝ := (d:ℝ)/(d+1)
  let Y₀ := (criticalHeight d)^2
  have dm : 2 ≤ m := by dsimp [m]; omega
  have dp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0<d)
  have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have pp : 0<p₀ := div_pos dp (by positivity)
  have p1 : p₀<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have pzero : bend m (-2) p₀=0 := by dsimp [bend,p₀,m]; push_cast; field_simp; ring
  have ps : -2*((m:ℝ)+1)+2*(m+2)*p₀ ≠ 0 := by
    have eq : -2*((m:ℝ)+1)+2*(m+2)*p₀ = -2 := by dsimp [p₀,m]; push_cast; field_simp; ring
    rw [eq]; norm_num
  obtain ⟨p,pbase,pc,pzero⟩ := fold_branch m pzero ps
  obtain ⟨q,qbase,qc,qzero⟩ := fold_branch m (x:=1) (by unfold bend; ring) (by linarith)
  have oldMax : model m (-2) p₀=Y₀ := by
    rw [show (-2:ℝ)=(-1)*2 by norm_num,model_at_two d (.inr rfl)]
    change (p₀^d*(p₀+(-1)))^2 = ((p₀^d)/((d:ℝ)+1))^2
    have eq : p₀+(-1) = -1/((d:ℝ)+1) := by dsimp [p₀]; field_simp; ring
    rw [eq]; ring
  let Y := fun a : ℝ => model m (-a) (p a)+(2-a)
  have ybase : Y 2=Y₀ := by simp only [Y,pbase,sub_self,add_zero,oldMax]
  have yc : ContinuousAt Y 2 := by dsimp [Y,model]; fun_prop
  obtain ⟨x,v,xp,vp,hx,hv,strict⟩ := retained_endpoint hd
  have plus : model m (1*2) x=Y₀ := by rw [model_at_two d (.inl rfl),hx]
  have minus : model m ((-1)*2) v=Y₀ := by rw [model_at_two d (.inr rfl),hv]
  have posbend : 0 < bend m (1*2) x := by unfold bend; positivity
  have negbend : 0 < bend m ((-1)*2) v := by
    have e : bend m ((-1)*2) v = (v-1)*(((m:ℝ)+2)*v-m) := by unfold bend; ring
    rw [e]; apply mul_pos (sub_pos.mpr vp)
    nlinarith only [mul_pos (add_pos mp (by norm_num : (0:ℝ)<2)) (sub_pos.mpr vp)]
  obtain ⟨U,u0,uc,uRoot⟩ := level_branch (by omega : 1 ≤ m) plus (mul_pos (pow_pos xp _) posbend).ne'
  obtain ⟨V,v0,vc,vRoot⟩ := level_branch (by omega : 1 ≤ m) minus (mul_pos (pow_pos (zero_lt_one.trans vp) _) negbend).ne'
  let z := fun a : ℝ => (a,Y a)
  have zc : Tendsto z (𝓝 2) (𝓝 ((2,Y₀):ℝ×ℝ)) := by simpa only [z,id_eq,ybase] using (continuousAt_id.prodMk yc).tendsto
  have pu : Tendsto (fun a => U (z a)) (𝓝 2) (𝓝 x) := u0 ▸ uc.tendsto.comp zc
  have pv : Tendsto (fun a => V (z a)) (𝓝 2) (𝓝 v) := v0 ▸ vc.tendsto.comp zc
  have pq := pc.eventually_lt qc (by simpa only [pbase,qbase] using p1)
  have qv := qc.tendsto.eventually_lt pv (by simpa only [qbase] using vp)
  have pa := continuousAt_const.eventually_lt pc (by simpa only [pbase] using pp)
  have ux := tendsto_const_nhds.eventually_lt pu xp
  have prim := primitive_continuous m
  have A := (prim.tendsto (2,x)).comp (tendsto_id.prodMk_nhds pu)
  have B := (prim.tendsto (-2,v)).comp (tendsto_id.neg.prodMk_nhds pv)
  have C := (prim.tendsto (-2,1)).comp (tendsto_id.neg.prodMk_nhds (qbase ▸ qc.tendsto))
  have str : actionPrimitive m 2 x < actionPrimitive m (-2) v-actionPrimitive m (-2) 1 := by
    simpa only [primitive_eq dm 2 x,primitive_difference dm] using strict
  have all := A.eventually_lt (B.sub C) str
  have localFacts := (pzero.and (qzero.and (pq.and (qv.and (pa.and (ux.and ((zc.eventually uRoot).and ((zc.eventually vRoot).and all))))))))
  filter_upwards [localFacts.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (eventually_gt_nhds (by norm_num : (0:ℝ)<2)).filter_mono nhdsWithin_le_nhds] with a facts below ap
  obtain ⟨pz,qz,order,far,ppos,upos,pr,mr,test⟩ := facts
  have ah : a < 2 := below
  have qp := ppos.trans order
  have fact (z : ℝ) : bend m (-a) z=((m:ℝ)+2)*(z-p a)*(z-q a) := by
    have s : -a*((m:ℝ)+1)+((m:ℝ)+2)*(p a+q a)=0 := by
      apply (mul_eq_zero.mp (show (p a-q a)*(-a*((m:ℝ)+1)+((m:ℝ)+2)*(p a+q a))=0 by
        unfold bend at pz qz; linear_combination pz-qz)).resolve_left (sub_ne_zero.mpr order.ne)
    unfold bend at pz ⊢
    linear_combination pz + (z-p a)*s
  have positive : 0 < model m (-a) (q a) := by
    unfold model; apply mul_pos (pow_pos qp _)
    nlinarith only [sq_nonneg (q a-1),mul_pos (sub_pos.mpr ah) qp]
  exact ⟨ap,p a,q a,Y a,U (z a),V (z a),ppos,order,far,upos,pz,qz,fact,positive,
    by dsimp [Y]; linarith,by simpa only [z,one_mul] using pr,by simpa only [z,neg_one_mul] using mr,
    by
      change actionPrimitive m a (U (z a)) < actionPrimitive m (-a) (V (z a))-actionPrimitive m (-a) (q a) at test
      rwa [primitive_difference dm,primitive_eq dm] at test⟩

end ClassicalLienard.Well
