module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.WellInterior

public section

noncomputable section
namespace ClassicalLienard.Well
open Set Filter
open scoped Topology

private def term (i j : ℕ) (z : ℝ) := (i:ℝ)*j/(i+j-2:ℕ)*z^(i+j-2)
private def slopeN (i : ℕ) (z : ℝ) := (i:ℝ)*z^(i-1)

private theorem term_deriv {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (z : ℝ) :
    HasDerivAt (term i j) (slopeN i z*slopeN j z/z) z := by
  have n : 0 < i+j-2 := by omega
  have dn : (↑(i+j-2):ℝ) ≠ 0 := by exact_mod_cast n.ne'
  convert! (hasDerivAt_pow (i+j-2) z).const_mul ((i:ℝ)*j/(i+j-2:ℕ)) using 1
  by_cases zz : z=0
  · simp [zz,zero_pow (by omega : i+j-2-1 ≠ 0)]
  · unfold slopeN
    field_simp
    rw [mul_comm z,← pow_succ,← pow_add]; congr 1; omega

private def three (k j l : ℕ) (s t z : ℝ) := z^k+s*t*z^j+t^2*z^l
private def threeAction (k j l : ℕ) (s t z : ℝ) :=
  term k k z + 2*s*t*term k j z +
    t^2*(s^2*term j j z+2*term k l z+2*s*t*term j l z+t^2*term l l z)

private theorem three_integral {k j l : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j) (hl : 2 ≤ l) (s t x : ℝ) :
    (∫ z in (0:ℝ)..x, (deriv (three k j l s t) z)^2/z) = threeAction k j l s t x := by
  let D := fun z => (deriv (three k j l s t) z)^2/z
  have dz (z : ℝ) : deriv (three k j l s t) z = slopeN k z+s*t*slopeN j z+t^2*slopeN l z :=
    (((hasDerivAt_pow k z).add ((hasDerivAt_pow j z).const_mul (s*t))).add
      ((hasDerivAt_pow l z).const_mul (t^2))).deriv
  have primitive (z : ℝ) : HasDerivAt (threeAction k j l s t) (D z) z := by
    convert! (((term_deriv hk hk z).add ((term_deriv hk hj z).const_mul (2*s*t))).add
      (((((term_deriv hj hj z).const_mul (s^2)).add ((term_deriv hk hl z).const_mul 2)).add
        ((term_deriv hj hl z).const_mul (2*s*t))).add ((term_deriv hl hl z).const_mul (t^2)) |>.const_mul (t^2))) using 1
    unfold D; rw [dz]; ring
  have cont : Continuous D := by
    let B := fun (i : ℕ) (z : ℝ) => (i:ℝ)*z^(i-2)
    have fac (i : ℕ) (hi : 2 ≤ i) (z : ℝ) : slopeN i z = z*B i z := by
      unfold slopeN B; rw [show i-1=i-2+1 by omega,pow_succ]; ring
    have eq : D = fun z => z*(B k z+s*t*B j z+t^2*B l z)^2 := by
      funext z; unfold D; rw [dz,fac k hk,fac j hj,fac l hl]
      by_cases zz : z=0
      · simp [zz]
      · field_simp
    rw [eq]; dsimp [B]; fun_prop
  change (∫ z in (0:ℝ)..x, D z) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => primitive z) (cont.intervalIntegrable ..)]
  simp [threeAction,term,zero_pow (by omega : k+k-2≠0),zero_pow (by omega : k+j-2≠0),
    zero_pow (by omega : j+j-2≠0),zero_pow (by omega : k+l-2≠0),
    zero_pow (by omega : j+l-2≠0),zero_pow (by omega : l+l-2≠0)]

private theorem unit_branch {k j l : ℕ} (hk : 2 ≤ k) (s : ℝ) :
    ∃ x : ℝ → ℝ, x 0=1 ∧ HasDerivAt x (-s/k) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), three k j l s t (x t)=1 := by
  let f := fun p : ℝ×ℝ => three k j l s p.1 p.2-1
  have smooth : ContDiff ℝ 1 f := by unfold f three; fun_prop
  have kp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have nz : deriv (fun t => f (0,t)) 1 ≠ 0 := by
    simp only [f,three,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero]
    rw [((hasDerivAt_pow k 1).sub_const 1).deriv]; simpa using kp.ne'
  obtain ⟨x,x0,xc,root,_⟩ := PlanarDynamics.exists_contDiffAt_time_of_transverse (g:=f) (p:=(0:ℝ)) (T:=(1:ℝ))
    smooth.contDiffAt (by simp [f,three]) nz
  have dx := xc.differentiableAt (by simp) |>.hasDerivAt
  have dd := (((dx.pow k).add (((hasDerivAt_id (0:ℝ)).const_mul s).mul (dx.pow j))).add
    (((hasDerivAt_pow 2 (0:ℝ)).mul (dx.pow l)))).sub_const 1
  have same : (fun t => three k j l s t (x t)-1) =ᶠ[𝓝 0] fun _ => 0 := root
  change HasDerivAt (fun t => three k j l s t (x t)-1) _ 0 at dd
  have equation := (dd.congr_of_eventuallyEq same.symm).unique (hasDerivAt_const (0:ℝ) 0)
  simp [x0] at equation
  have solved : deriv x 0 = -s/(k:ℝ) := (eq_div_iff kp.ne').mpr (by linarith only [equation,mul_comm (k:ℝ) (deriv x 0)])
  exact ⟨x,x0,solved ▸ dx,root.mono (fun _ e => sub_eq_zero.mp e)⟩

private theorem action_on_branch {k j l : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j) {s : ℝ} {x : ℝ → ℝ}
    (base : x 0=1) (dx : HasDerivAt x (-s/k) 0) :
    HasDerivAt (fun t => threeAction k j l s t (x t)) (-k*s+2*s*((k:ℝ)*j/(k+j-2:ℕ))) 0 := by
  let rest := fun t => s^2*term j j (x t)+2*term k l (x t)+2*s*t*term j l (x t)+t^2*term l l (x t)
  have xd := dx.differentiableAt
  have smooth : DifferentiableAt ℝ rest 0 := by unfold rest term; fun_prop
  have a := (term_deriv hk hk (x 0)).comp 0 dx
  have b := ((hasDerivAt_id (0:ℝ)).const_mul (2*s)).mul ((term_deriv hk hj (x 0)).comp 0 dx)
  have tail := (hasDerivAt_pow 2 (0:ℝ)).mul smooth.hasDerivAt
  convert! (a.add b).add tail using 1
  simp only [Function.comp_apply,base,term,slopeN,one_pow,mul_one,div_one,id_eq,mul_zero,zero_mul,add_zero,zero_pow (by decide : 2≠0)]
  have kp : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k≠0)
  field_simp
  ring

/-- A family of actual equal-height entries on the two perturbed monomials,
with positive squared-slope action difference when j-k+2>0. -/
private theorem monomial_samples {k j l : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j) (hl : 2 ≤ l) (order : k < j+2)
    {a : ℝ} (ap : 0<a) :
    ∃ x v : ℝ → ℝ, Tendsto x (𝓝 0) (𝓝 1) ∧ Tendsto v (𝓝 0) (𝓝 1) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), three k j l a t (x t)=1 ∧ three k j l (-a) t (v t)=1 ∧
        (∫ z in (0:ℝ)..v t, (deriv (three k j l (-a) t) z)^2/z) <
        ∫ z in (0:ℝ)..x t, (deriv (three k j l a t) z)^2/z := by
  obtain ⟨x,xb,dx,xx⟩ := unit_branch (j:=j) (l:=l) hk a
  obtain ⟨v,vb,dv,vv⟩ := unit_branch (j:=j) (l:=l) hk (-a)
  have test := (action_on_branch (l:=l) hk hj xb dx).sub (action_on_branch (l:=l) hk hj vb dv)
  let D := fun t => threeAction k j l a t (x t)-threeAction k j l (-a) t (v t)
  have atZero : D 0=0 := by simp [D,threeAction,xb,vb]
  have nn : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have gp : 0 < ((j:ℝ)+2)-(k:ℝ) := by apply sub_pos.mpr; exact_mod_cast order
  have den : (0:ℝ) < ↑(k+j-2) := by exact_mod_cast (by omega : 0 < k+j-2)
  have cv : (↑(k+j-2):ℝ)=(k:ℝ)+j-2 := by rw [Nat.cast_sub (by omega),Nat.cast_add]; norm_num
  have positive : 0 < deriv D 0 := by
    rw [show deriv D 0=_ from test.deriv]
    have eq : -(k:ℝ)*a+2*a*((k:ℝ)*j/(k+j-2:ℕ))-(-k*(-a)+2*(-a)*((k:ℝ)*j/(k+j-2:ℕ))) =
        (2*a*(k:ℝ)*((j:ℝ)+2-k))/(k+j-2:ℕ) := by field_simp [den.ne']; rw [cv]; ring
    rw [eq]; positivity
  have signed := eventually_nhdsWithin_sign_eq_of_deriv_pos positive atZero
  refine ⟨x,v,xb ▸ dx.continuousAt.tendsto,vb ▸ dv.continuousAt.tendsto,?_⟩
  filter_upwards [signed.filter_mono nhdsWithin_le_nhds,xx.filter_mono nhdsWithin_le_nhds,
    vv.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t sign lt rt tp
  have dt := sign_eq_one_iff.mp (sign.trans (by simp [sign_pos (show 0<t from tp)]))
  rw [three_integral hk hj hl,three_integral hk hj hl]
  exact ⟨lt,rt,sub_pos.mp dt⟩

private theorem rescale_action {f g : ℝ → ℝ} {R S : ℝ} (rp : 0<R) (sp : 0<S)
    (fd : Differentiable ℝ f) (gd : Differentiable ℝ g) (eq : ∀ z, f (R*z)=S*g z) (x : ℝ) :
    (∫ z in (0:ℝ)..R*x, (deriv f z)^2/z) =
      (S/R)^2 * ∫ v in (0:ℝ)..x, (deriv g v)^2/v := by
  have integ (v : ℝ) : R*((deriv f (R*v))^2/(R*v))=(S/R)^2*((deriv g v)^2/v) := by
    have h := (fd (R*v)).hasDerivAt.comp v ((hasDerivAt_id v).const_mul R)
    have z := (gd v).hasDerivAt.const_mul S
    have d : deriv f (R*v)*R=S*deriv g v := by
      apply (show HasDerivAt (fun v => S*g v) (deriv f (R*v)*R) v from by
        simpa only [Function.comp_def,eq,id_eq,mul_one] using h).unique z
    rw [(eq_div_iff rp.ne').mpr d]
    by_cases vv : v=0
    · simp [vv]
    · field_simp
  have changeVar := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=x) (fun z => (deriv f z)^2/z) R
  rw [mul_zero,smul_eq_mul] at changeVar
  rw [← changeVar,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun v _ => integ v)

private theorem scale_sample {m k j l : ℕ} {t R S a x v : ℝ} (rp : 0<R) (sp : 0<S)
    (eq : ∀ s z, model m s (R*z)=S*three k j l s t z)
    (tests : three k j l a t x=1 ∧ three k j l (-a) t v=1 ∧
      (∫ z in (0:ℝ)..v, (deriv (three k j l (-a) t) z)^2/z) <
      ∫ z in (0:ℝ)..x, (deriv (three k j l a t) z)^2/z) :
    model m a (R*x)=S ∧ model m (-a) (R*v)=S ∧
      (∫ z in (0:ℝ)..R*v, (deriv (model m (-a)) z)^2/z) <
      ∫ z in (0:ℝ)..R*x, (deriv (model m a) z)^2/z := by
  have sc (s z : ℝ) := rescale_action rp sp (f:=model m s) (g:=three k j l s t)
    (by unfold model; fun_prop) (by unfold three; fun_prop) (eq s) z
  rw [eq,eq,tests.1,tests.2.1,mul_one,sc,sc]
  exact ⟨rfl,rfl,mul_lt_mul_of_pos_left tests.2.2 (sq_pos_of_pos (div_pos sp rp))⟩

theorem small_positive_action {m : ℕ} (hm : 2 ≤ m) {a B cut : ℝ} (ap : 0<a) (bp : 0<B) (cp : 0<cut) :
    ∃ Y x v : ℝ, 0<Y ∧ Y<B ∧ 0<x ∧ v ∈ Ioo 0 cut ∧ model m a x=Y ∧ model m (-a) v=Y ∧
      (∫ z in (0:ℝ)..v, (deriv (model m (-a)) z)^2/z) < ∫ z in (0:ℝ)..x, (deriv (model m a) z)^2/z := by
  obtain ⟨x,v,xc,vc,samples⟩ := monomial_samples (k:=m) (j:=m+1) (l:=m+2) hm (by omega) (by omega) (by omega) ap
  have height : Tendsto (fun t : ℝ => t^m) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_pow (by omega : m≠0)] using (tendsto_id (x:=𝓝 (0:ℝ))).pow m
  have scaled : Tendsto (fun t => t*v t) (𝓝 0) (𝓝 0) := by simpa using (tendsto_id (x:=𝓝 (0:ℝ))).mul vc
  have size := (height.eventually_lt_const bp).and ((scaled.eventually_lt_const cp).and
    ((tendsto_const_nhds.eventually_lt xc zero_lt_one).and (tendsto_const_nhds.eventually_lt vc zero_lt_one)))
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ts,small,low,xp,vp⟩ := (pos.and
    (samples.and (size.filter_mono nhdsWithin_le_nhds))).exists
  have tp : 0<t := ht
  have sc := scale_sample (m:=m) tp (pow_pos tp m) (fun s z => by
    unfold model three; simp only [mul_pow,pow_add]; ring) ts
  exact ⟨t^m,t*x t,t*v t,pow_pos tp m,small,mul_pos tp xp,⟨mul_pos tp vp,low⟩,sc⟩

theorem large_positive_action {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ap : 0<a) (B cut : ℝ) :
    ∃ Y x v : ℝ, B<Y ∧ 0<x ∧ cut<v ∧ model m a x=Y ∧ model m (-a) v=Y ∧
      (∫ z in (0:ℝ)..v, (deriv (model m (-a)) z)^2/z) < ∫ z in (0:ℝ)..x, (deriv (model m a) z)^2/z := by
  obtain ⟨x,v,xc,vc,samples⟩ := monomial_samples (k:=m+2) (j:=m+1) (l:=m) (by omega) (by omega) hm (by omega) ap
  have invT : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have height := (tendsto_pow_atTop (α:=ℝ) (by omega : m+2≠0)).comp invT
  have scaled := invT.atTop_mul_pos zero_lt_one (vc.mono_left nhdsWithin_le_nhds)
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ts,high,far,xp⟩ := (pos.and (samples.and ((height.eventually_gt_atTop B).and
    ((scaled.eventually_gt_atTop cut).and ((tendsto_const_nhds.eventually_lt xc zero_lt_one).filter_mono nhdsWithin_le_nhds))))).exists
  have tp : 0<t := ht
  have sc := scale_sample (m:=m) (inv_pos.mpr tp) (pow_pos (inv_pos.mpr tp) (m+2)) (fun s z => by
    unfold model three; simp only [mul_pow,pow_add,inv_pow]; field_simp; ring) ts
  exact ⟨t⁻¹^(m+2),t⁻¹*x t,t⁻¹*v t,high,mul_pos (inv_pos.mpr tp) xp,far,sc⟩

end ClassicalLienard.Well
