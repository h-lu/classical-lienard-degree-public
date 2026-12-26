module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.OcticPrefix
public import SparseLienard.MovingLevelSecant

public section

noncomputable section
namespace ClassicalLienard.Octic
open Polynomial Set Filter SparseLienard
open scoped Topology ContDiff
attribute [local irreducible] sideProfile

private def perturb (s t : ℝ) : ℝ[X] :=
  X^2+C (76/17 : ℝ)*X^4-C (220/51 : ℝ)*X^6+
  C (t*(60166953/4624))*(C (1/4 : ℝ)*X^4-C (1/6 : ℝ)*X^6)+
  C s*(B+C (g*t)*H)

private def tangentSlope (s t : ℝ) : ℝ[X] :=
  D+C t*Z+C s*(C 15*X-C (115/2 : ℝ)*X^3+C (91/2 : ℝ)*X^5+
    C (g*t)*(C 5*X^3-C (65/7 : ℝ)*X^5))

private theorem expansion (s t : ℝ) : sideProfile s t=E 0+C (t^2)*perturb s t := by
  apply Polynomial.funext; intro z
  simp [sideProfile,E,oddPart,perturb]; ring

private theorem tangent (s t z : ℝ) : (perturb s t).derivative.eval z=z*(tangentSlope s t).eval z := by
  simp [perturb,tangentSlope,D,Z,B,H,derivative_mul,derivative_pow]; ring

private def correction (s t z : ℝ) :=
  2*z*(R.eval z)^2*(tangentSlope s t).eval z+t^2*z*((tangentSlope s t).eval z)^2

private theorem correction_cont (s : ℝ) : Continuous (fun p : ℝ×ℝ => correction s p.1 p.2) := by
  simp only [correction,tangentSlope,eval_add,eval_sub,eval_mul,eval_C]; fun_prop

attribute [local irreducible] correction perturb tangentSlope prefixAction E R

private theorem prefix_expansion (s t x : ℝ) :
    prefixAction (sideProfile s t) x=prefixAction (E 0) x+t^2*(∫ z in (0:ℝ)..x,correction s t z) := by
  have d : (E 0).derivative.eval 0=0 := by rw [even_slope]; simp
  have sc : Continuous (correction s t) := (correction_cont s).comp (f:=fun z : ℝ => (t,z)) (continuous_const.prodMk continuous_id)
  rw [prefixAction,prefixAction,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
    ((energy_continuous d).intervalIntegrable ..) ((sc.const_mul _).intervalIntegrable ..)]
  apply intervalIntegral.integral_congr
  intro z _
  change ((sideProfile s t).derivative.eval z)^2/z = ((E 0).derivative.eval z)^2/z+t^2*correction s t z
  rw [expansion,derivative_add,derivative_C_mul,eval_add,eval_mul,eval_C,tangent,even_slope]
  simp only [correction,zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_mul,add_zero]
  by_cases eq : z=0
  · simp [eq]
  · field_simp; ring

/-- The height-33 root stays near z=2. The first variation of the actual
prefix includes both its moving endpoint and the deformation of the side. -/
private theorem high_branch (s : ℝ) :
    ∃ v : ℝ → ℝ, Tendsto v (𝓝 0) (𝓝 2) ∧
      (∀ᶠ t in 𝓝 0, (sideProfile s t).eval (v t)=33 ∧ 0<(sideProfile s t).derivative.eval (v t)) ∧
      Tendsto (fun t => (prefixAction (sideProfile s t) (v t)-prefixAction (E 0) 2)/t^2)
        (𝓝[>] (0:ℝ)) (𝓝 (-81*(perturb s 0).eval 2+∫ z in (0:ℝ)..2,correction s 0 z)) := by
  let F := fun p : ℝ×ℝ => (sideProfile s p.1).eval p.2-33
  have sm : ContDiff ℝ 1 F := by simp [F,sideProfile,E,oddPart,B,H]; fun_prop
  have baseValue : (E 0).eval 2=33 := by norm_num [E]
  have baseSlope : (E 0).derivative.eval 2=162 := by rw [even_slope]; norm_num [R]
  have dr : deriv (fun z => F (0,z)) 2≠0 := by
    change deriv (fun z => (sideProfile s 0).eval z-33) 2≠0
    rw [deriv_sub_const,((sideProfile s 0).hasDerivAt 2).deriv,expansion]
    simpa only [zero_pow (by decide : 2≠0),C_0,zero_mul,add_zero,baseSlope] using (by norm_num : (162:ℝ)≠0)
  obtain ⟨v,v0,vc,eq,_⟩ := PlanarDynamics.exists_contDiffAt_time_of_transverse (g:=F) (p:=(0:ℝ)) (T:=(2:ℝ))
    sm.contDiffAt (by simp [F,expansion,baseValue]) dr
  have near : Tendsto v (𝓝 0) (𝓝 2) := v0 ▸ vc.continuousAt.tendsto
  have order : Continuous (fun p : ℝ×ℝ => (sideProfile s p.1).derivative.eval p.2) := by
    simp only [expansion,derivative_add,derivative_C_mul,eval_add,eval_mul,eval_C,tangent,tangentSlope,eval_sub]; fun_prop
  have sign := ((order.tendsto (0,2)).comp (tendsto_id.prodMk_nhds near)).eventually_const_lt
    (by simp [expansion,baseSlope] : 0<(sideProfile s 0).derivative.eval 2)
  have entries : ∀ᶠ t in 𝓝 (0:ℝ), (sideProfile s t).eval (v t)=33 := eq.mono fun _ e => sub_eq_zero.mp e
  refine ⟨v,near,entries.and sign,?_⟩
  have pc : Continuous (fun p : ℝ×ℝ => (perturb s p.1).eval p.2) := by simp [perturb]; fun_prop
  have pl := ((pc.tendsto (0,2)).comp (tendsto_id.prodMk_nhds near)).neg.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have energy : Continuous (fun z : ℝ => ((E 0).derivative.eval z)^2/z) :=
    energy_continuous (by rw [even_slope]; simp)
  have obs : HasDerivAt (prefixAction (E 0)) ((162:ℝ)^2/2) 2 := by
    rw [← baseSlope]; unfold prefixAction; exact (energy.integral_hasStrictDerivAt 0 2).hasDerivAt
  have nn : ∀ᶠ t in 𝓝[>] (0:ℝ), t^2≠0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact pow_ne_zero _ (show 0<t from ht).ne'
  have motion := moving_level_observable ((E 0).hasDerivAt 2) obs (baseSlope.trans_ne (by norm_num))
    (near.mono_left nhdsWithin_le_nhds) pl nn (by
      filter_upwards [entries.filter_mono nhdsWithin_le_nhds] with t root
      rw [expansion,eval_add,eval_mul,eval_C] at root
      change (E 0).eval (v t)-(E 0).eval 2=t^2*(-(perturb s t).eval (v t))
      rw [baseValue]; linarith only [root])
  have prim := intervalIntegral.continuous_parametric_primitive_of_continuous (f:=correction s) (a₀:=(0:ℝ))
    (μ:=MeasureTheory.volume) (correction_cont s)
  have corr := ((prim.tendsto (0,2)).comp (tendsto_id.prodMk_nhds near)).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have sum := motion.add corr
  rw [baseSlope] at sum
  convert! sum.congr' _ using 2
  · dsimp; ring
  · filter_upwards [nn] with t tn
    have nz : t≠0 := by rintro rfl; norm_num at tn
    change (prefixAction (E 0) (v t)-prefixAction (E 0) 2)/t^2+(∫ z in (0:ℝ)..v t,correction s t z) = _
    rw [prefix_expansion]; field_simp; ring

private theorem high_constant :
    (-81*(perturb 1 0).eval 2+∫ z in (0:ℝ)..2,correction 1 0 z)-
    (-81*(perturb (-1) 0).eval 2+∫ z in (0:ℝ)..2,correction (-1) 0 z)=3888 := by
  have cont (s : ℝ) : Continuous (correction s 0) := (correction_cont s).comp (f:=fun z : ℝ => ((0:ℝ),z)) (continuous_const.prodMk continuous_id)
  let q : ℝ[X] := C (63/2 : ℝ)*X^13-C (243/2 : ℝ)*X^11+C (351/2 : ℝ)*X^9-
    C (225/2 : ℝ)*X^7+C 27*X^5
  have primitive (z : ℝ) : q.derivative.eval z=correction 1 0 z-correction (-1) 0 z := by
    simp [q,correction,tangentSlope,R,D,derivative_mul]; ring
  have delta := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=2)
    (fun z _ => primitive z ▸ q.hasDerivAt z) (((cont 1).sub (cont (-1))).intervalIntegrable ..)
  change (∫ z in (0:ℝ)..2,correction 1 0 z-correction (-1) 0 z) = _ at delta
  rw [intervalIntegral.integral_sub ((cont 1).intervalIntegrable ..) ((cont (-1)).intervalIntegrable ..)] at delta
  norm_num [q] at delta
  norm_num [perturb,B]
  linarith only [delta]

theorem high_prefix_comparison :
    ∃ p q : ℝ → ℝ, Tendsto p (𝓝 0) (𝓝 2) ∧ Tendsto q (𝓝 0) (𝓝 2) ∧
      (∀ᶠ t in 𝓝 0, (sideProfile 1 t).eval (p t)=33 ∧ (sideProfile (-1) t).eval (q t)=33 ∧
        0<(sideProfile 1 t).derivative.eval (p t) ∧ 0<(sideProfile (-1) t).derivative.eval (q t)) ∧
      Tendsto (fun t => (prefixAction (sideProfile 1 t) (p t)-prefixAction (sideProfile (-1) t) (q t))/t^2)
        (𝓝[>] (0:ℝ)) (𝓝 (3888:ℝ)) := by
  obtain ⟨p,pc,hp,pp⟩ := high_branch 1
  obtain ⟨q,qc,hq,qq⟩ := high_branch (-1)
  have sum := pp.sub qq
  rw [high_constant] at sum
  refine ⟨p,q,pc,qc,?_,sum.congr' ?_⟩
  · filter_upwards [hp,hq] with t ht hv; exact ⟨ht.1,hv.1,ht.2,hv.2⟩
  · filter_upwards with t
    ring

end ClassicalLienard.Octic

