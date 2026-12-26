module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.QuadraticCore
public import SparseLienard.LocalLaunch

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard Hilbert16Target
open scoped Topology ContDiff
attribute [local irreducible] field lowerHit

/-- The first upper-to-lower flight of the linear focus, in the original
physical coordinates, with either orientation of time. -/
theorem linear_focus_half {c σ ν : ℝ} (unit : σ*σ=1) (wp : 0<ν) (freq : ν^2=1-c^2/4) :
    Nonempty (HalfFlight (field (C c*X) 1) σ 1 (-Real.exp ((-σ*c/2)*(Real.pi/ν)))) := by
  let k := -σ*c/2
  let e := fun t => Real.exp (k*t)
  let sn := fun t => Real.sin (ν*t)
  let cs := fun t => Real.cos (ν*t)
  let γ := fun t : ℝ => ![(σ/ν)*(e t*sn t), e t*(cs t-(k/ν)*sn t)]
  let T := Real.pi/ν
  have last : ν*T=Real.pi := by dsimp [T]; field_simp
  have tp : 0<T := div_pos Real.pi_pos wp
  refine ⟨⟨T,γ,tp,zero_lt_one,neg_lt_zero.mpr (Real.exp_pos _),?_,?_,?_,?_⟩⟩
  · ext i; fin_cases i <;> simp [γ,e,sn,cs,axis]
  · ext i; fin_cases i <;> simp [γ,e,sn,cs,last,axis,T,k]
  · intro t _
    have de : HasDerivAt e (e t*k) t := by simpa [e] using ((hasDerivAt_id t).const_mul k).exp
    have ds : HasDerivAt sn (cs t*ν) t := by simpa [sn,cs] using ((hasDerivAt_id t).const_mul ν).sin
    have dc : HasDerivAt cs (-sn t*ν) t := by simpa [sn,cs] using ((hasDerivAt_id t).const_mul ν).cos
    apply hasDerivWithinAt_pi.mpr
    intro i
    fin_cases i
    · convert! ((de.mul ds).const_mul (σ/ν)).hasDerivWithinAt using 1
      change σ*(fieldValue (field (C c*X) 1) (γ t) 0) = _
      rw [field_x,eval_mul,eval_C,eval_X]
      change σ*(e t*(cs t-(k/ν)*sn t)-c*((σ/ν)*(e t*sn t))) =
        (σ/ν)*((e t*k)*sn t+e t*(cs t*ν))
      dsimp only [k]; field_simp; ring
    · convert! (de.mul (dc.sub (ds.const_mul (k/ν)))).hasDerivWithinAt using 1
      change σ*(fieldValue (field (C c*X) 1) (γ t) 1) = _
      rw [field_y]
      change σ*(-1*((σ/ν)*(e t*sn t))) =
        (e t*k)*(cs t-(k/ν)*sn t)+e t*((-sn t*ν)-(k/ν)*(cs t*ν))
      have sqσ : σ^2=1 := by simpa [pow_two] using unit
      dsimp only [k]; field_simp
      ring_nf
      rw [sqσ,freq]
      ring
  · intro t ht
    change 0<σ*((σ/ν)*(e t*sn t))
    have angle : 0 < sn t := Real.sin_pos_of_pos_of_lt_pi (mul_pos wp ht.1) ((mul_lt_mul_of_pos_left ht.2 wp).trans_eq last)
    rw [← mul_assoc,← mul_div_assoc,unit]
    exact mul_pos (div_pos zero_lt_one wp) (mul_pos (Real.exp_pos _) angle)

private def amplitude (Q : ℝ[X]) (h : ℝ) := X*Q.comp (C h*X)

private theorem amplitude_smooth (Q : ℝ[X]) :
    ContDiff ℝ ∞ (fun p : ℝ×Plane => fieldValue (field (amplitude Q p.1) 1) p.2) := by
  have qc : ContDiff ℝ ∞ Q.eval := by simpa using Polynomial.contDiff_aeval (𝕜:=ℝ) Q ∞
  apply contDiff_pi.mpr
  intro i; fin_cases i
  · change ContDiff ℝ ∞ (fun z : ℝ×Plane => fieldValue (field (amplitude Q z.1) 1) z.2 0)
    simp only [field_x,amplitude,eval_mul,eval_X,eval_C,eval_comp]; fun_prop
  · change ContDiff ℝ ∞ (fun z : ℝ×Plane => fieldValue (field (amplitude Q z.1) 1) z.2 1)
    simp only [field_y]; fun_prop

theorem focus_half_normalization {P : ℝ[X]} (zero : P.eval 0=0) {σ ν : ℝ} (unit : σ*σ=1)
    (wp : 0<ν) (freq : ν^2=1-(P.derivative.eval 0)^2/4) :
    ∃ B : ℝ → ℝ, B 0 = -Real.exp ((-σ*P.derivative.eval 0/2)*(Real.pi/ν)) ∧ ContinuousAt B 0 ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), Nonempty (HalfFlight (field P 1) σ h (h*B h)) := by
  obtain ⟨Q,rfl⟩ := X_dvd_iff.mpr (P.coeff_zero_eq_eval_zero.trans zero)
  have atZero : (X*Q).derivative.eval 0=Q.eval 0 := by simp [derivative_mul]
  rw [atZero] at freq ⊢
  have eq : amplitude Q 0=C (Q.eval 0)*X := by
    apply Polynomial.funext; intro x
    simp only [amplitude,eval_mul,eval_X,eval_C,eval_comp,zero_mul]; ring
  obtain ⟨H⟩ := linear_focus_half unit wp freq
  rw [← eq] at H
  have nz : σ≠0 := fun z => by simp [z] at unit
  obtain ⟨B,_,b0,_,bc,_,fly⟩ := continue_half (fun h => field (amplitude Q h) 1)
    (amplitude_smooth Q) H nz (by simp [amplitude]) (by simp [amplitude])
  have embed : ContinuousAt (fun h : ℝ => (h,(1:ℝ))) 0 := (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨fun h => B (h,1),b0,bc.continuousAt.comp (f:=fun h : ℝ => (h,(1:ℝ))) embed,?_⟩
  filter_upwards [(embed.tendsto.mono_left nhdsWithin_le_nhds).eventually fly,self_mem_nhdsWithin] with h ht hp
  have pos : 0<h := hp
  obtain ⟨G,_⟩ := ht
  have changeScale : rescaled (amplitude Q h) h h=X*Q := by
    apply Polynomial.funext; intro x
    simp only [eval_rescaled,amplitude,eval_mul,eval_comp,eval_X,eval_C]
    rw [show h*(x/h)=x by field_simp]
    field_simp
  exact ⟨by simpa [changeScale,pos.ne'] using G.rescale pos pos⟩

/-- At a repelling linear focus the sign holds on a punctured interval of
actual physical launches. The two half-flights are taken in one field. -/
theorem small_displacement_of_repelling_focus {P : ℝ[X]} (zero : P.eval 0=0)
    (focus : -2<P.derivative.eval 0) (unstable : P.derivative.eval 0<0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Bilateral P h ∧ 0<displacement P h := by
  let c := P.derivative.eval 0
  let ν := Real.sqrt (1-c^2/4)
  have w2 : 0 < 1-c^2/4 := by
    have q := mul_pos (show 0<c+2 by dsimp [c]; linarith) (show 0<2-c by dsimp [c]; linarith)
    nlinarith
  have wp : 0<ν := Real.sqrt_pos.mpr w2
  have freq : ν^2=1-c^2/4 := Real.sq_sqrt w2.le
  obtain ⟨R,r,rc,rf⟩ := focus_half_normalization zero (σ:=1) (by norm_num) wp freq
  obtain ⟨L,l,lc,lf⟩ := focus_half_normalization zero (σ:=-1) (by norm_num) wp freq
  have order : R 0<L 0 := by
    rw [r,l,neg_lt_neg_iff,Real.exp_lt_exp]
    apply mul_lt_mul_of_pos_right _ (div_pos Real.pi_pos wp)
    linarith
  filter_upwards [rf,lf,(rc.eventually_lt lc order).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with h right left lt hp
  have pos : 0<h := hp
  constructor
  · intro σ hs
    rcases (show σ=1 ∨ σ= -1 by simpa using hs) with rfl|rfl
    · exact ⟨_,right⟩
    · exact ⟨_,left⟩
  · rw [displacement,lowerHit_eq left.some,lowerHit_eq right.some]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left lt pos)

theorem core_small_displacement {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    {η L a : ℝ} (rot : a ∈ Ioo (-1) 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Bilateral (quadraticCore P η L a) h ∧ 0<displacement (quadraticCore P η L a) h := by
  have sl : (quadraticCore P η L a).derivative.eval 0=a := by
    simp only [quadraticCore,tilt,derivative_add,derivative_C_mul_X,eval_add,eval_C,
      derivative_rescaled_eval,zero_div,slope,mul_zero,zero_add]
  apply small_displacement_of_repelling_focus (P := quadraticCore P η L a) (by simp [core_eval,zero])
  · rw [sl]; linarith only [rot.1]
  · rw [sl]; exact rot.2

end ClassicalLienard

