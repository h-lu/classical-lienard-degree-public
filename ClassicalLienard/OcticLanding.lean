module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.OcticFolds
import all ClassicalLienard.OcticLayer

public section

noncomputable section
namespace ClassicalLienard.Octic
open Polynomial Set Filter
open scoped Topology ContDiff
open private slice_smooth from ClassicalLienard.OcticLayer
attribute [local irreducible] sideProfile layer

/-- A transverse root also persists when the target level moves with the
parameter, as it does at the height of the outer minimum. -/
theorem moving_entry {s x b : ℝ} {y : ℝ → ℝ} (hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 b))
    (hit : SplitCubic.curve (-2+s) (-8*s) x=b) (reg : 0<3*x^2-2+s) :
    ∃ v : ℝ → ℝ, Tendsto v (𝓝[>] (0:ℝ)) (𝓝 x) ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      (sideProfile s t).eval (1+t*v t)=(E t).eval 1+3*t^3*y t ∧ 0<(sideProfile s t).derivative.eval (1+t*v t) := by
  let F := fun p : (ℝ×ℝ)×ℝ => layer s p.1.1 p.2-p.1.2
  have sm : ContDiff ℝ ∞ F := ((layer_smooth s).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub (contDiff_snd.comp contDiff_fst)
  have dr : deriv (fun z => F ((0,b),z)) x ≠ 0 := by
    change deriv (fun z => layer s 0 z-b) x≠0
    simpa only [deriv_sub_const,layer_slope_zero] using reg.ne'
  obtain ⟨v,vb,vc,eq,_⟩ := PlanarDynamics.exists_contDiffAt_time_of_transverse (g:=F) (p:=((0:ℝ),b)) (T:=x)
    (sm.contDiffAt.of_le (by simp)) (sub_eq_zero.mpr ((layer_zero s x).trans hit)) dr
  have id0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have pair := id0.prodMk_nhds hy
  have conv : Tendsto (fun t => v (t,y t)) (𝓝[>] (0:ℝ)) (𝓝 x) := vb ▸ vc.continuousAt.tendsto.comp pair
  have slopes := ((slice_smooth (f:=layer s) (layer_smooth s)).continuous.tendsto (0,x)).comp (id0.prodMk_nhds conv)
  refine ⟨_,conv,?_⟩
  filter_upwards [pair.eventually eq,slopes.eventually_const_lt (show 0<deriv (layer s 0) x by rwa [layer_slope_zero]),self_mem_nhdsWithin] with t solved regular tp
  have pos : 0<t := tp
  have er : layer s t (v (t,y t)) = y t := sub_eq_zero.mp solved
  exact ⟨by rw [layer_identity,er], by rw [layer_slope s _ pos.ne']; exact mul_pos (by positivity) regular⟩

/-- The actual outer minimum lands at a unique inner radius. Its deleted
action has the cubic limit used in the incoming and upper action lists. -/
theorem landing_with_action {s : ℝ} (side : s=1 ∨ s= -1) :
    let k := Real.sqrt ((2-s)/3)
    ∃ p q r : ℝ → ℝ, Tendsto (fun t => (r t-1)/t) (𝓝[>] (0:ℝ)) (𝓝 (-2*k)) ∧
      Tendsto (fun t => (∫ z in r t..q t, ((sideProfile s t).derivative.eval z)^2/z)/(9*t^5))
        (𝓝[>] (0:ℝ)) (𝓝 (SplitCubic.action (-2+s) k - SplitCubic.action (-2+s) (-2*k))) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0<r t ∧ r t<p t ∧ p t<q t ∧
        0<(sideProfile s t).derivative.eval (r t) ∧
        (sideProfile s t).eval (r t)=(sideProfile s t).eval (q t) ∧
        (∀ z>0, (sideProfile s t).derivative.eval z=0 ↔ z=p t ∨ z=q t) ∧
        ∀ z∈Ioo 0 (p t), (sideProfile s t).eval z=(sideProfile s t).eval (q t) → z=r t := by
  intro k
  have ds : 0<(2-s)/3 := by rcases side with rfl|rfl <;> norm_num
  have kp : 0<k := Real.sqrt_pos.mpr ds
  have sq : k^2=(2-s)/3 := Real.sq_sqrt ds.le
  obtain ⟨p,q,_,_,_,_,pc,qc,_,lower,folds⟩ := all_folds side
  let y := fun t => ((sideProfile s t).eval (q t)-(E t).eval 1)/(3*t^3)
  have curve : SplitCubic.curve (-2+s) (-8*s) (-2*k)= -8*s-2*k^3 := by
    unfold SplitCubic.curve; nlinarith only [congrArg (fun u : ℝ => u*k) sq]
  obtain ⟨u,uc,enter⟩ := moving_entry (y:=y) lower curve (by nlinarith only [sq,sq_pos_of_pos kp])
  let r := fun t => 1+t*u t
  have id0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have rc : Tendsto r (𝓝[>] (0:ℝ)) (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (id0.mul uc)
  have normalized : Tendsto (fun t => (r t-1)/t) (𝓝[>] (0:ℝ)) (𝓝 (-2*k)) := by
    apply uc.congr'
    filter_upwards [self_mem_nhdsWithin] with t tp
    have pos : 0<t := tp
    dsimp only [r]; field_simp; ring
  have action := local_action s uc qc
  refine ⟨p,q,r,normalized,action.congr' ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t tp
    have pos : 0<t := tp
    rw [show 1+t*((q t-1)/t)=q t by field_simp; ring]
  · have order := uc.eventually_lt pc (show -2*k < -k by linarith)
    filter_upwards [enter,folds,rc.eventually_const_lt (by norm_num : (0:ℝ)<1),order,self_mem_nhdsWithin] with t entry all rp below tp
    have pos : 0<t := tp
    have cancel : t*((p t-1)/t)=p t-1 := by field_simp
    have lt : r t<p t := by
      have inequality := mul_lt_mul_of_pos_left below pos
      change t*u t < t*((p t-1)/t) at inequality
      rw [cancel] at inequality; dsimp only [r]; linarith
    have eq : (sideProfile s t).eval (r t)=(sideProfile s t).eval (q t) := by
      change (sideProfile s t).eval (1+t*u t)=_
      rw [entry.1]; dsimp only [y]; field_simp; ring
    refine ⟨rp,lt,all.2.1,entry.2,eq,all.2.2.2.2,?_⟩
    have unique {a b : ℝ} (ap : 0<a) (ab : a<b) (bp : b<p t) (equal : (sideProfile s t).eval a=(sideProfile s t).eval b) : False := by
      obtain ⟨z,hz,crit⟩ := exists_deriv_eq_zero ab (sideProfile s t).continuous.continuousOn equal
      have loc := (all.2.2.2.2 z (ap.trans hz.1)).mp (((sideProfile s t).hasDerivAt z).deriv.symm.trans crit)
      rcases loc with e|e <;> linarith only [e,hz.2,bp,all.2.1]
    intro z hz same
    rcases lt_trichotomy z (r t) with less|equal|more
    · exact (unique hz.1 less lt (same.trans eq.symm)).elim
    · exact equal
    · exact (unique rp more hz.2 (eq.trans same.symm)).elim

end ClassicalLienard.Octic

