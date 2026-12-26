module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.Octic
public import ClassicalLienard.SplitCubic
public import SparseLienard.Persistence

public section

noncomputable section
namespace ClassicalLienard.Octic
open Polynomial Set Filter
open scoped Topology ContDiff

@[expose] public section -- compatibility: public reduction
def sideProfile (s t : ℝ) := E t + C s*oddPart t
end -- compatibility: public reduction

/-- The cubic chart uses z=1+t v. Its potential coordinate is
v+t v²/2, so its limiting cubic is the one in Appendix B. -/
theorem layer_coordinate {t : ℝ} (nt : t ≠ 0) (v : ℝ) :
    (((1+t*v)^2-1)/2)/t=v+t*v^2/2 := by field_simp; ring

private def remainder (s t v : ℝ) :=
  v*(1241*s*v-10710*s+306*v^3-1254*v)/102 +
  t*(v^2*(1629960*s*v-18207000*s+156060*v^3-948736*v-180500859)/41616 +
  t*(v^3*(786080*s*v-12380760*s+32946*v^3-278528*v-140389557)/13872 +
  t*(v^4*(2312000*s*v-56320320*s+41616*v^3-478720*v-541502577)/55488 +
  t*(v^5*(1262352*s*v-54766656*s+7803*v^3-119680*v-361001718)/83232 +
  t*(v^6*(60112*s*v-6311760*s-20055651)/27744-t*65*s*v^7/2)))))

def layer (s t v : ℝ) := SplitCubic.curve (-2+s) (-8*s) v+t*remainder s t v

theorem layer_identity (s t v : ℝ) :
    (sideProfile s t).eval (1+t*v) = (E t).eval 1+3*t^3*layer s t v := by
  simp [sideProfile,E,oddPart,B,H,g,layer,SplitCubic.curve,remainder]
  ring

theorem layer_smooth (s : ℝ) : ContDiff ℝ ∞ (fun z : ℝ×ℝ => layer s z.1 z.2) := by
  unfold layer remainder SplitCubic.curve; fun_prop

private theorem slice_smooth {f : ℝ → ℝ → ℝ} (smooth : ContDiff ℝ ∞ (fun p : ℝ×ℝ => f p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ×ℝ => deriv (f p.1) p.2) := by
  let F := fun (p : ℝ×ℝ) (x : ℝ) => f p.1 x
  have reindex : ContDiff ℝ ∞ (fun q : (ℝ×ℝ)×ℝ => (q.1.1,q.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hf : ContDiff ℝ ∞ F.uncurry := smooth.comp reindex
  exact ContDiff.fderiv_apply (f := F) (g := Prod.snd) (k := fun _ => (1:ℝ))
    hf contDiff_snd contDiff_const (by simp)

theorem layer_zero (s x : ℝ) : layer s 0 x = SplitCubic.curve (-2+s) (-8*s) x := by simp [layer]

theorem layer_slope_zero (s x : ℝ) : deriv (layer s 0) x=3*x^2-2+s := by
  have eq : layer s 0 = SplitCubic.curve (-2+s) (-8*s) := funext (layer_zero s)
  rw [eq]
  have d := (((hasDerivAt_pow 3 x).add ((hasDerivAt_id x).const_mul (-2+s))).add_const (-8*s)).deriv
  change deriv (SplitCubic.curve (-2+s) (-8*s)) x=_ at d
  rw [d]; norm_num; ring

theorem layer_slope (s v : ℝ) {t : ℝ} (nt : t≠0) :
    (sideProfile s t).derivative.eval (1+t*v)=3*t^2*deriv (layer s t) v := by
  have dz := ((sideProfile s t).hasDerivAt (1+t*v)).comp v (((hasDerivAt_id v).const_mul t).const_add 1)
  have l := (layer_smooth s).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun x : ℝ => (t,x)))
  have da := ((((l.differentiable (by simp)) v).hasDerivAt).const_mul (3*t^3)).const_add ((E t).eval 1)
  have same : (fun v => (sideProfile s t).eval (1+t*v)) = fun v => (E t).eval 1+3*t^3*layer s t v := funext (layer_identity s t)
  change HasDerivAt (fun v => (sideProfile s t).eval (1+t*v)) _ v at dz
  rw [same] at dz
  have h := dz.unique da
  change (sideProfile s t).derivative.eval (1+t*v)*(t*1)=3*t^3*deriv (layer s t) v at h
  apply mul_right_cancel₀ nt
  linear_combination h

/-- A simple root of the split cubic gives a transverse entry in the actual
octic signed profile, at exactly the listed physical level. -/
theorem local_entry {s b y : ℝ} (root : SplitCubic.curve (-2+s) (-8*s) b=y) (regular : 3*b^2-2+s ≠ 0) :
    ∃ v : ℝ → ℝ, Tendsto v (𝓝 0) (𝓝 b) ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      (sideProfile s t).eval (1+t*v t) = (E t).eval 1+3*t^3*y ∧
      (sideProfile s t).derivative.eval (1+t*v t) ≠ 0 := by
  let F := fun p : ℝ×ℝ => layer s p.1 p.2-y
  have nz : deriv (fun v => F (0,v)) b ≠ 0 := by
    simp only [F,deriv_sub_const,layer_slope_zero,regular,ne_eq,not_false_eq_true]
  obtain ⟨v,vb,vc,eq,_⟩ := PlanarDynamics.exists_contDiffAt_time_of_transverse (g:=F) (p:=(0:ℝ)) (T:=b)
    (((layer_smooth s).sub (contDiff_const (c:=y))).contDiffAt.of_le (by simp)) (sub_eq_zero.mpr ((layer_zero s b).trans root)) nz
  have conv : Tendsto v (𝓝 0) (𝓝 b) := vb ▸ vc.continuousAt.tendsto
  have h := ((slice_smooth (layer_smooth s)).continuous.tendsto (0,b)).comp (tendsto_id.prodMk_nhds conv)
  have ne := h.eventually_ne (by rwa [layer_slope_zero] : deriv (layer s 0) b ≠ 0)
  refine ⟨v,conv,?_⟩
  filter_upwards [eq.filter_mono nhdsWithin_le_nhds,ne.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t solved transverse pos
  have tp : 0<t := pos
  exact ⟨by rw [layer_identity,show layer s t (v t)=y from sub_eq_zero.mp solved],
    by rw [layer_slope s _ tp.ne']; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ tp.ne')) transverse⟩

/-- Both simple zeros of the derivative of the limiting cubic continue
to critical points of the actual octic. The sign of its curvature after
division by 3t tends to 6b. -/
theorem local_fold {s b : ℝ} (critical : 3*b^2-2+s=0) (nb : b≠0) :
    ∃ v : ℝ → ℝ, Tendsto v (𝓝 0) (𝓝 b) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), (sideProfile s t).derivative.eval (1+t*v t)=0) ∧
      Tendsto (fun t => (sideProfile s t).derivative.derivative.eval (1+t*v t)/(3*t)) (𝓝[>] (0:ℝ)) (𝓝 (6*b)) := by
  let D := fun t : ℝ => deriv (layer s t)
  have smooth := slice_smooth (layer_smooth s)
  have d0 : D 0 = fun x => 3*x^2-2+s := funext (layer_slope_zero s)
  have deriv0 : deriv (D 0) b=6*b := by
    rw [d0]
    have d := ((((hasDerivAt_pow 2 b).const_mul 3).sub_const 2).add_const s).deriv
    change deriv (fun x : ℝ => 3*x^2-2+s) b = _ at d
    rw [d]; norm_num; ring
  obtain ⟨v,vb,vc,eq,_⟩ := PlanarDynamics.exists_contDiffAt_time_of_transverse (g:=fun p : ℝ×ℝ => D p.1 p.2)
    (p:=(0:ℝ)) (T:=b) (smooth.contDiffAt.of_le (by simp)) ((layer_slope_zero s b).trans critical)
    (deriv0 ▸ mul_ne_zero (by norm_num : (6:ℝ)≠0) nb)
  have conv : Tendsto v (𝓝 0) (𝓝 b) := vb ▸ vc.continuousAt.tendsto
  have second := ((slice_smooth (f:=D) smooth).continuous.tendsto (0,b)).comp (tendsto_id.prodMk_nhds conv)
  have dp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  refine ⟨v,conv,?_,?_⟩
  · filter_upwards [eq.filter_mono nhdsWithin_le_nhds,dp] with t solved tp
    rw [layer_slope s _ tp.ne',show deriv (layer s t) (v t)=0 from solved,mul_zero]
  · rw [← deriv0]
    apply (second.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [dp] with t tp
    let x := v t
    have d := ((sideProfile s t).derivative.hasDerivAt (1+t*x)).comp x (((hasDerivAt_id x).const_mul t).const_add 1)
    have l := smooth.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun z : ℝ => (t,z)))
    have da := (((l.differentiable (by simp)) x).hasDerivAt).const_mul (3*t^2)
    have identical : (fun y => (sideProfile s t).derivative.eval (1+t*y))=fun y => 3*t^2*D t y :=
      funext (fun y => layer_slope s y tp.ne')
    change HasDerivAt (fun y => (sideProfile s t).derivative.eval (1+t*y)) _ x at d
    rw [identical] at d
    have h := d.unique da
    change (sideProfile s t).derivative.derivative.eval (1+t*x)*(t*1)=3*t^2*deriv (D t) x at h
    change deriv (D t) x=_/(3*t)
    apply (eq_div_iff (mul_ne_zero (by norm_num) tp.ne')).mpr
    apply mul_right_cancel₀ tp.ne'
    linear_combination -h

end ClassicalLienard.Octic
