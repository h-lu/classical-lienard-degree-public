module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.WindowPath
import all ClassicalLienard.CoreEnvelope

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology
open private suffixMin_compare from ClassicalLienard.CoreEnvelope

/-- Minimum on a parametrized segment. This agrees with the right-hand
running minimum whenever the two endpoints are in increasing order. -/
def segmentMinimum (q : ℝ → ℝ) (a b : ℝ) :=
  suffixMin (fun u => q (a+(b-a)*u)) 1 0

theorem segmentMinimum_eq {q : ℝ → ℝ} (qc : Continuous q) {a b : ℝ} (ab : a≤b) :
    segmentMinimum q a b=suffixMin q b a := by
  obtain ⟨u,hu,eu,mu⟩ := suffixMin_attained (q:=fun t => q (a+(b-a)*t)) (show (0:ℝ)≤1 by norm_num)
    (qc.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  obtain ⟨v,hv,ev,mv⟩ := suffixMin_attained ab qc.continuousOn
  have into (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : a+(b-a)*s ∈ Icc a b := by
    have l := mul_nonneg (sub_nonneg.mpr ab) hs.1
    have r := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr ab)
    constructor <;> linarith only [l,r]
  obtain ⟨s,hs,atV⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    (continuous_const.add (continuous_const.mul continuous_id) : Continuous (fun t : ℝ => a+(b-a)*t)).continuousOn
    (show v∈Icc (a+(b-a)*0) (a+(b-a)*1) by simpa using hv)
  change a+(b-a)*s=v at atV
  rw [segmentMinimum,← eu,← ev]
  exact le_antisymm ((mu s hs).trans_eq (congrArg q atV)) (mv _ (into u hu))

theorem continuous_segmentMinimum {Z : Type*} [TopologicalSpace Z] {q : Z → ℝ → ℝ} {a b : Z → ℝ}
    (qc : Continuous q.uncurry) (ac : Continuous a) (bc : Continuous b) :
    Continuous (fun z => segmentMinimum (q z) (a z) (b z)) := by
  let f := fun (z : Z) (t : ℝ) => q z (a z+(b z-a z)*t)
  have fc : Continuous f.uncurry := qc.comp (continuous_fst.prodMk
    ((ac.comp continuous_fst).add (((bc.sub ac).comp continuous_fst).mul continuous_snd)))
  refine continuous_iff_continuousAt.mpr (fun z => ?_)
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro δ dp
  have flat : Continuous (fun t : Z×ℝ => f z t.2) := (fc.uncurry_left z).comp continuous_snd
  have near : ∀ᶠ i in 𝓝 z, ∀ u∈Icc (0:ℝ) 1, dist (f i u) (f z u)<δ/2 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x _
    exact (fc.dist flat).continuousAt.eventually_lt continuousAt_const (by simpa using half_pos dp)
  filter_upwards [near] with i bound
  rw [Real.dist_eq]
  exact (suffixMin_compare (fc.uncurry_left i) (fc.uncurry_left z) (show (0:ℝ)≤1 by norm_num)
    (fun u hu => (bound u hu).le)).trans_lt (half_lt_self dp)

/-- Joint continuity of the capped action under changes of all
coefficients and of the cap height, on any fixed finite radial cut.
Several minima and the entrance level may coincide. -/
theorem continuous_capped_cost {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    {q : Z → ℝ → ℝ} {g : Z → ℝ[X]} {h : Z → ℝ} {A : ℝ} (ap : 0≤A)
    (qc : Continuous q.uncurry) (gc : Continuous (fun z : Z×ℝ => (g z.1).eval z.2))
    (dc : Continuous (fun z : Z×ℝ => (g z.1).derivative.eval z.2)) (hc : Continuous h) :
    Continuous (fun z => cappedInwardAction (q z) (g z) (h z) A) := by
  let f := fun (z : Z) (r : ℝ) => min (h z) (segmentMinimum (q z) r A)
  have seg : Continuous (fun z : Z×ℝ => segmentMinimum (q z.1) z.2 A) := continuous_segmentMinimum
    (q:=fun (z : Z×ℝ) x => q z.1 x) (qc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    continuous_snd continuous_const
  have fc : Continuous f.uncurry := (hc.comp continuous_fst).min seg
  let expr := fun z => f z A*(g z).eval A-f z 0*(g z).eval 0-∫ x in (0:ℝ)..A, f z x*(g z).derivative.eval x
  have integral : Continuous (fun z => ∫ x in (0:ℝ)..A, f z x*(g z).derivative.eval x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (fc.mul dc) 0 A
  have atR (r : ℝ) : Continuous (fun z => f z r*(g z).eval r) :=
    (fc.mul gc).comp (continuous_id.prodMk continuous_const)
  have cont : Continuous expr := ((atR A).sub (atR 0)).sub integral
  apply cont.congr
  intro z
  have eq (x : ℝ) (hx : x≤A) : f z x=min (h z) (suffixMin (q z) A x) := by
    dsimp only [f]; rw [segmentMinimum_eq (qc.uncurry_left z) hx]
  unfold cappedInwardAction inwardWeightedAction
  dsimp only [expr]
  rw [eq A le_rfl,eq 0 ap]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ap]
  intro x hx
  exact congrArg (·*(g z).derivative.eval x) (eq x hx.2)

/-- An actual transverse first crossing persists as the first crossing,
including when other branches already cross the same height farther out. -/
theorem continue_first_crossing {U : ℝ → ℝ[X]} {Y a : ℝ}
    (smooth : ContDiff ℝ 1 (fun z : ℝ×ℝ => (U z.1).eval z.2))
    (dcont : Continuous (fun z : ℝ×ℝ => (U z.1).derivative.eval z.2))
    (first : FirstCrossing (U 0) 1 Y a) :
    ∃ r : ℝ → ℝ, r 0=a ∧ ContinuousAt r 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), FirstCrossing (U t) 1 Y (r t) := by
  let f := fun z : ℝ×ℝ => (U z.1).eval z.2-Y
  have fsm : ContDiff ℝ 1 f := smooth.sub contDiff_const
  have atA : (U 0).eval a=Y := by simpa using first.hit
  have positive : 0<(U 0).derivative.eval a := by simpa using first.slope
  have der : deriv (fun x => f (0,x)) a=(U 0).derivative.eval a := ((U 0).hasDerivAt a |>.sub_const Y).deriv
  obtain ⟨r,r0,rc,hit,_⟩ := PlanarDynamics.exists_contDiffAt_time_of_transverse (g:=f) (p:=(0:ℝ)) (T:=a)
    fsm.contDiffAt (sub_eq_zero.mpr atA) (der ▸ positive.ne')
  have localPos : ∀ᶠ x : ℝ in 𝓝 a, 0<(U 0).derivative.eval x :=
    (U 0).derivative.continuous.continuousAt.eventually_const_lt positive
  obtain ⟨e,ep,within⟩ := Metric.mem_nhds_iff.mp localPos
  let l := a-min (a/2) (e/2)
  let u := a+e/2
  have cut := lt_min (half_pos first.radius) (half_pos ep)
  have la : l<a := by dsimp [l]; linarith only [cut]
  have lp : 0<l := by dsimp [l]; linarith only [min_le_left (a/2) (e/2),first.radius]
  have au : a<u := by dsimp [u]; linarith only [ep]
  have pos (x : ℝ) (hx : x∈Icc l u) : 0<(U 0).derivative.eval x := by
    apply within
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp only [l,u] at hx
    constructor <;> linarith only [hx.1,hx.2,min_le_right (a/2) (e/2),ep]
  have early : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x∈Icc 0 l, (U t).eval x<Y := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    exact smooth.continuous.continuousAt.eventually_lt continuousAt_const
      (by simpa using first.before x ⟨hx.1,hx.2.trans_lt la⟩)
  have rising : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x∈Icc l u, 0<(U t).derivative.eval x := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    exact dcont.continuousAt.eventually_const_lt (pos x hx)
  have lim : Tendsto r (𝓝 0) (𝓝 a) := r0 ▸ rc.continuousAt
  refine ⟨r,r0,rc.continuousAt,?_⟩
  filter_upwards [hit,early,rising,lim.eventually_const_lt la,lim.eventually_lt_const au] with t atR small inc left right
  have mono : StrictMonoOn (U t).eval (Icc l u) := strictMonoOn_of_deriv_pos (convex_Icc ..) (U t).continuous.continuousOn
    (fun x hx => ((U t).hasDerivAt x).deriv ▸ inc x (interior_subset hx))
  have eq : (U t).eval (r t)=Y := sub_eq_zero.mp atR
  refine ⟨lp.trans left,by simpa using eq,?_,by simpa using inc (r t) ⟨left.le,right.le⟩⟩
  intro x hx
  simp only [one_mul]
  rcases le_total x l with below|after
  · exact small x ⟨hx.1,below⟩
  · exact (mono ⟨after,hx.2.le.trans right.le⟩ ⟨left.le,right.le⟩ hx.2).trans_eq eq

end ClassicalLienard

