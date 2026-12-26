module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.ActionStability

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

/-- The limiting upper action evaluated at a cut with all later
profile values above the launch. The cap is the least height between
the true first crossing and the cut. -/
def upperCutCost (q : ℝ → ℝ) (g : ℝ[X]) (a R : ℝ) :=
  cappedInwardAction q g (segmentMinimum q a R) R

/-- Intrinsic rates in a form stable under moving and splitting folds.
The section is above all entrance roots and before the reference turn. -/
theorem core_buffered_rates {P g : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ Y T a b R δ : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (yp : 0<Y) (yt : Y<T)
    (A : FirstCrossing P σ Y a) (B : FirstCrossing P σ T b) (rp : 0<R) (Rb : R<b)
    (dp : 0<δ) (later : ∀ x≥R, Y+δ≤P.eval (σ*x)) (weight : ∀ x, x*g.eval x=σ*P.derivative.eval (σ*x)) :
    let q := fun x => P.eval (σ*x)
    Tendsto (fun p : CoreParameter => -strength η p.1*Real.log (physicalUpperGap P η σ T Y p)) coreFilter
      (𝓝 (upperCutCost q g a R)) ∧
    Tendsto (fun p : CoreParameter => -strength η p.1*Real.log (physicalIncomingGap P η σ T Y p)) coreFilter
      (𝓝 (cappedInwardAction q g Y R)) := by
  intro q
  have ar : a<R := by
    by_contra! late
    have fail := later a late
    rw [A.hit] at fail
    linarith only [fail,dp]
  have sm : ContDiff ℝ 1 q := (show ContDiff ℝ 1 P.eval by simpa using Polynomial.contDiff_aeval (𝕜:=ℝ) P 1).comp
    (contDiff_const.mul contDiff_id)
  have dq (x : ℝ) : HasDerivAt q (x*g.eval x) x := by
    rw [weight]; convert! (P.hasDerivAt (σ*x)).comp x ((hasDerivAt_id x).const_mul σ) using 1; ring
  obtain ⟨v,iv,atV,least⟩ := suffixMin_attained ar.le sm.continuous.continuousOn
  have before : q v≤Y := (least a (left_mem_Icc.mpr ar.le)).trans_eq A.hit
  have floor (x : ℝ) (hx : a≤x) : q v≤q x := by
    rcases le_total x R with mid|endR
    · exact least x ⟨hx,mid⟩
    · exact before.trans ((lt_add_of_pos_right Y dp).le.trans (later x endR))
  have rate := core_upper_gap_rate zero slope deg even top ep side yp yt A B iv.1 (iv.2.trans Rb.le) floor weight
  have id := (ordinary_minimum_eq_capped g sm dq A.radius.le iv.1 floor).1
  have cut := capped_action_cut g sm A.radius.le ar.le floor
  have value : inwardAction q g v=upperCutCost q g a R := by
    rw [upperCutCost,segmentMinimum_eq sm.continuous ar.le,← atV,cut,id]
  exact ⟨value ▸ rate,core_incoming_gap_rate_at_cut zero slope deg even top ep side (yp.trans yt) rp dp
    (fun x hx => B.before x ⟨hx.1,hx.2.trans_lt Rb⟩) later weight⟩

attribute [local irreducible] cappedInwardAction inwardWeightedAction suffixMin segmentMinimum

set_option maxHeartbeats 550000 in
/-- Both intrinsic actions vary continuously at an old first crossing.
The radius may move through other equal-height minima on the outer
part of the cut. -/
theorem continue_cut_costs {U g : ℝ → ℝ[X]} {Y a R : ℝ} (rp : 0≤R)
    (smooth : ContDiff ℝ 1 (fun z : ℝ×ℝ => (U z.1).eval z.2))
    (dcont : Continuous (fun z : ℝ×ℝ => (U z.1).derivative.eval z.2))
    (gc : Continuous (fun z : ℝ×ℝ => (g z.1).eval z.2)) (dc : Continuous (fun z : ℝ×ℝ => (g z.1).derivative.eval z.2))
    (first : FirstCrossing (U 0) 1 Y a) :
    ∃ r : ℝ → ℝ, r 0=a ∧ ContinuousAt r 0 ∧ (∀ᶠ t in 𝓝 (0:ℝ), FirstCrossing (U t) 1 Y (r t)) ∧
      Tendsto (fun t => upperCutCost (U t).eval (g t) (r t) R) (𝓝 0) (𝓝 (upperCutCost (U 0).eval (g 0) a R)) ∧
      Tendsto (fun t => cappedInwardAction (U t).eval (g t) Y R) (𝓝 0) (𝓝 (cappedInwardAction (U 0).eval (g 0) Y R)) := by
  obtain ⟨r,r0,rc,valid⟩ := continue_first_crossing smooth dcont first
  have cap : Continuous (fun z : ℝ×ℝ => segmentMinimum (U z.1).eval z.2 R) := continuous_segmentMinimum
    (q:=fun (z : ℝ×ℝ) x => (U z.1).eval x) (smooth.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    continuous_snd continuous_const
  have both : Continuous (fun z : ℝ×ℝ => cappedInwardAction (U z.1).eval (g z.1) z.2 R) :=
    continuous_capped_cost (q:=fun (z : ℝ×ℝ) x => (U z.1).eval x) rp
      (smooth.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (gc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (dc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd
  have xy : Tendsto (fun t => (t,r t)) (𝓝 0) (𝓝 (0,a)) := tendsto_id.prodMk_nhds (r0 ▸ rc)
  let h := fun t : ℝ => segmentMinimum (U t).eval (r t) R
  let h₀ := segmentMinimum (U 0).eval a R
  have cv : Tendsto h (𝓝 0) (𝓝 h₀) := (cap.tendsto (0,a)).comp xy
  refine ⟨r,r0,rc,valid,?_,?_⟩
  · change Tendsto (fun t => cappedInwardAction (U t).eval (g t) (h t) R) (𝓝 0)
      (𝓝 (cappedInwardAction (U 0).eval (g 0) h₀ R))
    exact (both.tendsto (0,h₀)).comp (tendsto_id.prodMk_nhds cv)
  · exact (both.tendsto (0,Y)).comp (tendsto_id.prodMk_nhds (tendsto_const_nhds (x:=Y)))

end ClassicalLienard
