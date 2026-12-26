module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ExteriorAction
public import SparseLienard.IncomingEnvelope
public import SparseLienard.SuffixAction

@[expose] public section

/-! The incoming energy and the capped action in Lemma 2.4. The action
uses the integration-by-parts form of the Stieltjes integral, with
explicit endpoint values and the total variation of the weight. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

/-- The Stieltjes action against a polynomial weight, expressed by
integration by parts on a finite cut. -/
def inwardWeightedAction (m : ℝ → ℝ) (g : ℝ[X]) (R : ℝ) : ℝ :=
  m R*g.eval R-m 0*g.eval 0-∫ x in (0:ℝ)..R, m x*g.derivative.eval x

/-- The action of the suffix minimum capped by the terminal height. -/
def cappedInwardAction (q : ℝ → ℝ) (g : ℝ[X]) (h R : ℝ) : ℝ :=
  inwardWeightedAction (fun x => min h (suffixMin q R x)) g R

/-- A cap below the profile beyond the cut removes every later radius
from the running-minimum computation. -/
theorem cappedTailMinimum_eq_finite {q : ℝ → ℝ} {x R h : ℝ}
    (xr : x≤R) (qc : ContinuousOn q (Icc x R)) (beyond : ∀ v≥R, h≤q v) :
    cappedTailMinimum q h x = min h (suffixMin q R x) := by
  obtain ⟨u,hu,val,least⟩ := suffixMin_attained xr qc
  let m := min h (suffixMin q R x)
  have low : m ∈ lowerBounds (q '' Ici x) := by
    rintro _ ⟨v,xv,rfl⟩
    rcases le_total v R with vr|rv
    · exact (min_le_right _ _).trans (val.symm.le.trans (least _ ⟨xv,vr⟩))
    · exact (min_le_left _ _).trans (beyond v rv)
  have infle := csInf_le ⟨m,low⟩ (show q u ∈ q '' Ici x from ⟨u,hu.1,rfl⟩)
  apply le_antisymm
  · exact min_le_min_left _ (infle.trans_eq val)
  · exact le_min (min_le_left _ _) (le_csInf (nonempty_Ici.image q) low)

/-- The action changes by at most the uniform change of the ordinate
times the endpoint weights and the total variation of the weight. -/
theorem inwardWeightedAction_sub_le {y m : ℝ → ℝ} {R E : ℝ} (g : ℝ[X])
    (r0 : 0≤R) (yc : ContinuousOn y (Icc 0 R)) (mc : ContinuousOn m (Icc 0 R))
    (err : ∀ x ∈ Icc 0 R, |m x-y x|≤E) :
    |inwardWeightedAction y g R-inwardWeightedAction m g R| ≤
      E*(|g.eval R|+|g.eval 0|+(∫ x in (0:ℝ)..R, |g.derivative.eval x|)) := by
  have yg : IntervalIntegrable (fun x => y x*g.derivative.eval x) volume 0 R := (yc.mul g.derivative.continuous.continuousOn).intervalIntegrable_of_Icc r0
  have mg : IntervalIntegrable (fun x => m x*g.derivative.eval x) volume 0 R := (mc.mul g.derivative.continuous.continuousOn).intervalIntegrable_of_Icc r0
  have diff := intervalIntegral.integral_sub mg yg
  let D := fun x => (m x-y x)*g.derivative.eval x
  have dc : ContinuousOn D (Icc 0 R) := (mc.sub yc).mul g.derivative.continuous.continuousOn
  have iD : (∫ x in (0:ℝ)..R, D x)=(∫ x in (0:ℝ)..R, m x*g.derivative.eval x)-
      (∫ x in (0:ℝ)..R, y x*g.derivative.eval x) := by simpa only [D,sub_mul] using diff
  have intErr : |∫ x in (0:ℝ)..R, D x|≤E*(∫ x in (0:ℝ)..R, |g.derivative.eval x|) := by
    rw [← intervalIntegral.integral_const_mul]
    apply (intervalIntegral.abs_integral_le_integral_abs r0).trans
    apply intervalIntegral.integral_mono_on r0 (dc.abs.intervalIntegrable_of_Icc r0)
      ((continuous_const.mul g.derivative.continuous.abs).intervalIntegrable _ _)
    intro x hx
    rw [show |D x|=|m x-y x| *|g.derivative.eval x| from abs_mul _ _]
    exact mul_le_mul_of_nonneg_right (err x hx) (abs_nonneg _)
  have atEnd (x : ℝ) (hx : x∈Icc 0 R) : |(m x-y x)*g.eval x|≤E*|g.eval x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (err x hx) (abs_nonneg _)
  let p := (m R-y R)*g.eval R
  let u := (m 0-y 0)*g.eval 0
  have eq : inwardWeightedAction y g R-inwardWeightedAction m g R =
      -p+u+(∫ x in (0:ℝ)..R, D x) := by
    dsimp only [inwardWeightedAction,p,u]; rw [iD]; ring
  rw [eq]
  have tri := (abs_add_le (-p+u) (∫ x in (0:ℝ)..R, D x)).trans (add_le_add_left (abs_add_le (-p) u) _)
  rw [abs_neg] at tri
  exact tri.trans (by dsimp only [p,u]; linarith only [intErr,atEnd R (right_mem_Icc.mpr r0),atEnd 0 (left_mem_Icc.mpr r0)])

/-- A uniform vertical error on a cut bounds the error in the action by
the endpoint weights and their total variation. -/
theorem InwardGraphOn.action_of_envelope {q y m : ℝ → ℝ} {ε R E : ℝ} (g : ℝ[X])
    (Y : InwardGraphOn q ε (Icc 0 R) y) (r0 : 0≤R) (qc : ContinuousOn q (Icc 0 R))
    (mc : ContinuousOn m (Icc 0 R)) (err : ∀ x ∈ Icc 0 R, |m x-y x|≤E) :
    |(∫ x in (0:ℝ)..R, g.eval x*(ε*x/(q x-y x))) -
      (m R*g.eval R-m 0*g.eval 0-∫ x in (0:ℝ)..R, m x*g.derivative.eval x)| ≤
      E*(|g.eval R|+|g.eval 0|+(∫ x in (0:ℝ)..R, |g.derivative.eval x|)) := by
  let v := fun x => ε*x/(q x-y x)
  have vc : ContinuousOn v (Icc 0 R) := (continuousOn_const.mul continuousOn_id).div
    (qc.sub Y.continuous) (fun x hx => (sub_pos.mpr (Y.below x hx)).ne')
  have gy : IntervalIntegrable (fun x => g.eval x*v x) volume 0 R := (g.continuous.continuousOn.mul vc).intervalIntegrable_of_Icc r0
  have yg : IntervalIntegrable (fun x => y x*g.derivative.eval x) volume 0 R := (Y.continuous.mul g.derivative.continuous.continuousOn).intervalIntegrable_of_Icc r0
  have div := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le r0
    (g.continuous.continuousOn.mul Y.continuous)
    (f' := fun x => g.eval x*v x+y x*g.derivative.eval x) (by
      intro x hx
      convert! ((g.hasDerivAt x).mul (Y.equation x (by rwa [interior_Icc]))) using 1
      ring) (gy.add yg)
  rw [intervalIntegral.integral_add gy yg] at div
  change (∫ x in (0:ℝ)..R, g.eval x*v x)+(∫ x in (0:ℝ)..R, y x*g.derivative.eval x)=
    g.eval R*y R-g.eval 0*y 0 at div
  have eq : (∫ x in (0:ℝ)..R, g.eval x*v x)=inwardWeightedAction y g R := by
    unfold inwardWeightedAction; linarith only [div]
  change |(∫ x in (0:ℝ)..R, g.eval x*v x)-inwardWeightedAction m g R|≤_
  rw [eq]
  exact inwardWeightedAction_sub_le g r0 Y.continuous mc err

/-- A change of cap costs at most the height change times an explicit
weight bound, independently of the location of the contact set. -/
theorem cappedInwardAction_height_lipschitz {q : ℝ → ℝ} {R : ℝ}
    (g : ℝ[X]) (qC : ContDiff ℝ 1 q) (r0 : 0≤R) (h k : ℝ) :
    |cappedInwardAction q g h R-cappedInwardAction q g k R| ≤
      |k-h| *(|g.eval R|+|g.eval 0|+(∫ x in (0:ℝ)..R, |g.derivative.eval x|)) := by
  obtain ⟨L,lip⟩ := qC.contDiffOn.exists_lipschitzOnWith (s := Icc 0 R) one_ne_zero (convex_Icc _ _) isCompact_Icc
  have cap (u : ℝ) : ContinuousOn (fun x => min u (suffixMin q R x)) (Icc 0 R) :=
    continuousOn_const.inf (suffixMin_lipschitz lip).continuousOn
  apply inwardWeightedAction_sub_le g r0 (cap h) (cap k)
  intro x _
  simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (k-h))] using
    abs_min_sub_min_le_max k (suffixMin q R x) h (suffixMin q R x)

/-- Tail energy, endpoint log ratio, and the variation bound on the cut. -/
def cappedActionError (q y : ℝ → ℝ) (g : ℝ[X]) (ε c d R : ℝ) : ℝ :=
  4*ε^2/(c^2*(2*d-2))*R^(2-2*d)
    + ε*|Real.log (q R-y R)-Real.log (q 0-y 0)|
    + (Real.sqrt (ε*R^2)+inwardTailBound ε c d R)*
      (|g.eval R|+|g.eval 0|+(∫ x in (0:ℝ)..R, |g.derivative.eval x|))

/-- Quantitative exterior derivative estimate. The only logarithm left on
the right is the physical gap ratio at the two ends of the compact cut. -/
theorem IncomingFamily.log_deriv_capped_action {q : ℝ → ℝ} {ε c d K R H h : ℝ}
    (F : IncomingFamily q ε) (g : ℝ[X]) (qC : ContDiff ℝ 1 q)
    (dq : ∀ x, HasDerivAt q (x*g.eval x) x) (he : 0≤ε) (hc : 0<c) (hd : 2<d)
    (tail : ∀ x≥K, c*x^d≤q x) (kr : K≤R) (rp : 0<R) (cap : h≤H) (tall : 2*H≤c*R^d) :
    |-ε*Real.log (deriv F.intercept h)-cappedInwardAction q g h R| ≤
      cappedActionError q (F.curve h) g ε c d R := by
  let y := F.curve h
  let m := fun x => min h (suffixMin q R x)
  let E := Real.sqrt (ε*R^2)+inwardTailBound ε c d R
  have Y := F.solves h
  have G := Y.graph.mono (Icc_subset_Ici_self : Icc 0 R ⊆ Ici 0)
  obtain ⟨L,lip⟩ := qC.contDiffOn.exists_lipschitzOnWith (s := Icc 0 R) one_ne_zero (convex_Icc _ _) isCompact_Icc
  have mc : ContinuousOn m (Icc 0 R) := continuousOn_const.inf (suffixMin_lipschitz lip).continuousOn
  have beyond (x : ℝ) (hx : R≤x) : h≤q x := by
    have bound := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow rp.le hx (by linarith : 0≤d)) hc.le
    have nonneg := mul_nonneg hc.le (Real.rpow_nonneg rp.le d)
    linarith [tail x (kr.trans hx)]
  have estimate (x : ℝ) (hx : x ∈ Icc 0 R) : |m x-y x|≤E := by
    have capEq := cappedTailMinimum_eq_finite hx.2 qC.continuous.continuousOn beyond
    have bound := Y.capped_envelope qC.continuous.continuousOn he hc hd tail hx.1 hx.2 rp kr cap tall
    rw [capEq] at bound
    rw [abs_of_nonneg bound.1]; exact bound.2.trans (add_le_add_left (Real.sqrt_le_sqrt (by
      nlinarith only [mul_nonneg he (sq_nonneg x)])) _)
  have main := G.action_of_envelope g rp.le qC.continuous.continuousOn mc estimate
  have core := G.energy_on_cut rp.le qC.continuous.continuousOn (continuous_id.mul g.continuous).continuousOn
    (fun x _ => dq x)
  let f := fun x => ε^2*x/(q x-y x)^2
  have eq : (∫ x in (0:ℝ)..R, ε*(x*g.eval x)/(q x-y x)) =
      ∫ x in (0:ℝ)..R, g.eval x*(ε*x/(q x-y x)) := by
    apply intervalIntegral.integral_congr; intro x _; ring
  change (∫ x in (0:ℝ)..R, f x)=(∫ x in (0:ℝ)..R, ε*(x*g.eval x)/(q x-y x)) -
    ε*(Real.log (q R-y R)-Real.log (q 0-y 0)) at core
  rw [eq] at core
  have energy := F.log_deriv_energy qC.continuous.continuousOn he hc hd tail h
  change -ε*Real.log (deriv F.intercept h)=∫ x in Ioi 0, f x at energy
  have integrable : IntegrableOn f (Ioi 0) := by
    apply ((Y.transportDensity_integrable Y qC.continuous.continuousOn he hc hd tail).const_mul ε).congr
    exact .of_forall fun x => by dsimp [f,y,inwardTransportDensity]; ring
  have split : (∫ x in Ioi 0, f x)=(∫ x in (0:ℝ)..R, f x)+(∫ x in Ioi R, f x) := by
    rw [← Ioc_union_Ioi_eq_Ioi rp.le, intervalIntegral.integral_of_le rp.le]
    exact setIntegral_union (disjoint_left.mpr fun x hx hr => hr.not_ge hx.2) measurableSet_Ioi
      (integrable.mono_set Ioc_subset_Ioi_self) (integrable.mono_set (fun _ hx => rp.trans hx))
  have error := Y.energy_tail qC.continuous.continuousOn he hc hd tail kr rp cap tall
  change 0≤(∫ x in Ioi R, f x) ∧ _ at error
  let v := Real.log (q R-y R)-Real.log (q 0-y 0)
  let L := (∫ x in (0:ℝ)..R, g.eval x*(ε*x/(q x-y x)))-cappedInwardAction q g h R
  have D : -ε*Real.log (deriv F.intercept h)-cappedInwardAction q g h R =
      (∫ x in Ioi R, f x)+ -(ε*v)+L := by
    dsimp only [L,v]; linarith only [energy,split,core]
  change |-ε*Real.log (deriv F.intercept h)-cappedInwardAction q g h R|≤_
  rw [D]
  have tri := (abs_add_le ((∫ x in Ioi R, f x)+ -(ε*v)) L).trans
    (add_le_add_left (abs_add_le (∫ x in Ioi R, f x) (-(ε*v))) _)
  rw [abs_neg,abs_mul,abs_of_nonneg he,abs_of_nonneg error.1] at tri
  exact tri.trans (add_le_add (add_le_add_left error.2 _) main)

/-- Exponential bounds for the derivative, with a computable expression
for the error once the actual two endpoint gaps are bounded. -/
theorem IncomingFamily.deriv_capped_bounds {q : ℝ → ℝ} {ε c d K R H h : ℝ}
    (F : IncomingFamily q ε) (g : ℝ[X]) (qC : ContDiff ℝ 1 q)
    (dq : ∀ x, HasDerivAt q (x*g.eval x) x) (he : 0<ε) (hc : 0<c) (hd : 2<d)
    (tail : ∀ x≥K, c*x^d≤q x) (kr : K≤R) (rp : 0<R) (cap : h≤H) (tall : 2*H≤c*R^d) :
    let I := cappedInwardAction q g h R
    let E := cappedActionError q (F.curve h) g ε c d R
    Real.exp (-(I+E)/ε) ≤ deriv F.intercept h ∧ deriv F.intercept h ≤ Real.exp ((E-I)/ε) := by
  have bound := abs_le.mp (F.log_deriv_capped_action g qC dq he.le hc hd tail kr rp cap tall)
  have dp : 0<deriv F.intercept h := by
    rw [(F.intercept_hasDerivAt qC.continuous.continuousOn he.le hc hd tail h).deriv]
    exact Real.exp_pos _
  constructor
  · rw [← Real.exp_log dp,Real.exp_le_exp,div_le_iff₀ he]; linarith only [bound.2]
  · rw [← Real.exp_log dp,Real.exp_le_exp,le_div_iff₀ he]; linarith only [bound.1]

end SparseLienard
