module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OrdinaryActionCut
public import SparseLienard.RisingArcLoss

@[expose] public section

/-! A geometric identification of the minimum over later ordinary turns.
The cap height is the least profile value beyond the launch turn. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology Interval

private theorem suffix_monotone {q : ℝ → ℝ} (qc : Continuous q) (r : ℝ) :
    MonotoneOn (suffixMin q r) (Icc 0 r) := by
  intro x hx y hy xy
  obtain ⟨u,hu,xu,small⟩ := suffixMin_attained hx.2 qc.continuousOn
  obtain ⟨v,hv,yv,_⟩ := suffixMin_attained hy.2 qc.continuousOn
  rw [← xu,← yv]; exact small v ⟨xy.trans hv.1,hv.2⟩

private theorem weighted_ac {m : ℝ → ℝ} (g : ℝ[X]) {r : ℝ} (mac : AbsolutelyContinuousOnInterval m 0 r) :
    inwardWeightedAction m g r=∫ x in (0:ℝ)..r, deriv m x*g.eval x := by
  have smooth : ContDiff ℝ 1 g.eval := by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) g 1
  obtain ⟨K,lip⟩ := smooth.contDiffOn.exists_lipschitzOnWith (s := uIcc 0 r) one_ne_zero (convex_uIcc ..) isCompact_uIcc
  have parts := mac.integral_mul_deriv_eq_deriv_mul lip.absolutelyContinuousOnInterval
  have dg : deriv g.eval=g.derivative.eval := funext fun x => (g.hasDerivAt x).deriv
  rw [dg] at parts
  unfold inwardWeightedAction; linarith only [parts]

/-- Truncating an actual suffix envelope removes nonnegative action.
The slope on the contact set equals the physical radial derivative
almost everywhere. On the complement it vanishes. -/
theorem cappedInwardAction_le_inwardAction {q : ℝ → ℝ} (g : ℝ[X]) (smooth : ContDiff ℝ 1 q)
    (dq : ∀ x, HasDerivAt q (x*g.eval x) x) {r : ℝ} (rp : 0≤ r) (h : ℝ) :
    cappedInwardAction q g h r ≤ inwardAction q g r := by
  let l := suffixMin q r
  let m := fun x => min h (l x)
  obtain ⟨K,lip⟩ := smooth.contDiffOn.exists_lipschitzOnWith (s := Icc 0 r) one_ne_zero (convex_Icc ..) isCompact_Icc
  have ll := suffixMin_lipschitz lip
  have ml : LipschitzOnWith K m (Icc 0 r) := by
    apply LipschitzOnWith.of_dist_le_mul; intro x hx y hy
    have lower : |m x-m y|≤|l x-l y| := by simpa [m] using abs_min_sub_min_le_max h (l x) h (l y)
    exact lower.trans (ll.dist_le_mul x hx y hy)
  have la : AbsolutelyContinuousOnInterval l 0 r := (uIcc_of_le rp ▸ ll : LipschitzOnWith K l (uIcc 0 r)).absolutelyContinuousOnInterval
  have ma : AbsolutelyContinuousOnInterval m 0 r := (uIcc_of_le rp ▸ ml : LipschitzOnWith K m (uIcc 0 r)).absolutelyContinuousOnInterval
  have order : MonotoneOn l (Icc 0 r) := suffix_monotone smooth.continuous r
  have capped : MonotoneOn m (Icc 0 r) := fun x hx y hy xy => min_le_min_left _ (order hx hy xy)
  have lost : MonotoneOn (l-m) (Icc 0 r) := by
    intro x hx y hy xy
    have le := order hx hy xy
    change l x-min h (l x) ≤ l y-min h (l y)
    rcases le_total h (l x) with big|small
    · rw [min_eq_left big,min_eq_left (big.trans le)]; linarith
    · rw [min_eq_right small,sub_self]; exact sub_nonneg.mpr (min_le_right ..)
  have ru : inwardWeightedAction l g r=inwardAction q g r := by
    dsimp [inwardWeightedAction,inwardAction,l]; simp [suffixMin]
  rw [← ru,weighted_ac g la,show cappedInwardAction q g h r=inwardWeightedAction m g r from rfl,weighted_ac g ma]
  apply intervalIntegral.integral_mono_ae_restrict rp (ma.intervalIntegrable_deriv.mul_continuousOn g.continuous.continuousOn)
    (la.intervalIntegrable_deriv.mul_continuousOn g.continuous.continuousOn)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc,ae_restrict_of_ae (volume.ae_ne (0:ℝ)),
    ae_restrict_of_ae (volume.ae_ne r),ae_restrict_of_ae la.ae_differentiableAt,
    ae_restrict_of_ae ma.ae_differentiableAt] with x hx xz xr dl dm
  have openI : x∈Ioo 0 r := ⟨lt_of_le_of_ne hx.1 xz.symm,lt_of_le_of_ne hx.2 xr⟩
  have near := Icc_mem_nhds openI.1 openI.2
  have mem : x∈uIcc 0 r := uIcc_of_le rp ▸ hx
  have nonneg {f : ℝ → ℝ} (inc : MonotoneOn f (Icc 0 r)) : 0≤ deriv f x := by
    rw [← derivWithin_of_mem_nhds near]; exact inc.derivWithin_nonneg
  have dl' := dl mem
  have dm' := dm mem
  have cmp := nonneg lost
  rw [(dl'.hasDerivAt.sub dm'.hasDerivAt).deriv] at cmp
  rcases le_or_gt 0 (g.eval x) with pos|neg
  · exact mul_le_mul_of_nonneg_right (by linarith only [cmp]) pos
  · have cases := suffixMin_deriv_cases smooth.continuous.continuousOn openI (dq x).differentiableAt dl'
    have zero : deriv l x=0 := by
      by_cases nc : l x<q x
      · exact cases.1 nc
      · have bad : deriv l x=x*g.eval x := (cases.2 nc).trans (dq x).deriv
        exact False.elim ((nonneg order).not_gt (bad.trans_lt (mul_neg_of_pos_of_neg openI.1 neg)))
    have zero' : deriv m x=0 := by linarith only [cmp,zero,nonneg capped]
    change deriv m x*g.eval x≤ deriv l x*g.eval x
    rw [zero,zero']

/-- A global least tail height converts minimization over all later
turns into one capped action. Both the minimizing turn and every
competitor use the literal profiled integral. -/
theorem ordinary_minimum_eq_capped {q : ℝ → ℝ} (g : ℝ[X]) (smooth : ContDiff ℝ 1 q)
    (dq : ∀ x, HasDerivAt q (x*g.eval x) x) {a v : ℝ} (ap : 0≤ a) (av : a≤ v)
    (floor : ∀ r≥a, q v≤ q r) :
    inwardAction q g v=cappedInwardAction q g (q v) a ∧
      ∀ r≥a, cappedInwardAction q g (q v) a≤ inwardAction q g r := by
  refine ⟨?_,fun r ar => (capped_action_cut g smooth ap ar floor).symm.le.trans
    (cappedInwardAction_le_inwardAction g smooth dq (ap.trans ar) (q v))⟩
  rw [← capped_action_cut g smooth ap av floor]
  have same (x : ℝ) (hx : x∈Icc 0 v) : min (q v) (suffixMin q v x)=suffixMin q v x := by
    obtain ⟨s,_,eq,small⟩ := suffixMin_attained hx.2 smooth.continuous.continuousOn
    exact min_eq_right (eq ▸ small v (right_mem_Icc.mpr hx.2))
  unfold cappedInwardAction inwardWeightedAction inwardAction
  dsimp only
  rw [same v (right_mem_Icc.mpr (ap.trans av)),same 0 (left_mem_Icc.mpr (ap.trans av)),
    show suffixMin q v v=q v by simp [suffixMin] ]
  congr 1; apply intervalIntegral.integral_congr; rw [uIcc_of_le (ap.trans av)]
  intro x hx; exact congrArg (·*g.derivative.eval x) (same x hx).symm

def postTurnHeight (q : ℝ → ℝ) (r : ℝ) := sInf (q '' Ici r)

/-- A coercive one-sided profile attains the effective ordinary cap. -/
theorem postTurnHeight_attained {q : ℝ → ℝ} (qc : Continuous q) (grow : Tendsto q atTop atTop) (a : ℝ) :
    ∃ v≥a, q v=postTurnHeight q a ∧ ∀ r≥a, q v≤q r := by
  obtain ⟨T,high⟩ := ((eventually_ge_atTop a).and (grow.eventually (eventually_ge_atTop (q a)))).exists_forall_of_atTop
  have aT := (high T le_rfl).1
  obtain ⟨v,hv,least⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr aT) qc.continuousOn
  have small (r : ℝ) (ar : a≤r) : q v≤q r := by
    rcases le_total r T with mid|out
    · exact least ⟨ar,mid⟩
    · exact (least (left_mem_Icc.mpr aT)).trans (high r out).2
  have all : IsLeast (q '' Ici a) (q v) := ⟨⟨v,hv.1,rfl⟩,by rintro _ ⟨x,hx,rfl⟩; exact small x hx⟩
  exact ⟨v,hv.1,all.csInf_eq.symm,small⟩

/-- The value of the attained ordinary action minimum equals the
incoming capped functional at the least post-turn height. The shared
integration cut can be chosen anywhere beyond the physical launch turn. -/
theorem turn_minimum_eq_postTurnAction {q : ℝ → ℝ} (g : ℝ[X]) (smooth : ContDiff ℝ 1 q)
    (dq : ∀ x, HasDerivAt q (x*g.eval x) x) (grow : Tendsto q atTop atTop) {u v A : ℝ} (un : 0≤u)
    (ua : Real.sqrt (2*u)≤A) (uv : u≤v) (best : ∀ t≥u, turnInwardAction q g v≤turnInwardAction q g t) :
    turnInwardAction q g v=cappedInwardAction q g (postTurnHeight q (Real.sqrt (2*u))) A := by
  let a := Real.sqrt (2*u)
  have ap : 0≤a := Real.sqrt_nonneg _
  have sq : a^2=2*u := Real.sq_sqrt (by positivity)
  obtain ⟨w,aw,atW,lo⟩ := postTurnHeight_attained smooth.continuous grow a
  obtain ⟨eq,lower⟩ := ordinary_minimum_eq_capped g smooth dq ap aw lo
  rw [← atW,capped_action_cut g smooth ap ua lo]
  have wp := ap.trans aw
  have right := best (w^2/2) (by linarith only [sq,pow_le_pow_left₀ ap aw 2])
  have val : turnInwardAction q g (w^2/2)=inwardAction q g w := by
    unfold turnInwardAction
    rw [show 2*(w^2/2)=w^2 by ring,Real.sqrt_sq wp]
  exact le_antisymm (right.trans_eq (val.trans eq)) (lower _ (Real.sqrt_le_sqrt (by linarith : 2*u≤2*v)))

end SparseLienard
