module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.IncomingGapRate
public import ClassicalLienard.OcticGeometry
public import SparseLienard.OrdinaryMinimum

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology
open Octic (largestEntry prefixAction deletion SingleWell)

private theorem last_root {q : ℝ → ℝ} (qc : Continuous q) (grow : Tendsto q atTop atTop)
    {a h : ℝ} (early : q a<h) :
    ∃ v>a, q v=h ∧ ∀ x>v, h<q x := by
  obtain ⟨B,high⟩ := eventually_atTop.mp ((grow.eventually_gt_atTop h).and (eventually_gt_atTop a))
  have aB := (high B le_rfl).2
  obtain ⟨u,iu,eq⟩ := intermediate_value_Icc aB.le qc.continuousOn ⟨early.le,(high B le_rfl).1.le⟩
  let S := Icc a B ∩ q ⁻¹' {h}
  have ks : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage qc)
  obtain ⟨v,hv,largest⟩ := ks.exists_isGreatest ⟨u,iu,eq⟩
  have atV : q v=h := hv.2
  have av := hv.1.1.lt_of_ne (by rintro rfl; exact early.ne atV)
  refine ⟨v,av,atV,?_⟩
  intro x vx
  by_contra! low
  by_cases xB : x≤B
  · obtain ⟨r,hr,hit⟩ := intermediate_value_Icc xB qc.continuousOn ⟨low,(high B le_rfl).1.le⟩
    have rv := largest (show r∈S from ⟨⟨(av.trans vx).le.trans hr.1,hr.2⟩,hit⟩)
    linarith only [rv,hr.1,vx]
  · exact (high x (le_of_not_ge xB)).1.not_ge low

theorem largest_entry_spec {P : ℝ[X]} (zero : P.eval 0=0) (grow : Tendsto P.eval atTop atTop)
    {Y : ℝ} (yp : 0<Y) :
    0<largestEntry P Y ∧ P.eval (largestEntry P Y)=Y ∧ ∀ x>largestEntry P Y, Y<P.eval x := by
  obtain ⟨v,vp,hit,later⟩ := last_root P.continuous grow (zero ▸ yp)
  have top : IsGreatest {x : ℝ | 0<x ∧ P.eval x=Y} v :=
    ⟨⟨vp,hit⟩,fun x hx => le_of_not_gt (fun lt => (later x lt).ne' hx.2)⟩
  have e : largestEntry P Y=v := top.csSup_eq
  rw [e]
  exact ⟨vp,hit,later⟩

/-- A reference above every positive critical value separates its finite
outward turn from the last input crossing by a strictly buffered cut. -/
theorem reference_cut {P : ℝ[X]} (zero : P.eval 0=0) (grow : Tendsto P.eval atTop atTop)
    {Y T : ℝ} (yp : 0<Y) (yt : Y<T) (critical : ∀ x>0, P.derivative.eval x=0 → P.eval x<T) :
    ∃ R>largestEntry P Y, (∀ x∈Icc 0 R, P.eval x<T) ∧
      ∀ x≥R, Y+(T-Y)/2≤P.eval x := by
  obtain ⟨vp,hit,_⟩ := largest_entry_spec zero grow yp
  let mid := Y+(T-Y)/2
  have big : Y < mid := by dsimp [mid]; linarith
  obtain ⟨R,far,atR,tail⟩ := last_root P.continuous grow (hit ▸ big)
  have rp := vp.trans far
  refine ⟨R,far,?_,fun x hx => hx.eq_or_lt.elim (fun e => e ▸ atR.ge) (fun lt => (tail x lt).le)⟩
  obtain ⟨z,hz,mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr rp.le) P.continuous.continuousOn
  have high : P.eval z<T := by
    rcases hz.1.eq_or_lt with e|zp
    · rw [← e,zero]; exact yp.trans yt
    rcases hz.2.eq_or_lt with e|zr
    · rw [e,atR]; dsimp [mid]; linarith
    exact critical z zp ((P.hasDerivAt z).deriv.symm.trans (mx.isLocalMax (Icc_mem_nhds zp zr)).deriv_eq_zero)
  exact fun x hx => (mx hx).trans_lt high

/-- A radial itinerary ending at a level root. Every jump records the
transverse inner landing and the subsequent minimum of that level. -/
inductive RetainedPath (P : ℝ[X]) : ℝ → List (ℝ×ℝ) → Prop
  | axis : RetainedPath P 0 []
  | rise {a b jumps} (prev : RetainedPath P a jumps) (ab : a≤b) (mono : MonotoneOn P.eval (Icc a b)) :
      RetainedPath P b jumps
  | jump {a b jumps} (prev : RetainedPath P a jumps) (ab : a≤b) (same : P.eval b=P.eval a)
      (floor : ∀ x∈Icc a b, P.eval a≤P.eval x) : RetainedPath P b ((a,b)::jumps)

private theorem prefix_increment {P : ℝ[X]} (zero : P.derivative.eval 0=0) (a b : ℝ) :
    prefixAction P b-prefixAction P a=deletion P a b := by
  exact intervalIntegral.integral_interval_sub_left ((Octic.energy_continuous zero).intervalIntegrable ..)
    ((Octic.energy_continuous zero).intervalIntegrable ..)

theorem RetainedPath.action {P g : ℝ[X]} (weight : ∀ x, x*g.eval x=P.derivative.eval x)
    {v : ℝ} {jumps : List (ℝ×ℝ)} (path : RetainedPath P v jumps) :
    0≤v ∧ inwardAction P.eval g v=prefixAction P v-(jumps.map (fun z => deletion P z.1 z.2)).sum := by
  have zero := (weight 0).symm.trans (zero_mul _)
  induction path with
  | axis => simp [inwardAction,prefixAction,suffixMin]
  | @rise a b js _ ab mono ih =>
    refine ⟨ih.1.trans ab,?_⟩
    have incr := inwardAction_rise P g ih.1 ab mono
    have point (x : ℝ) : P.derivative.eval x*g.eval x=P.derivative.eval x^2/x := by
      rw [← weight]; rcases eq_or_ne x 0 with rfl|xn
      · simp
      · field_simp
    have same : (∫ x in a..b, P.derivative.eval x*g.eval x)=deletion P a b := by simp only [point,deletion]
    rw [same] at incr
    linarith only [incr,ih.2,prefix_increment zero a b]
  | @jump a b js _ ab eq floor ih =>
    refine ⟨ih.1.trans ab,?_⟩
    simp only [List.map_cons,List.sum_cons]
    rw [inwardAction_level P g ih.1 ab eq floor]
    linarith only [ih.2,prefix_increment zero a b]

/-- Incoming limit in the manuscript's sum-of-deletions coordinates,
for any finite number of ordered jumps in the radial profile. -/
theorem incoming_retained_rate {P Q : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ T Y : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (yp : 0<Y) (yt : Y<T)
    (profile : ∀ x, Q.eval x=P.eval (σ*x)) (critical : ∀ x>0, Q.derivative.eval x=0 → Q.eval x<T)
    {jumps : List (ℝ×ℝ)} (path : RetainedPath Q (largestEntry Q Y) jumps) :
    Tendsto (fun p : CoreParameter => -strength η p.1*Real.log (physicalIncomingGap P η σ T Y p)) coreFilter
      (𝓝 (prefixAction Q (largestEntry Q Y)-(jumps.map (fun z => deletion Q z.1 z.2)).sum)) := by
  have q0 : Q.eval 0=0 := by simpa [zero] using profile 0
  have grow : Tendsto Q.eval atTop atTop := by
    obtain ⟨K,big⟩ := even_polynomial_tail (P:=P) rfl even top side
    rw [funext profile]
    apply tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨K,big⟩)
    exact (tendsto_rpow_atTop (by exact_mod_cast (by omega : 0<P.natDegree))).const_mul_atTop (half_pos top)
  obtain ⟨g,weight⟩ := exists_radial_slope ((double_zero_iff P).mpr ⟨zero,slope⟩) σ
  have w (x : ℝ) : x*g.eval x=Q.derivative.eval x := by
    rw [weight]
    have der := (P.hasDerivAt (σ*x)).comp x ((hasDerivAt_id x).const_mul σ)
    have d : HasDerivAt Q.eval (P.derivative.eval (σ*x)*σ) x := by
      rw [funext profile]; convert! der using 1; ring
    rw [mul_comm]; exact d.unique (Q.hasDerivAt x)
  obtain ⟨R,greater,early,outer⟩ := reference_cut q0 grow yp yt critical
  let v := largestEntry Q Y
  obtain ⟨vp,hit,after⟩ := largest_entry_spec q0 grow yp
  have floor (x : ℝ) (hx : v≤x) : Y≤Q.eval x := hx.eq_or_lt.elim (fun e => e ▸ hit.ge) (fun h => (after x h).le)
  have lim := core_incoming_gap_rate_at_cut zero slope deg even top ep side (yp.trans yt) (vp.trans greater) (half_pos (sub_pos.mpr yt))
    (fun x hx => (profile x) ▸ early x hx) (fun x hx => (profile x) ▸ outer x hx) weight
  rw [← funext profile] at lim
  have sm : ContDiff ℝ 1 Q.eval := by simpa using Polynomial.contDiff_aeval (𝕜:=ℝ) Q 1
  rw [capped_action_cut g sm vp.le greater.le floor] at lim
  have closed := (ordinary_minimum_eq_capped g sm (fun x => (w x).symm ▸ Q.hasDerivAt x)
    (a:=v) vp.le (le_refl v) (fun x hx => hit ▸ floor x hx)).1
  rw [show Q.eval v=Y from hit] at closed
  rw [← closed,path.action w |>.2] at lim
  exact lim

/-- The single-well path at every regular entrance, both inside and outside
the height window, with the deletion decided by its actual minimum level. -/
theorem single_well_path {P : ℝ[X]} {r p q Y : ℝ} (W : SingleWell P r p q)
    (zero : P.eval 0=0) (grow : Tendsto P.eval atTop atTop) (yp : 0<Y) (regular : Y≠P.eval q) :
    RetainedPath P (largestEntry P Y) (if P.eval q<Y then [(r,q)] else []) := by
  obtain ⟨vp,hit,tail⟩ := largest_entry_spec zero grow yp
  let v := largestEntry P Y
  have floor (x : ℝ) (rx : r≤x) : P.eval q≤P.eval x := by
    rcases rx.eq_or_lt with e|rlt
    · exact e ▸ W.landing.1.ge
    rcases lt_trichotomy x q with lt|e|gt
    · exact (W.above x (.inl ⟨rlt,lt⟩)).le
    · exact e ▸ le_rfl
    · exact (W.above x (.inr gt)).le
  by_cases higher : P.eval q<Y
  · rw [ite_eq_left higher]
    have qv : q<v := by
      by_contra! rev
      rcases rev.eq_or_lt with e|lt
      · have eq := congrArg P.eval e
        change P.eval v=Y at hit
        exact higher.ne (eq.symm.trans hit)
      · exact higher.asymm (tail q lt)
    obtain ⟨rp,rp',pq⟩ := W.radii
    have first := (RetainedPath.axis (P:=P)).rise rp.le (W.pieces.firstRise.monotoneOn.mono (Icc_subset_Icc_right rp'.le))
    have jumped := first.jump (rp'.trans pq).le W.landing.1.symm (fun x hx => W.landing.1.symm ▸ floor x hx.1)
    exact jumped.rise qv.le (W.pieces.lastRise.monotoneOn.mono Icc_subset_Ici_self)
  · rw [ite_eq_right higher]
    have below := lt_of_le_of_ne (le_of_not_gt higher) regular
    have vr : v<r := by
      by_contra! ge
      have impossible := floor v ge
      exact below.not_ge (hit ▸ impossible)
    exact (RetainedPath.axis (P:=P)).rise vp.le (W.pieces.firstRise.monotoneOn.mono (Icc_subset_Icc_right (vr.trans W.radii.2.1).le))

end ClassicalLienard

