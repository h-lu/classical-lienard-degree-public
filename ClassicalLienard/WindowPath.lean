module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.WellUpperRate
import all ClassicalLienard.WellUpperRate

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology
open Octic (largestEntry prefixAction deletion)
open private transfer_cross radial_derivative from ClassicalLienard.WellUpperRate

structure FoldWindow where
  landing : ℝ
  peak : ℝ
  minimum : ℝ

/-- Radial geometry supplied by (H1) and (H2). Each step starts at the
preceding minimum, passes one rising branch and one folded branch, and
continues at the outer minimum. -/
inductive OrderedWindows (Q : ℝ[X]) : ℝ → List FoldWindow → Prop
  | tail {lo} (rise : StrictMonoOn Q.eval (Ici lo)) (slope : ∀ x>lo, 0<Q.derivative.eval x) :
      OrderedWindows Q lo []
  | well {lo w more} (order : lo<w.landing ∧ w.landing<w.peak ∧ w.peak<w.minimum)
      (rise : StrictMonoOn Q.eval (Icc lo w.peak)) (slope : ∀ x∈Ioo lo w.peak, 0<Q.derivative.eval x)
      (cap : ∀ x∈Icc w.peak w.minimum, Q.eval x≤Q.eval w.peak)
      (same : Q.eval w.landing=Q.eval w.minimum) (floor : ∀ x≥w.landing, Q.eval w.minimum≤Q.eval x)
      (separated : ∀ u∈more, Q.eval w.peak<Q.eval u.minimum)
      (next : OrderedWindows Q w.minimum more) : OrderedWindows Q lo (w::more)

theorem Octic.SingleWell.orderedWindows {Q : ℝ[X]} {r p q : ℝ} (W : Octic.SingleWell Q r p q) :
    OrderedWindows Q 0 [⟨r,p,q⟩] := by
  have pp := W.radii.1.trans W.radii.2.1
  have qp := pp.trans W.radii.2.2
  refine .well W.radii W.pieces.firstRise (fun x hx => W.rising x hx.1 (.inl hx.2)) ?_ W.landing.1 ?_
    (by simp) (.tail W.pieces.lastRise (fun x hx => W.rising x (qp.trans hx) (.inr hx)))
  · intro x hx
    exact W.pieces.descent.antitoneOn (left_mem_Icc.mpr W.radii.2.2.le) hx hx.1
  · intro x hx
    rcases hx.eq_or_lt with e|rx
    · exact e ▸ W.landing.1.ge
    rcases lt_trichotomy x q with lt|e|gt
    · exact (W.above x (.inl ⟨rx,lt⟩)).le
    · exact e ▸ le_rfl
    · exact (W.above x (.inr gt)).le

def FoldWindow.jump (w : FoldWindow) := (w.landing,w.minimum)

theorem OrderedWindows.incoming {Q : ℝ[X]} {lo : ℝ} {ws : List FoldWindow} (W : OrderedWindows Q lo ws) :
    FoldChain Q lo (ws.map FoldWindow.jump) := by
  induction W with
  | tail rise _ => exact .tail rise.monotoneOn
  | well order rise _ _ eq floor _ _ ih =>
    exact .well order.1 (order.2.1.trans order.2.2) (rise.monotoneOn.mono (Icc_subset_Icc_right order.2.1.le)) eq floor ih

/-- Recursive form of the printed upper retained action. A passed
window subtracts its full deletion. Inside a window the prefix stops at
its landing. Below the remaining windows it stops at the last root. -/
def upperRetained (Q : ℝ[X]) (Y : ℝ) : List FoldWindow → ℝ
  | [] => prefixAction Q (largestEntry Q Y)
  | w::ws => if Y<Q.eval w.minimum then prefixAction Q (largestEntry Q Y) else
      if Y<Q.eval w.peak then prefixAction Q w.landing else
        upperRetained Q Y ws-deletion Q w.landing w.minimum

private theorem past_start {Q : ℝ[X]} {lo Y : ℝ} (z0 : Q.eval 0=0) (grow : Tendsto Q.eval atTop atTop)
    (yp : 0<Y) (under : Q.eval lo<Y) : lo<largestEntry Q Y := by
  obtain ⟨_,hit,last⟩ := largest_entry_spec z0 grow yp
  by_contra! ge
  rcases ge.eq_or_lt with e|lt
  · exact under.ne ((congrArg Q.eval e).symm.trans hit)
  · exact under.asymm (last lo lt)

private theorem below_old_peak {Q : ℝ[X]} {lo Y : ℝ} {w : FoldWindow}
    (order : lo<w.landing ∧ w.landing<w.peak ∧ w.peak<w.minimum)
    (early : ∀ x∈Ico 0 lo, Q.eval x<Y) (rise : StrictMonoOn Q.eval (Icc lo w.peak))
    (cap : ∀ x∈Icc w.peak w.minimum, Q.eval x≤Q.eval w.peak) (high : Q.eval w.peak<Y) :
    ∀ x∈Icc 0 w.minimum, Q.eval x<Y := by
  intro x hx
  rcases lt_or_ge x lo with old|later
  · exact early x ⟨hx.1,old⟩
  rcases le_total x w.peak with up|down
  · exact (rise.monotoneOn ⟨later,up⟩ ⟨(order.1.trans order.2.1).le,le_rfl⟩ up).trans_lt high
  · exact (cap x ⟨down,hx.2⟩).trans_lt high

private theorem cross_on_rise {P Q : ℝ[X]} {σ Y lo a p : ℝ} (profile : ∀ x, Q.eval x=P.eval (σ*x))
    (early : ∀ x∈Ico 0 lo, Q.eval x<Y) (positive : 0<a) (la : lo<a) (ap : a<p) (hit : Q.eval a=Y)
    (rise : StrictMonoOn Q.eval (Icc lo p)) (slope : ∀ x∈Ioo lo p, 0<Q.derivative.eval x) :
    FirstCrossing P σ Y a := by
  refine transfer_cross profile positive hit ?_ (slope a ⟨la,ap⟩)
  intro x hx
  rcases lt_or_ge x lo with old|later
  · exact early x ⟨hx.1,old⟩
  · exact (rise ⟨later,(hx.2.trans ap).le⟩ ⟨la.le,ap.le⟩ hx.2).trans_eq hit

private theorem cross_on_tail {P Q : ℝ[X]} {σ Y lo : ℝ} (profile : ∀ x, Q.eval x=P.eval (σ*x))
    (z0 : Q.eval 0=0) (grow : Tendsto Q.eval atTop atTop) (yp : 0<Y) (under : Q.eval lo<Y)
    (early : ∀ x∈Ico 0 lo, Q.eval x<Y) (rise : StrictMonoOn Q.eval (Ici lo)) (slope : ∀ x>lo, 0<Q.derivative.eval x) :
    FirstCrossing P σ Y (largestEntry Q Y) := by
  obtain ⟨vp,hit,_⟩ := largest_entry_spec z0 grow yp
  have lv := past_start z0 grow yp under
  refine transfer_cross profile vp hit ?_ (slope _ lv)
  intro x hx
  rcases lt_or_ge x lo with old|later
  · exact early x ⟨hx.1,old⟩
  · exact (rise later lv.le hx.2).trans_eq hit

theorem OrderedWindows.reference {P Q : ℝ[X]} {σ T : ℝ} (profile : ∀ x, Q.eval x=P.eval (σ*x))
    (z0 : Q.eval 0=0) (grow : Tendsto Q.eval atTop atTop) (tp : 0<T)
    {lo : ℝ} {ws : List FoldWindow} (W : OrderedWindows Q lo ws) (lo0 : 0≤lo) (under : Q.eval lo<T)
    (early : ∀ x∈Ico 0 lo, Q.eval x<T) (high : ∀ w∈ws, Q.eval w.peak<T) :
    FirstCrossing P σ T (largestEntry Q T) := by
  induction W with
  | tail rise slope => exact cross_on_tail profile z0 grow tp under early rise slope
  | @well lo w ws order rise _ cap _ _ _ _ ih =>
    have q0 := lo0.trans ((order.1.trans order.2.1).trans order.2.2).le
    have skipped := below_old_peak order early rise cap (high w List.mem_cons_self)
    exact ih q0 (skipped _ (right_mem_Icc.mpr q0)) (fun x hx => skipped x (Ico_subset_Icc_self hx))
      (fun j hj => high j (List.mem_cons_of_mem _ hj))

/-- Select the first true capture and the minimum that sets its rate,
walking every earlier window once. The same induction covers arbitrarily
many windows and levels in the interior of a window. -/
theorem OrderedWindows.select {P Q g : ℝ[X]} {σ Y : ℝ} (profile : ∀ x, Q.eval x=P.eval (σ*x))
    (z0 : Q.eval 0=0) (grow : Tendsto Q.eval atTop atTop) (yp : 0<Y)
    (weight : ∀ x, x*g.eval x=Q.derivative.eval x) {lo : ℝ} {ws : List FoldWindow}
    (W : OrderedWindows Q lo ws) (under : Q.eval lo<Y) (early : ∀ x∈Ico 0 lo, Q.eval x<Y)
    (regular : ∀ w∈ws, Y≠Q.eval w.minimum ∧ Y≠Q.eval w.peak)
    {old : List (ℝ×ℝ)} (start : RetainedPath Q lo old) :
    ∃ a v, FirstCrossing P σ Y a ∧ a≤v ∧ (∀ x≥a, Q.eval v≤Q.eval x) ∧
      inwardAction Q.eval g v=upperRetained Q Y ws-(old.map (fun j => deletion Q j.1 j.2)).sum := by
  obtain ⟨vp,hit,last⟩ := largest_entry_spec z0 grow yp
  let V := largestEntry Q Y
  have floorV (x : ℝ) (hx : V≤x) : Q.eval V≤Q.eval x := by
    rw [hit]; exact hx.eq_or_lt.elim (fun eq => eq ▸ hit.ge) (fun lt => (last x lt).le)
  induction W generalizing old with
  | tail rise slope =>
    have lv := past_start z0 grow yp under
    exact ⟨V,V,cross_on_tail profile z0 grow yp under early rise slope,le_rfl,floorV,
      (start.rise lv.le (rise.monotoneOn.mono Icc_subset_Ici_self)).action weight |>.2⟩
  | @well lo w ws order rise slope cap eq floor _ _ ih =>
    have lo0 := (start.action weight).1
    have lr := order.1
    have rp := order.2.1
    have pq := order.2.2
    let atLand := start.rise lr.le (rise.monotoneOn.mono (Icc_subset_Icc_right rp.le))
    have jumped := atLand.jump (rp.trans pq).le eq.symm (fun x hx => eq.symm ▸ floor x hx.1)
    by_cases low : Y<Q.eval w.minimum
    · have vr : V<w.landing := by
        by_contra! late
        exact low.not_ge (hit ▸ floor V late)
      have lv := past_start z0 grow yp under
      have A := cross_on_rise profile early vp lv (vr.trans rp) hit rise slope
      have path := start.rise lv.le (rise.monotoneOn.mono (Icc_subset_Icc_right (vr.trans rp).le))
      exact ⟨V,V,A,le_rfl,floorV,by simpa only [upperRetained,ite_eq_left low] using (path.action weight).2⟩
    by_cases trap : Y<Q.eval w.peak
    · have higher : Q.eval w.minimum<Y := lt_of_le_of_ne (le_of_not_gt low) (regular _ List.mem_cons_self).1.symm
      obtain ⟨a,ha,atA⟩ := intermediate_value_Icc rp.le Q.continuous.continuousOn ⟨eq ▸ higher.le,trap.le⟩
      have ra : w.landing<a := ha.1.lt_of_ne (fun e => higher.ne (eq.symm.trans ((congrArg Q.eval e).trans atA)))
      have ap : a<w.peak := ha.2.lt_of_ne (fun e => trap.ne (atA.symm.trans (congrArg Q.eval e)))
      have A := cross_on_rise profile early (lo0.trans_lt (lr.trans ra)) (lr.trans ra) ap atA rise slope
      have j := inwardAction_level Q g (lo0.trans lr.le) (rp.trans pq).le eq.symm
        (fun z (hz : z∈Icc w.landing w.minimum) => eq.symm ▸ floor z hz.1)
      refine ⟨a,w.minimum,A,(ap.trans pq).le,fun x hx => floor x (ra.le.trans hx),?_⟩
      rw [j,upperRetained,ite_eq_right low,ite_eq_left trap]
      exact (atLand.action weight).2
    · have high := lt_of_le_of_ne (le_of_not_gt trap) (regular _ List.mem_cons_self).2.symm
      have q0 := lo0.trans ((lr.trans rp).trans pq).le
      have skipped := below_old_peak order early rise cap high
      obtain ⟨a,v,cr,av,floorV,energy⟩ := ih (skipped _ (right_mem_Icc.mpr q0)) (fun x hx => skipped x (Ico_subset_Icc_self hx))
        (fun j hj => regular j (List.mem_cons_of_mem _ hj)) jumped
      refine ⟨a,v,cr,av,floorV,?_⟩
      simp only [List.map_cons,List.sum_cons] at energy
      rw [upperRetained,ite_eq_right low,ite_eq_right trap,energy]
      ring

/-- Both rates in Proposition 3.1(ii) in their explicit retained-action
form. On each side all allowed tilts share the same limiting actions. -/
theorem core_ordered_gap_rates {P Q : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ Y T : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (yp : 0<Y) (yt : Y<T)
    (profile : ∀ x, Q.eval x=P.eval (σ*x)) {ws : List FoldWindow} (W : OrderedWindows Q 0 ws)
    (regular : ∀ w∈ws, Y≠Q.eval w.minimum ∧ Y≠Q.eval w.peak)
    (above : ∀ w∈ws, Q.eval w.peak<T) (critical : ∀ x>0, Q.derivative.eval x=0 → Q.eval x<T) :
    Tendsto (fun p : CoreParameter => -strength η p.1*Real.log (physicalUpperGap P η σ T Y p)) coreFilter
      (𝓝 (upperRetained Q Y ws)) ∧
    Tendsto (fun p : CoreParameter => -strength η p.1*Real.log (physicalIncomingGap P η σ T Y p)) coreFilter
      (𝓝 (prefixAction Q (largestEntry Q Y)-((passedJumps Q Y (ws.map FoldWindow.jump)).map (fun j => deletion Q j.1 j.2)).sum)) := by
  have q0 : Q.eval 0=0 := by simpa [zero] using profile 0
  obtain ⟨K,big⟩ := even_polynomial_tail (P:=P) rfl even top side
  have grow : Tendsto Q.eval atTop atTop := by
    rw [funext profile]
    exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨K,big⟩)
      ((tendsto_rpow_atTop (by exact_mod_cast (by omega : 0<P.natDegree))).const_mul_atTop (half_pos top))
  obtain ⟨g,weight⟩ := exists_radial_slope ((double_zero_iff P).mpr ⟨zero,slope⟩) σ
  have w (x : ℝ) := (weight x).trans (radial_derivative profile x).symm
  have B := W.reference profile q0 grow (yp.trans yt) le_rfl (q0.le.trans_lt (yp.trans yt)) (by simp) above
  obtain ⟨a,v,A,av,floor,cost⟩ := W.select profile q0 grow yp w (q0.le.trans_lt yp) (by simp) regular .axis
  have vb : v≤largestEntry Q T := by
    by_contra! right
    have after := (largest_entry_spec q0 grow (yp.trans yt)).2.2 v right
    have lo := floor a le_rfl
    rw [profile a,A.hit] at lo
    exact yt.not_ge (after.le.trans lo)
  have limit := core_upper_gap_rate zero slope deg even top ep side yp yt A B av vb
    (fun x hx => (profile v) ▸ (profile x) ▸ floor x hx) weight
  rw [← funext profile,cost,List.map_nil,List.sum_nil,sub_zero] at limit
  refine ⟨limit,core_incoming_ordered_folds zero slope deg even top ep side yp yt profile critical W.incoming ?_⟩
  intro j hj
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
  exact (regular u hu).1

end ClassicalLienard

