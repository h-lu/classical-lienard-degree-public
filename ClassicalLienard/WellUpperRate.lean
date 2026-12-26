module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.UpperGapRate
public import ClassicalLienard.OrderedFolds

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology
open Octic (SingleWell largestEntry deletion prefixAction)

private theorem radial_derivative {P Q : ℝ[X]} {σ : ℝ} (profile : ∀ x, Q.eval x=P.eval (σ*x)) (x : ℝ) :
    Q.derivative.eval x=σ*P.derivative.eval (σ*x) := by
  have d : HasDerivAt Q.eval (σ*P.derivative.eval (σ*x)) x := by
    rw [funext profile]
    convert! (P.hasDerivAt (σ*x)).comp x ((hasDerivAt_id x).const_mul σ) using 1; ring
  exact (Q.hasDerivAt x).unique d

private theorem transfer_cross {P Q : ℝ[X]} {σ Y x : ℝ} (profile : ∀ z, Q.eval z=P.eval (σ*z))
    (xp : 0<x) (hit : Q.eval x=Y) (before : ∀ z∈Ico 0 x, Q.eval z<Y) (der : 0<Q.derivative.eval x) :
    FirstCrossing P σ Y x :=
  ⟨xp,(profile x).symm.trans hit,fun z hz => (profile z) ▸ before z hz,(radial_derivative profile x) ▸ der⟩

private theorem well_floor {Q : ℝ[X]} {r p q : ℝ} (W : SingleWell Q r p q) :
    ∀ z≥r, Q.eval q≤Q.eval z := by
  intro x hx
  rcases hx.eq_or_lt with e|rx
  · exact e ▸ W.landing.1.ge
  rcases lt_trichotomy x q with lt|e|gt
  · exact (W.above x (.inl ⟨rx,lt⟩)).le
  · exact e ▸ le_rfl
  · exact (W.above x (.inr gt)).le

private theorem above_crest {P Q : ℝ[X]} {σ r p q Y : ℝ} (profile : ∀ x, Q.eval x=P.eval (σ*x))
    (W : SingleWell Q r p q) (zero : Q.eval 0=0) (grow : Tendsto Q.eval atTop atTop)
    (yp : 0<Y) (high : Q.eval p<Y) :
    q<largestEntry Q Y ∧ FirstCrossing P σ Y (largestEntry Q Y) := by
  obtain ⟨rp,lr,pq⟩ := W.radii
  have pp := rp.trans lr
  have qp := pp.trans pq
  obtain ⟨vp,hit,last⟩ := largest_entry_spec zero grow yp
  let v := largestEntry Q Y
  have low (z : ℝ) (hz : z∈Icc 0 q) : Q.eval z<Y := by
    rcases le_total z p with lt|gt
    · exact (W.pieces.firstRise.monotoneOn ⟨hz.1,lt⟩ ⟨pp.le,le_rfl⟩ lt).trans_lt high
    · exact (W.pieces.descent.antitoneOn ⟨le_rfl,pq.le⟩ ⟨gt,hz.2⟩ gt).trans_lt high
  have qv : q<v := by
    by_contra! le
    exact (low v ⟨vp.le,le⟩).ne hit
  refine ⟨qv,transfer_cross profile vp hit ?_ (W.rising v vp (.inr qv))⟩
  intro z hz
  rcases le_total z q with lt|gt
  · exact low z ⟨hz.1,lt⟩
  · exact (W.pieces.lastRise gt qv.le hz.2).trans_eq hit

/-- Closed-form upper action in the one-well case. When the first
capture is trapped, only the action up to the inner landing is shared. -/
def singleUpper (Q : ℝ[X]) (r p q Y : ℝ) :=
  if Q.eval q<Y ∧ Y<Q.eval p then prefixAction Q r else
    prefixAction Q (largestEntry Q Y)-(if Q.eval q<Y then deletion Q r q else 0)

theorem single_well_upper_gap_rate {P Q : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ Y T r p q : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (yp : 0<Y) (yt : Y<T)
    (profile : ∀ x, Q.eval x=P.eval (σ*x)) (W : SingleWell Q r p q) (highT : Q.eval p<T)
    (minReg : Y≠Q.eval q) (maxReg : Y≠Q.eval p) :
    Tendsto (fun a : CoreParameter => -strength η a.1*Real.log (physicalUpperGap P η σ T Y a)) coreFilter
      (𝓝 (singleUpper Q r p q Y)) := by
  have q0 : Q.eval 0=0 := by simpa [zero] using profile 0
  obtain ⟨K,big⟩ := even_polynomial_tail (P:=P) rfl even top side
  have grow : Tendsto Q.eval atTop atTop := by
    rw [funext profile]
    exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨K,big⟩)
      ((tendsto_rpow_atTop (by exact_mod_cast (by omega : 0<P.natDegree))).const_mul_atTop (half_pos top))
  obtain ⟨g,weight⟩ := exists_radial_slope ((double_zero_iff P).mpr ⟨zero,slope⟩) σ
  have w (x : ℝ) : x*g.eval x=Q.derivative.eval x := (weight x).trans (radial_derivative profile x).symm
  obtain ⟨rp,lr,pq⟩ := W.radii
  have pp := rp.trans lr
  have qp := pp.trans pq
  let v := largestEntry Q Y
  let b := largestEntry Q T
  obtain ⟨qb,B⟩ := above_crest profile W q0 grow (yp.trans yt) highT
  obtain ⟨vp,hit,last⟩ := largest_entry_spec q0 grow yp
  have vb : v≤b := by
    by_contra! past
    have too := (largest_entry_spec q0 grow (yp.trans yt)).2.2 v past
    exact yt.asymm (hit ▸ too)
  have upto (x : ℝ) (xp : 0≤x) (left : x≤p) : RetainedPath Q x [] :=
    .rise .axis xp (W.pieces.firstRise.monotoneOn.mono (Icc_subset_Icc_right left))
  have full := single_well_path W q0 grow yp minReg
  have outside (no : ¬(Q.eval q<Y ∧ Y<Q.eval p)) (A : FirstCrossing P σ Y v) :
      Tendsto (fun a : CoreParameter => -strength η a.1*Real.log (physicalUpperGap P η σ T Y a)) coreFilter
        (𝓝 (singleUpper Q r p q Y)) := by
    have floor (x : ℝ) (hx : v≤x) : P.eval (σ*v)≤P.eval (σ*x) := by
      rw [← profile,← profile,hit]
      exact hx.eq_or_lt.elim (fun eq => eq ▸ hit.ge) (fun h => (last x h).le)
    have raw := core_upper_gap_rate zero slope deg even top ep side yp yt A B (le_refl v) vb floor weight
    rw [← funext profile,full.action w |>.2] at raw
    simp only [singleUpper,ite_eq_right no]
    by_cases greater : Q.eval q<Y
    · simpa [greater] using raw
    · simpa [greater] using raw
  by_cases high : Q.eval p<Y
  · exact outside (fun h => high.asymm h.2) (above_crest profile W q0 grow yp high).2
  have under : Y<Q.eval p := lt_of_le_of_ne (le_of_not_gt high) maxReg
  by_cases tall : Q.eval q<Y
  · obtain ⟨a,ia,atA⟩ := intermediate_value_Icc pp.le Q.continuous.continuousOn ⟨q0.le.trans yp.le,under.le⟩
    have ap : 0<a := ia.1.lt_of_ne (by rintro rfl; exact yp.ne (q0.symm.trans atA))
    have pa : a<p := ia.2.lt_of_ne (fun eq => under.ne (atA.symm.trans (congrArg Q.eval eq)))
    have ra : r<a := by
      by_contra! rev
      have bad := W.pieces.firstRise.monotoneOn ia ⟨rp.le,lr.le⟩ rev
      exact tall.not_ge (W.landing.1 ▸ atA ▸ bad)
    have A := transfer_cross profile ap atA (fun z (hz : z∈Ico 0 a) =>
      (W.pieces.firstRise ⟨hz.1,hz.2.le.trans ia.2⟩ ia hz.2).trans_eq atA) (W.rising a ap (.inl pa))
    have floor (x : ℝ) (hx : a≤x) : P.eval (σ*q)≤P.eval (σ*x) := by
      rw [← profile,← profile]; exact well_floor W x (ra.le.trans hx)
    have raw := core_upper_gap_rate zero slope deg even top ep side yp yt A B (pa.trans pq).le qb.le floor weight
    have jump := inwardAction_level Q g rp.le (lr.trans pq).le W.landing.1.symm
      (fun z (hz : z∈Icc r q) => W.landing.1.symm ▸ well_floor W z hz.1)
    rw [← funext profile,jump,(upto r rp.le lr.le).action w |>.2] at raw
    simpa [singleUpper,tall,under] using raw
  · have lesser : Y<Q.eval q := lt_of_le_of_ne (le_of_not_gt tall) minReg
    have vr : v<r := by
      by_contra! late
      exact lesser.not_ge (hit ▸ well_floor W v late)
    have A := transfer_cross profile vp hit (fun z (hz : z∈Ico 0 v) =>
      (W.pieces.firstRise ⟨hz.1,(hz.2.trans (vr.trans lr)).le⟩ ⟨vp.le,(vr.trans lr).le⟩ hz.2).trans_eq hit)
      (W.rising v vp (.inl (vr.trans lr)))
    exact outside (fun h => tall h.1) A

end ClassicalLienard

