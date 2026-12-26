module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.PhysicalGaps
public import SparseLienard.DescendingCuts

public section

/-! Descending marks for classical fields with a nonzero linear germ.
The shooting interval and its quantitative cuts follow the frozen
DescendingMark and DescendingCuts proofs. The two finite barriers
use the focus theorem, and the hit ordering uses both actual flights. -/
noncomputable section
namespace ClassicalLienard
open SparseLienard Set Polynomial
set_option maxHeartbeats 600000
attribute [local irreducible] field lowerHit turnPotential

/-- A positive inner barrier supplies a short reflected shot. The outer
barrier supplies the whole shooting interval. The launch buffer forces
the final reflected shot past B. Thus every intermediate radius z is
realized, including radii where the primitive vanishes. -/
theorem focus_descending_mark {P : ℝ[X]} {ε σ H p z B C K : ℝ}
    (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2*Real.sqrt ε) (ep : 0<ε) (unit : σ*σ=1)
    (pp : 0<p) (pz : p<z) (zB : z<B) (BC : B<C)
    (inner : 0<P.eval (σ*p)) (outer : P.eval (σ*C)< -H)
    (early : ∀ x∈Icc 0 B, -P.eval (σ*x)≤K) (room : K+Real.sqrt ε*B<H) :
    ∃ A : DescendingMark P ε σ H z,
      B<turnRadius P ε σ A.reference ∧ turnRadius P ε σ A.reference≤C := by
  have nz : (-P).eval 0=0 := by simp [zero]
  have pB := pz.trans zB
  have cp := (pp.trans pB).trans BC
  have negFocus : |(-P).derivative.eval 0|<2*Real.sqrt ε := by simpa using focus
  have stop : H<(-P).eval (σ*C) := by simpa only [eval_neg,neg_neg] using neg_lt_neg outer
  let a := P.eval (σ*p)/2
  have ap : 0<a := half_pos inner
  have small : a<P.eval (σ*p) := half_lt_self inner
  obtain ⟨b,⟨F⟩⟩ := halfFlight_of_focus_barrier zero focus ep unit ap pp small
  obtain ⟨G,_⟩ := F.exists_flip
  let T := turnRadius (-P) ε σ
  have transfer : T (-b)=turnRadius P ε σ a := by
    unfold T turnRadius; rw [F.reflected_turnPotential ep zero]
  obtain ⟨t,ht,tr,_⟩ := F.unique_turn zero ep
  have short : T (-b)≤p := by
    rw [transfer,F.turnRadius_eq ep unit zero ht (sub_eq_zero.mp tr)]
    by_contra! far
    exact small.not_ge (passed_value_le_upper_hit F ep.le unit pp ⟨t,⟨ht.1.le,ht.2.le⟩,far⟩)
  obtain ⟨s,hs,sv,_⟩ := G.unique_turn nz ep
  have rad := G.turnRadius_eq ep unit nz hs (sub_eq_zero.mp sv)
  have before : σ*G.path s 0≤B := rad ▸ short.trans pB.le
  obtain ⟨x,hx,_,_,cost⟩ := G.prefix_max_at_launch ep unit nz hs (sub_eq_zero.mp sv)
  have cap := early x ⟨hx.1,hx.2.trans before⟩
  simp only [eval_neg] at cost
  have order : -b<H := by
    linarith only [room,cost,cap,mul_le_mul_of_nonneg_left before (Real.sqrt_nonneg ε)]
  have family {y : ℝ} (hy : y∈Icc (-b) H) :
      Nonempty (HalfFlight (field (-P) ε) σ y (lowerHit (field (-P) ε) σ y)) := by
    obtain ⟨_,⟨J⟩⟩ := halfFlight_of_focus_barrier nz negFocus ep unit ((neg_pos.mpr F.lower_neg).trans_le hy.1)
      cp (hy.2.trans_lt stop)
    rw [lowerHit_eq J]; exact ⟨J⟩
  let U := (family (right_mem_Icc.mpr order.le)).some
  have bounds := U.turn_radius_bounds ep unit nz cp stop (by simpa only [eval_neg] using early) room
  have cont : ContinuousOn T (Icc (-b) H) := by
    intro y hy
    let J := (family hy).some
    obtain ⟨v,hv,turn,_⟩ := J.unique_turn nz ep
    have sn : σ≠0 := by rintro rfl; norm_num at unit
    exact Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.mul (J.turn_germ ep sn nz hv (sub_eq_zero.mp turn)).1.continuousAt) |>.continuousWithinAt
  obtain ⟨y,hy,hit⟩ := intermediate_value_Ioo order.le cont
    (show z∈Ioo (T (-b)) (T H) from ⟨short.trans_lt pz,zB.trans bounds.1⟩)
  let J := (family ⟨hy.1.le,hy.2.le⟩).some
  have flip {v w : ℝ} (I : HalfFlight (field (-P) ε) σ v w) :
      Nonempty (HalfFlight (field P ε) σ (-w) (-v)) := by
    obtain ⟨V,_⟩ := I.exists_flip
    exact ⟨by simpa only [neg_neg] using V⟩
  let V := (flip J).some
  let W := (flip U).some
  have mirror {v w : ℝ} (I : HalfFlight (field P ε) σ v (-w)) : T w=turnRadius P ε σ v := by
    unfold T turnRadius
    rw [show turnPotential (-P) ε σ w=turnPotential P ε σ v by simpa using I.reflected_turnPotential ep zero]
  have mark := (mirror V).symm.trans hit
  have high := mirror W
  change B<T H ∧ T H≤C at bounds
  rw [high] at bounds
  obtain ⟨q,hq,turn,_⟩ := V.unique_turn zero ep
  have coord := (V.turnRadius_eq ep unit zero hq (sub_eq_zero.mp turn)).symm.trans mark
  have coord' : σ*z=V.path q 0 := by rw [← coord,← mul_assoc,unit,one_mul]
  refine ⟨⟨_,_,_,V,W,q,hq,coord,?_,neg_lt_neg hy.2,?_,mark⟩,bounds⟩
  · rw [coord']; exact sub_eq_zero.mp turn
  · exact neg_lt_neg (strict_hit_of_launch ep unit J U hy.2)

/-- One tolerance works for any coefficient family, either side, and
every target ordinate in its stated band. The common gap is in turning
potential, the coordinate used by the logarithmic flight estimate. -/
theorem focus_cuts_realize {E : ℝ → ℝ} {H : ℝ} (D : DescendingCuts E H) (hp : 0<H) :
    ∃ η>0, ∀ {P : ℝ[X]} {ε σ k : ℝ}, P.eval 0=0 → |P.derivative.eval 0|<2*Real.sqrt ε → 0<ε → σ*σ=1 →
      |k|<η → Real.sqrt ε*D.buffer<η →
      (∀ x∈Icc 0 D.cut, |P.eval (σ*x)-E x|<η) →
      ∃ z∈Ioo D.left D.right, ∃ A : DescendingMark P ε σ H z,
        A.flight.path A.time 1=k ∧ D.buffer<turnRadius P ε σ A.reference ∧
        turnRadius P ε σ A.reference≤D.cut ∧ D.gap<turnPotential P ε σ A.reference-turnPotential P ε σ A.upper := by
  obtain ⟨η,ep,small⟩ := exists_between (lt_min (lt_min (half_pos D.left_pos) (half_pos (neg_pos.mpr D.right_neg)))
    (lt_min (by linarith : 0<H/4) (sub_pos.mpr D.barrier)))
  obtain ⟨⟨left,right⟩,quarter,outer⟩ := lt_min_iff.mp small |>.imp_left lt_min_iff.mp |>.imp_right lt_min_iff.mp
  refine ⟨η,ep,?_⟩
  intro P ε σ k zero focus εp unit near clock close
  have lp := zero_lt_one.trans D.beyond
  have rp := lp.trans D.interval
  have bp := rp.trans D.separated
  have rc := D.separated.trans D.finite
  have lval := abs_lt.mp (close D.left ⟨lp.le,(D.interval.trans rc).le⟩)
  have rval := abs_lt.mp (close D.right ⟨rp.le,rc.le⟩)
  have cval := abs_lt.mp (close D.cut (right_mem_Icc.mpr (bp.trans D.finite).le))
  obtain ⟨z,hz,hval⟩ := intermediate_value_Ioo' D.interval.le (P.continuous.comp (continuous_const.mul continuous_id)).continuousOn
    (show k∈Ioo (P.eval (σ*D.right)) (P.eval (σ*D.left)) from
      ⟨by linarith only [rval.2,right,(abs_lt.mp near).1],by linarith only [lval.1,left,(abs_lt.mp near).2]⟩)
  obtain ⟨A,lower,upper⟩ := focus_descending_mark (H := H) zero focus εp unit lp hz.1 (hz.2.trans D.separated) D.finite
    (by linarith only [lval.1,left,ep]) (by linarith only [cval.2,outer]) (K := H/2+η)
    (fun x hx => by have ne := abs_lt.mp (close x ⟨hx.1,hx.2.trans D.finite.le⟩)
                    linarith only [D.cap x hx,ne.1]) (by linarith only [quarter,clock])
  exact ⟨z,hz,A,A.turning.trans hval,lower,upper,
    (A.potential_gap εp zero (lp.trans hz.1).le hz.2.le D.separated lower).2⟩

end ClassicalLienard
