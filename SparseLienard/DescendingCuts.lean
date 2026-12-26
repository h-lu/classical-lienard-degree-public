module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.DescendingMark

@[expose] public section

/-! Fixed radial cuts for a descending inverse and a deeper physical
reference. The margins are independent of the moving polynomial and target. -/
noncomputable section
namespace SparseLienard
open Set Polynomial

structure DescendingCuts (E : ℝ → ℝ) (H : ℝ) where
  left : ℝ
  right : ℝ
  buffer : ℝ
  cut : ℝ
  beyond : 1<left
  interval : left<right
  separated : right<buffer
  finite : buffer<cut
  left_pos : 0<E left
  right_neg : E right<0
  cap : ∀ x∈Icc 0 buffer, -E x≤H/2
  barrier : E cut< -H

/-- Four common cuts can be chosen by ordinary inversion of fixed
levels on a continuous descent. -/
theorem descending_cuts_of_descent {E : ℝ → ℝ} {H C : ℝ} (hp : 0<H)
    (cont : Continuous E) (initial : ∀ x∈Icc 0 1, 0≤E x) (peak : 0<E 1)
    (one : 1<C) (stop : E C< -H) (fall : AntitoneOn E (Icc 1 C)) :
    Nonempty (DescendingCuts E H) := by
  obtain ⟨B,hB,eqB⟩ := intermediate_value_Ioo' one.le cont.continuousOn
    (show -H/2∈Ioo (E C) (E 1) from ⟨by linarith,by linarith⟩)
  obtain ⟨r,hr,eqr⟩ := intermediate_value_Ioo' hB.1.le cont.continuousOn
    (show -H/4∈Ioo (E B) (E 1) from ⟨by linarith,by linarith⟩)
  obtain ⟨l,hl,eql⟩ := intermediate_value_Ioo' hr.1.le cont.continuousOn
    (show E 1/2∈Ioo (E r) (E 1) from ⟨by linarith,half_lt_self peak⟩)
  refine ⟨⟨l,r,B,C,hl.1,hl.2,hr.2,hB.2,by linarith,by linarith,?_,stop⟩⟩
  intro x hx
  rcases le_total x 1 with le|ge
  · linarith only [initial x ⟨hx.1,le⟩,hp]
  · have := fall ⟨ge,hx.2.trans hB.2.le⟩ ⟨hB.1.le,hB.2.le⟩ hx.2
    linarith only [this,eqB]

def DescendingCuts.gap {E : ℝ → ℝ} {H : ℝ} (D : DescendingCuts E H) :=
  (D.buffer^2-D.right^2)/2

theorem DescendingCuts.gap_pos {E : ℝ → ℝ} {H : ℝ} (D : DescendingCuts E H) : 0<D.gap := by
  have pos := (zero_lt_one.trans D.beyond).trans D.interval
  have sqr := pow_lt_pow_left₀ D.separated pos.le (by decide : (2:ℕ)≠0)
  unfold gap; linarith

/-- One tolerance works for any coefficient family, either side, and
every target ordinate in its stated band. The common gap is in turning
potential, the coordinate used by the logarithmic flight estimate. -/
theorem DescendingCuts.realize {E : ℝ → ℝ} {H : ℝ} (D : DescendingCuts E H) (hp : 0<H) :
    ∃ η>0, ∀ {P : ℝ[X]} {ε σ k : ℝ}, X^2∣P → 0<ε → σ*σ=1 →
      |k|<η → Real.sqrt ε*D.buffer<η →
      (∀ x∈Icc 0 D.cut, |P.eval (σ*x)-E x|<η) →
      ∃ z∈Ioo D.left D.right, ∃ A : DescendingMark P ε σ H z,
        A.flight.path A.time 1=k ∧ D.buffer<turnRadius P ε σ A.reference ∧
        turnRadius P ε σ A.reference≤D.cut ∧ D.gap<turnPotential P ε σ A.reference-turnPotential P ε σ A.upper := by
  obtain ⟨η,ep,small⟩ := exists_between (lt_min (lt_min (half_pos D.left_pos) (half_pos (neg_pos.mpr D.right_neg)))
    (lt_min (by linarith : 0<H/4) (sub_pos.mpr D.barrier)))
  obtain ⟨⟨left,right⟩,quarter,outer⟩ := lt_min_iff.mp small |>.imp_left lt_min_iff.mp |>.imp_right lt_min_iff.mp
  refine ⟨η,ep,?_⟩
  intro P ε σ k dvd εp unit near clock close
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
  obtain ⟨A,lower,upper⟩ := descending_mark (H := H) dvd εp unit lp hz.1 (hz.2.trans D.separated) D.finite
    (by linarith only [lval.1,left,ep]) (by linarith only [cval.2,outer]) (K := H/2+η)
    (fun x hx => by have ne := abs_lt.mp (close x ⟨hx.1,hx.2.trans D.finite.le⟩)
                    linarith only [D.cap x hx,ne.1]) (by linarith only [quarter,clock])
  exact ⟨z,hz,A,A.turning.trans hval,lower,upper,
    (A.potential_gap εp ((double_zero_iff _).mp dvd).1 (lp.trans hz.1).le hz.2.le D.separated lower).2⟩

end SparseLienard
