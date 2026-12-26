module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldProfile

public section

/-! For the three frozen terminal powers, every coefficient pair in a bounded
rectangle produces the prescribed physical ascending turn at the same large
radial scale. Its launch ordinate has the specified scaled limit. -/
noncomputable section
namespace SparseLienard.R48Fold
open Filter Set Polynomial
open scoped Topology

theorem extension_ascending_mark {P : ℝ[X]} {d : ℕ} (hd : 2≤d) (ed : Even d) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (dvd : X^2∣P) {l a r : ℝ} (lp : 0<l) (la : l<a) (ar : a<r) (rr : r≤1)
    (M : ℝ) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ u∈Icc (-M) M, ∀ v∈Icc (-M) M,
      ∃ A : AscendingMark (extension P d P.leadingCoeff R u v) 1 (R*a) (R*l) (R*r),
        |A.height/R^d-crest d P.leadingCoeff a|<η := by
  let E := crest d P.leadingCoeff
  have rise := crest_rises (by omega : 1≤d) cp
  have ap := lp.trans la
  have rp := ap.trans ar
  have at_l : l∈Icc 0 1 := ⟨lp.le,(la.trans ar).le.trans rr⟩
  have at_a : a∈Icc 0 1 := ⟨ap.le,ar.le.trans rr⟩
  have zero : E 0=0 := by simp [E,crest,show d≠0 by omega]
  have pos : 0<E a := zero ▸ rise (left_mem_Icc.mpr zero_le_one) at_a ap
  have left : 0<E a-E l := sub_pos.mpr (rise at_l at_a la)
  have right : 0<E r-E a := sub_pos.mpr (rise at_a ⟨rp.le,rr⟩ ar)
  obtain ⟨δ,dp,small⟩ := exists_between (lt_min (lt_min pos (show 0<(E a-E l)/3 by positivity))
    (lt_min (show 0<(E r-E a)/3 by positivity) (half_pos ep)))
  obtain ⟨⟨base,first⟩,second,precise⟩ := lt_min_iff.mp small |>.imp_left lt_min_iff.mp |>.imp_right lt_min_iff.mp
  have slow : Tendsto (fun R : ℝ => r/R^(d-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  filter_upwards [scaled_profile (by omega : 0<d) ed degree M dp,slow.eventually_lt_const dp,
    eventually_gt_atTop (0:ℝ)] with R uniform time radial
  intro u hu v hv
  have time' := (div_lt_iff₀ (pow_pos radial (d-1))).mp time
  have eq : R^d=R^(d-1)*R := by rw [← pow_succ]; congr 1; omega
  have clock : R*r<R^d*δ := by rw [eq]; nlinarith only [mul_lt_mul_of_pos_left time' radial]
  obtain ⟨A,low,high⟩ := ascending_mark_of_scaled_error (extension_double_zero dvd hd ..) radial (pow_pos radial d)
    lp la ar (rise.monotoneOn.mono (Icc_subset_Icc_right rr)) base (by linarith) (by linarith) clock
    (fun σ side t loc => uniform u hu v hv σ side t ⟨loc.1,loc.2.trans rr⟩)
  refine ⟨A,abs_lt.mpr ⟨?_,?_⟩⟩
  · have bound := (lt_div_iff₀ (pow_pos radial d)).mpr (by simpa only [mul_comm (R^d)] using low)
    change E a-δ<A.height/R^d at bound
    change -η<A.height/R^d-E a
    linarith
  · have bound := (div_lt_iff₀ (pow_pos radial d)).mpr (by simpa only [mul_comm (R^d)] using high)
    change A.height/R^d<E a+2*δ at bound
    change A.height/R^d-E a<η
    linarith

end SparseLienard.R48Fold

