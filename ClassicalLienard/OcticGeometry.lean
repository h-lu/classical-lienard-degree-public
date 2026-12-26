module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.OcticSeed
public import SparseLienard.OneValleyGeometry
import all ClassicalLienard.OcticSeed

@[expose] public section

noncomputable section
namespace ClassicalLienard.Octic
open Polynomial Set Filter
open scoped Topology
open private growing from ClassicalLienard.OcticSeed

/-- The two ordered, nondegenerate folds and the unique transverse
landing in hypotheses (H1) and (H2), for a profile with one well. -/
structure SingleWell (P : ℝ[X]) (r p q : ℝ) : Prop where
  radii : 0<r ∧ r<p ∧ p<q
  curvature : P.derivative.derivative.eval p<0 ∧ 0<P.derivative.derivative.eval q
  critical : ∀ z>0, P.derivative.eval z=0 ↔ z=p ∨ z=q
  heights : 0<P.eval q ∧ P.eval q<P.eval p
  rising : ∀ z>0, z<p ∨ q<z → 0<P.derivative.eval z
  pieces : SparseLienard.OneValley P.eval p q
  landing : P.eval r=P.eval q ∧ 0<P.derivative.eval r
  uniqueLanding : ∀ z∈Ioo 0 p, P.eval z=P.eval q → z=r
  above : ∀ z, z∈Ioo r q ∨ q<z → P.eval q<P.eval z

private theorem same_sign {f : ℝ → ℝ} {D : Set ℝ} (connected : IsPreconnected D)
    (fc : Continuous f) (nz : ∀ x∈D, f x≠0) {r : ℝ} (rp : r∈D) (test : 0<f r) :
    ∀ x∈D, 0<f x := by
  intro x hx
  by_contra! nonpos
  obtain ⟨z,hz,e⟩ := connected.intermediate_value hx rp fc.continuousOn ⟨nonpos,test.le⟩
  exact nz z hz e

private theorem one_well {P : ℝ[X]} {r p q : ℝ}
    (order : 0<r ∧ r<p ∧ p<q) (height : 0<P.eval q ∧ P.eval q<P.eval p)
    (curv : P.derivative.derivative.eval p<0 ∧ 0<P.derivative.derivative.eval q)
    (crit : ∀ z>0, P.derivative.eval z=0 ↔ z=p ∨ z=q)
    (land : P.eval r=P.eval q) (reg : 0<P.derivative.eval r)
    (uniq : ∀ z∈Ioo 0 p, P.eval z=P.eval q → z=r)
    (far : Tendsto P.eval atTop atTop) : SingleWell P r p q := by
  obtain ⟨rp,pr,pq⟩ := order
  have pp := rp.trans pr
  have qp := pp.trans pq
  have first : ∀ x ∈ Ioo 0 p, 0<P.derivative.eval x := by
    apply same_sign isPreconnected_Ioo P.derivative.continuous _ (show r∈Ioo 0 p from ⟨rp,pr⟩) reg
    intro x hx eq
    rcases (crit x hx.1).mp eq with e|e <;> linarith only [e,hx.2,pq]
  obtain ⟨a,ha,slope⟩ := exists_deriv_eq_slope P.eval pq P.continuous.continuousOn P.differentiable.differentiableOn
  have neg : P.derivative.eval a<0 := by
    rw [← (P.hasDerivAt a).deriv,slope]
    exact div_neg_of_neg_of_pos (sub_neg.mpr height.2) (sub_pos.mpr pq)
  have middle : ∀ x∈Ioo p q, P.derivative.eval x<0 := by
    have bound := same_sign (f:=fun x => -P.derivative.eval x) isPreconnected_Ioo P.derivative.continuous.neg ?_ ha (neg_pos.mpr neg)
    · exact fun x hx => neg_pos.mp (bound x hx)
    · intro x hx eq
      rcases (crit x (pp.trans hx.1)).mp (neg_eq_zero.mp eq) with e|e <;> linarith only [e,hx.1,hx.2]
  obtain ⟨R,qR,big⟩ := ((eventually_gt_atTop q).and (far.eventually_gt_atTop (P.eval q))).exists
  obtain ⟨b,hb,slope⟩ := exists_deriv_eq_slope P.eval qR P.continuous.continuousOn P.differentiable.differentiableOn
  have pos : 0<P.derivative.eval b := by
    rw [← (P.hasDerivAt b).deriv,slope]
    exact div_pos (sub_pos.mpr big) (sub_pos.mpr qR)
  have last : ∀ x>q, 0<P.derivative.eval x := by
    apply same_sign isPreconnected_Ioi P.derivative.continuous _ (show b∈Ioi q from hb.1) pos
    intro x hx eq
    rcases (crit x (qp.trans hx)).mp eq with e|e <;> linarith only [e,show q<x from hx,pq]
  have pieces := SparseLienard.oneValley_of_derivative_signs (f:=P.eval) pp pq P.continuous
    (fun x hx => (P.hasDerivAt x).deriv ▸ first x hx)
    (fun x hx => (P.hasDerivAt x).deriv ▸ middle x hx)
    (fun x hx => (P.hasDerivAt x).deriv ▸ last x hx)
  refine ⟨⟨rp,pr,pq⟩,curv,crit,height,?_,pieces,⟨land,reg⟩,uniq,?_⟩
  · rintro z zp (lt|gt)
    · exact first z ⟨zp,lt⟩
    · exact last z gt
  · rintro z (between|outer)
    · rcases le_total z p with left|right
      · exact land ▸ pieces.firstRise ⟨rp.le,pr.le⟩ ⟨(rp.trans between.1).le,left⟩ between.1
      · exact pieces.descent ⟨right,between.2.le⟩ ⟨pq.le,le_rfl⟩ between.2
    · exact pieces.lastRise (Set.mem_Ici.mpr (le_refl q)) outer.le outer

theorem SeedShoulder.geometry {s : ℝ} (S : SeedShoulder s) (side : s=1 ∨ s= -1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), SingleWell (sideProfile s t) (S.landing t) (S.peak t) (S.minimum t) := by
  have ds : 0<(2-s)/3 := by rcases side with rfl|rfl <;> norm_num
  have kp : 0<foldScale s := Real.sqrt_pos.mpr ds
  have window : SplitCubic.lowerFold (-8*s) (foldScale s)<SplitCubic.upperFold (-8*s) (foldScale s) := by
    unfold SplitCubic.lowerFold SplitCubic.upperFold; linarith [pow_pos kp 3]
  filter_upwards [S.valid,S.curvature,S.minimumRate.eventually_lt S.peakRate window,
    S.rawMinimum.eventually_const_lt (by norm_num : (0:ℝ)<3/32),
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/15)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with t v curv cmp floorPos small ht
  have tp : 0<t := ht
  have heights := (div_lt_div_iff_of_pos_right (by positivity : 0<3*t^3)).mp cmp
  exact one_well ⟨v.1,v.2.1,v.2.2.1⟩ ⟨floorPos,by linarith only [heights]⟩ curv v.2.2.2.2.2.1
    v.2.2.2.2.1 v.2.2.2.1 v.2.2.2.2.2.2 (growing tp small)

end ClassicalLienard.Octic

