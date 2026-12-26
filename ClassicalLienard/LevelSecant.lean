module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.AnnularSlope
public import SparseLienard.LevelActionSecant

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Polynomial MeasureTheory SparseLienard

/-- On a regular descending arc the rate between two turns is the actual
difference of their ordinates times a divided slope at an intermediate radius. -/
theorem radial_level_secant {Q : ℝ[X]} {l r C x y : ℝ} (G : RegularCrest Q l C)
    (lp : 0<l) (rC : r≤C) (hx : x∈Icc l r) (hy : y∈Icc l r) :
    ∃ v∈uIcc x y, Q.eval v∈uIcc (Q.eval x) (Q.eval y) ∧
      (∫ u in x^2/2..y^2/2, potentialFall Q u^2)= -(Q.eval y-Q.eval x)*(-Q.derivative.eval v/v) := by
  let φ := fun u => Q.eval (potentialRadius u)
  let ν := potentialFall Q
  let L := l^2/2
  let U := r^2/2
  have Lp : 0<L := div_pos (sq_pos_of_pos lp) (by norm_num)
  have lift {z : ℝ} (hz : z∈Icc l r) : z^2/2∈Icc L U :=
    ⟨by dsimp only [L]; linarith only [pow_le_pow_left₀ lp.le hz.1 2],
     by dsimp only [U]; linarith only [pow_le_pow_left₀ (lp.le.trans hz.1) hz.2 2]⟩
  have rr := lp.le.trans (hx.1.trans hx.2)
  have project {u : ℝ} (hu : u∈Icc L U) : potentialRadius u∈Icc l r :=
    ⟨(potentialRadius_sq_div_two lp.le).symm.trans_le (potentialRadius_mono hu.1),
     (potentialRadius_mono hu.2).trans_eq (potentialRadius_sq_div_two rr)⟩
  have interval := uIcc_subset_Icc hx hy
  have monot := G.strictAntiOn.antitoneOn.mono (interval.trans (Icc_subset_Icc G.before.le rC))
  have fc := (Q.continuous.comp potentialRadius_continuous).continuousOn (s:=Icc L U)
  have vc : ContinuousOn ν (Icc L U) := (Q.derivative.continuous.comp potentialRadius_continuous).neg.continuousOn.div
    potentialRadius_continuous.continuousOn (fun u hu => (lp.trans_le (project hu).1).ne')
  have reg (u : ℝ) (hu : u∈Ioo L U) : ν u≠0 := by
    have rad := project (Ioo_subset_Icc_self hu)
    exact (div_pos (neg_pos.mpr (G.descent _ ⟨G.before.trans_le rad.1,rad.2.trans rC⟩)) (lp.trans_le rad.1)).ne'
  obtain ⟨s,between,eq⟩ := level_action_secant (φ:=φ) (ν:=ν) (lift hx) (lift hy) fc vc
    (fun u hu => potentialProfile_deriv Q (Lp.trans hu.1)) reg
  have hs := potentialRadius_mono.mapsTo_uIcc between
  rw [potentialRadius_sq_div_two (lp.le.trans hx.1),potentialRadius_sq_div_two (lp.le.trans hy.1)] at hs
  refine ⟨_,hs,monot.mapsTo_uIcc hs,?_⟩
  simpa only [φ,ν,potentialFall,potentialRadius_sq_div_two (lp.le.trans hx.1),potentialRadius_sq_div_two (lp.le.trans hy.1)] using eq

end ClassicalLienard.Cap

