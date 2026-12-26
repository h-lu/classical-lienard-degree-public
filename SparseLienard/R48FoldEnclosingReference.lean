module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldExteriorShape
public import SparseLienard.R48FoldReferenceAction
public import SparseLienard.ReferenceSignSplit

public section

/-! Selection of a fixed scaled lower axis depth for which the two actual
reference actions are strictly ordered throughout the calibration box. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial
open scoped Topology
attribute [local irreducible] field lowerHit normalized foldEpsilon actionCoefficient sideAction
set_option maxHeartbeats 850000

private theorem reference_order_unscale {P : ℝ[X]} {d m : ℕ} {R H ω : ℝ} {w : Controls}
    (rp : 0<R) (order : ReferenceActionOrder (normalized P d m R w) (foldEpsilon d R) H ω) :
    ReferenceActionOrder (literal P d m R w) 1 (R^d*H) ω := by
  intro h F G
  have vp := pow_pos rp d
  have eps : (1:ℝ)*((R^d)⁻¹/R⁻¹)^2=foldEpsilon d R := by
    rw [one_mul,foldEpsilon,div_eq_mul_inv,inv_inv,div_eq_mul_inv,mul_comm R]
  have low : (R^d)⁻¹* -(R^d*H)= -H := by rw [mul_neg,inv_mul_cancel_left₀ vp.ne']
  unfold ReferenceActionOrder at order
  rw [normalized,← eps,← low] at order
  have cmp := order (F.rescale (inv_pos.mpr rp) (inv_pos.mpr vp)) (G.rescale (inv_pos.mpr rp) (inv_pos.mpr vp))
  rwa [F.sideAction_rescale,G.sideAction_rescale] at cmp

theorem enclosing_reference_box {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (deg : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1)
    {ω : ℝ} (side : ω=1 ∨ ω= -1) (orient : 0<ω*P.coeff (d-1)) :
    ∃ z>1, crest d P.leadingCoeff z=0 ∧ ∃ H>0, ∃ r>0, ∀ lo hi : ℝ, ∀ᶠ R : ℝ in atTop,
      ∀ q∈Icc lo hi, ∀ u∈Ioo (-r) r, ∀ v∈Ioo (-r) r,
        ReferenceActionOrder (literal P d m R (calibratedControls P d z q u v)) 1 (R^d*H) ω := by
  let D := (crest_descending_cuts (by omega : 1≤d) cp (H := 1) zero_lt_one).some
  obtain ⟨z,loc,eq,_⟩ := crest_zero_in_cuts (by omega : 1≤d) cp D
  have zp := D.beyond.trans loc.1
  obtain ⟨x,zx,δ,dp,r,rp,margin⟩ := calibrated_exterior_action (by omega : 2≤d) cp zp orient z
  let H := -crest d P.leadingCoeff x
  have hp : 0<H := by
    have lt := crest_falls (by omega : 1≤d) cp (show z∈Ici 1 from zp.le)
      (show x∈Ici 1 from (zp.trans zx).le) zx
    dsimp [H]; rw [eq] at lt; exact neg_pos.mpr lt
  have lev : crest d P.leadingCoeff x= -H := (neg_neg _).symm
  refine ⟨z,zp,eq,H,hp,r,rp,?_⟩
  intro lo hi
  obtain ⟨M,bounded⟩ := calibrated_bounded P d z lo hi r
  filter_upwards [reference_action_rate dvd deg cp ed mm md lo hi M 1 (.inl rfl) hp (zp.trans zx) lev dp,
    reference_action_rate dvd deg cp ed mm md lo hi M (-1) (.inr rfl) hp (zp.trans zx) lev dp,
    eventually_gt_atTop (0:ℝ)] with R right left positive
  intro q hq u hu v hv
  let w := calibratedControls P d z q u v
  have bound := bounded q hq u ⟨hu.1.le,hu.2.le⟩ v ⟨hv.1.le,hv.2.le⟩
  apply reference_order_unscale positive
  intro h F G
  have a := abs_lt.mp (right w bound F)
  have b := abs_lt.mp (left w bound G)
  have sign := margin q u v hu hv
  let I := slopeIntegral (crestPoly d P.leadingCoeff).derivative.divX (crestPoly d P.leadingCoeff).derivative.divX 1 x
  let ε := foldEpsilon d R
  have eps : 0<ε := by unfold ε foldEpsilon; exact sq_pos_of_pos (div_pos positive (pow_pos positive _))
  change δ<ω*actionCoefficient P d w x at sign
  have gap : 0<ω*((-ε*sideAction F-I)*R-(-ε*sideAction G-I)*R) := by
    rcases side with rfl|rfl
    · linarith only [sign,a.1,b.2]
    · linarith only [sign,a.2,b.1]
  have factor : ω*((-ε*sideAction F-I)*R-(-ε*sideAction G-I)*R)=(ω*(sideAction G-sideAction F))*(ε*R) := by ring
  rw [factor] at gap
  exact pos_of_mul_pos_left gap (mul_pos eps positive).le

end SparseLienard.R48Fold
