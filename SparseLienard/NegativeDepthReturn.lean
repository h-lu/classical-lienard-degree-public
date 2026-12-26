module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingEstimates
public import SparseLienard.ValleyPrefix

public section

/-! At negative terminal heights the global physical inward equation
can be integrated against the constant terminal ordinate. -/
noncomputable section
namespace SparseLienard
open MeasureTheory Filter Set
open scoped Topology

/-- Integrate the actual graph all the way from the axis to infinity.
Its nonnegative derivative is automatically integrable. -/
theorem IncomingGraph.intercept_drop {p y : ℝ → ℝ} {ε h : ℝ} (Y : IncomingGraph p ε h y) (ep : 0≤ε) :
    IntegrableOn (fun x => ε*x/(p x-y x)) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), ε*x/(p x-y x))=h-y 0 := by
  have eq (x : ℝ) (hx : x∈Ioi (0:ℝ)) := Y.graph.equation x (by simpa only [interior_Ici] using hx)
  have nn (x : ℝ) (hx : x∈Ioi (0:ℝ)) : 0≤ε*x/(p x-y x) :=
    div_nonneg (mul_nonneg ep (show 0<x from hx).le) (sub_pos.mpr (Y.graph.below x (show 0<x from hx).le)).le
  exact ⟨integrableOn_Ioi_deriv_of_nonneg (Y.graph.continuous 0 self_mem_Ici) eq nn Y.atInfinity,
    integral_Ioi_of_hasDerivAt_of_nonneg (Y.graph.continuous 0 self_mem_Ici) eq nn Y.atInfinity⟩

/-- The intercept computed with the fixed terminal ordinate differs from
the physical one by an explicit quadratic error. Both bounds are uniform
when the positive denominator floor and the integral majorant are shared. -/
theorem IncomingGraph.negative_depth_error {p y : ℝ → ℝ} {ε H m : ℝ}
    (Y : IncomingGraph p ε (-H) y) (ep : 0≤ε) (mp : 0 < m)
    (floor : ∀ r≥0, m≤H+p r) (int : IntegrableOn (fun r => r/(H+p r)) (Ioi 0)) :
    let M := ∫ r in Ioi (0:ℝ), r/(H+p r)
    0≤y 0+H+ε*M ∧ y 0+H+ε*M≤ε^2*M^2/m := by
  let f := fun r : ℝ => r/(H+p r)
  let g := fun r : ℝ => ε*r/(p r-y r)
  let M := ∫ r in Ioi (0:ℝ), f r
  have fInt : IntegrableOn f (Ioi 0) := int
  have fpos r (hr : 0≤r) : 0≤f r := div_nonneg hr (mp.trans_le (floor r hr)).le
  have mn : 0≤M := setIntegral_nonneg measurableSet_Ioi fun r hr => fpos _ (show 0<r from hr).le
  obtain ⟨gInt,idDrop⟩ := Y.intercept_drop ep
  change (∫ r in Ioi (0:ℝ), g r)= -H-y 0 at idDrop
  have drop : -H-y 0≤ε*M := by
    rw [← idDrop,show ε*M=∫ r in Ioi (0:ℝ), ε*f r from (integral_const_mul ..).symm]
    apply setIntegral_mono_on gInt (fInt.const_mul ε) measurableSet_Ioi
    intro r hr
    have rp : 0≤r := (show 0<r from hr).le
    have lo := Y.le_height ep rp
    change ε*r/(p r-y r)≤ε*(r/(H+p r))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg ep rp) (mp.trans_le (floor r rp)) (by linarith)
  let C := ε^2*M/m
  have cp : 0≤C := by dsimp only [C]; positivity
  have mon : ∀ r≥0, y 0≤y r := by
    intro r hr
    have cut := Y.graph.mono (show Icc 0 r ⊆ Ici 0 from fun _ h => h.1)
    exact cut.monotoneOn ep (by rfl) (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr
  have point (r : ℝ) (hr : r∈Ioi 0) : ε*f r-g r≤C*f r := by
    have rp : 0≤r := (show 0<r from hr).le
    have D := mp.trans_le (floor r rp)
    have G : m≤p r-y r := by linarith only [floor r rp,Y.le_height ep rp]
    have gp := mp.trans_le G
    have lo : -H-y r≤ε*M := by linarith only [drop,mon r rp]
    have rat := (div_le_div₀ (mul_nonneg ep mn) lo gp (le_refl (p r-y r))).trans
      (div_le_div_of_nonneg_left (mul_nonneg ep mn) mp G)
    have dif : ε*f r-g r=ε*f r*((-H-y r)/(p r-y r)) := by
      dsimp only [f,g]; field_simp; ring
    rw [dif]
    apply (mul_le_mul_of_nonneg_left rat (mul_nonneg ep (fpos r rp))).trans_eq
    dsimp only [C]; ring
  have estimate := setIntegral_mono_on ((fInt.const_mul ε).sub gInt) (fInt.const_mul C) measurableSet_Ioi point
  change (∫ r in Ioi (0:ℝ), ε*f r-g r)≤∫ r in Ioi (0:ℝ), C*f r at estimate
  rw [integral_sub (fInt.const_mul ε) gInt,integral_const_mul,integral_const_mul,idDrop] at estimate
  change ε*M-(-H-y 0)≤C*M at estimate
  change 0≤y 0+H+ε*M ∧ y 0+H+ε*M≤ε^2*M^2/m
  dsimp only [C] at estimate
  rw [show ε^2*M/m*M=ε^2*M^2/m by ring] at estimate
  exact ⟨by linarith only [drop],by linarith only [estimate]⟩

end SparseLienard
