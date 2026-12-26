module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CompletedValleys

public section

/-! Terminal pieces of the capped physical action after any number of
completed valleys. A regular rising inverse finishes the full incoming
cap. An ordinary first-crossing window can end inside a skipped valley. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem AboveHeightCut.right_of_le {E Q R : ℝ[X]} {h A v : ℝ} (cut : AboveHeightCut E Q R h A)
    (low : E.eval v≤h) : v<A := by
  by_contra! past
  have high := cut.2 0 (by norm_num) (by norm_num) v past
  exact low.not_gt (by simpa [perturbedProfile] using high)

namespace ValleyHistory
variable {E Q R g k w : ℝ[X]} {u a c d v A h : ℝ}

/-- Beyond the last active rising inverse the cap is constant. The
prefix action at every later radial cut has the same variation. -/
theorem rising_variation (H : ValleyHistory E u) (uv : u<v) (vd : v<d) (dA : d≤A)
    (rise : StrictMonoOn E.eval (Icc u v)) (hit : E.eval v=h) (after : ∀ y>v, h<E.eval y)
    (qz : Q.eval 0=0) (gd : ∀ x, E.derivative.eval x=x*g.eval x) (kd : ∀ x, Q.derivative.eval x=x*k.eval x)
    {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) :
    HasDerivAt (fun t => inwardWeightedAction (profileCap E Q R (t,s t) h A)
      (perturbedPolynomial g k w (t,s t)) d) (H.offset g Q+radialVariation g Q v) 0 := by
  let F := fun t => profileCap E Q R (t,s t) h A
  have higher (y : ℝ) (hy : y∈Ioc v A) : E.eval v≤E.eval y := hit ▸ (after y hy.1).le
  have low := (rise (left_mem_Icc.mpr uv.le) (right_mem_Icc.mpr uv.le) uv).trans_eq hit
  have oldHigh := rise_above_start uv rise higher
  have bounds := (uv.trans vd).le.trans dA
  have old := H.capArc (R := R) bounds low oldHigh gd kd sd sz
  have up := CapArc.rise (F := F) uv.le gd kd
    (fun x hx => capGerm_on_rise sd sz rise (vd.le.trans dA) hit.le higher hx.1.le hx.2)
  have capped (x : ℝ) (vx : v<x) (xA : x≤A) : CapGerm F x h 0 :=
    capGerm_of_above sd sz xA (fun y hy => after y (vx.trans_le hy.1))
  have flat := CapArc.flat g k vd.le (fun x hx => capped x hx.1 (hx.2.le.trans dA))
  have act := ((old.join up).join flat).prefix_derivative (w := w) (H.nonneg.trans (uv.trans vd).le)
    dA sd sz (H.axis_germ bounds low oldHigh sd sz) (capped d vd dA)
  apply act.congr_deriv
  rw [qz,hit]; ring

/-- When the first regular crossing lies in the new skip, the ordinary
action ends at its floor level. Its moving-level term uses the odd
perturbation at the floor and the radial slope at the landing. -/
theorem skipped_variation (H : ValleyHistory E u) (ua : u<a) (ad : a<d) (dc : d≤c) (cA : c≤A)
    (rise : StrictMonoOn E.eval (Icc u a)) (level : E.eval a=E.eval c)
    (interiorHigh : ∀ y∈Ioo a c, E.eval c<E.eval y) (after : ∀ y>c, E.eval c<E.eval y)
    (low : E.eval c<h) (qz : Q.eval 0=0) (gd : ∀ x, E.derivative.eval x=x*g.eval x)
    (kd : ∀ x, Q.derivative.eval x=x*k.eval x) {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) :
    HasDerivAt (fun t => inwardWeightedAction (profileCap E Q R (t,s t) h A)
      (perturbedPolynomial g k w (t,s t)) d) (H.offset g Q+(radialVariation g Q a+g.eval a*Q.eval c)) 0 := by
  let F := fun t => profileCap E Q R (t,s t) h A
  have later := above_landing (A := A) level interiorHigh (fun y hy => after y hy.1)
  have oldHigh := rise_above_start ua rise later
  have below := (rise (left_mem_Icc.mpr ua.le) (right_mem_Icc.mpr ua.le) ua).trans (level.trans_lt low)
  have bounds := ((ua.trans ad).le.trans dc).trans cA
  have old := H.capArc (R := R) bounds below oldHigh gd kd sd sz
  have up := CapArc.rise (F := F) ua.le gd kd
    (fun x hx => capGerm_on_rise sd sz rise ((ad.le.trans dc).trans cA) (level.le.trans low.le) later hx.1.le hx.2)
  have skip (x : ℝ) (ax : a<x) (xc : x≤c) : CapGerm F x (E.eval c) (Q.eval c) :=
    capGerm_on_skipped sd sz cA low interiorHigh (fun y hy => after y hy.1) ax xc
  have flat := CapArc.flat g k ad.le (fun x hx => skip x hx.1 (hx.2.le.trans dc))
  have act := ((old.join up).join flat).prefix_derivative (w := w) (H.nonneg.trans (ua.trans ad).le)
    (dc.trans cA) sd sz (H.axis_germ bounds below oldHigh sd sz) (skip d ad dc)
  apply act.congr_deriv
  rw [qz,level]; ring

end ValleyHistory
end SparseLienard
