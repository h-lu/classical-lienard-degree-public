module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.UniformDescentAction

public section

/-! An inexact landing at any regular level in the moving action theorem.
The ordinate error is uniform and little-o of the first variation scale. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology
set_option maxHeartbeats 650000

theorem uniform_fixed_level_action {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {K : Set A} (compact : IsCompact K) {J : ℝ × A → ℝ[X]} (js : SmoothPoly J) {E g : ℝ[X]}
    (baseSlope : ∀ x, E.derivative.eval x=x*g.eval x) {c z₀ l r cut v : ℝ}
    (peak : ∀ x∈Icc 0 cut, x≠c → E.eval x<E.eval c) (crest : g.eval c=0)
    (simple : E.derivative.derivative.eval c≠0) (level : E.eval z₀=v) (regular : E.derivative.eval z₀≠0)
    (unique : ∀ x∈Icc l r, E.eval x=v → x=z₀)
    (slope : ∀ w∈K, ∀ x, (J (0,w)).derivative.eval x=x*(J (0,w)).derivative.divX.eval x)
    {t err : ℝ → ℝ} (tl : Tendsto t atTop (𝓝 0)) (tn : ∀ᶠ R in atTop, t R≠0)
    (flat : Tendsto err atTop (𝓝 0)) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈K, ∀ p∈Icc 0 cut, ∀ z∈Icc l r,
      let Q := E+C (t R)*J (t R,w)
      Q.eval c≤Q.eval p → Q.derivative.eval p=0 → |(Q.eval z-v)/t R|≤err R →
      |(slopeIntegral Q.derivative.divX Q.derivative.divX p z-slopeIntegral g g c z₀)/t R-
        (radialVariation g (J (0,w)) z₀-radialVariation g (J (0,w)) c)|<η := by
  let E' := E-C v
  have diff : E'.derivative=E.derivative := by simp [E']
  have ev (x : ℝ) : E'.eval x=E.eval x-v := by simp [E']
  have all := uniform_moving_descent_action_band (E := E') (c := c) (z₀ := z₀) compact js
    (fun x => diff ▸ baseSlope x)
    (fun x (hx : x∈Icc 0 cut) ne => by simpa only [ev,sub_lt_sub_iff_right] using peak x hx ne)
    crest (diff ▸ simple) (by rw [ev,level,sub_self]) (diff ▸ regular)
    (fun x (hx : x∈Icc l r) eq => unique x hx (sub_eq_zero.mp ((ev x).symm.trans eq)))
    slope tl tn flat ep
  filter_upwards [all,tn] with R each nz
  intro w hw p hp z hz
  dsimp only
  let Q := E+C (t R)*J (t R,w)
  let Q' := E'+C (t R)*J (t R,w)
  have changeQ : Q'=Q-C v := by dsimp only [Q,Q',E']; ring
  have dQ : Q'.derivative=Q.derivative := by simp [changeQ]
  have value (x : ℝ) : Q'.eval x=Q.eval x-v := by simp [changeQ]
  intro great crit small
  exact dQ ▸ each w hw p hp z hz ((Q.eval z-v)/t R) small
    (by change Q'.eval c≤Q'.eval p; rw [value,value]; exact sub_le_sub_right great v)
    (by change Q'.derivative.eval p=0; rw [dQ]; exact crit)
    (by change Q'.eval z=_; rw [value]; field_simp)

end SparseLienard
