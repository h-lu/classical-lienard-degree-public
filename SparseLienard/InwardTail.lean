module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.InwardRadius

@[expose] public section

/-! Uniform estimates for inward radial graphs under a real power lower
bound. The profile and the end of the interval may vary. -/
noncomputable section
namespace SparseLienard
open Set Filter
open scoped Topology

theorem InwardGraphOn.monotoneOn {q y : ℝ → ℝ} {ε a b : ℝ} (G : InwardGraphOn q ε (Icc a b) y)
    (he : 0 ≤ ε) (ha : 0 ≤ a) : MonotoneOn y (Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) G.continuous
    (f' := fun x => ε*x/(q x-y x))
  · exact fun x hx => (G.equation x hx).hasDerivWithinAt
  · exact fun x hx => div_nonneg (mul_nonneg he (ha.trans (interior_subset hx).1))
      (sub_nonneg.mpr (G.below x (interior_subset hx)).le)

/-- An explicit upper bound for the height lost beyond radius `r`. -/
def inwardTailBound (ε c d r : ℝ) : ℝ := 2*ε/(c*(d-2))*r^(2-d)

theorem inwardTailBound_tendsto {d : ℝ} (hd : 2<d) (ε c : ℝ) :
    Tendsto (inwardTailBound ε c d) atTop (𝓝 0) := by
  have l := (tendsto_const_nhds (x := 2*ε/(c*(d-2)))).mul (tendsto_rpow_neg_atTop (sub_pos.mpr hd))
  change Tendsto (fun r : ℝ => 2*ε/(c*(d-2))*r^(2-d)) atTop (𝓝 0)
  simpa only [neg_sub, mul_zero] using l

theorem inwardTailBound_nonneg {ε c d r : ℝ} (he : 0≤ε) (hc : 0<c) (hd : 2<d)
    (hr : 0≤r) : 0 ≤ inwardTailBound ε c d r :=
  mul_nonneg (div_nonneg (by positivity) (mul_nonneg hc.le (sub_nonneg.mpr hd.le))) (Real.rpow_nonneg hr _)

/-- Integrating the reciprocal-gap bound on a finite interval gives the
difference of the explicit tail majorants at its endpoints. -/
theorem InwardGraphOn.tail_loss_of_gap {q y : ℝ → ℝ} {ε c d a b : ℝ}
    (G : InwardGraphOn q ε (Icc a b) y) (he : 0 ≤ ε) (hc : 0<c) (hd : 2<d)
    (ha : 0<a) (ab : a≤b) (gap : ∀ x ∈ Icc a b, c*x^d ≤ 2*(q x-y x)) :
    0 ≤ y b-y a ∧ y b-y a ≤ inwardTailBound ε c d a - inwardTailBound ε c d b := by
  have left := left_mem_Icc.mpr ab
  have right := right_mem_Icc.mpr ab
  have inc := G.monotoneOn he ha.le
  refine ⟨sub_nonneg.mpr (inc left right ab),?_⟩
  let A := 2*ε/(c*(d-2))
  let f := fun x : ℝ => -(A*x^(2-d))-y x
  have nz (x : ℝ) (hx : x ∈ Icc a b) := (ha.trans_le hx.1).ne'
  have deriv (x : ℝ) (hx : x ∈ Icc a b) := Real.hasDerivAt_rpow_const (p := 2-d) (Or.inl (nz x hx))
  have fc : ContinuousOn f (Icc a b) := ((continuousOn_const.mul
    (fun x hx => (deriv x hx).continuousAt.continuousWithinAt)).neg).sub G.continuous
  have grow : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) fc
      (f' := fun x => -(A*((2-d)*x^(2-d-1)))-ε*x/(q x-y x))
    · exact fun x hx => (((deriv x (interior_subset hx)).const_mul A).neg.sub
        (G.equation x hx)).hasDerivWithinAt
    · intro x hx
      have xm := interior_subset hx
      have xpos := ha.trans_le xm.1
      have ppos := Real.rpow_pos_of_pos xpos d
      have den := gap x xm
      have dp := sub_pos.mpr (G.below x xm)
      have poweq : x^(2-d-1) = x/x^d := by
        rw [show 2-d-1=1-d by ring, Real.rpow_sub xpos, Real.rpow_one]
      rw [poweq, sub_nonneg]
      calc
        ε*x/(q x-y x) ≤ 2*(ε*x)/(c*x^d) := by
          apply (div_le_div_iff₀ dp (mul_pos hc ppos)).mpr
          nlinarith only [mul_le_mul_of_nonneg_left den (mul_nonneg he xpos.le)]
        _ = -(A*((2-d)*(x/x^d))) := by
          dsimp only [A]; field_simp [hc.ne',ppos.ne',(sub_pos.mpr hd).ne']; ring
  have le := grow left right ab
  dsimp only [f, A, inwardTailBound] at le ⊢
  linarith

/-- Uniform finite-cut estimate. Only the lower bound on `[a,b]` and an
upper bound for the terminal ordinate enter. The same estimate applies
as the profile or the terminal cut varies. -/
theorem InwardGraphOn.tail_loss {q y : ℝ → ℝ} {ε c d a b h : ℝ}
    (G : InwardGraphOn q ε (Icc a b) y) (he : 0 ≤ ε) (hc : 0<c) (hd : 2<d)
    (ha : 0<a) (ab : a≤b) (tall : 2*h ≤ c*a^d)
    (profile : ∀ x ∈ Icc a b, c*x^d ≤ q x) (end_le : y b≤h) :
    0 ≤ y b-y a ∧ y b-y a ≤ inwardTailBound ε c d a - inwardTailBound ε c d b := by
  apply G.tail_loss_of_gap he hc hd ha ab
  intro x hx
  have ysmall := ((G.monotoneOn he ha.le) hx (right_mem_Icc.mpr ab) hx.2).trans end_le
  have mon := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hx.1 (by linarith : 0≤d)) hc.le
  linarith [profile x hx]

/-- A common radius suffices for every terminal height in a bounded-above
family. The cut may be placed anywhere further out. -/
theorem eventually_tail_dominates_height {c d : ℝ} (hc : 0<c) (hd : 0<d) (h : ℝ) :
    ∀ᶠ r : ℝ in atTop, 2*h ≤ c*r^d := by
  filter_upwards [(tendsto_rpow_atTop hd).eventually_ge_atTop (2*h/c)] with r hr
  linarith [(div_le_iff₀ hc).mp hr]

end SparseLienard
