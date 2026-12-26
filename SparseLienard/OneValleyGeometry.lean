module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ValleyAction

@[expose] public section

/-! Geometry of one isolated valley. A cubic critical factor with its
linear term absent has an explicit positive cofactor at two positive
roots. This gives global sign control and simple critical points. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

def criticalCubic (a b c x : ℝ) := a-b*x^2+c*x^3

/-- Between three strict sign tests, the two positive critical roots
are simple and exhaust the positive roots. The last factor is positive
everywhere on the positive ray. -/
theorem criticalCubic_positive_pair {a b c u v w : ℝ} (cp : 0<c) (u0 : 0≤u)
    (uv : u<v) (vw : v<w) (gu : 0<criticalCubic a b c u)
    (gv : criticalCubic a b c v<0) (gw : 0<criticalCubic a b c w) :
    ∃ p ∈ Ioo u v, ∃ k ∈ Ioo v w, criticalCubic a b c p=0 ∧ criticalCubic a b c k=0 ∧
      (-2*b*p+3*c*p^2)<0 ∧ 0<(-2*b*k+3*c*k^2) ∧
      ∀ x, (p+k)*criticalCubic a b c x=(x-p)*(x-k)*c*((p+k)*x+p*k) := by
  have cc : Continuous (criticalCubic a b c) := by unfold criticalCubic; fun_prop
  obtain ⟨p,hp,ep⟩ := intermediate_value_Ioo' uv.le cc.continuousOn (show 0 ∈ Ioo _ _ from ⟨gv,gu⟩)
  obtain ⟨k,hk,ek⟩ := intermediate_value_Ioo vw.le cc.continuousOn (show 0 ∈ Ioo _ _ from ⟨gv,gw⟩)
  have pp := u0.trans_lt hp.1
  have pk := hp.2.trans hk.1
  have kp := pp.trans pk
  refine ⟨p,hp,k,hk,ep,ek,?_⟩
  dsimp only [criticalCubic] at ep ek ⊢
  have mulid : (k-p)*(b*(p+k)-c*(p^2+p*k+k^2))=0 := by linarith only [ep,ek]
  have sid := (mul_eq_zero.mp mulid).resolve_left (sub_ne_zero.mpr pk.ne')
  have val : (p+k)*a=c*p^2*k^2 := by linear_combination (p+k)*ep+p^2*sid
  have slope (x : ℝ) (e : x=p ∨ x=k) :
      (p+k)*(-2*b*x+3*c*x^2)=(2*x-p-k)*c*((p+k)*x+p*k) := by
    rcases e with rfl|rfl <;> linear_combination -2*x*sid
  have pos (x : ℝ) (xp : 0≤x) : 0<c*((p+k)*x+p*k) :=
    mul_pos cp (add_pos_of_nonneg_of_pos (mul_nonneg (add_pos pp kp).le xp) (mul_pos pp kp))
  have neg := mul_neg_of_neg_of_pos (sub_neg.mpr pk) (pos p pp.le)
  have plus := mul_pos (sub_pos.mpr pk) (pos k kp.le)
  refine ⟨?_,?_,fun x => ?_⟩
  · apply neg_of_mul_neg_right _ (add_pos pp kp).le
    linarith only [slope p (.inl rfl),neg]
  · apply pos_of_mul_pos_right _ (add_pos pp kp).le
    linarith only [slope k (.inr rfl),plus]
  · linear_combination val-x^2*sid

/-- The three actual monotonic pieces of a positive-radius profile. -/
structure OneValley (f : ℝ → ℝ) (p c : ℝ) : Prop where
  crest_pos : 0<p
  crest_lt_floor : p<c
  firstRise : StrictMonoOn f (Icc 0 p)
  descent : StrictAntiOn f (Icc p c)
  lastRise : StrictMonoOn f (Ici c)

/-- A radial derivative with two factored simple sign crossings gives
the two rising intervals and the intervening descent. -/
theorem oneValley_of_derivative_signs {f : ℝ → ℝ} {p c : ℝ} (pp : 0<p) (pc : p<c)
    (cont : Continuous f) (first : ∀ x ∈ Ioo 0 p, 0<deriv f x)
    (middle : ∀ x ∈ Ioo p c, deriv f x<0) (last : ∀ x>c, 0<deriv f x) : OneValley f p c := by
  refine ⟨pp,pc,?_,?_,?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cont.continuousOn
    rwa [interior_Icc]
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) cont.continuousOn
    rwa [interior_Icc]
  · apply strictMonoOn_of_deriv_pos (convex_Ici _) cont.continuousOn
    rwa [interior_Ici]

end SparseLienard
