module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.FiniteOrdinaryRate
public import SparseLienard.ExteriorLogGap

public section

/-! Passing from squared finite-hit differences to the genuine
ordinary gap above the infinite-launch limit. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

theorem HalfFlight.turn_radius_le_of_power_tail {P : ℝ[X]} {ε σ h b t c d A : ℝ}
    (H : HalfFlight (field P ε) σ h b) (he : 0<ε) (unit : σ*σ=1)
    (tm : t∈Ioo 0 H.time) (turn : H.path t 1=P.eval (H.path t 0))
    (cp : 0<c) (dn : 0≤d) (ap : 0≤A) (tail : ∀ x≥A, c*x^d ≤ P.eval (σ*x)) (high : h<c*A^d) :
    σ*H.path t 0 ≤ A := by
  by_contra! above
  have cmp := H.ordinate_strictAnti he (left_mem_Icc.mpr H.time_pos.le) ⟨tm.1.le,tm.2.le⟩ tm.1
  have upper : P.eval (σ*(σ*H.path t 0))≤h := by simpa [← mul_assoc,unit,← turn,H.start] using cmp.le
  have grow := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ap above.le dn) cp.le
  exact high.not_ge (grow.trans ((tail _ above.le).trans upper))

theorem HalfFlight.lower_abs_on_cut {P : ℝ[X]} {ε σ h b t R B : ℝ} (H : HalfFlight (field P ε) σ h b)
    (he : 0<ε) (es : ε≤1) (unit : σ*σ=1) (zero : P.eval 0=0) (tm : t∈Ioo 0 H.time)
    (turn : H.path t 1=P.eval (H.path t 0)) (rad : σ*H.path t 0≤R) (bound : ∀ x∈Icc 0 R, |P.eval (σ*x)|≤B) :
    -b ≤ B+R := by
  obtain ⟨x,hx,_,nn,sq⟩ := H.inward_suffix he unit zero tm turn (right_mem_Icc.mpr tm.2.le)
  simp only [H.finish,axis_x,axis_y,mul_zero,zero_pow (by decide : 2≠0),sub_zero] at hx nn sq
  have rp := H.side t tm
  have le := mul_le_mul_of_nonneg_right es (sq_nonneg (σ*H.path t 0))
  rw [one_mul] at le
  have diff := (sq_le_sq₀ nn rp.le).mp (sq.trans le)
  linarith only [diff,rad,(abs_le.mp (bound x ⟨hx.1,hx.2.trans rad⟩)).1]

theorem inwardAction_size_on_cut {q : ℝ → ℝ} (g : ℝ[X]) (qc : ContDiff ℝ 1 q) {r B : ℝ} (rp : 0≤r) (bn : 0≤B)
    (bound : ∀ x∈Icc 0 r, |q x|≤B) : |inwardAction q g r|≤B*slopeVariation g r := by
  have same (x : ℝ) (hx : x∈Icc 0 r) : min B (suffixMin q r x)=suffixMin q r x := by
    obtain ⟨v,hv,atV,_⟩ := suffixMin_attained hx.2 qc.continuous.continuousOn
    exact min_eq_right (atV ▸ (abs_le.mp (bound v ⟨hx.1.trans hv.1,hv.2⟩)).2)
  have endpoint : suffixMin q r r=q r := by simp [suffixMin]
  have eq : cappedInwardAction q g B r=inwardAction q g r := by
    unfold cappedInwardAction inwardWeightedAction inwardAction
    dsimp only
    rw [same r (right_mem_Icc.mpr rp),same 0 (left_mem_Icc.mpr rp),endpoint]
    congr 1; apply intervalIntegral.integral_congr; rw [uIcc_of_le rp]; intro x hx
    exact congrArg (·*g.derivative.eval x) (same x hx)
  exact eq ▸ capped_action_bound g qc rp bn bound

/-- The finite-cut squared deficit is a physical variational integral.
Converting to the raw lower-hit gap costs only logarithms of uniform
polynomial axis bounds. The later cut contributes an exponentially
smaller term when its strip costs at least the tested minimum. -/
theorem ordinary_gap_from_squared_cut {b B ℓ ε I Z D U k M : ℝ} (he : 0<ε) (es : ε≤1)
    (lB : ℓ<B) (Bb : B<b) (neg : b<0) (up : 1≤U) (kp : 0<k) (mp : 0<M)
    (axis : ε/(8*M)≤ -ℓ) (floor : -ℓ≤U) (zn : 0≤Z) (dom : I≤D)
    (cut : B-ℓ≤k*ε*Real.exp (-D/ε)) (finite : |-ε*Real.log ((B^2-b^2)/(2*ε))-I|≤Z) :
    |-ε*Real.log (b-ℓ)-I| ≤ Z+ε*(Real.log U+|Real.log ε|+|Real.log (16*M*(1+k*U)+1)|) := by
  let f := (B^2-b^2)/(2*ε)
  let z := (ℓ^2-b^2)/(2*ε)
  let v := (-ℓ-b)/2
  have lneg := (lB.trans Bb).trans neg
  have fp : 0<f := div_pos (by nlinarith only [mul_pos (sub_pos.mpr Bb) (show 0< -B-b by linarith)]) (by positivity)
  have nz : 0<v := by dsimp [v]; linarith
  have vu : v≤U := by dsimp [v]; linarith
  have vl : ε/(16*M)≤v := by
    have eq : ε/(16*M)=ε/(8*M)/2 := by ring
    rw [eq]; dsimp [v]; linarith only [axis,neg]
  have fz : f≤z := by
    dsimp only [f,z]; apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_pos (sub_pos.mpr lB) (show 0< -ℓ-B by linarith)]
  have gap : b-ℓ=ε*z/v := by dsimp [z,v]; field_simp [show -ℓ-b≠0 by linarith]; ring
  have logs := abs_le.mp finite
  have low : Real.exp (-(I+Z)/ε)≤f := by
    rw [← Real.exp_log fp]; apply Real.exp_le_exp.mpr; rw [div_le_iff₀ he]
    have a : -ε*Real.log f-I≤Z := logs.2
    linarith only [a]
  have high : f≤Real.exp ((Z-I)/ε) := by
    rw [← Real.exp_log fp]; apply Real.exp_le_exp.mpr; rw [le_div_iff₀ he]
    have a : -Z≤ -ε*Real.log f-I := logs.1
    linarith only [a]
  let expU := Real.exp ((Z-I)/ε)
  have ed : Real.exp (-D/ε)≤expU := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) he.le)
  have loss : z-f≤k*U*Real.exp (-D/ε) := by
    have scale : -ℓ-B≤2*U := by linarith
    have cmp := mul_le_mul cut scale (by linarith : 0≤ -ℓ-B) (mul_nonneg (mul_nonneg kp.le he.le) (Real.exp_pos _).le)
    dsimp only [z,f]; rw [← sub_div,div_le_iff₀ (by positivity)]; nlinarith only [cmp]
  have zu : z≤(1+k*U)*expU := by
    change f≤expU at high
    nlinarith only [high,loss,mul_le_mul_of_nonneg_left ed (mul_nonneg kp.le (zero_le_one.trans up))]
  have upos := zero_lt_one.trans_le up
  have εv : ε≤16*M*v := (div_le_iff₀ (by positivity)).mp vl |>.trans_eq (by ring)
  have loglow : ε*Real.exp (-(I+ε*Real.log U+Z)/ε) ≤ b-ℓ := by
    have expid : -(I+ε*Real.log U+Z)/ε= -(I+Z)/ε-Real.log U := by field_simp; ring
    rw [expid,Real.exp_sub,Real.exp_log upos,gap,mul_div_assoc',le_div_iff₀ nz]
    have bound := mul_le_mul (low.trans fz) vu nz.le ((low.trans fz).trans' (Real.exp_pos _).le)
    rw [div_mul_eq_mul_div,div_le_iff₀ upos]
    nlinarith only [mul_le_mul_of_nonneg_left bound he.le]
  have loghigh : b-ℓ≤16*M*(1+k*U)*expU+1*ε*Real.exp (-D/ε) := by
    rw [gap,div_le_iff₀ nz]
    have cmp := mul_le_mul εv zu (fp.le.trans fz) (by positivity : 0≤16*M*v)
    nlinarith only [cmp,mul_nonneg (mul_nonneg he.le (Real.exp_pos (-D/ε)).le) nz.le]
  exact log_gap_of_exponential_bounds he es zn (Real.log_nonneg up) (by positivity) zero_lt_one dom loglow loghigh

end SparseLienard
