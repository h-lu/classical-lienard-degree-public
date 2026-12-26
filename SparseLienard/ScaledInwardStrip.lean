module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.RadialDescentLoss
public import SparseLienard.IncomingEstimates

@[expose] public section

/-! Uniform physical inward loss between a distant descending turn and
radius R. The terminal layer has physical width R^(-d). -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Asymptotics
open scoped Topology

def inwardStripCost (d : ℕ) (γ U V N R : ℝ) :=
  Real.sqrt (2*U/R^(d-1))+(γ*(γ-1)/V+U/N*|Real.log U|)/R^(d-2)+
    (U/N*((d:ℝ)+1))*(Real.log R/R^(d-2))

theorem inwardStripCost_tendsto {d : ℕ} (hd : 2<d) (γ U V N : ℝ) :
    Tendsto (inwardStripCost d γ U V N) atTop (𝓝 0) := by
  have lg : Tendsto (fun R : ℝ => Real.log R/R^(d-2)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_atTop (by exact_mod_cast (show 0<d-2 by omega) : 0<((d-2:ℕ):ℝ))).tendsto_div_nhds_zero
  have root := Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : d-1≠0)) :
      Tendsto (fun R : ℝ => 2*U/R^(d-1)) atTop (𝓝 0))
  have regular : Tendsto (fun R : ℝ => (γ*(γ-1)/V+U/N*|Real.log U|)/R^(d-2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : d-2≠0))
  change Tendsto (fun R : ℝ => inwardStripCost d γ U V N R) atTop (𝓝 0)
  simpa only [inwardStripCost,Real.sqrt_zero,zero_add,mul_zero,Function.comp_def] using
    (root.add regular).add (lg.const_mul (U/N*((d:ℝ)+1)))

/-- Return a graph of the unscaled physical field at its actual lower
intercept, with one bound depending only on the cut and slope margins. -/
theorem DescendingMark.scaled_inward_strip {P Q : ℝ[X]} {σ H γ z U R V N : ℝ} {d : ℕ}
    (S : DescendingMark P 1 σ H (R*z)) (unit : σ*σ=1) (zero : P.eval 0=0)
    (big : 1≤R) (hd : 2≤d) (gc : 1≤γ) (gz : γ<z) (zu : z≤U) (vp : 0<V) (np : 0<N)
    (room : 1/R^d≤R*(z-γ)) (profile : ∀ x : ℝ, P.eval (σ*(R*x))=R^d*Q.eval x)
    (plateau : ∀ x∈Icc 1 γ, V≤Q.eval x-Q.eval z) (slope : ∀ x∈Icc γ z, N≤ -Q.derivative.eval x) :
    ∃ y : ℝ → ℝ, InwardGraphOn (fun x => P.eval (σ*x)) 1 (Icc 0 R) y ∧ y 0=S.lower ∧
      (∀ v∈Icc S.time S.flight.time, σ*S.flight.path v 0≤R → y (σ*S.flight.path v 0)=S.flight.path v 1) ∧
      0≤S.flight.path S.time 1-y R ∧ S.flight.path S.time 1-y R≤ inwardStripCost d γ U V N R := by
  have rp := zero_lt_one.trans_le big
  have dp := pow_pos rp d
  have δp : 0<1/R^d := one_div_pos.mpr dp
  have zp := (zero_lt_one.trans_le gc).trans gz
  have up := zp.trans_le zu
  let t := R*z
  let c := R*γ
  let b := t-1/R^d
  let M := R^d/R*N
  have mp : 0<M := mul_pos (div_pos dp rp) np
  have cb : c≤b := by dsimp only [b,t,c]; linarith only [room]
  have bt : b<t := sub_lt_self _ δp
  have hval := S.turning.trans (profile z)
  have read (x : ℝ) : P.eval (σ*x)=R^d*Q.eval (x/R) := by
    simpa only [mul_div_cancel₀ _ rp.ne'] using profile (x/R)
  have low (x : ℝ) (hx : x∈Icc R c) : R^d*V≤P.eval (σ*x)-S.flight.path S.time 1 := by
    have loc : x/R∈Icc 1 γ := ⟨(le_div_iff₀ rp).mpr (by simpa using hx.1),
      (div_le_iff₀ rp).mpr (by simpa only [c,mul_comm R] using hx.2)⟩
    rw [read,hval,← mul_sub]
    exact mul_le_mul_of_nonneg_left (plateau _ loc) dp.le
  have high (x : ℝ) (hx : x∈Icc c t) : M*(t-x)≤P.eval (σ*x)-S.flight.path S.time 1 := by
    have loc : x/R∈Icc γ z := ⟨(le_div_iff₀ rp).mpr (by simpa only [c,mul_comm R] using hx.1),
      (div_le_iff₀ rp).mpr (by simpa only [t,mul_comm R] using hx.2)⟩
    have drop := polynomial_descent_drop loc (right_mem_Icc.mpr gz.le) loc.2 slope
    rw [read,hval,← mul_sub,show M*(t-x)=R^d*(N*(z-x/R)) by dsimp only [M,t]; field_simp]
    exact mul_le_mul_of_nonneg_left drop dp.le
  obtain ⟨y,G,axis,physical,nn,loss⟩ := S.inward_strip_bound zero_lt_one unit zero rp.le
    (show R≤c from le_mul_of_one_le_right rp.le gc) cb bt (mul_pos dp vp) mp low high
  have pow₁ : R^d=R^(d-1)*R := by rw [← pow_succ]; congr 1; omega
  have pow₂ : R^d=R^(d-2)*R^2 := by rw [← pow_add]; congr 1; omega
  have edge : t^2-b^2≤2*U/R^(d-1) := by
    calc
      _ ≤ 2*(R*z)*(1/R^d) := by dsimp only [t,b]; nlinarith only [sq_nonneg (1/R^d)]
      _ ≤ 2*(R*U)*(1/R^d) := by linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left zu rp.le) δp.le]
      _ = _ := by rw [pow₁]; field_simp
  have mid : c*(c-R)/(R^d*V)=(γ*(γ-1)/V)/R^(d-2) := by dsimp only [c]; rw [pow₂]; field_simp
  have near : t/M=(z/N)/R^(d-2) := by dsimp only [t,M]; rw [pow₂]; field_simp
  have logb : Real.log (t-b)= -((d:ℝ)*Real.log R) := by
    rw [show t-b=1/R^d by dsimp only [b]; ring,one_div,Real.log_inv,Real.log_pow]
  have diff : 0<t-c := sub_pos.mpr (mul_lt_mul_of_pos_left gz rp)
  have logt := Real.log_le_log diff (show t-c≤R*U by
    dsimp only [t,c]; linarith only [mul_le_mul_of_nonneg_left zu rp.le,mul_nonneg rp.le (zero_lt_one.trans_le gc).le])
  rw [Real.log_mul rp.ne' up.ne'] at logt
  let B := |Real.log U|+((d:ℝ)+1)*Real.log R
  have blog : Real.log (t-c)-Real.log (t-b)≤B := by
    rw [logb]; dsimp only [B]; linarith only [logt,le_abs_self (Real.log U)]
  have bn : 0≤B := add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (Real.log_nonneg big))
  have den := pow_pos rp (d-2)
  have clipped := (mul_le_mul_of_nonneg_left blog (div_nonneg (mul_pos rp zp).le mp.le)).trans
    (mul_le_mul_of_nonneg_right (near.trans_le (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right zu np.le) den.le)) bn)
  change _≤Real.sqrt (1*(t^2-b^2))+1*c*(c-R)/(R^d*V)+(1*t/M)*(Real.log (t-c)-Real.log (t-b)) at loss
  simp only [one_mul,mid] at loss
  refine ⟨y,G,axis,physical,nn,loss.trans ?_⟩
  apply (add_le_add (add_le_add_left (Real.sqrt_le_sqrt edge) _) clipped).trans
  dsimp only [inwardStripCost,B]; apply le_of_eq; ring

end SparseLienard
