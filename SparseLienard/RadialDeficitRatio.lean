module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.RelativeUpperDeficit
public import SparseLienard.DescendingMark

@[expose] public section

/-! Reading the common-reference ratio on radial polynomial data and actual
descending marks. The bounds are on the polynomial and its divided slope. -/
noncomputable section
namespace SparseLienard
open Set Polynomial MeasureTheory
attribute [local irreducible] field turnPotential lowerHit turnRadius

def potentialRadius (u : ℝ) := Real.sqrt (2*u)

theorem potentialRadius_continuous : Continuous potentialRadius :=
  Real.continuous_sqrt.comp (continuous_const.mul continuous_id)

@[simp] theorem potentialRadius_sq_div_two {r : ℝ} (hr : 0≤r) : potentialRadius (r^2/2)=r := by
  unfold potentialRadius; rw [show 2*(r^2/2)=r^2 by ring,Real.sqrt_sq hr]

theorem potentialRadius_mono : Monotone potentialRadius := fun _ _ h =>
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (by norm_num))

theorem potentialRadius_deriv {u : ℝ} (up : 0<u) :
    HasDerivAt potentialRadius (1/potentialRadius u) u := by
  have pos : 0<2*u := by positivity
  convert! ((hasDerivAt_id u).const_mul 2).sqrt pos.ne' using 1
  unfold potentialRadius; simp only [id_eq]; ring

def radialFall (g : ℝ[X]) (u : ℝ) := -g.eval (potentialRadius u)

theorem radialFall_deriv (g : ℝ[X]) {u : ℝ} (up : 0<u) :
    HasDerivAt (radialFall g) (-g.derivative.eval (potentialRadius u)/potentialRadius u) u := by
  convert! ((g.hasDerivAt _).comp u (potentialRadius_deriv up)).neg using 1
  ring

theorem radial_profile_deriv {P g : ℝ[X]} {σ : ℝ}
    (slope : ∀ r : ℝ, r*g.eval r=σ*P.derivative.eval (σ*r)) {u : ℝ} (up : 0<u) :
    HasDerivAt (fun x => P.eval (σ*potentialRadius x)) (-radialFall g u) u := by
  have pos : 0<potentialRadius u := Real.sqrt_pos.mpr (by positivity)
  convert! (P.hasDerivAt _).comp u ((potentialRadius_deriv up).const_mul σ) using 1
  unfold radialFall
  rw [neg_neg]
  field_simp [pos.ne']
  linarith only [slope (potentialRadius u)]

theorem radial_descent_control {P g : ℝ[X]} {σ l C B M N V : ℝ}
    (slope : ∀ r : ℝ, r*g.eval r=σ*P.derivative.eval (σ*r))
    (lp : 0<l) (stop : potentialRadius B≤C)
    (bounded : ∀ r∈Icc 0 C, |g.eval r|≤M)
    (fall : ∀ r∈Icc l C, N≤ -g.eval r) (curv : ∀ r∈Icc l C, |g.derivative.eval r|≤V) :
    DescentControl (fun x => P.eval (σ*potentialRadius x)) (radialFall g) (l^2/2) B M N (V/l) := by
  have rad {u : ℝ} (hu : u≤B) : potentialRadius u∈Icc 0 C :=
    ⟨Real.sqrt_nonneg _,(potentialRadius_mono hu).trans stop⟩
  have loc {u : ℝ} (hu : u∈Ioo (l^2/2) B) : potentialRadius u∈Icc l C :=
    ⟨(potentialRadius_sq_div_two lp.le) ▸ potentialRadius_mono hu.1.le,(rad hu.2.le).2⟩
  have pos {u : ℝ} (hu : u∈Ioo (l^2/2) B) : 0<u := (div_nonneg (sq_nonneg l) (by norm_num)).trans_lt hu.1
  refine ⟨(P.continuous.comp (continuous_const.mul potentialRadius_continuous)).continuousOn,
    fun _ hu => radial_profile_deriv slope hu.1,fun u hu => ?_,fun _ hu => fall _ (loc hu),
    (g.continuous.comp potentialRadius_continuous).neg.continuousOn,
    fun _ hu => (radialFall_deriv g (pos hu)).differentiableAt,fun u hu => ?_⟩
  · simpa only [radialFall,abs_neg] using bounded _ (rad hu.2)
  · rw [(radialFall_deriv g (pos hu)).deriv,abs_div,abs_neg,abs_of_pos (lp.trans_le (loc hu).1)]
    exact div_le_div₀ (by exact (abs_nonneg _).trans (curv _ (loc hu))) (curv _ (loc hu)) lp (loc hu).1

theorem HalfFlight.launch_bounds_at_turn {P : ℝ[X]} {ε σ k q p C L V : ℝ}
    (F : HalfFlight (field P ε) σ k q) (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (pp : 0<p) (past : p<turnRadius P ε σ k) (stop : turnRadius P ε σ k≤C)
    (low : L≤P.eval (σ*p)) (high : ∀ r∈Icc 0 C, P.eval (σ*r)≤V) :
    k∈Icc L (V+Real.sqrt ε*C) := by
  obtain ⟨t,ht,tr,_⟩ := F.unique_turn zero ep
  have atTurn := F.turnRadius_eq ep unit zero ht (sub_eq_zero.mp tr)
  rw [atTurn] at past stop
  obtain ⟨x,hx,_,_,loss⟩ := F.prefix_max_at_launch ep unit zero ht (sub_eq_zero.mp tr)
  refine ⟨low.trans (passed_value_le_upper_hit F ep.le unit pp ⟨t,⟨ht.1.le,ht.2.le⟩,past⟩),?_⟩
  have value := high x ⟨hx.1,hx.2.trans stop⟩
  dsimp only at loss
  linarith only [loss,value,mul_le_mul_of_nonneg_left stop (Real.sqrt_nonneg ε)]

/-- Both earlier turns may move independently in a common radial interval.
The reference is the unique reflected shot from the same lower axis hit. -/
theorem DescendingMark.radial_log_deficit_ratio {P g : ℝ[X]} {ε σ H z z₀ p l r B C M N V L K top : ℝ}
    (S : DescendingMark P ε σ H z) (S₀ : DescendingMark P ε σ H z₀)
    (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (slope : ∀ x : ℝ, x*g.eval x=σ*P.derivative.eval (σ*x))
    (pp : 0<p) (pl : p<l) (hz : z∈Icc l r) (hz₀ : z₀∈Icc l r) (rb : r≤B)
    (past : B≤turnRadius P ε σ S.reference) (stop : turnRadius P ε σ S.reference≤C)
    (room : ε≤(B^2-r^2)/2) (mp : 0≤M) (np : 0<N) (vp : 0≤V)
    (bounded : ∀ x∈Icc 0 C, |g.eval x|≤M) (fall : ∀ x∈Icc l C, N≤ -g.eval x)
    (curv : ∀ x∈Icc l C, |g.derivative.eval x|≤V) (lp : 0<L)
    (low : L≤P.eval (σ*p)) (high : ∀ x∈Icc 0 C, P.eval (σ*x)≤K) (cap : K+Real.sqrt ε*C≤top) :
    |Real.log (upperDeficit S.reference S.upper/upperDeficit S₀.reference S₀.upper)+
      (∫ u in z₀^2/2..z^2/2, (radialFall g u)^2)/ε|≤
      ratioError M N (V/l) ((r^2-l^2)/2) L top := by
  have lpos := pp.trans pl
  have rp := lpos.trans_le (hz.1.trans hz.2)
  have ref : S₀.reference=S.reference := S₀.reference_eq.trans S.reference_eq.symm
  have lower {x} (hx : x∈Icc l r) : x^2/2∈Icc (l^2/2) (r^2/2) :=
    ⟨by linarith only [pow_le_pow_left₀ lpos.le hx.1 2],
     by linarith only [pow_le_pow_left₀ (lpos.le.trans hx.1) hx.2 2]⟩
  have tr {x} (F : DescendingMark P ε σ H x) : turnPotential P ε σ F.upper=x^2/2 := by
    have sq := F.flight.turnRadius_sq ep zero; rw [F.radius] at sq; linarith only [sq]
  have refSq := S.refFlight.turnRadius_sq ep zero
  have distance : ε≤turnPotential P ε σ S.reference-r^2/2 := by
    linarith only [room,refSq,pow_le_pow_left₀ (rp.le.trans rb) past 2]
  have hits {x} (F : DescendingMark P ε σ H x) (hx : x∈Icc l r) : F.upper∈Icc L top := by
    have bounds := F.flight.launch_bounds_at_turn ep unit zero pp (by rw [F.radius]; exact pl.trans_le hx.1)
      (by rw [F.radius]; exact hx.2.trans (rb.trans (past.trans stop))) low high
    exact ⟨bounds.1,bounds.2.trans cap⟩
  have reg := radial_descent_control slope lpos (show potentialRadius (turnPotential P ε σ S.reference)≤C by simpa only [potentialRadius,turnRadius] using stop)
    bounded fall curv
  have href := S.refFlight.launch_bounds_at_turn ep unit zero pp (pl.trans_le ((hz.1.trans hz.2).trans (rb.trans past))) stop low high
  have estimate := S.refFlight.log_deficit_ratio S.flight S₀.flight ep unit zero
    (fun x hx => by rw [potentialRadius_sq_div_two hx]) reg (by positivity : 0≤l^2/2) distance
    mp np (div_nonneg vp lpos.le) (show r^2/2-l^2/2≤(r^2-l^2)/2 by linarith)
    (by rw [tr S]; exact lower hz) (by rw [tr S₀]; exact lower hz₀) lp
    ⟨href.1,href.2.trans cap⟩
    (hits S hz) (hits S₀ hz₀)
  rw [ref]
  simpa only [tr S,tr S₀] using estimate

end SparseLienard
