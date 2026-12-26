module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingEstimates

public section

/-! The two ends of the incoming intercept map. Finite shots from any axis
ordinate below the ordinary limit stay separated from actual returning
legs, yielding a common ceiling at every sufficiently large radius. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

/-- A uniform positive separation from the profile bounds the ordinate by
a parabola with its vertex at the actual axis intercept. -/
theorem InwardGraphOn.quadratic_of_gap {q y : ℝ → ℝ} {ε R δ : ℝ}
    (G : InwardGraphOn q ε (Icc 0 R) y) (he : 0≤ε) (pos : 0<δ)
    (gap : ∀ x ∈ Icc 0 R, δ ≤ q x-y x) :
    ∀ x ∈ Icc 0 R, y x-y 0 ≤ ε/(2*δ)*x^2 := by
  let f := fun x : ℝ => ε/(2*δ)*x^2-y x
  have inc : MonotoneOn f (Icc 0 R) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((continuousOn_const.mul (continuousOn_id.pow 2)).sub G.continuous)
      (f' := fun x => ε/(2*δ)*(2*x)-ε*x/(q x-y x))
    · intro x hx
      convert! ((((hasDerivAt_id x).pow 2).const_mul (ε/(2*δ))).sub (G.equation x hx)).hasDerivWithinAt using 1
      simp
    · intro x hx
      have xm := interior_subset hx
      rw [sub_nonneg,show ε/(2*δ)*(2*x)=ε*x/δ by ring]
      exact div_le_div_of_nonneg_left (mul_nonneg he xm.1) pos (gap x xm)
  intro x hx
  have le := inc (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  dsimp only [f] at le
  linarith only [le]

/-- Every ordinate below the physical ordinary limit can be integrated
outwards to every finite radius, with the same separation and quadratic
upper bound on the whole cut. -/
theorem ordinary_shoot_from_below {P : ℝ[X]} {ε σ c d K α R : ℝ} (divisible : X^2 ∣ P)
    (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2≤d)
    (tail : ∀ r≥K, c*r^d ≤ P.eval (σ*r)) (below : α < ordinaryLimit P ε σ) (hR : 0≤R) :
    ∃ y : ℝ → ℝ, InwardGraphOn (fun x => P.eval (σ*x)) ε (Icc 0 R) y ∧ y 0=α ∧
      ∀ x ∈ Icc 0 R, ordinaryLimit P ε σ-α ≤ P.eval (σ*x)-y x ∧
        y x ≤ α+ε/(2*(ordinaryLimit P ε σ-α))*x^2 := by
  let q := fun x : ℝ => P.eval (σ*x)
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  obtain ⟨m,_,profile⟩ := quadratic_minorant_of_power_tail hc hd tail
  obtain ⟨β,⟨g,G,hit,_⟩,pos⟩ := ((ordinary_leg_on_cut divisible he unit hc hd tail profile hR).and
    (eventually_gt_atTop (0:ℝ))).exists
  have above := (ordinary_return_limit divisible he unit hc hd tail).2.2.2 β pos
  rw [← hit] at above
  obtain ⟨y,Y,y0,le⟩ := G.shoot_below qc.continuousOn he.le (left_mem_Icc.mpr hR) (below.trans above).le
  have gap (x : ℝ) (hx : x∈Icc 0 R) : ordinaryLimit P ε σ-α ≤ q x-y x := by
    have sub : Icc 0 x ⊆ Icc 0 R := Icc_subset_Icc_right hx.2
    have est := (G.mono sub).contract he.le le_rfl hx.1 qc.continuousOn (Y.mono sub)
    rw [y0,abs_of_nonneg (sub_nonneg.mpr (below.trans above).le),abs_of_nonneg (sub_nonneg.mpr (le x hx))] at est
    linarith [G.below x hx]
  have quad := Y.quadratic_of_gap he.le (sub_pos.mpr below) gap
  exact ⟨y,Y,y0,fun x hx => ⟨gap x hx,by linarith [quad x hx]⟩⟩

/-- A real power strictly above two eventually dominates a fixed quadratic. -/
theorem eventually_power_dominates_quadratic {c d : ℝ} (hc : 0<c) (hd : 2<d) (a B : ℝ) :
    ∀ᶠ x : ℝ in atTop, 2*(a+B*x^2) ≤ c*x^d := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hd)).eventually_ge_atTop (2*(max 0 a+B)/c)] with x hx grow
  have xpos := zero_lt_one.trans_le hx
  have poweq : x^d = x^(d-2)*x^2 := by
    calc
      x^d = x^((d-2)+2) := by rw [sub_add_cancel]
      _ = _ := by rw [Real.rpow_add xpos]; norm_num
  have sq : 1≤x^2 := one_le_pow₀ hx
  have ha := (le_max_right 0 a).trans (le_mul_of_one_le_right (le_max_left 0 a) sq)
  have scale := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp grow) (sq_nonneg x)
  rw [poweq]; linarith

/-- Incoming intercepts tend up to the lower limit of actual ordinary
returns as the prescribed height goes to positive infinity. -/
theorem IncomingFamily.intercept_atTop {P : ℝ[X]} {ε σ c d K : ℝ}
    (F : IncomingFamily (fun x => P.eval (σ*x)) ε) (divisible : X^2 ∣ P)
    (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2<d)
    (tail : ∀ r≥K, c*r^d ≤ P.eval (σ*r)) : Tendsto F.intercept atTop (𝓝 (ordinaryLimit P ε σ)) := by
  let q := fun x : ℝ => P.eval (σ*x)
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨α,aα,below⟩ := exists_between ha
    let A := ε/(2*(ordinaryLimit P ε σ-α))
    obtain ⟨S,hs⟩ := ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop K).and
      (eventually_power_dominates_quadratic hc hd α A))).exists_forall_of_atTop
    have pos := (hs S le_rfl).1
    let M := α+A*S^2+inwardTailBound ε c d S
    have high := F.solves (M+1)
    obtain ⟨R,sr,yr⟩ := ((eventually_ge_atTop S).and (high.atInfinity.eventually (Ioi_mem_nhds (show M<M+1 by linarith)))).exists
    change M < F.curve (M+1) R at yr
    have r0 := pos.le.trans sr
    obtain ⟨y,Y,y0,info⟩ := ordinary_shoot_from_below divisible he unit hc hd.le tail below r0
    have est := (Y.mono (Icc_subset_Icc_left pos.le)).tail_loss_of_gap he.le hc hd pos sr (by
      intro x hx
      obtain ⟨_,kx,dom⟩ := hs x hx.1
      have top := (info x ⟨pos.le.trans hx.1,hx.2⟩).2
      change y x≤α+A*x^2 at top
      linarith [tail x kx])
    have atS := (info S ⟨pos.le,sr⟩).2
    have ceil : y R ≤ M := by
      dsimp only [M,A]; linarith [est.2,inwardTailBound_nonneg he.le hc hd r0]
    have cmp := (Y.order_at_cuts r0 qc.continuousOn (high.graph.mono Icc_subset_Ici_self)).mpr (ceil.trans yr.le)
    rw [y0] at cmp
    filter_upwards [eventually_ge_atTop (M+1)] with h hh
    exact (aα.trans_le cmp).trans_le ((F.strictMono qc.continuousOn).monotone hh)
  · intro b hb
    exact .of_forall fun h => ((F.solves h).intercept_lt_ordinary divisible he unit hc hd tail).trans hb

/-- At very low terminal heights, the loss through the compact core and
the unbounded tail both tend to zero. -/
theorem IncomingFamily.intercept_atBot {q : ℝ → ℝ} {ε c d K : ℝ}
    (F : IncomingFamily q ε) (qc : ContinuousOn q (Ici 0)) (he : 0≤ε) (hc : 0<c) (hd : 2<d)
    (tail : ∀ x≥K, c*x^d ≤ q x) : Tendsto (fun h => F.intercept h-h) atBot (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η ep
  have half : 0<η/2 := half_pos ep
  obtain ⟨R,small,pos,kr⟩ := (((inwardTailBound_tendsto hd ε c).eventually_lt_const half).and
    ((eventually_gt_atTop (0:ℝ)).and (eventually_ge_atTop K))).exists
  obtain ⟨p,_,least⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr pos.le) (qc.mono Icc_subset_Ici_self)
  let D := ε*R^2/η+1
  have Dpos : 0<D := by dsimp only [D]; positivity
  have core : ε/(2*D)*R^2 < η/2 := by
    have lt : ε*R^2/η < D := by dsimp only [D]; linarith
    have := (div_lt_iff₀ ep).mp lt
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  filter_upwards [eventually_le_atBot (0:ℝ),eventually_le_atBot (q p-D)] with h neg low
  have Y := F.solves h
  have H := Y.graph.mono (Icc_subset_Ici_self : Icc 0 R ⊆ Ici 0)
  have quad := H.quadratic_of_gap he Dpos (by
    intro x hx
    have m : q p≤q x := least hx
    linarith [Y.le_height he hx.1]) R (right_mem_Icc.mpr pos.le)
  have loss := Y.tail_height he hc hd pos neg (by rw [mul_zero]; exact mul_nonneg hc.le (Real.rpow_nonneg pos.le _))
    (fun x hx => tail x (kr.trans hx))
  rw [Real.dist_eq, sub_zero, IncomingFamily.intercept, abs_of_nonpos (sub_nonpos.mpr (Y.le_height he (a := 0) le_rfl))]
  change -(F.curve h 0-h)<η
  linarith [loss.2]

end SparseLienard
