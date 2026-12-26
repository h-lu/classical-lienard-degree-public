module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OrdinaryLimit
public import SparseLienard.InwardCut
public import SparseLienard.SuffixEnvelope

public section

/-! Large ordinary returns provide physical reference legs on every compact
radial interval. The launch threshold is uniform over all flights of the
fixed profile. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

/-- An explicit launch threshold for passing a cut, uniform over all
profiles bounded by the same number on that cut. -/
theorem HalfFlight.turn_past_of_launch {P : ℝ[X]} {ε σ h b T R M : ℝ}
    (H : HalfFlight (field P ε) σ h b) (he : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (tm : T ∈ Ioo 0 H.time) (turn : H.path T 1=P.eval (H.path T 0))
    (bound : ∀ x ∈ Icc 0 R, P.eval (σ*x)≤M) (large : M+ε*R^2+1<h) : R < σ*H.path T 0 := by
  let q := fun x : ℝ => P.eval (σ*x)
  by_contra! small
  obtain ⟨x,hx,_,_,sq⟩ := H.outward_suffix he unit zero tm turn (t := 0)
    (left_mem_Icc.mpr tm.1.le)
  simp [H.start] at hx sq
  have rt := H.side T tm
  have xmem : x ∈ Icc 0 R := ⟨hx.1,hx.2.trans small⟩
  have rsq := pow_le_pow_left₀ rt.le small 2
  change (h-q x)^2 ≤ ε*(σ*H.path T 0)^2 at sq
  have zsq : (h-q x)^2 ≤ ε*R^2 := sq.trans (mul_le_mul_of_nonneg_left rsq he.le)
  have zle : h-q x ≤ (h-q x)^2+1 := by nlinarith only [sq_nonneg (h-q x-1/2)]
  have qle : q x ≤ M := bound x xmem
  linarith only [large,zsq,zle,qle]

/-- An outward envelope forces the actual turn past any fixed cut for
all sufficiently high launches. Only the profile on the cut is used. -/
theorem eventually_turn_past {P : ℝ[X]} {ε σ : ℝ} (he : 0 < ε)
    (unit : σ*σ=1) (zero : P.eval 0=0) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ h : ℝ in atTop, ∀ {b : ℝ} (H : HalfFlight (field P ε) σ h b)
      {T : ℝ} (_tm : T ∈ Ioo 0 H.time), H.path T 1=P.eval (H.path T 0) →
      R < σ*H.path T 0 := by
  let q := fun x : ℝ => P.eval (σ*x)
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  obtain ⟨p,_,bound⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR) qc.continuousOn
  filter_upwards [eventually_gt_atTop (q p+ε*R^2+1)] with h large
  intro b H T tm turn
  exact H.turn_past_of_launch he unit zero tm turn (fun _ hx => bound hx) large

/-- A pointwise barrier along an actual flight passes to its inward graph
at every radius of a compact cut. -/
theorem HalfFlight.inward_graph_with_bound {P : ℝ[X]} {ε σ h b T R : ℝ} {f : ℝ → ℝ}
    (H : HalfFlight (field P ε) σ h b) (he : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (tm : T ∈ Ioo 0 H.time) (turn : H.path T 1=P.eval (H.path T 0)) (beyond : R<σ*H.path T 0)
    (barrier : ∀ t ∈ Icc 0 H.time, f (σ*H.path t 0) ≤ H.path t 1) :
    ∃ g : ℝ → ℝ, InwardGraphOn (fun x => P.eval (σ*x)) ε (Icc 0 R) g ∧
      g 0=b ∧ ∀ x ∈ Icc 0 R, f x ≤ g x := by
  obtain ⟨g,G,hit,leg⟩ := H.inward_graph he unit zero tm turn beyond
  refine ⟨g,G,hit,?_⟩
  intro x hx
  let r := fun t => σ*H.path t 0
  have rc : ContinuousOn r (Icc T H.time) := continuousOn_const.mul
    ((continuous_apply 0).comp_continuousOn (H.solves.continuousOn.mono (Icc_subset_Icc_left tm.1.le)))
  have endRad : r H.time=0 := by simp [r,H.finish]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' tm.2.le rc (a := T) (b := H.time)
    (show x ∈ Icc (r H.time) (r T) by rw [endRad]; exact ⟨hx.1,hx.2.trans beyond.le⟩)
  have onLeg := leg t ht (eq.le.trans hx.2)
  change g (r t)=H.path t 1 at onLeg
  have low := barrier t ⟨tm.1.le.trans ht.1,ht.2⟩
  change f (r t) ≤ H.path t 1 at low
  rwa [← onLeg,eq] at low

/-- On every compact cut, all sufficiently high ordinary launches have
an actual inward graph above the same lower parabola. Its axis ordinate
is the lower hit of that very launch. -/
theorem ordinary_leg_on_cut {P : ℝ[X]} {ε σ c d K m R : ℝ}
    (divisible : X^2 ∣ P) (he : 0<ε) (unit : σ*σ=1) (hc : 0<c)
    (hd : 2≤d) (tail : ∀ r ≥ K, c*r^d ≤ P.eval (σ*r))
    (profile : ∀ x ≥ (0:ℝ), m+c*x^2 ≤ P.eval (σ*x)) (hR : 0 ≤ R) :
    ∀ᶠ h : ℝ in atTop, ∃ g : ℝ → ℝ,
      InwardGraphOn (fun x => P.eval (σ*x)) ε (Icc 0 R) g ∧
      g 0=lowerHit (field P ε) σ h ∧
      ∀ x ∈ Icc 0 R, m-ε/(2*c)+c*x^2 ≤ g x := by
  have zero : P.eval 0=0 := by obtain ⟨Q,rfl⟩ := divisible; simp
  have E := (ordinary_return_limit divisible he unit hc hd tail).1
  filter_upwards [eventually_turn_past (P := P) he unit zero hR, eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (m-ε/(2*c))] with h past pos start
  obtain ⟨H⟩ := E h pos
  obtain ⟨T,tm,tv,_⟩ := H.unique_turn zero he
  have turn := sub_eq_zero.mp tv
  have beyond := past H tm turn
  exact H.inward_graph_with_bound he unit zero tm turn beyond (H.parabolic_barrier unit hc start profile)

/-- From every sufficiently large terminal radius one may shoot every
ordinate at most a prescribed ceiling back to the axis. -/
theorem inward_cuts_of_power_tail {P : ℝ[X]} {ε σ c d K : ℝ} (divisible : X^2 ∣ P)
    (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2≤d)
    (tail : ∀ r ≥ K, c*r^d ≤ P.eval (σ*r)) (h : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ u ≤ h, ∃ y : ℝ → ℝ,
      InwardGraphOn (fun x => P.eval (σ*x)) ε (Icc 0 R) y ∧ y R=u := by
  obtain ⟨m,_,profile⟩ := quadratic_minorant_of_power_tail hc hd tail
  have qc : Continuous (fun x : ℝ => P.eval (σ*x)) := P.continuous.comp (continuous_const.mul continuous_id)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((h-m+ε/(2*c))/c)] with R big large
  have R0 := zero_le_one.trans big
  obtain ⟨_,g,G,_,low⟩ := (ordinary_leg_on_cut divisible he unit hc hd tail profile R0).exists
  have sq : R≤R^2 := by nlinarith only [mul_nonneg R0 (sub_nonneg.mpr big)]
  have lift : h ≤ g R := by
    linarith [(div_le_iff₀ hc).mp large,mul_le_mul_of_nonneg_left sq hc.le,low R (right_mem_Icc.mpr R0)]
  intro u hu
  obtain ⟨y,Y,yR,_⟩ := G.shoot_below qc.continuousOn he.le (right_mem_Icc.mpr R0) (hu.trans lift)
  exact ⟨y,Y,yR⟩

end SparseLienard
