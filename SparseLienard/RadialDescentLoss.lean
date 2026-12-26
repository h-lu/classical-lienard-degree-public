module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.InwardTurnLoss
public import SparseLienard.DescendingMark

public section

/-! Explicit bounds on the regular and terminal pieces of the inward
leg. The logarithmic term is uniform up to a moving descending turn. -/
noncomputable section
namespace SparseLienard
open Set Polynomial MeasureTheory

theorem descending_strip_integral {q : ℝ → ℝ} {ε a c b t h V N : ℝ}
    (en : 0≤ε) (ap : 0≤a) (ac : a≤c) (cb : c≤b) (bt : b<t) (vp : 0<V) (np : 0<N)
    (qc : ContinuousOn q (Icc a b)) (plateau : ∀ x∈Icc a c, V≤q x-h)
    (slope : ∀ x∈Icc c b, N*(t-x)≤q x-h) :
    (∫ x in a..b, ε*x/(q x-h))≤ε*c*(c-a)/V+(ε*t/N)*(Real.log (t-c)-Real.log (t-b)) := by
  let f := fun x => ε*x/(q x-h)
  let g := fun x => (ε*t/N)/(t-x)
  have cp := ap.trans ac
  have pos {x} (hx : x∈Icc c b) := sub_pos.mpr (hx.2.trans_lt bt)
  have den (x : ℝ) (hx : x∈Icc a b) : 0<q x-h := by
    rcases le_total x c with le|le
    · exact vp.trans_le (plateau x ⟨hx.1,le⟩)
    · exact (mul_pos np (pos ⟨le,hx.2⟩)).trans_le (slope x ⟨le,hx.2⟩)
  have fc : ContinuousOn f (Icc a b) := (continuousOn_const.mul continuousOn_id).div
    (qc.sub continuousOn_const) (fun x hx => (den x hx).ne')
  have fc₁ := fc.mono (Icc_subset_Icc_right cb)
  have fc₂ := fc.mono (Icc_subset_Icc_left (b := b) ac)
  have gc : ContinuousOn g (Icc c b) := continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun _ hx => (pos hx).ne')
  have part := intervalIntegral.integral_mono_on (μ := volume) ac (fc₁.intervalIntegrable_of_Icc ac) intervalIntegrable_const
    (f := f) (g := fun _ => ε*c/V) (fun x hx => div_le_div₀ (mul_nonneg en cp)
      (mul_le_mul_of_nonneg_left hx.2 en) vp (plateau x hx))
  simp only [intervalIntegral.integral_const,smul_eq_mul] at part
  have rest := intervalIntegral.integral_mono_on (μ := volume) cb (fc₂.intervalIntegrable_of_Icc cb) (gc.intervalIntegrable_of_Icc cb)
    (fun x hx => by
      change ε*x/(q x-h)≤(ε*t/N)/(t-x)
      rw [div_div]
      exact div_le_div₀ (mul_nonneg en (cp.trans ((cb.trans bt.le))))
        (mul_le_mul_of_nonneg_left (hx.2.trans bt.le) en) (mul_pos np (pos hx)) (slope x hx))
  let primitive := fun x => -(ε*t/N)*Real.log (t-x)
  have dc (x : ℝ) (hx : x∈Icc c b) : HasDerivAt primitive (g x) x := by
    convert! ((((hasDerivAt_const x t).sub (hasDerivAt_id x)).log (pos hx).ne').const_mul (-(ε*t/N))) using 1
    simp only [g,Pi.sub_apply,id_eq]; ring
  have ig := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := primitive) cb
    (fun x hx => (dc x hx).continuousAt.continuousWithinAt) (fun x hx => dc x ⟨hx.1.le,hx.2.le⟩)
    (gc.intervalIntegrable_of_Icc cb)
  rw [ig] at rest
  change (∫ x in a..b, f x)≤_
  rw [← intervalIntegral.integral_add_adjacent_intervals (fc₁.intervalIntegrable_of_Icc ac) (fc₂.intervalIntegrable_of_Icc cb)]
  apply (add_le_add part rest).trans
  dsimp only [primitive]; apply le_of_eq; ring

theorem polynomial_descent_drop {Q : ℝ[X]} {l r N x z : ℝ} (hx : x∈Icc l r)
    (hz : z∈Icc l r) (xz : x≤z) (fall : ∀ v∈Icc l r, N≤ -Q.derivative.eval v) :
    N*(z-x)≤Q.eval x-Q.eval z := by
  have bound := interval_increment_nonneg (f := fun v => -Q.eval v-N*v) xz
    (Q.continuous.neg.sub (continuous_const.mul continuous_id)).continuousOn
    (fun v _ => (Q.hasDerivAt v).neg.sub ((hasDerivAt_id v).const_mul N))
    (fun v hv => by simpa only [mul_one,sub_nonneg] using fall v ⟨hx.1.trans hv.1.le,hv.2.le.trans hz.2⟩)
  linarith only [bound]

/-- Two verified profile bounds give the physical inward ordinate at the
shared cut. Both terms apply to the same graph that ends at the lower hit. -/
theorem DescendingMark.inward_strip_bound {P : ℝ[X]} {ε σ H t a c b V N : ℝ} (S : DescendingMark P ε σ H t)
    (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0) (ap : 0≤a) (ac : a≤c) (cb : c≤b)
    (bt : b<t) (vp : 0<V) (np : 0<N)
    (plateau : ∀ x∈Icc a c, V≤P.eval (σ*x)-S.flight.path S.time 1)
    (slope : ∀ x∈Icc c t, N*(t-x)≤P.eval (σ*x)-S.flight.path S.time 1) :
    ∃ y : ℝ → ℝ, InwardGraphOn (fun x => P.eval (σ*x)) ε (Icc 0 a) y ∧ y 0=S.lower ∧
      (∀ v∈Icc S.time S.flight.time, σ*S.flight.path v 0≤a → y (σ*S.flight.path v 0)=S.flight.path v 1) ∧
      0≤S.flight.path S.time 1-y a ∧ S.flight.path S.time 1-y a≤
        Real.sqrt (ε*(t^2-b^2))+ε*c*(c-a)/V+(ε*t/N)*(Real.log (t-c)-Real.log (t-b)) := by
  have turn : S.flight.path S.time 1=P.eval (S.flight.path S.time 0) := by
    have position := congrArg (σ*·) S.radial
    change σ*(σ*S.flight.path S.time 0)=σ*t at position
    rw [← mul_assoc,unit,one_mul] at position
    exact S.turning.trans (congrArg P.eval position.symm)
  have early {x : ℝ} (hx : x∈Icc a b) : S.flight.path S.time 1<P.eval (σ*x) := by
    apply sub_pos.mp
    rcases le_total x c with le|le
    · exact vp.trans_le (plateau x ⟨hx.1,le⟩)
    · exact (mul_pos np (sub_pos.mpr (hx.2.trans_lt bt))).trans_le (slope x ⟨le,hx.2.trans bt.le⟩)
  have last {x : ℝ} (hx : x∈Icc b t) : S.flight.path S.time 1≤P.eval (σ*x) :=
    sub_nonneg.mp ((mul_nonneg np.le (sub_nonneg.mpr hx.2)).trans (slope x ⟨cb.trans hx.1,hx.2⟩))
  obtain ⟨y,G,axis,physical,nn,loss⟩ := S.flight.inward_turn_loss ep unit zero S.inside turn ap (ac.trans cb)
    (by rw [S.radial]; exact bt) (fun _ hx => early hx) (by rw [S.radial]; exact fun _ hx => last hx)
  rw [S.radial] at loss
  have regular := descending_strip_integral (q := fun x => P.eval (σ*x)) ep.le ap ac cb bt vp np
    (P.continuous.comp (continuous_const.mul continuous_id)).continuousOn plateau (fun x hx => slope x ⟨hx.1,hx.2.trans bt.le⟩)
  exact ⟨y,G.mono (Icc_subset_Icc_right (ac.trans cb)),axis,fun v hv la => physical v hv (la.trans (ac.trans cb)),
    nn,by linarith only [loss,regular]⟩

end SparseLienard
