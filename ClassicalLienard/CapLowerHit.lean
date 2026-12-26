module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CapPower
public import SparseLienard.FiniteIncomingTransfer

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 650000

/-- Loss at a common finite cut before taking its radius to infinity. -/
theorem uniform_inward_cut {P : ℝ[X]} {m j : ℕ} (zero : P.eval 0=0) (degree : P.natDegree=m)
    (cp : 0<P.leadingCoeff) (even : Even m) (gm : 2 < m) (jm : j < m) (b M A σ : ℝ)
    (side : σ=1 ∨ σ= -1) {H : ℝ} (D : DescendingCuts (crest m P.leadingCoeff) H) :
    ∃ c>0, ∀ᶠ K : ℝ in atTop, ∀ η>0, ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M, ∀ z∈Ioo D.left D.right,
      let W := exterior P m j P.leadingCoeff b R w.1 w.2
      ∀ S : DescendingMark W 1 σ (R^m*H) (R*z), |S.flight.path S.time 1|≤A →
        ∃ y : ℝ → ℝ, InwardGraphOn (fun x => W.eval (σ*x)) 1 (Icc 0 K) y ∧ y 0=S.lower ∧
          (∀ t∈Icc S.time S.flight.time, σ*S.flight.path t 0≤K → y (σ*S.flight.path t 0)=S.flight.path t 1) ∧
          0≤S.flight.path S.time 1-y K ∧ S.flight.path S.time 1-y K≤η+inwardTailBound 1 c m K := by
  obtain ⟨c,cp',K₀,_,barrier⟩ := exterior_power_cut degree (by omega) jm even cp b M
  have dd : 2<(m:ℝ) := by exact_mod_cast (show 2 < m by omega)
  refine ⟨c,cp',?_⟩
  filter_upwards [eventually_ge_atTop K₀,eventually_gt_atTop (0:ℝ),
    eventually_tail_dominates_height cp' (by linarith only [dd] : 0<(m:ℝ)) A] with K base kp dominates
  intro η ep
  filter_upwards [uniform_inward_strip zero degree cp even gm jm b M A σ side D ep,eventually_ge_atTop K] with R strip wide
  intro w hw z hz
  dsimp only
  intro S hs
  obtain ⟨y,G,axis,physical,nn,loss⟩ := strip w hw z hz S hs
  have height := (le_abs_self _).trans hs
  have cap : y R≤A := by linarith only [nn,height]
  have tail := (G.mono (Icc_subset_Icc_left (b := R) kp.le)).tail_loss (by norm_num) cp' dd kp wide dominates
    (fun x hx => by rw [Real.rpow_natCast]; exact (barrier x (base.trans hx.1) σ side).2 R hx.2 w hw) cap
  exact ⟨y,G.mono (Icc_subset_Icc_right wide),axis,fun t ht bound => physical t ht (bound.trans wide),
    by linarith only [nn,tail.1],by linarith only [loss,tail.2,inwardTailBound_nonneg (by norm_num : (0:ℝ)≤1) cp' dd (kp.le.trans wide)]⟩

theorem exterior_local_uniform {ι : Type*} {f : Filter ι} (P : ℝ[X]) (m j : ℕ) (c b M σ : ℝ)
    {R : ι → ℝ} {w : ι → ℝ×ℝ} (large : Tendsto R f atTop) (boxed : ∀ᶠ i in f, w i∈Icc (-M) M ×ˢ Icc (-M) M)
    (K : ℝ) : TendstoUniformlyOn (fun i x => (exterior P m j c b (R i) (w i).1 (w i).2).eval (σ*x))
      (fun x => P.eval (σ*x)) f (Icc 0 K) := by
  let diff := fun p : ℝ×((ℝ×ℝ)×ℝ) =>
    (p.2.1.1+p.2.1.2-b)*p.1^2*(σ*p.2.2)^(j+2)-p.2.1.1*p.1^4*(σ*p.2.2)^(j+4)-
      (c*(m:ℝ)/(m+2))*p.1^2*(σ*p.2.2)^(m+2)
  have cont : Continuous diff := by dsimp [diff]; fun_prop
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η ep
  have all : ∀ᶠ t : ℝ in 𝓝 0, ∀ q∈(Icc (-M) M ×ˢ Icc (-M) M) ×ˢ Icc 0 K, |diff (t,q)|<η := by
    apply ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro q _
    exact cont.abs.continuousAt.eventually_lt continuousAt_const (by simpa [diff] using ep)
  filter_upwards [(tendsto_inv_atTop_zero.comp large).eventually all,boxed] with i close hw x hx
  rw [Real.dist_eq,abs_sub_comm]
  apply lt_of_eq_of_lt _ (close (w i,x) ⟨hw,hx⟩)
  congr 1
  simp only [exterior,eval_add,eval_monomial,diff,Function.comp_apply,div_eq_mul_inv]
  ring

/-- Arbitrarily moving bounded true turn ordinates converge to the
specified real incoming intercept of the original focused polynomial.
The control functions need not converge. -/
theorem lower_hit_limit {ι : Type*} {f : Filter ι} {P : ℝ[X]} {m j : ℕ}
    (zero : P.eval 0=0) (degree : P.natDegree=m) (cp : 0<P.leadingCoeff) (even : Even m)
    (gm : 2 < m) (jm : j < m) (focus : |P.derivative.eval 0|<2) (b M σ : ℝ) (side : σ=1 ∨ σ= -1)
    {H : ℝ} (D : DescendingCuts (crest m P.leadingCoeff) H) {R z : ι → ℝ} {w : ι → ℝ×ℝ}
    (S : ∀ i, DescendingMark (exterior P m j P.leadingCoeff b (R i) (w i).1 (w i).2) 1 σ ((R i)^m*H) (R i*z i))
    (large : Tendsto R f atTop) (boxed : ∀ᶠ i in f, w i∈Icc (-M) M ×ˢ Icc (-M) M)
    (loc : ∀ᶠ i in f, z i∈Ioo D.left D.right) {a : ℝ} (height : Tendsto (fun i => (S i).flight.path (S i).time 1) f (𝓝 a)) :
    Tendsto (fun i => (S i).lower) f (𝓝 (incomingHit P 1 σ a)) := by
  have md : 4≤P.natDegree := by obtain ⟨k,eq⟩ := even; omega
  obtain ⟨y,G,_⟩ := incoming_physical zero focus md (degree ▸ even) cp side a
  rw [G.incomingHit_eq zero_le_one]
  let A := |a|+1
  have bounded := height.abs.eventually_lt_const (show |a|<A by dsimp [A]; linarith)
  obtain ⟨c,_,cut⟩ := uniform_inward_cut zero degree cp even gm jm b M A σ side D
  have dd : (2:ℝ) < m := by exact_mod_cast gm
  apply finite_hits_tendsto_incoming G zero_le_one height (inwardTailBound_tendsto dd 1 c)
    (fun k _ => exterior_local_uniform P m j _ b M σ large boxed k)
  filter_upwards [cut] with k avail
  intro η ep
  filter_upwards [large.eventually (avail η ep),boxed,loc,bounded] with i estimates hw hz hh
  obtain ⟨v,V,axis,_,nn,loss⟩ := estimates (w i) hw (z i) hz (S i) hh.le
  exact ⟨v,V,axis,nn,loss⟩

end ClassicalLienard.Cap
