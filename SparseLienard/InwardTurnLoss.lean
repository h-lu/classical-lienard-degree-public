module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.InwardTail
public import SparseLienard.SuffixEnvelope
public import SparseLienard.ScalarIntervalBounds

public section

/-! The finite-cut inward ordinate loss from a true descending turn.
The terminal layer includes its singular turning endpoint. -/
noncomputable section
namespace SparseLienard
open Set Polynomial MeasureTheory
attribute [local irreducible] field

/-- The regular portion of the loss is bounded by an integral on the
profile alone, with the turning height held fixed in the denominator. -/
theorem InwardGraphOn.loss_to_height {q y : ℝ → ℝ} {ε a b h : ℝ}
    (G : InwardGraphOn q ε (Icc a b) y) (en : 0≤ε) (ap : 0≤a) (ab : a≤b)
    (qc : ContinuousOn q (Icc a b)) (end_le : y b≤h) (gap : ∀ x∈Icc a b, h<q x) :
    y b-y a≤∫ x in a..b, ε*x/(q x-h) := by
  let f := fun x => ε*x/(q x-h)
  have cont : ContinuousOn f (Icc a b) := (continuousOn_const.mul continuousOn_id).div (qc.sub continuousOn_const)
    (fun x hx => (sub_pos.mpr (gap x hx)).ne')
  obtain ⟨J,jc,jet⟩ := interval_primitive ab cont
  have grow := G.monotoneOn en ap
  have val := interval_increment_nonneg (f := fun x => J x-y x) ab (jc.continuousOn.sub G.continuous)
    (fun x hx => (jet x ⟨hx.1.le,hx.2.le⟩).sub (G.equation x (by rwa [interior_Icc])))
    (fun x hx => by
      have loc : x∈Icc a b := ⟨hx.1.le,hx.2.le⟩
      have bound := (grow loc (right_mem_Icc.mpr ab) hx.2.le).trans end_le
      apply sub_nonneg.mpr
      exact div_le_div_of_nonneg_left (mul_nonneg en (ap.trans hx.1.le)) (sub_pos.mpr (gap x loc))
        (sub_le_sub_left bound (q x)))
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := J) ab jc.continuousOn
    (fun x hx => jet x ⟨hx.1.le,hx.2.le⟩) (cont.intervalIntegrable_of_Icc ab)
  change _≤∫ x in a..b, f x
  rw [eq]; linarith only [val]

/-- The physical inward leg on [0,b] ends at its actual lower axis hit
and obeys the printed two-piece estimate on every inner cut a. -/
theorem HalfFlight.inward_turn_loss {P : ℝ[X]} {ε σ k v τ a b : ℝ}
    (F : HalfFlight (field P ε) σ k v) (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (tm : τ∈Ioo 0 F.time) (turn : F.path τ 1=P.eval (F.path τ 0)) (ap : 0≤a) (ab : a≤b)
    (before : b<σ*F.path τ 0)
    (regular : ∀ x∈Icc a b, F.path τ 1<P.eval (σ*x))
    (terminal : ∀ x∈Icc b (σ*F.path τ 0), F.path τ 1≤P.eval (σ*x)) :
    ∃ y : ℝ → ℝ, InwardGraphOn (fun x => P.eval (σ*x)) ε (Icc 0 b) y ∧ y 0=v ∧
      (∀ t∈Icc τ F.time, σ*F.path t 0≤b → y (σ*F.path t 0)=F.path t 1) ∧
      0≤F.path τ 1-y a ∧ F.path τ 1-y a≤
        Real.sqrt (ε*((σ*F.path τ 0)^2-b^2))+(∫ x in a..b, ε*x/(P.eval (σ*x)-F.path τ 1)) := by
  obtain ⟨y,G,axis,physical⟩ := F.inward_graph ep unit zero tm turn before
  have radial : ContinuousOn (fun t => σ*F.path t 0) (Icc τ F.time) :=
    continuousOn_const.mul ((continuous_apply 0).comp_continuousOn
      (F.solves.continuousOn.mono (Icc_subset_Icc_left tm.1.le)))
  have endR : σ*F.path F.time 0=0 := by simp [F.finish]
  obtain ⟨t,ht,rad⟩ := intermediate_value_Icc' tm.2.le radial
    (show b∈Icc (σ*F.path F.time 0) (σ*F.path τ 0) from ⟨endR ▸ ap.trans ab,before.le⟩)
  change σ*F.path t 0=b at rad
  have atB : y b=F.path t 1 := rad ▸ physical t ht rad.le
  obtain ⟨x,hx,least,_,bound⟩ := F.inward_suffix ep unit zero tm turn ht
  dsimp only at hx least bound
  rw [rad] at hx least bound
  have tv : P.eval (σ*(σ*F.path τ 0))=F.path τ 1 := by rw [← mul_assoc,unit,one_mul,← turn]
  have val := le_antisymm ((least _ (right_mem_Icc.mpr before.le)).trans_eq tv) (terminal x hx)
  rw [val,← atB] at bound
  have edge := Real.le_sqrt_of_sq_le bound
  have nonneg := (F.ordinate_strictAnti ep).antitoneOn ⟨tm.1.le,tm.2.le⟩ ⟨tm.1.le.trans ht.1,ht.2⟩ ht.1
  rw [← atB] at nonneg
  have sub := G.mono (Icc_subset_Icc_left (b := b) ap)
  have reg := sub.loss_to_height ep.le ap ab (P.continuous.comp (continuous_const.mul continuous_id)).continuousOn nonneg regular
  have inc := sub.monotoneOn ep.le ap (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  exact ⟨y,G,axis,physical,by linarith only [inc,nonneg],by linarith only [edge,reg]⟩

end SparseLienard
