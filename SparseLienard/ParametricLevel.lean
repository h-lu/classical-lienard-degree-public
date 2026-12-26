module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MovingArc

public section

/-! Continuation of a regular real level in a smooth parameter family. -/
noncomputable section
namespace SparseLienard
open Set Filter
open scoped Topology

theorem regular_scalar_level_at {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {f : A × ℝ → ℝ} {a : A} {r v : ℝ} (sm : ContDiffAt ℝ 1 f (a,r)) (zero : f (a,r)=0)
    (dr : HasDerivAt (fun x => f (a,x)) v r) (nz : v≠0) :
    ∃ G : A → ℝ, G a=r ∧ ContDiffAt ℝ 1 G a ∧ (∀ᶠ z in 𝓝 a, f (z,G z)=0) ∧
      ∀ᶠ w in 𝓝 (a,r), f w=0 ↔ G w.1=w.2 := by
  let u := (a,r)
  let L := fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ A ℝ
  have slice : HasDerivAt (fun x => f (a,x)) (L 1) r :=
    (sm.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r a).prodMk (hasDerivAt_id r))
  have inv : L.IsInvertible := by
    let unit := Units.mk0 (L 1) (slice.unique dr ▸ nz)
    exact ⟨(ContinuousLinearEquiv.unitsEquivAut ℝ) unit,
      ContinuousLinearMap.ext_ring (by simp [unit,ContinuousLinearEquiv.unitsEquivAut])⟩
  let G := sm.implicitFunction one_ne_zero inv
  refine ⟨G,sm.implicitFunction_apply_self one_ne_zero inv,sm.contDiffAt_implicitFunction one_ne_zero inv,?_,?_⟩
  · exact (sm.eventually_apply_implicitFunction one_ne_zero inv).mono fun _ hz => hz.trans zero
  · filter_upwards [sm.eventually_apply_eq_iff_implicitFunction one_ne_zero inv] with w hw
    rwa [zero] at hw

theorem regular_scalar_level {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {f : A × ℝ → ℝ} {r v : ℝ} (sm : ContDiffAt ℝ 1 f (0,r)) (zero : f (0,r)=0)
    (dr : HasDerivAt (fun x => f (0,x)) v r) (nz : v≠0) :
    ∃ G : A → ℝ, G 0=r ∧ ContDiffAt ℝ 1 G 0 ∧ (∀ᶠ z in 𝓝 0, f (z,G z)=0) ∧
      ∀ᶠ w in 𝓝 ((0:A),r), f w=0 ↔ G w.1=w.2 :=
  regular_scalar_level_at sm zero dr nz

end SparseLienard
