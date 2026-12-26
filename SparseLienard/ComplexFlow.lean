module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import Paper.Analysis.SmoothODEDependence

public section

/-! Complex linearity of the finite-time solution operator follows from
uniqueness of its real variational equation along the trajectory. The real
flow and variation are supplied by Hilbert16.smoothODEDependence from the
pinned Hilbert 16 library (see vendor/PROVENANCE.md). -/

noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal

namespace SparseLienard
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem linear_variation_unique {A : ℝ → E →L[ℝ] E} {v w : ℝ → E}
    (ac : ContinuousOn A (Icc 0 1))
    (dv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (A t (v t)) t)
    (dw : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt w (A t (w t)) t)
    (start : v 0=w 0) : v 1=w 1 := by
  obtain ⟨M,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn ac
  let K : ℝ≥0 := Real.toNNReal M
  have basis (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      LipschitzOnWith K (A t) univ := by
    apply (A t).lipschitzWith.lipschitzOnWith.weaken
    exact_mod_cast (bound t ⟨ht.1,ht.2.le⟩).trans (le_max_left M 0)
  apply ODE_solution_unique_of_mem_Icc_right (v := fun t x => A t x)
    (s := fun _ => univ) basis (fun t ht => (dv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dv t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun t ht => (dw t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dw t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) (fun _ _ => mem_univ _) start
  exact right_mem_Icc.mpr zero_le_one

omit [FiniteDimensional ℝ E] in
private theorem complexC1_of_real {U : Set E} {f : E → E} (op : IsOpen U)
    (sm : ContDiffOn ℝ ∞ f U) (hol : ∀ x ∈ U, DifferentiableAt ℂ f x) :
    ContDiffOn ℂ 1 f U := by
  rw [show (1 : ℕ∞ω) = 0+1 from rfl,contDiffOn_succ_iff_fderiv_of_isOpen op]
  refine ⟨fun x hx => (hol x hx).differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  have realC := sm.continuousOn_fderiv_of_isOpen op (by simp)
  intro x hx
  rw [(ContinuousLinearMap.isEmbedding_restrictScalars ℝ).continuousWithinAt_iff]
  exact (realC x hx).congr (fun y hy => ((hol y hy).fderiv_restrictScalars ℝ).symm)
    ((hol x hx).fderiv_restrictScalars ℝ).symm

/-- A time-one operator near a compact real-time trajectory of a holomorphic
field is complex differentiable in its initial point. The endpoint identity
quantifies over actual comparison solutions on the entire closed interval. -/
theorem complex_flow_endpoint (V : E → E) (smooth : ContDiff ℝ ∞ V)
    (hol : Differentiable ℂ V) (γ : ℝ → E) (cont : ContinuousOn γ (Icc 0 1))
    (ode : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt γ (V (γ t)) t) :
    ∃ (U : Set E) (endpoint : E → E), IsOpen U ∧ γ 0 ∈ U ∧ ContDiffOn ℝ ∞ endpoint U ∧
      ContDiffOn ℂ 1 endpoint U ∧
      ∀ x ∈ U, ∀ η : ℝ → E, ContinuousOn η (Icc 0 1) →
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt η (V (η t)) t) → η 0=x → endpoint x=η 1 := by
  have i0 : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  obtain ⟨δ,W,Φ,hδ,hW,base,_,flowSmooth,_,_,solve,_,uniq,jac,_⟩ :=
    Hilbert16.smoothODEDependence univ (fun (_ : ℝ) (_ : ℝ) z => V z) isOpen_univ
      (smooth.comp contDiff_snd.snd).contDiffOn 0 1 0 0 γ zero_le_one i0 cont ode
      (fun _ _ => mem_univ _)
  let data := fun x : E => ((0:ℝ),(0:ℝ),x)
  let U := data ⁻¹' W
  let J := Ioo (0-δ) (1+δ)
  let endpoint := fun x : E => Φ (data x) 1
  have inc : Icc 0 1 ⊆ J := fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have i1 := inc (right_mem_Icc.mpr zero_le_one)
  have ds : ContDiff ℝ ∞ data := contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have op : IsOpen U := hW.preimage ds.continuous
  have sm : ContDiffOn ℝ ∞ endpoint U := flowSmooth.comp (ds.prodMk contDiff_const).contDiffOn
    (fun _ hx => ⟨hx,i1⟩)
  refine ⟨U,endpoint,op,base,sm,complexC1_of_real op sm ?_,?_⟩
  · intro x hx
    let sol := Φ (data x)
    let D := fun t => fderiv ℝ (fun y : E => Φ (data y) t) x
    let A := fun t => fderiv ℝ V (sol t)
    obtain ⟨D0,D'⟩ := jac (data x) hx
    have sc : ContinuousOn sol (Icc 0 1) := fun t ht =>
      (solve (data x) hx t (inc ht)).continuousAt.continuousWithinAt
    have ac : ContinuousOn A (Icc 0 1) := (smooth.continuous_fderiv (by simp)).comp_continuousOn sc
    have direction (u : E) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        HasDerivAt (fun s => D s u) (A t (D t u)) t := by
      simpa only [D,A,sol,ContinuousLinearMap.comp_apply,ContinuousLinearMap.map_zero,add_zero] using
        (D' t (inc ht)).clm_apply (hasDerivAt_const t u)
    have commutes (c : ℂ) (u : E) : D 1 (c • u) = c • D 1 u := by
      apply linear_variation_unique (A := A) (w := fun t => c • D t u) ac (direction (c • u))
      · intro t ht
        have linear : A t (c • D t u) = c • A t (D t u) := by
          simp [A,(hol (sol t)).fderiv_restrictScalars ℝ]
        rw [linear]
        exact (direction u t ht).const_smul c
      · have d0 : D 0 = ContinuousLinearMap.id ℝ E := D0
        simp [d0]
    let C : E →L[ℂ] E :=
      { toFun := D 1
        map_add' := (D 1).map_add
        map_smul' := commutes
        cont := (D 1).continuous }
    have dr := ((sm.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    exact (hasFDerivAt_of_restrictScalars ℝ (f' := C) dr rfl).differentiableAt
  · intro x hx η hc hode h0
    exact (uniq (data x) hx (Icc 0 1) ordConnected_Icc i0 η hc
      (fun t ht => hode t (by simpa only [interior_Icc] using ht))
      (fun _ _ => mem_univ _) h0 1 ⟨right_mem_Icc.mpr zero_le_one,i1⟩).symm

end SparseLienard
