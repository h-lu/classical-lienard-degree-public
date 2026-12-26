module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Floquet

public section

noncomputable section
namespace SparseLienard
open Set Filter Hilbert16Target
open scoped Topology ContDiff

/-- Local C¹ lower hits in both parameters and launch height. A single
physical reference half-flight and horizontal transversality suffice. -/
theorem continue_half {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (X : A → PolynomialVectorField)
    (smooth : ContDiff ℝ ∞ (fun z : A × Plane => fieldValue (X z.1) z.2))
    {p : A} {σ h b : ℝ} (H : HalfFlight (X p) σ h b) (hs : σ ≠ 0)
    (dep : fieldValue (X p) (axis h) 0 ≠ 0) (arr : fieldValue (X p) (axis b) 0 ≠ 0) :
    ∃ B τ : A × ℝ → ℝ, B (p,h) = b ∧ τ (p,h) = H.time ∧
      ContDiffAt ℝ 1 B (p,h) ∧ ContDiffAt ℝ 1 τ (p,h) ∧
      ∀ᶠ q in 𝓝 (p,h), ∃ r : HalfFlight (X q.1) σ q.2 (B q), r.time = τ q := by
  let S : Set Plane := (fun z : Plane => z 0) ⁻¹' {0}
  let height : Plane → ℝ := fun z => z 0
  have closed : IsClosed S := isClosed_singleton.preimage (continuous_apply 0)
  have fd (z w : Plane) : fderiv ℝ height z w = w 0 :=
    DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt.fderiv w
  have avoid (t : ℝ) (ht : t ∈ Ioo 0 H.time) : H.path t ∉ closure S := by
    rw [closed.closure_eq]
    intro hit
    change H.path t 0 = 0 at hit
    have := H.side t ht
    simp [hit] at this
  obtain ⟨U,e,φ,τ,op,base,he,tref,sm,st,sb,agree,data⟩ :=
    QuarticCompanion.exists_firstReturn_of_reference_solution
      (fun a z => σ • fieldValue (X a) z) (smooth.const_smul σ)
      axis S height (contDiff_apply ℝ _ 0) (fun _ hx => hx) p h
      (smooth_axis.of_le (by simp)).contDiffAt H.time H.time_pos H.path H.solves.continuousOn
      (fun t ht => (H.solves t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      H.start (.of_forall fun _ => rfl) (H.finish ▸ rfl)
      (.of_forall fun _ eq => eq)
      (by rw [fd,H.start]; exact mul_ne_zero hs dep)
      (by rw [fd,H.finish]; exact mul_ne_zero hs arr) avoid
  let B := fun q => φ (q,τ q) 1
  have endAt : φ ((p,h),τ (p,h)) = axis b := by
    rw [tref,agree _ ⟨H.time_pos.le,le_rfl⟩,H.finish]
  have b0 : B (p,h) = b := congrFun endAt 1
  have sb' : ContDiffAt ℝ 1 B (p,h) :=
    (contDiff_apply ℝ _ 1).contDiffAt.comp _ (sb.contDiffAt (op.mem_nhds base))
  have st' := st.contDiffAt (op.mem_nhds base)
  let m := H.time/2
  have hm : m ∈ Ioo 0 H.time := ⟨half_pos H.time_pos,half_lt_self H.time_pos⟩
  have mid : ContDiffAt ℝ 1 (fun q => φ (q,m)) (p,h) := by
    exact (sm.contDiffAt ((op.prod isOpen_Ioo).mem_nhds
      (show ((p,h),m) ∈ U ×ˢ Ioo (-e) (H.time+e) from ⟨base,by linarith [hm.1],by linarith [hm.2]⟩))).comp (p,h) (contDiffAt_id.prodMk contDiffAt_const)
  have midpos : 0 < σ * φ ((p,h),m) 0 := by
    rw [agree m ⟨hm.1.le,hm.2.le⟩]
    exact H.side m hm
  have mcont : ContinuousAt (fun q => σ * φ (q,m) 0) (p,h) :=
    continuousAt_const.mul ((continuous_apply 0).continuousAt.comp mid.continuousAt)
  have tnear := st'.continuousAt.eventually (Ioi_mem_nhds (tref ▸ hm.2 : m < τ (p,h)))
  refine ⟨B,τ,b0,tref,sb',st',?_⟩
  filter_upwards [op.mem_nhds base,tnear,mcont.eventually (Ioi_mem_nhds midpos),
    sb'.continuousAt.eventually (Iio_mem_nhds (b0 ▸ H.lower_neg : B (p,h) < 0)),
    continuousAt_snd.eventually (Ioi_mem_nhds H.upper_pos)] with q hq tq mq neg pos
  obtain ⟨start,_,_,ode,first⟩ := data q hq
  have finish : φ (q,τ q) = axis (B q) := by
    ext i
    fin_cases i
    · exact first.returns
    · rfl
  refine ⟨⟨τ q, (fun t => φ (q,t)),first.positive,pos,neg,start,finish,ode,?_⟩,rfl⟩
  intro t ht
  let f := fun t => σ * φ (q,t) 0
  have hf : ContinuousOn f (Ioo 0 (τ q)) := continuousOn_const.mul
    ((continuous_apply 0).comp_continuousOn (ode.continuousOn.mono Ioo_subset_Icc_self))
  by_contra! nonpos
  obtain ⟨u,hu,zero⟩ := isPreconnected_Ioo.intermediate_value₂ ht ⟨hm.1,tq⟩ hf
    (continuousOn_const (c := (0 : ℝ))) nonpos (le_of_lt mq)
  exact first.avoids u hu ((mul_eq_zero.mp zero).resolve_left hs)

end SparseLienard
