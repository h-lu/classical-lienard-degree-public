module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ParametricLevel

public section

/-! Regular parameter selection for a scalar displacement. Local implicit
graphs rule out all tangential zeros simultaneously outside a null set
of parameters, even if the zero set has many components. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory
open scoped Topology

theorem null_critical_values (g : ℝ → ℝ) : volume (g '' {x | HasDerivAt g 0 x})=0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun _ => ContinuousLinearMap.toSpanSingleton ℝ (0:ℝ))
  · intro x hx
    exact (show HasDerivAt g 0 x from hx).hasFDerivAt.hasFDerivWithinAt
  · intro x hx; simp

private theorem graph_critical {f : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {x p : ℝ}
    (smooth : ContDiffAt ℝ 1 f (x,p)) (reg : deriv (fun v => f (x,v)) p≠0)
    (crit : deriv (fun v => f (v,p)) x=0) (onGraph : G x=p)
    (diff : DifferentiableAt ℝ G x) (zeros : (fun v => f (v,G v)) =ᶠ[𝓝 x] fun _ => 0) : HasDerivAt G 0 x := by
  let L := fderiv ℝ f (x,p)
  have d := (smooth.differentiableAt one_ne_zero).hasFDerivAt
  have dx : deriv (fun v => f (v,p)) x=L (1,0) :=
    (d.comp_hasDerivAt (f := fun v : ℝ => (v,p)) x ((hasDerivAt_id x).prodMk (hasDerivAt_const x p))).deriv
  have dp : deriv (fun v => f (x,v)) p=L (0,1) :=
    (d.comp_hasDerivAt (f := fun v : ℝ => (x,v)) p ((hasDerivAt_const p x).prodMk (hasDerivAt_id p))).deriv
  have dg : HasFDerivAt f L (x,G x) := by rwa [onGraph]
  have along := dg.comp_hasDerivAt (f := fun v : ℝ => (v,G v)) x ((hasDerivAt_id x).prodMk diff.hasDerivAt)
  have eq : L (1,deriv G x)=0 := along.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq zeros)
  have split : ((1,deriv G x):ℝ × ℝ)=(1,0)+deriv G x • (0,1) := by ext <;> simp
  rw [split,map_add,map_smul,← dx,← dp,crit,zero_add,smul_eq_mul] at eq
  simpa only [(mul_eq_zero.mp eq).resolve_right reg] using diff.hasDerivAt

/-- Almost every parameter is regular at every zero in the selected
domain. Smoothness and parameter transversality are needed only at the
zeros, and the exceptional set is measured in the parameter line. -/
theorem exceptional_parameters_null (f : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ))
    (smooth : ∀ z∈D, f z=0 → ContDiffAt ℝ 1 f z)
    (parameter : ∀ z∈D, f z=0 → deriv (fun p => f (z.1,p)) z.2≠0) :
    volume {p | ∃ x, (x,p)∈D ∧ f (x,p)=0 ∧ deriv (fun y => f (y,p)) x=0}=0 := by
  let Z := {z : ℝ × ℝ | z∈D ∧ f z=0 ∧ deriv (fun y => f (y,z.2)) z.1=0}
  have localGraph (z : Z) : ∃ N : Set (ℝ × ℝ), IsOpen N ∧ z.val∈N ∧
      ∃ G : ℝ → ℝ, ∀ w∈Z ∩ N, w.2∈G '' {x | HasDerivAt G 0 x} := by
    obtain ⟨⟨x,p⟩,dom,zero,crit⟩ := z
    have sm := smooth _ dom zero
    have dr := sm.comp p (contDiffAt_const.prodMk (contDiffAt_id (x := p)))
    obtain ⟨G,Gp,Gsm,hit,iffG⟩ := regular_scalar_level_at sm zero (dr.differentiableAt one_ne_zero).hasDerivAt
      (parameter _ dom zero)
    obtain ⟨U,subU,opU,inU⟩ := mem_nhds_iff.mp ((Gsm.eventually (by decide)).and hit)
    obtain ⟨V,subV,opV,inV⟩ := mem_nhds_iff.mp iffG
    refine ⟨(U ×ˢ univ) ∩ V,(opU.prod isOpen_univ).inter opV,⟨⟨inU,mem_univ _⟩,inV⟩,G,?_⟩
    intro w hw
    obtain ⟨mem,fw,critw⟩ := hw.1
    obtain ⟨⟨u,_⟩,v⟩ := hw.2
    have equal := (subV v).mp fw
    have near : (fun t => f (t,G t)) =ᶠ[𝓝 w.1] fun _ => 0 :=
      Filter.mem_of_superset (opU.mem_nhds u) (fun t ht => (subU ht).2)
    exact ⟨w.1,graph_critical (smooth w mem fw) (parameter w mem fw) critw equal
      ((subU u).1.differentiableAt one_ne_zero) near,equal⟩
  choose N op mem G localImage using localGraph
  obtain ⟨I,count,cover⟩ := TopologicalSpace.isOpen_iUnion_countable N op
  apply measure_mono_null (t := ⋃ i ∈ I, G i '' {x | HasDerivAt (G i) 0 x}) _ ((measure_biUnion_null_iff count).mpr
    (fun i _ => null_critical_values (G i)))
  rintro p ⟨x,dom,zero,crit⟩
  let z : Z := ⟨(x,p),dom,zero,crit⟩
  have bz : z.val∈⋃ i, N i := mem_iUnion.mpr ⟨z,mem z⟩
  rw [← cover] at bz
  obtain ⟨i,inI,here⟩ := mem_iUnion₂.mp bz
  exact mem_iUnion₂.mpr ⟨i,inI,localImage i z.val ⟨z.property,here⟩⟩

end SparseLienard
