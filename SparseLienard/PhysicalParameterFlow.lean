module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.FlightVariation

@[expose] public section

/-! Parameter dependence of an actual first half-flight under an affine
polynomial perturbation of the primitive. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target
open scoped Topology ContDiff
set_option maxHeartbeats 700000
attribute [local irreducible] field

theorem affine_field_smooth (P Q : ℝ[X]) (ε : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (field (P+C z.1*Q) ε) z.2) := by
  have value (U : ℝ[X]) : ContDiff ℝ ∞ (fun x : ℝ => U.eval x) := by simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) U ∞)
  have proj : ContDiff ℝ ∞ (fun z : ℝ × Plane => z.2 0) := by fun_prop
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (field (P+C z.1*Q) ε) z.2 0)
    simp only [field_x,eval_add,eval_mul,eval_C]
    exact (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × Plane => z.2 1)).sub (((value P).comp proj).add (contDiff_fst.mul ((value Q).comp proj)))
  · change ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (field (P+C z.1*Q) ε) z.2 1)
    simp only [field_y]; fun_prop

/-- Variation at a fixed physical clock, compared to the unique first
half-flight at each nearby coefficient. -/
structure AffineFlightVariation {P Q : ℝ[X]} {ε σ a h b : ℝ} (H : HalfFlight (field (P+C a*Q) ε) σ h b) where
  curve : ℝ × ℝ → Plane
  parameters : Set ℝ
  times : Set ℝ
  parameters_open : IsOpen parameters
  times_open : IsOpen times
  base : a∈parameters
  interval : Icc 0 H.time ⊆ times
  smooth : ContDiffOn ℝ ∞ curve (parameters ×ˢ times)
  reference : ∀ t∈Icc 0 H.time, curve (a,t)=H.path t
  agrees : ∀ p∈parameters, ∀ {b'} (F : HalfFlight (field (P+C p*Q) ε) σ h b'), ∀ t∈Icc 0 F.time,
    t∈times → curve (p,t)=F.path t
  solves : ∀ t∈times, HasDerivAt (fun s => curve (a,s)) (σ • fieldValue (field (P+C a*Q) ε) (curve (a,t))) t
  initial : deriv (fun p => curve (p,0)) a=0
  variation : ∀ t∈times,
    let V := fun z => σ • fieldValue (field (P+C a*Q) ε) z
    let Z := fun s => deriv (fun p => curve (p,s)) a
    HasDerivAt Z (fderiv ℝ V (curve (a,t)) (Z t)+ ![-σ*Q.eval (curve (a,t) 0),0]) t

private theorem affine_force (P Q : ℝ[X]) (ε σ p : ℝ) (z : Plane) :
    fderiv ℝ (fun s : ℝ => σ • fieldValue (field (P+C s*Q) ε) z) p 1= ![-σ*Q.eval (z 0),0] := by
  have d : HasDerivAt (fun s : ℝ => σ • fieldValue (field (P+C s*Q) ε) z) ![-σ*Q.eval (z 0),0] p := by
    apply hasDerivAt_pi.mpr
    intro i; fin_cases i
    · change HasDerivAt (fun s : ℝ => σ*fieldValue (field (P+C s*Q) ε) z 0) (-σ*Q.eval (z 0)) p
      simp only [field_x,eval_add,eval_mul,eval_C]
      convert! (((hasDerivAt_id p).mul_const (Q.eval (z 0))).const_add (P.eval (z 0)) |>.const_sub (z 1)).const_mul σ using 1
      simp
    · change HasDerivAt (fun s : ℝ => σ*fieldValue (field (P+C s*Q) ε) z 1) 0 p
      simp only [field_y]; exact hasDerivAt_const p _
  exact d.deriv

theorem HalfFlight.affineVariation {P Q : ℝ[X]} {ε σ a h b : ℝ}
    (H : HalfFlight (field (P+C a*Q) ε) σ h b) : Nonempty (AffineFlightVariation H) := by
  let V := fun (p : ℝ) (z : Plane) => σ • fieldValue (field (P+C p*Q) ε) z
  have sm : ContDiff ℝ ∞ (fun v : ℝ × Plane => V v.1 v.2) := (affine_field_smooth P Q ε).const_smul σ
  let I := Icc 0 H.time
  have at0 : (0:ℝ)∈I := left_mem_Icc.mpr H.time_pos.le
  obtain ⟨δ,W,Φ,hδ,hW,base,_,flowSmooth,init,_,ode,agree,unique,_,parameter,_⟩ :=
    Hilbert16.smoothODEDependence univ (fun p (_ : ℝ) z => V p z) isOpen_univ
      (sm.comp (contDiff_fst.prodMk contDiff_snd.snd)).contDiffOn 0 H.time 0 a H.path H.time_pos.le at0
      H.solves.continuousOn (fun t ht => (H.solves t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ => mem_univ _)
  let J := Ioo (0-δ) (H.time+δ)
  let B := (fun ps : ℝ × ℝ => (ps.1,ps.2,axis h)) ⁻¹' W
  have bo : IsOpen B := hW.preimage (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have ba : (a,0)∈B := by change (a,0,axis h)∈W; rwa [← H.start]
  obtain ⟨_,all⟩ := parameter B (fun _ _ => axis h) bo contDiffOn_const (fun _ hz => hz)
  obtain ⟨start,dz⟩ := (all (a,0) ba).1 1
  let pars := (fun p : ℝ => ((p,0):ℝ × ℝ)) ⁻¹' B
  let curve := fun z : ℝ × ℝ => Φ (z.1,0,axis h) z.2
  have parsOpen : IsOpen pars := bo.preimage (continuous_id.prodMk continuous_const)
  have ii : I ⊆ J := fun t ht => ⟨by linarith only [hδ,ht.1],by linarith only [hδ,ht.2]⟩
  refine ⟨⟨curve,pars,J,parsOpen,isOpen_Ioo,ba,ii,?_,?_,?_,?_,?_,?_⟩⟩
  · exact flowSmooth.comp ((contDiff_fst.prodMk (contDiff_const.prodMk contDiff_const)).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨hz.1,hz.2⟩)
  · intro t ht; simpa only [curve,H.start] using agree t ht
  · intro p hp b' F t ht tj
    exact (unique (p,0,axis h) hp (Icc 0 F.time) ordConnected_Icc (left_mem_Icc.mpr F.time_pos.le) F.path F.solves.continuousOn
      (fun s hs => (F.solves s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs))
      (fun _ _ => mem_univ _) F.start t ⟨ht,tj⟩).symm
  · exact ode (a,0,axis h) ba
  · change fderiv ℝ (fun p => Φ (p,0,axis h) 0) a 1=0
    exact start.trans (hasDerivAt_const a (axis h)).deriv
  · intro t ht
    simpa only [curve,V,deriv,affine_force] using dz t ht

end SparseLienard
