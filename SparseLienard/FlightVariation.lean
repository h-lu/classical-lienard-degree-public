module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.FiniteGap
public import SparseLienard.PhysicalMultiplier

@[expose] public section

/-! The physical variational equation for a change of upper launch.
The determinant argument follows the planar Liouville proof in
Hilbert16.ReturnMultiplierIdentity (see vendor/PROVENANCE.md), here on an open leg. -/

noncomputable section
namespace SparseLienard
open Set Filter Hilbert16Target
open scoped Topology ContDiff

theorem oriented_jacobian (P : Polynomial ℝ) (ε σ : ℝ) (z w : Plane) :
    let V := fun p => σ • fieldValue (field P ε) p
    fderiv ℝ V z w = ![σ*(w 1-P.derivative.eval (z 0)*w 0),-σ*ε*w 0] := by
  let V := fun p => σ • fieldValue (field P ε) p
  have sm := (Hilbert16.polynomialJacobian (field P ε)).1.const_smul σ
  let line := fun t : ℝ => z+t • w
  have dl : HasDerivAt line w 0 := by simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add z
  have at0 : line 0 = z := by simp [line]
  have dv : HasDerivAt (fun t => V (line t)) (fderiv ℝ V z w) 0 := by
    simpa only [at0,Function.comp_def] using (sm.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := line) 0 dl
  ext i; fin_cases i
  · have dp := (P.hasDerivAt ((line 0) 0)).comp (h := fun t => line t 0) 0 (hasDerivAt_pi.mp dl 0)
    have raw := ((hasDerivAt_pi.mp dl 1).sub dp).const_mul σ
    have first := hasDerivAt_pi.mp dv 0
    simp only [V,Pi.smul_apply,smul_eq_mul,field_x] at first
    simpa [at0] using first.unique raw
  · have raw := ((hasDerivAt_pi.mp dl 0).const_mul (-ε)).const_mul σ
    have second := hasDerivAt_pi.mp dv 1
    simp only [V,Pi.smul_apply,smul_eq_mul,field_y] at second
    change _ = -σ*ε*w 0
    exact (second.unique raw).trans (by ring)

def det2 (v w : Plane) : ℝ := v 0*w 1-v 1*w 0

/-- Smooth physical-time family launched from the axis. Its launch
variation and the flow velocity transport their determinant by the
exponential of the actual divergence integral on every subarc. -/
structure LaunchVariation {P : Polynomial ℝ} {ε σ h b : ℝ} (H : HalfFlight (field P ε) σ h b) where
  curve : ℝ × ℝ → Plane
  timeSet : Set ℝ
  launchSet : Set ℝ
  time_open : IsOpen timeSet
  launch_open : IsOpen launchSet
  times : Icc 0 H.time ⊆ timeSet
  base : h ∈ launchSet
  smooth : ContDiffOn ℝ ∞ curve (launchSet ×ˢ timeSet)
  initial : ∀ a ∈ launchSet, curve (a,0) = axis a
  solves : ∀ a ∈ launchSet, ∀ t ∈ timeSet, HasDerivAt (fun s => curve (a,s))
    (σ • fieldValue (field P ε) (curve (a,t))) t
  agrees : ∀ t ∈ Icc 0 H.time, curve (h,t) = H.path t
  agrees_other : ∀ a ∈ launchSet, ∀ {c} (G : HalfFlight (field P ε) σ a c),
    ∀ t ∈ Icc 0 G.time, t ∈ timeSet → curve (a,t) = G.path t
  transport : ∀ t ∈ Icc 0 H.time,
    det2 (σ • fieldValue (field P ε) (H.path t)) (deriv (fun a => curve (a,t)) h) =
      σ*(h-P.eval 0)*Real.exp (∫ s in (0:ℝ)..t, -σ*P.derivative.eval (H.path s 0))

theorem HalfFlight.launchVariation {P : Polynomial ℝ} {ε σ h b : ℝ}
    (H : HalfFlight (field P ε) σ h b) : Nonempty (LaunchVariation H) := by
  let V := fun z => σ • fieldValue (field P ε) z
  have sm : ContDiff ℝ ∞ V := (Hilbert16.polynomialJacobian (field P ε)).1.const_smul σ
  let I := Icc 0 H.time
  have at0 : (0:ℝ) ∈ I := left_mem_Icc.mpr H.time_pos.le
  obtain ⟨δ,W,Φ,hδ,hW,base,_,flowSmooth,init,_,ode,agree,unique,Jdata,_⟩ :=
    Hilbert16.smoothODEDependence univ (fun (_ : ℝ) (_ : ℝ) z => V z) isOpen_univ
      (sm.comp contDiff_snd.snd).contDiffOn 0 H.time 0 0 H.path H.time_pos.le at0 H.solves.continuousOn
      (fun t ht => (H.solves t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ => mem_univ _)
  let times := Ioo (0-δ) (H.time+δ)
  let data := fun a : ℝ => ((0:ℝ),(0:ℝ),axis a)
  let B := data ⁻¹' W
  have ds : ContDiff ℝ ∞ data := contDiff_const.prodMk (contDiff_const.prodMk smooth_axis)
  have op : IsOpen B := hW.preimage ds.continuous
  have bh : h ∈ B := by change ((0:ℝ),(0:ℝ),axis h) ∈ W; rwa [← H.start]
  have ii : I ⊆ times := fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let curve := fun z : ℝ × ℝ => Φ (data z.1) z.2
  have smooth : ContDiffOn ℝ ∞ curve (B ×ˢ times) :=
    flowSmooth.comp ((ds.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hz => ⟨hz.1,hz.2⟩)
  have ref (t : ℝ) (ht : t ∈ I) : curve (h,t) = H.path t := by
    simpa only [curve,data,H.start] using agree t ht
  refine ⟨⟨curve,times,B,isOpen_Ioo,op,ii,bh,smooth,fun a ha => init (data a) ha,
    fun a ha t ht => ode (data a) ha t ht,ref,?_,?_⟩⟩
  · intro a ha c G t ht tj
    have equal := unique (data a) ha (Icc 0 G.time) ordConnected_Icc (left_mem_Icc.mpr G.time_pos.le)
      G.path G.solves.continuousOn (fun s hs => (G.solves s (interior_subset hs)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hs)) (fun _ _ => mem_univ _) G.start t ⟨ht,tj⟩
    exact equal.symm
  let e : Plane := ![0,1]
  have de : HasDerivAt axis e h := by
    apply hasDerivAt_pi.mpr; intro i; fin_cases i
    · exact hasDerivAt_const h 0
    · exact hasDerivAt_id h
  let γ := Φ (data h)
  let v := fun t => V (γ t)
  let J := fun t => fderiv ℝ (fun z : Plane => Φ ((0:ℝ),(0:ℝ),z) t) (axis h)
  let w := fun t => J t e
  obtain ⟨J0,J'⟩ := Jdata (data h) bh
  have wf (t : ℝ) (ht : t ∈ times) : deriv (fun a => curve (a,t)) h = w t := by
    have m := flowSmooth.contDiffAt ((hW.prod isOpen_Ioo).mem_nhds (show (data h,t) ∈ W ×ˢ times from ⟨bh,ht⟩))
    have dz : DifferentiableAt ℝ (fun z : Plane => Φ ((0:ℝ),(0:ℝ),z) t) (axis h) := by
      exact (m.comp (axis h) ((contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)).prodMk
        contDiffAt_const)).differentiableAt (by simp)
    exact (dz.hasFDerivAt.comp_hasDerivAt h de).deriv
  have vd (t : ℝ) (ht : t ∈ times) : HasDerivAt v (fderiv ℝ V (γ t) (v t)) t :=
    (sm.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (ode (data h) bh t ht)
  have wd (t : ℝ) (ht : t ∈ times) : HasDerivAt w (fderiv ℝ V (γ t) (w t)) t := by
    simpa only [w,J,γ,V,ContinuousLinearMap.comp_apply,ContinuousLinearMap.map_zero,add_zero] using
      (J' t ht).clm_apply (hasDerivAt_const t e)
  let d := fun t => det2 (v t) (w t)
  let a := fun t => -σ*P.derivative.eval (γ t 0)
  have dd (t : ℝ) (ht : t ∈ times) : HasDerivAt d (a t*d t) t := by
    have v' := vd t ht
    have w' := wd t ht
    have j (u : Plane) : fderiv ℝ V (γ t) u = _ := oriented_jacobian P ε σ (γ t) u
    rw [j] at v' w'
    convert! ((hasDerivAt_pi.mp v' 0).mul (hasDerivAt_pi.mp w' 1)).sub
      ((hasDerivAt_pi.mp v' 1).mul (hasDerivAt_pi.mp w' 0)) using 1
    simp [a,d,det2]; ring
  have dc : ContinuousOn d I := fun t ht => (dd t (ii ht)).continuousAt.continuousWithinAt
  have γc : ContinuousOn γ I := fun t ht => (ode (data h) bh t (ii ht)).continuousAt.continuousWithinAt
  have ac : ContinuousOn a I := continuousOn_const.mul (P.derivative.continuous.comp_continuousOn
    ((continuous_apply 0).comp_continuousOn γc))
  have initial : d 0 = σ*(h-P.eval 0) := by
    have m : J 0 = ContinuousLinearMap.id ℝ Plane := J0
    have initial : γ 0 = axis h := init (data h) bh
    simp [d,det2,v,w,m,initial,e,V]
  intro t ht
  have sub : Icc 0 t ⊆ I := Icc_subset_Icc_right ht.2
  have diff := linear_transport ht.1 (dc.mono sub) (ac.mono sub)
    (fun s hs => dd s (ii (sub ⟨hs.1.le,hs.2.le⟩)))
  have integr : (∫ s in (0:ℝ)..t, a s) = ∫ s in (0:ℝ)..t, -σ*P.derivative.eval (H.path s 0) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hs; change -σ*P.derivative.eval (curve (h,s) 0) = _
    rw [ref s (sub hs)]
  rw [wf t (ii ht),← ref t ht]
  exact diff.trans (by rw [initial,integr])

end SparseLienard
