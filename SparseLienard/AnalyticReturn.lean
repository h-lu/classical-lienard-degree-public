module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ComplexFlow
public import SparseLienard.PhysicalMultiplier

public section

/-! The transverse return of the literal polynomial field is real analytic.
Adjoining a constant complex clock makes the arrival time and the initial
height complex variables in one fixed-time solution operator. -/
noncomputable section
open Set Filter Hilbert16Target
open scoped Topology ContDiff
namespace SparseLienard

private abbrev ClockState := ℂ × ℂ × ℂ

private def clockField (P : Polynomial ℝ) (ε σ : ℝ) (z : ClockState) : ClockState :=
  (0,z.1*(σ:ℂ)*(z.2.2-(P.map Complex.ofRealHom).eval z.2.1),z.1*(σ:ℂ)*(-(ε:ℂ)*z.2.1))

private theorem clockField_smooth (P : Polynomial ℝ) (ε σ : ℝ) :
    ContDiff ℂ ∞ (clockField P ε σ) := by
  have polynomial (Q : Polynomial ℂ) : ContDiff ℂ ∞ (fun z => Q.eval z) := by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
    | monomial n c => simp only [Polynomial.eval_monomial]; fun_prop
  unfold clockField
  exact contDiff_const.prodMk (((contDiff_fst.mul contDiff_const).mul
    (contDiff_snd.snd.sub ((polynomial _).comp contDiff_snd.fst))).prodMk
    ((contDiff_fst.mul contDiff_const).mul (contDiff_const.mul contDiff_snd.fst)))

private def clockPath (T : ℝ) (φ : ℝ → Plane) (s : ℝ) : ClockState :=
  ((T:ℂ),((φ (T*s) 0:ℝ):ℂ),((φ (T*s) 1:ℝ):ℂ))

private theorem clockPath_solves {P : Polynomial ℝ} {ε σ T : ℝ} {φ : ℝ → Plane}
    (pos : 0<T) (cont : ContinuousOn φ (Icc 0 T))
    (solves : ∀ s ∈ Ioo 0 T, HasDerivAt φ (σ • fieldValue (field P ε) (φ s)) s) :
    ContinuousOn (clockPath T φ) (Icc 0 1) ∧
    ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (clockPath T φ) (clockField P ε σ (clockPath T φ s)) s := by
  let m := fun s : ℝ => T*s
  have mc : Continuous m := continuous_const.mul continuous_id
  have fc := cont.comp mc.continuousOn (s := Icc 0 1) (fun s hs =>
    ⟨mul_nonneg pos.le hs.1,(mul_le_mul_of_nonneg_left hs.2 pos.le).trans_eq (mul_one _)⟩)
  have coord (i : Fin 2) := Complex.continuous_ofReal.comp_continuousOn
    ((continuous_apply i).comp_continuousOn fc)
  refine ⟨continuousOn_const.prodMk ((coord 0).prodMk (coord 1)),?_⟩
  intro s hs
  have inside : m s ∈ Ioo 0 T := ⟨mul_pos pos hs.1,(mul_lt_mul_of_pos_left hs.2 pos).trans_eq (mul_one _)⟩
  have d := (solves (m s) inside).scomp s (by simpa [m] using (hasDerivAt_id s).const_mul T : HasDerivAt m T s)
  have coords (i : Fin 2) := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pi.mp d i)
  have ev (x : ℝ) : (P.map Complex.ofRealHom).eval (x:ℂ) = ((P.eval x:ℝ):ℂ) :=
    Polynomial.eval_map_apply Complex.ofRealHom x
  convert! (hasDerivAt_const s (T:ℂ)).prodMk ((coords 0).prodMk (coords 1)) using 1
  simp [clockPath,clockField,m,Complex.ofRealCLM_apply,ev,mul_assoc]

private def clockLaunch (z : ℂ × ℂ) : ClockState := (z.2,0,z.1)

/-- A complex germ in the two shooting variables. At real launches and real
positive durations in its domain it evaluates any actual solution segment. -/
private theorem shooting_germ {P : Polynomial ℝ} {ε σ h b : ℝ} (H : HalfFlight (field P ε) σ h b) :
    ∃ (U : Set (ℂ × ℂ)) (S : ℂ × ℂ → ClockState), IsOpen U ∧ ((h:ℂ),(H.time:ℂ)) ∈ U ∧
      ContDiffOn ℂ 1 S U ∧ ∀ {a t : ℝ}, ((a:ℂ),(t:ℂ)) ∈ U → 0<t →
        ∀ φ : ℝ → Plane, IsIntegralCurveOn φ (fun _ z => σ • fieldValue (field P ε) z) (Icc 0 t) →
        φ 0=axis a → S ((a:ℂ),(t:ℂ)) = ((t:ℂ),((φ t 0:ℝ):ℂ),((φ t 1:ℝ):ℂ)) := by
  let V := clockField P ε σ
  have smooth := clockField_smooth P ε σ
  have physical := clockPath_solves H.time_pos H.solves.continuousOn
    (fun s hs => (H.solves s ⟨hs.1.le,hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  obtain ⟨W,F,op,base,_,regular,agree⟩ := complex_flow_endpoint V (smooth.restrict_scalars ℝ)
    (smooth.differentiable (by simp)) (clockPath H.time H.path) physical.1 physical.2
  have cl : ContDiff ℂ 1 clockLaunch := contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst)
  refine ⟨clockLaunch ⁻¹' W,F ∘ clockLaunch,op.preimage cl.continuous,?_,
    regular.comp cl.contDiffOn (fun _ hu => hu),?_⟩
  · simpa [clockPath,clockLaunch,H.start] using base
  intro a t hw pos φ solves init
  obtain ⟨hc,hd⟩ := clockPath_solves pos solves.continuousOn (fun s hs =>
    (solves s ⟨hs.1.le,hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  have id := agree _ hw (clockPath t φ) hc hd (by simp [clockPath,clockLaunch,init])
  simpa [clockPath] using id

private theorem scalar_invertible (L : ℂ →L[ℂ] ℂ) (nz : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨(ContinuousLinearEquiv.unitsEquivAut ℂ) (Units.mk0 _ nz),ContinuousLinearMap.ext_ring ?_⟩
  simp [ContinuousLinearEquiv.unitsEquivAut]

/-- Near every actual finite transverse half-flight, the physical lower hit
is real analytic as a function of launch height. -/
theorem analytic_lowerHit {P : Polynomial ℝ} {ε σ h b : ℝ} (zero : P.eval 0=0)
    (nz : σ ≠ 0) (H : HalfFlight (field P ε) σ h b) : AnalyticAt ℝ (lowerHit (field P ε) σ) h := by
  obtain ⟨U,S,op,base,regular,agree⟩ := shooting_germ H
  let u : ℂ × ℂ := ((h:ℂ),(H.time:ℂ))
  let horizontal := fun z => (S z).2.1
  have hs : ContDiffAt ℂ 1 S u := regular.contDiffAt (op.mem_nhds base)
  have hx : ContDiffAt ℂ 1 horizontal u := hs.snd.fst
  have ref := agree base H.time_pos H.path H.solves H.start
  rw [H.finish] at ref
  have hit : horizontal u=0 := by simp [horizontal,u,ref]
  let L := fderiv ℂ horizontal u ∘L ContinuousLinearMap.inr ℂ ℂ ℂ
  have dx := hx.differentiableAt one_ne_zero |>.hasFDerivAt
  let slice := fun t : ℝ => ((h:ℂ),(t:ℂ))
  have ds : HasDerivAt slice ((0:ℂ),(1:ℂ)) H.time := by
    exact (hasDerivAt_const H.time (h:ℂ)).prodMk (by simpa [Complex.ofRealCLM_apply,Function.comp_def] using! Complex.ofRealCLM.hasDerivAt (x := H.time))
  have dh : HasDerivAt (fun t => horizontal (slice t)) (L 1) H.time :=
    by simpa [L,Function.comp_def] using! (dx.restrictScalars ℝ).comp_hasDerivAt (f := slice) H.time ds
  let I := Icc 0 H.time
  have timeIn : H.time ∈ I := right_mem_Icc.mpr H.time_pos.le
  have eq : (fun t => horizontal (slice t)) =ᶠ[𝓝[I] H.time] (fun t => ((H.path t 0:ℝ):ℂ)) := by
    have near := ds.continuousAt.eventually_mem (op.mem_nhds base)
    filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ t in 𝓝 H.time, 0<t from Ioi_mem_nhds H.time_pos).filter_mono nhdsWithin_le_nhds] with t ht hu pos
    have sub : Icc 0 t ⊆ Icc 0 H.time := Icc_subset_Icc_right ht.2
    exact congrArg (fun z : ClockState => z.2.1) (agree hu pos H.path (fun s h => (H.solves s (sub h)).mono sub) H.start)
  have derivX := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt H.time
    (hasDerivWithinAt_pi.mp (H.solves H.time timeIn) 0)
  have raw : HasDerivWithinAt (fun t => horizontal (slice t)) (((σ*b:ℝ):ℂ)) I H.time := by
    have ph : HasDerivWithinAt (fun t => ((H.path t 0:ℝ):ℂ)) (((σ*b:ℝ):ℂ)) I H.time := by
      simpa [I,Function.comp_def,H.finish,zero] using derivX
    exact ph.congr_of_eventuallyEq eq (by simpa [slice,H.finish] using hit)
  have ud := uniqueDiffOn_Icc H.time_pos H.time timeIn
  have val : L 1 = ((σ*b:ℝ):ℂ) := (dh.hasDerivWithinAt.derivWithin ud).symm.trans (raw.derivWithin ud)
  have inv : L.IsInvertible := scalar_invertible L (val ▸ (by exact_mod_cast mul_ne_zero nz H.lower_neg.ne))
  let T := hx.implicitFunction one_ne_zero inv
  have at0 : T (h:ℂ) = (H.time:ℂ) := hx.implicitFunction_apply_self one_ne_zero inv
  have cT : ContDiffAt ℂ 1 T (h:ℂ) := hx.contDiffAt_implicitFunction one_ne_zero inv
  let B := fun w => (S (w,T w)).2.2
  have atPair : ((h:ℂ),T (h:ℂ))=u := Prod.ext rfl at0
  have smoothB : ContDiffAt ℂ 1 B (h:ℂ) := by
    have atBase : ContDiffAt ℂ 1 S ((h:ℂ),T (h:ℂ)) := atPair ▸ hs
    exact atBase.snd.snd.comp (f := fun w : ℂ => (w,T w)) (h:ℂ) (contDiffAt_id.prodMk cT)
  obtain ⟨A,V,near,_,diff⟩ := contDiffAt_one_iff.mp smoothB
  have analyticB : AnalyticAt ℂ B (h:ℂ) := (show DifferentiableOn ℂ B V from fun w hw =>
    (diff w hw).differentiableAt.differentiableWithinAt).analyticAt near
  apply analyticB.re_ofReal.congr
  obtain ⟨τ,t0,ct,_,realizes⟩ := actual_half_germ zero nz H
  let pair := fun a : ℝ => ((a:ℂ),(τ a:ℂ))
  have pairLim : Tendsto pair (𝓝 h) (𝓝 u) := by
    have cp : ContinuousAt pair h := Complex.continuous_ofReal.continuousAt.prodMk
      (Complex.continuous_ofReal.continuousAt.comp ct.continuousAt)
    simpa only [pair,u,t0] using cp.tendsto
  have test := hx.eventually_apply_eq_iff_implicitFunction one_ne_zero inv
  filter_upwards [realizes,pairLim.eventually_mem (op.mem_nhds base),pairLim.eventually test] with a flight ha iffTime
  obtain ⟨G,gt⟩ := flight
  have endAt := agree (a := a) (t := G.time) (by simpa [pair,← gt] using ha)
    G.time_pos G.path G.solves G.start
  rw [G.finish,gt] at endAt
  have crossing : horizontal (pair a)=horizontal u := by simp [horizontal,pair,endAt,hit]
  have same : T (a:ℂ)=(τ a:ℂ) := iffTime.mp crossing
  simp [B,same,endAt]

end SparseLienard
