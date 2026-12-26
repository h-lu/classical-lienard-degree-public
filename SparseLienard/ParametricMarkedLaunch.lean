module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MarkedLaunch
public import SparseLienard.ParametricLevel

public section

/-! Joint smooth dependence of an actual turning potential on coefficients
and launch, and inversion at a moving prescribed radius. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target
open scoped Topology ContDiff
attribute [local irreducible] field lowerHit turnPotential markedLaunch
set_option maxHeartbeats 700000

theorem smooth_parameter_field {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {P : A → ℝ[X]} (ev : ContDiff ℝ ∞ (fun z : A × ℝ => (P z.1).eval z.2)) (ε : ℝ) :
    ContDiff ℝ ∞ (fun z : A × Plane => fieldValue (field (P z.1) ε) z.2) := by
  apply contDiff_pi.mpr; intro i; fin_cases i
  · change ContDiff ℝ ∞ (fun z : A × Plane => fieldValue (field (P z.1) ε) z.2 0)
    simp only [field_x]
    exact (by fun_prop : ContDiff ℝ ∞ (fun z : A × Plane => z.2 1)).sub
      (ev.comp (by fun_prop : ContDiff ℝ ∞ (fun z : A × Plane => (z.1,z.2 0))))
  · change ContDiff ℝ ∞ (fun z : A × Plane => fieldValue (field (P z.1) ε) z.2 1)
    simp only [field_y]; fun_prop

theorem HalfFlight.parametric_turn {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {P : A → ℝ[X]} (ev : ContDiff ℝ ∞ (fun z : A × ℝ => (P z.1).eval z.2)) {p : A} {ε σ h b : ℝ}
    (H : HalfFlight (field (P p) ε) σ h b) (ep : 0<ε) (sn : σ≠0) (zero : ∀ a, (P a).eval 0=0) :
    ContDiffAt ℝ 1 (fun q : A × ℝ => turnPotential (P q.1) ε σ q.2) (p,h) := by
  let V := fun (a : A) (x : Plane) => σ • fieldValue (field (P a) ε) x
  have sm := smooth_parameter_field ev ε
  let strip := fun z : A × ℝ × Plane => (z.1,z.2.2)
  have dsStrip : ContDiff ℝ ∞ strip := by dsimp [strip]; fun_prop
  have fieldSm : ContDiff ℝ ∞ (fun z : A × Plane => σ • fieldValue (field (P z.1) ε) z.2) := sm.const_smul σ
  have vs : ContDiff ℝ ∞ ((fun z : A × Plane => σ • fieldValue (field (P z.1) ε) z.2) ∘ strip) := fieldSm.comp dsStrip
  obtain ⟨δ,W,Φ,dp,op,base,_,smooth,_,_,ode,agree,unique,_⟩ := Hilbert16.smoothODEDependence univ
    (fun a _ x => V a x) isOpen_univ vs.contDiffOn 0 H.time 0 p H.path H.time_pos.le (left_mem_Icc.mpr H.time_pos.le)
    H.solves.continuousOn (fun t ht => (H.solves t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) (fun _ _ => mem_univ _)
  let q₀ := (p,h)
  let data := fun q : A × ℝ => (q.1,(0:ℝ),axis q.2)
  let J := Ioo (0-δ) (H.time+δ)
  have ds : ContDiff ℝ ∞ data := contDiff_fst.prodMk (contDiff_const.prodMk (smooth_axis.comp contDiff_snd))
  have start : data q₀∈W := by change (p,(0:ℝ),axis h)∈W; rwa [← H.start]
  let curve := fun z : (A × ℝ) × ℝ => Φ (data z.1) z.2
  obtain ⟨t,ht,hit,_⟩ := H.unique_turn (zero p) ep
  have tm : t∈Icc 0 H.time := ⟨ht.1.le,ht.2.le⟩
  have tj : t∈J := ⟨by linarith only [ht.1,dp],by linarith only [ht.2,dp]⟩
  have ref : curve (q₀,t)=H.path t := by simpa only [curve,q₀,data,H.start] using agree t tm
  have into : ContDiff ℝ ∞ (fun z : (A × ℝ) × ℝ => (data z.1,z.2)) := (ds.comp contDiff_fst).prodMk contDiff_snd
  have cv : ContDiffAt ℝ 1 curve (q₀,t) :=
    ((smooth.contDiffAt ((op.prod isOpen_Ioo).mem_nhds (show (data q₀,t)∈W ×ˢ J from ⟨start,tj⟩))).comp
      (q₀,t) into.contDiffAt).of_le (by simp)
  let test := fun z : (A × ℝ) × ℝ => curve z 1-(P z.1.1).eval (curve z 0)
  have coords (i : Fin 2) : ContDiffAt ℝ 1 (fun z => curve z i) (q₀,t) := (contDiff_apply ℝ _ i).contDiffAt.comp (q₀,t) cv
  have st : ContDiffAt ℝ 1 test (q₀,t) := (coords 1).sub ((ev.of_le (by simp : (1:ℕ∞ω)≤∞)).contDiffAt.comp (q₀,t)
    ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk (coords 0)))
  have zt : test (q₀,t)=0 := by simpa only [test,ref,q₀] using hit
  have vel := ode (data q₀) start t tj
  have vel' : HasDerivAt (fun s => curve (q₀,s)) (V p (curve (q₀,t))) t := vel
  have derivT := (hasDerivAt_pi.mp vel' 1).sub
    (((P p).hasDerivAt (curve (q₀,t) 0)).comp (h := fun s => curve (q₀,s) 0) t (hasDerivAt_pi.mp vel' 0))
  have transverse : deriv (fun s => test (q₀,s)) t≠0 := by
    have der : HasDerivAt (fun s => test (q₀,s)) (-ε*(σ*H.path t 0)) t := by
      convert! derivT using 1
      simp [V,ref,sub_eq_zero.mp hit]; ring
    rw [der.deriv]; exact mul_ne_zero (neg_ne_zero.mpr ep.ne') (H.side t ht).ne'
  obtain ⟨θ,atBase,dθ,meets,_⟩ := PlanarDynamics.exists_contDiffAt_time_of_transverse st zt transverse
  obtain ⟨B,τ,_,baseTime,_,dτ,flights⟩ := continue_half (fun a : A => field (P a) ε) sm H sn
    (by simp [zero,H.upper_pos.ne']) (by simp [zero,H.lower_neg.ne])
  have inside : ∀ᶠ q in 𝓝 q₀, θ q∈Ioo 0 (τ q) := by
    have l := continuousAt_const.eventually_lt dθ.continuousAt (atBase ▸ ht.1 : 0<θ q₀)
    have u := dθ.continuousAt.eventually_lt dτ.continuousAt (by rw [atBase,baseTime]; exact ht.2)
    exact l.and u
  have eq : (fun q : A × ℝ => turnPotential (P q.1) ε σ q.2)=ᶠ[𝓝 q₀] (fun q => (curve (q,θ q) 0)^2/2) := by
    filter_upwards [inside,flights,ds.continuous.continuousAt (op.mem_nhds start),meets,
      dθ.continuousAt (isOpen_Ioo.mem_nhds (atBase ▸ tj : θ q₀∈J))] with q loc flight opened atTurn time
    obtain ⟨G,gt⟩ := flight
    rw [← gt] at loc
    have agreeQ := unique (data q) opened (Icc 0 G.time) ordConnected_Icc (left_mem_Icc.mpr G.time_pos.le)
      G.path G.solves.continuousOn (fun s hs => (G.solves s (interior_subset hs)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hs)) (fun _ _ => mem_univ _) G.start (θ q) ⟨⟨loc.1.le,loc.2.le⟩,time⟩
    change G.path (θ q)=curve (q,θ q) at agreeQ
    change curve (q,θ q) 1-(P q.1).eval (curve (q,θ q) 0)=0 at atTurn
    rw [← agreeQ] at atTurn ⊢
    exact G.turnPotential_eq ep (zero _) loc (sub_eq_zero.mp atTurn)
  apply ContDiffAt.congr_of_eventuallyEq _ eq
  have mov := (contDiffAt_id (𝕜 := ℝ) (x := q₀) (n := 1)).prodMk dθ
  have atθ : ContDiffAt ℝ 1 curve (q₀,θ q₀) := atBase ▸ cv
  exact (((contDiff_apply ℝ _ 0).contDiffAt.comp q₀ (atθ.comp q₀ mov)).pow 2).div_const 2

theorem HalfFlight.smooth_markedLaunch {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {P : A → ℝ[X]} (ev : ContDiff ℝ ∞ (fun z : A × ℝ => (P z.1).eval z.2)) {p : A} {ε σ h b : ℝ}
    (H : HalfFlight (field (P p) ε) σ h b) (ep : 0<ε) (unit : σ*σ=1) (zero : ∀ a, (P a).eval 0=0)
    {r : A → ℝ} (rs : ContDiffAt ℝ 1 r p) (radius : turnRadius (P p) ε σ h=r p) :
    ContDiffAt ℝ 1 (fun a => markedLaunch (P a) ε σ (r a)) p := by
  have sn : σ≠0 := by rintro rfl; norm_num at unit
  obtain ⟨t,ht,tr,_⟩ := H.unique_turn (zero p) ep
  have atTurn := sub_eq_zero.mp tr
  have pos : 0<r p := radius ▸ H.turnRadius_eq ep unit (zero p) ht atTurn ▸ H.side t ht
  have sqr := H.turnRadius_sq ep (zero p)
  rw [radius] at sqr
  let f := fun q : A × ℝ => turnPotential (P q.1) ε σ q.2-(r q.1)^2/2
  have sm : ContDiffAt ℝ 1 f (p,h) := (H.parametric_turn ev ep sn zero).sub (((rs.comp _ contDiffAt_fst).pow 2).div_const 2)
  have atBase : f (p,h)=0 := by dsimp only [f]; linarith only [sqr]
  have jet := (H.turn_germ ep sn (zero p) ht atTurn).2
  let v := h/ε*Real.exp (∫ s in (0:ℝ)..t, -σ*(P p).derivative.eval (H.path s 0))
  have nz : v≠0 := (mul_pos (div_pos H.upper_pos ep) (Real.exp_pos _)).ne'
  obtain ⟨U,base,smooth,eq,_⟩ := regular_scalar_level_at sm atBase (jet.sub_const ((r p)^2/2)) nz
  obtain ⟨B,τ,_,_,_,_,flights⟩ := continue_half (fun a : A => field (P a) ε) (smooth_parameter_field ev ε) H sn
    (by simp [zero,H.upper_pos.ne']) (by simp [zero,H.lower_neg.ne])
  have into : ContinuousAt (fun a => (a,U a)) p := continuousAt_id.prodMk smooth.continuousAt
  apply smooth.congr_of_eventuallyEq
  filter_upwards [eq,into.tendsto.eventually (by rw [base]; exact flights),continuousAt_const.eventually_lt rs.continuousAt pos]
    with a level flight rp
  obtain ⟨G,_⟩ := flight
  obtain ⟨q,hq,turn,_⟩ := G.unique_turn (zero a) ep
  have rad := G.turnRadius_eq ep unit (zero a) hq (sub_eq_zero.mp turn)
  have sq := G.turnRadius_sq ep (zero a)
  change turnPotential (P a) ε σ (U a)-(r a)^2/2=0 at level
  have same := (sq_eq_sq₀ (Real.sqrt_nonneg _) rp.le).mp (by linarith only [level,sq] :
    (turnRadius (P a) ε σ (U a))^2=(r a)^2)
  exact G.markedLaunch_eq sn hq (rad.symm.trans same) (sub_eq_zero.mp turn)

end SparseLienard
