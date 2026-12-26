module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.FlightVariation

@[expose] public section

/-! Derivatives of squared section hits and of the physical turning potential. -/

noncomputable section
namespace SparseLienard
open Set Filter Hilbert16Target Polynomial
open scoped Topology ContDiff

/-- At a stationary trajectory coordinate the parameter derivative of a
moving-time evaluation equals its derivative at the reference clock. -/
theorem stationary_coordinate_of_curve {curve : ℝ × ℝ → Plane} {h t : ℝ}
    (smooth : DifferentiableAt ℝ curve (h,t)) {velocity : Plane} (flow : HasDerivAt (fun s => curve (h,s)) velocity t)
    {τ : ℝ → ℝ} (eq : τ h=t) (dτ : DifferentiableAt ℝ τ h) (i : Fin 2) (stationary : velocity i=0) :
    HasDerivAt (fun u => curve (u,τ u) i) (deriv (fun u => curve (u,t)) h i) h := by
  have d := smooth.hasFDerivAt
  let A := fderiv ℝ curve (h,t)
  have da : A (1,0) = deriv (fun u => curve (u,t)) h :=
    (d.comp_hasDerivAt (f := fun u : ℝ => (u,t)) h ((hasDerivAt_id h).prodMk (hasDerivAt_const h t))).deriv.symm
  have dt : A (0,1)=velocity := (d.comp_hasDerivAt (f := fun s : ℝ => (h,s)) t
    ((hasDerivAt_const t h).prodMk (hasDerivAt_id t))).unique flow
  have atτ : HasFDerivAt curve A (h,τ h) := by rwa [eq]
  have whole := atτ.comp_hasDerivAt (f := fun u : ℝ => (u,τ u)) h ((hasDerivAt_id h).prodMk dτ.hasDerivAt)
  have split : ((1,deriv τ h):ℝ × ℝ) = (1,0) + deriv τ h • (0,1) := by ext <;> simp
  have diff := hasDerivAt_pi.mp whole i
  rw [split,map_add,map_smul,da,dt] at diff
  simpa only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,stationary,mul_zero,add_zero] using diff

/-- At a stationary coordinate of the orbit the time shift of a moving
section contributes zero to that coordinate's parameter derivative. -/
theorem LaunchVariation.stationary_coordinate {P : ℝ[X]} {ε σ h b t : ℝ}
    {H : HalfFlight (field P ε) σ h b} (L : LaunchVariation H) (ht : t ∈ Icc 0 H.time)
    {τ : ℝ → ℝ} (eq : τ h=t) (dτ : DifferentiableAt ℝ τ h) (i : Fin 2)
    (stationary : (σ • fieldValue (field P ε) (H.path t)) i = 0) :
    HasDerivAt (fun u => L.curve (u,τ u) i) (deriv (fun u => L.curve (u,t)) h i) h := by
  apply stationary_coordinate_of_curve (L.smooth.contDiffAt ((L.launch_open.prod L.time_open).mem_nhds
    (show (h,t)∈L.launchSet ×ˢ L.timeSet from ⟨L.base,L.times ht⟩)) |>.differentiableAt (by simp))
    (L.solves h L.base t (L.times ht)) eq dτ i
  simpa only [L.agrees t ht] using stationary

/-- Launch derivative of the true transverse lower-hit map, in physical
time and at arbitrary positive restoring strength. -/
theorem HalfFlight.lower_derivative {P : ℝ[X]} {ε σ h b : ℝ} (H : HalfFlight (field P ε) σ h b)
    (nz : σ ≠ 0) (zero : P.eval 0=0) :
    HasDerivAt (lowerHit (field P ε) σ)
      ((h/b)*Real.exp (∫ t in (0:ℝ)..H.time, -σ*P.derivative.eval (H.path t 0))) h := by
  let L := H.launchVariation.some
  obtain ⟨τ,clock,dτ,_,flights⟩ := actual_half_germ zero nz H
  have endtime : H.time ∈ Icc 0 H.time := right_mem_Icc.mpr H.time_pos.le
  have agree : lowerHit (field P ε) σ =ᶠ[𝓝 h] fun a => L.curve (a,τ a) 1 := by
    have tb : τ h ∈ L.timeSet := clock ▸ L.times endtime
    filter_upwards [flights,L.launch_open.mem_nhds L.base,dτ.continuousAt.eventually (L.time_open.mem_nhds tb)]
      with a flight ha ht
    obtain ⟨G,eq⟩ := flight
    rw [← eq,L.agrees_other a ha G G.time (right_mem_Icc.mpr G.time_pos.le) (eq ▸ ht),G.finish,axis_y]
  have atAxis := L.stationary_coordinate endtime clock (dτ.differentiableAt (by simp)) 1 (by simp [H.finish])
  have trans := L.transport H.time endtime
  simp only [H.finish,det2,Pi.smul_apply,smul_eq_mul,field_x,field_y,axis_x,axis_y,zero,
    sub_zero,mul_zero,zero_mul] at trans
  have derivative : deriv (fun a => L.curve (a,H.time)) h 1 =
      (h/b)*Real.exp (∫ t in (0:ℝ)..H.time, -σ*P.derivative.eval (H.path t 0)) := by
    apply (mul_left_cancel₀ (mul_ne_zero nz H.lower_neg.ne))
    rw [trans]
    field_simp [H.lower_neg.ne]
  exact (derivative ▸ atAxis).congr_of_eventuallyEq agree

/-- Choose the squared radius over two at the unique physical turn. -/
def turnPotential (P : ℝ[X]) (ε σ a : ℝ) : ℝ := open Classical in
  let turn := fun v => ∃ b, ∃ H : HalfFlight (field P ε) σ a b, ∃ t ∈ Ioo 0 H.time,
    H.path t 1 = P.eval (H.path t 0) ∧ (H.path t 0)^2/2=v
  if existsTurn : ∃ v, turn v then existsTurn.choose else 0

theorem HalfFlight.turnPotential_eq {P : ℝ[X]} {ε σ a b t : ℝ} (H : HalfFlight (field P ε) σ a b)
    (he : 0 < ε) (zero : P.eval 0=0) (ht : t ∈ Ioo 0 H.time) (turn : H.path t 1=P.eval (H.path t 0)) :
    turnPotential P ε σ a = (H.path t 0)^2/2 := by
  classical
  let candidates := fun v => ∃ c, ∃ K : HalfFlight (field P ε) σ a c, ∃ s ∈ Ioo 0 K.time,
    K.path s 1 = P.eval (K.path s 0) ∧ (K.path s 0)^2/2=v
  have ex : ∃ v, candidates v := ⟨_,b,H,t,ht,turn,rfl⟩
  change (if good : ∃ v, candidates v then good.choose else 0) = _
  rw [dite_eq_left ex]
  obtain ⟨c,K,s,hs,hit,eq⟩ := ex.choose_spec
  have time := (K.unique_hit H).1
  have ins : s ∈ Ioo 0 H.time := time ▸ hs
  have path := K.agree H (show s ∈ Icc 0 (min K.time H.time) by simp [time,ins.1.le,ins.2.le])
  rw [path] at hit eq
  obtain ⟨T,_,_,sign⟩ := H.unique_turn zero he
  have st := ((sign s ⟨ins.1.le,ins.2.le⟩).2.2).mp (sub_eq_zero.mpr hit)
  have tt := ((sign t ⟨ht.1.le,ht.2.le⟩).2.2).mp (sub_eq_zero.mpr turn)
  rw [← eq,st,tt]


/-- Launch derivative of the squared radial turning coordinate. The
implicit turn used in differentiation lies on the same actual first flight. -/
theorem HalfFlight.turn_germ {P : ℝ[X]} {ε σ h b t : ℝ} (H : HalfFlight (field P ε) σ h b)
    (he : 0 < ε) (nz : σ ≠ 0) (zero : P.eval 0=0) (ht : t ∈ Ioo 0 H.time)
    (turn : H.path t 1 = P.eval (H.path t 0)) :
    ContDiffAt ℝ 1 (turnPotential P ε σ) h ∧ HasDerivAt (turnPotential P ε σ)
      ((h/ε)*Real.exp (∫ s in (0:ℝ)..t, -σ*P.derivative.eval (H.path s 0))) h := by
  let L := H.launchVariation.some
  let test := fun z => L.curve z 1-P.eval (L.curve z 0)
  have tm : t ∈ Icc 0 H.time := ⟨ht.1.le,ht.2.le⟩
  have sm := L.smooth.contDiffAt ((L.launch_open.prod L.time_open).mem_nhds
    (show (h,t) ∈ L.launchSet ×ˢ L.timeSet from ⟨L.base,L.times tm⟩))
  have ps : ContDiff ℝ 1 P.eval := by simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) P 1)
  have testSmooth : ContDiffAt ℝ 1 test (h,t) :=
    ((contDiff_apply ℝ _ 1).contDiffAt.comp _ (sm.of_le (by simp))).sub
      (ps.contDiffAt.comp _ ((contDiff_apply ℝ _ 0).contDiffAt.comp _ (sm.of_le (by simp))))
  have atTurn : test (h,t)=0 := by simp [test,L.agrees t tm,turn]
  have velocity := L.solves h L.base t (L.times tm)
  have tv := (hasDerivAt_pi.mp velocity 1).sub
    ((P.hasDerivAt (L.curve (h,t) 0)).comp (h := fun s => L.curve (h,s) 0) t (hasDerivAt_pi.mp velocity 0))
  have normal : deriv (fun s => test (h,s)) t ≠ 0 := by
    have d : HasDerivAt (fun s => test (h,s)) (-ε*(σ*H.path t 0)) t := by
      convert! tv using 1
      simp [L.agrees t tm,turn]; ring
    rw [d.deriv]
    exact mul_ne_zero (neg_ne_zero.mpr he.ne') (H.side t ht).ne'
  obtain ⟨θ,base,dθ,hit,_⟩ := PlanarDynamics.exists_contDiffAt_time_of_transverse testSmooth atTurn normal
  obtain ⟨τ,clock,dτ,_,flights⟩ := actual_half_germ zero nz H
  have between : ∀ᶠ u in 𝓝 h, 0 < τ u-θ u := (dτ.continuousAt.sub dθ.continuousAt).eventually
    (Ioi_mem_nhds (by simpa only [Pi.sub_apply,clock,base] using sub_pos.mpr ht.2))
  have eq : turnPotential P ε σ =ᶠ[𝓝 h] fun u => (L.curve (u,θ u) 0)^2/2 := by
    filter_upwards [flights,hit,between,L.launch_open.mem_nhds L.base,
      dθ.continuousAt.eventually (Ioi_mem_nhds (base ▸ ht.1 : 0 < θ h)),
      dθ.continuousAt.eventually (L.time_open.mem_nhds (base ▸ L.times tm : θ h ∈ L.timeSet))]
      with u flight vhit before launch after inTime
    obtain ⟨G,eqTime⟩ := flight
    have inside : θ u ∈ Ioo 0 G.time := ⟨after,eqTime ▸ sub_pos.mp before⟩
    have agree := L.agrees_other u launch G _ ⟨inside.1.le,inside.2.le⟩ inTime
    have stationary := sub_eq_zero.mp vhit
    change L.curve (u,θ u) 1 = P.eval (L.curve (u,θ u) 0) at stationary
    rw [agree] at stationary ⊢
    exact G.turnPotential_eq he zero inside stationary
  constructor
  · apply ContDiffAt.congr_of_eventuallyEq _ eq
    have mov := (contDiffAt_id (𝕜 := ℝ) (x := h) (n := 1)).prodMk dθ
    have reg : ContDiffAt ℝ 1 L.curve (h,θ h) := by rw [base]; exact sm.of_le (by simp)
    exact ((((contDiff_apply ℝ _ 0).contDiffAt.comp _ (reg.comp h mov)).pow 2).div_const 2)
  have atX := L.stationary_coordinate tm base (dθ.differentiableAt (by simp)) 0 (by simp [turn])
  have raw := ((atX.pow 2).div_const 2).congr_of_eventuallyEq eq
  have transport := L.transport t tm
  simp only [det2,Pi.smul_apply,smul_eq_mul,field_x,field_y,turn,sub_self,mul_zero,zero_mul,
    zero_sub,zero,sub_zero] at transport
  convert! raw using 1
  simp only [base,L.agrees t tm,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one]
  let E := Real.exp (∫ s in (0:ℝ)..t, -σ*P.derivative.eval (H.path s 0))
  let w := deriv (fun a => L.curve (a,t)) h 0
  change h/ε*E=2*H.path t 0*w/2
  have eq : σ*(ε*(H.path t 0*w))=σ*(h*E) := by
    change -(σ*(-ε*H.path t 0)*w)=σ*h*E at transport
    linear_combination transport
  have cancel := mul_left_cancel₀ nz eq
  calc
    _ = (h*E)/ε := by ring
    _ = _ := by rw [← cancel]; field_simp

/-- Local turn coordinate for actual neighboring flights. The derivative
of the squared lower hit in this coordinate is exactly ε times the
exponential of the divergence on the inward leg; the upper derivative
uses the opposite exponential on the outward leg. -/
theorem HalfFlight.squared_hits_in_turn {P : ℝ[X]} {ε σ h b t : ℝ} (H : HalfFlight (field P ε) σ h b)
    (he : 0 < ε) (nz : σ ≠ 0) (zero : P.eval 0=0) (ht : t ∈ Ioo 0 H.time)
    (turn : H.path t 1 = P.eval (H.path t 0)) :
    let T := turnPotential P ε σ h
    let d := fun s => -σ*P.derivative.eval (H.path s 0)
    ∃ launch : ℝ → ℝ, launch T = h ∧ ContDiffAt ℝ 1 launch T ∧
      (∀ᶠ u in 𝓝 T, turnPotential P ε σ (launch u)=u ∧
        Nonempty (HalfFlight (field P ε) σ (launch u) (lowerHit (field P ε) σ (launch u)))) ∧
      HasDerivAt (fun u => (launch u)^2/2) (ε*Real.exp (-(∫ s in (0:ℝ)..t,d s))) T ∧
      HasDerivAt (fun u => (lowerHit (field P ε) σ (launch u))^2/2)
        (ε*Real.exp (∫ s in t..H.time,d s)) T := by
  let F := turnPotential P ε σ
  let T := F h
  let d := fun s => -σ*P.derivative.eval (H.path s 0)
  let A := ∫ s in (0:ℝ)..t, d s
  let B := ∫ s in t..H.time, d s
  have dc : ContinuousOn d (Icc 0 H.time) := continuousOn_const.mul (P.derivative.continuous.comp_continuousOn
    ((continuous_apply 0).comp_continuousOn H.solves.continuousOn))
  have sum : A+B=∫ s in (0:ℝ)..H.time, d s := intervalIntegral.integral_add_adjacent_intervals
    ((dc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ((dc.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2.le)
  obtain ⟨sm,der⟩ := H.turn_germ he nz zero ht turn
  have fd : HasDerivAt F ((h/ε)*Real.exp A) h := der
  have pos : 0 < h/ε*Real.exp A := mul_pos (div_pos H.upper_pos he) (Real.exp_pos _)
  let test := fun z : ℝ × ℝ => F z.2-z.1
  have testSmooth : ContDiffAt ℝ 1 test (T,h) := (sm.comp (T,h) contDiffAt_snd).sub contDiffAt_fst
  have derivTest : HasDerivAt (fun x => test (T,x)) (h/ε*Real.exp A) h := fd.sub_const T
  obtain ⟨launch,base,reg,root,_⟩ := PlanarDynamics.exists_contDiffAt_time_of_transverse
    testSmooth (sub_self (F h)) (derivTest.deriv ▸ pos.ne')
  have right : ∀ᶠ u in 𝓝 T, F (launch u)=u := root.mono fun _ eq => sub_eq_zero.mp eq
  have inv : HasDerivAt launch (h/ε*Real.exp A)⁻¹ T :=
    HasDerivAt.of_local_left_inverse reg.continuousAt (base ▸ fd) pos.ne' right
  obtain ⟨_,_,_,_,nearby⟩ := actual_half_germ zero nz H
  refine ⟨launch,base,reg,?_,?_,?_⟩
  · have flights := (show Tendsto launch (𝓝 T) (𝓝 h) by simpa only [← base] using reg.continuousAt.tendsto).eventually nearby
    filter_upwards [right,flights] with u eq flights
    exact ⟨eq,⟨flights.choose⟩⟩
  · convert! (inv.pow 2).div_const 2 using 1
    rw [base,Real.exp_neg]
    norm_num only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one]
    field_simp [H.upper_pos.ne']
    simp [A,d,neg_mul]
  · have hd : HasDerivAt (lowerHit (field P ε) σ)
        (h/b*Real.exp (∫ s in (0:ℝ)..H.time,d s)) (launch T) := by rw [base]; exact H.lower_derivative nz zero
    convert! ((hd.comp T inv).pow 2).div_const 2 using 1
    simp only [Function.comp_apply,base,lowerHit_eq H,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,← sum,Real.exp_add]
    field_simp [H.upper_pos.ne',H.lower_neg.ne]
    simp [B,d,neg_mul]

end SparseLienard
