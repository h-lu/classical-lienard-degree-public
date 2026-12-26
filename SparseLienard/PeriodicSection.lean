module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.FiniteGap
public import SparseLienard.FiniteFlight
public import SparseLienard.CanonicalHit

public section

/-! Global section decomposition for nonconstant periodic orbits of a Liénard field,
and planar isolation at an isolated section match. -/

noncomputable section
namespace SparseLienard
open Set Hilbert16Target Polynomial Filter
open scoped Topology

private theorem shift_path {X : PolynomialVectorField} {γ : ℝ → Plane}
    (ode : ∀ t, HasDerivAt γ (fieldValue X (γ t)) t) (s t : ℝ) :
    HasDerivAt (fun v => γ (s+v)) (fieldValue X (γ (s+t))) t := by
  simpa only [Function.comp_def,id_eq,one_smul] using (ode (s+t)).scomp t ((hasDerivAt_id t).const_add s)

theorem periodic_orbits_eq_of_intersection {X : PolynomialVectorField} {O U : Set Plane}
    (orbit : PeriodicOrbit X O) (other : PeriodicOrbit X U) (hit : (O ∩ U).Nonempty) : O=U := by
  obtain ⟨γ,T,hγ,rfl⟩ := orbit
  obtain ⟨β,S,hβ,rfl⟩ := other
  obtain ⟨p,⟨r,hr⟩,⟨v,hv⟩⟩ := hit
  have sm : ContDiff ℝ 1 (fieldValue X) := (Hilbert16.polynomialJacobian X).1.of_le (by simp)
  have go (t : ℝ) : γ (r+t)=β (v+t) := by
    have u := QuarticCompanion.solutionValue_eq_of_solution _ sm p univ ordConnected_univ (mem_univ 0)
      (fun t => γ (r+t)) (by simpa using hr) (fun t _ => shift_path hγ.2.2.1 r t) (mem_univ t)
    have w := QuarticCompanion.solutionValue_eq_of_solution _ sm p univ ordConnected_univ (mem_univ 0)
      (fun t => β (v+t)) (by simpa using hv) (fun t _ => shift_path hβ.2.2.1 v t) (mem_univ t)
    exact u.symm.trans w
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩; exact ⟨v+(t-r),by simpa only [show r+(t-r)=t by ring] using (go (t-r)).symm⟩
  · rintro _ ⟨t,rfl⟩; exact ⟨r+(t-v),by simpa only [show v+(t-v)=t by ring] using go (t-v)⟩

private theorem periodic_regular {X : PolynomialVectorField} {γ : ℝ → Plane} {T : ℝ}
    (per : PeriodicSolution X γ T) (r : ℝ) : fieldValue X (γ r) ≠ 0 := by
  intro rest
  let p := γ r
  have sm : ContDiff ℝ 1 (fieldValue X) := (Hilbert16.polynomialJacobian X).1.of_le (by simp)
  have fixed (t : ℝ) : γ (r+t)=p := by
    have u := QuarticCompanion.solutionValue_eq_of_solution _ sm p univ ordConnected_univ (mem_univ 0)
      (fun t => γ (r+t)) (by simp [p]) (fun t _ => shift_path per.2.2.1 r t) (mem_univ t)
    have w := QuarticCompanion.solutionValue_eq_of_solution _ sm p univ ordConnected_univ (mem_univ 0)
      (fun _ => p) rfl (fun t _ => by rw [show fieldValue X p=0 from rest]; exact hasDerivAt_const t p) (mem_univ t)
    exact u.symm.trans w
  obtain ⟨x,y,ne⟩ := per.2.2.2
  exact ne (by simpa using (fixed (x-r)).trans (fixed (y-r)).symm)

/-- Starting at any positive-axis mark of a periodic solution, both oriented
first crossings are physical half-flights with lower endpoints on that orbit. -/
theorem periodic_half_of_axis {P : ℝ[X]} {ε σ h T s : ℝ} {γ : ℝ → Plane}
    (per : PeriodicSolution (field P ε) γ T) (zero : P.eval 0=0)
    (sign : σ ∈ ({(1:ℝ),-1}:Set ℝ)) (pos : 0 < h) (init : γ s=axis h) :
    ∃ b, Nonempty (HalfFlight (field P ε) σ h b) ∧ axis b ∈ range γ := by
  let curve := fun t : ℝ => γ (s+σ*t)
  let r := fun t => σ*curve t 0
  have unit : σ*σ=1 := by rcases sign with eq|eq; simp [eq]; change σ=-1 at eq; simp [eq]
  have ode (t : ℝ) : HasDerivAt curve (σ • fieldValue (field P ε) (curve t)) t := by
    simpa only [mul_one,id_eq,Function.comp_def] using (per.2.2.1 (s+σ*t)).scomp t (((hasDerivAt_id t).const_mul σ).const_add s)
  have dr (t : ℝ) : HasDerivAt r (curve t 1-P.eval (curve t 0)) t := by
    convert! ((hasDerivAt_pi.mp (ode t) 0).const_mul σ) using 1
    simp [← mul_assoc,unit]
  have start : curve 0=axis h := by simp [curve,init]
  have close : curve T = axis h := by
    rcases sign with eq|eq
    · simp [curve,eq,per.2.1 s,init]
    · change σ=-1 at eq; simpa [curve,eq,← sub_eq_add_neg] using (per.2.1.sub_eq s).trans init
  have at0 : r 0=0 := by simp [r,start]
  have dep : HasDerivAt r h 0 := by simpa [start,zero] using dr 0
  obtain ⟨t,ht,rt,inside,arr⟩ := first_zero_of_positive_departure (fun v _ => (dr v).continuousAt.continuousWithinAt)
    at0 dep pos ⟨T,⟨per.1,le_rfl⟩,by simp [r,close]⟩
  have xt : curve t 0=0 := (mul_eq_zero.mp rt).resolve_left (fun e => by simp [e] at unit)
  have neg : curve t 1 < 0 := by
    rw [(dr t).deriv,xt,zero,sub_zero] at arr
    apply arr.lt_of_ne
    intro eq
    apply periodic_regular per (s+σ*t)
    change fieldValue (field P ε) (curve t)=0
    ext i; fin_cases i <;> simp [xt,eq,zero]
  have finish : curve t=axis (curve t 1) := by ext i; fin_cases i; exact xt; rfl
  exact ⟨_,⟨⟨t,curve,ht.1,pos,neg,start,finish,fun u _ => (ode u).hasDerivWithinAt,inside⟩⟩,
    ⟨s+σ*t,finish⟩⟩

private def mirror (p : Plane) : Plane := ![p 0,-p 1]

private theorem mirror_mirror (p : Plane) : mirror (mirror p)=p := by ext i; fin_cases i <;> simp [mirror]

private theorem mirror_axis (y : ℝ) : mirror (axis y)=axis (-y) := by ext i; fin_cases i <;> simp [mirror]

private theorem periodic_mirror {P : ℝ[X]} {ε T : ℝ} {γ : ℝ → Plane}
    (per : PeriodicSolution (field P ε) γ T) :
    PeriodicSolution (field (-P) ε) (fun t => mirror (γ (-t))) T := by
  refine ⟨per.1,?_,?_,?_⟩
  · intro t; change mirror (γ (-(t+T)))=mirror (γ (-t))
    rw [show -(t+T)=(-t)-T by ring,per.2.1.sub_eq]
  · intro t
    have d := (per.2.2.1 (-t)).scomp t (hasDerivAt_id t).neg
    apply hasDerivAt_pi.mpr; intro i; fin_cases i
    · convert! hasDerivAt_pi.mp d 0 using 1; simp [mirror]; ring
    · convert! (hasDerivAt_pi.mp d 1).neg using 1; simp [mirror]
  · obtain ⟨x,y,ne⟩ := per.2.2.2
    refine ⟨-x,-y,fun eq => ne ?_⟩
    simpa [mirror_mirror] using congrArg mirror eq

private theorem from_bottom {P : ℝ[X]} {ε σ h T s : ℝ} {γ : ℝ → Plane}
    (per : PeriodicSolution (field P ε) γ T) (zero : P.eval 0=0)
    (sign : σ ∈ ({(1:ℝ),-1}:Set ℝ)) (neg : h < 0) (init : γ s=axis h) :
    ∃ a, Nonempty (HalfFlight (field P ε) σ a h) ∧ axis a ∈ range γ := by
  let β := fun t => mirror (γ (-t))
  have p := periodic_mirror per
  have beginAt : β (-s)=axis (-h) := by simp [β,init,mirror_axis]
  obtain ⟨y,⟨H⟩,⟨u,hit⟩⟩ := periodic_half_of_axis p (by simp [zero]) sign (neg_pos.mpr neg) beginAt
  obtain ⟨K,_⟩ := H.exists_flip
  have e := congrArg mirror hit
  exact ⟨-y,⟨by simpa only [neg_neg] using K⟩,⟨-u,by simpa only [β,mirror_mirror,mirror_axis] using e⟩⟩

private theorem ordinate_extrema {X : PolynomialVectorField} {γ : ℝ → Plane} {T : ℝ}
    (per : PeriodicSolution X γ T) :
    ∃ s t, (∀ v, γ v 1 ≤ γ s 1) ∧ ∀ v, γ t 1 ≤ γ v 1 := by
  let y := fun u => γ u 1
  have yc : Continuous y := continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_pi.mp (per.2.2.1 u) 1).continuousAt)
  have p : Function.Periodic y T := fun u => congrFun (per.2.1 u) 1
  have image : y '' Icc 0 T=range y := by simpa using p.image_Icc per.1 0
  obtain ⟨s,_,maximal⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr per.1.le) yc.continuousOn
  obtain ⟨t,_,minimal⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr per.1.le) yc.continuousOn
  refine ⟨s,t,?_,?_⟩
  · intro v
    obtain ⟨w,hw,eq⟩ := image ▸ (mem_range_self v : y v ∈ range y)
    exact eq.symm.trans_le (isMaxOn_iff.mp maximal w hw)
  · intro v
    obtain ⟨w,hw,eq⟩ := image ▸ (mem_range_self v : y v ∈ range y)
    exact (isMinOn_iff.mp minimal w hw).trans_eq eq

/-- Every nonconstant periodic orbit has a positive-axis mark. Its largest
and smallest ordinates occur transversely on the same axis. -/
theorem periodic_axis_extrema {P : ℝ[X]} {ε T : ℝ} {γ : ℝ → Plane}
    (per : PeriodicSolution (field P ε) γ T) (he : 0 < ε) (zero : P.eval 0=0) :
    ∃ s t, 0 < γ s 1 ∧ γ t 1 < 0 ∧ γ s=axis (γ s 1) ∧ γ t=axis (γ t 1) ∧
      (∀ v, γ v 1 ≤ γ s 1) ∧ ∀ v, γ t 1 ≤ γ v 1 := by
  obtain ⟨s,t,hi,lo⟩ := ordinate_extrema per
  let y := fun v => γ v 1
  have dy (u : ℝ) : HasDerivAt y (-ε*γ u 0) u := by
    simpa only [y,field_y,neg_mul] using hasDerivAt_pi.mp (per.2.2.1 u) 1
  have atS := (isMaxOn_univ_iff.mpr hi : IsMaxOn y univ s).isLocalMax univ_mem
  have atT := (isMinOn_univ_iff.mpr lo : IsMinOn y univ t).isLocalMin univ_mem
  have x {u : ℝ} (d : -ε*γ u 0=0) : γ u=axis (γ u 1) := by
    ext i; fin_cases i
    · exact (mul_eq_zero.mp d).resolve_left (neg_ne_zero.mpr he.ne')
    · rfl
  have eqS := x (atS.hasDerivAt_eq_zero (dy s))
  have eqT := x (atT.hasDerivAt_eq_zero (dy t))
  have nz : γ s 1 ≠ 0 := by
    intro eq
    apply periodic_regular per s
    rw [eqS]; ext i; fin_cases i <;> simp [eq,zero]
  have pos : 0 < γ s 1 := by
    rcases lt_or_gt_of_ne nz with bad|good
    · obtain ⟨a,⟨H⟩,⟨v,hv⟩⟩ := from_bottom per zero (σ := 1) (by simp) bad eqS
      have le := hi v; rw [hv,axis_y] at le; linarith only [le,H.upper_pos,bad]
    · exact good
  obtain ⟨b,⟨H⟩,⟨v,hv⟩⟩ := periodic_half_of_axis per zero (σ := 1) (by simp) pos eqS
  have le := lo v; rw [hv,axis_y] at le
  exact ⟨s,t,pos,le.trans_lt H.lower_neg,eqS,eqT,hi,lo⟩

/-- Conversely, every periodic orbit has precisely one upper mark, and its
two actual half-flights match at the orbit's minimum ordinate. -/
theorem matched_halves_of_periodic_orbit {P : ℝ[X]} {ε : ℝ} {O : Set Plane}
    (divisible : X^2 ∣ P) (he : 0 < ε) (orbit : PeriodicOrbit (field P ε) O) :
    ∃ h b, Nonempty (HalfFlight (field P ε) 1 h b) ∧ Nonempty (HalfFlight (field P ε) (-1) h b) ∧
      O ∩ upperAxis={axis h} := by
  have zero : P.eval 0=0 := by obtain ⟨q,rfl⟩ := divisible; simp
  obtain ⟨γ,T,per,rfl⟩ := orbit
  obtain ⟨s,t,hpos,bneg,top,bottom,maximum,minimum⟩ := periodic_axis_extrema per he zero
  let h := γ s 1
  let b := γ t 1
  have both (σ : ℝ) (side : σ ∈ ({(1:ℝ),-1}:Set ℝ)) : Nonempty (HalfFlight (field P ε) σ h b) := by
    have unit : σ*σ=1 := by rcases side with eq|eq; simp [eq]; change σ=-1 at eq; simp [eq]
    obtain ⟨c,⟨H⟩,⟨v,hitV⟩⟩ := periodic_half_of_axis per zero side hpos top
    obtain ⟨u,⟨G⟩,⟨w,hitW⟩⟩ := from_bottom per zero side bneg bottom
    have ub : u ≤ h := (congrFun hitW 1).symm.trans_le (maximum w)
    have bc : b ≤ c := (minimum v).trans_eq (congrFun hitV 1)
    rcases ub.eq_or_lt with eq|lt
    · exact ⟨eq ▸ G⟩
    · exact False.elim (bc.not_gt (G.lower_lt_of_launch H he unit divisible lt))
  have r := both 1 (by simp)
  have l := both (-1) (by simp)
  obtain ⟨U,perU,mark⟩ := periodicOrbit_of_halves zero r.some l.some
  have u : axis h ∈ U := (show axis h ∈ U ∩ upperAxis by rw [mark]; exact mem_singleton _).1
  have same := periodic_orbits_eq_of_intersection (show PeriodicOrbit (field P ε) (range γ) from ⟨γ,T,per,rfl⟩)
    perU ⟨axis h,⟨s,top⟩,u⟩
  exact ⟨h,b,r,l,same ▸ mark⟩

/-- A root of the canonical gap isolated on the section gives planar isolation,
including at unit multiplier. Every competing periodic orbit is quantified. -/
theorem isolated_orbit_of_isolated_match {P : ℝ[X]} {ε h : ℝ} {O : Set Plane}
    (divisible : X^2 ∣ P) (he : 0 < ε) (orbit : PeriodicOrbit (field P ε) O)
    (mark : O ∩ upperAxis={axis h})
    (isolated : ∀ᶠ u in 𝓝 h, lowerHit (field P ε) 1 u=lowerHit (field P ε) (-1) u → u=h) :
    IsolatedOrbit (field P ε) O := by
  obtain ⟨J,hJ,openJ,base⟩ := mem_nhds_iff.mp isolated
  let U : Set Plane := {z | z 0 ≠ 0} ∪ {z | z 1 < 0} ∪ (fun z : Plane => z 1) ⁻¹' J
  have op : IsOpen U := by
    apply IsOpen.union _ (openJ.preimage (continuous_apply 1))
    apply IsOpen.union
    · exact isOpen_ne.preimage (continuous_apply 0 : Continuous (fun z : Plane => z 0))
    · exact isOpen_lt (continuous_apply 1) continuous_const
  have zero : P.eval 0=0 := by obtain ⟨q,rfl⟩ := divisible; simp
  have origin : ∀ z ∈ O, z 0=0 → z 1 ≠ 0 := by
    obtain ⟨γ,T,per,rfl⟩ := orbit
    rintro _ ⟨u,rfl⟩ x y
    apply periodic_regular per u
    ext i; fin_cases i <;> simp [x,y,zero]
  have subset : O ⊆ U := by
    intro z hz
    by_cases x : z 0=0
    · rcases lt_or_gt_of_ne (origin z hz x) with neg|pos
      · exact Or.inl (Or.inr neg)
      · have sec : z ∈ O ∩ upperAxis := ⟨hz,x,pos⟩
        rw [mark,mem_singleton_iff] at sec
        exact Or.inr (sec ▸ base)
    · exact Or.inl (Or.inl x)
  refine ⟨U,op,subset,?_⟩
  intro V cyc near
  obtain ⟨v,b,⟨r⟩,⟨l⟩,sec⟩ := matched_halves_of_periodic_orbit divisible he cyc
  have mem : axis v ∈ V := (show axis v ∈ V ∩ upperAxis by rw [sec]; exact mem_singleton _).1
  have within := near mem
  have ok : v ∈ J := by
    rcases within with (bad|bad)|good
    · exact False.elim (bad rfl)
    · exact False.elim (r.upper_pos.not_gt bad)
    · exact good
  have ident := hJ ok ((lowerHit_eq r).trans (lowerHit_eq l).symm)
  change v=h at ident
  have shared : axis h ∈ O := (show axis h ∈ O ∩ upperAxis by rw [mark]; exact mem_singleton _).1
  exact periodic_orbits_eq_of_intersection cyc orbit ⟨axis v,mem,ident ▸ shared⟩

/-- An analytic return gap with a nonzero test in the same connected set
has isolated physical orbit images at its matched positive-axis marks. -/
theorem isolated_orbit_of_analytic_gap {P : ℝ[X]} {ε h : ℝ} {O : Set Plane} {S : Set ℝ}
    (divisible : X^2 ∣ P) (he : 0 < ε) (orbit : PeriodicOrbit (field P ε) O)
    (mark : O ∩ upperAxis={axis h}) (hs : h ∈ S) (connected : IsPreconnected S)
    (analytic : AnalyticOnNhd ℝ (fun u => lowerHit (field P ε) 1 u-lowerHit (field P ε) (-1) u) S)
    (test : ∃ v ∈ S, lowerHit (field P ε) 1 v ≠ lowerHit (field P ε) (-1) v) :
    IsolatedOrbit (field P ε) O := by
  apply isolated_orbit_of_isolated_match divisible he orbit mark
  by_contra! recurrent
  obtain ⟨v,hv,ne⟩ := test
  have freq : ∃ᶠ u in 𝓝[≠] h, lowerHit (field P ε) 1 u-lowerHit (field P ε) (-1) u=0 := by
    rw [frequently_nhdsWithin_iff]
    exact recurrent.mono (fun u hu => ⟨sub_eq_zero.mpr hu.1,hu.2⟩)
  have same := analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero connected hs freq
  exact ne (sub_eq_zero.mp (same hv))

end SparseLienard
