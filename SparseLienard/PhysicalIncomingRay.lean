module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.InwardClock
public import SparseLienard.IncomingEstimates

public section

/-! One physical-time incoming trajectory for the entire radial graph.
Its backward endpoint is at a finite time, with unbounded radius and the
prescribed ordinate. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory Hilbert16Target
open scoped Topology

theorem IncomingGraph.clock_integrable {q y : ℝ → ℝ} {ε h c d K : ℝ}
    (Y : IncomingGraph q ε h y) (qc : ContinuousOn q (Ici 0)) (he : 0≤ε)
    (hc : 0<c) (hd : 1<d) (tail : ∀ x≥K, c*x^d≤q x) :
    IntegrableOn (fun x => (q x-y x)⁻¹) (Ioi 0) := by
  have con := (qc.sub Y.graph.continuous).inv₀ (fun x hx => (sub_pos.mpr (Y.graph.below x hx)).ne')
  obtain ⟨R,pos,kr,tall⟩ := ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop K).and
    (eventually_tail_dominates_height hc (by linarith : 0<d) h))).exists
  rw [← Ioc_union_Ioi_eq_Ioi pos.le]
  apply IntegrableOn.union ((con.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  apply ((integrableOn_Ioi_rpow_of_lt (by linarith : -d < -1) pos).const_mul (2/c)).mono'
    ((con.mono (show Ioi R ⊆ Ici 0 from fun x hx => pos.le.trans hx.le)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := R))] with x hx
  have xp := pos.trans hx
  have gp := sub_pos.mpr (Y.graph.below x xp.le)
  have pr := Real.rpow_pos_of_pos xp d
  have mon := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pos.le hx.le (by linarith : 0≤d)) hc.le
  have den : c*x^d ≤ 2*(q x-y x) := by linarith [tail x (kr.trans hx.le),Y.le_height he xp.le]
  change |(q x-y x)⁻¹|≤_
  rw [abs_of_pos (inv_pos.mpr gp), Real.rpow_neg xp.le]
  calc
    _ ≤ 2/(c*x^d) := by rw [← one_div]; apply (div_le_div_iff₀ gp (mul_pos hc pr)).mpr; linarith
    _ = _ := by ring

/-- A single physical trajectory enters from infinity and reaches the
lower axis. The interval and the velocity use the same side orientation as
`HalfFlight`. Time zero is the axis arrival. -/
theorem IncomingGraph.physical_ray {P : ℝ[X]} {ε σ h c d K : ℝ} {y : ℝ → ℝ}
    (Y : IncomingGraph (fun x => P.eval (σ*x)) ε h y) (unit : σ*σ=1)
    (he : 0≤ε) (hc : 0<c) (hd : 1<d) (tail : ∀ x≥K, c*x^d≤P.eval (σ*x)) :
    ∃ T>0, ∃ γ : ℝ → Plane,
      T=(∫ x in Ioi 0, (P.eval (σ*x)-y x)⁻¹) ∧
      IsIntegralCurveOn γ (fun _ z => σ • fieldValue (field P ε) z) (Ioc (-T) 0) ∧
      γ 0=axis (y 0) ∧ StrictAntiOn (fun t => σ*γ t 0) (Ioc (-T) 0) ∧
      (∀ t ∈ Ioc (-T) 0, γ t 1=y (σ*γ t 0)) ∧
      Tendsto (fun t => σ*γ t 0) (𝓝[>] (-T)) atTop ∧
      Tendsto (fun t => γ t 1) (𝓝[>] (-T)) (𝓝 h) := by
  let q := fun x : ℝ => P.eval (σ*x)
  let f := fun x => (q x-y x)⁻¹
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  have fp (x : ℝ) (hx : 0≤x) : 0<f x := inv_pos.mpr (sub_pos.mpr (Y.graph.below x hx))
  have fc : ContinuousOn f (Ici 0) := (qc.continuousOn.sub Y.graph.continuous).inv₀
    (fun x hx => (sub_pos.mpr (Y.graph.below x hx)).ne')
  let F := fun r : ℝ => ∫ u in (0:ℝ)..r, f (max 0 u)
  have fd (r : ℝ) : HasDerivAt F (f (max 0 r)) r := ((fc.comp_continuous (continuous_const.max continuous_id)
    (fun t => le_max_left (0:ℝ) t)).integral_hasStrictDerivAt 0 r).hasDerivAt
  have inc : StrictMono F := strictMono_of_deriv_pos fun r => by rw [(fd r).deriv]; exact fp _ (le_max_left _ _)
  have F0 : F 0=0 := by simp [F]
  have agree (r : ℝ) (hr : 0≤r) : F r=∫ u in (0:ℝ)..r, f u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr]; exact fun u hu => congrArg f (max_eq_right hu.1)
  let T := ∫ x in Ioi 0, f x
  have lim : Tendsto F atTop (𝓝 T) := (intervalIntegral_tendsto_integral_Ioi 0
    (Y.clock_integrable qc.continuousOn he hc hd tail) tendsto_id).congr'
    ((eventually_ge_atTop (0:ℝ)).mono fun r hr => (agree r hr).symm)
  have ltT (r : ℝ) : F r<T := by
    apply (inc (show r<r+1 by linarith)).trans_le
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    exact (eventually_ge_atTop (r+1)).mono fun v hv => inc.monotone hv
  have tp := F0 ▸ ltT 0
  let r := fun t : ℝ => Function.invFun F (-t)
  let γ := fun t => ![σ*r t,y (r t)]
  have rad (t : ℝ) : σ*γ t 0 = r t := by simp [γ,← mul_assoc,unit]
  have small (R : ℝ) (rp : 0<R) :
      IsIntegralCurveOn γ (fun _ z => σ • fieldValue (field P ε) z) (Icc (-(F R)) 0) ∧
      ∀ t ∈ Icc (-(F R)) 0, F (r t) = -t := by
    obtain ⟨U,up,z,eq,ode,_,stop,dec,data⟩ := (Y.graph.mono Icc_subset_Ici_self).physical_segment_clock unit rp
    rw [← agree R rp.le] at eq
    subst U
    have mem (t : ℝ) (ht : t ∈ Icc (-(F R)) 0) : F R+t ∈ Icc 0 (F R) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have clock (t : ℝ) (ht : t ∈ Icc (-(F R)) 0) : F (σ*z (F R+t) 0) = -t := by
      have tm := mem t ht
      have bound := dec.antitoneOn tm (right_mem_Icc.mpr up.le) tm.2
      rw [stop] at bound
      have r0 : 0≤σ*z (F R+t) 0 := by simpa using bound
      rw [agree _ r0,(data _ tm).2]; ring
    have radiusEq (t : ℝ) (ht : t ∈ Icc (-(F R)) 0) : r t=σ*z (F R+t) 0 :=
      (congrArg (Function.invFun F) (clock t ht).symm).trans (Function.leftInverse_invFun inc.injective _)
    have pathEq (t : ℝ) (ht : t ∈ Icc (-(F R)) 0) : γ t=z (F R+t) := by
      ext i; fin_cases i
      · change σ*r t=z (F R+t) 0
        rw [radiusEq t ht,← mul_assoc,unit,one_mul]
      · change y (r t)=z (F R+t) 1
        rw [radiusEq t ht]; exact (data _ (mem t ht)).1.symm
    refine ⟨?_,fun t ht => (congrArg F (radiusEq t ht)).trans (clock t ht)⟩
    intro t ht
    rw [pathEq t ht]
    have d := (ode _ (mem t ht)).scomp t ((hasDerivAt_id t).const_add (F R)).hasDerivWithinAt mem
    simp only [one_smul] at d
    exact d.congr_of_mem pathEq ht
  have cut (t : ℝ) (ht : t ∈ Ioc (-T) 0) : ∃ R>0, -t<F R :=
    ((eventually_gt_atTop (0:ℝ)).and (lim.eventually (Ioi_mem_nhds (by linarith [ht.1] : -t<T)))).exists
  have value (t : ℝ) (ht : t ∈ Ioc (-T) 0) : F (r t) = -t := by
    obtain ⟨R,rp,tr⟩ := cut t ht
    exact (small R rp).2 t ⟨by linarith,ht.2⟩
  have radLimit : Tendsto r (𝓝[>] (-T)) atTop := by
    apply tendsto_atTop.mpr
    intro M
    have near := Ioo_mem_nhdsGT (neg_lt_neg (ltT (max 0 M)))
    have nonneg := F0 ▸ inc.monotone (le_max_left 0 M)
    filter_upwards [near] with t ht
    have eq := value t ⟨ht.1,by linarith [ht.2]⟩
    apply (le_max_right 0 M).trans
    exact inc.le_iff_le.mp (by rw [eq]; linarith [ht.2])
  refine ⟨T,tp,γ,rfl,?_,?_,?_,fun t _ => by rw [rad]; rfl,?_,Y.atInfinity.comp radLimit⟩
  · intro t ht
    obtain ⟨R,rp,tr⟩ := cut t ht
    apply ((small R rp).1 t ⟨by linarith,ht.2⟩).mono_of_mem_nhdsWithin
    change (Ici (-(F R)) ∩ Iic 0) ∈ 𝓝[Ioc (-T) 0] t
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (by linarith : -(F R)<t)))
      (mem_of_superset self_mem_nhdsWithin Ioc_subset_Iic_self)
  · have rz : r 0=0 := by
      change Function.invFun F (-0)=0
      simpa only [neg_zero,F0] using Function.leftInverse_invFun inc.injective 0
    simp [γ,rz,axis]
  · intro t ht u hu tu
    change σ*γ u 0<σ*γ t 0
    rw [rad,rad]
    exact inc.lt_iff_lt.mp (by rw [value u hu,value t ht]; exact neg_lt_neg tu)
  · simpa only [rad] using radLimit

/-- Under the double-zero and growth hypotheses of Lemma 2.3, every
prescribed height is attained by a unique radial graph and one trajectory
on its whole incoming time interval. -/
theorem prescribed_height_physical_solution {P : ℝ[X]} {ε σ c d K : ℝ}
    (zero : P.eval 0=0) (slope : P.derivative.eval 0=0) (unit : σ*σ=1)
    (he : 0<ε) (hc : 0<c) (hd : 2<d) (tail : ∀ x≥K, c*x^d≤P.eval (σ*x)) (h : ℝ) :
    ∃ y : ℝ → ℝ, IncomingGraph (fun x => P.eval (σ*x)) ε h y ∧
      (∀ z, IncomingGraph (fun x => P.eval (σ*x)) ε h z → EqOn y z (Ici 0)) ∧
      ∃ T>0, ∃ γ : ℝ → Plane, T=(∫ x in Ioi 0, (P.eval (σ*x)-y x)⁻¹) ∧
        IsIntegralCurveOn γ (fun _ z => σ • fieldValue (field P ε) z) (Ioc (-T) 0) ∧
        γ 0=axis (y 0) ∧ StrictAntiOn (fun t => σ*γ t 0) (Ioc (-T) 0) ∧
        (∀ t ∈ Ioc (-T) 0, γ t 1=y (σ*γ t 0)) ∧
        Tendsto (fun t => σ*γ t 0) (𝓝[>] (-T)) atTop ∧
        Tendsto (fun t => γ t 1) (𝓝[>] (-T)) (𝓝 h) := by
  obtain ⟨y,Y⟩ := incoming_graph_exists ((double_zero_iff P).mpr ⟨zero,slope⟩) he unit hc hd tail h
  exact ⟨y,Y,fun _ Z => Y.unique he.le (P.continuous.comp (continuous_const.mul continuous_id)).continuousOn Z,
    Y.physical_ray unit he.le hc (by linarith) tail⟩

end SparseLienard
