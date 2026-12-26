module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.RunningMinimum

@[expose] public section

/-! The cost of replacing a Lipschitz profile by its suffix minimum.
All derivatives and integrals are taken in the horizontal coordinate
of the profile, including the slow coordinate u in the application. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory
open scoped Topology NNReal

/-- Squared slope removed by the inward envelope on a finite interval. -/
def riseLoss (p : ℝ → ℝ) (a c : ℝ) :=
  ∫ x in Ioo a c, (deriv p x)^2-(deriv (suffixMin p c) x)^2

private theorem suffix_below {p : ℝ → ℝ} {a c x : ℝ}
    (pc : ContinuousOn p (Icc a c)) (hx : x∈Icc a c) : suffixMin p c x≤p x := by
  obtain ⟨z,_,eq,least⟩ := suffixMin_attained hx.2 (pc.mono (Icc_subset_Icc_left hx.1))
  rw [← eq]; exact least x (left_mem_Icc.mpr hx.2)

/-- At a differentiability point of both functions, a contact point
is a local minimum of their difference. At a noncontact point the
minimizer lies strictly to the right, making the envelope locally maximal. -/
theorem suffixMin_deriv_cases {p : ℝ → ℝ} {a c x : ℝ} (pc : ContinuousOn p (Icc a c))
    (hx : x∈Ioo a c) (pd : DifferentiableAt ℝ p x) (ld : DifferentiableAt ℝ (suffixMin p c) x) :
    (suffixMin p c x<p x → deriv (suffixMin p c) x=0) ∧
    (¬suffixMin p c x<p x → deriv (suffixMin p c) x=deriv p x) := by
  have near := Icc_mem_nhds hx.1 hx.2
  constructor
  · intro lt
    obtain ⟨v,hv,eq,_⟩ := suffixMin_attained hx.2.le (pc.mono (Icc_subset_Icc_left hx.1.le))
    have xv : x<v := lt_of_le_of_ne hv.1 (by intro h; subst v; linarith)
    apply IsLocalMax.deriv_eq_zero
    filter_upwards [near,Iio_mem_nhds xv] with y hy yv
    obtain ⟨z,_,ez,least⟩ := suffixMin_attained hy.2 (pc.mono (Icc_subset_Icc_left hy.1))
    exact ez ▸ eq ▸ least v ⟨le_of_lt yv,hv.2⟩
  · intro he
    have eq := le_antisymm (suffix_below pc ⟨hx.1.le,hx.2.le⟩) (le_of_not_gt he)
    have loc : IsLocalMin (fun y => p y-suffixMin p c y) x := by
      filter_upwards [near] with y hy
      change p x-suffixMin p c x≤p y-suffixMin p c y
      rw [eq,sub_self]; exact sub_nonneg.mpr (suffix_below pc hy)
    have id := (pd.hasDerivAt.sub ld.hasDerivAt).deriv
    have z : deriv (p-suffixMin p c) x=0 := loc.deriv_eq_zero
    linarith

/-- Exact noncontact loss and the factor-two bound with any essential
upper bound M on the slope. The endpoint term from integration is
(p-l)(c)-(p-l)(a), which is nonpositive even at an initial dip. -/
theorem rising_arc_loss {p : ℝ → ℝ} {a c M : ℝ} {K : ℝ≥0} (ac : a≤c)
    (lip : LipschitzOnWith K p (Icc a c)) (mn : 0≤M)
    (bound : ∀ᵐ x ∂volume.restrict (Ioo a c), |deriv p x|≤M) :
    let N := {x ∈ Ioo a c | suffixMin p c x<p x}
    riseLoss p a c=(∫ x in N, (deriv p x)^2) ∧ 0≤riseLoss p a c ∧
      riseLoss p a c≤2*M*(∫ x in Ioo a c, max (-(deriv p x)) 0) := by
  let l := suffixMin p c
  let D := Ioo a c
  let N := {x ∈ D | l x<p x}
  have ll : LipschitzOnWith K l (Icc a c) := suffixMin_lipschitz lip
  have absP := (uIcc_of_le ac ▸ lip : LipschitzOnWith K p (uIcc a c)).absolutelyContinuousOnInterval
  have absL := (uIcc_of_le ac ▸ ll : LipschitzOnWith K l (uIcc a c)).absolutelyContinuousOnInterval
  have op : IsOpen N := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have d : x∈Ioo a c := hx.1
    have near := Icc_mem_nhds d.1 d.2
    have pc := (lip.continuousOn.continuousAt near)
    have lc := (ll.continuousOn.continuousAt near)
    exact Filter.inter_mem (Ioo_mem_nhds d.1 d.2) (lc.eventually_lt pc hx.2)
  have nd : N⊆D := fun x hx => hx.1
  have dm : MeasurableSet D := measurableSet_Ioo
  have inD := ae_restrict_mem (μ := volume) dm
  have cases : ∀ᵐ x ∂volume.restrict D,
      (l x<p x → deriv l x=0) ∧ (¬l x<p x → deriv l x=deriv p x) := by
    filter_upwards [inD,ae_restrict_of_ae absP.ae_differentiableAt,
      ae_restrict_of_ae absL.ae_differentiableAt] with x hx pd ld
    have ix : x∈uIcc a c := by rw [uIcc_of_le ac]; exact ⟨hx.1.le,hx.2.le⟩
    exact suffixMin_deriv_cases lip.continuousOn hx (pd ix) (ld ix)
  have equality : riseLoss p a c=(∫ x in N, (deriv p x)^2) := by
    unfold riseLoss
    change (∫ x in D, (deriv p x)^2-(deriv l x)^2)=_
    calc
      _ = ∫ x in D, N.indicator (fun z => (deriv p z)^2) x := by
        apply integral_congr_ae
        filter_upwards [cases,inD] with x hc hx
        by_cases h : l x<p x
        · rw [indicator_of_mem (show x∈N from ⟨hx,h⟩),hc.1 h]; ring
        · rw [indicator_of_notMem (show x∉N from fun m => h m.2),hc.2 h,sub_self]
      _ = _ := by rw [integral_indicator op.measurableSet,Measure.restrict_restrict op.measurableSet,inter_eq_left.mpr nd]
  have di {f : ℝ → ℝ} (absF : AbsolutelyContinuousOnInterval f a c) :
      IntegrableOn (deriv f) D ∧ (∫ x in D, deriv f x)=f c-f a := by
    have i := absF.intervalIntegrable_deriv.1
    refine ⟨i.mono_set Ioo_subset_Ioc_self,?_⟩
    dsimp only [D]
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := c))]
    exact (intervalIntegral.integral_of_le ac).symm.trans absF.integral_deriv_eq_sub
  obtain ⟨ip,fp⟩ := di absP
  obtain ⟨il,fl⟩ := di absL
  have im : IntegrableOn (fun x => max (-(deriv p x)) 0) D := ip.neg.sup (integrable_zero _ _ _)
  have ni : IntegrableOn (fun x => (deriv p x)^2) N := by
    have fin : volume N<⊤ := (measure_mono nd).trans_lt (by simp [D,Real.volume_Ioo])
    apply (integrableOn_const (C := M^2) fin.ne).mono'
      ((measurable_deriv p).pow_const 2).aestronglyMeasurable
    filter_upwards [ae_mono (Measure.restrict_mono_set volume nd) bound] with x bx
    change |(deriv p x)^2|≤M^2
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (deriv p x)) bx 2
  have leftI : Integrable (N.indicator (fun x => (deriv p x)^2)) (volume.restrict D) := by
    apply (integrable_indicator_iff op.measurableSet).mpr
    simpa only [IntegrableOn,Measure.restrict_restrict op.measurableSet,inter_eq_left.mpr nd] using ni
  have point : ∀ᵐ x ∂volume.restrict D, N.indicator (fun z => (deriv p z)^2) x≤
      M*((deriv p x-deriv l x)+2*max (-(deriv p x)) 0) := by
    filter_upwards [inD,cases,bound] with x hx hc bx
    by_cases h : l x<p x
    · rw [indicator_of_mem (show x∈N from ⟨hx,h⟩),hc.1 h,sub_zero]
      have sq := mul_le_mul_of_nonneg_right bx (abs_nonneg (deriv p x))
      rcases le_total 0 (deriv p x) with hp|hp
      · rw [max_eq_right (neg_nonpos.mpr hp),abs_of_nonneg hp] at *; linarith only [sq]
      · rw [max_eq_left (neg_nonneg.mpr hp),abs_of_nonpos hp] at *; linarith only [sq]
    · rw [indicator_of_notMem (show x∉N from fun m => h m.2),hc.2 h,sub_self,zero_add]
      exact mul_nonneg mn (mul_nonneg (by norm_num) (le_max_right _ _))
  have i2 := im.const_mul 2
  have cmp := integral_mono_ae leftI (((ip.sub il).add i2).const_mul M) point
  rw [integral_indicator op.measurableSet,Measure.restrict_restrict op.measurableSet,inter_eq_left.mpr nd,
    integral_const_mul] at cmp
  change (∫ x in N,(deriv p x)^2)≤M*(∫ x in D, (deriv p x-deriv l x)+2*max (-(deriv p x)) 0) at cmp
  have diffI : Integrable (fun x => deriv p x-deriv l x) (volume.restrict D) := ip.sub il
  rw [integral_add diffI i2,integral_sub ip il,integral_const_mul,fp,fl] at cmp
  have endEq : l c=p c := by simp [l,suffixMin]
  have startLe := suffix_below lip.continuousOn (left_mem_Icc.mpr ac)
  refine ⟨equality,equality ▸ setIntegral_nonneg op.measurableSet (fun x _ => sq_nonneg _),?_⟩
  rw [equality]
  change l a≤p a at startLe
  rw [endEq] at cmp
  linarith only [cmp,mul_le_mul_of_nonneg_left startLe mn]

end SparseLienard
