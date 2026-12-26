module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.InwardRadius

public section

/-! Physical time on a strictly inward radial graph. Inverting the time
integral gives a trajectory of the literal polynomial vector field on the
closed time segment, with the same orientation convention as `HalfFlight`. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target
open scoped Topology

/-- Continuous velocity on a closed time interval extends an interior
ODE to the one-sided derivative at both endpoints. -/
theorem hasDerivWithinAt_closed_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f v : ℝ → E} {a b : ℝ} (ab : a<b)
    (fc : ContinuousOn f (Icc a b)) (vc : ContinuousOn v (Icc a b))
    (ode : ∀ t ∈ Ioo a b, HasDerivAt f (v t) t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt f (v t) (Icc a b) t := by
  have diff : DifferentiableOn ℝ f (Ioo a b) := fun t ht => (ode t ht).differentiableAt.differentiableWithinAt
  intro t ht
  rcases ht.1.eq_or_lt with rfl|left
  · have near := Ioo_mem_nhdsGT ab
    have dv : Tendsto (deriv f) (𝓝[>] a) (𝓝 (v a)) := by
      apply ((vc a ht).mono_of_mem_nhdsWithin (mem_of_superset near Ioo_subset_Icc_self)).congr'
      filter_upwards [near] with x hx using (ode x hx).deriv.symm
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv diff ((fc a ht).mono Ioo_subset_Icc_self) near dv).mono
      Icc_subset_Ici_self
  rcases ht.2.eq_or_lt with rfl|right
  · have near := Ioo_mem_nhdsLT ab
    have dv : Tendsto (deriv f) (𝓝[<] t) (𝓝 (v t)) := by
      apply ((vc t ht).mono_of_mem_nhdsWithin (mem_of_superset near Ioo_subset_Icc_self)).congr'
      filter_upwards [near] with x hx using (ode x hx).deriv.symm
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv diff ((fc t ht).mono Ioo_subset_Icc_self) near dv).mono
      Icc_subset_Iic_self
  exact (ode t ⟨left,right⟩).hasDerivWithinAt

/-- Every radius between the terminal cut and zero occurs once along an
actual inward trajectory. Its arrival ordinate equals the radial intercept.
The factor `σ` reverses time on the left exactly as for a physical half-flight. -/
theorem InwardGraphOn.physical_segment_clock {P : ℝ[X]} {ε σ R : ℝ} {y : ℝ → ℝ}
    (G : InwardGraphOn (fun x => P.eval (σ*x)) ε (Icc 0 R) y) (unit : σ*σ=1) (hR : 0<R) :
    ∃ T > (0:ℝ), ∃ γ : ℝ → Plane,
      T=(∫ x in (0:ℝ)..R, (P.eval (σ*x)-y x)⁻¹) ∧
      IsIntegralCurveOn γ (fun _ z => σ • fieldValue (field P ε) z) (Icc 0 T) ∧
      γ 0=![σ*R,y R] ∧ γ T=axis (y 0) ∧
      StrictAntiOn (fun t => σ*γ t 0) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, γ t 1=y (σ*γ t 0) ∧
        (∫ x in (0:ℝ)..(σ*γ t 0), (P.eval (σ*x)-y x)⁻¹)=T-t := by
  let gap := fun x : ℝ => P.eval (σ*x)-y x
  let I := Icc (0:ℝ) R
  have gp (x : ℝ) (hx : x∈I) : 0<gap x := sub_pos.mpr (G.below x hx)
  have gc : ContinuousOn gap I :=
    (P.continuous.comp (continuous_const.mul continuous_id)).continuousOn.sub G.continuous
  let clip := fun x => max 0 (min R x)
  have cc : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have mem (x : ℝ) : clip x ∈ I := ⟨le_max_left _ _,max_le hR.le (min_le_left _ _)⟩
  have fixed (x : ℝ) (hx : x∈I) : clip x=x := by simp [clip,min_eq_right hx.2,max_eq_right hx.1]
  let F := fun u => ∫ x in (0:ℝ)..u, (gap (clip x))⁻¹
  have dF (u : ℝ) : HasDerivAt F (gap (clip u))⁻¹ u :=
    (((gc.inv₀ (fun x hx => (gp x hx).ne')).comp_continuous cc mem).integral_hasStrictDerivAt 0 u).hasDerivAt
  have fc : Continuous F := continuous_iff_continuousAt.mpr fun u => (dF u).continuousAt
  have strict : StrictMono F := strictMono_of_deriv_pos (fun x => by rw [(dF x).deriv]; exact inv_pos.mpr (gp _ (mem x)))
  have F0 : F 0=0 := by simp [F]
  let T := F R
  have Tpos : 0<T := F0 ▸ strict hR
  obtain ⟨g,gc',inv,left⟩ := compact_coordinate_inverse hR fc.continuousOn (strict.strictMonoOn _)
  rw [F0] at inv
  have g0 : g 0=0 := by simpa only [F0] using left 0 (left_mem_Icc.mpr hR.le)
  have gT : g T=R := left R (right_mem_Icc.mpr hR.le)
  let r := fun t => g (T-t)
  have rc : Continuous r := gc'.comp (continuous_const.sub continuous_id)
  have rev (t : ℝ) (ht : t ∈ Icc 0 T) : T-t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have rm (t : ℝ) (ht : t ∈ Icc 0 T) := (inv _ (rev t ht)).1
  have Fr (t : ℝ) (ht : t ∈ Icc 0 T) : F (r t)=T-t := (inv _ (rev t ht)).2
  have r0 : r 0=R := by simpa [r] using gT
  have rT : r T=0 := by simpa [r] using g0
  have dec : StrictAntiOn r (Icc 0 T) := by
    intro s hs t ht st
    apply strict.lt_iff_lt.mp
    rw [Fr _ ht,Fr _ hs]; linarith
  let γ := fun t => ![σ*r t, y (r t)]
  have xc : ContinuousOn γ (Icc 0 T) := by
    apply continuousOn_pi.mpr
    intro i; fin_cases i
    · exact (continuous_const.mul rc).continuousOn
    · exact G.continuous.comp rc.continuousOn rm
  have rad (t : ℝ) : σ*γ t 0=r t := by simp [γ,← mul_assoc,unit]
  refine ⟨T,Tpos,γ,?_,?_,?_,?_,?_,?_⟩
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hR.le]
    exact fun x hx => congrArg (fun z => (gap z)⁻¹) (fixed x hx)
  · have smooth : Continuous (fieldValue (field P ε)) := continuous_pi
      fun i => (AnalyticOnNhd.eval_mvPolynomial ((field P ε) i)).contDiff (n := 1) |>.continuous
    have vel : ContinuousOn (fun t => σ • fieldValue (field P ε) (γ t)) (Icc 0 T) :=
      (smooth.comp_continuousOn xc).const_smul σ
    exact hasDerivWithinAt_closed_interval Tpos xc vel (by
      intro t ht
      have tm : t ∈ Icc 0 T := ⟨ht.1.le,ht.2.le⟩
      have inside : r t ∈ interior I := by
        rw [show interior I=Ioo 0 R from interior_Icc]
        exact ⟨rT ▸ dec tm (right_mem_Icc.mpr Tpos.le) ht.2, r0 ▸ dec (left_mem_Icc.mpr Tpos.le) tm ht.1⟩
      have near : ∀ᶠ x in 𝓝 (T-t), F (g x)=x := mem_of_superset
        (Icc_mem_nhds (sub_pos.mpr ht.2) (sub_lt_self _ ht.1)) (fun x hx => (inv x hx).2)
      have dg := HasDerivAt.of_local_left_inverse gc'.continuousAt (dF (r t))
        (inv_ne_zero (gp _ (mem _)).ne') near
      have dr : HasDerivAt r (-(gap (r t))) t := by
        simpa [Function.comp_def, fixed _ (rm t tm), r] using dg.comp t ((hasDerivAt_id t).const_sub T)
      apply hasDerivAt_pi.mpr
      intro i; fin_cases i
      · convert! dr.const_mul σ using 1
        simp [gap,γ]
      · convert! (G.equation _ inside).comp t dr using 1
        change σ*fieldValue (field P ε) (γ t) 1 = _
        rw [field_y]
        change σ*(-ε*(σ*r t)) = ε*r t/gap (r t)* -(gap (r t))
        rw [mul_neg, div_mul_cancel₀ _ (gp _ (rm t tm)).ne']
        linear_combination -ε*r t*unit)
  · simp [γ,r0]
  · simp [γ,rT,axis]
  · simpa only [rad] using dec
  · intro t ht
    rw [rad]
    refine ⟨rfl,?_⟩
    rw [← Fr t ht]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (rm t ht).1]
    exact fun x hx => congrArg (fun z => (gap z)⁻¹) (fixed x ⟨hx.1,hx.2.trans (rm t ht).2⟩).symm

/-- Every radius between the terminal cut and zero occurs once along an
actual inward trajectory. Its arrival ordinate equals the radial intercept.
The factor `σ` reverses time on the left exactly as for a physical half-flight. -/
theorem InwardGraphOn.physical_segment {P : ℝ[X]} {ε σ R : ℝ} {y : ℝ → ℝ}
    (G : InwardGraphOn (fun x => P.eval (σ*x)) ε (Icc 0 R) y) (unit : σ*σ=1) (hR : 0<R) :
    ∃ T > (0:ℝ), ∃ γ : ℝ → Plane,
      T=(∫ x in (0:ℝ)..R, (P.eval (σ*x)-y x)⁻¹) ∧
      IsIntegralCurveOn γ (fun _ z => σ • fieldValue (field P ε) z) (Icc 0 T) ∧
      γ 0=![σ*R,y R] ∧ γ T=axis (y 0) ∧
      StrictAntiOn (fun t => σ*γ t 0) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, γ t 1=y (σ*γ t 0) := by
  obtain ⟨T,tp,γ,eq,ode,start,stop,dec,data⟩ := G.physical_segment_clock unit hR
  exact ⟨T,tp,γ,eq,ode,start,stop,dec,fun t ht => (data t ht).1⟩

end SparseLienard
