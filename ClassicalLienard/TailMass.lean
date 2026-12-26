module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.QuadraticCore
public import ClassicalLienard.Octic

public section

noncomputable section
namespace ClassicalLienard
open Polynomial Set Filter MeasureTheory SparseLienard
open scoped Topology

private theorem dilated_at_zero (P : ℝ[X]) {n : ℕ} (degree : P.natDegree=n) (v : ℝ) :
    dilatedRemainder P n 0 v=P.leadingCoeff*v^n := by
  unfold dilatedRemainder
  rw [Finset.sum_eq_single n]
  · simp [leadingCoeff,degree]
  · intro i hi ine
    have il := le_natDegree_of_mem_supp i hi
    simp [zero_pow (by omega : n-i ≠ 0)]
  · intro absent
    simp [notMem_support_iff.mp absent]

private theorem polynomial_ratio {P : ℝ[X]} (pn : P≠0) {n : ℕ} (degree : P.natDegree=n) :
    Tendsto (fun x : ℝ => P.eval x / x^n) atTop (𝓝 P.leadingCoeff) := by
  have de : P.degree=(X^n : ℝ[X]).degree := by simp [degree_eq_natDegree pn,degree]
  simpa using P.div_tendsto_atTop_leadingCoeff_div_of_degree_eq (Q:=X^n) de

private theorem lower_bound_on_ray {P : ℝ[X]} {m : ℕ} (pd : P.natDegree=m) (top : 0<P.leadingCoeff) :
    ∃ b : ℝ, ∀ x≥0, b≤P.eval x := by
  have nz : P≠0 := fun z => top.ne' (by simp [z])
  obtain ⟨K,above⟩ := ((polynomial_ratio nz pd).eventually_const_lt top).and (eventually_gt_atTop (0:ℝ)) |>.exists_forall_of_atTop
  let R := max K 1
  obtain ⟨a,_,least⟩ := (isCompact_Icc (a := (0:ℝ)) (b := R)).exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one.trans (le_max_right ..))) P.continuous.continuousOn
  refine ⟨min 0 (P.eval a),fun x xp => ?_⟩
  rcases le_total x R with inner|outer
  · exact (min_le_right ..).trans (least ⟨xp,inner⟩)
  · obtain ⟨ratio,positive⟩ := above x ((le_max_left ..).trans outer)
    have value : 0<P.eval x := by simpa using (lt_div_iff₀ (pow_pos positive m)).mp ratio
    exact (min_le_left ..).trans value.le

private theorem rescaled_density_limit {P M C : ℝ[X]} {m j : ℕ}
    (pd : P.natDegree=m) (md : M.natDegree=m) (cd : C.natDegree=j)
    (hm : 2 < m) (jm : j < m) (cp : 0<P.leadingCoeff) (lc : M.leadingCoeff=P.leadingCoeff) (cn : C≠0) :
    let f := fun t v : ℝ => v*dilatedRemainder C j t v /
      ((1+dilatedRemainder P m t v)*(1+dilatedRemainder M m t v))
    Tendsto (fun S : ℝ => ∫ v in Ioi (0:ℝ), f S⁻¹ v) atTop
      (𝓝 (C.leadingCoeff * ∫ v in Ioi (0:ℝ), v^(j+1)/(1+P.leadingCoeff*v^m)^2)) := by
  intro f
  let c := P.leadingCoeff/2
  let b := |C.leadingCoeff|+1
  have pos : 0<c := half_pos cp
  have bn : 0≤b := by dsimp [b]; positivity
  have pl (A : ℝ[X]) (ad : A.natDegree=m) (lead : A.leadingCoeff=P.leadingCoeff) :
      ∀ᶠ x : ℝ in atTop, c*x^m ≤ A.eval x := by
    have nz : A≠0 := fun z => cp.ne' (by simp [← lead,z])
    have conv := polynomial_ratio nz ad
    rw [lead] at conv
    filter_upwards [conv.eventually_const_lt (half_lt_self cp),eventually_gt_atTop (0:ℝ)] with x h xp
    exact ((lt_div_iff₀ (pow_pos xp _)).mp h).le
  have oddBound : ∀ᶠ x : ℝ in atTop, |C.eval x| ≤ b*x^j := by
    filter_upwards [(polynomial_ratio cn cd).abs.eventually_lt_const (lt_add_one |C.leadingCoeff|),eventually_gt_atTop (0:ℝ)] with x h xp
    rw [abs_div,abs_of_pos (pow_pos xp j)] at h
    exact ((div_lt_iff₀ (pow_pos xp _)).mp h).le
  obtain ⟨K,all⟩ := ((pl P pd rfl).and ((pl M md lc).and oddBound)).exists_forall_of_atTop
  have integral := halfLineIntegral_tendsto_of_power_tail tendsto_inv_atTop_zero f (fun v hv => by
    have den : 0<1+P.leadingCoeff*v^m := by positivity
    exact (continuous_snd.mul (dilatedRemainder_continuous C j)).continuousAt.div
      (((continuous_const.add (dilatedRemainder_continuous P m)).mul
        (continuous_const.add (dilatedRemainder_continuous M m))).continuousAt)
      (by simpa [dilated_at_zero P pd,dilated_at_zero M md,lc] using mul_ne_zero den.ne' den.ne'))
    (fun t => by
      have dc (A : ℝ[X]) (n : ℕ) : Continuous (dilatedRemainder A n t) :=
        (dilatedRemainder_continuous A n).comp (continuous_const.prodMk continuous_id : Continuous (fun x : ℝ => (t,x)))
      exact (measurable_id.mul (dc C j).measurable).div
        ((measurable_const.add (dc P m).measurable).mul (measurable_const.add (dc M m).measurable)))
    (K:=1) (c:=b/c^2) (d:=(j:ℝ)+1-2*m) zero_lt_one
    (by exact_mod_cast (show (j:ℤ)+1-2*m < -1 by omega))
    (by
      filter_upwards [eventually_ge_atTop K,eventually_gt_atTop (0:ℝ)] with S large sp v vp
      have vp' : 0<v := zero_lt_one.trans_le vp
      have big := all (S*v) (large.trans (le_mul_of_one_le_right sp.le vp))
      have floor {A : ℝ[X]} (ad : A.natDegree=m) (ok : c*(S*v)^m≤A.eval (S*v)) :
          c*v^m ≤ dilatedRemainder A m S⁻¹ v := by
        rw [dilatedRemainder_inverse ad.le sp]; apply (le_div_iff₀ (pow_pos sp _)).mpr
        simpa only [mul_pow,mul_comm _ (S^m),mul_assoc,mul_left_comm] using ok
      have odd : |dilatedRemainder C j S⁻¹ v|≤b*v^j := by
        rw [dilatedRemainder_inverse cd.le sp,abs_div,abs_of_pos (pow_pos sp j)]
        apply (div_le_iff₀ (pow_pos sp _)).mpr
        simpa only [mul_pow,mul_comm _ (S^j),mul_assoc,mul_left_comm] using big.2.2
      have ok : 0<1+c*v^m := by positivity
      have p := add_le_add_right (floor pd big.1) 1
      have q := add_le_add_right (floor md big.2.1) 1
      have cmp : (1+c*v^m)^2≤(1+dilatedRemainder P m S⁻¹ v)*(1+dilatedRemainder M m S⁻¹ v) := by
        rw [pow_two]; exact mul_le_mul p q ok.le (ok.trans_le p).le
      have tail := depth_density_power_bound (Q:=dilatedRemainder C j S⁻¹ v) (E:=c*v^m)
        (d:=m) (p:=j) (H:=1) (m:=1) (A:=1) vp' zero_lt_one zero_lt_one le_rfl pos bn
        (by simp) (by simpa using odd)
      change |v*dilatedRemainder C j S⁻¹ v / _| ≤ _
      rw [abs_div,abs_of_pos ((sq_pos_of_pos ok).trans_le cmp)]
      rw [abs_div,abs_of_pos (sq_pos_of_pos ok),div_one] at tail
      exact (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos ok) cmp).trans tail)
  convert! integral using 2
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v _
  simp only [f,dilated_at_zero P pd,dilated_at_zero M md,dilated_at_zero C cd,lc,pow_succ]
  ring

theorem radialMass_integrable_of_degree {P : ℝ[X]} {m : ℕ} {k : ℝ}
    (deg : P.natDegree=m) (hm : 2 < m) (top : 0<P.leadingCoeff) (kn : k≤0) (above : ∀ x≥0, k<P.eval x) :
    IntegrableOn (fun x : ℝ => x/(P.eval x-k)) (Ioi 0) := by
  have lim := polynomial_ratio (leadingCoeff_ne_zero.mp top.ne') deg
  obtain ⟨K,h⟩ := (lim.eventually_const_lt (half_lt_self top)).and (eventually_gt_atTop (0:ℝ)) |>.exists_forall_of_atTop
  refine radialMass_integrable P.continuous kn above (half_pos top) (by exact_mod_cast hm : (2:ℝ) < m) (K:=K) ?_
  intro x hx
  obtain ⟨q,xp⟩ := h x hx
  rw [Real.rpow_natCast]
  exact ((lt_div_iff₀ (pow_pos xp _)).mp q).le

/-- The negative-entrance asymptotic of Lemma 3.2(i), for the actual
difference of the two convergent improper radial integrals. -/
theorem negative_mass_asymptotic {E C : ℝ[X]} {m j : ℕ}
    (ed : E.natDegree=m) (cd : C.natDegree=j) (hm : 2 < m) (jm : j < m)
    (cp : 0<E.leadingCoeff) (cn : C≠0) :
    Tendsto (fun w : ℝ => w^((2:ℝ)-(j+2)/m) *
      (radialMass (E+C).eval (-w)-radialMass (E-C).eval (-w))) atTop
      (𝓝 (-2*C.leadingCoeff * ∫ v in Ioi (0:ℝ), v^(j+1)/(1+E.leadingCoeff*v^m)^2)) := by
  let P := E+C
  let M := E-C
  have low : C.natDegree<E.natDegree := by omega
  have pd : P.natDegree=m := (natDegree_add_eq_left_of_natDegree_lt low).trans ed
  have md : M.natDegree=m := (natDegree_sub_eq_left_of_natDegree_lt low).trans ed
  have pl : P.leadingCoeff=E.leadingCoeff := leadingCoeff_add_of_degree_lt' (degree_lt_degree low)
  have ml : M.leadingCoeff=E.leadingCoeff := leadingCoeff_sub_of_degree_lt (degree_lt_degree low)
  let f := fun t v : ℝ => v*dilatedRemainder C j t v /
    ((1+dilatedRemainder P m t v)*(1+dilatedRemainder M m t v))
  have cv := rescaled_density_limit pd md cd hm jm (pl ▸ cp) (ml.trans pl.symm) cn
  change Tendsto (fun S : ℝ => ∫ v in Ioi (0:ℝ), f S⁻¹ v) _ _ at cv
  let rad := fun w : ℝ => w^((1:ℝ)/m)
  have mp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have rt : Tendsto rad atTop atTop := tendsto_rpow_atTop (div_pos zero_lt_one mp)
  have cv' := (cv.comp rt).const_mul (-2)
  rw [pl,← mul_assoc] at cv'
  obtain ⟨bp,plus⟩ := lower_bound_on_ray pd (pl ▸ cp)
  obtain ⟨bm,minus⟩ := lower_bound_on_ray md (ml ▸ cp)
  apply cv'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (-bp),eventually_gt_atTop (-bm)] with w wp largeP largeM
  let S := rad w
  have sp : 0<S := Real.rpow_pos_of_pos wp _
  have sm : S^m=w := by
    change (w^((1:ℝ)/m))^m=w
    rw [← Real.rpow_natCast,← Real.rpow_mul wp.le,div_mul_cancel₀ _ mp.ne',Real.rpow_one]
  have sc : w^((2:ℝ)-(j+2)/m)=w^2/(S^j*S^2) := by
    rw [Real.rpow_sub wp,Real.rpow_two]
    congr 1
    change w^(((j:ℝ)+2)/m)=(w^((1:ℝ)/m))^j*(w^((1:ℝ)/m))^2
    rw [← pow_add,← Real.rpow_natCast,← Real.rpow_mul wp.le]
    congr 1; push_cast; ring
  have integrable {A : ℝ[X]} (ad : A.natDegree=m) (lead : A.leadingCoeff=E.leadingCoeff) (nn : ∀ x≥0,-w<A.eval x) :=
    radialMass_integrable_of_degree (P:=A) ad hm (lead ▸ cp) (neg_nonpos.mpr wp.le) nn
  let g := fun z : ℝ => z/(P.eval z- -w)-z/(M.eval z- -w)
  have scale := integral_comp_mul_left_Ioi' g 0 sp
  rw [mul_zero,smul_eq_mul] at scale
  change -2*(∫ v in Ioi (0:ℝ), f S⁻¹ v) = _*((∫ z in Ioi (0:ℝ), z/(P.eval z- -w))-(∫ z in Ioi (0:ℝ), z/(M.eval z- -w)))
  rw [← integral_sub (integrable pd pl (fun x hx => lt_of_lt_of_le (by linarith) (plus x hx)))
    (integrable md ml (fun x hx => lt_of_lt_of_le (by linarith) (minus x hx))),sc]
  change _=(w^2/(S^j*S^2))*∫ z in Ioi (0:ℝ), g z
  rw [← scale,← mul_assoc,← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have zpos : 0≤S*v := mul_nonneg sp.le (show 0<v from hv).le
  have denP : 0<P.eval (S*v)+w := by linarith only [plus _ zpos,largeP]
  have denM : 0<M.eval (S*v)+w := by linarith only [minus _ zpos,largeM]
  have difference : P.eval (S*v)-M.eval (S*v)=2*C.eval (S*v) := by simp [P,M]; ring
  dsimp only [f,g]
  rw [dilatedRemainder_inverse cd.le sp,dilatedRemainder_inverse pd.le sp,dilatedRemainder_inverse md.le sp,sm]
  simp only [sub_neg_eq_add]
  rw [show 1+P.eval (S*v)/w = (P.eval (S*v)+w)/w by field_simp; ring,
    show 1+M.eval (S*v)/w = (M.eval (S*v)+w)/w by field_simp; ring]
  generalize hx : P.eval (S*v)=x at denP difference ⊢
  generalize hy : M.eval (S*v)=y at denM difference ⊢
  generalize hz : C.eval (S*v)=z at difference ⊢
  have delta : S*v/(x+w)-S*v/(y+w)= -2*(S*v)*z/((x+w)*(y+w)) := by
    field_simp [denP.ne',denM.ne']
    linear_combination -v*difference
  rw [delta]
  field_simp [denP.ne',denM.ne',sp.ne',wp.ne']
theorem tail_kernel_pos {m j : ℕ} (hm : 2 < m) (jm : j < m) {c : ℝ} (cp : 0<c) :
    0 < ∫ v in Ioi (0:ℝ), v^(j+1)/(1+c*v^m)^2 := by
  let f := fun v : ℝ => v^(j+1)/(1+c*v^m)^2
  have fp {v : ℝ} (vp : 0<v) : 0<f v := by dsimp [f]; positivity
  have integrable : IntegrableOn f (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1)]
    apply IntegrableOn.union
    · have den {v : ℝ} (vp : v∈Icc (0:ℝ) 1) : (1+c*v^m)^2≠0 := by have := vp.1; positivity
      have cont : ContinuousOn f (Icc (0:ℝ) 1) := by
        apply (continuousOn_id.pow _).div _ (fun _ hv => den hv)
        fun_prop
      exact cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have rate : (j:ℝ)+1-2*m < -1 := by exact_mod_cast (show (j:ℤ)+1-2*m < -1 by omega)
      apply ((integrableOn_Ioi_rpow_of_lt rate zero_lt_one).const_mul (1/c^2)).mono'
        (by
          have num : Continuous (fun x : ℝ => x^(j+1)) := by fun_prop
          have den : Continuous (fun x : ℝ => (1+c*x^m)^2) := by fun_prop
          exact (num.measurable.div den.measurable).aestronglyMeasurable : AEStronglyMeasurable f (volume.restrict (Ioi 1)))
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with v hv
      have vp : 0<v := zero_lt_one.trans hv
      have tail := depth_density_power_bound (Q:=v^j) (E:=c*v^m) (d:=m) (p:=j) (H:=1) (m:=1) (A:=1)
        vp zero_lt_one zero_lt_one le_rfl cp zero_le_one (by simp) (by simp [abs_of_nonneg (pow_nonneg vp.le j)])
      simpa only [Real.norm_eq_abs,f,pow_succ,mul_comm v (v^j),div_one] using tail
  have pos : Ioi (0:ℝ) ⊆ Function.support f ∩ Ioi 0 := fun v hv => ⟨(fp hv).ne',hv⟩
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] f := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with v hv
    exact (fp hv).le
  exact (setIntegral_pos_iff_support_of_nonneg_ae nonneg integrable).mpr
    ((isOpen_Ioi.measure_pos volume nonempty_Ioi).trans_le (measure_mono pos))

theorem negative_mass_sign {E C : ℝ[X]} {m j : ℕ} (ed : E.natDegree=m) (cd : C.natDegree=j)
    (hm : 2 < m) (jm : j < m) (cp : 0<E.leadingCoeff) (cn : C≠0) :
    ∀ᶠ w : ℝ in atTop, 0 < -C.leadingCoeff*(radialMass (E+C).eval (-w)-radialMass (E-C).eval (-w)) := by
  have cv := (negative_mass_asymptotic ed cd hm jm cp cn).const_mul (-C.leadingCoeff)
  have positive := tail_kernel_pos hm jm cp
  have nz := leadingCoeff_ne_zero.mpr cn
  have lim : 0 < -C.leadingCoeff*(-2*C.leadingCoeff*∫ v in Ioi (0:ℝ), v^(j+1)/(1+E.leadingCoeff*v^m)^2) := by
    convert! mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_ne_zero nz)) positive using 1
    ring
  filter_upwards [cv.eventually_const_lt lim,eventually_gt_atTop (0:ℝ)] with w order wp
  rw [mul_left_comm] at order
  exact pos_of_mul_pos_right order (Real.rpow_pos_of_pos wp _).le

/-- Actual negative entrance mass tests for the concrete octic seed at every
sufficiently large depth, for every 0 < sqrt(η) < 1/15. -/
theorem Octic.large_depth {t : ℝ} (tp : 0<t) (small : t<1/15) :
    ∀ᶠ w : ℝ in atTop, radialMass (Octic.E t+Octic.oddPart t).eval (-w) <
      radialMass (Octic.E t-Octic.oddPart t).eval (-w) := by
  obtain ⟨ed,ec,cd,cc⟩ := Octic.seed_degrees tp small
  have ep : 0<(Octic.E t).leadingCoeff := by rw [leadingCoeff,ed,ec]; norm_num
  have op : 0<(Octic.oddPart t).leadingCoeff := by simpa only [leadingCoeff,cd] using cc
  filter_upwards [negative_mass_sign ed cd (by decide) (by decide) ep (leadingCoeff_ne_zero.mp op.ne')] with w h
  exact sub_neg.mp (neg_of_mul_pos_right h (neg_nonpos.mpr op.le))


end ClassicalLienard

