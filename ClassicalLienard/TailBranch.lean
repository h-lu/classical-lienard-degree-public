module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.OcticRetained
public import ClassicalLienard.TailMass
import all ClassicalLienard.TailMass

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Polynomial Set Filter SparseLienard
open scoped Topology
open private dilated_at_zero polynomial_ratio from ClassicalLienard.TailMass

def tailRoot (P E : ℝ[X]) (R : ℝ) := Octic.largestEntry P (E.eval R)

theorem above_critical {P E : ℝ[X]} {m : ℕ} (pd : P.natDegree=m) (ed : E.natDegree=m)
    (mp : 0 < m) (cp : 0<E.leadingCoeff) :
    ∀ᶠ R in atTop, P.eval 0<E.eval R ∧ ∀ z, P.derivative.eval z=0 → P.eval z<E.eval R := by
  have nonzero : P.derivative≠0 := derivative_ne_zero.mpr (pd ▸ mp.ne')
  obtain ⟨B,bound⟩ := ((finite_setOfPred_isRoot nonzero).image P.eval).bddAbove
  have de : 0<E.degree := natDegree_pos_iff_degree_pos.mp (ed ▸ mp)
  have grow := E.tendsto_atTop_of_leadingCoeff_nonneg de cp.le
  filter_upwards [grow.eventually_gt_atTop B,grow.eventually_gt_atTop (P.eval 0)] with R big axis
  exact ⟨axis,fun z _h => (bound ⟨z,_h,rfl⟩).trans_lt big⟩

/-- Uniform choice of the actual largest positive root at height E(R).
Its radius divided by R tends to one. -/
theorem tail_root_ratio {P E : ℝ[X]} {m : ℕ} (pd : P.natDegree=m) (ed : E.natDegree=m)
    (mp : 0 < m) (cp : 0<E.leadingCoeff) (lead : P.leadingCoeff=E.leadingCoeff) :
    Tendsto (fun R => tailRoot P E R/R) atTop (𝓝 1) ∧
      ∀ᶠ R in atTop, 0<tailRoot P E R ∧ P.eval (tailRoot P E R)=E.eval R := by
  let F := fun q : ℝ×ℝ => dilatedRemainder P m q.1 q.2-dilatedRemainder E m q.1 1
  have sm : ContDiff ℝ 1 F := by unfold F dilatedRemainder; fun_prop
  have at0 : (fun z => F (0,z))=fun z : ℝ => E.leadingCoeff*z^m-E.leadingCoeff := by
    funext z
    simp [F,dilated_at_zero P pd,dilated_at_zero E ed,lead]
  have slope : deriv (fun z => F (0,z)) 1≠0 := by
    rw [at0]
    have h := ((hasDerivAt_pow m (1:ℝ)).const_mul E.leadingCoeff).sub_const E.leadingCoeff
    rw [h.deriv,one_pow,mul_one]
    exact mul_ne_zero cp.ne' (Nat.cast_ne_zero.mpr mp.ne')
  have zero : F (0,1)=0 := by simp [F,dilated_at_zero P pd,dilated_at_zero E ed,lead]
  obtain ⟨v,v0,vc,eq,_⟩ := PlanarDynamics.exists_contDiffAt_time_of_transverse (g:=F) (p:=(0:ℝ)) (T:=(1:ℝ)) sm.contDiffAt zero slope
  have lim : Tendsto (fun R : ℝ => v R⁻¹) atTop (𝓝 1) := v0 ▸ vc.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have id : ∀ᶠ R in atTop, tailRoot P E R=R*v R⁻¹ ∧ P.eval (R*v R⁻¹)=E.eval R := by
    filter_upwards [tendsto_inv_atTop_zero.eventually eq,above_critical pd ed mp cp,
      eventually_gt_atTop (0:ℝ),lim.eventually_const_lt zero_lt_one] with R root bound rp vp
    change dilatedRemainder P m R⁻¹ (v R⁻¹)-dilatedRemainder E m R⁻¹ 1=0 at root
    rw [dilatedRemainder_inverse pd.le rp,dilatedRemainder_inverse ed.le rp,mul_one] at root
    have hit := (div_left_inj₀ (pow_ne_zero m rp.ne')).mp (sub_eq_zero.mp root)
    refine ⟨Octic.largestEntry_eq (mul_pos rp vp) hit ?_,hit⟩
    intro z zp hz
    exact Octic.unique_level_above bound.1 (fun x _ h => bound.2 x h) zp (mul_pos rp vp) hz hit
  constructor
  · apply lim.congr'
    filter_upwards [id,eventually_gt_atTop (0:ℝ)] with R h rp
    rw [h.1]; field_simp
  · filter_upwards [id,eventually_gt_atTop (0:ℝ),lim.eventually_const_lt zero_lt_one] with R h rp vp
    rw [h.1]; exact ⟨mul_pos rp vp,h.2⟩

/-- The mean of a rescaled polynomial on an oriented segment, including
the case of coincident endpoints. -/
def tailMean (P : ℝ[X]) (n : ℕ) (R a b : ℝ) :=
  ∫ u in (0:ℝ)..1, dilatedRemainder P n R⁻¹ (a+(b-a)*u)

theorem tailMean_limit {P : ℝ[X]} {n : ℕ} (deg : P.natDegree=n) {a b : ℝ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun R => tailMean P n R (a R) (b R)) atTop
      (𝓝 (∫ u in (0:ℝ)..1, P.leadingCoeff*(a₀+(b₀-a₀)*u)^n)) := by
  let f := fun p : ℝ×(ℝ×ℝ) => fun u : ℝ => dilatedRemainder P n p.1 (p.2.1+(p.2.2-p.2.1)*u)
  have cf : Continuous f.uncurry := by
    apply (dilatedRemainder_continuous P n).comp
      (f:=fun z : (ℝ×(ℝ×ℝ))×ℝ => (z.1.1,z.1.2.1+(z.1.2.2-z.1.2.1)*z.2))
    fun_prop
  have cont := intervalIntegral.continuous_parametric_primitive_of_continuous (f:=f) (μ:=MeasureTheory.volume) (a₀:=(0:ℝ)) cf
  have lim := (cont.tendsto ((0,(a₀,b₀)),1)).comp ((tendsto_inv_atTop_zero.prodMk_nhds (ha.prodMk_nhds hb)).prodMk_nhds tendsto_const_nhds)
  simpa only [Function.comp_def,f,tailMean,dilated_at_zero P deg] using lim

theorem tailMean_integral {P : ℝ[X]} {n : ℕ} (deg : P.natDegree=n) {R : ℝ} (rp : 0<R) (a b : ℝ) :
    (∫ z in R*a..R*b,P.eval z)=(R*b-R*a)*(R^n*tailMean P n R a b) := by
  have changeVar := intervalIntegral.smul_integral_comp_add_mul (a:=(0:ℝ)) (b:=1) P.eval (R*b-R*a) (R*a)
  simp only [smul_eq_mul,mul_zero,mul_one,add_zero,add_sub_cancel] at changeVar
  rw [← changeVar,tailMean]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only []
  rw [dilatedRemainder_inverse deg.le rp, mul_div_cancel₀ _ (pow_ne_zero n rp.ne')]
  congr 1
  ring

/-- The moving endpoint contribution uses the normalized radial shift,
including the sign and the leading odd coefficient. -/
theorem tail_root_shift {E C : ℝ[X]} {m j : ℕ} (ed : E.natDegree=m) (cd : C.natDegree=j)
    (jm : j < m) (cp : 0<E.leadingCoeff) (cn : C≠0) (s : ℝ) :
    let P := E+Polynomial.C s*C
    Tendsto (fun R => (tailRoot P E R-R)*R^(m-1)/R^j) atTop
      (𝓝 (-s*C.leadingCoeff/((m:ℝ)*E.leadingCoeff))) := by
  intro P
  have mp : 0 < m := by omega
  have low : (Polynomial.C s*C).natDegree<E.natDegree := (natDegree_C_mul_le ..).trans_lt (by omega)
  have pd : P.natDegree=m := (natDegree_add_eq_left_of_natDegree_lt low).trans ed
  have top : P.leadingCoeff=E.leadingCoeff := leadingCoeff_add_of_degree_lt' (degree_lt_degree low)
  have ddeg : P.derivative.natDegree=m-1 := by rw [natDegree_derivative,pd]
  obtain ⟨ratio,hits⟩ := tail_root_ratio pd ed mp cp top
  let avg := fun R => tailMean P.derivative (m-1) R 1 (tailRoot P E R/R)
  have mean : Tendsto avg atTop (𝓝 ((m:ℝ)*E.leadingCoeff)) := by
    have l := tailMean_limit ddeg (tendsto_const_nhds (x:=(1:ℝ))) ratio
    simpa [avg,pd,top,mul_comm] using l
  have pos : 0<(m:ℝ)*E.leadingCoeff := mul_pos (by exact_mod_cast mp) cp
  have lim := ((polynomial_ratio cn cd).const_mul (-s)).div mean pos.ne'
  apply lim.congr'
  filter_upwards [hits,mean.eventually_const_lt pos,eventually_gt_atTop (0:ℝ)] with R hit av rp
  have nz : avg R≠0 := av.ne'
  have meanEq := tailMean_integral ddeg rp 1 (tailRoot P E R/R)
  simp only [mul_one,mul_div_cancel₀ _ rp.ne'] at meanEq
  have area := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=R) (b:=tailRoot P E R)
    (fun x _ => P.hasDerivAt x) (P.derivative.continuous.intervalIntegrable ..)
  have delta : (tailRoot P E R-R)*(R^(m-1)*avg R)= -s*C.eval R := by
    rw [← meanEq,area,hit.2]
    simp [P]
  change -s*(C.eval R/R^j)/avg R=_
  field_simp [nz]
  linear_combination -delta

end ClassicalLienard

