module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.NegativeDepthReturn

public section

/-! Quantitative comparison of the two genuine incoming intercepts at a
negative terminal height. A bounded relative odd perturbation transfers
the signed depth integral with explicit graph and profile errors. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory
open scoped Topology

private theorem symmetric_reciprocal_error {D δ B s u r : ℝ} (dp : 0<D) (rp : 0≤r) (s0 : 0≤ s)
    (s1 : s≤1/2) (rel : |δ|≤ s*D) (rem : |δ-B|≤ u*D) :
    |r/(D-δ)-r/(D+δ)-2*(r*B/D^2)|≤(4*s^3+2*u)*(r/D) := by
  let a := δ/D
  let b := B/D
  have small : |a|≤ s := by dsimp only [a]; rw [abs_div,abs_of_pos dp]; exact (div_le_iff₀ dp).mpr rel
  have err : |a-b|≤ u := by dsimp only [a,b]; rw [← sub_div,abs_div,abs_of_pos dp]; exact (div_le_iff₀ dp).mpr rem
  have sq : a^2≤(1/2:ℝ)^2 := (sq_abs a) ▸ pow_le_pow_left₀ (abs_nonneg a) (small.trans s1) 2
  have pos : 0<1-a^2 := by linarith
  have cub : |a^3/(1-a^2)|≤2*s^3 := by
    rw [abs_div,abs_pow,abs_of_pos pos,div_le_iff₀ pos]
    exact (pow_le_pow_left₀ (abs_nonneg a) small 3).trans (by nlinarith only [mul_le_mul_of_nonneg_right sq (pow_nonneg s0 3),pow_nonneg s0 3])
  have eq : a/(1-a^2)-b=(a-b)+a^3/(1-a^2) := by field_simp; ring
  have bound : |a/(1-a^2)-b|≤ u+2*s^3 := by rw [eq]; exact (abs_add_le _ _).trans (add_le_add err cub)
  have pm := abs_le.mp rel
  have den1 : 0<D-δ := by linarith only [pm.2,mul_le_mul_of_nonneg_right s1 dp.le,dp]
  have den2 : 0<D+δ := by linarith only [pm.1,mul_le_mul_of_nonneg_right s1 dp.le,dp]
  have deq : 1-a^2=(D-δ)*(D+δ)/D^2 := by dsimp only [a]; field_simp; ring
  have same : r/(D-δ)-r/(D+δ)-2*(r*B/D^2)=2*(r/D)*(a/(1-a^2)-b) := by
    rw [deq]; dsimp only [a,b]; field_simp; ring
  rw [same,abs_mul,abs_of_nonneg (show 0≤2*(r/D) by positivity)]
  linarith only [mul_le_mul_of_nonneg_left bound (show 0≤2*(r/D) by positivity)]

/-- The two profiles are E ± Δ. The relative discrepancy between Δ and
tQ is at most u. The leading term and both error terms refer to the same
two global inward solutions at terminal height -H. -/
theorem physical_negative_depth_variation {E Q Δ yp ym : ℝ → ℝ} {ε H m t s u : ℝ}
    (plus : IncomingGraph (fun r => E r+Δ r) ε (-H) yp)
    (minus : IncomingGraph (fun r => E r-Δ r) ε (-H) ym) (ep : 0≤ε) (mp : 0 < m)
    (tp : 0<t) (s0 : 0≤ s) (s1 : s≤1/2)
    (me : Measurable E) (mq : Measurable Q) (md : Measurable Δ)
    (floor : ∀ r≥0, m≤H+E r) (rel : ∀ r≥0, |Δ r|≤ s*(H+E r))
    (rem : ∀ r≥0, |Δ r-t*Q r|≤ u*(H+E r))
    (int : IntegrableOn (fun r => r/(H+E r)) (Ioi 0)) :
    let M := ∫ r in Ioi (0:ℝ), r/(H+E r)
    |yp 0-ym 0-2*ε*t*depthIntegral E Q H|≤8*ε^2*M^2/m+ε*(4*s^3+2*u)*M := by
  let f := fun r : ℝ => r/(H+E r)
  let g := fun r : ℝ => r*Q r/(H+E r)^2
  let F := fun (P : ℝ → ℝ) (r : ℝ) => r/(H+P r)
  let I := fun (v : ℝ → ℝ) => ∫ r in Ioi (0:ℝ), v r
  let M := I f
  have fp r (hr : 0≤r) : 0≤f r := div_nonneg hr (mp.trans_le (floor r hr)).le
  have mn : 0≤M := setIntegral_nonneg measurableSet_Ioi fun r hr => fp r (show 0<r from hr).le
  have fI : IntegrableOn f (Ioi 0) := int
  have side {P y : ℝ → ℝ} (Y : IncomingGraph P ε (-H) y) (Pmeas : Measurable P)
      (hP : ∀ r≥0, (H+E r)/2≤H+P r) :
      IntegrableOn (F P) (Ioi 0) ∧ 0≤y 0+H+ε*I (F P) ∧ y 0+H+ε*I (F P)≤8*ε^2*M^2/m := by
    have low r (hr : 0≤r) := (div_le_div_of_nonneg_right (floor r hr) (by norm_num : (0:ℝ)≤2)).trans (hP r hr)
    have upper (r : ℝ) (hr : 0≤r) : |F P r|≤2*f r := by
      have pos := mp.trans_le (floor r hr)
      dsimp only [F,f]; rw [abs_of_nonneg (div_nonneg hr ((half_pos mp).le.trans (low r hr)))]
      exact (div_le_div_of_nonneg_left hr (half_pos pos) (hP r hr)).trans_eq (by field_simp)
    have fi : IntegrableOn (F P) (Ioi 0) := (fI.const_mul 2).mono'
      (measurable_id.div (measurable_const.add Pmeas)).aestronglyMeasurable
      ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun r hr => upper r (show 0<r from hr).le)
    have cap : I (F P)≤2*M := by
      rw [show 2*M=∫ r in Ioi (0:ℝ), 2*f r from (integral_const_mul ..).symm]
      exact setIntegral_mono_on fi (fI.const_mul 2) measurableSet_Ioi fun r hr =>
        (le_abs_self _).trans (upper r (show 0<r from hr).le)
    have nonneg : 0≤I (F P) := setIntegral_nonneg measurableSet_Ioi fun r hr =>
      div_nonneg (show 0<r from hr).le ((half_pos mp).le.trans (low r (show 0<r from hr).le))
    obtain ⟨left,right⟩ := Y.negative_depth_error ep (half_pos mp) low fi
    refine ⟨fi,left,right.trans ?_⟩
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg cap 2) (sq_nonneg ε)
    change ε^2*(I (F P))^2/(m/2)≤_
    rw [div_le_div_iff₀ (half_pos mp) mp]; nlinarith only [mul_le_mul_of_nonneg_right b mp.le]
  let P := fun r => E r+Δ r
  let N := fun r => E r-Δ r
  have halves (r : ℝ) (hr : 0≤r) : (H+E r)/2≤H+P r ∧ (H+E r)/2≤H+N r := by
    have h := abs_le.mp ((rel r hr).trans (mul_le_mul_of_nonneg_right s1 (mp.trans_le (floor r hr)).le))
    dsimp only [P,N]; constructor <;> linarith only [h.1,h.2]
  obtain ⟨ip,lp,hp⟩ := side (P := P) plus (me.add md) (fun r hr => (halves r hr).1)
  obtain ⟨in',ln,hn⟩ := side (P := N) minus (me.sub md) (fun r hr => (halves r hr).2)
  have gi : IntegrableOn g (Ioi 0) := by
    apply (fI.const_mul ((s+u)/t)).mono' ((measurable_id.mul mq).div ((measurable_const.add me).pow_const 2)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    have rp : 0≤r := (show 0<r from hr).le
    have dp := mp.trans_le (floor r rp)
    have qle : t*|Q r|≤(s+u)*(H+E r) := by
      have triangle := abs_sub_le (t*Q r) (Δ r) 0
      have rev := abs_sub_comm (t*Q r) (Δ r)
      rw [sub_zero,abs_mul,abs_of_pos tp,rev,sub_zero] at triangle
      linarith only [triangle,rel r rp,rem r rp]
    change |r*Q r/(H+E r)^2|≤(s+u)/t*(r/(H+E r))
    rw [abs_div,abs_mul,abs_of_nonneg rp,abs_of_nonneg (sq_nonneg (H+E r))]
    field_simp; nlinarith only [mul_le_mul_of_nonneg_left qle rp]
  let k := 4*s^3+2*u
  let d := fun r => F N r-F P r-2*t*g r
  have di : IntegrableOn d (Ioi 0) := (in'.sub ip).sub (gi.const_mul (2*t))
  have absI : |I d|≤k*M := by
    apply (norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0)) d).trans
    rw [show k*M=∫ r in Ioi (0:ℝ), k*f r from (integral_const_mul ..).symm]
    apply setIntegral_mono_on di.norm (fI.const_mul k) measurableSet_Ioi
    intro r hr
    have rp : 0≤r := (show 0<r from hr).le
    have est := symmetric_reciprocal_error (mp.trans_le (floor r rp)) rp s0 s1 (rel r rp) (rem r rp)
    change |r/(H+(E r-Δ r))-r/(H+(E r+Δ r))-2*t*(r*Q r/(H+E r)^2)|≤_
    convert est using 2; ring
  have identity : I d=I (F N)-I (F P)-2*t*depthIntegral E Q H := by
    change (∫ r in Ioi (0:ℝ), (F N r-F P r)-2*t*g r)=_
    rw [integral_sub (f := fun r => F N r-F P r) (g := fun r => 2*t*g r) (in'.sub ip) (gi.const_mul _),integral_sub in' ip,integral_const_mul]; rfl
  rw [identity] at absI
  have est := abs_le.mp absI
  change |yp 0-ym 0-2*ε*t*depthIntegral E Q H|≤8*ε^2*M^2/m+ε*k*M
  apply abs_le.mpr; constructor <;> linarith only [hp,hn,lp,ln,
    mul_le_mul_of_nonneg_left est.1 ep,mul_le_mul_of_nonneg_left est.2 ep]

end SparseLienard
