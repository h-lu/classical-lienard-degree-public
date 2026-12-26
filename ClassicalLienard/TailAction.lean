module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.TailBranch
public import SparseLienard.ScaledRadialAction

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology
open Octic (prefixAction deletion)

private def radialProduct (P Q : ℝ[X]) := P.derivative.divX*Q.derivative

private theorem radialProduct_eval {P Q : ℝ[X]} (pz : P.derivative.eval 0=0) (qz : Q.derivative.eval 0=0) (x : ℝ) :
    (radialProduct P Q).eval x=P.derivative.eval x*Q.derivative.eval x/x := by
  simp only [radialProduct,eval_mul]
  rcases eq_or_ne x 0 with rfl|xn
  · simp [qz]
  · have h := divX_eval_sub_axis P.derivative x
    rw [pz,sub_zero] at h
    field_simp
    linear_combination Q.derivative.eval x*h

private theorem radialProduct_data {P Q : ℝ[X]} {m j : ℕ} (pd : P.natDegree=m) (qd : Q.natDegree=j)
    (hm : 2 < m) (hj : 0<j) : (radialProduct P Q).natDegree=m+j-3 ∧
      (radialProduct P Q).leadingCoeff=(P.leadingCoeff*(m:ℝ))*(Q.leadingCoeff*(j:ℝ)) := by
  have d : P.derivative.natDegree=m-1 := by rw [natDegree_derivative,pd]
  have k : P.derivative.divX.natDegree=m-2 := by rw [natDegree_divX_eq_natDegree_tsub_one,d]; omega
  have nz : P.derivative.divX≠0 := fun h => by rw [h,natDegree_zero] at k; omega
  constructor
  · rw [radialProduct,natDegree_mul nz (derivative_ne_zero.mpr (qd ▸ hj.ne')),k,natDegree_derivative,qd]; omega
  · have lead : P.derivative.divX.leadingCoeff=P.derivative.leadingCoeff := by
      rw [leadingCoeff,leadingCoeff,k,d,coeff_divX,show m-2+1=m-1 by omega]
    rw [radialProduct,leadingCoeff_mul,lead,leadingCoeff_derivative,leadingCoeff_derivative,pd,qd]

private theorem prefix_cross (E C : ℝ[X]) (ez : E.derivative.eval 0=0) (cz : C.derivative.eval 0=0) (R : ℝ) :
    prefixAction (E+C) R-prefixAction (E-C) R = 4*(∫ z in (0:ℝ)..R,(radialProduct E C).eval z) := by
  have pz : (E+C).derivative.eval 0=0 := by simp [ez,cz]
  have mz : (E-C).derivative.eval 0=0 := by simp [ez,cz]
  rw [prefixAction,prefixAction,← intervalIntegral.integral_sub ((Octic.energy_continuous pz).intervalIntegrable ..)
    ((Octic.energy_continuous mz).intervalIntegrable ..),← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  simp only [radialProduct_eval ez cz,derivative_add,derivative_sub,eval_add,eval_sub]
  ring

theorem tail_cross_limit {E C : ℝ[X]} {m j : ℕ} (ed : E.natDegree=m) (cd : C.natDegree=j)
    (hm : 2 < m) (hj : 0<j) (ez : E.derivative.eval 0=0) (cz : C.derivative.eval 0=0) :
    Tendsto (fun R => (prefixAction (E+C) R-prefixAction (E-C) R)/R^(m+j-2)) atTop
      (𝓝 (4*((m:ℝ)*E.leadingCoeff)*((j:ℝ)*C.leadingCoeff)/((m:ℝ)+j-2))) := by
  obtain ⟨degree,top⟩ := radialProduct_data ed cd hm hj
  have lim := (tailMean_limit degree (tendsto_const_nhds (x:=(0:ℝ))) (tendsto_const_nhds (x:=(1:ℝ)))).const_mul 4
  have count : m+j-3+1=m+j-2 := by omega
  have cast : ((m+j-3:ℕ):ℝ)+1=(m:ℝ)+j-2 := by
    rw [Nat.cast_sub (by omega : 3 ≤ m+j),Nat.cast_add]; norm_num; ring
  simp only [sub_zero,one_mul,zero_add,intervalIntegral.integral_const_mul,integral_pow,one_pow,
    zero_pow (Nat.succ_ne_zero _),cast,top] at lim
  convert! lim.congr' _ using 2
  · ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    have eq := tailMean_integral degree rp 0 1
    rw [prefix_cross E C ez cz]
    simp only [mul_zero,mul_one,sub_zero] at eq
    rw [eq,← count,pow_succ]
    field_simp

private theorem prefix_increment {P : ℝ[X]} (pz : P.derivative.eval 0=0) (a b : ℝ) :
    prefixAction P b-prefixAction P a=∫ z in a..b,(radialProduct P P).eval z := by
  rw [prefixAction,prefixAction,intervalIntegral.integral_interval_sub_left
    ((Octic.energy_continuous pz).intervalIntegrable ..) ((Octic.energy_continuous pz).intervalIntegrable ..)]
  apply intervalIntegral.integral_congr
  intro z _
  simp [radialProduct_eval pz pz,pow_two]

theorem tail_endpoint_limit {E C : ℝ[X]} {m j : ℕ} (ed : E.natDegree=m) (cd : C.natDegree=j)
    (hm : 2 < m) (jm : j < m) (cp : 0<E.leadingCoeff) (cn : C≠0)
    (ez : E.derivative.eval 0=0) (cz : C.derivative.eval 0=0) (s : ℝ) :
    let P := E+Polynomial.C s*C
    Tendsto (fun R => (prefixAction P (tailRoot P E R)-prefixAction P R)/R^(m+j-2)) atTop
      (𝓝 (-s*((m:ℝ)*E.leadingCoeff)*C.leadingCoeff)) := by
  intro P
  have low : (Polynomial.C s*C).natDegree<E.natDegree := (natDegree_C_mul_le ..).trans_lt (by omega)
  have pd : P.natDegree=m := (natDegree_add_eq_left_of_natDegree_lt low).trans ed
  have top : P.leadingCoeff=E.leadingCoeff := leadingCoeff_add_of_degree_lt' (degree_lt_degree low)
  have pz : P.derivative.eval 0=0 := by simp [P,ez,cz]
  obtain ⟨deg,lc⟩ := radialProduct_data pd pd hm (by omega)
  obtain ⟨ratio,_⟩ := tail_root_ratio pd ed (by omega) cp top
  let mean := fun R => tailMean (radialProduct P P) (m+m-3) R 1 (tailRoot P E R/R)
  have meanConv : Tendsto mean atTop (𝓝 ((E.leadingCoeff*(m:ℝ))*(E.leadingCoeff*m))) := by
    simpa [mean,lc,top] using tailMean_limit deg (tendsto_const_nhds (x:=(1:ℝ))) ratio
  have cv := (tail_root_shift ed cd jm cp cn s).mul meanConv
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  convert! cv.congr' _ using 2
  · field_simp
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    have eq := tailMean_integral deg rp 1 (tailRoot P E R/R)
    simp only [mul_one,mul_div_cancel₀ _ rp.ne'] at eq
    rw [prefix_increment pz,eq]
    have balance : R^(m-1)*R^(m+j-2)=R^j*R^(m+m-3) := by rw [← pow_add,← pow_add]; congr 1; omega
    change (tailRoot P E R-R)*R^(m-1)/R^j*mean R=(tailRoot P E R-R)*(R^(m+m-3)*mean R)/R^(m+j-2)
    field_simp
    linear_combination (tailRoot P E R-R)*mean R*balance

/-- At high regular heights all completed jumps contribute the same
finite sum on a fixed side. The retained upper and incoming actions
therefore use this expression with the very same endpoints. -/
def highAction {k : ℕ} (P E : ℝ[X]) (r q : Fin k → ℝ) (R : ℝ) :=
  prefixAction P (tailRoot P E R)-∑ i,deletion P (r i) (q i)

/-- The positive-height expansion in Lemma 3.2(i), including the
moving largest roots and the entire finite lists of jump deletions. -/
theorem positive_tail_action {E C : ℝ[X]} {m j : ℕ} (ed : E.natDegree=m) (cd : C.natDegree=j)
    (hm : 2 < m) (hj : 0<j) (jm : j < m) (cp : 0<E.leadingCoeff) (cn : C≠0)
    (ez : E.derivative.eval 0=0) (cz : C.derivative.eval 0=0)
    {kp km : ℕ} (rp qp : Fin kp → ℝ) (rm qm : Fin km → ℝ) :
    Tendsto (fun R => (highAction (E+C) E rp qp R-highAction (E-C) E rm qm R)/R^(m+j-2)) atTop
      (𝓝 (2*(m:ℝ)*E.leadingCoeff*C.leadingCoeff*((j:ℝ)-m+2)/((m:ℝ)+j-2))) := by
  have plus := tail_endpoint_limit ed cd hm jm cp cn ez cz 1
  have minus := tail_endpoint_limit ed cd hm jm cp cn ez cz (-1)
  simp only [map_one,one_mul,map_neg,neg_one_mul,← sub_eq_add_neg] at plus minus
  have base := (tail_cross_limit ed cd hm hj ez cz).add (plus.sub minus)
  let cost := (∑ i,deletion (E+C) (rp i) (qp i))-(∑ i,deletion (E-C) (rm i) (qm i))
  have late : Tendsto (fun R : ℝ => cost/R^(m+j-2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (α:=ℝ) (by omega : m+j-2≠0))
  have cv := base.sub late
  have den : (0:ℝ)<(m:ℝ)+j-2 := by exact_mod_cast (show (0:ℤ)<(m:ℤ)+j-2 by omega)
  convert! cv.congr' _ using 2
  · field_simp; ring
  · filter_upwards with R
    dsimp only [highAction,cost]
    ring

/-- One common, regular high ordinate beyond all previous tests. Its
upper action sign is sign(b(j-m+2)), and the reversed incoming action
has the opposite sign. -/
theorem high_regular_sign {E C : ℝ[X]} {m j : ℕ} (ed : E.natDegree=m) (cd : C.natDegree=j)
    (hm : 2 < m) (hj : 0<j) (jm : j < m) (nonresonant : j+2≠m)
    (cp : 0<E.leadingCoeff) (cn : C≠0) (ez : E.derivative.eval 0=0) (cz : C.derivative.eval 0=0)
    {kp km : ℕ} (rp qp : Fin kp → ℝ) (rm qm : Fin km → ℝ) (previous : ℝ) :
    ∀ᶠ R in atTop, previous<E.eval R ∧ (∀ s : ℝ, s=1 ∨ s= -1 → ∀ z,
      (E+Polynomial.C s*C).derivative.eval z=0 → (E+Polynomial.C s*C).eval z<E.eval R) ∧
      0<(C.leadingCoeff*((j:ℝ)-m+2))*(highAction (E+C) E rp qp R-highAction (E-C) E rm qm R) := by
  let b := C.leadingCoeff*((j:ℝ)-m+2)
  have den : 0<(m:ℝ)+j-2 := by exact_mod_cast (show (0:ℤ)<(m:ℤ)+j-2 by omega)
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have odd : (j:ℝ)-m+2≠0 := by
    intro h
    exact nonresonant (by exact_mod_cast (show (j:ℝ)+2=m by linarith))
  have bn : b≠0 := mul_ne_zero (leadingCoeff_ne_zero.mpr cn) odd
  have tilt := (positive_tail_action ed cd hm hj jm cp cn ez cz rp qp rm qm).const_mul b
  have pos : 0<b*(2*(m:ℝ)*E.leadingCoeff*C.leadingCoeff*((j:ℝ)-m+2)/((m:ℝ)+j-2)) := by
    convert! div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) mp) cp) (sq_pos_of_ne_zero bn)) den using 1
    dsimp only [b]; ring
  have low : C.natDegree<E.natDegree := by omega
  have grow := E.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (by omega)) cp.le
  filter_upwards [grow.eventually_gt_atTop previous,tilt.eventually_const_lt pos,eventually_gt_atTop (0:ℝ),
    above_critical ((natDegree_add_eq_left_of_natDegree_lt low).trans ed) ed (by omega) cp,
    above_critical ((natDegree_sub_eq_left_of_natDegree_lt low).trans ed) ed (by omega) cp] with R far h rpos hp hm'
  refine ⟨far,?_,?_⟩
  · rintro _ (rfl|rfl)
    · simpa only [map_one,one_mul] using hp.2
    · simpa only [map_neg,map_one,neg_one_mul,← sub_eq_add_neg] using hm'.2
  · rw [← mul_div_assoc] at h
    exact (div_pos_iff_of_pos_right (pow_pos rpos _)).mp h

end ClassicalLienard

