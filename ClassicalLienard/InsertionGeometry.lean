module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.InsertedSamples
public import ClassicalLienard.SeedReference

public section

noncomputable section
namespace ClassicalLienard.Well
open Set Filter Polynomial SparseLienard
open scoped Topology

theorem insert_degree {P : ℝ[X]} {m : ℕ} (degree : P.natDegree=m) {c R : ℝ} (cp : 0<c) (rp : 0<R) (s : ℝ) :
    (insert P m c s R).natDegree=m+2 ∧ (insert P m c s R).leadingCoeff=c/R^2 := by
  have nz := (div_pos cp (sq_pos_of_pos rp)).ne'
  have low : (P+monomial (m+1) (s*c/R)).natDegree < m+2 :=
    (natDegree_add_le ..).trans_lt (max_lt (by omega) ((natDegree_monomial_le ..).trans_lt (by omega : m+1 < m+2)))
  have eq := natDegree_monomial_eq (m+2) nz
  have deg : (insert P m c s R).natDegree=m+2 := (natDegree_add_eq_right_of_natDegree_lt (low.trans_eq eq.symm)).trans eq
  exact ⟨deg,by rw [leadingCoeff,deg,insert,coeff_add,coeff_eq_zero_of_natDegree_lt low,coeff_monomial_same,zero_add]⟩

theorem insert_reflected {P M : ℝ[X]} {m : ℕ} (even : Even m) (reflect : ∀ x, M.eval x=P.eval (-x)) (c s R x : ℝ) :
    (insert M m c (-s) R).eval x=(insert P m c s R).eval (-x) := by
  rw [insert_eval,insert_eval,reflect,even.neg_pow]
  ring

/-- A quadratic lower bound on the old positive side survives a remote
well. The two estimates meet on a fixed compact radius, independent of
the insertion parameter. -/
theorem insert_positive {P : ℝ[X]} {m : ℕ} (deg : P.natDegree=m) (hm : 2 ≤ m) (lead : 0<P.leadingCoeff)
    {a s k : ℝ} (ap : 0<a) (small : a<2) (side : s=a ∨ s= -a) (kp : 0<k) (base : ∀ z≥0, k*z^2≤P.eval z) :
    ∀ᶠ R : ℝ in atTop, ∀ z>0, 0<(insert P m P.leadingCoeff s R).eval z := by
  let c := P.leadingCoeff
  let d := (1-a/2)/2
  have dp : 0<d := by dsimp [d]; linarith
  obtain ⟨K,_,floor⟩ := insertion_minorant deg (by omega) lead ap small side
  obtain ⟨B,data⟩ := ((((tendsto_pow_atTop (α:=ℝ) (by omega : m≠0)).const_mul_atTop
    (mul_pos lead dp)).eventually_gt_atTop K).and (eventually_ge_atTop (1:ℝ))).exists_forall_of_atTop
  have pos := zero_lt_one.trans_le (data B le_rfl).2
  have loss : Tendsto (fun R : ℝ => (|s| *c*B^(m-1))/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [loss.eventually_lt_const kp,eventually_gt_atTop (0:ℝ)] with R low rp z zp
  rcases le_total B z with outer|inner
  · exact (sub_pos.mpr (data z outer).1).trans_le (floor R rp z zp.le)
  · have old := base z zp.le
    have pwr : z^(m+1)=z^(m-1)*z^2 := by rw [← pow_add]; congr 1; omega
    have mag := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zp.le inner (m-1)) (mul_nonneg (abs_nonneg s) lead.le)
    have bound : |s| *c*z^(m-1)/R<k :=
      (div_le_div_of_nonneg_right mag rp.le).trans_lt low
    have bottom : -(|s| *c*z^(m-1)/R) ≤ s*c/R*z^(m-1) := by
      have cmp := mul_le_mul_of_nonneg_right (neg_abs_le s) (mul_nonneg (div_nonneg lead.le rp.le) (pow_nonneg zp.le (m-1)))
      dsimp only [c]
      convert! cmp using 1 <;> ring
    have safe := mul_lt_mul_of_pos_right ((neg_lt_neg bound).trans_le bottom) (sq_pos_of_pos zp)
    simp only [insert,eval_add,eval_monomial,pwr]
    dsimp only [c] at safe
    linarith only [old,safe,mul_nonneg (div_pos lead (sq_pos_of_pos rp)).le (pow_pos zp (m+2)).le]

/-- The canonical radial action weight on the updated polynomial is
exactly the weight used when continuing the old finite lists. -/
theorem insert_weight {P : ℝ[X]} {m : ℕ} (mp : 1 ≤ m) (zero : P.derivative.eval 0=0) (c s R : ℝ) :
    (insert P m c s R).derivative.divX=insertionWeight P.derivative.divX m c s R⁻¹ := by
  apply radialWeight_eq
  intro x
  rw [← insertionFamily_inv]
  exact (insertionWeight_spec mp (fun y => by rw [divX_eval_sub_axis,zero,sub_zero]) c s R⁻¹ x).symm

end ClassicalLienard.Well

