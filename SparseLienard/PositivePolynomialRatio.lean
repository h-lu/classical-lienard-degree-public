module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ScaleInsertion

public section

/-! A positive radial polynomial controls polynomials of no greater degree
and at least the same vanishing order at zero, on the entire positive ray. -/
noncomputable section
namespace SparseLienard
open Polynomial Set Filter

theorem positive_polynomial_ratio {E V : ℝ[X]} {d : ℕ}
    (ed : X^d∣E) (vd : X^d∣V) (ec : 0<E.coeff d) (ep : ∀ x>0, 0<E.eval x) (degree : V.degree≤E.degree) :
    ∃ C>0, ∀ x≥0, |V.eval x|≤C*E.eval x := by
  obtain ⟨T,far⟩ := (V.isBigO_atTop_of_degree_le E degree).bound
  obtain ⟨K,bounds⟩ := ((eventually_gt_atTop (0:ℝ)).and far).exists_forall_of_atTop
  have kp := (bounds K le_rfl).1
  obtain ⟨U,eu⟩ := ed
  obtain ⟨W,vw⟩ := vd
  have positive (x : ℝ) (xp : 0≤x) : 0<U.eval x := by
    rcases xp.eq_or_lt with eq|lt
    · subst x
      simpa [eu,coeff_X_pow_mul',coeff_zero_eq_eval_zero] using ec
    · have h := ep x lt
      rw [eu,eval_mul,eval_pow,eval_X] at h
      exact pos_of_mul_pos_right h (pow_nonneg xp _)
  have ratio : ContinuousOn (fun x => |W.eval x|/U.eval x) (Icc 0 K) :=
    W.continuous.abs.continuousOn.div U.continuous.continuousOn (fun x hx => (positive x hx.1).ne')
  obtain ⟨z,_,maxi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr kp.le) ratio
  let C := max 1 (max T (|W.eval z|/U.eval z))
  have cp : 0<C := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨C,cp,?_⟩
  intro x xp
  rcases le_total x K with core|outer
  · have small := (div_le_iff₀ (positive x xp)).mp
        ((isMaxOn_iff.mp maxi x ⟨xp,core⟩).trans ((le_max_right ..).trans (le_max_right 1 _)) : |W.eval x|/U.eval x≤C)
    rw [eu,vw,eval_mul,eval_mul,eval_pow,eval_X,abs_mul,abs_of_nonneg (pow_nonneg xp _)]
    linarith only [mul_le_mul_of_nonneg_left small (pow_nonneg xp d)]
  · have hi := (bounds x outer).2
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (ep x (kp.trans_le outer))] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right 1 _)) (ep x (kp.trans_le outer)).le)

theorem dvd_X_pow_of_support_lower {P : ℝ[X]} {d : ℕ} (low : ∀ i∈P.support, d ≤ i) : X^d∣P :=
  X_pow_dvd_iff.mpr (fun i small => by by_contra nz; exact small.not_ge (low i (mem_support_iff.mpr nz)))

theorem preparation_profile_bounds {P Q : ℝ[X]} {d : ℕ} (dp : 0<d)
    (el : ∀ i∈P.support, d ≤ i) (ql : ∀ i∈Q.support, d-1 ≤ i) (ec : 0<P.coeff d)
    (positive : ∀ x>0, 0<P.eval x) (degree : Q.natDegree<P.natDegree) :
    ∃ c>0, ∃ B>0, ∀ x≥0, c*x^d≤P.eval x ∧ x*|Q.eval x|≤B*P.eval x := by
  have nd : P≠0 := fun eq => by simp [eq] at ec
  have castdeg : P.degree=P.natDegree := degree_eq_natDegree nd
  have ed := dvd_X_pow_of_support_lower el
  have hd := le_natDegree_of_mem_supp d (mem_support_iff.mpr ec.ne')
  obtain ⟨C,cp,lo⟩ := positive_polynomial_ratio (V := X^d) ed dvd_rfl ec positive
    (by rw [castdeg]; apply degree_le_of_natDegree_le; simpa using hd)
  have xq : X^d∣X*Q := by
    obtain ⟨R,e⟩ := dvd_X_pow_of_support_lower ql
    refine ⟨R,?_⟩
    rw [e,← mul_assoc,← pow_succ',Nat.sub_add_cancel dp]
  have ndq : (X*Q).natDegree≤P.natDegree := (natDegree_mul_le ..).trans (by simp; omega)
  obtain ⟨B,bp,cmp⟩ := positive_polynomial_ratio ed xq ec positive (castdeg ▸ degree_le_of_natDegree_le ndq)
  refine ⟨C⁻¹,inv_pos.mpr cp,B,bp,?_⟩
  intro x xp
  have lower := lo x xp
  simp only [eval_pow,eval_X,abs_of_nonneg (pow_nonneg xp _)] at lower
  refine ⟨?_,by simpa only [eval_mul,eval_X,abs_mul,abs_of_nonneg xp] using cmp x xp⟩
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ cp).mpr (lower.trans_eq (mul_comm ..))

end SparseLienard
