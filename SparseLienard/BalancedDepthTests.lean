module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PreparedValleyTests
public import SparseLienard.PreparedDepth
public import SparseLienard.PreparedSupport
public import SparseLienard.SeedBalanceSign

@[expose] public section

/-! Physical signed negative-depth lists on the same balanced
preparation as the positive ordinary and incoming tests. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

def SignedIncomingHits (P : ℝ[X]) (h s : ℝ) : Prop :=
  ∃ y z : ℝ, PhysicalIncomingMark P 1 h y ∧ PhysicalIncomingMark P (-1) h z ∧ 0<s*(y-z)

theorem PreparationProfile.balanced_depth_list {E Q : ℝ[X]} {m k : ℕ} (P : PreparationProfile E Q m)
    (H sign : Fin k → ℝ) (pos : ∀ i, 0<H i) (signed : ∀ i, 0<sign i*depthIntegral E.eval Q.eval (H i))
    {b : ℝ} (bp : 0<b) : ∀ᶠ T : ℝ in atTop,
      let W := preparedPolynomial E Q m T b (preparedBalance E Q m T b)
      ∀ i, SignedIncomingHits W (-(T^(2*m)*H i)) (sign i) := by
  let d := E.natDegree
  have de : 2*m≤d := le_natDegree_of_ne_zero P.coefficient.ne'
  have hm := P.seed_min
  have ep (x : ℝ) (xp : 0≤x) : 0≤E.eval x := by
    rcases xp.eq_or_lt with eq|lt
    · exact eq ▸ P.axis_data.1.ge
    · exact (P.positive x lt).le
  have mon : (X : ℝ[X])^(2*m)∣X^d := pow_dvd_pow X de
  have deg : (X^d : ℝ[X]).degree≤E.degree := by
    rw [degree_X_pow,degree_eq_natDegree (leadingCoeff_ne_zero.mp P.leading.ne')]
  obtain ⟨C,cp,bound⟩ := positive_polynomial_ratio (dvd_X_pow_of_support_lower P.even_low) mon
    P.coefficient P.positive deg
  have tail (x : ℝ) (xp : 1≤x) : C⁻¹*x^d≤E.eval x := by
    rw [← div_eq_inv_mul,div_le_iff₀ cp,mul_comm]
    simpa only [eval_pow,eval_X,abs_of_nonneg (pow_nonneg (zero_le_one.trans xp) _)] using bound x (zero_le_one.trans xp)
  obtain ⟨_,_,B,Bp,balanced⟩ := prepared_balance_limit P.seed_min P.seed_odd P.even_low P.odd_low P.coefficient
    P.positive P.degree P.even_eval P.odd_eval b
  have nz (i) : depthIntegral E.eval Q.eval (H i)≠0 := fun eq => (by simpa only [eq,mul_zero,lt_self_iff_false] using signed i : False)
  have raw := prepared_negative_depth_signs hm P.seed_odd (by omega : m<d) bp Bp.le (inv_pos.mpr cp) ep tail
    P.degree P.even_eval P.odd_eval P.double_zero.1 P.double_zero.2 H pos nz
  filter_upwards [raw,balanced] with T hits bal
  dsimp only
  intro i
  obtain ⟨y,z,left,right,gap⟩ := hits _ bal.1 i
  refine ⟨y,z,left,right,?_⟩
  apply pos_of_mul_pos_right (a := (depthIntegral E.eval Q.eval (H i))^2) _ (sq_nonneg _)
  linarith only [mul_pos (signed i) gap]

/-- A positive lowest odd coefficient keeps the balancing seed nonzero
and hence realizes the full pre-fold support at the balance itself. -/
theorem PreparationProfile.balanced_support {E Q : ℝ[X]} {m : ℕ} (P : PreparationProfile E Q m)
    (positive : 0<Q.coeff (2*m-1)) {b : ℝ} (bp : 0<b) :
    ∀ᶠ T : ℝ in atTop, let lam := preparedBalance E Q m T b
      lam<0 ∧ (preparedPolynomial E Q m T b lam).support=insert m (E.support∪Q.support) := by
  obtain ⟨_,u,_,up,window⟩ := prepared_balance_negative_interval P.seed_min P.seed_odd P.even_low
    P.odd_low P.coefficient positive P.positive P.degree P.even_eval P.odd_eval bp
  have hm := P.seed_min
  have outside : m∉E.support∪Q.support := by
    intro mem
    rcases Finset.mem_union.mp mem with left|right
    · have := P.even_low _ left; omega
    · have := P.odd_low _ right; omega
  filter_upwards [window,eventually_gt_atTop (0:ℝ)] with T bound tp
  have neg := bound.2.trans up
  exact ⟨neg,(preparedPolynomial_support tp.ne' bp.ne' neg.ne
    (disjoint_support_of_parity P.even_eval P.odd_eval) outside).trans (by ext; simp)⟩

end SparseLienard
