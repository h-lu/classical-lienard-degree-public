module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.HyperbolicBrackets
public import SparseLienard.PreparedValleyTests
public import SparseLienard.PreparedSupport

public section

/-! Lifting the actual ordinary brackets on one prepared field to
hyperbolic cycles on a common open set of coefficients. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial

theorem PreparationProfile.open_of_hits {E Q : ℝ[X]} {m n : ℕ} (profile : PreparationProfile E Q m)
    {T b lam : ℝ} (tp : 0<T) (h : Fin (n+1) → ℝ) (ord : StrictMono h) (pos : ∀ i, 0<h i)
    (ω : ℝ) (si : Fin (n+1) → ℝ)
    (hits : ∀ i, SignedPositiveHits (preparedPolynomial E Q m T b lam) (h i) ((-1:ℝ)^i.val*ω) (si i)) :
    openRealization (insert m (preparedPolynomial E Q m T b lam).support) n := by
  have flights := prepared_all_flights profile.seed_min profile.even_low profile.odd_low profile.coefficient profile.positive
    profile.degree profile.even_eval profile.odd_eval tp b lam
  apply openRealization_of_rotating_brackets flights.1 profile.seed_min profile.seed_odd h ord pos ω
  · intro i
    obtain ⟨op,om,_,_,r,l,_,_,signed,_⟩ := hits i
    rw [lowerHit_eq l.some,lowerHit_eq r.some,← mul_assoc]
    exact signed
  · exact flights.2

theorem prepared_rotation_support {E Q : ℝ[X]} {m : ℕ} {T b lam : ℝ} (tn : T≠0) (bn : b≠0)
    (apart : Disjoint E.support Q.support) :
    insert m (preparedPolynomial E Q m T b lam).support=insert m (E.support∪Q.support) := by
  let A := rescaled E T (T^(2*m))
  let B := rescaled Q T (b*T^(2*m-1))
  have aS : A.support=E.support := support_rescaled E tn (pow_ne_zero _ tn)
  have bS : B.support=Q.support := support_rescaled Q tn (mul_ne_zero bn (pow_ne_zero _ tn))
  have both : (A+B).support=E.support∪Q.support := (support_add_separated (aS ▸ bS ▸ apart)).trans (by rw [aS,bS])
  change insert m (A+B+C lam*X^m).support=_
  rw [← both]
  ext i
  by_cases eq : i=m
  · subst i; simp
  · simp [mem_support_iff,C_mul_X_pow_eq_monomial,coeff_monomial,eq]

end SparseLienard
