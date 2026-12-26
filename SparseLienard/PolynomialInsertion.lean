module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ScaleInsertion

@[expose] public section

/-! Insert a finite polynomial shape above a strictly lower-degree
remainder. Scaling changes each coefficient by its own power of the
scale and preserves the exact support. -/
noncomputable section
namespace SparseLienard
open Polynomial Finset

/-- The displayed sparse sum realizes its exact exponent set whenever the
exponents are distinct and all assigned coefficients are nonzero. -/
theorem support_monomial_family {ι : Type*} [Fintype ι] (p : ι → ℕ) (b : ι → ℝ)
    (inj : Function.Injective p) (nz : ∀ k, b k≠0) :
    (∑ k, C (b k)*X^(p k) : ℝ[X]).support = Finset.univ.image p := by
  classical
  ext n
  simp only [mem_support_iff,finsetSum_coeff,C_mul_X_pow_eq_monomial,coeff_monomial_apply,
    Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · intro ne
    by_contra! none
    exact ne (Finset.sum_eq_zero (fun k _ => ite_eq_right (none k)))
  · rintro ⟨k,rfl⟩
    rw [Finset.sum_eq_single k]
    · simpa using nz k
    · intro i _ ik; exact ite_eq_right (fun eq => ik (inj eq))
    · simp

def scaledBlock {ι : Type*} [Fintype ι] (P : ℝ[X]) (α : ℝ) (d : ℕ) (k : ι → ℕ)
    (a : ι → ℝ) (S : ℝ) : ℝ[X] :=
  P+∑ i, C (α*a i/S^(k i))*X^(d+k i)

theorem scaledBlock_eval {ι : Type*} [Fintype ι] (P : ℝ[X]) (α : ℝ) (d : ℕ) (k : ι → ℕ)
    (a : ι → ℝ) (S r : ℝ) :
    (scaledBlock P α d k a S).eval r=insertedProfile P α d (fun t => ∑ i, a i*t^(k i)) S r := by
  simp only [scaledBlock,eval_add,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,insertedProfile,Finset.mul_sum]
  apply congrArg (P.eval r+·)
  apply Finset.sum_congr rfl; intro i _
  rw [pow_add,div_pow]; ring

theorem support_add_separated {P Q : ℝ[X]} (dis : Disjoint P.support Q.support) :
    (P+Q).support=P.support∪Q.support := by
  ext k
  have apart : k∈P.support → k∈Q.support → False := fun hp hq => Finset.disjoint_left.mp dis hp hq
  simp only [Finset.mem_union,mem_support_iff,coeff_add] at *
  by_cases p : P.coeff k=0 <;> by_cases q : Q.coeff k=0 <;> simp_all

theorem scaledBlock_support {ι : Type*} [Fintype ι] {P : ℝ[X]} {d : ℕ} (deg : P.natDegree<d)
    {k : ι → ℕ} (dist : Function.Injective k) {α S : ℝ} (an : α≠0) (sn : S≠0)
    (a : ι → ℝ) (nz : ∀ i, a i≠0) :
    (scaledBlock P α d k a S).support=P.support∪Finset.univ.image (fun i => d+k i) := by
  classical
  let Q : ℝ[X] := ∑ i, C (α*a i/S^(k i))*X^(d+k i)
  have supp : Q.support=Finset.univ.image (fun i => d+k i) :=
    support_monomial_family _ _ (fun _ _ h => dist (Nat.add_left_cancel h))
      (fun i => div_ne_zero (mul_ne_zero an (nz i)) (pow_ne_zero _ sn))
  have dis : Disjoint P.support Q.support := Finset.disjoint_left.mpr (by
    intro u hp hq
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (supp ▸ hq)
    have le := le_natDegree_of_mem_supp _ hp; omega)
  exact (support_add_separated dis).trans (congrArg (P.support∪·) supp)

end SparseLienard
