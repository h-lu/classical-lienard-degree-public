module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SparsePolynomial

@[expose] public section

/-! Descartes' rule for real sparse polynomials with coefficients enclosed by rational boxes. -/
noncomputable section
namespace SparseLienard.Certificate
open Polynomial

namespace Box
/-- A signed box carries a fixed sign, including the exactly zero case. -/
def signed (b : Box) : Bool := decide (0 < b.lo ∨ b.hi < 0 ∨ (b.lo=0 ∧ b.hi=0))

theorem same_sign {b : Box} {x : ℝ} (hx : b.Contains x) (check : b.signed = true) :
    SignType.sign x = SignType.sign b.lo := by
  rcases of_decide_eq_true check with pos|neg|⟨l,r⟩
  · have xpos := ((Rat.cast_pos (K := ℝ)).mpr pos).trans_le hx.1
    simp [sign_eq_one_iff.mpr pos,sign_eq_one_iff.mpr xpos]
  · have xneg := hx.2.trans_lt ((Rat.cast_lt_zero (K := ℝ)).mpr neg)
    have lneg : b.lo < 0 := by exact_mod_cast hx.1.trans_lt xneg
    simp [sign_eq_neg_one_iff.mpr xneg,sign_eq_neg_one_iff.mpr lneg]
  · obtain ⟨hi,lo⟩ := hx
    have xz : x=0 := le_antisymm (by simpa [r] using lo) (by simpa [l] using hi)
    simp [xz,l]
end Box

namespace Terms
variable {ι : Type}

/-- Coefficients at repeated exponents are summed before checking their signs. -/
def coeffBox (v : ι → Box) (k : ℕ) : Terms ι → Box
  | [] => .point 0
  | (j,c)::ts => if j=k then (c.enclose v).add (coeffBox v k ts) else coeffBox v k ts

theorem coeffBox_sound (ts : Terms ι) {v : ι → ℝ} {B : ι → Box}
    (hv : ∀ i, (B i).Contains (v i)) (k : ℕ) :
    (ts.coeffBox B k).Contains ((ts.polynomial v).coeff k) := by
  induction ts with
  | nil => simpa [coeffBox,polynomial] using Box.mem_point 0
  | cons p ts ih =>
    obtain ⟨j,c⟩ := p
    by_cases eq : j=k
    · simpa [coeffBox,polynomial,coeff_monomial_apply,eq] using (Expr.sound c hv).add ih
    · simpa [coeffBox,polynomial,coeff_monomial_apply,eq] using ih

def variationUpper (ts : Terms ι) (B : ι → Box) (n : ℕ) : ℕ :=
  ((List.range (n+1)).reverse.map (fun k => (ts.coeffBox B k).lo)).signVariations

/-- Count positive roots with multiplicity under a certified coefficient sign pattern. -/
theorem positive_roots_bound (ts : Terms ι) {v : ι → ℝ} {B : ι → Box} (hv : ∀ i, (B i).Contains (v i))
    (n : ℕ) (degree : (ts.polynomial v).natDegree=n) (nz : ts.polynomial v ≠ 0)
    (check : (List.range (n+1)).all (fun k => (ts.coeffBox B k).signed) = true) :
    (ts.polynomial v).roots.countP (0 < ·) ≤ ts.variationUpper B n := by
  apply (ts.polynomial v).roots_countP_pos_le_signVariations.trans_eq
  simp only [Polynomial.signVariations,Polynomial.coeffList_of_ne_zero nz,degree,variationUpper]
  apply List.signVariations_congr
  simp only [List.map_map]
  exact List.map_congr_left (fun k hk => Box.same_sign (coeffBox_sound ts hv k)
    (List.all_eq_true.mp check _ (List.mem_reverse.mp hk)))

end Terms

/-- A family of distinct certified positive roots saturating a Descartes
bound exhausts the positive real roots. -/
theorem exhaust_positive_roots (p : ℝ[X]) (nz : p ≠ 0) (S : Finset ℝ)
    (known : ∀ x ∈ S, 0 < x ∧ p.IsRoot x) (bound : p.roots.countP (0 < ·) ≤ S.card) :
    ∀ x, 0 < x → p.IsRoot x → x ∈ S := by
  classical
  let Z := (p.roots.filter (0 < ·)).toFinset
  have mem (x : ℝ) : x ∈ Z ↔ 0 < x ∧ p.IsRoot x := by
    simp [Z,Polynomial.mem_roots nz,and_comm]
  have eq : S=Z := Finset.eq_of_subset_of_card_le (fun x hx => (mem x).mpr (known x hx))
    ((Multiset.toFinset_card_le _).trans (by rwa [← Multiset.countP_eq_card_filter]))
  intro x pos root
  rw [eq]; exact (mem x).mpr ⟨pos,root⟩

/-- A polynomial has no equal values at distinct points of a compact interval
where its derivative has no interior zero. -/
theorem injOn_of_no_critical (p : ℝ[X]) {a b : ℝ}
    (regular : ∀ x ∈ Set.Ioo a b, p.derivative.eval x ≠ 0) : Set.InjOn p.eval (Set.Icc a b) := by
  have neq {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (xy : x < y) : p.eval x ≠ p.eval y := by
    intro equal
    obtain ⟨z,hz,zero⟩ := exists_deriv_eq_slope p.eval xy p.continuous.continuousOn p.differentiableOn
    rw [(p.hasDerivAt z).deriv,← equal,sub_self,zero_div] at zero
    exact regular z ⟨hx.1.trans_lt hz.1,hz.2.trans_le hy.2⟩ zero
  intro x hx y hy eq
  exact le_antisymm (le_of_not_gt (fun lt => neq hy hx lt eq.symm)) (le_of_not_gt (fun lt => neq hx hy lt eq))

end SparseLienard.Certificate
