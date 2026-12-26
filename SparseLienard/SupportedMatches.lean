module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Persistence

public section

/-! Exact support bookkeeping for persistence of simple physical matches. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target

/-- The only coefficient that can disappear in a monomial perturbation
is the perturbed coefficient itself. -/
theorem support_add_rotation {P : ℝ[X]} {a : ℝ} {m : ℕ} (avoid : a≠ -P.coeff m) :
    (P+C a*X^m).support=insert m P.support := by
  ext i
  by_cases eq : i=m
  · subst i
    simp only [mem_support_iff,coeff_add,C_mul_X_pow_eq_monomial,coeff_monomial_same,Finset.mem_insert_self,iff_true]
    exact fun zero => avoid (by linarith only [zero])
  · simp [mem_support_iff,C_mul_X_pow_eq_monomial,coeff_monomial,eq]

/-- Simple physical matches for a polynomial persist in the coefficient
space indexed by exactly its nonzero exponents. -/
theorem openRealization_of_matches_on_support {P : ℝ[X]} {S : Finset ℕ} (supp : P.support=S)
    (zero : 0∉S) {n : ℕ} (y b : Fin n → ℝ) (inj : Function.Injective y)
    (r : ∀ i, HalfFlight (field P 1) 1 (y i) (b i))
    (l : ∀ i, HalfFlight (field P 1) (-1) (y i) (b i))
    (simple : ∀ i, deriv (lowerHit (field P 1) 1) (y i)≠deriv (lowerHit (field P 1) (-1)) (y i)) :
    openRealization S n := by
  let c := fun i : S => P.coeff i.val
  have coeffs (i : S) : c i≠0 := mem_support_iff.mp (show i.val∈P.support by rw [supp]; exact i.property)
  have repr : primitive S c=P := by
    ext i
    rw [coeff_primitive]
    by_cases inside : i∈S
    · simp [inside,c]
    · have off : P.coeff i=0 := notMem_support_iff.mp (by rwa [supp])
      simp [inside,off]
  apply openRealization_of_simple_matches S zero c coeffs y b inj
  · rwa [repr]
  · rwa [repr]
  · rwa [repr]

/-- One open coefficient neighborhood of the specified regular polynomial
keeps the exact support and a hyperbolic orbit in every original window. -/
theorem open_marked_neighborhood {P : ℝ[X]} {S : Finset ℕ} (supp : P.support=S)
    (zero : 0∉S) {n : ℕ} (y b lo hi : Fin n → ℝ) (inside : ∀ i, y i∈Ioo (lo i) (hi i))
    (inj : Function.Injective y) (r : ∀ i, HalfFlight (field P 1) 1 (y i) (b i))
    (l : ∀ i, HalfFlight (field P 1) (-1) (y i) (b i))
    (simple : ∀ i, deriv (lowerHit (field P 1) 1) (y i)≠deriv (lowerHit (field P 1) (-1)) (y i)) :
    ∃ V : Set (S → ℝ), IsOpen V ∧ (fun i => P.coeff i.val)∈V ∧ ∀ c∈V,
      (primitive S c).support=S ∧ MarkedOrbitsIn lo hi (HyperbolicLimitCycle (field (primitive S c) 1)) := by
  let c := fun i : S => P.coeff i.val
  have nz (i : S) : c i≠0 := mem_support_iff.mp (supp ▸ i.property)
  have repr : primitive S c=P := by
    ext i; rw [coeff_primitive]
    by_cases h : i∈S
    · simp [c,h]
    · simp [h,notMem_support_iff.mp (show i∉P.support by rwa [supp])]
  have vanish (u : S → ℝ) : (primitive S u).eval 0=0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_primitive,dite_eq_right]; simp [zero]
  have all := persist_simple_matches_in (primitive S) vanish (smooth_coefficient_field S) c y b lo hi inside inj
    (by rwa [repr]) (by rwa [repr]) (by rwa [repr])
  obtain ⟨V,stable,op,center⟩ := mem_nhds_iff.mp (all.and ((open_nonzero_coefficients S).mem_nhds nz))
  exact ⟨V,op,center,fun u hu => ⟨support_primitive S u (stable hu).2,(stable hu).1⟩⟩

end SparseLienard