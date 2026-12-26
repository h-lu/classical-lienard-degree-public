module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Descartes

public section

/-! A support-size bound for the number of positive critical points
of a real polynomial, including multiplicity. Saturation identifies
all the roots from a known finite ordered family. -/
noncomputable section
namespace SparseLienard
open Polynomial Finset

theorem signVariations_lt_terms (P : ℝ[X]) (nz : P≠0) : P.signVariations<P.support.card := by
  have card := P.card_support_eraseLead_add_one nz
  by_cases zero : P.eraseLead=0
  · have mon := P.eraseLead_add_monomial_natDegree_leadingCoeff
    rw [zero,zero_add] at mon
    rw [← mon,Polynomial.signVariations_monomial]
    have positive := Finset.card_pos.mpr (Polynomial.support_nonempty.mpr nz)
    rwa [mon]
  · have ih := signVariations_lt_terms P.eraseLead zero
    have bound := P.signVariations_le_eraseLead_succ
    omega
termination_by P.support.card
decreasing_by have := P.card_support_eraseLead_add_one nz; omega

theorem derivative_terms_le (P : ℝ[X]) : P.derivative.support.card≤P.support.card :=
  Finset.card_le_card_of_injOn Nat.succ (fun _ hx => Polynomial.of_mem_support_derivative hx) Nat.succ_injective.injOn

/-- With at most one more term than displayed positive critical radii,
no further positive critical radius or extra multiplicity is possible. -/
theorem sparse_critical_exhaustion {P : ℝ[X]} {N : ℕ} (nz : P.derivative≠0)
    (terms : P.support.card≤N+1) (r : Fin N → ℝ) (inj : Function.Injective r)
    (known : ∀ i, 0<r i ∧ P.derivative.eval (r i)=0) :
    P.derivative.roots.countP (0<·)=N ∧
      ∀ x>0, P.derivative.eval x=0 ↔ ∃ i, r i=x := by
  classical
  let T := Finset.univ.image r
  have card : T.card=N := by simp [T,Finset.card_image_of_injective _ inj]
  have bound := P.derivative.roots_countP_pos_le_signVariations
  have sv := signVariations_lt_terms P.derivative nz
  have count := derivative_terms_le P
  have upper : P.derivative.roots.countP (0<·)≤T.card := by omega
  have roots : ∀ x∈T, 0<x ∧ P.derivative.IsRoot x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact known i
  have sub : T⊆(P.derivative.roots.filter (0<·)).toFinset := by
    intro x hx
    simpa [Polynomial.mem_roots nz] using And.intro (roots x hx).2 (roots x hx).1
  have lower := (Finset.card_le_card sub).trans (Multiset.toFinset_card_le _)
  rw [← Multiset.countP_eq_card_filter] at lower
  refine ⟨by omega,fun x xp => ⟨fun root => ?_,?_⟩⟩
  · have mem := Certificate.exhaust_positive_roots P.derivative nz T roots upper x xp root
    simpa [T] using mem
  · rintro ⟨i,rfl⟩
    exact (known i).2

end SparseLienard
