module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Field

@[expose] public section

noncomputable section
namespace SparseLienard

open Polynomial Set

def primitive (S : Finset ℕ) (c : S → ℝ) : ℝ[X] :=
  ∑ i : S, monomial (i : ℕ) (c i)

theorem coeff_primitive (S : Finset ℕ) (c : S → ℝ) (n : ℕ) :
    (primitive S c).coeff n = if h : n ∈ S then c ⟨n,h⟩ else 0 := by
  classical
  simp only [primitive, finsetSum_coeff, coeff_monomial_apply]
  split_ifs with hn
  · rw [Finset.sum_eq_single (⟨n,hn⟩ : S)]
    · simp
    · intro d _ hd
      exact ite_eq_right (fun e => hd (Subtype.ext e))
    · simp
  · apply Finset.sum_eq_zero
    intro d _
    have hd : (d : ℕ) ≠ n := fun e => hn (e ▸ d.property)
    simp [hd]

theorem support_primitive (S : Finset ℕ) (c : S → ℝ) (hc : ∀ i, c i ≠ 0) :
    (primitive S c).support = S := by
  classical
  ext n
  rw [mem_support_iff, coeff_primitive]
  split_ifs with hn
  · exact iff_of_true (hc _) hn
  · simp [hn]

theorem open_nonzero_coefficients (S : Finset ℕ) :
    IsOpen {c : S → ℝ | ∀ i, c i ≠ 0} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_ne_fun (continuous_apply i) continuous_const)

/-- All labels refer to distinct sets in the physical plane of the same field. -/
def hasCycles (P : ℝ[X]) (n : ℕ) : Prop :=
  ∃ O : Fin n → Set Hilbert16Target.Plane, Function.Injective O ∧
    ∀ i, Hilbert16Target.HyperbolicLimitCycle (field P 1) (O i)

def openRealization (S : Finset ℕ) (n : ℕ) : Prop :=
  ∃ U : Set (S → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ c ∈ U,
    (primitive S c).support = S ∧ hasCycles (primitive S c) n

end SparseLienard
