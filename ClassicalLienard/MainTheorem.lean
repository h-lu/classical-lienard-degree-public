module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.OddDegree
public import ClassicalLienard.EvenProfile
public import ClassicalLienard.ShiftedClosure

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology ENNReal

theorem even_degree_family (t : ℕ) : OpenCycles (12+2*t) (18+7*t) := by
  obtain ⟨U⟩ := even_inner_data t
  have cap := U.shifted_cap (by omega) (by omega) (show Even (10+2*t) from ⟨5+t,by omega⟩)
    (show Odd (7+2*t) from ⟨3+t,by omega⟩)
  have all := openCycles_of_matched_cap (by omega) (.inr (by omega)) cap
  convert all using 1 <;> omega

/-- Theorem 1.1 of the frozen manuscript. The hypotheses of both
parity constructions are discharged. -/
theorem main_theorem : MainClaim := mainClaim_of_parity_families odd_degree_family even_degree_family

theorem exact_degree_open {n : ℕ} (hn : 14≤n) : OpenCycles n (lowerBound n) :=
  degree_bound_of_parity_families odd_degree_family even_degree_family n hn

/-- Corollary 1.2, with the degree-ten core taken before its outer cap. -/
theorem octic_low_degrees :
    OpenCycles 8 9 ∧ OpenCycles 10 10 ∧ OpenCycles 11 15 ∧ OpenCycles 12 18 ∧ OpenCycles 13 22 := by
  obtain ⟨U⟩ := even_inner_data 0
  exact ⟨nine_cycles_from_octic le_rfl,U.windows.openCycles_of_degree_le U.zero (by decide) U.degree.le,
    odd_degree_family 0,even_degree_family 0,odd_degree_family 1⟩

end ClassicalLienard

