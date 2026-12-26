module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.InnerData
public import ClassicalLienard.CapTransfer

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

theorem odd_degree_family (t : ℕ) : OpenCycles (11+2*t) (15+7*t) := by
  obtain ⟨S⟩ := core_stages t
  have deg : S.profile.P.natDegree=8+2*t := by change S.P.natDegree=_; have := S.degree; omega
  have high (k : ℕ) (hk : 7+2*t<k) (odd : Odd k) : S.profile.P.coeff k=0 := by
    apply coeff_eq_zero_of_natDegree_lt; obtain ⟨s,e⟩ := odd; omega
  obtain ⟨U⟩ := S.profile.inner_data (a:=4+3*t) deg (by omega) S.highestOdd high (by omega) (by omega)
  have nz := (mul_ne_zero_iff.mp U.oddTop.ne').2
  have last := alternating_cross U.last U.oddTop (show -((-1:ℝ)^t)*(-1:ℝ)^t<0 by
    rcases neg_one_pow_eq_or ℝ t with e|e <;> rw [e] <;> norm_num)
  have cap := Cap.cap_transfer (g:=1) U.degree (by omega) (by omega) (.inl rfl)
    ⟨4+t,by omega⟩ (show Odd (7+2*t) from ⟨3+t,by omega⟩) U.leading nz U.high U.zero U.focus U.windows 0 U.y U.order
    (fun i => sub_ne_zero.mp (U.different i)) U.flip (by simpa only [entranceDifference,Nat.cast_one,show (2:ℝ)-1=1 by norm_num,mul_one] using last)
  have family := openCycles_of_matched_cap (by omega) (.inl (by omega)) cap
  convert family using 1 <;> omega

end ClassicalLienard

