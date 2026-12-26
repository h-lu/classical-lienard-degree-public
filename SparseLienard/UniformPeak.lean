module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SymmetricVariation

public section

/-! Uniform first variation of a compact maximum at a strict peak. The
perturbation depends on an arbitrary compact family of parameters. -/
noncomputable section
namespace SparseLienard
open Set Filter
open scoped Topology

/-- At positive small scales, every value is below the first-order
expansion at the strict peak, uniformly in the compact parameter. -/
theorem compact_peak_upper_jet {α : Type*} [TopologicalSpace α] {K : Set α} (compact : IsCompact K)
    {J : Set ℝ} (jc : IsCompact J) {E : ℝ → ℝ} (ec : Continuous E) {p : ℝ}
    (peak : ∀ x∈J, x≠p → E x<E p) (D : ℝ × α × ℝ → ℝ) (dc : Continuous D)
    {η : ℝ} (ep : 0<η) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ w∈K, ∀ x∈J, 0<t →
      E x+t*D (t,w,x)<E p+t*(D (0,w,p)+η) := by
  let U : ℝ × α × ℝ → ℝ := fun z => D (0,z.2.1,p)+η
  have uc : Continuous U := (dc.comp (continuous_const.prodMk ((continuous_fst.comp continuous_snd).prodMk
    continuous_const))).add continuous_const
  suffices all : ∀ᶠ t : ℝ in 𝓝 0, ∀ y∈K ×ˢ J, y.2∈J → 0<t →
      E y.2+t*D (t,y)<E p+t*U (t,y) by
    filter_upwards [all] with t each
    exact fun w hw x hx => each (w,x) ⟨hw,hx⟩ hx
  apply (compact.prod jc).eventually_forall_of_forall_eventually
  rintro ⟨w,x⟩ ⟨_,hx⟩
  by_cases eq : x=p
  · subst x
    have nearby := dc.continuousAt.eventually_lt uc.continuousAt
      (show D (0,w,p)<U (0,w,p) from lt_add_of_pos_right _ ep)
    filter_upwards [nearby] with z h
    intro inside tp
    have le : E z.2.2≤E p := by
      rcases eq_or_ne z.2.2 p with same|ne
      · rw [same]
      · exact (peak _ inside ne).le
    exact add_lt_add_of_le_of_lt le (mul_lt_mul_of_pos_left h tp)
  · have c1 : Continuous (fun z : ℝ × α × ℝ => E z.2.2+z.1*D z) :=
      (ec.comp (continuous_snd.comp continuous_snd)).add (continuous_fst.mul dc)
    have c2 : Continuous (fun z : ℝ × α × ℝ => E p+z.1*U z) := continuous_const.add (continuous_fst.mul uc)
    apply (c1.continuousAt.eventually_lt c2.continuousAt
      (show E x+0*D (0,w,x)<E p+0*U (0,w,x) by simpa using peak x hx eq)).mono
    exact fun _ h _ _ => h

/-- The value at the fixed peak supplies the uniform lower bound. -/
theorem compact_peak_lower_jet {α : Type*} [TopologicalSpace α] {K : Set α} (compact : IsCompact K)
    (D : ℝ × α × ℝ → ℝ) (dc : Continuous D) (p : ℝ) {η : ℝ} (ep : 0<η) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ w∈K, D (0,w,p)-η<D (t,w,p) := by
  apply compact.eventually_forall_of_forall_eventually
  intro w _
  have a : Continuous (fun z : ℝ × α => D (0,z.2,p)-η) :=
    (dc.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_const))).sub continuous_const
  have b : Continuous (fun z : ℝ × α => D (z.1,z.2,p)) :=
    dc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  exact a.continuousAt.eventually_lt b.continuousAt (sub_lt_self (D (0,w,p)) ep)

end SparseLienard
