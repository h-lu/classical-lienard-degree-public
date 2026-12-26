module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ScalarIntervalBounds

public section

/-! The squared-slope action between descending levels is exactly the
height difference times the slope at an intermediate point. -/
noncomputable section
namespace SparseLienard
open Set MeasureTheory

theorem level_action_secant {φ ν : ℝ → ℝ} {l r a b : ℝ} (ha : a∈Icc l r) (hb : b∈Icc l r)
    (fc : ContinuousOn φ (Icc l r)) (vc : ContinuousOn ν (Icc l r))
    (df : ∀ x∈Ioo l r, HasDerivAt φ (-ν x) x) (regular : ∀ x∈Ioo l r, ν x≠0) :
    ∃ s∈uIcc a b, (∫ x in a..b, ν x^2)= -(φ b-φ a)*ν s := by
  have ordered {p q : ℝ} (hp : p∈Icc l r) (hq : q∈Icc l r) (lt : p<q) :
      ∃ s∈Icc p q, (∫ x in p..q, ν x^2)= -(φ q-φ p)*ν s := by
    have sub : Icc p q⊆Icc l r := Icc_subset_Icc hp.1 hq.2
    have into {x} (hx : x∈Ioo p q) : x∈Ioo l r := ⟨hp.1.trans_lt hx.1,hx.2.trans_le hq.2⟩
    obtain ⟨J,jc,jet⟩ := interval_primitive (f := fun x => ν x^2) lt.le ((vc.mono sub).pow 2)
    have action := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := J) lt.le jc.continuousOn
      (fun x hx => jet x ⟨hx.1.le,hx.2.le⟩) (((vc.mono sub).pow 2).intervalIntegrable_of_Icc lt.le)
    obtain ⟨s,hs,secant⟩ := exists_ratio_hasDerivAt_eq_ratio_slope J (fun u => ν u^2) lt jc.continuousOn
      (fun x hx => jet x ⟨hx.1.le,hx.2.le⟩) φ (fun u => -ν u) (fc.mono sub) (fun x hx => df x (into hx))
    refine ⟨s,⟨hs.1.le,hs.2.le⟩,?_⟩
    rw [action]
    apply (mul_right_cancel₀ (regular s (into hs)))
    linarith only [secant]
  rcases lt_trichotomy a b with lt|eq|gt
  · rw [uIcc_of_le lt.le]; exact ordered ha hb lt
  · subst b; exact ⟨a,left_mem_uIcc,by simp⟩
  · obtain ⟨s,hs,val⟩ := ordered hb ha gt
    rw [uIcc_of_ge gt.le]
    refine ⟨s,hs,?_⟩
    rw [intervalIntegral.integral_symm b a,val]; ring

end SparseLienard
