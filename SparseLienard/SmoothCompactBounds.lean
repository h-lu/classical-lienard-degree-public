module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SmoothPolynomialFamily

public section

/-! A common slope and total variation bound for a compact polynomial family. -/
noncomputable section
namespace SparseLienard
open Set Polynomial MeasureTheory
open scoped NNReal

theorem SmoothPoly.compact_variation {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : A → ℝ[X]} (sm : SmoothPoly F) {K : Set A} (compact : IsCompact K)
    {C : ℝ} (cn : 0≤C) :
    ∃ L : ℝ≥0, ∀ w∈K, ∀ x∈Icc 0 C, |(F w).eval x|≤L ∧
      |(F w).eval 0|+(∫ r in (0:ℝ)..x, |(F w).derivative.eval r|)≤L := by
  let f := fun z : A × ℝ => |(F z.1).eval z.2|+|(F z.1).derivative.eval z.2|
  have cont : Continuous f := sm.eval.continuous.abs.add sm.derivPoly.eval.continuous.abs
  obtain ⟨B,bound⟩ := ((compact.prod (isCompact_Icc (a := 0) (b := C))).image cont).bddAbove
  let V := max 0 B
  have vn : 0≤V := le_max_left ..
  let L : ℝ≥0 := ⟨V+C*V,add_nonneg vn (mul_nonneg cn vn)⟩
  refine ⟨L,?_⟩
  intro w hw x hx
  have bounds {y : ℝ} (hy : y∈Icc 0 C) : |(F w).eval y|≤V ∧ |(F w).derivative.eval y|≤V := by
    have h : f (w,y)≤V := (bound (mem_image_of_mem f (show (w,y)∈K ×ˢ Icc 0 C from ⟨hw,hy⟩))).trans (le_max_right ..)
    dsimp only [f] at h
    constructor <;> linarith only [h,abs_nonneg ((F w).eval y),abs_nonneg ((F w).derivative.eval y)]
  have cmp : (∫ r in (0:ℝ)..x, |(F w).derivative.eval r|)≤∫ _ in (0:ℝ)..x, V :=
    intervalIntegral.integral_mono_on hx.1 ((F w).derivative.continuous.abs.intervalIntegrable ..)
      intervalIntegrable_const (fun y hy => (bounds ⟨hy.1,hy.2.trans hx.2⟩).2)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at cmp
  change _≤V+C*V ∧ _≤V+C*V
  exact ⟨(bounds hx).1.trans (le_add_of_nonneg_right (mul_nonneg cn vn)),
    add_le_add (bounds (left_mem_Icc.mpr cn)).1 (cmp.trans (mul_le_mul_of_nonneg_right hx.2 vn))⟩

end SparseLienard
