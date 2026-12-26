module
public import Mathlib

public section

/-! Scalar barriers, primitives and increments on closed real intervals. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory
open scoped Topology

/-- A scalar solution initially above a level stays strictly above it
when its derivative is nonnegative throughout that upper region. -/
theorem stays_above_of_growing {f v : ℝ → ℝ} {a b k : ℝ}
    (fc : ContinuousOn f (Icc a b)) (init : k<f a) (df : ∀ x ∈ Ioo a b, HasDerivAt f (v x) x)
    (grow : ∀ x ∈ Ioo a b, k<f x → 0 ≤ v x) : ∀ x ∈ Icc a b, k<f x := by
  intro x hx
  by_contra! meet
  let Z := Icc a x ∩ f ⁻¹' Iic k
  have compact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    ((fc.mono (Icc_subset_Icc_right hx.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t,⟨ht,atT⟩,first⟩ := compact.exists_isLeast ⟨x,right_mem_Icc.mpr hx.1,meet⟩
  have inc : MonotoneOn f (Icc a t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fc.mono (Icc_subset_Icc_right (ht.2.trans hx.2)))
      (f' := v)
    · intro r hr; rw [interior_Icc] at hr
      exact (df r ⟨hr.1,hr.2.trans_le (ht.2.trans hx.2)⟩).hasDerivWithinAt
    · intro r hr; rw [interior_Icc] at hr
      apply grow r ⟨hr.1,hr.2.trans_le (ht.2.trans hx.2)⟩
      exact lt_of_not_ge (fun le => hr.2.not_ge (first ⟨⟨hr.1.le,hr.2.le.trans ht.2⟩,le⟩))
  exact init.not_ge ((inc (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1).trans atT)

/-- Extend a continuous integrand from a closed interval and take an
antiderivative with the prescribed derivative at both endpoints. -/
theorem interval_primitive {f : ℝ → ℝ} {a b : ℝ} (ab : a≤b) (fc : ContinuousOn f (Icc a b)) :
    ∃ J : ℝ → ℝ, Continuous J ∧ ∀ x∈Icc a b, HasDerivAt J (f x) x := by
  let clip := fun x => max a (min b x)
  have cont : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have mem (x) : clip x∈Icc a b := ⟨le_max_left ..,max_le ab (min_le_left ..)⟩
  let F := fun x => ∫ u in a..x, f (clip u)
  have d (x) : HasDerivAt F (f (clip x)) x := ((fc.comp_continuous cont mem).integral_hasStrictDerivAt a x).hasDerivAt
  refine ⟨F,continuous_iff_continuousAt.mpr (fun x => (d x).continuousAt),fun x hx => ?_⟩
  simpa only [clip,min_eq_right hx.2,max_eq_right hx.1] using d x

theorem interval_increment_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (ab : a≤b)
    (fc : ContinuousOn f (Icc a b)) (df : ∀ x∈Ioo a b, HasDerivAt f (f' x) x)
    (sign : ∀ x∈Ioo a b, 0≤f' x) : 0≤f b-f a := by
  rcases ab.eq_or_lt with rfl|lt
  · simp
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope f f' lt fc df
  have pos : 0≤(f b-f a)/(b-a) := eq ▸ sign x hx
  have := (le_div_iff₀ (sub_pos.mpr lt)).mp pos
  simpa only [zero_mul] using this

theorem interval_increment_bound {f f' : ℝ → ℝ} {a b M : ℝ} (ab : a≤b)
    (fc : ContinuousOn f (Icc a b)) (df : ∀ x∈Ioo a b, HasDerivAt f (f' x) x)
    (bound : ∀ x∈Ioo a b, |f' x|≤M) : |f b-f a|≤M*(b-a) := by
  rcases ab.eq_or_lt with rfl|lt
  · simp
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope f f' lt fc df
  have atX := bound x hx
  rwa [eq,abs_div,abs_of_pos (sub_pos.mpr lt),div_le_iff₀ (sub_pos.mpr lt)] at atX

end SparseLienard
