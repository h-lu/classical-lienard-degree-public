module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MovingDescentAction

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology

private theorem secant_point (f df : ℝ → ℝ) (jet : ∀ x, HasDerivAt f (df x) x) (x y : ℝ) :
    ∃ z∈uIcc x y, f x-f y=df z*(x-y) := by
  have increasing {l r : ℝ} (lt : l<r) :
      ∃ z∈Icc l r, f r-f l=df z*(r-l) := by
    obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope f df lt
      (continuous_iff_continuousAt.mpr (fun x => (jet x).continuousAt)).continuousOn (fun x _ => jet x)
    exact ⟨z,Ioo_subset_Icc_self hz,((eq_div_iff (sub_ne_zero.mpr lt.ne')).mp eq).symm⟩
  rcases lt_trichotomy x y with lt|eq|gt
  · obtain ⟨z,hz,eq⟩ := increasing lt
    exact ⟨z,Icc_subset_uIcc hz,by linarith only [eq]⟩
  · subst y; exact ⟨x,left_mem_uIcc,by simp⟩
  · obtain ⟨z,hz,eq⟩ := increasing gt
    exact ⟨z,Icc_subset_uIcc' hz,eq⟩

/-- A secant between two moving points on a moving common profile.
Both points may coincide infinitely often, and the common profile may
move at a larger order than the signed scale t. -/
theorem moving_pair_observable {ι : Type*} {l : Filter ι} {t x y a : ι → ℝ} {p q v w : ℝ}
    (f df g dg : ι → ℝ → ℝ) (fjet : ∀ i z, HasDerivAt (f i) (df i z) z)
    (gjet : ∀ i z, HasDerivAt (g i) (dg i z) z) (vn : v≠0)
    (xl : Tendsto x l (𝓝 p)) (yl : Tendsto y l (𝓝 p)) (al : Tendsto a l (𝓝 q))
    (derF : ∀ z : ι → ℝ, Tendsto z l (𝓝 p) → Tendsto (fun i => df i (z i)) l (𝓝 v))
    (derG : ∀ z : ι → ℝ, Tendsto z l (𝓝 p) → Tendsto (fun i => dg i (z i)) l (𝓝 w))
    (tn : ∀ᶠ i in l, t i≠0) (eq : ∀ᶠ i in l, f i (x i)-f i (y i)=t i*a i) :
    Tendsto (fun i => (g i (x i)-g i (y i))/t i) l (𝓝 (w*q/v)) := by
  choose u hu slope using fun i => secant_point (f i) (df i) (fjet i) (x i) (y i)
  choose z hz obs using fun i => secant_point (g i) (dg i) (gjet i) (x i) (y i)
  have squeeze (k : ι → ℝ) (h : ∀ i, k i∈uIcc (x i) (y i)) : Tendsto k l (𝓝 p) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun i => min (x i) (y i)) (h:=fun i => max (x i) (y i))
      (by simpa only [min_self] using xl.min yl) (by simpa only [max_self] using xl.max yl) (fun i => (h i).1) (fun i => (h i).2)
  have vf := derF u (squeeze u hu)
  apply (((derG z (squeeze z hz)).mul al).div vf vn).congr'
  filter_upwards [eq,tn,vf.eventually_ne vn] with i atI nonzero regular
  change dg i (z i)*a i/df i (u i)=(g i (x i)-g i (y i))/t i
  rw [obs,div_eq_div_iff regular nonzero]
  linear_combination (dg i (z i))*(slope i) - (dg i (z i))*atI

end ClassicalLienard.Cap

