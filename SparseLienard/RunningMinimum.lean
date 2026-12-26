module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SuffixEnvelope

@[expose] public section

/-! The running minimum of a scalar profile over the suffix of a finite
radial interval. Its Lipschitz bound is inherited from the profile. -/

noncomputable section
namespace SparseLienard
open Set Polynomial
open scoped NNReal

def suffixMin (q : ℝ → ℝ) (R x : ℝ) : ℝ := sInf (q '' Icc x R)

theorem suffixMin_attained {q : ℝ → ℝ} {R x : ℝ} (le : x ≤ R) (qc : ContinuousOn q (Icc x R)) :
    ∃ v ∈ Icc x R, q v = suffixMin q R x ∧ ∀ z ∈ Icc x R, q v ≤ q z := by
  obtain ⟨v,hv,minimal⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr le) qc
  have floor := isMinOn_iff.mp minimal
  have least : IsLeast (q '' Icc x R) (q v) := ⟨mem_image_of_mem _ hv,by
    rintro _ ⟨z,hz,rfl⟩; exact floor z hz⟩
  exact ⟨v,hv,least.csInf_eq.symm,floor⟩

theorem suffixMin_lipschitz {q : ℝ → ℝ} {a R : ℝ} {k : ℝ≥0}
    (lip : LipschitzOnWith k q (Icc a R)) : LipschitzOnWith k (suffixMin q R) (Icc a R) := by
  have ord {x y : ℝ} (hx : x ∈ Icc a R) (hy : y ∈ Icc a R) (xy : x ≤ y) :
      suffixMin q R x ≤ suffixMin q R y ∧ suffixMin q R y-suffixMin q R x ≤ k*(y-x) := by
    have interval (v : ℝ) (h : v ∈ Icc x R) := (Icc_subset_Icc_left hx.1) h
    obtain ⟨u,hu,vu,mu⟩ := suffixMin_attained hx.2 (lip.continuousOn.mono (Icc_subset_Icc_left hx.1))
    obtain ⟨v,hv,vv,mv⟩ := suffixMin_attained hy.2 (lip.continuousOn.mono (Icc_subset_Icc_left hy.1))
    rw [← vu,← vv]
    refine ⟨mu v ((Icc_subset_Icc_left xy) hv),?_⟩
    by_cases sub : y ≤ u
    · exact (sub_nonpos.mpr (mv u ⟨sub,hu.2⟩)).trans (mul_nonneg k.coe_nonneg (sub_nonneg.mpr xy))
    · have uy := le_of_not_ge sub
      have bound := lip.dist_le_mul y hy u (interval u hu)
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr uy)] at bound
      have diff := (le_abs_self (q y-q u)).trans bound
      have dist := mul_le_mul_of_nonneg_left (sub_le_sub_left hu.1 y) k.coe_nonneg
      linarith [mv y (left_mem_Icc.mpr hy.2)]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total x y with xy|yx
  · have ⟨le,bound⟩ := ord hx hy xy
    simpa only [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr le),abs_of_nonpos (sub_nonpos.mpr xy),neg_sub] using bound
  · have ⟨le,bound⟩ := ord hy hx yx
    simpa only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr le),abs_of_nonneg (sub_nonneg.mpr yx)] using bound

/-- In radial coordinates, g is the polynomial extending q'(r)/r
through the axis. -/
theorem exists_radial_slope {P : ℝ[X]} (divisible : X^2 ∣ P) (σ : ℝ) :
    ∃ g : ℝ[X], ∀ r : ℝ, r*g.eval r=σ*P.derivative.eval (σ*r) := by
  obtain ⟨Q,rfl⟩ := divisible
  let L : ℝ[X] := C σ*X
  refine ⟨C (2*σ^2)*Q.comp L+C (σ^3)*X*Q.derivative.comp L,?_⟩
  intro r; simp [L]; ring

end SparseLienard
