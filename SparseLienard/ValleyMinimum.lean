module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OneValleyGeometry
public import SparseLienard.CappedVariation

@[expose] public section

/-! Actual minimizing radii on a one-valley suffix, and the first
variation of its capped minimum at almost every radius. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

def valleyFoot (a c x : ℝ) := if x<a ∨ c≤x then x else c

/-- Below the landing the left endpoint minimizes, between landing and
floor the floor minimizes, and beyond the floor the left endpoint again
minimizes. The strict statement excludes just the tied landing. -/
theorem OneValley.unique_suffix {f : ℝ → ℝ} {p c a x A : ℝ} (S : OneValley f p c)
    (aa : a∈Ioo 0 p) (level : f a=f c) (ca : c≤A) (hx : x∈Icc 0 A) (xa : x≠a) :
    let v := valleyFoot a c x
    v∈Icc x A ∧ ∀ y∈Icc x A, y≠v → f v<f y := by
  have pc := S.crest_lt_floor
  have am : a∈Icc 0 p := ⟨aa.1.le,aa.2.le⟩
  by_cases pre : x<a
  · simp only [valleyFoot,pre,true_or,ite_true]
    refine ⟨⟨le_rfl,hx.2⟩,fun y hy ne => ?_⟩
    have small := S.firstRise (show x∈Icc 0 p from ⟨hx.1,pre.le.trans aa.2.le⟩) am pre
    by_cases yp : y≤p
    · exact S.firstRise ⟨hx.1,pre.le.trans aa.2.le⟩ ⟨hx.1.trans hy.1,yp⟩ (lt_of_le_of_ne hy.1 ne.symm)
    · rw [level] at small
      rcases le_total y c with yc|cy
      · exact small.trans_le (S.descent.antitoneOn ⟨le_of_not_ge yp,yc⟩ ⟨pc.le,le_rfl⟩ yc)
      · exact small.trans_le (S.lastRise.monotoneOn (Set.mem_Ici.mpr (le_refl c)) cy cy)
  · by_cases post : c≤x
    · simp only [valleyFoot,post,or_true,ite_true]
      exact ⟨⟨le_rfl,hx.2⟩,fun y hy ne => S.lastRise post (post.trans hy.1) (lt_of_le_of_ne hy.1 ne.symm)⟩
    · simp only [valleyFoot,pre,post,or_self,ite_false]
      have ax := lt_of_le_of_ne (le_of_not_gt pre) xa.symm
      refine ⟨⟨(lt_of_not_ge post).le,ca⟩,fun y hy ne => ?_⟩
      by_cases yp : y≤p
      · rw [← level]; exact S.firstRise am ⟨hx.1.trans hy.1,yp⟩ (ax.trans_le hy.1)
      · rcases lt_or_gt_of_ne ne with yc|cy
        · exact S.descent ⟨le_of_not_ge yp,yc.le⟩ ⟨pc.le,le_rfl⟩ yc
        · exact S.lastRise (Set.mem_Ici.mpr (le_refl c)) cy.le cy

def valleyCapJet (E Q : ℝ[X]) (a c h x : ℝ) :=
  if E.eval (valleyFoot a c x)<h then Q.eval (valleyFoot a c x) else 0

theorem OneValley.cap_at_radius {E Q R : ℝ[X]} {p c a h A x : ℝ} (S : OneValley E.eval p c)
    (aa : a∈Ioo 0 p) (eq : E.eval a=E.eval c) (ca : c≤A) (hx : x∈Icc 0 A) :
    profileCap E Q R 0 h A x=min h (E.eval (valleyFoot a c x)) := by
  by_cases xa : x=a
  · subst x
    have ac := aa.2.trans S.crest_lt_floor
    have floor (y : ℝ) (hy : y∈Icc a A) : E.eval c≤E.eval y := by
      by_cases yp : y≤p
      · rw [← eq]; exact S.firstRise.monotoneOn ⟨aa.1.le,aa.2.le⟩ ⟨aa.1.le.trans hy.1,yp⟩ hy.1
      · rcases le_total y c with yc|cy
        · exact S.descent.antitoneOn ⟨le_of_not_ge yp,yc⟩ ⟨S.crest_lt_floor.le,le_rfl⟩ yc
        · exact S.lastRise.monotoneOn (Set.mem_Ici.mpr (le_refl c)) cy cy
    obtain ⟨u,hu,val,small⟩ := suffixMin_attained hx.2 E.continuous.continuousOn
    rw [profileCap_zero,← val,le_antisymm (small c ⟨ac.le,ca⟩) (floor u hu)]
    simp [valleyFoot,not_le.mpr ac]
  obtain ⟨hv,unique⟩ := S.unique_suffix aa eq ca hx xa
  obtain ⟨u,hu,atU,least⟩ := suffixMin_attained hx.2 E.continuous.continuousOn
  have uv : u=valleyFoot a c x := by by_contra ne; exact (unique u hu ne).not_ge (least _ hv)
  rw [profileCap_zero,← atU,uv]

theorem OneValley.cap_deriv_at_radius {E Q R : ℝ[X]} {p c a h A x : ℝ} (S : OneValley E.eval p c)
    (aa : a∈Ioo 0 p) (eq : E.eval a=E.eval c) (ca : c≤A) (hx : x∈Icc 0 A) (xa : x≠a)
    (reg : E.eval (valleyFoot a c x)≠h) {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) :
    HasDerivAt (fun t => profileCap E Q R (t,s t) h A x) (valleyCapJet E Q a c h x) 0 := by
  obtain ⟨hv,unique⟩ := S.unique_suffix aa eq ca hx xa
  apply hasDerivAt_profileCap hv _ _ reg sd sz
  · intro y hy; rcases eq_or_ne y (valleyFoot a c x) with rfl|ne
    · exact le_rfl
    · exact (unique _ hy ne).le
  · exact fun y hy e => by by_contra ne; exact (unique _ hy ne).ne' e

theorem OneValley.cap_deriv_ae {E Q R : ℝ[X]} {p c a h A : ℝ} (S : OneValley E.eval p c)
    (aa : a∈Ioo 0 p) (eq : E.eval a=E.eval c) (ca : c≤A) (reg : E.eval c≠h)
    {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 A),
      HasDerivAt (fun t => profileCap E Q R (t,s t) h A x) (valleyCapJet E Q a c h x) 0 := by
  have ne : E-C h≠0 := fun e => reg (by have := congrArg (Polynomial.eval c) (sub_eq_zero.mp e); simpa using this)
  have finite := finite_setOfPred_isRoot ne
  have almost : ∀ᵐ x : ℝ ∂volume, E.eval x≠h := by
    rw [ae_iff]; convert! finite.measure_zero volume using 1
    congr 1; ext x; simp [Polynomial.IsRoot,sub_eq_zero]
  filter_upwards [ae_restrict_of_ae almost,ae_restrict_of_ae (volume.ae_ne a),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := A))] with x nh xa hx
  exact S.cap_deriv_at_radius aa eq ca (Ioc_subset_Icc_self hx) xa (by
    dsimp only [valleyFoot]; split <;> assumption) sd sz

end SparseLienard
