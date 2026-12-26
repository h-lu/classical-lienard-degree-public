module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.InwardRadius
public import SparseLienard.LowerBarrier

public section

/-! Finite radial shooting strictly below a known inward leg. The clipped
Picard equation agrees with the original equation throughout the solution. -/
noncomputable section
namespace SparseLienard
open Set Filter Metric
open scoped Topology NNReal

private theorem nonneg_from_interior_anchor {w v : ℝ → ℝ} {R s : ℝ} (hs : s ∈ Icc 0 R)
    (wc : ContinuousOn w (Icc 0 R)) (ws : 0 ≤ w s)
    (dw : ∀ t ∈ Ioo 0 R, HasDerivAt w (v t) t)
    (stationary : ∀ t ∈ Ioo 0 R, w t < 0 → v t=0) :
    ∀ x ∈ Icc 0 R, 0 ≤ w x := by
  intro x hx
  rcases le_total s x with sx|xs
  · have mem (t : ℝ) (ht : t ∈ Icc 0 (x-s)) : s+t ∈ Icc 0 R :=
      ⟨by linarith [hs.1,ht.1],by linarith [hx.2,ht.2]⟩
    have mid (t : ℝ) (ht : t ∈ Ioo 0 (x-s)) : s+t ∈ Ioo 0 R :=
      ⟨by linarith [hs.1,ht.1],by linarith [hx.2,ht.2]⟩
    have e := nonneg_of_deriv_on_negative (sub_nonneg.mpr sx)
      (f := fun t => w (s+t)) (d := fun t => v (s+t))
      (wc.comp (continuous_const.add continuous_id).continuousOn mem) (by simpa using ws)
      (fun t ht => by simpa [Function.comp_def] using (dw _ (mid t ht)).comp t ((hasDerivAt_id t).const_add s))
      (fun t ht neg => (stationary _ (mid t ht) neg).ge)
    simpa using e
  · have mem (t : ℝ) (ht : t ∈ Icc 0 (s-x)) : s-t ∈ Icc 0 R :=
      ⟨by linarith [hx.1,ht.2],by linarith [hs.2,ht.1]⟩
    have mid (t : ℝ) (ht : t ∈ Ioo 0 (s-x)) : s-t ∈ Ioo 0 R :=
      ⟨by linarith [hx.1,ht.2],by linarith [hs.2,ht.1]⟩
    have e := nonneg_of_deriv_on_negative (sub_nonneg.mpr xs)
      (f := fun t => w (s-t)) (d := fun t => -(v (s-t)))
      (wc.comp (continuous_const.sub continuous_id).continuousOn mem) (by simpa using ws)
      (fun t ht => by simpa [Function.comp_def] using (dw _ (mid t ht)).comp t ((hasDerivAt_id t).const_sub s))
      (fun t ht neg => by rw [stationary _ (mid t ht) neg]; simp)
    simpa using e

/-- On either side of an arbitrary anchor, an inward graph admits every
initial ordinate below its own. The new solution stays below the reference
on the full closed interval. -/
theorem InwardGraphOn.shoot_below {q ref : ℝ → ℝ} {ε R s h : ℝ}
    (qc : ContinuousOn q (Icc 0 R)) (G : InwardGraphOn q ε (Icc 0 R) ref)
    (he : 0 ≤ ε) (hs : s ∈ Icc 0 R) (anchor : h ≤ ref s) :
    ∃ y : ℝ → ℝ, InwardGraphOn q ε (Icc 0 R) y ∧ y s=h ∧
      ∀ x ∈ Icc 0 R, y x ≤ ref x := by
  let I := Icc 0 R
  obtain ⟨u,hu,smallest⟩ := isCompact_Icc.exists_isMinOn ⟨s,hs⟩ (qc.sub G.continuous)
  let δ := q u-ref u
  have δpos : 0<δ := sub_pos.mpr (G.below u hu)
  let den := fun x y => q x-min y (ref x)
  let F := fun x y => ε*x/den x y
  have floor (x : ℝ) (hx : x ∈ I) (y : ℝ) : δ ≤ den x y := by
    exact (smallest hx).trans (sub_le_sub_left (min_le_right y _) _)
  have pos (x : ℝ) (hx : x ∈ I) (y : ℝ) := δpos.trans_le (floor x hx y)
  have R0 := hs.1.trans hs.2
  let L : ℝ≥0 := ⟨ε*R/δ,by positivity⟩
  let K : ℝ≥0 := ⟨ε*R/δ^2,by positivity⟩
  have lip (x : ℝ) (hx : x ∈ I) : LipschitzWith K (F x) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Real.dist_eq,Real.dist_eq]
    have sub : F x y-F x z=ε*x*(den x z-den x y)/(den x y*den x z) := by
      dsimp only [F]; field_simp [(pos x hx y).ne',(pos x hx z).ne']
    have delta : |den x z-den x y| ≤ |y-z| := by
      simpa only [den, sub_sub_sub_cancel_left, sub_self, abs_zero, max_eq_left (abs_nonneg (y-z))]
        using abs_min_sub_min_le_max y (ref x) z (ref x)
    have product : δ^2 ≤ den x y*den x z := by
      simpa only [pow_two] using mul_le_mul (floor x hx y) (floor x hx z) δpos.le (pos x hx y).le
    rw [sub,abs_div,abs_mul,abs_of_nonneg (mul_nonneg he hx.1),abs_of_pos (mul_pos (pos x hx y) (pos x hx z))]
    calc
      _ ≤ (ε*R*|y-z|)/δ^2 := div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hx.2 he) delta (abs_nonneg _) (by positivity)) (by positivity) product
      _ = (K:ℝ)*|y-z| := by change _ = (ε*R/δ^2)*|y-z|; ring
  have pl : IsPicardLindelof F (⟨s,hs⟩ : Icc 0 R) h (L*Real.toNNReal R) 0 L K := by
    refine ⟨fun x hx => (lip x hx).lipschitzOnWith,?_,?_,?_⟩
    · intro y _
      exact (continuousOn_const.mul continuousOn_id).div
        (qc.sub (continuousOn_const.inf G.continuous)) (fun x hx => (pos x hx y).ne')
    · intro x hx y _
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (mul_nonneg he hx.1) (pos x hx y).le)]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hx.2 he) δpos (floor x hx y)
    · change (L:ℝ)*max (R-s) (s-0) ≤ (L:ℝ)*Real.toNNReal R-0
      rw [Real.coe_toNNReal _ R0,sub_zero,sub_zero]
      exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ hs.1) hs.2) L.coe_nonneg
  obtain ⟨y,init,ode⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have yc : ContinuousOn y I := fun x hx => (ode x hx).continuousWithinAt
  have dy (x : ℝ) (hx : x ∈ Ioo 0 R) := (ode x ⟨hx.1.le,hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  let w := fun x => ref x-y x
  let v := fun x => ε*x/(q x-ref x)-F x (y x)
  have cmp := nonneg_from_interior_anchor (w := w) (v := v) hs (G.continuous.sub yc)
    (by simpa [w,init] using sub_nonneg.mpr anchor)
    (fun x hx => (G.equation x (by rwa [interior_Icc])).sub (dy x hx)) (by
      intro x hx neg
      change ref x-y x<0 at neg
      simp [v,F,den,min_eq_right (sub_neg.mp neg).le])
  have le (x : ℝ) (hx : x ∈ I) : y x≤ref x := sub_nonneg.mp (cmp x hx)
  refine ⟨y,⟨yc,fun x hx => (le x hx).trans_lt (G.below x hx),?_⟩,init,le⟩
  intro x hx
  have inside : x ∈ Ioo 0 R := by rwa [interior_Icc] at hx
  simpa only [F,den,min_eq_left (le x (interior_subset hx))] using dy x inside

end SparseLienard
