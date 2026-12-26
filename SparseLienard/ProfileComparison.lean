module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingEstimates

public section

/-! Backward comparison for different profiles. A simultaneous vertical
translation of a profile and its orbit is an exact symmetry of the inward
equation and yields uniform estimates for varying profiles. -/
noncomputable section
namespace SparseLienard
open Set Filter
open scoped Topology

/-- Ordered profiles and ordered terminal data remain ordered back to the
axis. The equation is used at every interior radius where order could fail. -/
theorem InwardGraphOn.compare_profiles {q p y z : ℝ → ℝ} {ε R : ℝ}
    (Y : InwardGraphOn q ε (Icc 0 R) y) (Z : InwardGraphOn p ε (Icc 0 R) z)
    (he : 0≤ε) (order : ∀ x ∈ Icc 0 R, q x ≤ p x) (last : y R≤z R) :
    ∀ a ∈ Icc 0 R, y a≤z a := by
  intro a ha
  let r := fun t => R-t
  have mem (t : ℝ) (ht : t ∈ Icc 0 (R-a)) : r t ∈ Icc 0 R := by
    dsimp only [r]; exact ⟨by linarith [ha.1,ht.2],sub_le_self _ ht.1⟩
  have mid (t : ℝ) (ht : t ∈ Ioo 0 (R-a)) : r t ∈ interior (Icc 0 R) := by
    rw [interior_Icc]; dsimp only [r]; exact ⟨by linarith [ha.1,ht.2],sub_lt_self _ ht.1⟩
  let w := fun t => z (r t)-y (r t)
  let v := fun t => ε*r t/(q (r t)-y (r t))-ε*r t/(p (r t)-z (r t))
  have finish := nonneg_of_deriv_on_negative (f := w) (d := v) (sub_nonneg.mpr ha.2)
    ((Z.continuous.sub Y.continuous).comp (continuous_const.sub continuous_id).continuousOn mem)
    (by simpa [w,r] using sub_nonneg.mpr last) (by
      intro t ht
      convert! ((Z.equation _ (mid t ht)).sub (Y.equation _ (mid t ht))).comp t
        ((hasDerivAt_id t).const_sub R) using 1
      dsimp [v,r]; ring) (by
      intro t ht neg
      have xm := interior_subset (mid t ht)
      change z (r t)-y (r t)<0 at neg
      apply sub_nonneg.mpr
      exact div_le_div_of_nonneg_left (mul_nonneg he xm.1) (sub_pos.mpr (Y.below _ xm))
        (by linarith [order (r t) xm]))
  simpa [w,r] using sub_nonneg.mp finish

theorem InwardGraphOn.translate {q y : ℝ → ℝ} {ε : ℝ} {I : Set ℝ}
    (Y : InwardGraphOn q ε I y) (δ : ℝ) :
    InwardGraphOn (fun x => q x+δ) ε I (fun x => y x+δ) where
  continuous := Y.continuous.add continuousOn_const
  below x hx := add_lt_add_left (Y.below x hx) _
  equation x hx := by simpa only [add_sub_add_right_eq_sub] using (Y.equation x hx).add_const δ

/-- A profile error and a terminal ordinate error bounded by the same
number produce at most that error anywhere inward of the terminal cut. -/
theorem InwardGraphOn.profile_error {q p y z : ℝ → ℝ} {ε R δ : ℝ}
    (Y : InwardGraphOn q ε (Icc 0 R) y) (Z : InwardGraphOn p ε (Icc 0 R) z)
    (he : 0≤ε) (profiles : ∀ x ∈ Icc 0 R, |q x-p x|≤δ) (last : |y R-z R|≤δ) :
    ∀ x ∈ Icc 0 R, |y x-z x|≤δ := by
  have u := Y.compare_profiles (Z.translate δ) he
    (fun x hx => by linarith [(abs_le.mp (profiles x hx)).2]) (by linarith [(abs_le.mp last).2])
  have l := Z.compare_profiles (Y.translate δ) he
    (fun x hx => by linarith [(abs_le.mp (profiles x hx)).1]) (by linarith [(abs_le.mp last).1])
  intro x hx
  exact abs_le.mpr ⟨by linarith [l x hx],by linarith [u x hx]⟩

/-- Uniform convergence of incoming intercepts on any bounded-above
height set. For the profiles only uniform convergence on each compact
radial cut and a common global lower tail are required. -/
theorem incoming_intercepts_tendstoUniformlyOn {ι : Type*} {l : Filter ι} {p : ι → ℝ → ℝ}
    {q : ℝ → ℝ} {ε c d K H : ℝ} (F : IncomingFamily q ε) (Fn : ∀ i, IncomingFamily (p i) ε)
    (he : 0≤ε) (hc : 0<c) (hd : 2<d)
    (tail : ∀ x≥K, c*x^d ≤ q x) (tails : ∀ᶠ i in l, ∀ x≥K, c*x^d ≤ p i x)
    (conv : ∀ R≥(0:ℝ), TendstoUniformlyOn p q l (Icc 0 R)) :
    TendstoUniformlyOn (fun i => (Fn i).intercept) F.intercept l (Iic H) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η ep
  obtain ⟨R,small,pos,kr,dom⟩ := (((inwardTailBound_tendsto hd ε c).eventually_lt_const (half_pos ep)).and
    ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop K).and
      (eventually_tail_dominates_height hc (by linarith : 0<d) H)))).exists
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (conv R pos.le) (η/2) (half_pos ep),tails] with i near grow
  intro h hh
  have Y := F.solves h
  have Z := (Fn i).solves h
  have ly := Y.tail_height he hc hd pos hh dom (fun x hx => tail x (kr.trans hx))
  have lz := Z.tail_height he hc hd pos hh dom (fun x hx => grow x (kr.trans hx))
  have cmp := (Y.graph.mono Icc_subset_Ici_self).profile_error (Z.graph.mono Icc_subset_Ici_self) he
    (fun x hx => by simpa only [Real.dist_eq] using (near x hx).le)
    (abs_le.mpr ⟨by linarith [ly.1,ly.2,lz.1,lz.2],by linarith [ly.1,ly.2,lz.1,lz.2]⟩)
    0 (left_mem_Icc.mpr pos.le)
  exact (Real.dist_eq _ _ ▸ cmp).trans_lt (half_lt_self ep)

end SparseLienard
