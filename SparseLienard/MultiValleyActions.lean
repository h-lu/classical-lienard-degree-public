module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.LastValleyGeometry
public import SparseLienard.ValleyTerminalVariation
public import SparseLienard.LastValleyValues

@[expose] public section

/-! Simultaneous differentiation of the action cut off after the first
rising crossing and of the entire capped incoming action. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

/-- A single ordinary window works for every cut past that window.
The incoming derivative holds at every cut above the tested height. -/
structure PositiveActionTest (E Q g : ℝ[X]) (h vo vi : ℝ) where
  window : FirstCrossingWindow E h
  ordinary : ∀ (R k w : ℝ[X]) (A : ℝ), AboveHeightCut E Q R h A → window.right≤A →
    (∀ x, Q.derivative.eval x=x*k.eval x) → ∀ s : ℝ → ℝ, HasDerivAt s 0 0 → s 0=0 →
    HasDerivAt (fun t => inwardWeightedAction (profileCap E Q R (t,s t) h A)
      (perturbedPolynomial g k w (t,s t)) window.right) vo 0
  incoming : ∀ (R k w : ℝ[X]) (A : ℝ), AboveHeightCut E Q R h A →
    (∀ x, Q.derivative.eval x=x*k.eval x) → ∀ s : ℝ → ℝ, HasDerivAt s 0 0 → s 0=0 →
    HasDerivAt (fun t => cappedInwardAction (perturbedProfile E Q R (t,s t))
      (perturbedPolynomial g k w (t,s t)) h A) vi 0

/-- The rise after the tested floor need only reach a finite cut.
All later valleys may have arbitrary shape above the cap and the floor. -/
theorem ValleyBend.action_test_before {E Q g : ℝ[X]} {u a p c v h b : ℝ} (S : ValleyBend E u p c)
    (cb : c<b) (vb : v<b) (tail : StrictMonoOn E.eval (Icc c b))
    (regular : ∀ x∈Ioo c b, E.derivative.eval x≠0)
    (beyond : ∀ y>b, max h (E.eval c)<E.eval y)
    (H : ValleyHistory E u) (ap : a∈Ioo u p) (level : E.eval a=E.eval c) (hit : E.eval v=h)
    (early : ∀ x∈Icc 0 u, E.eval x<h) (hc : h≠E.eval c) (hp : h≠E.eval p)
    (lowSide : h<E.eval c → v∈Ioo u p) (highSide : ¬h<E.eval c → c<v)
    (qz : Q.eval 0=0) (gd : ∀ x, E.derivative.eval x=x*g.eval x) :
    let U := radialVariation g Q
    let V := lastValleyValues h (E.eval c) (E.eval p) (H.offset g Q) (U v) (U a+g.eval a*Q.eval c) (U c)
    Nonempty (PositiveActionTest E Q g h V.1 V.2) := by
  dsimp only
  have floor_min (y : ℝ) (cy : c<y) : E.eval c<E.eval y := by
    rcases le_or_gt y b with le|lt
    · exact tail (left_mem_Icc.mpr cb.le) ⟨cy.le,le⟩ cy
    · exact (le_max_right ..).trans_lt (beyond y lt)
  by_cases low : h<E.eval c
  · simp only [lastValleyValues,low,ite_true]
    have loc := lowSide low
    obtain ⟨W,vd,_⟩ := window_on_regular_rise H.nonneg loc.1 loc.2 hit early S.rise S.first_regular
    have piece := S.rise.mono (Icc_subset_Icc_right loc.2.le)
    have after := S.past_low_inverse loc hit low floor_min
    refine ⟨⟨W,fun R k w A cut dA kd s sd sz => ?_,fun R k w A cut kd s sd sz => ?_⟩⟩
    · exact H.rising_variation loc.1 vd dA piece hit after qz gd kd sd sz
    · exact H.rising_variation loc.1 (cut.right_of_le hit.le) le_rfl piece hit after qz gd kd sd sz
  have above := lt_of_le_of_ne (le_of_not_gt low) hc.symm
  have cv := highSide low
  let full := S.complete H ap level
  have Uv := tail.mono (Icc_subset_Icc_right vb.le)
  have after (y : ℝ) (vy : v<y) : h<E.eval y := by
    rcases le_or_gt y b with le|lt
    · exact hit.symm.trans_lt (tail ⟨cv.le,vb.le⟩ ⟨(cv.trans vy).le,le⟩ vy)
    · exact (le_max_left ..).trans_lt (beyond y lt)
  have K : full.offset g Q=H.offset g Q+(radialVariation g Q a-radialVariation g Q c+g.eval a*Q.eval c) := rfl
  by_cases mid : h<E.eval p
  · simp only [lastValleyValues,low,mid,ite_false,ite_true]
    obtain ⟨z,hz,zh⟩ := intermediate_value_Ioo ap.2.le E.continuous.continuousOn
      (show h∈Ioo (E.eval a) (E.eval p) from ⟨level.trans_lt above,mid⟩)
    obtain ⟨W,zd,dp⟩ := window_on_regular_rise H.nonneg (ap.1.trans hz.1) hz.2 zh early S.rise S.first_regular
    refine ⟨⟨W,fun R k w A cut _ kd s sd sz => ?_,fun R k w A cut kd s sd sz => ?_⟩⟩
    · exact H.skipped_variation ap.1 (hz.1.trans zd) (dp.trans S.peak_lt).le (cut.right_of_le above.le).le
        (S.rise.mono (Icc_subset_Icc_right ap.2.le)) level (S.above_skip ap level)
        floor_min above qz gd kd sd sz
    · apply (full.rising_variation (w := w) cv (cut.right_of_le hit.le) le_rfl Uv hit after qz gd kd sd sz).congr_deriv
      rw [K]; ring
  · simp only [lastValleyValues,low,mid,ite_false]
    have high := lt_of_le_of_ne (le_of_not_gt mid) hp.symm
    obtain ⟨W,vd,_⟩ := window_on_regular_rise full.nonneg cv vb hit (S.before_high_inverse early high)
      tail regular
    have eq : full.offset g Q+radialVariation g Q v=
        H.offset g Q+(radialVariation g Q a+g.eval a*Q.eval c)-radialVariation g Q c+radialVariation g Q v := by rw [K]; ring
    refine ⟨⟨W,fun R k w A cut dA kd s sd sz => ?_,fun R k w A cut kd s sd sz => ?_⟩⟩
    · exact (full.rising_variation cv vd dA Uv hit after qz gd kd sd sz).congr_deriv eq
    · exact (full.rising_variation cv (cut.right_of_le hit.le) le_rfl Uv hit after qz gd kd sd sz).congr_deriv eq

/-- All three open chambers of the final valley, with all completed
earlier arcs retained. The hypotheses describe radii and the even
profile only; both derivatives of the perturbed actions are computed. -/
theorem LastValley.action_test {E Q g : ℝ[X]} {u a p c v h : ℝ} (S : LastValley E u p c)
    (H : ValleyHistory E u) (ap : a∈Ioo u p) (level : E.eval a=E.eval c) (hit : E.eval v=h)
    (early : ∀ x∈Icc 0 u, E.eval x<h) (hc : h≠E.eval c) (hp : h≠E.eval p)
    (lowSide : h<E.eval c → v∈Ioo u p) (highSide : ¬h<E.eval c → c<v)
    (qz : Q.eval 0=0) (gd : ∀ x, E.derivative.eval x=x*g.eval x) :
    let U := radialVariation g Q
    let V := lastValleyValues h (E.eval c) (E.eval p) (H.offset g Q) (U v) (U a+g.eval a*Q.eval c) (U c)
    Nonempty (PositiveActionTest E Q g h V.1 V.2) := by
  let b := max c v+1
  have cb : c<b := (le_max_left ..).trans_lt (lt_add_one _)
  have vb : v<b := (le_max_right ..).trans_lt (lt_add_one _)
  apply S.bend.action_test_before cb vb (S.tail.mono Icc_subset_Ici_self) (fun x hx => S.last_regular x hx.1)
    _ H ap level hit early hc hp lowSide highSide qz gd
  intro y by'
  have cy := cb.trans by'
  have floor := S.tail (Set.mem_Ici.mpr (le_refl c)) cy.le cy
  apply max_lt _ floor
  by_cases lo : h<E.eval c
  · exact lo.trans floor
  · exact hit.symm.trans_lt (S.tail (highSide lo).le cy.le (vb.trans by'))

end SparseLienard
