module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ValleyCappedVariation

@[expose] public section

/-! Stable windows around the first rising crossing of a regular
positive launch. The other positive critical points may move when
the two polynomial coefficients vary. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

private theorem continuous_perturbed_pair (E Q R : ℝ[X]) :
    Continuous (fun z : (ℝ × ℝ) × ℝ => perturbedProfile E Q R z.1 z.2) := by
  unfold perturbedProfile
  fun_prop

/-- Strict inequalities on a fixed compact radial set persist
simultaneously for two small polynomial perturbations. -/
theorem perturbed_compact_comparison {E Q R : ℝ[X]} {K : Set ℝ} (compact : IsCompact K)
    {h : ℝ} :
    ((∀ x∈K, E.eval x<h) → ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ x∈K, perturbedProfile E Q R z x<h) ∧
    ((∀ x∈K, h<E.eval x) → ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ x∈K, h<perturbedProfile E Q R z x) := by
  have cont := continuous_perturbed_pair E Q R
  constructor <;> intro strict <;> apply compact.eventually_forall_of_forall_eventually <;> intro x hx
  · exact cont.continuousAt.eventually_lt continuousAt_const (by simpa [perturbedProfile] using strict x hx)
  · exact continuousAt_const.eventually_lt cont.continuousAt (by simpa [perturbedProfile] using strict x hx)

structure FirstCrossingWindow (E : ℝ[X]) (h : ℝ) where
  left : ℝ
  right : ℝ
  left_nonneg : 0≤left
  lt_right : left<right
  before : ∀ x∈Icc 0 left, E.eval x<h
  above : h<E.eval right
  rise : ∀ x∈Icc left right, 0<E.derivative.eval x

theorem FirstCrossingWindow.stable {E : ℝ[X]} {h : ℝ} (W : FirstCrossingWindow E h) (Q R : ℝ[X]) :
    ∃ δ>0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      (∀ x∈Icc 0 W.left, perturbedProfile E Q R z x≤h-δ) ∧ h<perturbedProfile E Q R z W.right ∧
      MonotoneOn (perturbedProfile E Q R z) (Icc W.left W.right) := by
  obtain ⟨u,hu,maxU⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr W.left_nonneg) E.continuous.continuousOn
  let δ := (h-E.eval u)/2
  have dp : 0<δ := by dsimp [δ]; linarith only [W.before u hu]
  refine ⟨δ,dp,?_⟩
  have early := (perturbed_compact_comparison (E := E) (Q := Q) (R := R) isCompact_Icc (h := h-δ)).1
    (fun x hx => show E.eval x<h-δ by have this : E.eval x≤E.eval u := maxU hx; dsimp [δ]; linarith only [this,W.before u hu])
  have high := (perturbed_compact_comparison (E := E) (Q := Q) (R := R) (isCompact_singleton (x := W.right)) (h := h)).2
    (fun x hx => by simpa only [Set.mem_singleton_iff.mp hx] using W.above)
  have der := (perturbed_compact_comparison (E := E.derivative) (Q := Q.derivative) (R := R.derivative) isCompact_Icc).2 W.rise
  filter_upwards [early,high,der] with z lower upper positive
  refine ⟨fun x hx => (lower x hx).le,upper _ (mem_singleton _),?_⟩
  have eq := funext (perturbedPolynomial_eval E Q R z)
  rw [← eq]
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) (perturbedPolynomial E Q R z).continuous.continuousOn
    (fun x _ => ((perturbedPolynomial E Q R z).hasDerivAt x).hasDerivWithinAt)
    (fun x hx => by simpa only [perturbedPolynomial_derivative,perturbedPolynomial_eval] using (positive x (interior_subset hx)).le)

/-- The right edge lies inside the first rise for a subcrest launch,
and on the final rise above the crest. It can be chosen after the
landing when the launch lies above the floor. -/
theorem OneValley.first_crossing_window {E : ℝ[X]} {p c a h : ℝ} (S : OneValley E.eval p c)
    (aa : a∈Ioo 0 p) (landing : E.eval a=E.eval c) (ez : E.eval 0=0) (hp : 0<h)
    (away : h≠E.eval p) (tail : Tendsto E.eval atTop atTop)
    (crit : ∀ x>0, E.derivative.eval x=0 ↔ x=p ∨ x=c) :
    ∃ W : FirstCrossingWindow E h,
      (h<E.eval p → W.right<p ∧ (E.eval c<h → a<W.right)) ∧
      (E.eval p<h → c<W.left) := by
  have positive {x lo hi : ℝ} (xl : x∈Ioo lo hi) (inc : MonotoneOn E.eval (Icc lo hi))
      (notZero : E.derivative.eval x≠0) : 0<E.derivative.eval x := by
    have nn : 0≤deriv E.eval x := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds xl.1 xl.2)]
      exact inc.derivWithin_nonneg
    exact lt_of_le_of_ne ((E.hasDerivAt x).deriv ▸ nn) notZero.symm
  have fall := S.descent (left_mem_Icc.mpr S.crest_lt_floor.le) (right_mem_Icc.mpr S.crest_lt_floor.le) S.crest_lt_floor
  rcases lt_or_gt_of_ne away with below|above
  · obtain ⟨v,hv,vh⟩ := intermediate_value_Ioo S.crest_pos.le E.continuous.continuousOn
      (show h∈Ioo (E.eval 0) (E.eval p) from ⟨by rwa [ez],below⟩)
    obtain ⟨u,up,uv⟩ := exists_between hv.1
    obtain ⟨d,vd,dp⟩ := exists_between hv.2
    have vv : v∈Icc 0 p := ⟨hv.1.le,hv.2.le⟩
    have dd : d∈Icc 0 p := ⟨(hv.1.trans vd).le,dp.le⟩
    refine ⟨⟨u,d,up.le,uv.trans vd,fun x hx => (S.firstRise ⟨hx.1,hx.2.trans (uv.trans hv.2).le⟩ vv (hx.2.trans_lt uv)).trans_eq vh,
      vh.symm.trans_lt (S.firstRise vv dd vd),?_⟩,fun _ => ⟨dp,?_⟩,fun no => (below.not_gt no).elim⟩
    · intro x hx
      have xp := up.trans_le hx.1
      have px := hx.2.trans_lt dp
      exact positive ⟨xp,px⟩ S.firstRise.monotoneOn (fun bad => ((crit x xp).mp bad).elim px.ne (px.trans S.crest_lt_floor).ne)
    · intro floor
      by_contra! le
      have q := S.firstRise.monotoneOn dd ⟨aa.1.le,aa.2.le⟩ le
      linarith only [q,vh.symm.trans_lt (S.firstRise vv dd vd),landing,floor]
  · obtain ⟨T,cT,high⟩ := ((eventually_gt_atTop c).and (tail.eventually (eventually_gt_atTop h))).exists
    obtain ⟨v,hv,vh⟩ := intermediate_value_Ioo cT.le E.continuous.continuousOn
      (show h∈Ioo (E.eval c) (E.eval T) from ⟨fall.trans above,high⟩)
    obtain ⟨u,cu,uv⟩ := exists_between hv.1
    let d := v+1
    have vd : v<d := lt_add_one _
    have cp := S.crest_pos.trans S.crest_lt_floor
    have before (x : ℝ) (hx : x∈Icc 0 u) : E.eval x<h := by
      rcases le_total x p with xp|px
      · exact (S.firstRise.monotoneOn ⟨hx.1,xp⟩ (right_mem_Icc.mpr S.crest_pos.le) xp).trans_lt above
      rcases le_total x c with xc|cx
      · exact (S.descent.antitoneOn (left_mem_Icc.mpr S.crest_lt_floor.le) ⟨px,xc⟩ px).trans_lt above
      · exact (S.lastRise cx hv.1.le (hx.2.trans_lt uv)).trans_eq vh
    refine ⟨⟨u,d,(cp.trans cu).le,uv.trans vd,before,vh.symm.trans_lt (S.lastRise hv.1.le (hv.1.trans vd).le vd),?_⟩,
      fun no => (above.not_gt no).elim,fun _ => cu⟩
    intro x hx
    have cx := cu.trans_le hx.1
    have inc : MonotoneOn E.eval (Icc c (d+1)) := S.lastRise.monotoneOn.mono Icc_subset_Ici_self
    exact positive ⟨cx,hx.2.trans_lt (lt_add_one _)⟩ inc (fun bad =>
      ((crit x (cp.trans cx)).mp bad).elim (S.crest_lt_floor.trans cx).ne' cx.ne')

end SparseLienard
