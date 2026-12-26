module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.InductionSeed

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

/-- Common physical realization only needs a focused polynomial,
its mirror and the three marked lists. The counts need not come
from the same choice of outer degree. -/
structure MarkedProfile (nu ni nd : ℕ) where
  P : ℝ[X]
  M : ℝ[X]
  η : ℝ
  parameter : 0<η
  germ : CoreGerm P η
  reflect : ∀ x, M.eval x=P.eval (-x)
  axis : P.eval 0=0
  slope : P.derivative.eval 0=0
  degree : 2<P.natDegree
  leftDegree : 2<M.natDegree
  even : Even P.natDegree
  leading : 0<P.leadingCoeff
  positive : ∀ x : ℝ, x≠0 → 0<P.eval x
  upper : Fin nu → ℝ
  incoming : Fin ni → ℝ
  depth : Fin nd → ℝ
  upperMarks : PositiveMarks P M false upper
  incomingMarks : PositiveMarks P M true incoming
  depthMarks : NegativeMarks P M depth

def CoreStage.profile {t : ℕ} (S : CoreStage t) : MarkedProfile (9+3*t) (5+3*t) (1+t) where
  P := S.P
  M := S.M
  η := S.η
  parameter := S.parameter
  germ := S.germ
  reflect := S.reflect
  axis := S.axis
  slope := S.slope
  degree := by have := S.degree; omega
  leftDegree := by have := S.leftDegree; omega
  even := S.degree ▸ even_two_mul _
  leading := S.leading
  positive := S.positive
  upper := S.upper
  incoming := S.incoming
  depth := S.depth
  upperMarks := S.upperMarks
  incomingMarks := S.incomingMarks
  depthMarks := S.depthMarks

/-- All positive and negative physical tests for every number of well
insertions. There is one core scale and one matched linear parameter
for all launches on both sides. -/
theorem MarkedProfile.physical_tests {nu ni nd : ℕ} (S : MarkedProfile nu ni nd) :
    ∀ᶠ T : ℝ in atTop, (∀ i, S.upper i<T) ∧ (∀ i, S.incoming i<T) ∧
      ∀ᶠ L : ℝ in atTop, ∃ a∈Ioo (-1:ℝ) 0,
        let F := quadraticCore S.P S.η L a
        let Z := verticalScale S.η L
        let Δ := fun y => coreIncoming S.P S.η L a 1 y-coreIncoming S.P S.η L a (-1) y
        displacement F (Z*T)=0 ∧ (∀ i, 0<(-1:ℝ)^i.val*displacement F (Z*S.upper i)) ∧
        (∀ i, 0< -((-1:ℝ)^i.val)*Δ (S.incoming i)) ∧ ∀ i, 0< -((-1:ℝ)^i.val)*Δ (-S.depth i) := by
  have deg := S.degree
  have md := S.leftDegree
  have even := S.even
  have lprof (x : ℝ) : S.M.eval x=S.P.eval (-1*x) := by simpa only [neg_one_mul] using S.reflect x
  have rprof (x : ℝ) : S.P.eval x=S.P.eval (1*x) := by simp
  have above (n : ℕ) (h : Fin n → ℝ) : ∀ᶠ T : ℝ in atTop, ∀ i, h i<T := eventually_all.mpr (fun i => eventually_gt_atTop (h i))
  filter_upwards [above _ S.upper,above _ S.incoming,eventually_above_critical (Q:=S.P) (by omega),
    eventually_above_critical (Q:=S.M) (by omega),eventually_gt_atTop (0:ℝ)] with T ut it rc lc tp
  refine ⟨ut,it,?_⟩
  let g := fun (inc : Bool) (s Y : ℝ) => if inc then physicalIncomingGap S.P S.η s T Y else physicalUpperGap S.P S.η s T Y
  have sc : Tendsto (fun p : CoreParameter => p.1) coreFilter atTop := tendsto_comap
  have compare {n : ℕ} (inc : Bool) (Y : Fin n → ℝ) (marks : PositiveMarks S.P S.M inc Y) (yt : ∀ i, Y i<T) (i : Fin n) :
      ∀ᶠ p in coreFilter, 0<(-1:ℝ)^i.val*(g inc (-1) (Y i) p-g inc 1 (Y i) p) := by
    have R := core_intrinsic_rates S.axis S.slope deg even S.leading S.parameter (.inl rfl) (marks.positive i)
      (yt i) rprof (marks.right i) rc
    have M := core_intrinsic_rates S.axis S.slope deg even S.leading S.parameter (.inr rfl) (marks.positive i)
      (yt i) lprof (marks.left i) lc
    have pos : ∀ᶠ p : CoreParameter in coreFilter, 0<strength S.η p.1 ∧ 0<g inc (-1) (Y i) p ∧ 0<g inc 1 (Y i) p := by
      filter_upwards [sc.eventually (eventually_gt_atTop (0:ℝ))] with p lp
      have actual {s : ℝ} (side : s=1 ∨ s= -1) := core_positive_gaps S.axis S.slope deg even S.leading S.parameter
        lp p.2.2 side (marks.positive i) (yt i) (Y i)
      refine ⟨sq_pos_of_pos (div_pos S.parameter lp),?_⟩
      cases inc
      · exact ⟨(actual (.inr rfl)).1,(actual (.inl rfl)).1⟩
      · exact ⟨(actual (.inr rfl)).2,(actual (.inl rfl)).2⟩
    cases inc
    · exact compare_gap_rates pos M.1 R.1 (marks.signs i)
    · exact compare_gap_rates pos M.2 R.2 (marks.signs i)
  have floor (x : ℝ) : 0≤S.P.eval x := (eq_or_ne x 0).elim (fun e => e ▸ S.axis.ge) (fun ne => (S.positive x ne).le)
  let Δ := fun (p : CoreParameter) y => coreIncoming S.P S.η p.1 p.2 1 y-coreIncoming S.P S.η p.1 p.2 (-1) y
  have neg (i : Fin nd) : ∀ᶠ p in coreFilter, 0< -((-1:ℝ)^i.val)*Δ p (-S.depth i) := by
    have rate := core_negative_comparison S.axis S.slope deg even S.leading S.parameter (S.depthMarks.positive i) floor
    rw [← funext rprof,← funext lprof] at rate
    have limit := (rate.const_mul (-((-1:ℝ)^i.val))).eventually_const_lt (S.depthMarks.signs i)
    filter_upwards [limit,sc.eventually (eventually_gt_atTop (0:ℝ))] with p yes lp
    change 0< -((-1:ℝ)^i.val)*(Δ p (-S.depth i)/(verticalScale S.η p.1*strength S.η p.1)) at yes
    rw [mul_div_assoc'] at yes
    exact (div_pos_iff_of_pos_right (mul_pos (div_pos (sq_pos_of_pos lp) S.parameter) (sq_pos_of_pos (div_pos S.parameter lp)))).mp yes
  have rows := (eventually_all.mpr (compare false S.upper S.upperMarks ut)).and
    ((eventually_all.mpr (compare true S.incoming S.incomingMarks it)).and (eventually_all.mpr neg))
  rw [coreFilter,eventually_comap] at rows
  filter_upwards [rows,core_matched_reference S.germ S.parameter tp S.axis S.slope deg even S.leading S.positive] with L data existsA
  obtain ⟨a,⟨ar,closed⟩,_⟩ := existsA
  let p : CoreParameter := (L,⟨a,Ioo_subset_Icc_self ar⟩)
  obtain ⟨upper,inc,depth⟩ := data p rfl
  have eq := sub_eq_zero.mp closed
  change lowerHit _ (-1) _=lowerHit _ 1 _ at eq
  refine ⟨a,ar,closed,?_,?_,depth⟩
  · intro i
    have yes := upper i
    change 0<(-1:ℝ)^i.val*(physicalUpperGap S.P S.η (-1) T (S.upper i) p-physicalUpperGap S.P S.η 1 T (S.upper i) p) at yes
    dsimp only [physicalUpperGap,p] at yes
    rw [eq] at yes
    dsimp only [displacement]
    linarith only [yes]
  · intro i
    have yes := inc i
    change 0<(-1:ℝ)^i.val*(physicalIncomingGap S.P S.η (-1) T (S.incoming i) p-physicalIncomingGap S.P S.η 1 T (S.incoming i) p) at yes
    dsimp only [physicalIncomingGap,p] at yes
    rw [eq] at yes
    linarith only [yes]

/-- All positive and negative physical tests for every number of well
insertions. There is one core scale and one matched linear parameter
for all launches on both sides. -/
theorem CoreStage.physical_tests {t : ℕ} (S : CoreStage t) :
    ∀ᶠ T : ℝ in atTop, (∀ i, S.upper i<T) ∧ (∀ i, S.incoming i<T) ∧
      ∀ᶠ L : ℝ in atTop, ∃ a∈Ioo (-1:ℝ) 0,
        let F := quadraticCore S.P S.η L a
        let Z := verticalScale S.η L
        let Δ := fun y => coreIncoming S.P S.η L a 1 y-coreIncoming S.P S.η L a (-1) y
        displacement F (Z*T)=0 ∧ (∀ i, 0<(-1:ℝ)^i.val*displacement F (Z*S.upper i)) ∧
        (∀ i, 0< -((-1:ℝ)^i.val)*Δ (S.incoming i)) ∧ ∀ i, 0< -((-1:ℝ)^i.val)*Δ (-S.depth i) := S.profile.physical_tests

end ClassicalLienard

