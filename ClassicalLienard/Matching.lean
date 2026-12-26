module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.Returns

@[expose] public section

/-! The inversion of the fine log-gap estimate in Proposition 3.3.
The estimates at the two calibration ordinates refer to the same field.
Both exterior controls have already been chosen when these maps are given. -/
noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

/-- Positive and negative side backward upper-axis heights. Their
common reference and the calibrated pair are distinct matching conditions. -/
structure MatchedGaps (Δ κ : ℝ) where
  plus : ℝ → ℝ → ℝ
  minus : ℝ → ℝ → ℝ
  refHeight : ℝ → ℝ
  weight : ℝ → ℝ
  weight_pos : ∀ᶠ R in atTop, 0 < weight R
  slope_pos : 0 < κ
  calibrated : ∀ᶠ R in atTop, plus R Δ = minus R 0
  plus_below : ∀ y, ∀ᶠ R in atTop, plus R y < refHeight R
  minus_below : ∀ y, ∀ᶠ R in atTop, minus R y < refHeight R
  regular : ∀ l r, ∀ᶠ R in atTop,
    ContinuousOn (minus R) (Icc l r) ∧ StrictAntiOn (minus R) (Icc l r)
  plus_order : ∀ l r, ∀ᶠ R in atTop, StrictAntiOn (plus R) (Icc l r)
  plus_rate : ∀ y, Tendsto (fun R => weight R * Real.log
    ((refHeight R - plus R y)/(refHeight R - plus R Δ))) atTop (𝓝 (κ*(y-Δ)))
  minus_rate : ∀ y, Tendsto (fun R => weight R * Real.log
    ((refHeight R - minus R y)/(refHeight R - minus R 0))) atTop (𝓝 (κ*y))

private theorem order_of_log_gap {H a b anchor w : ℝ} (ap : a < H) (bq : b < H)
    (base : anchor < H) (wp : 0 < w)
    (order : w * Real.log ((H-a)/(H-anchor)) < w * Real.log ((H-b)/(H-anchor))) : b < a := by
  have ratios := (Real.log_lt_log_iff (div_pos (sub_pos.mpr ap) (sub_pos.mpr base))
    (div_pos (sub_pos.mpr bq) (sub_pos.mpr base))).mp ((mul_lt_mul_iff_right₀ wp).mp order)
  have := (div_lt_div_iff_of_pos_right (sub_pos.mpr base)).mp ratios
  linarith

theorem MatchedGaps.pair_in_interval {Δ κ : ℝ} (G : MatchedGaps Δ κ) (y : ℝ)
    {d : ℝ} (dp : 0 < d) :
    ∀ᶠ R in atTop, ∃ v ∈ Ioo (y-Δ-d) (y-Δ+d), G.minus R v = G.plus R y := by
  let l := y-Δ-d
  let r := y-Δ+d
  have llt : κ*l < κ*(y-Δ) := mul_lt_mul_of_pos_left (by dsimp [l]; linarith) G.slope_pos
  have rgt : κ*(y-Δ) < κ*r := mul_lt_mul_of_pos_left (by dsimp [r]; linarith) G.slope_pos
  have wide : l ≤ r := by dsimp [l,r]; linarith
  filter_upwards [(G.minus_rate l).eventually_lt (G.plus_rate y) llt,
    (G.plus_rate y).eventually_lt (G.minus_rate r) rgt, G.calibrated, G.plus_below y,
    G.minus_below l, G.minus_below r, G.minus_below 0, G.weight_pos, G.regular l r]
    with R ltL ltR eq yp lp rp base wp reg
  simp only [eq] at ltL ltR
  have high := order_of_log_gap lp yp base wp ltL
  have low := order_of_log_gap yp rp base wp ltR
  obtain ⟨v, hv, hit⟩ := intermediate_value_Icc' wide reg.1 ⟨low.le,high.le⟩
  have neL : l ≠ v := fun e => high.ne (e ▸ hit.symm)
  have neR : v ≠ r := fun e => low.ne (e ▸ hit)
  exact ⟨v, ⟨lt_of_le_of_ne hv.1 neL,lt_of_le_of_ne hv.2 neR⟩, hit⟩

/-- Exact equality at each sufficiently large scale together with the
paper's o(1) adjustment of the opposite *physical* ordinate. -/
theorem MatchedGaps.partner {Δ κ : ℝ} (G : MatchedGaps Δ κ) (y : ℝ) :
    ∃ v : ℝ → ℝ, Tendsto v atTop (𝓝 (y-Δ)) ∧ ∀ᶠ R in atTop, G.minus R (v R) = G.plus R y := by
  classical
  let a := y-Δ
  let good := fun R => ∃ v ∈ Ioo (a-1) (a+1), G.minus R v = G.plus R y
  let v := fun R => if h : good R then h.choose else a
  have selected : ∀ᶠ R in atTop, v R ∈ Ioo (a-1) (a+1) ∧ G.minus R (v R) = G.plus R y := by
    filter_upwards [G.pair_in_interval y zero_lt_one] with R hr
    change good R at hr
    simpa only [v, dite_eq_left hr] using hr.choose_spec
  refine ⟨v, Metric.tendsto_nhds.mpr (fun ε ep => ?_), selected.mono (fun _ h => h.2)⟩
  let d := min ε 1
  have dp : 0 < d := lt_min ep zero_lt_one
  have d1 : d ≤ 1 := min_le_right .. 
  have de : d ≤ ε := min_le_left ..
  filter_upwards [selected, G.pair_in_interval y dp, G.regular (a-1) (a+1)] with R chosen small reg
  obtain ⟨z, hz, eq⟩ := small
  change a-d < z ∧ z < a+d at hz
  have loc : z ∈ Icc (a-1) (a+1) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have same : v R = z := reg.2.injOn (Ioo_subset_Icc_self chosen.1) loc (chosen.2.trans eq.symm)
  rw [same, Real.dist_eq, abs_lt]
  change -ε < z-a ∧ z-a < ε
  constructor <;> linarith [hz.1,hz.2]

/-- One exterior scale works for all physical comparisons on a finite list.
The input limits concern independent launches on each side. The conclusion
compares both lower hits at exactly the same upper-axis height. -/
theorem MatchedGaps.transfer_finite {Δ κ : ℝ} (G : MatchedGaps Δ κ) {k : ℕ}
    (P : ℝ → ℝ[X]) (y right left : Fin k → ℝ) (order : StrictAnti y)
    (strict : ∀ i, right i ≠ left i)
    (right_limit : ∀ i, Tendsto (fun R => -lowerHit (field (P R) 1) 1 (G.plus R (y i)))
      atTop (𝓝 (right i)))
    (left_limit : ∀ i, Tendsto (fun p : ℝ × ℝ => -lowerHit (field (P p.1) 1) (-1) (G.minus p.1 p.2))
      (atTop ×ˢ 𝓝 (y i-Δ)) (𝓝 (left i))) :
    ∀ᶠ R in atTop, StrictMono (fun i => G.plus R (y i)) ∧
      ∀ i, 0 < (right i - left i) * displacement (P R) (G.plus R (y i)) := by
  have pairs (i j : Fin k) : ∀ᶠ R in atTop, i < j → G.plus R (y i) < G.plus R (y j) := by
    filter_upwards [G.plus_order (y j) (y i)] with R anti ij
    have lt := order ij
    exact anti (left_mem_Icc.mpr lt.le) (right_mem_Icc.mpr lt.le) lt
  have signs (i : Fin k) : ∀ᶠ R in atTop, 0 < (right i - left i) * displacement (P R) (G.plus R (y i)) := by
    obtain ⟨v, limit, hit⟩ := G.partner (y i)
    have param : Tendsto (fun R => (R,v R)) atTop (atTop ×ˢ 𝓝 (y i-Δ)) :=
      tendsto_id.prodMk limit
    have atPartner := (left_limit i).comp param
    have same : Tendsto (fun R => -lowerHit (field (P R) 1) (-1) (G.plus R (y i))) atTop (𝓝 (left i)) := by
      apply atPartner.congr'
      filter_upwards [hit] with R eq
      simp only [Function.comp_apply, eq]
    have diff : Tendsto (fun R => displacement (P R) (G.plus R (y i))) atTop (𝓝 (right i-left i)) := by
      simpa only [displacement, neg_sub_neg] using (right_limit i).sub same
    exact tendsto_const_nhds.eventually_lt (diff.const_mul (right i-left i)) (mul_self_pos.mpr (sub_ne_zero.mpr (strict i)))
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (pairs i)), eventually_all.mpr signs]
    with R orders tests
  exact ⟨fun i j ij => orders i j ij, tests⟩

end ClassicalLienard
