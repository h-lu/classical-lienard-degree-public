module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SymmetricVariation
public import SparseLienard.PreparedIncomingRate

public section

/-! Comparing exponentially small physical gaps by their two action
costs when a first variation dominates the uniform logarithmic error. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

private theorem margin_from_variation {F : ℝ × ℝ → ℝ} {a v B : ℝ} (pos : 0<a*v) (bn : 0≤B)
    (jet : ∀ s : ℝ → ℝ, HasDerivAt s 0 0 → s 0=0 → HasDerivAt (fun t => F (t,s t)) v 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u : ℝ, |u|≤B*t^2 → (a*v)*t<a*(F (t,u)-F (-t,-u)) := by
  let G := fun z : ℝ × ℝ => F z-(v/2)*z.1
  have alt (s : ℝ → ℝ) (sd : HasDerivAt s 0 0) (sz : s 0=0) : HasDerivAt (fun t => G (t,s t)) (v-v/2) 0 := by
    simpa [G,Pi.sub_def] using (jet s sd sz).sub ((hasDerivAt_id (0:ℝ)).const_mul (v/2))
  have signed := uniform_flat_central_sign (show 0<a*(v-v/2) by linarith only [pos]) alt bn
  filter_upwards [signed] with t atT u hu
  have h := atT u hu; dsimp only [G] at h; linarith only [h]

theorem gap_order_of_action_margin {x y ip im ε a err : ℝ} (xp : 0<x) (yp : 0<y) (ep : 0<ε)
    (p : |-ε*Real.log x-ip|≤err) (m : |-ε*Real.log y-im|≤err)
    (margin : 2*|a| *err<a*(ip-im)) : 0<a*(y-x) := by
  have mulErr {v : ℝ} (b : |v|≤err) : |a*v|≤|a| *err := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left b (abs_nonneg _)
  have dp := (abs_le.mp (mulErr p)).1
  have dm := (abs_le.mp (mulErr m)).2
  have lg : 0<a*(Real.log y-Real.log x) := pos_of_mul_pos_right (a := ε) (by linarith only [margin,dp,dm]) ep.le
  rcases mul_pos_iff.mp lg with ⟨ap,l⟩|⟨an,l⟩
  · exact mul_pos ap (sub_pos.mpr ((Real.log_lt_log_iff xp yp).mp (sub_pos.mp l)))
  · exact mul_pos_of_neg_of_neg an (sub_neg.mpr ((Real.log_lt_log_iff yp xp).mp (sub_neg.mp l)))

/-- A nonzero first derivative gives a signed action margin exceeding
both logarithmic errors uniformly in the prepared seed coefficient. -/
theorem prepared_action_margin {F : ℝ × ℝ → ℝ} {m : ℕ} {sign v b B C : ℝ}
    (hm : 2 ≤ m) (positive : 0<sign*v) (bp : 0<b) (bn : 0≤B)
    (jet : ∀ s : ℝ → ℝ, HasDerivAt s 0 0 → s 0=0 → HasDerivAt (fun t => F (t,s t)) v 0) :
    ∀ᶠ T : ℝ in atTop, ∀ lam : ℝ, |lam|≤B →
      2*|sign| *(C/T^2)<sign*(F (b/T,lam/T^m)-F (-(b/T),-(lam/T^m))) := by
  have margin := margin_from_variation positive (div_nonneg bn (sq_nonneg b)) jet
  have tl : Tendsto (fun T : ℝ => b/T) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul b,
     (eventually_gt_atTop (0:ℝ)).mono fun t ht => div_pos bp ht⟩
  filter_upwards [tl.eventually margin,eventually_ge_atTop (1:ℝ),eventually_gt_atTop (2*|sign| *C/(sign*v*b))]
    with T gap one large
  have tp := zero_lt_one.trans_le one
  have sm : 0<T^m := pow_pos tp _
  have cost : 2*|sign| *(C/T^2)<(sign*v)*(b/T) := by
    have cmp := (div_lt_iff₀ (mul_pos positive bp)).mp large
    field_simp; linarith only [cmp]
  intro lam l
  let t := b/T
  let u := lam/T^m
  have band : |u|≤(B/b^2)*t^2 := by
    have powers := pow_le_pow_right₀ one hm
    dsimp only [u,t]; rw [abs_div,abs_of_pos sm,div_pow]
    calc
      _ ≤ B/T^2 := div_le_div₀ bn l (sq_pos_of_pos tp) powers
      _ = _ := by field_simp
  exact cost.trans (gap u band)

end SparseLienard
