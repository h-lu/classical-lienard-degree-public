module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ProfileComparison
public import SparseLienard.IncomingIntercept

public section

/-! Strict physical ordering of ordinary limits. On a fixed radial cut the
forcing due to profile separation has a positive integral, uniformly over
all large prescribed heights. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

/-- Backward order at infinity, also for coincident terminal heights. -/
theorem IncomingGraph.compare_profiles {q p y z : ℝ → ℝ} {ε h k a : ℝ}
    (Y : IncomingGraph q ε h y) (Z : IncomingGraph p ε k z) (he : 0≤ε)
    (profiles : ∀ x≥(0:ℝ), q x≤p x) (hk : h≤k) (ha : 0≤a) : y a≤z a := by
  by_contra! wrong
  let η := (y a-z a)/2
  have ep : 0<η := half_pos (sub_pos.mpr wrong)
  obtain ⟨R,ar,near⟩ := ((eventually_ge_atTop a).and ((Y.atInfinity.sub Z.atInfinity).eventually
    (Iio_mem_nhds (show h-k<η by linarith)))).exists
  change y R-z R < η at near
  have cmp := (Y.graph.mono (Icc_subset_Ici_self : Icc 0 R ⊆ Ici 0)).compare_profiles
    ((Z.graph.mono Icc_subset_Ici_self).translate η) he
    (fun x hx => by linarith [profiles x hx.1]) (by linarith) a ⟨ha,ar⟩
  change y a≤z a+η at cmp
  dsimp only [η] at cmp; linarith

/-- Ordinary returning legs give a uniform compact upper barrier for every
incoming graph. An incoming reference at height `B` bounds the same graphs
from below for all heights above `B`. -/
theorem IncomingFamily.compact_gap_bounds {P : ℝ[X]} {ε σ c d K R : ℝ}
    (F : IncomingFamily (fun x => P.eval (σ*x)) ε) (divisible : X^2 ∣ P)
    (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2<d)
    (tail : ∀ x≥K, c*x^d ≤ P.eval (σ*x)) (hR : 0≤R) (B : ℝ) :
    ∃ δ>0, ∃ M>0, ∀ h≥B, ∀ x ∈ Icc 0 R,
      δ≤P.eval (σ*x)-F.curve h x ∧ P.eval (σ*x)-F.curve h x≤M := by
  let q := fun x : ℝ => P.eval (σ*x)
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  obtain ⟨m,_,profile⟩ := quadratic_minorant_of_power_tail hc hd.le tail
  obtain ⟨β,⟨g,G,hit,_⟩,pos⟩ := ((ordinary_leg_on_cut divisible he unit hc hd.le tail profile hR).and
    (eventually_gt_atTop (0:ℝ))).exists
  have above := (ordinary_return_limit divisible he unit hc hd.le tail).2.2.2 β pos
  rw [← hit] at above
  have low := (F.solves B).graph.mono (Icc_subset_Ici_self : Icc 0 R ⊆ Ici 0)
  obtain ⟨u,hu,mini⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hR) (qc.continuousOn.sub G.continuous)
  obtain ⟨v,hv,maxi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR) (qc.continuousOn.sub low.continuous)
  refine ⟨q u-g u,sub_pos.mpr (G.below u hu),q v-F.curve B v,sub_pos.mpr (low.below v hv),?_⟩
  intro h bh x hx
  have Y := F.solves h
  have sub : Icc 0 x ⊆ Icc 0 R := Icc_subset_Icc_right hx.2
  have lower := (F.solves B).compare_profiles Y he.le (fun _ _ => le_rfl) bh hx.1
  have upper := ((Y.graph.mono Icc_subset_Ici_self).order_at_cuts hx.1 qc.continuousOn (G.mono sub)).mp
    ((Y.intercept_lt_ordinary divisible he unit hc hd tail).trans above).le
  exact ⟨(mini hx).trans (sub_le_sub_left upper _),(sub_le_sub_left lower _).trans (maxi hx)⟩

/-- A quantitative lower bound on the axis gap of two ordered finite
graphs. Both denominators stay in `[δ,M]` on the whole cut. -/
theorem InwardGraphOn.axis_gap_lower {q p y z : ℝ → ℝ} {ε R δ M : ℝ} (qc : Continuous q) (pc : Continuous p)
    (Y : InwardGraphOn q ε (Icc 0 R) y) (Z : InwardGraphOn p ε (Icc 0 R) z)
    (he : 0≤ε) (r0 : 0≤R) (dp : 0<δ) (mp : 0<M)
    (gaps : ∀ x ∈ Icc 0 R, (δ≤q x-y x ∧ q x-y x≤M) ∧ (δ≤p x-z x ∧ p x-z x≤M))
    (profiles : ∀ x ∈ Icc 0 R, q x≤p x) (order : ∀ x ∈ Icc 0 R, y x≤z x) :
    Real.exp (-(ε*R/δ^2)*R)*(∫ x in (0:ℝ)..R, ε*x/M^2*(p x-q x)) ≤ z 0-y 0 := by
  let K := ε*R/δ^2
  let A := fun x => ε*x/((q x-y x)*(p x-z x))
  let D := fun x => z x-y x
  let f := fun x => p x-q x
  let V := fun x => ε*x/M^2*f x
  have vc : Continuous V := ((continuous_const.mul continuous_id).div_const _).mul (pc.sub qc)
  let e := fun x => Real.exp (-K*x)
  let J := fun x => ∫ t in (0:ℝ)..x, V t
  have dJ (x : ℝ) : HasDerivAt J (V x) x := (vc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have jc : Continuous J := continuous_iff_continuousAt.mpr fun x => (dJ x).continuousAt
  have de (x : ℝ) : HasDerivAt e (e x*(-K)) x := by
    simpa [e] using ((hasDerivAt_id x).const_mul (-K)).exp
  have ec : Continuous e := continuous_iff_continuousAt.mpr fun x => (de x).continuousAt
  have estimate : AntitoneOn (fun x => e x*D x+e R*J x) (Icc 0 R) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      ((ec.continuousOn.mul (Z.continuous.sub Y.continuous)).add (continuousOn_const.mul jc.continuousOn))
      (f' := fun x => e x*((A x-K)*D x-A x*f x)+e R*V x)
    · intro x hx
      have xm := interior_subset hx
      have dd : HasDerivAt D (A x*(D x-f x)) x := by
        convert! (Z.equation x hx).sub (Y.equation x hx) using 1
        dsimp only [A,D,f]
        field_simp [(sub_pos.mpr (Y.below x xm)).ne',(sub_pos.mpr (Z.below x xm)).ne']; ring
      convert! (((de x).mul dd).add ((dJ x).const_mul (e R))).hasDerivWithinAt using 1
      ring
    · intro x hx
      have xm := interior_subset hx
      obtain ⟨⟨d1,m1⟩,⟨d2,m2⟩⟩ := gaps x xm
      have den := mul_pos (dp.trans_le d1) (dp.trans_le d2)
      have Kpos : 0≤K := div_nonneg (mul_nonneg he r0) (sq_nonneg _)
      have amin : ε*x/M^2≤A x := div_le_div_of_nonneg_left (mul_nonneg he xm.1) den
        (by simpa only [pow_two] using mul_le_mul m1 m2 (dp.trans_le d2).le mp.le)
      have amax : A x≤K := div_le_div₀ (mul_nonneg he r0) (mul_le_mul_of_nonneg_left xm.2 he)
        (sq_pos_of_pos dp) (by simpa only [pow_two] using mul_le_mul d1 d2 dp.le (dp.trans_le d1).le)
      have eord : e R≤e x := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left xm.2 (neg_nonpos.mpr Kpos))
      have vf : V x≤A x*f x := mul_le_mul_of_nonneg_right amin (sub_nonneg.mpr (profiles x xm))
      have vp : 0≤V x := mul_nonneg (div_nonneg (mul_nonneg he xm.1) (sq_nonneg _))
        (sub_nonneg.mpr (profiles x xm))
      have loss := mul_le_mul eord vf vp (Real.exp_pos _).le
      have rem := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr amax) (sub_nonneg.mpr (order x xm))
      nlinarith only [loss,mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-K*x)).le rem]
  have cmp := estimate (left_mem_Icc.mpr r0) (right_mem_Icc.mpr r0) r0
  have J0 : J 0=0 := by simp [J]
  have e0 : e 0=1 := by simp [e]
  simp only [J0,e0,mul_zero,add_zero,one_mul] at cmp
  exact (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (order R (right_mem_Icc.mpr r0))))).trans cmp

/-- Strict physical comparison of the infinite-launch lower intercepts.
Both profiles satisfy the common paper hypotheses and are strictly ordered
off the axis. -/
theorem ordinaryLimit_strict_of_profiles {P Q : ℝ[X]} {ε σ c d K : ℝ}
    (divP : X^2 ∣ P) (divQ : X^2 ∣ Q) (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2<d)
    (tailP : ∀ x≥K, c*x^d ≤ P.eval (σ*x)) (tailQ : ∀ x≥K, c*x^d ≤ Q.eval (σ*x))
    (strict : ∀ x>(0:ℝ), P.eval (σ*x)<Q.eval (σ*x)) : ordinaryLimit P ε σ < ordinaryLimit Q ε σ := by
  let F := polynomialIncomingFamily divP he unit hc hd tailP
  let G := polynomialIncomingFamily divQ he unit hc hd tailQ
  let q := fun x : ℝ => P.eval (σ*x)
  let p := fun x : ℝ => Q.eval (σ*x)
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  have pc : Continuous p := Q.continuous.comp (continuous_const.mul continuous_id)
  have ord (x : ℝ) (hx : 0≤x) : q x≤p x := by
    rcases hx.eq_or_lt with rfl|pos
    · obtain ⟨U,u⟩ := divP; obtain ⟨V,v⟩ := divQ; simp [q,p,u,v]
    exact (strict x pos).le
  obtain ⟨δ₁,dp₁,M₁,mp₁,b₁⟩ := F.compact_gap_bounds divP he unit hc hd tailP (R := 1) zero_le_one 0
  obtain ⟨δ₂,dp₂,M₂,mp₂,b₂⟩ := G.compact_gap_bounds divQ he unit hc hd tailQ (R := 1) zero_le_one 0
  let δ := min δ₁ δ₂
  let M := max M₁ M₂
  have dp := lt_min dp₁ dp₂
  have mp := mp₁.trans_le (le_max_left M₁ M₂)
  let v := fun x => ε*x/M^2*(p x-q x)
  let k := Real.exp (-(ε*1/δ^2)*1)*(∫ x in (0:ℝ)..1, v x)
  have intPos : 0 < ∫ x in (0:ℝ)..1, v x := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((((continuous_const.mul continuous_id).div_const _).mul (pc.sub qc)).intervalIntegrable _ _)
      _ zero_lt_one
    exact fun x hx => mul_pos (div_pos (mul_pos he hx.1) (sq_pos_of_pos mp)) (sub_pos.mpr (strict x hx.1))
  have positive : 0<k := mul_pos (Real.exp_pos _) intPos
  have bound : ∀ᶠ h : ℝ in atTop, k≤G.intercept h-F.intercept h := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with h hh
    apply ((F.solves h).graph.mono Icc_subset_Ici_self).axis_gap_lower qc pc ((G.solves h).graph.mono Icc_subset_Ici_self)
      he.le zero_le_one dp mp
    · intro x hx
      obtain ⟨l₁,u₁⟩ := b₁ h hh x hx
      obtain ⟨l₂,u₂⟩ := b₂ h hh x hx
      exact ⟨⟨(min_le_left _ _).trans l₁,u₁.trans (le_max_left _ _)⟩,
        ⟨(min_le_right _ _).trans l₂,u₂.trans (le_max_right _ _)⟩⟩
    · exact fun x hx => ord x hx.1
    · exact fun x hx => (F.solves h).compare_profiles (G.solves h) he.le ord le_rfl hx.1
  have final := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((G.intercept_atTop divQ he unit hc hd tailQ).sub (F.intercept_atTop divP he unit hc hd tailP)) bound
  linarith

end SparseLienard
